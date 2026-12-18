-- Prove2me | solution 1 for OptCorrEqEFG.table_nash_formula
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:58:53.221035+00:00
-- url     : https://prove2.me/submissions/786626c3-0f00-46eb-834d-b8621aef2dfb

import Definitions.hex_51.hex_b9.Def_OptCorrEqEFG_NashSentence
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_b4.hex_6a.Def_OptCorrEqEFG_GameTables
set_option autoImplicit false
namespace OptCorrEqEFG.TablePaths
open GameTables
open Classical
abbrev Vertex (d : EFGData) := Fin d.nodes.length
abbrev RawRow := FlatKind × Option (ℕ × (ℚ ⊕ ℕ))
def row (d : EFGData) (v : ℕ) : RawRow := d.nodes.getD v (.chance,none)
def parent (d : EFGData) (v : ℕ) : ℕ :=
  match (row d v).2 with
  | none => d.nodes.length
  | some (p,_) => if p < d.nodes.length then p else d.nodes.length
/- Children in order along the path from the root. -/
def chain (d : EFGData) (n v : ℕ) :=
  (((List.range n).map fun j => (parent d)^[j] v).filter fun t => parent d t < d.nodes.length).reverse
def observe (d : EFGData) (i v : ℕ) : Option (ℕ × ℕ) :=
  match (row d (parent d v)).1,(row d v).2 with
  | .player p I,some (_,.inr a) => if p=i then some (I,a) else none
  | _,_ => none
def personal (d : EFGData) (i v : ℕ) := (chain d d.nodes.length v).filterMap (observe d i)
private theorem row_fin (d : EFGData) (v : Vertex d) : row d v.val = d.nodes.get v :=
  List.getD_eq_get _ _ _
private theorem row_end (d : EFGData) : row d d.nodes.length = (.chance,none) := by simp [row,List.getD_eq_getElem?_getD]
private theorem par_end (d : EFGData) : parent d d.nodes.length = d.nodes.length := by rw [parent,row_end]
private theorem chain_step (d : EFGData) (n v : ℕ) :
    chain d (n+1) v = chain d n (parent d v) ++ (if parent d v < d.nodes.length then [v] else []) := by
  unfold chain
  rw [List.range_succ_eq_map,List.map_cons,List.map_map,List.filter_cons]
  simp only [Function.comp_def,Function.iterate_succ_apply,Function.iterate_zero_apply]
  by_cases hv : parent d v < d.nodes.length <;> simp [hv]
private theorem chain_end (d : EFGData) (n : ℕ) : chain d n d.nodes.length = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chain_step,par_end,ih]

private theorem none_stop (d : EFGData) (v : Vertex d) (h : d.toEFG.inEdge v=none) :
    parent d v.val = d.nodes.length := by
  cases e : (d.nodes.get v).2 with
  | none => rw [parent,row_fin,e]
  | some z =>
    obtain ⟨p,l⟩ := z
    rw [parent,row_fin,e]
    by_cases hp : p < d.nodes.length
    · have hh : d.toEFG.inEdge v = some (⟨p,hp⟩,l) := by
        change (match (d.nodes.get v).2 with | none => none | some (p,l) => if h : p<d.nodes.length then some ((⟨p,h⟩ : Vertex d),l) else none) = _
        simp only [e,dif_pos hp]
      rw [h] at hh;cases hh
    · simp [hp]

private theorem some_raw (d : EFGData) {v p : Vertex d} {l} (h : d.toEFG.inEdge v = some (p,l)) :
    (row d v.val).2 = some (p.val,l) ∧ parent d v.val=p.val := by
  cases e : (d.nodes.get v).2 with
  | none =>
    have hh : d.toEFG.inEdge v=none := by
      change (match (d.nodes.get v).2 with | none => none | some (p,l) => if h : p<d.nodes.length then some ((⟨p,h⟩ : Vertex d),l) else none) = _
      simp only [e]
    rw [hh] at h;cases h
  | some z =>
    obtain ⟨j,a⟩ := z
    change (match (d.nodes.get v).2 with | none => none | some (p,l) => if h : p<d.nodes.length then some ((⟨p,h⟩ : Vertex d),l) else none) = some (p,l) at h
    simp only [e] at h
    split at h <;> rename_i hlt
    · cases h
      constructor
      · rw [row_fin,e]
      · rw [parent,row_fin,e]; exact if_pos hlt
    · contradiction

private noncomputable def histItem (d : EFGData) (i : Fin d.n) (e : Vertex d × (ℚ ⊕ ℕ)) : Option (ℕ × ℕ) :=
  match d.toEFG.kind e.1,e.2 with
  | .player j I,.inr a => if j=i then some (I,a) else none
  | _,_ => none

private theorem obs_eq (d : EFGData) (i : Fin d.n) {p v : Vertex d} {l}
    (h : d.toEFG.inEdge v=some (p,l)) : observe d i.val v.val = histItem d i (p,l) := by
  obtain ⟨he,hp⟩ := some_raw d h
  unfold observe histItem
  rw [hp,he,row_fin]
  unfold EFGData.toEFG
  cases k : (d.nodes.get p).1 <;> cases l <;> dsimp only <;> simp only [k] <;> try rfl
  case player.inr j I a =>
    by_cases hj : j<d.n
    · simp [hj,Fin.ext_iff]
    · have hn : j ≠ i.val := fun e => hj (e ▸ i.isLt)
      simp [hj,hn]
  case player.inl j I a => by_cases hj : j < d.n <;> simp only [hj, dif_pos, dif_neg] <;> rfl

theorem personal_eq (d : EFGData) (i : Fin d.n) (v : Vertex d) :
    personal d i.val v.val = d.toEFG.hist i v := by
  have h (n : ℕ) (v : Vertex d) : (chain d n v.val).filterMap (observe d i.val) =
      (d.toEFG.pathAux n v).filterMap (histItem d i) := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      rw [chain_step,EFG.pathAux]
      cases he : d.toEFG.inEdge v with
      | none => simp [none_stop d v he,chain_end]
      | some pair =>
        obtain ⟨p,l⟩ := pair
        simp only [(some_raw d he).2,if_pos p.isLt,List.filterMap_append,ih p,List.filterMap_cons,
          List.filterMap_nil,obs_eq d i he]
  unfold personal EFG.hist EFG.path
  rw [Fintype.card_fin]
  convert h d.nodes.length v using 2
  rename_i x hx
  rcases x with ⟨u,l⟩
  unfold histItem
  cases hu : d.toEFG.kind u <;> cases l <;> simp [hu] <;> split <;> simp_all
end OptCorrEqEFG.TablePaths
namespace OptCorrEqEFG.WalkTables
open GameTables Turing.MultiTapeTM ComputableTidilyInPolyTime
abbrev Hist := List (ℕ × ℕ)
abbrev encHist := encList (encPair encUnary encUnary)
def size (d : Data) := d.2.2.1.length
def record (d : Data) (v : ℕ) := d.2.2.1.getD v ((1,[],0,0),(0,0,0,0))
def par (d : Data) (v : ℕ) := let e := (record d v).2
  if e.1=0 then size d else if e.2.1 < size d then e.2.1 else size d
def parents (d : Data) (v : ℕ) :=
  (((List.range (size d)).map fun j => (par d)^[j] v).filter fun t => par d t < size d).reverse
def keep (d : Data) (i v : ℕ) :=
  let e := (record d v).2
  let k := (record d (par d v)).1
  decide (1 < k.1) && decide (1 < e.1) && decide (k.2.2.1=i)
def item (d : Data) (v : ℕ) :=
  ((record d (par d v)).1.2.2.2,(record d v).2.2.2.2)
def hist (d : Data) (i v : ℕ) := ((parents d v).filter (keep d i)).map (item d)

variable {γ : Type} {input : γ ↪ List Bool}
@[local fun_prop] theorem pSize {d : γ → Data} (hd : ComputableTidilyInPolyTime d input encData) :
    ComputableTidilyInPolyTime (fun x => size (d x)) input encUnary := by unfold size;fun_prop
private theorem lookupT {α : Type} {e : α ↪ List Bool} {l : γ → List α} {v : γ → ℕ}
    (z : α) (hl : ComputableTidilyInPolyTime l input (encList e)) (hv : ComputableTidilyInPolyTime v input encUnary) :
    ComputableTidilyInPolyTime (fun x => (l x).getD (v x) z) input e :=
  (listGetD (encA:=e) (encL:=encList e) z).comp (hl.prod hv)
@[local fun_prop] theorem pRecord {d : γ → Data} {v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hv : ComputableTidilyInPolyTime v input encUnary) :
    ComputableTidilyInPolyTime (fun x => record (d x) (v x)) input encRow := by
  unfold record
  have hl : ComputableTidilyInPolyTime (fun x => (d x).2.2.1) input (encList encRow) := by fun_prop
  exact lookupT _ hl hv
@[local fun_prop] theorem pPar {d : γ → Data} {v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hv : ComputableTidilyInPolyTime v input encUnary) :
    ComputableTidilyInPolyTime (fun x => par (d x) (v x)) input encUnary := by
  unfold par; dsimp only
  have he := pRecord hd hv
  have ht : ComputableTidilyInPolyTime (fun x => (record (d x) (v x)).2.1) input encUnary := by fun_prop
  have hp : ComputableTidilyInPolyTime (fun x => (record (d x) (v x)).2.2.1) input encUnary := by fun_prop
  exact ite_decide (decide_eq' ht (const 0)) (pSize hd) (ite_decide (unary_lt' hp (pSize hd)) hp (pSize hd))
private theorem par_le (d : Data) (v : ℕ) : par d v ≤ size d := by unfold par;dsimp only;split <;> (first | rfl | split <;> omega)
private theorem pIter {d : γ → Data} {v j : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hv : ComputableTidilyInPolyTime v input encUnary) (hj : ComputableTidilyInPolyTime j input encUnary) :
    ComputableTidilyInPolyTime (fun x => (par (d x))^[j x] (v x)) input encUnary := by
  apply iterateWithInput_of_bounded_growth hj hv (pPar (hd.comp (fst _ _)) (snd _ _))
  refine ⟨polyBounded (pSize hd),?_⟩
  intro x s
  simpa only [encUnary_apply,List.length_replicate] using
    (par_le (d x) s).trans (Nat.le_add_left _ s)
@[local fun_prop] theorem pParents {d : γ → Data} {v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hv : ComputableTidilyInPolyTime v input encUnary) :
    ComputableTidilyInPolyTime (fun x => parents (d x) (v x)) input (encList encUnary) := by
  unfold parents
  apply listReverseWithInput
  apply filterWithInput
  · apply mapWithInput (encA:=encUnary)
    · fun_prop
    · exact pIter (hd.comp (fst _ _)) (hv.comp (fst _ _)) (snd _ _)
  · apply unary_lt' (pPar (hd.comp (fst _ _)) (snd _ _)) (pSize (hd.comp (fst _ _)))
@[local fun_prop] theorem pKeep {d : γ → Data} {i v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary) (hv : ComputableTidilyInPolyTime v input encUnary) :
    ComputableTidilyInPolyTime (fun x => keep (d x) (i x) (v x)) input encBool := by
  unfold keep;dsimp only
  apply bool_and'
  · apply bool_and' <;> apply unary_lt' <;> fun_prop
  · apply decide_eq' (encB:=encUnary) <;> fun_prop
@[local fun_prop] theorem pItem {d : γ → Data} {v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hv : ComputableTidilyInPolyTime v input encUnary) :
    ComputableTidilyInPolyTime (fun x => item (d x) (v x)) input (encPair encUnary encUnary) := by unfold item;apply prod <;> fun_prop
@[local fun_prop] theorem pHist {d : γ → Data} {i v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary) (hv : ComputableTidilyInPolyTime v input encUnary) :
    ComputableTidilyInPolyTime (fun x => hist (d x) (i x) (v x)) input encHist := by
  unfold hist;apply mapWithInput (encA:=encUnary)
  · apply filterWithInput (pParents hd hv)
    exact pKeep (hd.comp (fst _ _)) (hi.comp (fst _ _)) (snd _ _)
  · exact pItem (hd.comp (fst _ _)) (snd _ _)
end OptCorrEqEFG.WalkTables
namespace OptCorrEqEFG.WalkTables
open GameTables
private theorem size_eq (d : Data) : (asThreshold d).game.nodes.length = size d := by simp [asThreshold,size]
private theorem row_eq (d : Data) (v : ℕ) :
    TablePaths.row (asThreshold d).game v = (flatKind (record d v).1,flatEdge (record d v).2) := by
  unfold TablePaths.row record
  change (d.2.2.1.map (fun r => (flatKind r.1,flatEdge r.2))).getD v
      ((fun r : Row => (flatKind r.1,flatEdge r.2)) ((1,[],0,0),(0,0,0,0))) = _
  rw [List.getD_map]
private theorem par_eq (d : Data) (v : ℕ) : TablePaths.parent (asThreshold d).game v = par d v := by
  simp only [TablePaths.parent,row_eq,flatEdge,par,size_eq]
  by_cases h : (record d v).2.1 = 0 <;> simp [h]
private theorem parents_eq (d : Data) (v : ℕ) : TablePaths.chain (asThreshold d).game (size d) v = parents d v := by
  simp only [TablePaths.chain,parents,funext (par_eq d),size_eq]
private theorem observe_eq (d : Data) (i v : ℕ) : TablePaths.observe (asThreshold d).game i v =
    if keep d i v then some (item d v) else none := by
  simp only [TablePaths.observe,par_eq,row_eq,flatKind,flatEdge,keep,item]
  by_cases hk0 : (record d (par d v)).1.1 = 0
  · simp [hk0]
  by_cases hk1 : (record d (par d v)).1.1 = 1
  · simp [hk1]
  have hk : 1 < (record d (par d v)).1.1 := by omega
  by_cases he0 : (record d v).2.1 = 0
  · simp [he0,hk0,hk1]
  by_cases he1 : (record d v).2.1 = 1
  · simp [he1,hk0,hk1]
  have he : 1 < (record d v).2.1 := by omega
  simp [hk0,hk1,he0,he1,hk,he]
theorem hist_eq (d : Data) (i : Fin d.1) (v : Fin (asThreshold d).game.nodes.length) :
    hist d i.val v.val = (asThreshold d).game.toEFG.hist i v := by
  rw [← TablePaths.personal_eq (asThreshold d).game i v]
  unfold TablePaths.personal hist
  have hc (a : ℕ) : TablePaths.chain (asThreshold d).game (asThreshold d).game.nodes.length a = parents d a := by rw [size_eq,parents_eq]
  rw [hc]
  generalize parents d v.val = vs
  induction vs with
  | nil => rfl
  | cons a l ih => by_cases ha : keep d i.val a <;> simp [List.filter_cons,observe_eq,ha,ih]
end OptCorrEqEFG.WalkTables
namespace OptCorrEqEFG.TapeTest
open GameTables WalkTables
/-- Indices are unary in all of these finite traversals. -/
def every (b : ℕ) (f : ℕ → Bool) := (List.range b).all f
def existsB (b : ℕ) (f : ℕ → Bool) := (List.range b).any f
def exactlyOne (b : ℕ) (f : ℕ → Bool) := decide (((List.range b).filter f).length = 1)
def nI (d : Data) (i : ℕ) := (d.2.1.getD i []).length
def nA (d : Data) (i I : ℕ) := (d.2.1.getD i []).getD I 0
def rootB (d : Data) (v : ℕ) := decide ((record d v).2.1 = 0)
def childB (d : Data) (u v : ℕ) := decide (par d v = u)
def playerB (d : Data) (i I v : ℕ) :=
  let k := (record d v).1
  decide (1 < k.1) && decide (k.2.2.1=i) && decide (k.2.2.2=I)
def actionB (d : Data) (u a v : ℕ) :=
  let e := (record d v).2
  childB d u v && decide (1<e.1) && decide (e.2.2.2=a)
def shapeB (d : Data) (v : ℕ) :=
  let k := (record d v).1
  let e := (record d v).2
  (if k.1=0 then decide (k.2.1.length=d.1) else decide (k.1=1) || decide (k.2.2.1<d.1)) &&
    (decide (e.1=0) || decide (e.2.1<v))
def chanceRow (d : Data) (u : ℕ) :=
  every (size d) (fun v => !(childB d u v) || (decide ((record d v).2.1=1) && decide (0≤(record d v).2.2.2.1))) &&
  decide (((List.range (size d)).map (fun v => if childB d u v then (record d v).2.2.2.1 else 0)).sum=1)
def playerRow (d : Data) (u i I : ℕ) :=
  decide (I<nI d i) && decide (0<nA d i I) &&
  every (size d) (fun v => !(childB d u v) || (decide (1<(record d v).2.1) && decide ((record d v).2.2.2.2<nA d i I))) &&
  every (nA d i I) (fun a => exactlyOne (size d) (actionB d u a))
def outgoing (d : Data) (u : ℕ) :=
  let k := (record d u).1
  if k.1=0 then every (size d) (fun v => !(childB d u v))
  else if k.1=1 then chanceRow d u else playerRow d u k.2.2.1 k.2.2.2
def infoB (d : Data) (i I : ℕ) :=
  existsB (size d) (playerB d i I) &&
  every (size d) (fun u => !playerB d i I u || every (size d) (fun v =>
    !playerB d i I v || decide (hist d i u = hist d i v)))
def ok (d : Data) := decide (d.2.1.length=d.1) && decide (d.2.2.2.1.length=d.1) &&
  every (size d) (shapeB d) && exactlyOne (size d) (rootB d) && every (size d) (outgoing d) &&
  every d.1 (fun i => every (nI d i) (infoB d i))
end OptCorrEqEFG.TapeTest
namespace OptCorrEqEFG.TapeTest
open GameTables WalkTables Turing.MultiTapeTM ComputableTidilyInPolyTime
variable {γ : Type} {input : γ ↪ List Bool}
attribute [local fun_prop] pSize pRecord pPar pHist
@[local fun_prop] private theorem pEvery {n : γ → ℕ} {f : γ → ℕ → Bool}
    (hn : ComputableTidilyInPolyTime n input encUnary)
    (hf : ComputableTidilyInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair input encUnary) encBool) :
    ComputableTidilyInPolyTime (fun x => every (n x) (f x)) input encBool :=
  allWithInput (show ComputableTidilyInPolyTime (fun x => List.range (n x)) input (encList encUnary) by fun_prop) hf
@[local fun_prop] private theorem pExists {n : γ → ℕ} {f : γ → ℕ → Bool}
    (hn : ComputableTidilyInPolyTime n input encUnary)
    (hf : ComputableTidilyInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair input encUnary) encBool) :
    ComputableTidilyInPolyTime (fun x => existsB (n x) (f x)) input encBool :=
  anyWithInput (show ComputableTidilyInPolyTime (fun x => List.range (n x)) input (encList encUnary) by fun_prop) hf
@[local fun_prop] private theorem pOne {n : γ → ℕ} {f : γ → ℕ → Bool}
    (hn : ComputableTidilyInPolyTime n input encUnary)
    (hf : ComputableTidilyInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair input encUnary) encBool) :
    ComputableTidilyInPolyTime (fun x => exactlyOne (n x) (f x)) input encBool :=
  decide_eq' (encB:=encUnary) ((length_list encUnary).comp (filterWithInput (show ComputableTidilyInPolyTime (fun x => List.range (n x)) input (encList encUnary) by fun_prop) hf)) (const 1)
@[local fun_prop] private theorem pQle {f g : γ → ℚ} (hf : ComputableTidilyInPolyTime f input Encoding.encRat)
    (hg : ComputableTidilyInPolyTime g input Encoding.encRat) :
    ComputableTidilyInPolyTime (fun x => decide (f x ≤ g x)) input encBool :=
  (ComputableInPolyTime.rat_le' (.of_tidy hf) (.of_tidy hg)).tidy
@[local fun_prop] private theorem pQsum {l : γ → List ℚ} (hl : ComputableTidilyInPolyTime l input (encList Encoding.encRat)) :
    ComputableTidilyInPolyTime (fun x => (l x).sum) input Encoding.encRat :=
  (ComputableInPolyTime.rat_sum' (.of_tidy hl)).tidy
@[local fun_prop] private theorem pnI {d : γ → Data} {i : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary)
    : ComputableTidilyInPolyTime (fun x => nI (d x) (i x)) input encUnary := by
  unfold nI
  have hl : ComputableTidilyInPolyTime (fun x => (d x).2.1) input (encList (encList encUnary)) := by fun_prop
  have h := WalkTables.lookupT [] hl hi
  exact (length_list encUnary).comp h
@[local fun_prop] private theorem pnA {d : γ → Data} {i I : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary)
    (hI : ComputableTidilyInPolyTime I input encUnary)
    : ComputableTidilyInPolyTime (fun x => nA (d x) (i x) (I x)) input encUnary := by
  unfold nA
  have hl : ComputableTidilyInPolyTime (fun x => (d x).2.1) input (encList (encList encUnary)) := by fun_prop
  have h := WalkTables.lookupT [] hl hi
  exact WalkTables.lookupT 0 h hI
@[local fun_prop] private theorem prootB {d : γ → Data} {v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hv : ComputableTidilyInPolyTime v input encUnary)
    : ComputableTidilyInPolyTime (fun x => rootB (d x) (v x)) input encBool := by
  unfold rootB
  try dsimp only
  apply decide_eq' (encB:=encUnary) <;> fun_prop
@[local fun_prop] private theorem pchildB {d : γ → Data} {u v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hu : ComputableTidilyInPolyTime u input encUnary)
    (hv : ComputableTidilyInPolyTime v input encUnary)
    : ComputableTidilyInPolyTime (fun x => childB (d x) (u x) (v x)) input encBool := by
  unfold childB
  try dsimp only
  apply decide_eq' (encB:=encUnary) <;> fun_prop
@[local fun_prop] private theorem pplayerB {d : γ → Data} {i I v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary)
    (hI : ComputableTidilyInPolyTime I input encUnary)
    (hv : ComputableTidilyInPolyTime v input encUnary)
    : ComputableTidilyInPolyTime (fun x => playerB (d x) (i x) (I x) (v x)) input encBool := by
  unfold playerB
  try dsimp only
  repeat first | apply bool_and' | apply unary_lt' | apply decide_eq' (encB:=encUnary) | fun_prop
@[local fun_prop] private theorem pactionB {d : γ → Data} {u a v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hu : ComputableTidilyInPolyTime u input encUnary)
    (ha : ComputableTidilyInPolyTime a input encUnary)
    (hv : ComputableTidilyInPolyTime v input encUnary)
    : ComputableTidilyInPolyTime (fun x => actionB (d x) (u x) (a x) (v x)) input encBool := by
  unfold actionB
  try dsimp only
  repeat first | apply bool_and' | apply unary_lt' | apply decide_eq' (encB:=encUnary) | fun_prop
@[local fun_prop] private theorem pshapeB {d : γ → Data} {v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hv : ComputableTidilyInPolyTime v input encUnary)
    : ComputableTidilyInPolyTime (fun x => shapeB (d x) (v x)) input encBool := by
  unfold shapeB
  try dsimp only
  fun_prop
@[local fun_prop] private theorem pchanceRow {d : γ → Data} {u : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hu : ComputableTidilyInPolyTime u input encUnary)
    : ComputableTidilyInPolyTime (fun x => chanceRow (d x) (u x)) input encBool := by
  unfold chanceRow
  try dsimp only
  fun_prop
@[local fun_prop] private theorem pplayerRow {d : γ → Data} {u i I : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hu : ComputableTidilyInPolyTime u input encUnary)
    (hi : ComputableTidilyInPolyTime i input encUnary)
    (hI : ComputableTidilyInPolyTime I input encUnary)
    : ComputableTidilyInPolyTime (fun x => playerRow (d x) (u x) (i x) (I x)) input encBool := by
  unfold playerRow
  try dsimp only
  fun_prop
@[local fun_prop] private theorem poutgoing {d : γ → Data} {u : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hu : ComputableTidilyInPolyTime u input encUnary)
    : ComputableTidilyInPolyTime (fun x => outgoing (d x) (u x)) input encBool := by
  unfold outgoing
  try dsimp only
  fun_prop
@[local fun_prop] private theorem pinfoB {d : γ → Data} {i I : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary)
    (hI : ComputableTidilyInPolyTime I input encUnary)
    : ComputableTidilyInPolyTime (fun x => infoB (d x) (i x) (I x)) input encBool := by
  unfold infoB
  try dsimp only
  fun_prop
@[local fun_prop] private theorem pok {d : γ → Data}  (hd : ComputableTidilyInPolyTime d input encData)
    : ComputableTidilyInPolyTime (fun x => ok (d x) ) input encBool := by
  unfold ok
  try dsimp only
  fun_prop
end OptCorrEqEFG.TapeTest
namespace OptCorrEqEFG.TapeTest
open GameTables WalkTables
open Classical
private theorem every_iff (b : ℕ) (f : ℕ → Bool) : every b f = true ↔ ∀ v : Fin b, f v := by
  simp only [every,List.all_eq_true,List.mem_range]
  exact ⟨fun h v => h _ v.isLt,fun h v hv => h ⟨v,hv⟩⟩
private theorem exists_iff (b : ℕ) (f : ℕ → Bool) : existsB b f = true ↔ ∃ v : Fin b, f v := by
  simp only [existsB,List.any_eq_true,List.mem_range]
  exact ⟨fun ⟨v,hv,h⟩ => ⟨⟨v,hv⟩,h⟩,fun ⟨v,h⟩ => ⟨v,v.isLt,h⟩⟩
private theorem one_iff (b : ℕ) (f : ℕ → Bool) : exactlyOne b f = true ↔ ∃! v : Fin b, f v := by
  let vs := (List.range b).filter f
  have hm (v) : v ∈ vs.toFinset ↔ v < b ∧ f v = true := by simp [vs]
  change decide (vs.length=1) = true ↔ _
  rw [decide_eq_true_eq,← List.toFinset_card_of_nodup (List.nodup_range.filter _ : vs.Nodup), Finset.card_eq_one]
  constructor
  · rintro ⟨v,hv⟩
    have h := (hm v).mp (by rw [hv];simp)
    refine ⟨⟨v,h.1⟩,h.2,?_⟩
    intro w hw
    have hmem := (hm w.val).mpr ⟨w.isLt,hw⟩
    rw [hv,Finset.mem_singleton] at hmem
    exact Fin.ext hmem
  · rintro ⟨v,hv,hu⟩
    refine ⟨v.val,Finset.ext fun w => ?_⟩
    rw [hm,Finset.mem_singleton]
    exact ⟨fun h => congrArg Fin.val (hu ⟨w,h.1⟩ h.2),fun e => e ▸ ⟨v.isLt,hv⟩⟩

abbrev g (d : Data) := (asThreshold d).game
abbrev V (d : Data) := Fin (g d).nodes.length
private theorem index_lt (d : Data) (v : V d) : v.val < size d := by simpa only [WalkTables.size_eq] using v.isLt
private theorem row_fin (d : Data) (v : V d) :
    (g d).nodes.get v = (flatKind (record d v).1,flatEdge (record d v).2) :=
  (TablePaths.row_fin _ _).symm.trans (WalkTables.row_eq d _)
private theorem edge_def (d : Data) (v : V d) :
    (g d).toEFG.inEdge v = (flatEdge (record d v).2).bind (fun e =>
      if h : e.1 < (g d).nodes.length then some ((⟨e.1,h⟩ : V d),e.2) else none) := by
  change (match ((g d).nodes.get v).2 with
    | none => none
    | some (p,l) => if h : p < (g d).nodes.length then some ((⟨p,h⟩ : V d),l) else none) = _
  rw [row_fin]; dsimp only; cases flatEdge (record d v).2 <;> rfl
private theorem kind_def (d : Data) (v : V d) :
    (g d).toEFG.kind v = match flatKind (record d v).1 with
      | .leaf u => .leaf (fun i => u.getD i.val 0)
      | .chance => .chance
      | .player i I => if h : i<d.1 then .player ⟨i,h⟩ I else .chance := by
  change (match ((g d).nodes.get v).1 with
    | .leaf u => NodeKind.leaf (fun i => u.getD i.val 0)
    | .chance => NodeKind.chance
    | .player i I => if h : i<d.1 then .player ⟨i,h⟩ I else .chance) = _
  rw [row_fin]
  dsimp only
  cases flatKind (record d v).1 <;> rfl

private def Shape (d : Data) : Prop := ∀ v : V d, shapeB d v = true
private theorem shape_iff (d : Data) : Shape d ↔
    (∀ e ∈ (g d).nodes, match e.1 with
    | FlatKind.leaf u => u.length = (g d).n | .chance => True | .player i _ => i < (g d).n) ∧
    (∀ (v : V d) (p : ℕ) (l : ℚ ⊕ ℕ), ((g d).nodes.get v).2 = some (p,l) → p < v.val) := by
  have hk (v : V d) : (match ((g d).nodes.get v).1 with
      | FlatKind.leaf u => u.length = d.1 | .chance => True | .player i _ => i < d.1) ↔
      (if (record d v).1.1=0 then decide ((record d v).1.2.1.length=d.1)
      else decide ((record d v).1.1=1) || decide ((record d v).1.2.2.1<d.1))=true := by
    rw [row_fin]
    unfold flatKind
    by_cases h0 : (record d v).1.1=0 <;> by_cases h1 : (record d v).1.1=1 <;> simp [h0,h1]
  have he (v : V d) : (∀ p l, ((g d).nodes.get v).2=some (p,l) → p<v.val) ↔
      (decide ((record d v).2.1=0) || decide ((record d v).2.2.1<v.val))=true := by
    rw [row_fin]
    unfold flatEdge
    by_cases h0 : (record d v).2.1=0 <;> simp [h0]
  constructor
  · intro h;constructor
    · intro e he'
      obtain ⟨v,rfl⟩ := List.mem_iff_get.mp he'
      exact (hk v).mpr (Bool.and_eq_true_iff.mp (h v)).1
    · intro v
      exact (he v).mpr (Bool.and_eq_true_iff.mp (h v)).2
  · rintro ⟨h1,h2⟩ v
    exact Bool.and_eq_true_iff.mpr ⟨(hk v).mp (h1 _ (List.get_mem ..)),(he v).mp (h2 v)⟩
end OptCorrEqEFG.TapeTest
namespace OptCorrEqEFG.TapeTest
open GameTables WalkTables Classical
private def label (d : Data) (v : ℕ) : ℚ ⊕ ℕ :=
  let e := (record d v).2
  if e.1=1 then .inl e.2.2.1 else .inr e.2.2.2
private theorem rank_raw {d : Data} (s : Shape d) (v : V d) (hn : (record d v).2.1 ≠ 0) :
    (record d v).2.2.1 < v.val := by
  have h := (Bool.and_eq_true_iff.mp (s v)).2
  simpa [hn] using h
private theorem node_id {d : Data} (s : Shape d) (v : V d) (hk : 1 < (record d v).1.1) :
    (record d v).1.2.2.1 < d.1 := by
  have h := (Bool.and_eq_true_iff.mp (s v)).1
  have h0 : (record d v).1.1 ≠ 0 := by omega
  have h1 : (record d v).1.1 ≠ 1 := by omega
  simpa [h0,h1] using h
private theorem edge_root {d : Data} (s : Shape d) (v : V d) :
    (g d).toEFG.inEdge v = none ↔ rootB d v = true := by
  rw [edge_def]
  unfold flatEdge rootB
  by_cases hn : (record d v).2.1=0
  · simp [hn]
  · have h := (rank_raw s v hn).trans v.isLt
    simp [hn,h]
private theorem edge_link {d : Data} (s : Shape d) (u v : V d) (l : ℚ ⊕ ℕ) :
    (g d).toEFG.inEdge v = some (u,l) ↔ childB d u v = true ∧ label d v = l := by
  rw [edge_def]; unfold flatEdge childB par label;dsimp only
  by_cases hn : (record d v).2.1=0
  · have hu : size d ≠ u.val := (index_lt d u).ne'
    simp [hn,hu]
  · have h := (rank_raw s v hn).trans v.isLt
    have h' := (rank_raw s v hn).trans (index_lt d v)
    simp [hn,h,h',Fin.ext_iff]
private theorem edge_exists {d : Data} (s : Shape d) (u v : V d) :
    (∃ l, (g d).toEFG.inEdge v = some (u,l)) ↔ childB d u v = true := by
  simp only [edge_link s u v]; exact ⟨fun ⟨_,h,_⟩ => h, fun h => ⟨_,h,rfl⟩⟩
private theorem linked_rank {d : Data} (s : Shape d) (u v : V d) {l} (h : (g d).toEFG.inEdge v=some (u,l)) :
    u.val < v.val := by
  have h' := (edge_link s u v l).mp h
  by_cases hn : (record d v).2.1=0
  · have hh := (edge_root s v).mpr (by simp [rootB,hn])
    rw [hh] at h;contradiction
  · have hr := rank_raw s v hn
    have hp := h'.1
    simp only [childB,par,hn,if_false,if_pos (hr.trans (index_lt d v)),decide_eq_true_eq] at hp
    exact hp ▸ hr
private theorem is_leaf {d : Data} (s : Shape d) (v : V d) :
    (g d).toEFG.IsLeaf v ↔ (record d v).1.1=0 := by
  unfold EFG.IsLeaf;rw [kind_def];unfold flatKind
  by_cases hz : (record d v).1.1=0
  · simp [hz]
  by_cases ho : (record d v).1.1=1
  · simp [hz,ho]
  · have hp := node_id s v (by omega)
    simp [hz,ho,hp]
private theorem is_chance {d : Data} (s : Shape d) (v : V d) :
    (g d).toEFG.IsChance v ↔ (record d v).1.1=1 := by
  unfold EFG.IsChance;rw [kind_def];unfold flatKind
  by_cases hz : (record d v).1.1=0
  · simp [hz]
  by_cases ho : (record d v).1.1=1
  · simp [hz,ho]
  · have hp := node_id s v (by omega)
    simp [hz,ho,hp]
private theorem in_info {d : Data} (s : Shape d) (i : Fin d.1) (I : ℕ) (v : V d) :
    (g d).toEFG.InInfo i I v ↔ playerB d i I v = true := by
  unfold EFG.InInfo;rw [kind_def];unfold flatKind playerB
  by_cases hz : (record d v).1.1=0
  · simp [hz]
  by_cases ho : (record d v).1.1=1
  · simp [hz,ho]
  · have hk : 1 < (record d v).1.1 := by omega
    have hp := node_id s v hk
    simp only [hz,ho,if_false,dif_pos hp,hk,decide_true,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · intro h;cases h;exact ⟨rfl,rfl⟩
    · rintro ⟨hi,rfl⟩;congr 1;exact Fin.ext hi
private theorem action_link {d : Data} (s : Shape d) (u v : V d) (a : ℕ) :
    (g d).toEFG.inEdge v = some (u,.inr a) ↔ actionB d u a v = true := by
  rw [edge_link s u v];unfold label actionB; dsimp only
  by_cases hn : (record d v).2.1=0
  · have hu : size d ≠ u.val := (index_lt d u).ne'
    simp [childB,par,hn,hu]
  by_cases ho : (record d v).2.1=1
  · simp [ho]
  · have he : 1 < (record d v).2.1 := by omega
    simp [ho,he]

end OptCorrEqEFG.TapeTest
namespace OptCorrEqEFG.SentenceWords
open ApproxPolySatCH.Main ApproxPolySatCH.Main.Supplement Turing.MultiTapeTM ComputableTidilyInPolyTime
abbrev Bits := List Bool
variable {γ : Type} {input : γ ↪ Bits}
private theorem pNatBits {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n input encUnary) :
    ComputableTidilyInPolyTime (fun x => (n x).bits) input encBits := natBits.comp (unary_to_binary.comp hn)
@[local fun_prop] private theorem pNat {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n input encUnary) :
    ComputableTidilyInPolyTime (fun x => encodeNat (n x)) input encBits := by
  have hb := pNatBits hn
  have hr : ComputableTidilyInPolyTime (fun x => List.replicate (n x).bits.length true) input encBits := by
    have h : ComputableTidilyInPolyTime (fun x => (n x).bits.length) input encUnary := by fun_prop
    change ComputableTidilyInPolyTime (fun x => encUnary ((n x).bits.length)) input encBits
    exact (ComputableTidilyInPolyTime.encode encUnary).comp h
  exact bitsAppend (bitsAppend hr (const [false])) hb
@[local fun_prop] private theorem pFrame {w : γ → Bits} (hw : ComputableTidilyInPolyTime w input encBits) :
    ComputableTidilyInPolyTime (fun x => Supplement.frame (w x)) input encBits := by unfold Supplement.frame;fun_prop
private def ctorPrefix (tag : ℕ) (left : Bits) := encodeNat tag ++ Supplement.frame left
private def binary (tag : ℕ) (a b : Bits) := ctorPrefix tag a ++ Supplement.frame b
private def nest (ps : List Bits) (z : Bits) := ps.foldr (fun p s => p ++ Supplement.frame s) z
@[local fun_prop] private theorem pPrefix (tag : ℕ) {w : γ → Bits} (hw : ComputableTidilyInPolyTime w input encBits) :
    ComputableTidilyInPolyTime (fun x => ctorPrefix tag (w x)) input encBits := bitsAppend (const _) (pFrame hw)
@[local fun_prop] private theorem pBinary (tag : ℕ) {a b : γ → Bits} (ha : ComputableTidilyInPolyTime a input encBits)
    (hb : ComputableTidilyInPolyTime b input encBits) :
    ComputableTidilyInPolyTime (fun x => binary tag (a x) (b x)) input encBits := bitsAppend (pPrefix tag ha) (pFrame hb)
private def cost (l : List Bits) := (l.map List.length).sum + 4*l.length
private theorem size_bound (m t : ℕ) (h : m ≤ t*t) : m.bits.length ≤ t+t := by
  rw [Nat.size_eq_bits_len,Nat.size_le,pow_add]
  exact lt_of_le_of_lt h (Nat.mul_lt_mul_of_lt_of_lt ((Nat.lt_two_pow_self : t < 2 ^ t)) ((Nat.lt_two_pow_self : t < 2 ^ t)))
private theorem fold_bound (l : List Bits) (w : Bits) (t : ℕ) (h : w.length ≤ t*t) :
    (l.foldl (fun s p => p ++ Supplement.frame s) w).length ≤ (t + cost l)^2 := by
  induction l generalizing w t with
  | nil => simpa [cost,pow_two] using h
  | cons p l ih =>
    have hl : (p ++ Supplement.frame w).length ≤ (t+p.length+4)*(t+p.length+4) := by
      simp only [Supplement.frame,encodeNat,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
      nlinarith [size_bound _ _ h]
    apply (ih _ _ hl).trans
    apply Nat.pow_le_pow_left
    simp [cost];omega
private theorem pcost {l : γ → List Bits} (hl : ComputableTidilyInPolyTime l input (encList encBits)) :
    ComputableTidilyInPolyTime (fun x => cost (l x)) input encUnary := by
  unfold cost
  have hf : ComputableTidilyInPolyTime (fun x => (l x).flatMap id) input encBits :=
    listToBits.comp (flatMapWithInput hl (bitsToList.comp (snd _ _)))
  have hlen : ComputableTidilyInPolyTime (fun x => (l x).flatMap id |>.length) input encUnary := by fun_prop
  simp only [List.length_flatMap,List.map_id_fun,Function.comp_id] at hlen
  apply unary_add.comp (hlen.prod _)
  fun_prop
@[local fun_prop] private theorem pNest {ps : γ → List Bits} {z : γ → Bits}
    (hp : ComputableTidilyInPolyTime ps input (encList encBits)) (hz : ComputableTidilyInPolyTime z input encBits) :
    ComputableTidilyInPolyTime (fun x => nest (ps x) (z x)) input encBits := by
  have hr := listReverseWithInput hp
  have hcost := pcost hr
  have hb : ComputableTidilyInPolyTime (fun x => ((z x).length+1 + cost ((ps x).reverse))^2) input encUnary := by
    simp only [pow_two]; fun_prop
  unfold nest; simp only [← List.foldl_reverse]
  apply foldl' hr hz (by apply bitsAppend (snd _ _) (pFrame (fst _ _))) (polyBounded hb)
  intro x i hi
  have hh := fold_bound (((ps x).reverse).take i) (z x) ((z x).length+1) (by nlinarith)
  have hle : cost (((ps x).reverse).take i) ≤ cost ((ps x).reverse) := by
    have hadd (a b : List Bits) : cost (a++b) = cost a+cost b := by simp only [cost,List.map_append,List.sum_append,List.length_append];omega
    have e := hadd (((ps x).reverse).take i) (((ps x).reverse).drop i)
    rw [List.take_append_drop] at e
    omega
  exact hh.trans (Nat.pow_le_pow_left (Nat.add_le_add_left hle _) 2)
end OptCorrEqEFG.SentenceWords
namespace OptCorrEqEFG.SentenceWords
open ApproxPolySatCH.Main ApproxPolySatCH.Main.Supplement Turing.MultiTapeTM ComputableTidilyInPolyTime NashFormula
abbrev H := List (ℕ × ℕ)
abbrev K := ℕ × ℚ × ℕ × ℕ × ℕ × H
abbrev eH := encList (encPair encUnary encUnary)
abbrev eK := encPair encUnary (encPair Encoding.encRat (encPair encUnary (encPair encUnary (encPair encUnary eH))))
abbrev E := List K × Bits
abbrev eE := encPair (encList eK) encBits
abbrev R := Bool × E × E
abbrev eR := encPair encBool (encPair eE eE)
private def lit (q : ℚ) : K := (0,q,0,0,0,[])
private def probK (i I a : ℕ) : K := (1,0,i,I,a,[])
private def payK (i : ℕ) : K := (2,0,i,0,0,[])
private def histK (i : ℕ) (h : H) : K := (3,0,i,0,0,h)
private def bdK (i I : ℕ) : K := (4,0,i,I,0,[])
private def pack : Key → K
  | .inl q => lit q
  | .inr (.probability i I a) => probK i I a
  | .inr (.payoff i) => payK i
  | .inr (.history i h) => histK i h
  | .inr (.bound i I) => bdK i I
private def unpack (k : K) : Key := match k.1 with
  | 0 => .inl k.2.1
  | 1 => .inr (.probability k.2.2.1 k.2.2.2.1 k.2.2.2.2.1)
  | 2 => .inr (.payoff k.2.2.1)
  | 3 => .inr (.history k.2.2.1 k.2.2.2.2.2)
  | _ => .inr (.bound k.2.2.1 k.2.2.2.1)
private theorem pack_inj : Function.Injective pack := by
  apply Function.LeftInverse.injective (g:=unpack)
  rintro (q|n);rfl;cases n <;> rfl
noncomputable section
local instance : DecidableEq K := Classical.typeDecidableEq _
local instance : BEq K := instBEqOfDecidableEq
local instance : BEq Key := instBEqOfDecidableEq
private def valWord (ks : List K) (k : K) :=
  let j := ks.idxOf k
  if j < ks.length then encodeNat 2 ++ encodeNat j else encodeNat 0
private def atomT (ks : List K) (k : K) : E := ([k],valWord ks k)
private def opT (tag : ℕ) (a b : E) : E := (a.1 ++ b.1,binary tag a.2 b.2)
private def many (ks : List K) (tag : ℕ) (q : ℚ) (l : List E) : E :=
  (l.flatMap Prod.fst ++ [lit q],nest (l.map (fun e => ctorPrefix tag e.2)) (valWord ks (lit q)))
private def repE (ks : List Key) (e : Expr) : E := (e.keys.map pack,(e.compile ks).encode)
private def repR (ks : List Key) (r : Row) : R := (r.equality,repE ks r.lhs,repE ks r.rhs)
private theorem idx_pack (ks : List Key) (k : Key) :
    (ks.map pack).idxOf (pack k) = ks.idxOf k := by
  induction ks with
  | nil => rfl
  | cons a l ih => by_cases ha : a=k <;> simp [List.idxOf_cons,ha,ih,pack_inj.eq_iff,beq_iff_eq]
private theorem val_pack (ks : List Key) (k : Key) :
    valWord (ks.map pack) (pack k) = (slot ks k).encode := by
  unfold valWord slot
  simp only [idx_pack,List.length_map]
  by_cases hj : ks.idxOf k < ks.length <;> simp [hj,RealTerm.encode]
private theorem rep_atom (ks : List Key) (k : Key) :
    repE ks (.atom k) = atomT (ks.map pack) (pack k) := by simp [repE,atomT,Expr.keys,Expr.compile,val_pack]
private theorem rep_add (ks : List Key) (a b : Expr) :
    repE ks (.add a b) = opT 3 (repE ks a) (repE ks b) := by
  simp [repE,opT,Expr.keys,Expr.compile,binary,ctorPrefix,RealTerm.encode]
private theorem rep_mul (ks : List Key) (a b : Expr) :
    repE ks (.mul a b) = opT 4 (repE ks a) (repE ks b) := by
  simp [repE,opT,Expr.keys,Expr.compile,binary,ctorPrefix,RealTerm.encode]
private theorem many_cons (ks : List K) (tag : ℕ) (q : ℚ) (a : E) (l : List E) :
    many ks tag q (a::l) = opT tag a (many ks tag q l) := by simp [many,opT,binary,nest,List.append_assoc]
private theorem rep_sum (ks : List Key) (xs : List Expr) :
    repE ks (sum xs) = many (ks.map pack) 3 0 (xs.map (repE ks)) := by
  induction xs with
  | nil => exact rep_atom ks (.inl 0)
  | cons a l ih => simp only [sum,List.foldr_cons,List.map_cons,many_cons,rep_add];rw [← ih];rfl
private theorem rep_prod (ks : List Key) (xs : List Expr) :
    repE ks (NashFormula.prod xs) = many (ks.map pack) 4 1 (xs.map (repE ks)) := by
  induction xs with
  | nil => exact rep_atom ks (.inl 1)
  | cons a l ih => simp only [NashFormula.prod,List.foldr_cons,List.map_cons,many_cons,rep_mul];rw [← ih];rfl
variable {γ : Type} {input : γ ↪ Bits}
@[local fun_prop] private theorem pValWord {ks : γ → List K} {k : γ → K}
    (hs : ComputableTidilyInPolyTime ks input (encList eK)) (hk : ComputableTidilyInPolyTime k input eK) :
    ComputableTidilyInPolyTime (fun x => valWord (ks x) (k x)) input encBits := by
  have hi := idxOfWithInput hs hk
  unfold valWord
  exact ite_decide (unary_lt' hi ((length_list _).comp hs)) (bitsAppend (const _) (pNat hi)) (const _)
@[local fun_prop] private theorem pAtomT {ks : γ → List K} {k : γ → K}
    (hs : ComputableTidilyInPolyTime ks input (encList eK)) (hk : ComputableTidilyInPolyTime k input eK) :
    ComputableTidilyInPolyTime (fun x => atomT (ks x) (k x)) input eE := by
  unfold atomT;apply ComputableTidilyInPolyTime.prod _ (pValWord hs hk);fun_prop
@[local fun_prop] private theorem pOpT (tag : ℕ) {a b : γ → E}
    (ha : ComputableTidilyInPolyTime a input eE) (hb : ComputableTidilyInPolyTime b input eE) :
    ComputableTidilyInPolyTime (fun x => opT tag (a x) (b x)) input eE := by
  unfold opT;apply ComputableTidilyInPolyTime.prod
  · fun_prop
  · apply pBinary <;> fun_prop
@[local fun_prop] private theorem pMany (tag : ℕ) (q : ℚ) {ks : γ → List K} {l : γ → List E}
    (hs : ComputableTidilyInPolyTime ks input (encList eK)) (hl : ComputableTidilyInPolyTime l input (encList eE)) :
    ComputableTidilyInPolyTime (fun x => many (ks x) tag q (l x)) input eE := by
  unfold many;apply ComputableTidilyInPolyTime.prod
  · fun_prop
  · apply pNest _ (pValWord hs (const _))
    apply mapWithInput (encA:=eE) hl
    apply pPrefix;fun_prop
end
end OptCorrEqEFG.SentenceWords
namespace OptCorrEqEFG.SentenceWords
open ApproxPolySatCH.Main ApproxPolySatCH.Main.Supplement Turing.MultiTapeTM ComputableTidilyInPolyTime NashFormula
noncomputable section
private def natTerm (v : ℕ) : Bits :=
  let doubleTerm := binary 3 (encodeNat 1) (encodeNat 1)
  nest (v.bits.flatMap (fun b =>
    [ctorPrefix 3 (if b then encodeNat 1 else encodeNat 0),ctorPrefix 4 doubleTerm])) (encodeNat 0)
private theorem nest_app (l r : List Bits) (z : Bits) : nest (l++r) z = nest l (nest r z) := by simp [nest]
private theorem natTerm_eq {n : ℕ} (v : ℕ) : natTerm v = (numeral (n:=n) v).encode := by
  unfold natTerm numeral
  induction v.bits with
  | nil => rfl
  | cons b l ih => cases b <;> simp only [List.flatMap_cons,List.foldr_cons,nest_app,RealTerm.encode,← ih] <;> rfl
@[local fun_prop] private theorem pNatTerm {γ : Type} {v : γ → ℕ} {input : γ ↪ Bits}
    (hv : ComputableTidilyInPolyTime v input encNat) :
    ComputableTidilyInPolyTime (fun x => natTerm (v x)) input encBits := by
  unfold natTerm
  apply pNest _ (const _)
  apply flatMapWithInput (bitsToList.comp (natBits.comp hv))
  let l (b : Bool) := [ctorPrefix 3 (if b then encodeNat 1 else encodeNat 0),ctorPrefix 4 (binary 3 (encodeNat 1) (encodeNat 1))]
  change ComputableTidilyInPolyTime (fun p : γ × Bool => l p.2) (encPair input encBool) (encList encBits)
  have he (b : Bool) : l b = if b then l true else l false := by cases b <;> rfl
  have h := (ComputableInPolyTime.ite (ComputableInPolyTime.of_tidy (snd input encBool)) (ComputableInPolyTime.const (encOut:=encList encBits) (l true)) (ComputableInPolyTime.const (l false))).tidy
  convert h using 1
  funext p;exact he p.2
private def rowWord (r : R) : Bits := if r.1 then binary 0 r.2.1.2 r.2.2.2
  else encodeNat 2 ++ Supplement.frame (binary 1 r.2.2.2 r.2.1.2)
private def pinWord (ks : List K) (q : ℚ) : Bits :=
  let p := binary 4 (natTerm q.den) (valWord ks (lit q))
  if q.num < 0 then binary 0 (binary 3 p (natTerm q.num.natAbs)) (encodeNat 0)
  else binary 0 p (natTerm q.num.natAbs)
private def keysOf (rs : List R) : List K := rs.flatMap fun r => r.2.1.1 ++ r.2.2.1
private def finish (ks : List K) (rs : List R) : Bits :=
  let qs := (ks.filter (fun k => k.1=0)).map (fun k => k.2.1)
  let fs := qs.map (pinWord ks) ++ rs.map rowWord
  encodeNat ks.length ++ Supplement.frame (nest (fs.map (ctorPrefix 3)) (binary 0 (encodeNat 0) (encodeNat 0)))
private theorem rowWord_eq (ks : List Key) (r : Row) : rowWord (repR ks r) = (r.compile ks).encode := by
  cases r with
  | mk eq a b => cases eq <;> rfl
private theorem pinWord_eq (ks : List Key) (q : ℚ) : pinWord (ks.map pack) q = (pin ks q).encode := by
  unfold pinWord pin
  by_cases h : q.num<0 <;> simp only [h,if_true,if_false,RealFormula.encode,RealTerm.encode,binary,ctorPrefix,
    ← natTerm_eq,← val_pack] <;> rfl
private theorem keys_eq (ks : List Key) (rs : List Row) : keysOf (rs.map (repR ks)) =
    (rs.flatMap Row.keys).map pack := by
  simp [keysOf,repR,repE,Row.keys,List.flatMap_map,List.map_flatMap]
private theorem qs_eq (ks : List Key) : ((ks.map pack).filter (fun k => k.1=0)).map (fun k => k.2.1) =
    ks.filterMap (fun | Sum.inl q => some q | _ => none) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases k with
    | inl q => simp [pack,lit,ih]
    | inr n => cases n <;> simp [pack,probK,payK,bdK,histK,ih]
private theorem conj_eq {n : ℕ} (fs : List (RealFormula n)) :
    nest (fs.map (fun f => ctorPrefix 3 f.encode)) (binary 0 (encodeNat 0) (encodeNat 0)) =
    (conjunction fs).encode := by
  induction fs with
  | nil => rfl
  | cons f l ih =>
    change ctorPrefix 3 f.encode ++ Supplement.frame (nest _ _) = ctorPrefix 3 f.encode ++ Supplement.frame (conjunction l).encode
    rw [ih]
private theorem finish_eq (rs : List Row) : let ks := rs.flatMap Row.keys
    finish (ks.map pack) (rs.map (repR ks)) = (sentence rs).encode := by
  dsimp only
  simp only [finish,qs_eq,List.map_map,Function.comp_def,pinWord_eq,rowWord_eq,List.length_map,sentence,
    RealSentence.encode,List.map_append]
  congr 2
  convert conj_eq _ using 2 <;> simp [List.map_map,Function.comp_def]
  congr 1


end
end OptCorrEqEFG.SentenceWords
namespace OptCorrEqEFG.SentenceWords
open GameTables WalkTables TapeTest NashFormula
noncomputable section
private def leafB (d : Data) (v : ℕ) := decide ((record d v).1.1=0)
private def ls (d : Data) := (List.range (size d)).filter (leafB d)
private def firstI (d : Data) (i I : ℕ) := ((List.range (size d)).filter (playerB d i I)).headD 0
private def atI (d : Data) (i I : ℕ) := hist d i (firstI d i I)
private def uval (d : Data) (i v : ℕ) := (record d v).1.2.1.getD i 0
private def onEdge (ks : List K) (d : Data) (omitId v : ℕ) : E :=
  let k := (record d (par d v)).1
  let e := (record d v).2
  if k.1=1 ∧ e.1=1 then atomT ks (lit e.2.2.1)
  else if 1<k.1 ∧ 1<e.1 then
    if omitId=k.2.2.1 then atomT ks (lit 1)
    else if k.2.2.2 < nI d k.2.2.1 ∧ e.2.2.2 < nA d k.2.2.1 k.2.2.2 then
      atomT ks (probK k.2.2.1 k.2.2.2 e.2.2.2) else atomT ks (lit 0)
  else atomT ks (lit 0)
private def pathE (ks : List K) (d : Data) (omitId v : ℕ) :=
  many ks 4 1 ((parents d v).map (onEdge ks d omitId))
private def payE (ks : List K) (d : Data) (i : ℕ) :=
  many ks 3 0 ((ls d).map fun v => opT 4 (pathE ks d d.1 v) (atomT ks (lit (uval d i v))))
private def hsList (d : Data) (i : ℕ) := (ls d).flatMap (fun v => (hist d i v).inits)
private def histE (ks : List K) (d : Data) (i : ℕ) (h : H) :=
  opT 3 (many ks 3 0 ((ls d).map fun v => if hist d i v = h then
    opT 4 (atomT ks (lit (uval d i v))) (pathE ks d i v) else atomT ks (lit 0)))
    (many ks 3 0 ((List.range (nI d i)).map fun J => if atI d i J=h then
      atomT ks (bdK i J) else atomT ks (lit 0)))
private def iRows (ks : List K) (d : Data) (i J : ℕ) : List R :=
  let as := List.range (nA d i J)
  let p := fun a => atomT ks (probK i J a)
  (true,many ks 3 0 (as.map p),atomT ks (lit 1)) ::
    (as.map (fun a => (false,atomT ks (lit 0),p a))) ++
    as.map (fun a => (false,atomT ks (histK i (atI d i J ++ [(J,a)])),atomT ks (bdK i J)))
private def pRows (ks : List K) (d : Data) (i : ℕ) : List R :=
  (true,atomT ks (payK i),payE ks d i) ::
  (false,atomT ks (histK i []),atomT ks (payK i)) ::
    (hsList d i).map (fun h => (true,atomT ks (histK i h),histE ks d i h)) ++
    (List.range (nI d i)).flatMap (iRows ks d i)
private def allRows (ks : List K) (d : Data) : List R :=
  (false,atomT ks (lit d.2.2.2.2),many ks 3 0 ((List.range d.1).map fun i =>
    opT 4 (atomT ks (lit (d.2.2.2.1.getD i 0))) (atomT ks (payK i)))) ::
    (List.range d.1).flatMap (pRows ks d)
private def makeSentence (d : Data) : Bits :=
  let ks := keysOf (allRows [] d)
  finish ks (allRows ks d)
end
end OptCorrEqEFG.SentenceWords
namespace OptCorrEqEFG.SentenceWords
open NashFormula GameTables WalkTables TapeTest Classical
set_option backward.isDefEq.respectTransparency false
private abbrev G (d : Data) := (g d).toEFG
private theorem shape_of {d : Data} (h : (asThreshold d).Valid) : Shape d :=
  (shape_iff d).mpr ⟨h.1.2.1,h.1.2.2.1⟩
private theorem fin_map (n : ℕ) {β : Type} (f : ℕ → β) :
    (List.range n).map f = (List.finRange n).map (fun j => f j.val) := by
  rw [← List.map_coe_finRange_eq_range,List.map_map];rfl
private theorem fin_flat (n : ℕ) {β : Type} (f : ℕ → List β) :
    (List.range n).flatMap f = (List.finRange n).flatMap (fun j => f j.val) := by
  rw [← List.map_coe_finRange_eq_range,List.flatMap_map]
private theorem leaves_eq {d : Data} (s : Shape d) : ls d = (leafList (G d)).map Fin.val := by
  have he (v : V d) : leafB d v = (match (G d).kind v with | .leaf _ => true | _ => false) := by
    apply Bool.eq_iff_iff.mpr
    change decide (_=0)=true ↔ _
    rw [decide_eq_true_eq,← is_leaf s]
    unfold EFG.IsLeaf
    cases (G d).kind v <;> simp
  unfold ls leafList
  rw [← WalkTables.size_eq d,← List.map_coe_finRange_eq_range,List.filter_map]
  congr 1
  apply List.filter_congr
  intro v _
  rw [Function.comp_apply,he v];cases (G d).kind v <;> rfl

private theorem atI_eq {d : Data} (hd : (asThreshold d).Valid) (i : Fin d.1) (I : ℕ) (hI : I<nI d i) :
    atI d i I = (G d).infoHist i I := by
  obtain ⟨u,hu⟩ := hd.1.2.2.2.1.info_nonempty i I hI
  have hx : ∃ u : V d, (G d).InInfo i I u := ⟨u,hu⟩
  let vs := (List.range (size d)).filter (playerB d i I)
  have hm : u.val ∈ vs := by simp [vs,index_lt d u,(in_info (shape_of hd) i I u).mp hu]
  have hv : vs.headD 0 ∈ vs := by
    cases h : vs with
    | nil => rw [h] at hm;contradiction
    | cons a l => simp
  change firstI d i I ∈ (List.range (size d)).filter (playerB d i I) at hv
  simp only [List.mem_filter,List.mem_range] at hv
  let v : V d := ⟨firstI d i I,by simpa only [WalkTables.size_eq] using hv.1⟩
  have hv' := (in_info (shape_of hd) i I v).mpr hv.2
  change hist d i v.val = _
  rw [hist_eq]
  have hh {N : ℕ} (F : EFG (Fin N)) (p : F.PerfectRecall) (i : Fin F.n) (I) (v : Fin N) (hv : F.InInfo i I v) : F.hist i v = F.infoHist i I := by
    unfold EFG.infoHist
    split
    next ex => exact p i I v _ hv (Classical.choose_spec ex)
    next ex => exact (ex ⟨v,hv⟩).elim
  exact hh _ hd.1.2.2.2.2 i I v hv'

private def omitId (d : Data) : Option (Fin d.1) → ℕ
  | none => d.1 | some i => i.val
private theorem omit_eq (d : Data) (ex : Option (Fin d.1)) (i : Fin d.1) :
    omitId d ex=i.val ↔ ex=some i := by cases ex <;> simp [omitId,i.isLt.ne',Fin.ext_iff]

private theorem edge_eq {d : Data} (s : Shape d) (ks : List Key) (ex : Option (Fin d.1))
    (u v : V d) (l) (h : (G d).inEdge v=some (u,l)) :
    onEdge (ks.map pack) d (omitId d ex) v = repE ks (edge (G d) ex (u,l)) := by
  obtain ⟨hp,hl⟩ := (edge_link s u v l).mp h
  have hpar : par d v=u.val := of_decide_eq_true hp
  have nz : (record d v).2.1≠0 := by
    intro hz
    rw [(edge_root s v).mpr (by simp [rootB,hz])] at h;cases h
  subst l
  simp only [onEdge,hpar,NashFormula.edge,kind_def,label,flatKind]
  by_cases h0 : (record d u).1.1=0
  · by_cases e1 : (record d v).2.1=1 <;> simp [h0,e1,c,rep_atom,pack]
  by_cases h1 : (record d u).1.1=1
  · by_cases e1 : (record d v).2.1=1 <;> simp [h1,e1,c,rep_atom,pack]
  have hk : 1<(record d u).1.1 := by omega
  let j : Fin d.1 := ⟨_,node_id s u hk⟩
  by_cases e1 : (record d v).2.1=1
  · simp [h0,h1,hk,e1,node_id s u hk,c,rep_atom,pack]
  have he : 1<(record d v).2.1 := by omega
  have om := omit_eq d ex j
  change (omitId d ex = (record d u).1.2.2.1 ↔ _) at om
  have hI : (G d).numInfo j = nI d j := rfl
  have hA (I) : (G d).numAct j I = nA d j I := rfl
  simp only [h0,h1,if_false,hk,e1,he,true_and,false_and,node_id s u hk,dif_pos,om]
  let I := (record d u).1.2.2.2
  let a := (record d v).2.2.2.2
  change (if ex=some j then atomT _ (lit 1) else if I<nI d j ∧ a<nA d j I then atomT _ (probK j I a) else atomT _ (lit 0)) =
    repE ks (if ex=some j then c 1 else if I<nI d j ∧ a<nA d j I then var (.probability j.val I a) else c 0)
  by_cases oe : ex=some j <;> by_cases ha : I<nI d j ∧ a<nA d j I <;> simp [oe,ha,c,var,rep_atom,pack]

private theorem path_map {d : Data} {β : Type} (f : ℕ → β) (F : V d × (ℚ ⊕ ℕ) → β)
    (he : ∀ (u v : V d) l, (G d).inEdge v=some (u,l) → f v = F (u,l)) (v : V d) :
    (parents d v).map f = ((G d).path v).map F := by
  have hh (n : ℕ) (v : V d) : (TablePaths.chain (g d) n v).map f = ((G d).pathAux n v).map F := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      rw [TablePaths.chain_step,EFG.pathAux]
      cases hv : (G d).inEdge v with
      | none => simp [TablePaths.none_stop _ v hv,TablePaths.chain_end]
      | some p =>
        obtain ⟨u,l⟩ := p
        simp [((TablePaths.some_raw _ hv).2),u.isLt,ih u,he _ _ _ hv]
  rw [← parents_eq,EFG.path,Fintype.card_fin]
  exact (congrArg (fun n => (TablePaths.chain (g d) n v).map f) (WalkTables.size_eq d).symm).trans (hh _ v)

private theorem path_eq {d : Data} (s : Shape d) (ks : List Key) (ex : Option (Fin d.1)) (v : V d) :
    pathE (ks.map pack) d (omitId d ex) v = repE ks (reachExpr (G d) ex v) := by
  simp only [pathE,reachExpr,rep_prod,List.map_map]
  congr 1
  exact path_map _ _ (edge_eq s ks ex) v
end OptCorrEqEFG.SentenceWords
namespace OptCorrEqEFG.SentenceWords
open NashFormula GameTables WalkTables TapeTest Classical
set_option backward.isDefEq.respectTransparency false
private theorem utility_eq {d : Data} (s : Shape d) (i : Fin d.1) (v : V d) (hv : v ∈ leafList (G d)) :
    uval d i v = utility (G d) i v := by
  have hl := (List.mem_filter.mp hv).2
  have hk : (G d).IsLeaf v := by unfold EFG.IsLeaf;cases hv' : (G d).kind v <;> simp [hv'] at hl ⊢
  simp [utility,kind_def,flatKind,(is_leaf s _).mp hk,uval]
private theorem pay_eq {d : Data} (s : Shape d) (ks : List Key) (i : Fin d.1) :
    payE (ks.map pack) d i = repE ks (payoffExpr (G d) i) := by
  rw [payE,payoffExpr,rep_sum,leaves_eq s];simp only [List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro v hv
  change opT 4 (pathE _ d (omitId d none) v) _ = _
  rw [path_eq s ks none,rep_mul,utility_eq s i v hv]
  simp only [c,rep_atom,pack]
private theorem histories_eq {d : Data} (s : Shape d) (i : Fin d.1) :
    hsList d i = histories (G d) i := by simp [hsList,histories,leaves_eq s,List.flatMap_map,hist_eq,Function.comp_def]
private theorem histE_eq {d : Data} (hd : (asThreshold d).Valid) (ks : List Key) (i : Fin d.1) (h : H) :
    histE (ks.map pack) d i h = repE ks (historyExpr (G d) i h) := by
  rw [histE,historyExpr,rep_add,rep_sum,rep_sum,leaves_eq (shape_of hd),fin_map]
  simp only [List.map_map,Function.comp_def]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro v hv
    rw [hist_eq]
    by_cases he : (G d).hist i v=h
    · simp only [he,if_true,rep_mul]
      change opT 4 _ (pathE _ d (omitId d (some i)) v) = _
      rw [path_eq (shape_of hd) ks (some i),utility_eq (shape_of hd) i v hv]
      simp only [c,rep_atom,pack]
    · simp [he,c,rep_atom,pack]
  · congr 1
    apply List.map_congr_left
    intro J _
    rw [atI_eq hd i J J.isLt]
    by_cases he : (G d).infoHist i J=h <;> simp [he,c,var,rep_atom,pack]
private theorem iRows_eq {d : Data} (hd : (asThreshold d).Valid) (ks : List Key) (i : Fin d.1)
    (J : Fin (nI d i)) :
    iRows (ks.map pack) d i J = (infoRows (G d) i J).map (repR ks) := by
  simp only [iRows,infoRows,List.map_cons,List.map_append,List.map_map,Function.comp_def,fin_map,repR,eqRow,leRow,
    rep_sum,var,c,rep_atom,pack,atI_eq hd i J J.isLt]
  rfl
private theorem pRows_eq {d : Data} (hd : (asThreshold d).Valid) (ks : List Key) (i : Fin d.1) :
    pRows (ks.map pack) d i = (playerRows (G d) i).map (repR ks) := by
  simp only [pRows,playerRows,List.map_cons,List.map_append,List.map_map,Function.comp_def,fin_flat,repR,eqRow,leRow,
    var,c,rep_atom,pack,pay_eq (shape_of hd),histories_eq (shape_of hd),histE_eq hd,List.map_flatMap]
  congr 2
  funext J
  exact iRows_eq hd ks i J
private theorem rows_eq {d : Data} (hd : (asThreshold d).Valid) (ks : List Key) :
    allRows (ks.map pack) d = (rows (G d) (asThreshold d).omega (asThreshold d).thr).map (repR ks) := by
  simp only [allRows,rows,List.map_cons,List.map_flatMap,List.map_map,Function.comp_def,fin_map,fin_flat,
    pRows_eq hd,repR,leRow,rep_sum,rep_mul,c,var,rep_atom,pack]
  rfl
private theorem make_eq {d : Data} (hd : (asThreshold d).Valid) :
    makeSentence d = (nashSentence (G d) (asThreshold d).omega (asThreshold d).thr).encode := by
  unfold makeSentence nashSentence
  have hz := rows_eq hd []
  rw [List.map_nil] at hz
  rw [hz,keys_eq]
  dsimp only
  rw [rows_eq hd]
  exact finish_eq _
end OptCorrEqEFG.SentenceWords
namespace OptCorrEqEFG.SentenceWords
open GameTables WalkTables TapeTest NashFormula Turing.MultiTapeTM ComputableTidilyInPolyTime
noncomputable section
variable {γ : Type} {input : γ ↪ Bits}
attribute [local fun_prop] pSize pRecord pPar pParents pHist pnI pnA pplayerB pValWord pAtomT pOpT pMany pNat pPrefix pFrame pBinary pNatTerm pNest
private theorem pInits {h : γ → H} (hh : ComputableTidilyInPolyTime h input eH) :
    ComputableTidilyInPolyTime (fun x => (h x).inits) input (encList eH) := by
  have he (l : H) : l.inits = (List.range (l.length+1)).map (fun j => l.take j) := by
    apply List.ext_getElem
    · simp [List.length_inits]
    · intro j h₁ h₂; simp [List.getElem_inits]
  simp only [he];apply mapWithInput (encA:=encUnary)
  · have hn := (length_list (encPair encUnary encUnary)).comp hh
    fun_prop
  · exact listTakeWithInput (hh.comp (fst _ _)) (snd _ _)
attribute [local fun_prop] pInits
@[local fun_prop] private theorem c_lit {q : γ → ℚ} 
    (hq : ComputableTidilyInPolyTime q input Encoding.encRat)
    : ComputableTidilyInPolyTime (fun x => lit (q x)) input eK := by
  unfold lit
  try dsimp only
  fun_prop
@[local fun_prop] private theorem c_probK {i : γ → ℕ} {I : γ → ℕ} {a : γ → ℕ} 
    (hi : ComputableTidilyInPolyTime i input encUnary)
    (hI : ComputableTidilyInPolyTime I input encUnary)
    (ha : ComputableTidilyInPolyTime a input encUnary)
    : ComputableTidilyInPolyTime (fun x => probK (i x) (I x) (a x)) input eK := by
  unfold probK
  try dsimp only
  fun_prop
@[local fun_prop] private theorem c_payK {i : γ → ℕ} 
    (hi : ComputableTidilyInPolyTime i input encUnary)
    : ComputableTidilyInPolyTime (fun x => payK (i x)) input eK := by
  unfold payK
  try dsimp only
  fun_prop
@[local fun_prop] private theorem c_bdK {i : γ → ℕ} {I : γ → ℕ} 
    (hi : ComputableTidilyInPolyTime i input encUnary)
    (hI : ComputableTidilyInPolyTime I input encUnary)
    : ComputableTidilyInPolyTime (fun x => bdK (i x) (I x)) input eK := by
  unfold bdK
  try dsimp only
  fun_prop
@[local fun_prop] private theorem c_histK {i : γ → ℕ} {h : γ → H} 
    (hi : ComputableTidilyInPolyTime i input encUnary)
    (hh : ComputableTidilyInPolyTime h input eH)
    : ComputableTidilyInPolyTime (fun x => histK (i x) (h x)) input eK := by
  unfold histK
  try dsimp only
  fun_prop
@[local fun_prop] private theorem c_leafB {d : γ → Data} {v : γ → ℕ} 
    (hd : ComputableTidilyInPolyTime d input encData)
    (hv : ComputableTidilyInPolyTime v input encUnary)
    : ComputableTidilyInPolyTime (fun x => leafB (d x) (v x)) input encBool := by
  unfold leafB
  try dsimp only
  apply decide_eq' (encB:=encUnary) <;> fun_prop
@[local fun_prop] private theorem c_ls {d : γ → Data} 
    (hd : ComputableTidilyInPolyTime d input encData)
    : ComputableTidilyInPolyTime (fun x => ls (d x)) input (encList encUnary) := by
  unfold ls
  try dsimp only
  fun_prop
@[local fun_prop] private theorem c_firstI {d : γ → Data} {i : γ → ℕ} {I : γ → ℕ} 
    (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary)
    (hI : ComputableTidilyInPolyTime I input encUnary)
    : ComputableTidilyInPolyTime (fun x => firstI (d x) (i x) (I x)) input encUnary := by
  unfold firstI
  try dsimp only
  fun_prop
@[local fun_prop] private theorem c_atI {d : γ → Data} {i : γ → ℕ} {I : γ → ℕ} 
    (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary)
    (hI : ComputableTidilyInPolyTime I input encUnary)
    : ComputableTidilyInPolyTime (fun x => atI (d x) (i x) (I x)) input eH := by
  unfold atI
  try dsimp only
  fun_prop
@[local fun_prop] private theorem c_uval {d : γ → Data} {i : γ → ℕ} {v : γ → ℕ} 
    (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary)
    (hv : ComputableTidilyInPolyTime v input encUnary)
    : ComputableTidilyInPolyTime (fun x => uval (d x) (i x) (v x)) input Encoding.encRat := by
  unfold uval
  try dsimp only
  apply WalkTables.lookupT 0 _ hi;fun_prop
@[local fun_prop] private theorem c_onEdge {ks : γ → List K} {d : γ → Data} {i : γ → ℕ} {v : γ → ℕ} 
    (hks : ComputableTidilyInPolyTime ks input (encList eK))
    (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary)
    (hv : ComputableTidilyInPolyTime v input encUnary)
    : ComputableTidilyInPolyTime (fun x => onEdge (ks x) (d x) (i x) (v x)) input eE := by
  unfold onEdge
  try dsimp only
  fun_prop
@[local fun_prop] private theorem c_pathE {ks : γ → List K} {d : γ → Data} {i : γ → ℕ} {v : γ → ℕ} 
    (hks : ComputableTidilyInPolyTime ks input (encList eK))
    (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary)
    (hv : ComputableTidilyInPolyTime v input encUnary)
    : ComputableTidilyInPolyTime (fun x => pathE (ks x) (d x) (i x) (v x)) input eE := by
  unfold pathE
  try dsimp only
  fun_prop
@[local fun_prop] private theorem c_payE {ks : γ → List K} {d : γ → Data} {i : γ → ℕ} 
    (hks : ComputableTidilyInPolyTime ks input (encList eK))
    (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary)
    : ComputableTidilyInPolyTime (fun x => payE (ks x) (d x) (i x)) input eE := by
  unfold payE
  try dsimp only
  fun_prop
@[local fun_prop] private theorem c_hsList {d : γ → Data} {i : γ → ℕ} 
    (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary)
    : ComputableTidilyInPolyTime (fun x => hsList (d x) (i x)) input (encList eH) := by
  unfold hsList
  try dsimp only
  fun_prop
@[local fun_prop] private theorem c_histE {ks : γ → List K} {d : γ → Data} {i : γ → ℕ} {h : γ → H} 
    (hks : ComputableTidilyInPolyTime ks input (encList eK))
    (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary)
    (hh : ComputableTidilyInPolyTime h input eH)
    : ComputableTidilyInPolyTime (fun x => histE (ks x) (d x) (i x) (h x)) input eE := by
  unfold histE
  try dsimp only
  fun_prop
@[local fun_prop] private theorem c_iRows {ks : γ → List K} {d : γ → Data} {i : γ → ℕ} {I : γ → ℕ} 
    (hks : ComputableTidilyInPolyTime ks input (encList eK))
    (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary)
    (hI : ComputableTidilyInPolyTime I input encUnary)
    : ComputableTidilyInPolyTime (fun x => iRows (ks x) (d x) (i x) (I x)) input (encList eR) := by
  unfold iRows
  try dsimp only
  fun_prop
@[local fun_prop] private theorem c_pRows {ks : γ → List K} {d : γ → Data} {i : γ → ℕ} 
    (hks : ComputableTidilyInPolyTime ks input (encList eK))
    (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary)
    : ComputableTidilyInPolyTime (fun x => pRows (ks x) (d x) (i x)) input (encList eR) := by
  unfold pRows
  try dsimp only
  fun_prop
@[local fun_prop] private theorem c_allRows {ks : γ → List K} {d : γ → Data} 
    (hks : ComputableTidilyInPolyTime ks input (encList eK))
    (hd : ComputableTidilyInPolyTime d input encData)
    : ComputableTidilyInPolyTime (fun x => allRows (ks x) (d x)) input (encList eR) := by
  unfold allRows
  try dsimp only
  fun_prop
@[local fun_prop] private theorem c_rowWord {r : γ → R} 
    (hr : ComputableTidilyInPolyTime r input eR)
    : ComputableTidilyInPolyTime (fun x => rowWord (r x)) input encBits := by
  unfold rowWord
  try dsimp only
  fun_prop
@[local fun_prop] private theorem c_pinWord {ks : γ → List K} {q : γ → ℚ} 
    (hks : ComputableTidilyInPolyTime ks input (encList eK))
    (hq : ComputableTidilyInPolyTime q input Encoding.encRat)
    : ComputableTidilyInPolyTime (fun x => pinWord (ks x) (q x)) input encBits := by
  unfold pinWord
  try dsimp only
  have hn := ComputableInPolyTime.rat_num.tidy.comp hq
  have hd := ComputableInPolyTime.rat_den.tidy.comp hq
  have ha := intBin_natAbs.comp hn
  have hb := intBin_isNeg.comp hn
  fun_prop
@[local fun_prop] private theorem c_keysOf {rs : γ → List R} 
    (hrs : ComputableTidilyInPolyTime rs input (encList eR))
    : ComputableTidilyInPolyTime (fun x => keysOf (rs x)) input (encList eK) := by
  unfold keysOf
  try dsimp only
  fun_prop
@[local fun_prop] private theorem c_finish {ks : γ → List K} {rs : γ → List R} 
    (hks : ComputableTidilyInPolyTime ks input (encList eK))
    (hrs : ComputableTidilyInPolyTime rs input (encList eR))
    : ComputableTidilyInPolyTime (fun x => finish (ks x) (rs x)) input encBits := by
  unfold finish
  try dsimp only
  fun_prop
@[local fun_prop] private theorem c_makeSentence {d : γ → Data} 
    (hd : ComputableTidilyInPolyTime d input encData)
    : ComputableTidilyInPolyTime (fun x => makeSentence (d x)) input encBits := by
  unfold makeSentence
  try dsimp only
  fun_prop
end
end OptCorrEqEFG.SentenceWords

open OptCorrEqEFG OptCorrEqEFG.GameTables OptCorrEqEFG.NashFormula OptCorrEqEFG.SentenceWords Turing.MultiTapeTM in
theorem solution :
    ∃ compile : Data → List Bool, ComputableTidilyInPolyTime compile encData encBits ∧
      ∀ d : Data, (asThreshold d).Valid →
        compile d = (nashSentence (asThreshold d).game.toEFG (asThreshold d).omega (asThreshold d).thr).encode := ⟨makeSentence,c_makeSentence ComputableTidilyInPolyTime.id',fun _ hd => make_eq hd⟩
