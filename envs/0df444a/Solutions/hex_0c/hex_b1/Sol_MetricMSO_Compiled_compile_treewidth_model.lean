-- Prove2me | solution 1 for MetricMSO.Compiled.compile_treewidth_model
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T12:01:16.200918+00:00
-- url     : https://prove2.me/submissions/4fb625c4-5dd9-476c-8f11-3f2dad24d821

import Definitions.hex_98.hex_be.Def_BinaryTreeAutomata_ExplicitAutomata
import Definitions.hex_f1.hex_1f.Def_BinaryTreeAutomata_Optimum
import Definitions.hex_b3.hex_b4.Def_BinaryTreeAutomata_PostfixTables
import Definitions.hex_98.hex_fa.Def_BinaryTreeAutomata_RelationalTerms
import Definitions.hex_33.hex_b9.Def_BinaryTreeAutomata_SetQueries
import Definitions.hex_73.hex_a6.Def_BinaryTreeAutomata_WeightedMarkings
import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
import Definitions.hex_a4.hex_34.Def_Lax689794_GraphWords
import Definitions.hex_95.hex_02.Def_MetricMSO_CompiledMachines
import Definitions.hex_da.hex_71.Def_MetricMSO_CompiledModel
import Definitions.hex_4b.hex_f1.Def_MetricMSO_Formula
import Definitions.hex_b6.hex_ce.Def_MetricMSO_IsCMSO1
import Definitions.hex_58.hex_2e.Def_MetricMSO_IsFormulaIn
import Definitions.hex_17.hex_e1.Def_MetricMSO_MembershipMask
import Definitions.hex_3b.hex_82.Def_MetricMSO_Sat
import Definitions.hex_37.hex_db.Def_MetricMSO_encodeInput
import Definitions.hex_08.hex_9c.Def_OAILP_QF_BitStackAdder
import Definitions.hex_0f.hex_0f.Def_OAILP_QF_BitStackBasicProcedures
import Definitions.hex_75.hex_9e.Def_OAILP_QF_BitStackBooleans
import Definitions.hex_a6.hex_14.Def_OAILP_QF_BitStackChoice
import Definitions.hex_4d.hex_02.Def_OAILP_QF_BitStackDivision
import Definitions.hex_a4.hex_ab.Def_OAILP_QF_BitStackIntegers
import Definitions.hex_ed.hex_95.Def_OAILP_QF_BitStackWords
import Mathlib
import Theorems.hex_f7.hex_fe.Thm_BinaryTM2_compose_outputs_within
import Theorems.hex_02.hex_6a.Thm_BinaryTM2_run_bitstack_procedure
import Theorems.hex_19.hex_b5.Thm_BinaryTM2_run_dialogue_with_partial_subroutine
import Theorems.hex_ce.hex_de.Thm_BinaryTM2_self_delimiting_arithmetic_codecs
import Theorems.hex_8b.hex_f4.Thm_MetricMSO_Archive_tree_decomposition_machine

section CourcelleNumericTables

-- CourcelleNumericTables
namespace BinaryTreeAutomata.Numeric
open Automaton

/-- A table for one binary operation label and a numbered family of possible leaves.
The states carry natural codes. Their order is retained when tables are materialized. -/
abbrev Data := List ℕ × List ℕ × List (List ℕ) × List Bool
namespace Data
def states (d : Data) := d.1
def leaf (d : Data) (i : ℕ) := (d.2.1[i]?).getD 0
def node (d : Data) (a b : ℕ) := (((d.2.2.1[d.states.idxOf b]?).getD [])[d.states.idxOf a]?).getD 0
def accepts (d : Data) (x : ℕ) := (d.2.2.2[d.states.idxOf x]?).getD false

def make (states : List ℕ) (n : ℕ) (leaf : ℕ → ℕ) (node : ℕ → ℕ → ℕ) (accept : ℕ → Bool) : Data :=
  (states,(List.range n).map leaf, states.map (fun y => states.map (fun x => node x y)), states.map accept)

private theorem column {α : Type} (f : ℕ → α) (xs : List ℕ) (i : ℕ) (hi : i∈xs) :
    ((xs.map f)[xs.idxOf i]?) = some (f i) := by rw [List.getElem?_map,List.getElem?_idxOf hi]; rfl

theorem make_leaf (s : List ℕ) (n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (h : ℕ → Bool) {i : ℕ} (hi : i<n) :
    leaf (make s n f g h) i = f i := by simp [leaf,make,hi]

theorem make_node (s : List ℕ) (n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (h : ℕ → Bool) {i j : ℕ} (hi : i∈s) (hj : j∈s) :
    node (make s n f g h) i j = g i j := by
  change ((((s.map (fun y => s.map (fun x => g x y)))[s.idxOf j]?).getD [])[s.idxOf i]?).getD 0 = _
  rw [column _ s j hj]; change ((s.map (fun x => g x j))[s.idxOf i]?).getD 0 = _
  rw [column _ s i hi]; rfl

theorem make_accept (s : List ℕ) (n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (h : ℕ → Bool) {i : ℕ} (hi : i∈s) :
    accepts (make s n f g h) i = h i := by
  change ((s.map h)[s.idxOf i]?).getD false = _
  rw [column _ s _ hi]; rfl

end Data
variable {L B : Type}

structure Represents (d : Data) (A : Automaton L B) (labels : ℕ → L) (op : B) (n : ℕ)
    (code : A.State → ℕ) : Prop where
  inj : Function.Injective code
  states : Data.states d = A.states.map code
  atLeaf : ∀ i<n, Data.leaf d i = code (A.atLeaf (labels i))
  atNode : ∀ p q, Data.node d (code p) (code q) = code (A.atNode op p q)
  accept : ∀ q, Data.accepts d (code q) = A.accept q

variable {d : Data} {A : Automaton L B} {labels : ℕ → L} {op : B} {n : ℕ} {code : A.State → ℕ}
theorem Represents.mem (r : Represents d A labels op n code) (s : A.State) : code s ∈ Data.states d :=
  r.states ▸ List.mem_map.mpr ⟨s,A.complete s,rfl⟩

theorem make_represents (A : Automaton L B) (labels : ℕ → L) (op : B) (n : ℕ)
    (code : A.State → ℕ) (inj : Function.Injective code) (s : List ℕ) (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (h : ℕ → Bool)
    (hs : s=A.states.map code) (hf : ∀ i<n, f i = code (A.atLeaf (labels i)))
    (hg : ∀ x y, g (code x) (code y) = code (A.atNode op x y)) (hh : ∀ x, h (code x) = A.accept x) :
    Represents (Data.make s n f g h) A labels op n code := by
  have mem (v : A.State) : code v ∈ s := hs ▸ List.mem_map.mpr ⟨v,A.complete v,rfl⟩
  exact ⟨inj,hs,fun i hi => (Data.make_leaf _ _ _ _ _ hi).trans (hf i hi),
    fun x y => (Data.make_node _ _ _ _ _ (mem x) (mem y)).trans (hg x y),fun x => (Data.make_accept _ _ _ _ _ (mem x)).trans (hh x)⟩

def neg (d : Data) : Data := (d.1,d.2.1,d.2.2.1,(Data.states d).map fun x => !(Data.accepts d x))

theorem Represents.neg (r : Represents d A labels op n code) :
    Represents (Numeric.neg d) A.compl labels op n code := by
  refine ⟨r.inj,r.states,r.atLeaf,r.atNode,?_⟩
  intro s
  change (((Data.states d).map (fun x => !(Data.accepts d x)))[(Data.states d).idxOf (code s)]?).getD false = _
  rw [List.getElem?_map,List.getElem?_idxOf (r.mem s)]
  exact congrArg Bool.not (r.accept s)

def product (n : ℕ) (d e : Data) : Data := Data.make
  ((Data.states d).flatMap fun x => (Data.states e).map (Nat.pair x)) n
  (fun i => Nat.pair (Data.leaf d i) (Data.leaf e i))
  (fun x y => Nat.pair (Data.node d x.unpair.1 y.unpair.1) (Data.node e x.unpair.2 y.unpair.2))
  (fun x => Data.accepts d x.unpair.1 && Data.accepts e x.unpair.2)

theorem Represents.product {e : Data} {C : Automaton L B} {codeC : C.State → ℕ}
    (p : Represents d A labels op n code) (q : Represents e C labels op n codeC) :
    Represents (Numeric.product n d e) (A.intersect C) labels op n (fun s => Nat.pair (code s.1) (codeC s.2)) := by
  apply make_represents
  · rintro ⟨a,b⟩ ⟨c,e⟩ h
    have z := congrArg Nat.unpair h
    simp only [Nat.unpair_pair,Prod.mk.injEq] at z
    exact Prod.ext (p.inj z.1) (q.inj z.2)
  · rw [p.states,q.states]
    simp [Automaton.intersect,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  · intro i hi; rw [p.atLeaf i hi,q.atLeaf i hi]; rfl
  · rintro ⟨a,b⟩ ⟨c,e⟩; simp [Nat.unpair_pair,p.atNode,q.atNode,Automaton.intersect]
  · rintro ⟨a,b⟩; simp [Nat.unpair_pair,p.accept,q.accept,Automaton.intersect]

end BinaryTreeAutomata.Numeric

end CourcelleNumericTables

section CourcelleNumericPowerset

-- CourcelleNumericPowerset
namespace BinaryTreeAutomata.Numeric
open Encodable

/-- Canonical characteristic word in the supplied state order; repeated states have
repeated equal bits and require no uniqueness premise on the enumeration. -/
def pack (dom selected : List ℕ) := encode (dom.map (fun x => decide (x∈selected)))

def unpack (dom : List ℕ) (s : ℕ) :=
  let flags := (decode (α:=List Bool) s).getD []
  dom.filter (fun x => (flags[dom.idxOf x]?).getD false)

theorem unpack_pack (dom selected : List ℕ) :
    unpack dom (pack dom selected) = dom.filter (fun x => decide (x∈selected)) := by
  unfold unpack pack
  rw [encodek]
  apply List.filter_congr
  intro x hx
  rw [Option.getD_some,List.getElem?_map,List.getElem?_idxOf hx]
  rfl

theorem pack_congr {dom x y : List ℕ} (h : ∀ j∈dom, j∈x ↔ j∈y) : pack dom x = pack dom y := by
  unfold pack; congr 1; apply List.map_congr_left
  intro j hj; apply Bool.eq_iff_iff.mpr; simpa using h j hj

variable {S : Type} [DecidableEq S]

noncomputable def setCode (dom : List S) (enc : S → ℕ) (s : Finset S) :=
  pack (dom.map enc) (s.toList.map enc)

theorem setCode_mem (dom : List S) (enc : S → ℕ) (full : ∀ q, q∈dom) (s : Finset S) (x : ℕ) :
    x ∈ unpack (dom.map enc) (setCode dom enc s) ↔ ∃ q∈s, enc q=x := by
  simp only [setCode,unpack_pack,List.mem_filter,List.mem_map,decide_eq_true_eq,Finset.mem_toList]
  exact ⟨And.right,fun h => ⟨by obtain ⟨q,_,hq⟩ := h; exact ⟨q,full q,hq⟩,h⟩⟩

theorem setCode_injective (dom : List S) {enc : S → ℕ} (full : ∀ q,q∈dom) (inj : Function.Injective enc) :
    Function.Injective (setCode dom enc) := by
  intro s t h
  ext a
  have hs := setCode_mem dom enc full s (enc a)
  have ht := setCode_mem dom enc full t (enc a)
  rw [h] at hs
  constructor
  · intro ha
    obtain ⟨q,hq,eq⟩ := ht.mp (hs.mpr ⟨a,ha,rfl⟩)
    exact inj eq ▸ hq
  · intro ha
    obtain ⟨q,hq,eq⟩ := hs.mp (ht.mpr ⟨a,ha,rfl⟩)
    exact inj eq ▸ hq

theorem pack_as_set {dom : List S} {enc : S → ℕ} (selected : List ℕ) (target : Finset S)
    (h : ∀ v, v∈selected ↔ ∃ q∈target, enc q=v) :
    pack (dom.map enc) selected = setCode dom enc target :=
  pack_congr (fun j _ => by simpa only [List.mem_map,Finset.mem_toList] using h j)

def powerset (n : ℕ) (d : Data) : Data :=
  let u := Data.states d
  Data.make (u.sublists.map (pack u)) n
    (fun i => pack u [Data.leaf d (2*i),Data.leaf d (2*i+1)])
    (fun x y => pack u ((unpack u x).flatMap fun a => (unpack u y).map fun b => Data.node d a b))
    (fun x => (unpack u x).any (Data.accepts d))

def doubleLabel {L : Type} (lab : ℕ → L) (i : ℕ) := (lab (i/2),decide (i%2=1))

variable {L B : Type} {A : Automaton (L × Bool) B} {labels : ℕ → L} {op : B} {n : ℕ} {d : Data} {enc : A.State → ℕ}
theorem Represents.powerset (r : Represents d A (doubleLabel labels) op (2*n) enc) :
    Represents (Numeric.powerset n d) A.project labels op n (setCode A.states enc) := by
  apply make_represents
  · exact setCode_injective _ A.complete r.inj
  · rw [r.states,List.sublists_map,List.map_map]
    change (A.states.sublists.map _) = (A.states.sublists.map List.toFinset).map _
    rw [List.map_map]; apply List.map_congr_left
    intro s _
    apply pack_as_set
    intro j; simp
  · intro i hi
    rw [r.states,r.atLeaf (2*i) (by omega),r.atLeaf (2*i+1) (by omega)]
    apply pack_as_set
    intro x
    simp [doubleLabel,Automaton.project,show (2*i+1)/2=i by omega] <;> aesop
  · intro p q
    change Finset A.State at p q
    rw [r.states]
    apply pack_as_set
    intro v
    simp only [List.mem_flatMap,List.mem_map,setCode_mem A.states enc A.complete p,setCode_mem A.states enc A.complete q]
    change _ ↔ ∃ b∈Finset.image (fun z : A.State × A.State => A.atNode op z.1 z.2) (p ×ˢ q),enc b=v
    constructor
    · rintro ⟨a,⟨s,hs,rfl⟩,b,⟨t,ht,rfl⟩,eq⟩
      exact ⟨_,Finset.mem_image.mpr ⟨(s,t),Finset.mem_product.mpr ⟨hs,ht⟩,rfl⟩,(r.atNode s t).symm.trans eq⟩
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨⟨s,t⟩,mem,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hs,ht⟩ := Finset.mem_product.mp mem
      exact ⟨_,⟨s,hs,rfl⟩,_,⟨t,ht,rfl⟩,r.atNode s t⟩
  · intro p; change Finset A.State at p; apply Bool.eq_iff_iff.mpr
    rw [r.states]
    change (unpack (A.states.map enc) (setCode A.states enc p)).any (Data.accepts d) = true ↔ decide (∃ q∈p,A.accept q=true)=true
    simp only [List.any_eq_true,setCode_mem A.states enc A.complete p,decide_eq_true_eq]
    constructor
    · rintro ⟨q,⟨s,hs,rfl⟩,h⟩; exact ⟨s,hs,(r.accept s) ▸ h⟩
    · rintro ⟨s,hs,h⟩; exact ⟨_,⟨s,hs,rfl⟩,(r.accept s).trans h⟩

end BinaryTreeAutomata.Numeric

end CourcelleNumericPowerset

section UniformPostfixTreeAutomaton

-- UniformPostfixTreeAutomaton
namespace BinaryTreeAutomata
open TableTree

namespace Postfix

private inductive Mode | scan | leafValue | findRow | skipRow | findCell | skipCell | copyCell | rest
  deriving DecidableEq

private instance : Fintype Mode := Fintype.ofList [.scan,.leafValue,.findRow,.skipRow,.findCell,.skipCell,.copyCell,.rest]
  (by intro x; cases x <;> simp)

private inductive Action where
  | keep (next : Mode)
  | push (bit : Bool) (next : Mode)
  | select (keepZero : Bool) (hit skip : Mode)

private def instruction : Mode → Token → Action
  | .scan, .leaf => .push false .leafValue
  | .scan, .branch => .keep .findRow
  | .leafValue, .mark => .push true .leafValue
  | .leafValue, .blockEnd => .keep .scan
  | .findRow, .row => .select false .findCell .skipRow
  | .skipRow, .rowEnd => .keep .findRow
  | .findCell, .cell => .select true .copyCell .skipCell
  | .skipCell, .cellEnd => .keep .findCell
  | .copyCell, .mark => .push true .copyCell
  | .copyCell, .cellEnd => .keep .rest
  | .rest, .blockEnd => .keep .scan
  | m, _ => .keep m

private abbrev Stack := List Bool
private def Action.exec : Action → Stack → Mode × Stack
  | .keep m, s => (m,s)
  | .push b m, s => (m,b::s)
  | .select keepZero hit skip, s =>
    if s.headD false then (skip,s.tail)
    else (hit, if keepZero then false :: s.tail else s.tail)

private def step (c : Mode × Stack) (t : Token) : Mode × Stack :=
  (instruction c.1 t).exec c.2

private def run (xs : List Token) (m : Mode) (s : Stack) : Mode × Stack :=
  xs.foldl step (m,s)

private lemma run_append {a b : List Token} {m n : Mode} {v w : Stack}
    (h : run a m v = (n,w)) : run (a ++ b) m v = run b n w := by
  unfold run at *
  rw [List.foldl_append,h]

private lemma run_ignores (xs : List Token) (m : Mode) (s : Stack)
    (h : ∀ t ∈ xs, instruction m t = .keep m) : run xs m s = (m,s) := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    have ht := h t (by simp)
    simpa [run, step, ht, Action.exec] using ih (fun a ha => h a (by simp [ha]))

private lemma run_marks (n : ℕ) (m : Mode) (s : Stack)
    (h : instruction m .mark = .push true m) :
    run (List.replicate n .mark) m s = (m,List.replicate n true ++ s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change run (List.replicate n .mark) ((instruction m .mark).exec s).1
      ((instruction m .mark).exec s).2 = _
    rw [h]
    change run _ m (true :: s) = _
    rw [ih, List.replicate_succ']
    simp

private lemma skip_cell_payload {m : Mode}
    (hm : m = .skipRow ∨ m = .rest) (q : ℕ) (s : Stack) :
    run (cellTokens q) m s = (m,s) := by
  apply run_ignores
  intro t ht
  rcases hm with rfl | rfl <;> cases t <;> simp_all [cellTokens, instruction]

private lemma skip_cells {m : Mode}
    (hm : m = .skipRow ∨ m = .rest) (r : List ℕ) (s : Stack) :
    run (r.flatMap cellTokens) m s = (m,s) := by
  induction r with
  | nil => rfl
  | cons q r ih =>
    rw [List.flatMap_cons, run_append (skip_cell_payload hm q s), ih]

private lemma skip_suffix_rows (tab : List (List ℕ)) (s : Stack) :
    run (tab.flatMap rowTokens) .rest s = (.rest,s) := by
  induction tab with
  | nil => rfl
  | cons row tab ih =>
    have hr : run (rowTokens row) .rest s = (.rest,s) := by
      change run (row.flatMap cellTokens ++ [.rowEnd]) .rest s = _
      rw [run_append (skip_cells (Or.inr rfl) row s)]
      rfl
    rw [List.flatMap_cons,run_append hr,ih]

private lemma find_cell (r : List ℕ) {i q : ℕ} (hq : r[i]? = some q) (s : Stack) :
    run (r.flatMap cellTokens) .findCell (stateWord i ++ s) = (.rest,stateWord q ++ s) := by
  induction r generalizing i with
  | nil => simp at hq
  | cons a r ih =>
    cases i with
    | zero =>
      have ha : a = q := by simpa using hq
      subst q
      have first : run (cellTokens a) .findCell (stateWord 0 ++ s) = (.rest,stateWord a ++ s) := by
        change run (List.replicate a .mark ++ [.cellEnd]) .copyCell (false::s) = _
        rw [run_append (run_marks a .copyCell (false::s) rfl)]
        simp [run,step,instruction,Action.exec,stateWord,List.append_assoc]
      rw [List.flatMap_cons,run_append first,skip_cells (Or.inr rfl)]
    | succ i =>
      have first : run (cellTokens a) .findCell (stateWord (i+1) ++ s) = (.findCell,stateWord i ++ s) := by
        have old : stateWord (i+1) ++ s = true :: (stateWord i ++ s) := by
          simp [stateWord,List.replicate_succ]
        rw [old]
        change run (List.replicate a .mark ++ [.cellEnd]) .skipCell (stateWord i ++ s) = _
        have skip : run (List.replicate a .mark) .skipCell (stateWord i ++ s) =
            (.skipCell,stateWord i ++ s) := by
          apply run_ignores
          intro t ht
          have he := List.eq_of_mem_replicate ht
          subst t
          rfl
        rw [run_append skip]
        rfl
      rw [List.flatMap_cons,run_append first,ih (by simpa using hq)]

private lemma find_row (tab : List (List ℕ)) {i j q : ℕ} {row : List ℕ}
    (hr : tab[j]? = some row) (hq : row[i]? = some q) (s : Stack) :
    run (tab.flatMap rowTokens) .findRow (stateWord j ++ (stateWord i ++ s)) =
      (.rest,stateWord q ++ s) := by
  induction tab generalizing j with
  | nil => simp at hr
  | cons a tab ih =>
    cases j with
    | zero =>
      have ha : a = row := by simpa using hr
      subst a
      have first : run (rowTokens row) .findRow (stateWord 0 ++ (stateWord i ++ s)) =
          (.rest,stateWord q ++ s) := by
        change run (row.flatMap cellTokens ++ [.rowEnd]) .findCell (stateWord i ++ s) = _
        rw [run_append (find_cell row hq s)]
        rfl
      rw [List.flatMap_cons,run_append first,skip_suffix_rows]
    | succ j =>
      have first : run (rowTokens a) .findRow (stateWord (j+1) ++ (stateWord i ++ s)) =
          (.findRow,stateWord j ++ (stateWord i ++ s)) := by
        have old : stateWord (j+1) = true :: stateWord j := by simp [stateWord,List.replicate_succ]
        rw [old]
        change run (a.flatMap cellTokens ++ [.rowEnd]) .skipRow (stateWord j ++ (stateWord i ++ s)) = _
        rw [run_append (skip_cells (Or.inl rfl) a _)]
        rfl
      rw [List.flatMap_cons,run_append first,ih (by simpa using hr)]

private theorem run_tree {t : TableTree} {q : ℕ} (h : t.Evaluates q) (s : Stack) :
    run t.tokens .scan s = (.scan,stateWord q ++ s) := by
  induction h generalizing s with
  | leaf q =>
    change run (List.replicate q .mark ++ [.blockEnd]) .leafValue (false::s) = _
    rw [run_append (run_marks q .leafValue (false::s) rfl)]
    simp [run,step,instruction,Action.exec,stateWord,List.append_assoc]
  | @branch l r i j q row tab _ _ hr hq il ir =>
    rw [TableTree.tokens, List.append_assoc, run_append (il s), run_append (ir _)]
    change run (tab.flatMap rowTokens ++ [.blockEnd]) .findRow (stateWord j ++ (stateWord i ++ s)) = _
    rw [run_append (find_row tab hr hq s)]
    rfl

open Turing

private abbrev Register := Option Bool
private abbrev Stmt := TM2.Stmt (fun _ : Bool => Bool) Mode Register

private def jump (m : Mode) : Stmt := .load (fun _ => none) (.goto (fun _ => m))

private def nativeAction : Action → Stmt
  | .keep m => jump m
  | .push b m => .push true (fun _ => b) (jump m)
  | .select keepZero hit skip =>
    .pop true (fun _ b => b) (.branch (fun b => b.getD false)
      (jump skip) (if keepZero then .push true (fun _ => false) (jump hit) else jump hit))

private def readBit (lo hi : Stmt) : Stmt :=
  .pop false (fun _ b => b) (.branch (fun b => b.getD false) hi lo)

private def program (m : Mode) : Stmt :=
  let go := fun t => nativeAction (instruction m t)
  .pop false (fun _ b => b) (.branch Option.isSome
    (.branch (fun b => b.getD false)
      (readBit (readBit (go .rowEnd) (go .blockEnd)) (readBit (go .row) (go .cell)))
      (readBit (readBit (go .leaf) (go .branch)) (readBit (go .mark) (go .cellEnd))))
    .halt)

private def machine : TM2ComputableAux Bool Bool where
  tm := { k₀ := false, k₁ := true, Γ := fun _ => Bool, Λ := Mode, main := .scan,
          σ := Register, initialState := none, m := program }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

private def tapeData (input work : Stack) : Bool → List Bool
  | false => input
  | true => work

@[simp] private theorem readInput (i w : Stack) : tapeData i w false = i := rfl
@[simp] private theorem readWork (i w : Stack) : tapeData i w true = w := rfl

@[simp] private theorem onInput (input work new : Stack) :
    Function.update (tapeData input work) false new = tapeData new work := by
  funext b; cases b <;> rfl

@[simp] private theorem onWork (input work new : Stack) :
    Function.update (tapeData input work) true new = tapeData input new := by
  funext b; cases b <;> rfl

private def cfg (m : Option Mode) (input work : Stack) : machine.tm.Cfg :=
  ⟨m,none,tapeData input work⟩

private def next (o : Option machine.tm.Cfg) := o.bind machine.tm.step

private theorem nativeAction_step (a : Action) (reg : Register) (input work : Stack) :
    TM2.stepAux (nativeAction a) reg (tapeData input work) =
      cfg (some (a.exec work).1) input (a.exec work).2 := by
  cases a with
  | keep => rfl
  | push b m => simp [nativeAction,Action.exec,jump,TM2.stepAux,cfg] <;> rfl
  | select keepZero hit skip =>
    cases keepZero <;> cases work with
    | nil => simp [nativeAction,Action.exec,jump,TM2.stepAux,cfg] <;> rfl
    | cons b bs => cases b <;> simp [nativeAction,Action.exec,jump,TM2.stepAux,cfg] <;> rfl

private theorem step_token (m : Mode) (t : Token) (input w : Stack) :
    next (some (cfg (some m) (t.bits ++ input) w)) =
      some (cfg (some (step (m,w) t).1) input (step (m,w) t).2) := by
  change some (TM2.stepAux (program m) none (tapeData (t.bits ++ input) w)) = _
  cases t <;> simp [program,readBit,Token.bits,TM2.stepAux,step,nativeAction_step] <;> rfl

private theorem finish (s : Stack) :
    next (some (cfg (some .scan) [] s)) = some (cfg none [] s) := by
  change some (TM2.stepAux (program .scan) none (tapeData [] s)) = _
  simp [program,TM2.stepAux,cfg] <;> rfl

private lemma run_native (xs : List Token) (m : Mode) (w suffix : Stack) :
    next^[xs.length] (some (cfg (some m) (xs.flatMap Token.bits ++ suffix) w)) =
      some (cfg (some (run xs m w).1) suffix (run xs m w).2) := by
  induction xs generalizing m w with
  | nil => rfl
  | cons t xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc, step_token, ih]
    rfl

private lemma initial (input : Stack) : initList machine.tm input = cfg (some .scan) input [] := by
  unfold initList cfg
  congr 1
  funext b; cases b <;> rfl

private lemma finalCfg (out : Stack) : haltList machine.tm out = cfg none [] out := by
  unfold haltList cfg
  congr 1
  funext b; cases b <;> rfl

/-- The same machine evaluates every finite transition table. All of its stack alphabets are
Boolean. Its only nonempty final stack contains the unary representation of the root state. -/
theorem eval_postfix_tables :
    ∃ M : Turing.TM2ComputableAux Bool Bool, (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ (t : TableTree) (q : ℕ), t.Evaluates q →
        HMBinPacking.OutputsWithin M t.encode (stateWord q) (t.tokens.length + 1) := by
  refine ⟨machine, (fun _ => inferInstanceAs (Finite Bool)), ?_⟩
  intro t q h
  have st := run_native t.tokens .scan [] []
  rw [run_tree h []] at st
  simp only [List.append_nil] at st
  refine ⟨⟨⟨t.tokens.length+1,?_⟩,le_rfl⟩⟩
  have hi : initList machine.tm (t.encode.map machine.inputAlphabet.symm) = cfg (some .scan) t.encode [] :=
    (congrArg (fun v : Stack => initList machine.tm v) (List.map_id t.encode)).trans (initial _)
  have ho : haltList machine.tm ((stateWord q).map machine.outputAlphabet.symm) = cfg none [] (stateWord q) :=
    (congrArg (fun v : Stack => haltList machine.tm v) (List.map_id (stateWord q))).trans (finalCfg _)
  change next^[t.tokens.length+1] (some (initList machine.tm _)) = some (haltList machine.tm _)
  rw [hi,ho,Function.iterate_succ_apply',TableTree.encode,st,finish]

end Postfix
end BinaryTreeAutomata

end UniformPostfixTreeAutomaton

section UniformTreeAutomatonAcceptance

-- UniformTreeAutomatonAcceptance
namespace BinaryTreeAutomata
namespace Automaton

open TableTree
open OAI.ExactQuantumFactoring.BitStackProgram

private lemma mapped_state {L B α : Type} (A : Automaton L B) (f : A.State → α) (s : A.State) :
    (A.states.map f)[A.states.idxOf s]? = some (f s) := by
  rw [List.getElem?_map, List.getElem?_idxOf (A.complete s)]
  rfl

private theorem eval_tables {L B : Type} (A : Automaton L B) (t : Term L B) :
    (A.tables t).Evaluates (A.states.idxOf (A.eval t)) := by
  induction t with
  | leaf => exact .leaf _
  | node b l r il ir =>
    apply TableTree.Evaluates.branch il ir
    · exact mapped_state A _ _
    · exact mapped_state A _ _

private theorem eval_accepting {L B : Type} (A : Automaton L B) (t : Term L B) :
    (A.acceptingTables t).Evaluates (A.accept (A.eval t)).toNat := by
  apply TableTree.Evaluates.branch (eval_tables A t) (.leaf 0) rfl
  exact mapped_state A _ _

private lemma length_flatMap_bound {α β : Type} (xs : List α) (f : α → List β) (m : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ m) : (xs.flatMap f).length ≤ xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun x hx => h x (by simp [hx]))
    simpa [List.flatMap_cons,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add a b

private theorem row_bound (row : List ℕ) (k : ℕ) (h : ∀ p ∈ row, p ≤ k) :
    (rowTokens row).length ≤ row.length*(k+2)+2 := by
  have hc := length_flatMap_bound row cellTokens (k+2) (by
    intro p hp
    simpa [cellTokens, Nat.add_assoc] using Nat.add_le_add_right (h p hp) 2)
  simp only [rowTokens,List.length_cons,List.length_append,List.length_nil]
  omega

private theorem table_bound {L B : Type} (A : Automaton L B) (b : B) :
    ((A.transitionTable b).flatMap rowTokens).length ≤
      A.states.length * (A.states.length*(A.states.length+2)+2) := by
  let k := A.states.length
  have h := length_flatMap_bound (A.transitionTable b) rowTokens (k*(k+2)+2) (by
    intro row hr
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
    apply (row_bound _ k ?_).trans
    · simp [k]
    · intro p hp
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
      exact Nat.le_of_lt (List.idxOf_lt_length_of_mem (A.complete _)))
  simpa [transitionTable,k] using h

private theorem tables_bound {L B : Type} (A : Automaton L B) (t : Term L B) :
    (A.tables t).tokens.length ≤ 4 * (A.states.length+1)^3 * t.nodes := by
  induction t with
  | leaf a =>
    have h := List.idxOf_lt_length_of_mem (A.complete (A.atLeaf a))
    simp [tables, TableTree.tokens, Term.nodes]
    nlinarith [Nat.zero_le A.states.length, Nat.zero_le (A.states.length^2),
      Nat.zero_le (A.states.length^3)]
  | node b l r il ir =>
    have h := table_bound A b
    simp only [tables,TableTree.tokens,List.length_append,List.length_cons,List.length_singleton,List.length_nil,Term.nodes]
    nlinarith [Nat.zero_le A.states.length, Nat.zero_le (A.states.length^2), Nat.zero_le (A.states.length^3)]

private theorem accepting_bound {L B : Type} (A : Automaton L B) (t : Term L B) :
    (A.acceptingTables t).tokens.length ≤ 16*(A.states.length+1)^3*(t.nodes+1) := by
  have ht := tables_bound A t
  let row := A.states.map fun x => (A.accept x).toNat
  have hr := row_bound row 1 (by
    intro p hp
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    cases A.accept a <;> decide)
  have hl : row.length = A.states.length := by simp [row]
  change ((A.tables t).tokens ++ (TableTree.leaf 0).tokens ++
    (Token.branch :: ([row].flatMap rowTokens ++ [Token.blockEnd]))).length ≤ _
  simp only [TableTree.tokens, List.replicate_zero, List.nil_append, List.length_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons, List.length_nil]
  nlinarith [Nat.zero_le A.states.length, Nat.zero_le (A.states.length^2),
    Nat.zero_le (A.states.length^3), Nat.zero_le (A.states.length^3*t.nodes),
    Nat.zero_le (A.states.length^2*t.nodes), Nat.zero_le (A.states.length*t.nodes)]

/-- A single machine accepts every explicit leaf-labelled, binary bottom-up automaton.
The bound accounts for all row and cell scans on the public three-bit token format. -/
theorem uniform_acceptance_machine :
    ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ (L B : Type) (A : Automaton L B) (t : Term L B),
      HMBinPacking.OutputsWithin M (A.acceptingTables t).encode [A.accept (A.eval t)]
        (32 * (A.states.length+1)^3 * (t.nodes+1)) := by
  obtain ⟨E, _, hE⟩ := Postfix.eval_postfix_tables
  obtain ⟨H,hH⟩ := BinaryTM2.run_bitstack_procedure Procedure.head
  obtain ⟨M,hM⟩ := BinaryTM2.compose_outputs_within E H
  refine ⟨M,?_⟩
  intro L B A t
  let T := A.acceptingTables t
  let b := A.accept (A.eval t)
  have h₁ := hE T b.toNat (eval_accepting A t)
  have hd : (stateWord b.toNat).headD false = b := by cases b <;> rfl
  have hl : (stateWord b.toNat).length ≤ 2 := by cases b <;> decide
  have h₂ : HMBinPacking.OutputsWithin H (stateWord b.toNat) [b] (2*(stateWord b.toNat).length+4) := by
    have hh : HMBinPacking.OutputsWithin H (stateWord b.toNat) [(stateWord b.toNat).headD false]
        (2*(stateWord b.toNat).length+4) := by
      simpa [Procedure.head, Procedure.boolCode,Nat.add_assoc] using hH (stateWord b.toNat)
    rwa [hd] at hh
  obtain ⟨run⟩ := hM _ _ _ _ _ h₁ h₂
  refine ⟨⟨⟨run.steps,run.evals_in_steps⟩,run.steps_le_m.trans ?_⟩⟩
  have hbound : T.tokens.length ≤ 16*(A.states.length+1)^3*(t.nodes+1) := accepting_bound A t
  have hone : 1 ≤ (A.states.length+1)^3*(t.nodes+1) := Nat.mul_pos (pow_pos (Nat.succ_pos _) _) (Nat.succ_pos _)
  rw [Nat.mul_assoc] at hbound ⊢
  omega

end Automaton
end BinaryTreeAutomata

end UniformTreeAutomatonAcceptance

section CourcelleRelationalTerms

-- CourcelleRelationalTerms
namespace BinaryTreeAutomata.Relational

variable {L : Type} {k : ℕ}
private def HasColor (base : L → Fin k) (p : L → Bool) (t : Term L (Join k)) (i : Fin k) : Prop :=
  ∃ x : t.Pos, p (t.labelAt x) = true ∧ color base t x = i

private def HasPair (base : L → Fin k) (p q : L → Bool) (t : Term L (Join k)) : Prop :=
  ∃ x y : t.Pos, p (t.labelAt x) = true ∧ q (t.labelAt y) = true ∧ relation base t x y

private theorem image_colors (base : L → Fin k) (p : L → Bool) (b : Join k) (l r : Term L (Join k))
    (P Q : Finset (Fin k)) (hl : ∀ i, i ∈ P ↔ HasColor base p l i)
    (hr : ∀ i, i ∈ Q ↔ HasColor base p r i) (i : Fin k) :
    i ∈ P.image b.left ∪ Q.image b.right ↔ HasColor base p (.node b l r) i := by
  simp only [Finset.mem_union,Finset.mem_image,hl,hr]
  constructor
  · rintro (⟨s,⟨x,hx,rfl⟩,rfl⟩ | ⟨s,⟨y,hy,rfl⟩,rfl⟩)
    · exact ⟨.inl x,hx,rfl⟩
    · exact ⟨.inr y,hy,rfl⟩
  · rintro ⟨x,hp,hc⟩
    cases x with
    | inl x => exact Or.inl ⟨color base l x,⟨x,hp,rfl⟩,hc⟩
    | inr y => exact Or.inr ⟨color base r y,⟨y,hp,rfl⟩,hc⟩

private theorem cross_spec (base : L → Fin k) (p q : L → Bool) (l r : Term L (Join k))
    (f : Fin k → Fin k → Bool) (P Q : Finset (Fin k)) (hl : ∀ i, i ∈ P ↔ HasColor base p l i)
    (hr : ∀ i, i ∈ Q ↔ HasColor base q r i) :
    cross f P Q = true ↔
      ∃ (x : l.Pos) (y : r.Pos), p (l.labelAt x) = true ∧ q (r.labelAt y) = true ∧
        f (color base l x) (color base r y) = true := by
  simp only [cross,decide_eq_true_eq,hl,hr]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,h⟩
    exact ⟨x,y,hx,hy,h⟩
  · rintro ⟨x,y,hx,hy,h⟩
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,h⟩

private theorem spec (base : L → Fin k) (p q : L → Bool) (t : Term L (Join k)) :
    let z := (recognizer base p q).eval t
    (∀ i, i ∈ z.1 ↔ HasColor base p t i) ∧ (∀ i, i ∈ z.2.1 ↔ HasColor base q t i) ∧
      (z.2.2 = true ↔ HasPair base p q t) := by
  induction t with
  | leaf a =>
    have hh (test : L → Bool) (i : Fin k) :
        i ∈ markedColors base test a ↔ HasColor base test (.leaf a) i := by
      change i ∈ markedColors base test a ↔ ∃ _ : Unit, test a = true ∧ base a = i
      cases h : test a <;> simp [markedColors,h,eq_comm]
    exact ⟨hh p,hh q,by simp [recognizer,Automaton.eval,HasPair,relation]⟩
  | node b l r il ir =>
    dsimp only at il ir ⊢
    obtain ⟨lp,lq,lr⟩ := il
    obtain ⟨rp,rq,rr⟩ := ir
    let x := (recognizer base p q).eval l
    let y := (recognizer base p q).eval r
    refine ⟨image_colors base p b l r _ _ lp rp,image_colors base q b l r _ _ lq rq,?_⟩
    change (x.2.2 || y.2.2 || cross b.forward x.1 y.2.1 || cross b.backward y.1 x.2.1) = true ↔ _
    simp only [Bool.or_eq_true]
    rw [show x.2.2 = true ↔ _ from lr,show y.2.2 = true ↔ _ from rr,
      cross_spec base p q l r b.forward _ _ lp rq,cross_spec base p q r l b.backward _ _ rp lq]
    constructor
    · rintro (((⟨u,v,hu,hv,h⟩ | ⟨u,v,hu,hv,h⟩) | ⟨u,v,hu,hv,h⟩) | ⟨u,v,hu,hv,h⟩)
      · exact ⟨.inl u,.inl v,hu,hv,h⟩
      · exact ⟨.inr u,.inr v,hu,hv,h⟩
      · exact ⟨.inl u,.inr v,hu,hv,h⟩
      · exact ⟨.inr u,.inl v,hu,hv,h⟩
    · rintro ⟨u,v,hu,hv,h⟩
      cases u <;> cases v
      · exact Or.inl (Or.inl (Or.inl ⟨_,_,hu,hv,h⟩))
      · exact Or.inl (Or.inr ⟨_,_,hu,hv,h⟩)
      · exact Or.inr ⟨_,_,hu,hv,h⟩
      · exact Or.inl (Or.inl (Or.inr ⟨_,_,hu,hv,h⟩))

/-- Recognition means there is an actual ordered pair of eligible leaf occurrences. -/
theorem recognizes_relation (base : L → Fin k) (p q : L → Bool) (t : Term L (Join k)) :
    (recognizer base p q).accept ((recognizer base p q).eval t) = true ↔
      ∃ x y : t.Pos, p (t.labelAt x) = true ∧ q (t.labelAt y) = true ∧ relation base t x y :=
  (spec base p q t).2.2

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (n : ℕ)
    (h : ∀ x, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons,h,ih,Nat.succ_mul,Nat.add_comm]

theorem recognizer_size (base : L → Fin k) (p q : L → Bool) :
    (recognizer base p q).states.length = 2^k * (2^k * 2) := by
  let subs := (List.finRange k).sublists.map List.toFinset
  have lsubs : subs.length = 2^k := by simp [subs]
  change (subs.flatMap (fun x => subs.flatMap (fun y => [(x,y,false),(x,y,true)]))).length = _
  have inner (x : Finset (Fin k)) :
      (subs.flatMap (fun y => [(x,y,false),(x,y,true)])).length = 2^k * 2 :=
    (flat_length _ _ 2 (fun _ => rfl)).trans (by rw [lsubs])
  rw [flat_length _ _ _ inner,lsubs]

end BinaryTreeAutomata.Relational

end CourcelleRelationalTerms

section TreeAutomatonSetQueries

-- TreeAutomatonSetQueries
namespace BinaryTreeAutomata
namespace Automaton

variable {L B : Type}

private theorem eval_compl (A : Automaton L B) (t : Term L B) :
    A.compl.eval t = A.eval t := by
  induction t with
  | leaf => rfl
  | node b l r il ir =>
    change A.atNode b (A.compl.eval l) (A.compl.eval r) = A.atNode b (A.eval l) (A.eval r)
    rw [il,ir]

private theorem eval_intersect (A C : Automaton L B) (t : Term L B) :
    (A.intersect C).eval t = (A.eval t,C.eval t) := by
  induction t with
  | leaf => rfl
  | node b l r il ir =>
    simp only [eval]
    rw [il,ir]
    rfl

def reached (A : Automaton (L × Bool) B) (t : Term L B) : Finset A.State := A.project.eval t

/-- Each state in the determinized projection is realized by an actual marking of this term. -/
theorem eval_project (A : Automaton (L × Bool) B) (t : Term L B) (q : A.State) :
    q ∈ A.reached t ↔ ∃ u, u.mapLeaves Prod.fst = t ∧ A.eval u = q := by
  induction t generalizing q with
  | leaf a =>
    change q ∈ ({A.atLeaf (a,false), A.atLeaf (a,true)} : Finset _) ↔ _
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨.leaf (a,false),rfl,rfl⟩
      · exact ⟨.leaf (a,true),rfl,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      cases u with
      | leaf x =>
        rcases x with ⟨x,b⟩
        change Term.leaf x = Term.leaf a at hu
        cases hu
        cases b <;> simp [eval]
      | node => cases hu
  | node b l r il ir =>
    change q ∈ (A.reached l ×ˢ A.reached r).image (fun p => A.atNode b p.1 p.2) ↔ _
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨x,y,⟨hx,hy⟩,he⟩
      obtain ⟨u,hu,rfl⟩ := (il x).mp hx
      obtain ⟨v,hv,rfl⟩ := (ir y).mp hy
      exact ⟨.node b u v,by simp [Term.mapLeaves,hu,hv],he⟩
    · rintro ⟨u,hu,rfl⟩
      cases u with
      | leaf => cases hu
      | node b' u v =>
        simp only [Term.mapLeaves,Term.node.injEq] at hu
        obtain ⟨rfl,rfl,rfl⟩ := hu
        exact ⟨A.eval u,A.eval v,⟨(il _).mpr ⟨_,rfl,rfl⟩,(ir _).mpr ⟨_,rfl,rfl⟩⟩,rfl⟩

def selectedLeaves (mark : L → Bool) : Term L B → ℕ
  | .leaf a => (mark a).toNat
  | .node _ l r => selectedLeaves mark l + selectedLeaves mark r

/-- The residue automaton computes a cardinality modulo the stated modulus on arbitrary shapes. -/
theorem eval_residues (mark : L → Bool) (a m : ℕ) (hm : 0 < m) (t : Term L B) :
    ((residues mark a m hm).eval t).val = selectedLeaves mark t % m := by
  induction t with
  | leaf => rfl
  | node b l r il ir =>
    change (((residues mark a m hm).eval l).val + ((residues mark a m hm).eval r).val) % m = _
    rw [il,ir,← Nat.add_mod]
    rfl

end Automaton

namespace SetQuery

theorem compile_correct {L B : Type} (p : SetQuery B L) (t : Term L B) :
    p.compile.accept (p.compile.eval t) = true ↔ p.Holds t := by
  induction p with
  | atom => rfl
  | neg p ih =>
    change (!(p.compile.accept (p.compile.compl.eval t))) = true ↔ ¬ p.Holds t
    rw [Automaton.eval_compl,← ih]
    cases p.compile.accept (p.compile.eval t) <;> decide
  | conj p q ip iq =>
    change (p.compile.intersect q.compile).accept ((p.compile.intersect q.compile).eval t) = true ↔ _
    rw [Automaton.eval_intersect]
    change (_ && _) = true ↔ p.Holds t ∧ q.Holds t
    rw [Bool.and_eq_true,ip,iq]
  | ex p ih =>
    change decide (∃ q ∈ p.compile.reached t, p.compile.accept q = true) = true ↔ _
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨q,hq,ha⟩
      obtain ⟨u,he,rfl⟩ := (Automaton.eval_project p.compile t q).mp hq
      exact ⟨u,he,(ih u).mp ha⟩
    · rintro ⟨u,he,hu⟩
      exact ⟨p.compile.eval u,(Automaton.eval_project p.compile t _).mpr ⟨u,he,rfl⟩,(ih u).mpr hu⟩

/-- The interpreter is fixed before the labels, primitive recognizers, query and term. -/
theorem set_query_machine :
    ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ (L B : Type) (p : SetQuery B L) (t : Term L B),
      ∃ answer : Bool, (answer = true ↔ p.Holds t) ∧
        HMBinPacking.OutputsWithin M (p.compile.acceptingTables t).encode [answer]
          (32 * (p.compile.states.length+1)^3 * (t.nodes+1)) := by
  obtain ⟨M,hM⟩ := Automaton.uniform_acceptance_machine
  exact ⟨M,fun L B p t => ⟨_,compile_correct p t,hM L B p.compile t⟩⟩

end SetQuery
end BinaryTreeAutomata

end TreeAutomatonSetQueries

section CourcelleLeafPositions

-- CourcelleLeafPositions
namespace BinaryTreeAutomata.Term
variable {E L B : Type}

def leafList : Term E B → List E
  | .leaf a => [a]
  | .node _ l r => l.leafList ++ r.leafList

theorem mem_leafList {t : Term E B} {e : E} :
    e ∈ t.leafList ↔ ∃ x : t.Pos, t.labelAt x = e := by
  induction t with
  | leaf a => simp [leafList,Pos,labelAt,eq_comm]
  | node b l r il ir =>
    rw [leafList,List.mem_append,il,ir]
    constructor
    · rintro (⟨x,h⟩|⟨y,h⟩)
      · exact ⟨.inl x,h⟩
      · exact ⟨.inr y,h⟩
    · rintro ⟨x,h⟩
      cases x with
      | inl x => exact Or.inl ⟨x,h⟩
      | inr y => exact Or.inr ⟨y,h⟩

def mapPos (f : E → L) : (t : Term E B) → t.Pos ≃ (t.mapLeaves f).Pos
  | .leaf _ => Equiv.refl Unit
  | .node _ l r => Equiv.sumCongr (mapPos f l) (mapPos f r)

theorem labelAt_map (f : E → L) (t : Term E B) (x : t.Pos) :
    (t.mapLeaves f).labelAt (t.mapPos f x) = f (t.labelAt x) := by
  induction t with
  | leaf => rfl
  | node b l r il ir => cases x with
    | inl x => exact il x
    | inr y => exact ir y

private theorem map_congr_on {K : Type} (f g : E → K) (t : Term E B)
    (h : ∀ e ∈ t.leafList, f e = g e) : t.mapLeaves f = t.mapLeaves g := by
  induction t with
  | leaf a => simp [mapLeaves,h a (by simp [leafList])]
  | node b l r il ir =>
    change node b _ _ = node b _ _
    rw [il (fun x hx => h x (List.mem_append_left _ hx)),ir (fun x hx => h x (List.mem_append_right _ hx))]

private theorem map_fst (t : Term E B) (v : E → L) (m : E → Bool) :
    (t.mapLeaves (fun e => (v e,m e))).mapLeaves Prod.fst = t.mapLeaves v := by
  induction t with
  | leaf => rfl
  | node b l r il ir => simp [mapLeaves,il,ir]

/-- A marking hidden by a set quantifier is exactly a subset of elements when the leaves
name distinct elements. This handles equal input labels and arbitrary shapes. -/
theorem lift_projection (t : Term E B) (hn : t.leafList.Nodup) (v : E → L)
    (u : Term (L × Bool) B) (hu : u.mapLeaves Prod.fst = t.mapLeaves v) :
    ∃ m : E → Bool, u = t.mapLeaves (fun e => (v e,m e)) := by
  classical
  induction t generalizing u with
  | leaf a =>
    cases u with
    | leaf lb =>
      obtain ⟨l,b⟩ := lb
      change leaf l = leaf (v a) at hu
      cases hu
      exact ⟨fun _ => b,rfl⟩
    | node => cases hu
  | node b l r il ir =>
    cases u with
    | leaf => cases hu
    | node c u v' =>
      simp only [mapLeaves,node.injEq] at hu
      obtain ⟨rfl,hu,hv⟩ := hu
      obtain ⟨hl,hr,dis⟩ := List.nodup_append.mp hn
      obtain ⟨left,he⟩ := il hl u hu
      obtain ⟨right,hf⟩ := ir hr v' hv
      let m := fun e => if e ∈ l.leafList then left e else right e
      refine ⟨m,?_⟩
      rw [he,hf]
      change node c _ _ = node c (l.mapLeaves (fun e => (v e,m e))) (r.mapLeaves (fun e => (v e,m e)))
      apply congrArg₂ (node c)
      · apply map_congr_on
        intro e hin
        simp [m,hin]
      · apply map_congr_on
        intro e hin
        have hp : e ∉ l.leafList := fun h => dis _ h _ hin rfl
        simp [m,hp]

theorem exists_marking_iff (t : Term E B) (hn : t.leafList.Nodup) (v : E → L)
    (P : Term (L × Bool) B → Prop) :
    (∃ u, u.mapLeaves Prod.fst = t.mapLeaves v ∧ P u) ↔
      ∃ m : E → Bool, P (t.mapLeaves fun e => (v e,m e)) := by
  constructor
  · rintro ⟨u,hu,hp⟩
    obtain ⟨m,rfl⟩ := t.lift_projection hn v u hu
    exact ⟨m,hp⟩
  · rintro ⟨m,h⟩
    exact ⟨_,map_fst t v m,h⟩

theorem selected_leaves (t : Term E B) (v : E → L) (p : L → Bool) :
    Automaton.selectedLeaves p (t.mapLeaves v) = (t.leafList.filter fun e => p (v e)).length := by
  induction t with
  | leaf a => cases h : p (v a) <;> simp [Automaton.selectedLeaves,mapLeaves,leafList,h]
  | node b l r il ir =>
    simp [Automaton.selectedLeaves,mapLeaves,leafList,List.filter_append,il,ir]

end BinaryTreeAutomata.Term

namespace BinaryTreeAutomata.Relational
variable {E L : Type} {k : ℕ}

theorem color_map (t : Term E (Join k)) (v : E → L) (c : L → Fin k) (x : t.Pos) :
    color c (t.mapLeaves v) (t.mapPos v x) = color (c ∘ v) t x := by
  induction t with
  | leaf => rfl
  | node b l r il ir => cases x with
    | inl x => exact congrArg b.left (il x)
    | inr y => exact congrArg b.right (ir y)

theorem relation_map (t : Term E (Join k)) (v : E → L) (c : L → Fin k) (x y : t.Pos) :
    relation c (t.mapLeaves v) (t.mapPos v x) (t.mapPos v y) ↔ relation (c ∘ v) t x y := by
  induction t with
  | leaf => rfl
  | node b l r il ir =>
    cases x with
    | inl x => cases y with
      | inl y => exact il x y
      | inr y =>
        change (b.forward (color c _ (l.mapPos v x)) (color c _ (r.mapPos v y)) = true) ↔ _
        rw [color_map,color_map]; rfl
    | inr x => cases y with
      | inl y =>
        change (b.backward (color c _ (r.mapPos v x)) (color c _ (l.mapPos v y)) = true) ↔ _
        rw [color_map,color_map]; rfl
      | inr y => exact ir x y

/-- Correctness of an atomic relation query on a labelled representation of a finite structure. -/
theorem recognizes_structure (t : Term E (Join k)) (cover : ∀ e, e ∈ t.leafList)
    (v : E → L) (c : L → Fin k) (p q : L → Bool) (R : E → E → Prop)
    (hR : ∀ x y, relation (c ∘ v) t x y ↔ R (t.labelAt x) (t.labelAt y)) :
    (recognizer c p q).accept ((recognizer c p q).eval (t.mapLeaves v)) = true ↔
      ∃ x y, p (v x) = true ∧ q (v y) = true ∧ R x y := by
  rw [recognizes_relation]
  constructor
  · rintro ⟨x,y,hx,hy,hr⟩
    obtain ⟨a,rfl⟩ := (t.mapPos v).surjective x
    obtain ⟨b,rfl⟩ := (t.mapPos v).surjective y
    exact ⟨_,_,(t.labelAt_map v a) ▸ hx,(t.labelAt_map v b) ▸ hy,(hR a b).mp ((relation_map t v c a b).mp hr)⟩
  · rintro ⟨x,y,hx,hy,hr⟩
    obtain ⟨a,rfl⟩ := Term.mem_leafList.mp (cover x)
    obtain ⟨b,rfl⟩ := Term.mem_leafList.mp (cover y)
    refine ⟨t.mapPos v a,t.mapPos v b,?_,?_,(relation_map t v c a b).mpr ((hR _ _).mpr hr)⟩
    · rwa [t.labelAt_map]
    · rwa [t.labelAt_map]

end BinaryTreeAutomata.Relational

end CourcelleLeafPositions

section CourcelleIncidenceSyntax

-- CourcelleIncidenceSyntax
namespace MetricMSO.Incidence
open BinaryTreeAutomata BinaryTreeAutomata.Relational

inductive Kind | v | e | vs | es deriving DecidableEq
namespace Kind

def vertex : Kind → Bool | .v | .vs => true | _ => false
def point : Kind → Bool | .v | .e => true | _ => false
end Kind

/-- Readers for a term alphabet. Individual variables use singleton occurrence sets. -/
structure Alphabet (k : ℕ) (L : Type) where
  color : L → Fin k
  vertex : L → Bool
  vp : ℕ → L → Bool
  ep : ℕ → L → Bool
  slot : Kind → ℕ → L → Bool
  depth : Kind → ℕ

variable {k : ℕ} {L B : Type}

def Alphabet.typed (c : Alphabet k L) (s : Kind) (a : L) := c.vertex a == s.vertex

def Alphabet.extend (c : Alphabet k L) (s : Kind) : Alphabet k (L × Bool) where
  color x := c.color x.1
  vertex x := c.vertex x.1
  vp i x := c.vp i x.1
  ep i x := c.ep i x.1
  slot h i x := if h = s ∧ i = c.depth s then c.typed s x.1 && x.2 else c.slot h i x.1
  depth h := c.depth h + (decide (h=s)).toNat

/-- Exact cardinality up to a distinguished overflow state. -/
def exactCount (p : L → Bool) (n : ℕ) : Automaton L B where
  State := Fin (n+2)
  decState := inferInstance
  states := List.finRange _
  complete := by simp
  atLeaf a := ⟨(p a).toNat,by cases p a <;> simp <;> omega⟩
  atNode _ x y := ⟨min (n+1) (x.val+y.val),lt_of_le_of_lt (min_le_left _ _) (by omega)⟩
  accept x := decide (x.val=n)

private theorem capped (p : L → Bool) (n : ℕ) (t : Term L B) :
    ((exactCount p n).eval t).val = min (n+1) (Automaton.selectedLeaves p t) := by
  induction t with
  | leaf a => cases h : p a <;> simp [Automaton.eval,exactCount,Automaton.selectedLeaves,h]
  | node b l r il ir =>
    change min (n+1) (_+_) = min (n+1) (Automaton.selectedLeaves p l + Automaton.selectedLeaves p r)
    rw [il,ir]; omega

def anyLeaf (p : L → Bool) : SetQuery B L := .neg (.atom (exactCount p 0))
def never : SetQuery B L := .atom (exactCount (fun _ => false) 1)
def pairTest (c : Alphabet k L) (p q : L → Bool) : SetQuery (Join k) L :=
  .atom (recognizer c.color p q)
def together (p q : L → Bool) : SetQuery B L := anyLeaf (fun l => p l && q l)

def modulo (c : Alphabet k L) (s : Kind) (a m j : ℕ) : SetQuery (Join k) L :=
  if h : 2 ≤ m ∧ a < m ∧ j < c.depth s then
    .atom (Automaton.residues (c.slot s j) a m (by omega)) else never

def bind (c : Alphabet k L) (s : Kind) (q : SetQuery (Join k) (L × Bool)) :
    SetQuery (Join k) L :=
  if s.point then .ex (.conj (.atom (exactCount (fun x => c.typed s x.1 && x.2) 1)) q) else .ex q

/-- Compile the four sorts of the public syntax on a directed incidence representation.
All Boolean connectives and quantifiers use deterministic tree automata. -/
def query : (φ : Formula) → {L : Type} → Alphabet k L → SetQuery (Join k) L
  | .ff,_,_ | .sp ..,_,_ | .eqgc ..,_,_ => never
  | .eqV x y,_,c => together (c.slot .v x) (c.slot .v y)
  | .eqE x y,_,c => together (c.slot .e x) (c.slot .e y)
  | .memV x y,_,c => together (c.slot .v x) (c.slot .vs y)
  | .memE x y,_,c => together (c.slot .e x) (c.slot .es y)
  | .adj x y,_,c => pairTest c (c.slot .v x) (c.slot .v y)
  | .inc x y,_,c => pairTest c (c.slot .e x) (c.slot .v y)
  | .vpred j x,_,c => together (c.slot .v x) (c.vp j)
  | .epred j x,_,c => together (c.slot .e x) (c.ep j)
  | .cardV a m j,_,c => modulo c .vs a m j
  | .cardE a m j,_,c => modulo c .es a m j
  | .neg φ,_,c => .neg (query φ c)
  | .and φ ψ,_,c => .conj (query φ c) (query ψ c)
  | .exV φ,_,c => bind c .v (query φ (c.extend .v))
  | .exE φ,_,c => bind c .e (query φ (c.extend .e))
  | .exVS φ,_,c => bind c .vs (query φ (c.extend .vs))
  | .exES φ,_,c => bind c .es (query φ (c.extend .es))

variable {E : Type} [Fintype E] [DecidableEq E]

def amount (p : E → Bool) := (Finset.univ.filter fun e => p e = true).card
def overlap (v : E → L) (p q : L → Bool) := ∃ e, p (v e) = true ∧ q (v e) = true
def pairIn (R : E → E → Prop) (v : E → L) (p q : L → Bool) :=
  ∃ e d, p (v e) = true ∧ q (v d) = true ∧ R e d
def residue (c : Alphabet k L) (v : E → L) (s : Kind) (a m j : ℕ) :=
  2 ≤ m ∧ a < m ∧ j < c.depth s ∧ amount (fun e => c.slot s j (v e)) % m = a

def choose (c : Alphabet k L) (v : E → L) (s : Kind) (P : (E → Bool) → Prop) :=
  ∃ m, (s.point = true → amount (fun e => c.typed s (v e) && m e) = 1) ∧ P m

/-- Ordinary finite-structure semantics of the encoded variables and directed relation. -/
def denotes (R : E → E → Prop) : Formula → {L : Type} → Alphabet k L → (E → L) → Prop
  | .ff,_,_,_ | .sp ..,_,_,_ | .eqgc ..,_,_,_ => False
  | .eqV x y,_,c,v => overlap v (c.slot .v x) (c.slot .v y)
  | .eqE x y,_,c,v => overlap v (c.slot .e x) (c.slot .e y)
  | .memV x y,_,c,v => overlap v (c.slot .v x) (c.slot .vs y)
  | .memE x y,_,c,v => overlap v (c.slot .e x) (c.slot .es y)
  | .adj x y,_,c,v => pairIn R v (c.slot .v x) (c.slot .v y)
  | .inc x y,_,c,v => pairIn R v (c.slot .e x) (c.slot .v y)
  | .vpred j x,_,c,v => overlap v (c.slot .v x) (c.vp j)
  | .epred j x,_,c,v => overlap v (c.slot .e x) (c.ep j)
  | .cardV a m j,_,c,v => residue c v .vs a m j
  | .cardE a m j,_,c,v => residue c v .es a m j
  | .neg φ,_,c,v => ¬ denotes R φ c v
  | .and φ ψ,_,c,v => denotes R φ c v ∧ denotes R ψ c v
  | .exV φ,_,c,v => choose c v .v (fun m => denotes R φ (c.extend .v) (fun e => (v e,m e)))
  | .exE φ,_,c,v => choose c v .e (fun m => denotes R φ (c.extend .e) (fun e => (v e,m e)))
  | .exVS φ,_,c,v => choose c v .vs (fun m => denotes R φ (c.extend .vs) (fun e => (v e,m e)))
  | .exES φ,_,c,v => choose c v .es (fun m => denotes R φ (c.extend .es) (fun e => (v e,m e)))

variable {t : Term E (Join k)}
private theorem selected (h : t.leafList.Nodup) (cover : ∀ e, e ∈ t.leafList)
    (v : E → L) (p : L → Bool) :
    Automaton.selectedLeaves p (t.mapLeaves v) = amount (fun e => p (v e)) := by
  rw [Term.selected_leaves]
  unfold amount
  let ys := t.leafList.filter fun e => p (v e)
  have hy : ys.toFinset = Finset.univ.filter fun e => p (v e) = true := by
    ext e; simp [ys,cover]
  rw [← hy,List.toFinset_card_of_nodup (h.filter _)]

private theorem exact_iff (h : t.leafList.Nodup) (cover : ∀ e, e ∈ t.leafList)
    (v : E → L) (p : L → Bool) (n : ℕ) :
    (SetQuery.atom (exactCount p n) : SetQuery (Join k) L).Holds (t.mapLeaves v) ↔
      amount (fun e => p (v e)) = n := by
  change decide (((exactCount p n).eval (t.mapLeaves v)).val=n) = true ↔ _
  rw [decide_eq_true_eq,capped,selected h cover]
  omega

private theorem never_iff (h : t.leafList.Nodup) (cover : ∀ e, e ∈ t.leafList) (v : E → L) :
    (never : SetQuery (Join k) L).Holds (t.mapLeaves v) ↔ False := by
  rw [never,exact_iff h cover]; simp [amount]

private theorem together_iff (h : t.leafList.Nodup) (cover : ∀ e, e ∈ t.leafList)
    (v : E → L) (p q : L → Bool) :
    (together p q : SetQuery (Join k) L).Holds (t.mapLeaves v) ↔ overlap v p q := by
  change (¬ (SetQuery.atom (exactCount (fun l => p l && q l) 0)).Holds (t.mapLeaves v)) ↔ _
  rw [exact_iff h cover]
  simp [amount,overlap,← Finset.nonempty_iff_ne_empty,Finset.Nonempty]

private theorem modulo_iff (h : t.leafList.Nodup) (cover : ∀ e, e ∈ t.leafList)
    (c : Alphabet k L) (v : E → L) (s : Kind) (a m j : ℕ) :
    (modulo c s a m j).Holds (t.mapLeaves v) ↔ residue c v s a m j := by
  unfold modulo residue
  split
  · rename_i ok
    change decide (((Automaton.residues (c.slot s j) a m _).eval (t.mapLeaves v)).val = a) = true ↔ _
    rw [decide_eq_true_eq,Automaton.eval_residues,selected h cover]
    tauto
  · rw [never_iff h cover]; tauto

private theorem bind_iff (h : t.leafList.Nodup) (cover : ∀ e, e ∈ t.leafList)
    (c : Alphabet k L) (v : E → L) (s : Kind) (q : SetQuery (Join k) (L × Bool))
    (P : (E → Bool) → Prop)
    (hq : ∀ m, q.Holds (t.mapLeaves (fun e => (v e,m e))) ↔ P m) :
    (bind c s q).Holds (t.mapLeaves v) ↔ choose c v s P := by
  unfold bind choose
  by_cases pt : s.point = true
  · simp only [pt,if_true,true_implies]
    change (∃ u, u.mapLeaves Prod.fst = _ ∧ (SetQuery.conj _ q).Holds u) ↔ _
    rw [Term.exists_marking_iff t h]
    apply exists_congr
    intro m
    exact and_congr (exact_iff h cover (fun e => (v e,m e)) (fun x => c.typed s x.1 && x.2) 1) (hq m)
  · simp only [pt,if_false,false_implies,true_and]
    change (∃ u, u.mapLeaves Prod.fst = _ ∧ q.Holds u) ↔ _
    rw [Term.exists_marking_iff t h]; simp [hq]

/-- Uniform logical compilation on every all-elements incidence term. The automaton is
constructed from the actual public four-sorted formula, independently of the graph size. -/
theorem query_correct {R : E → E → Prop} (t : Term E (Join k))
    (h : t.leafList.Nodup) (cover : ∀ e, e ∈ t.leafList) (φ : Formula)
    (c : Alphabet k L) (v : E → L)
    (rel : ∀ x y, relation (c.color ∘ v) t x y ↔ R (t.labelAt x) (t.labelAt y)) :
    (query φ c).compile.accept ((query φ c).compile.eval (t.mapLeaves v)) = true ↔ denotes R φ c v := by
  rw [SetQuery.compile_correct]
  induction φ generalizing L with
  | ff | sp | eqgc => exact never_iff h cover v
  | eqV | eqE | memV | memE | vpred | epred => exact together_iff h cover v _ _
  | adj | inc => exact recognizes_structure t cover v c.color _ _ R rel
  | cardV | cardE => exact modulo_iff h cover c v _ _ _ _
  | neg φ ih => exact not_congr (ih c v rel)
  | and φ ψ ih ij => exact and_congr (ih c v rel) (ij c v rel)
  | exV φ ih | exE φ ih | exVS φ ih | exES φ ih =>
    apply bind_iff h cover c v
    intro m
    exact ih _ _ rel

end MetricMSO.Incidence

end CourcelleIncidenceSyntax

section CourcelleNumericAtoms

-- CourcelleNumericAtoms
namespace BinaryTreeAutomata.Numeric
open MetricMSO.Incidence
def mark (mask : List Bool) (i : ℕ) := (mask[i]?).getD false

def counter (n target : ℕ) (bits : List Bool) :=
  Data.make (List.range (target+2)) n (fun i => (mark bits i).toNat)
    (fun x y => min (target+1) (x+y)) (fun s => decide (s=target))

def residue (n target modulus : ℕ) (bits : List Bool) :=
  Data.make (List.range modulus) n (fun i => (mark bits i).toNat % modulus)
    (fun x y => (x+y)%modulus) (fun s => decide (s=target))

theorem range_values (k : ℕ) : List.range k = (List.finRange k).map Fin.val := by
  apply List.ext_getElem <;> simp

theorem counter_rep {L B : Type} (n target : ℕ) (bits : List Bool) (labels : ℕ → L) (op : B) (p : L → Bool)
    (truth : ∀ i<n, mark bits i = p (labels i)) :
    Represents (counter n target bits) (exactCount p target) labels op n Fin.val := by
  apply make_represents _ _ _ _ _ Fin.val_injective
  · exact range_values _
  · intro i hi; rw [truth i hi]; rfl
  · intro x y; rfl
  · intro x; rfl

theorem residue_rep {L B : Type} (n target m : ℕ) (hm : 0 < m) (bits : List Bool) (labels : ℕ → L) (op : B) (p : L → Bool)
    (truth : ∀ i<n, mark bits i = p (labels i)) :
    Represents (residue n target m bits) (Automaton.residues p target m hm) labels op n Fin.val := by
  apply make_represents _ _ _ _ _ Fin.val_injective
  · exact range_values _
  · intro i hi; rw [truth i hi]; rfl
  · intro x y; rfl
  · intro x; rfl

end BinaryTreeAutomata.Numeric

end CourcelleNumericAtoms

section CourcelleCaseProcedure

-- CourcelleCaseProcedure
namespace MetricMSO.Archive
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure

def caseCode {α δ : Type} (ea : α → List Bool) (ed : δ → List Bool) : α ⊕ δ → List Bool
  | .inl a => false :: ea a
  | .inr d => true :: ed d

/-- Branch between independently encoded input types. The bit-stack proof adapts the
Apache-2.0 implementation of BitStackProgram.Procedure.chooseBit. -/
noncomputable def caseProcedure {α δ β : Type} {ea : α → List Bool} {ed : δ → List Bool}
    {eb : β → List Bool} {f : α → β} {g : δ → β}
    (p : Procedure ea eb f) (q : Procedure ed eb g) :
    Procedure (caseCode ea ed) eb (Sum.elim f g) where
  K:=(p.K ⊕ q.K) ⊕ Fin 2
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=Sum.inr 0
  output:=Sum.inr 0
  program:=.cases (Sum.inr 0) .skip
    (p.shared.program.relabel (leftPublic p.K q.K))
    (q.shared.program.relabel (rightPublic p.K q.K))
  bound:=p.shared.bound+q.shared.bound+1
  runs x:=by
    cases x with
    | inl a =>
      have hpmono:=Procedure.eval_nat_mono p.shared.bound (Nat.le_succ (ea a).length)
      obtain ⟨c,hc,hd⟩:=p.shared.runs a
      have hh:=hd.relabel (leftPublic p.K q.K) (fun _=>[])
      simp only [overlay_singleton] at hh
      have he : leftPublic p.K q.K p.shared.input=Sum.inr 0:=rfl
      rw [he] at hh
      refine ⟨c+1,?_,?_⟩
      · rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
        exact Nat.add_le_add_right ((hc.trans hpmono).trans (Nat.le_add_right _ _)) 1
      · have hu : Function.update (singletonStore (Sum.inr 0 : (p.K⊕q.K)⊕Fin 2)
            (false::ea a)) (Sum.inr 0) (ea a)=singletonStore (Sum.inr 0) (ea a):=by
          simp [singletonStore]
        simpa only [hu,caseCode] using Runs.cases_false (p:=Program.skip)
          (r:=q.shared.program.relabel (rightPublic p.K q.K))
          (xs:=ea a) (s:=singletonStore (Sum.inr 0) (false::ea a)) (by simp [singletonStore])
          (by rw [hu];exact hh)
    | inr a =>
      have hqmono:=Procedure.eval_nat_mono q.shared.bound (Nat.le_succ (ed a).length)
      obtain ⟨c,hc,hd⟩:=q.shared.runs a
      have hh:=hd.relabel (rightPublic p.K q.K) (fun _=>[])
      simp only [overlay_singleton] at hh
      have he : rightPublic p.K q.K q.shared.input=Sum.inr 0:=rfl
      rw [he] at hh
      refine ⟨c+1,?_,?_⟩
      · rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
        exact Nat.add_le_add_right ((hc.trans hqmono).trans (Nat.le_add_left _ _)) 1
      · have hu : Function.update (singletonStore (Sum.inr 0 : (p.K⊕q.K)⊕Fin 2)
            (true::ed a)) (Sum.inr 0) (ed a)=singletonStore (Sum.inr 0) (ed a):=by
          simp [singletonStore]
        simpa only [hu,caseCode] using Runs.cases_true (p:=Program.skip)
          (q:=p.shared.program.relabel (leftPublic p.K q.K))
          (xs:=ed a) (s:=singletonStore (Sum.inr 0) (true::ed a)) (by simp [singletonStore])
          (by rw [hu];exact hh)


end MetricMSO.Archive

end CourcelleCaseProcedure

section BinaryDelimitedListMachine

-- BinaryDelimitedListMachine
namespace BinaryDelimitedList
open MetricMSO.Archive OAI.ExactQuantumFactoring.BitStackProgram

abbrev Word := List Bool
variable {α β : Type}

def encode (e : α → Word) : List α → Word
  | [] => [false]
  | x::xs => true::pairBits (e x) (encode e xs)

private def decons : List α → Unit ⊕ (α × List α)
  | [] => .inl ()
  | x::xs => .inr (x,xs)

noncomputable def uncons (e : α → Word) (a : α) :
    Procedure (encode e) (prodCode e (encode e)) (fun xs => (xs.headD a,xs.tail)) := by
  let record := prodCode e (encode e)
  let nilP := Procedure.constant (fun _ : Unit => ([] : Word)) record (a,[])
  let P := (caseProcedure nilP (Procedure.identity record)).precompose (decons (α:=α))
  have enc : (fun xs => caseCode (fun _ : Unit => ([] : Word)) record (decons xs)) = encode e := by
    funext xs; cases xs <;> rfl
  have done : Procedure (fun xs => caseCode (fun _ : Unit => ([] : Word)) record (decons xs))
      record (fun xs : List α => (xs.headD a,xs.tail)) := P.congrFun (by intro xs; cases xs <;> rfl)
  rwa [enc] at done

noncomputable def cons (e : α → Word) :
    Procedure (prodCode e (encode e)) (encode e) (fun x => x.1::x.2) :=
  (Procedure.prepend (prodCode e (encode e)) [true]).result (fun _ => rfl)

private def move (f : α → β) : List α × List β → List α × List β
  | ([],acc) => ([],acc)
  | (x::xs,acc) => (xs,f x::acc)

private noncomputable def moveP (ea : α → Word) (eb : β → Word) (a : α)
    {f : α → β} (p : Procedure ea eb f) :
    Procedure (prodCode (encode ea) (encode eb)) (prodCode (encode ea) (encode eb)) (move f) := by
  let input := prodCode (encode ea) (encode eb)
  let rest := Procedure.first (encode ea) (encode eb)
  let acc := Procedure.second (encode ea) (encode eb)
  let record := (uncons ea a).comp rest
  let head := (Procedure.first ea (encode ea)).comp record
  let tail := (Procedure.second ea (encode ea)).comp record
  let next := tail.pair ((cons eb).comp ((p.comp head).pair acc))
  let bits := ((Procedure.identity (id : Word → Word)).precompose (encode ea)).comp rest
  let go := Procedure.head.comp bits
  exact (Procedure.conditional go next (Procedure.identity input)).congrFun (by
    rintro ⟨xs,acc⟩; cases xs <;> rfl)

theorem length_le (e : α → Word) (xs : List α) : xs.length ≤ (encode e xs).length := by
  induction xs with
  | nil => simp
  | cons x xs h => simp only [encode,List.length_cons,pairBits_length]; omega

theorem encode_length_le (e : α → Word) (xs : List α) (L : ℕ) (h : ∀ x∈xs, (e x).length ≤ L) :
    (encode e xs).length ≤ 1+xs.length*(2*L+2) := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hx := h x (by simp)
    simp only [encode,List.length_cons,pairBits_length,Nat.add_mul,one_mul]
    omega

private theorem finish (f : α → β) (xs : List α) (acc : List β) (n : ℕ) (hn : xs.length≤n) :
    ((move f)^[n] (xs,acc)).2 = (xs.map f).reverse ++ acc := by
  induction n generalizing xs acc with
  | zero =>
    have e : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil => exact ih [] acc (by simp)
    | cons x xs =>
      change ((move f)^[n] (xs,f x::acc)).2 = _
      rw [ih _ _ (by simpa using hn)]
      simp [List.append_assoc]

private noncomputable def reverseMapP (ea : α → Word) (eb : β → Word) (a : α)
    {f : α → β} (p : Procedure ea eb f) (c : ℕ) (hc : ∀ x, (eb (f x)).length ≤ (ea x).length+c) :
    Procedure (encode ea) (encode eb) (fun xs => (xs.map f).reverse) := by
  let data := prodCode (encode ea) (encode eb)
  have growth (s : List α × List β) : (data (move f s)).length ≤ (data s).length+(2*c+1) := by
    rcases s with ⟨xs,acc⟩
    cases xs with
    | nil => simp [move]
    | cons x xs =>
      have hx := hc x
      simp only [move,data,prodCode,pairBits_length,encode,List.length_cons]
      omega
  let raw := (Procedure.identity (id : Word → Word)).precompose (encode ea)
  let start := (Procedure.identity (encode ea)).pair (Procedure.constant (encode ea) (encode eb) [])
  let result := ((moveP ea eb a p).iterateLinear _ growth).comp ((Procedure.length.comp raw).pair start)
  exact ((Procedure.second (encode ea) (encode eb)).comp result).congrFun (fun xs => by
    change ((move f)^[(encode ea xs).length] (xs,[])).2 = _
    rw [finish _ _ _ _ (length_le ea xs),List.append_nil])

noncomputable def reverse (e : α → Word) (a : α) :
    Procedure (encode e) (encode e) List.reverse :=
  (reverseMapP e e a (Procedure.identity e) 0 (by simp)).congrFun (by intro x; simp)

/-- Traverse a delimited list on bit stacks. The output for each record may exceed
its input by a fixed number of bits. Both passes, including restoring the list order,
are part of the polynomial procedure. -/
noncomputable def mapP (ea : α → Word) (eb : β → Word) (a : α) (b : β)
    {f : α → β} (p : Procedure ea eb f) (c : ℕ) (hc : ∀ x, (eb (f x)).length ≤ (ea x).length+c) :
    Procedure (encode ea) (encode eb) (List.map f) := by
  let rev := reverseMapP eb eb b (Procedure.identity eb) 0 (by simp)
  exact (rev.comp (reverseMapP ea eb a p c hc)).congrFun (by intro xs; simp [Function.comp_def])

end BinaryDelimitedList

end BinaryDelimitedListMachine

section BinaryTapeLoops

-- BinaryTapeLoops
namespace OAI.ExactQuantumFactoring.BitStackProgram.Procedure
variable {α β S : Type} {ea : α → List Bool} {es : S → List Bool} {step : S → S}

/-- Specialization of the Apache-2.0 bit-stack iterator from
`OAI/Computability/QuantumFactoring/BitStackIteration.lean`. Only configurations
reached from the supplied input need a polynomial size bound. The loop program
and its bit-step charges are identical to `Procedure.iterate`. -/
noncomputable def iterateOn (p : Procedure es es step) (start : α → ℕ × S) (q : Polynomial ℕ)
    (hgrowth : ∀ x i, i ≤ (start x).1 → (es (step^[i] (start x).2)).length ≤
      q.eval ((start x).1+(es (start x).2).length)) :
    Procedure (fun x => prodCode unaryCode es (start x)) es (fun x => step^[(start x).1] (start x).2) where
  K:=p.inplace.K ⊕ Fin 4
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=Sum.inr 0
  output:=Sum.inl p.inplace.input
  program:=.seq (unquoteMove (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3))
    (.seq (moveWord (Sum.inr 0) (Sum.inl p.inplace.input) (Sum.inr 2))
      (.loop (Sum.inr 1) (p.inplace.program.relabel Sum.inl) (p.inplace.program.relabel Sum.inl)))
  bound:=Polynomial.C 11*Polynomial.X+
    Polynomial.X*(p.inplace.bound.comp q+1)+Polynomial.C 9
  runs z:=by
    let x := start z
    let r:=p.inplace
    let s : Store (r.K ⊕ Fin 4):=singletonStore (Sum.inr 0)
      (prodCode (fun n=>List.replicate n true) es x)
    let u : Store (r.K ⊕ Fin 4):=Function.update (singletonStore (Sum.inr 0) (es x.2))
      (Sum.inr 1) (List.replicate x.1 true)
    let v : Store (r.K ⊕ Fin 4):=sumStore (singletonStore r.input (es x.2))
      (singletonStore 1 (List.replicate x.1 true))
    have hparse : Runs (unquoteMove (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3)) s u
        (7*x.1+6) := by
      have hh:=unquoteMove_runs (Sum.inr 0 : r.K ⊕ Fin 4) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (List.replicate x.1 true) (es x.2) s (by simp [s,singletonStore,prodCode,pairBits])
        (by simp [s,singletonStore]) (by simp [s,singletonStore])
      convert hh using 1
      · funext k; cases k with
        | inl k => simp [s,u,singletonStore,Function.update]
        | inr k => fin_cases k <;> simp [s,u,singletonStore,Function.update]
      · simp
    have hmove : Runs (moveWord (Sum.inr 0) (Sum.inl r.input) (Sum.inr 2)) u v
        (4*(es x.2).length+2) := by
      let emb : Fin 3 ↪ r.K ⊕ Fin 4 :=
        ⟨fun k=>if k=0 then Sum.inr 0 else if k=1 then Sum.inl r.input else Sum.inr 2,
          by intro a b; fin_cases a <;> fin_cases b <;> simp⟩
      have emb0 : emb 0=Sum.inr 0 := rfl
      have emb1 : emb 1=Sum.inl r.input := rfl
      have emb2 : emb 2=Sum.inr 2 := rfl
      have hh:=(moveWord_runs (0 : Fin 3) 1 2 (by decide) (by decide) (by decide) (es x.2)).relabel
        emb (singletonStore (Sum.inr 1) (List.replicate x.1 true))
      -- A framed move has the counter outside its three touched registers.
      have hs' : overlay emb (singletonStore (Sum.inr 1) (List.replicate x.1 true))
          (singletonStore 0 (es x.2))=u := by
        funext k
        cases k with
        | inl k =>
          by_cases hk : k=r.input
          · subst k
            have h:=overlay_at emb (singletonStore (Sum.inr 1) (List.replicate x.1 true))
              (singletonStore 0 (es x.2)) 1
            simpa [emb0,emb1,emb2,u,singletonStore] using h
          · rw [overlay_outside _ _ _ _ (by intro i; fin_cases i <;> simp [emb0,emb1,emb2,Ne.symm hk])]
            simp [u,singletonStore]
        | inr k =>
          fin_cases k
          · simpa [emb0,emb1,emb2,u,singletonStore] using overlay_at emb
              (singletonStore (Sum.inr 1) (List.replicate x.1 true)) (singletonStore 0 (es x.2)) 0
          · rw [overlay_outside _ _ _ _ (by intro i; fin_cases i <;> simp [emb0,emb1,emb2])]
            simp [u,singletonStore]
          · simpa [emb0,emb1,emb2,u,singletonStore] using overlay_at emb
              (singletonStore (Sum.inr 1) (List.replicate x.1 true)) (singletonStore 0 (es x.2)) 2
          · rw [overlay_outside _ _ _ _ (by intro i; fin_cases i <;> simp [emb0,emb1,emb2])]
            simp [u,singletonStore]
      have ht' : overlay emb (singletonStore (Sum.inr 1) (List.replicate x.1 true))
          (singletonStore 1 (es x.2))=v := by
        funext k
        cases k with
        | inl k =>
          by_cases hk : k=r.input
          · subst k
            simpa [emb0,emb1,emb2,v,singletonStore] using overlay_at emb
              (singletonStore (Sum.inr 1) (List.replicate x.1 true)) (singletonStore 1 (es x.2)) 1
          · rw [overlay_outside _ _ _ _ (by intro i; fin_cases i <;> simp [emb0,emb1,emb2,Ne.symm hk])]
            simp [v,singletonStore,hk]
        | inr k =>
          fin_cases k
          · simpa [emb0,emb1,emb2,v,singletonStore] using overlay_at emb
              (singletonStore (Sum.inr 1) (List.replicate x.1 true)) (singletonStore 1 (es x.2)) 0
          · rw [overlay_outside _ _ _ _ (by intro i; fin_cases i <;> simp [emb0,emb1,emb2])]
            simp [v,singletonStore]
          · simpa [emb0,emb1,emb2,v,singletonStore] using overlay_at emb
              (singletonStore (Sum.inr 1) (List.replicate x.1 true)) (singletonStore 1 (es x.2)) 2
          · rw [overlay_outside _ _ _ _ (by intro i; fin_cases i <;> simp [emb0,emb1,emb2])]
            simp [v,singletonStore]
      rw [hs',ht'] at hh
      simpa [moveWord,reverseMove,Program.relabel,emb0,emb1,emb2] using hh
    obtain ⟨cl,hcl,hl⟩:=iterate_loop_runs r rfl (1 : Fin 4) x.1 x.2
      (q.eval (x.1+(es x.2).length)) (hgrowth z)
      (singletonStore 1 (List.replicate x.1 true)) (by simp [singletonStore])
    have hfinal : sumStore (singletonStore r.input (es ((step^[x.1]) x.2)))
        (Function.update (singletonStore (1 : Fin 4) (List.replicate x.1 true)) 1 [])=
        singletonStore (Sum.inl r.input) (es ((step^[x.1]) x.2)) := by
      rw [sumStore_singleton_left]
      congr 1
      funext k; fin_cases k <;> simp [singletonStore,Function.update]
    rw [hfinal] at hl
    refine ⟨cl+(4*(es x.2).length+2)+(7*x.1+6),?_,
      Runs.seq hparse (Runs.seq hmove hl)⟩
    let L:=(prodCode (fun n=>List.replicate n true) es x).length
    have hx : x.1+(es x.2).length≤L:=by simp only [L,prodCode,pairBits_length,List.length_replicate]; omega
    have hm:=eval_nat_mono r.bound (eval_nat_mono q hx)
    dsimp only at hm
    have hmul:=Nat.mul_le_mul (by omega : x.1≤L) (Nat.add_le_add_right hm 1)
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      Polynomial.eval_one,Polynomial.eval_comp]
    change cl+(4*(es x.2).length+2)+(7*x.1+6)≤11*L+L*(r.bound.eval (q.eval L)+1)+9
    omega

/-- Run an initialized loop directly from its original encoding. -/
noncomputable def runLoop {n : α → ℕ} {init : α → S} (driver : Procedure ea unaryCode n)
    (initial : Procedure ea es init) (p : Procedure es es step) (q : Polynomial ℕ)
    (size : ∀ x i, i≤n x → (es (step^[i] (init x))).length ≤ q.eval (n x+(es (init x)).length)) :
    Procedure ea es (fun x => step^[n x] (init x)) := by
  let setup : Procedure ea (fun x => prodCode unaryCode es (n x,init x)) id :=
    (driver.pair initial).result (fun _ => rfl)
  exact (p.iterateOn (fun x => (n x,init x)) q size).comp setup

end OAI.ExactQuantumFactoring.BitStackProgram.Procedure

end BinaryTapeLoops

section BinaryTapeArrays

-- BinaryTapeArrays
namespace BinaryDelimitedList
open OAI.ExactQuantumFactoring.BitStackProgram
variable {A B C : Type}

private abbrev counting (ec : C → Word) (eb : B → Word) := prodCode ec (prodCode Nat.bits (encode eb))

private def fill (f : C × ℕ → B) (s : C × ℕ × List B) :=
  let j := s.2.1-1
  (s.1,j,f (s.1,j)::s.2.2)

private noncomputable def fillP (ec : C → Word) (eb : B → Word) {f : C × ℕ → B}
    (p : Procedure (prodCode ec Nat.bits) eb f) :
    Procedure (counting ec eb) (counting ec eb) (fill f) := by
  let e := counting ec eb
  let ctx := Procedure.first ec (prodCode Nat.bits (encode eb))
  let dataP := Procedure.second ec (prodCode Nat.bits (encode eb))
  let i := (Procedure.first Nat.bits (encode eb)).comp dataP
  let tail := (Procedure.second Nat.bits (encode eb)).comp dataP
  let j := Procedure.binarySub.comp (i.pair (Procedure.constant e Nat.bits 1))
  let item := p.comp (ctx.pair j)
  exact (ctx.pair (j.pair ((cons eb).comp (item.pair tail)))).congrFun (fun _ => rfl)

private theorem fill_prefix (f : C × ℕ → B) (c : C) (n i : ℕ) :
    let s := (fill f)^[i] (c,n,[])
    s.1=c ∧ s.2.1≤n ∧ s.2.2.length=i ∧ ∀ b∈s.2.2, ∃ j≤n, b=f (c,j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize (fill f)^[i] (c,n,[]) = s at *
    rcases s with ⟨ctx,j,acc⟩
    obtain ⟨rfl,hj,hi,mem⟩ := ih
    change j ≤ n at hj
    change acc.length=i at hi
    refine ⟨rfl,by dsimp [fill]; omega,by simp [fill,hi],?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨j-1,by omega,rfl⟩
    · exact mem b hb

private theorem fill_done (f : C × ℕ → B) (c : C) (n : ℕ) (acc : List B) :
    ((fill f)^[n] (c,n,acc)).2.2 = (List.range n).map (fun j => f (c,j)) ++ acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change ((fill f)^[n] (c,n,f (c,n)::acc)).2.2 = _
    rw [ih]; simp [List.range_succ,List.append_assoc]

/-- Enumerate every index below a unary bound and apply a polynomial bit procedure to
the same context and each binary index. All produced records are physically written. -/
noncomputable def tabulate (ec : C → Word) (eb : B → Word) {f : C × ℕ → B}
    (p : Procedure (prodCode ec Nat.bits) eb f) : Procedure (prodCode unaryCode ec) (encode eb)
      (fun x => (List.range x.1).map (fun i => f (x.2,i))) := by
  let e := prodCode unaryCode ec
  let n := Procedure.first unaryCode ec
  let c := Procedure.second unaryCode ec
  let start := c.pair ((Procedure.unaryToBits.comp n).pair (Procedure.constant e (encode eb) []))
  let Q : Polynomial ℕ := Polynomial.X+2+Polynomial.X*(2*(Polynomial.X+p.bound)+2)
  have size (x : ℕ × C) (i : ℕ) (hi : i≤x.1) :
      (counting ec eb ((fill f)^[i] (x.2,x.1,[]))).length ≤
        Q.eval (x.1+(counting ec eb (x.2,x.1,[])).length) := by
    let N := x.1+(counting ec eb (x.2,x.1,[])).length
    have init : N = x.1+2*(ec x.2).length+2*x.1.bits.length+3 := by
      simp [N,prodCode,pairBits_length,encode]; omega
    have Nn : x.1≤N := by omega
    obtain ⟨hc,hj,hlen,mem⟩ := fill_prefix f x.2 x.1 i
    generalize (fill f)^[i] (x.2,x.1,[]) = s at *
    rcases s with ⟨ctx,j,acc⟩
    change ctx=x.2 at hc; subst ctx
    change j≤x.1 at hj; change acc.length=i at hlen
    have jb := Nat.size_le_size hj
    have L (v : B) (hv : v∈acc) : (eb v).length ≤ N+p.bound.eval N := by
      obtain ⟨k,hk,rfl⟩ := mem v hv
      have kb := Nat.size_le_size hk
      have inp : (prodCode ec Nat.bits (x.2,k)).length≤N := by
        simp only [prodCode,pairBits_length,Nat.size_eq_bits_len] at *; omega
      exact (p.output_length_le _).trans (Nat.add_le_add inp (Procedure.eval_nat_mono _ inp))
    have all := encode_length_le eb acc _ L
    have cnt : acc.length≤N := by omega
    have tail := all.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ cnt) 1)
    change (counting ec eb (x.2,j,acc)).length ≤ Q.eval N
    simp only [counting,prodCode,pairBits_length,Q,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_ofNat,Nat.size_eq_bits_len] at *
    omega
  let loop := Procedure.runLoop n start (fillP ec eb p) Q size
  let out := ((Procedure.second Nat.bits (encode eb)).comp
    (Procedure.second ec (prodCode Nat.bits (encode eb)))).comp loop
  exact out.congrFun (fun x => by
    change ((fill f)^[x.1] (x.2,x.1,[])).2.2 = _; rw [fill_done,List.append_nil])

private def skip {A : Type} (s : ℕ × List A) : ℕ × List A :=
  if s.1=0 then s else (s.1-1,s.2.tail)

private theorem skip_iter (j i : ℕ) (xs : List A) :
    skip^[i] (j,xs) = (j-i,xs.drop (min j i)) := by
  induction i generalizing j xs with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases j with
    | zero => simpa [skip] using ih 0 xs
    | succ j =>
      change skip^[i] (j,xs.tail) = _
      rw [ih]
      cases xs <;> simp [Nat.succ_min_succ,Nat.succ_sub_succ]

private noncomputable def skipP (e : A → Word) (a : A) :
    Procedure (prodCode Nat.bits (encode e)) (prodCode Nat.bits (encode e)) skip := by
  let enc := prodCode Nat.bits (encode e)
  let n := Procedure.first Nat.bits (encode e)
  let xs := Procedure.second Nat.bits (encode e)
  let rest := ((Procedure.second e (encode e)).comp (uncons e a)).comp xs
  let j := Procedure.binarySub.comp (n.pair (Procedure.constant enc Nat.bits 1))
  exact (Procedure.conditional (Procedure.binaryZero.comp n) (Procedure.identity enc) (j.pair rest)).congrFun
    (by intro x; simp [skip,Function.comp_def])

/-- Binary indices outside the array also terminate in polynomial time and return the default. -/
noncomputable def get (e : A → Word) (a : A) : Procedure (prodCode Nat.bits (encode e)) e
    (fun x => (x.2[x.1]?).getD a) := by
  let enc := prodCode Nat.bits (encode e)
  let xs := Procedure.second Nat.bits (encode e)
  let raw := (Procedure.identity (id : Word → Word)).precompose (encode e)
  let fuel := Procedure.length.comp (raw.comp xs)
  have grow (x : ℕ × List A) : (enc (skip x)).length ≤ (enc x).length+0 := by
    rcases x with ⟨j,xs⟩; by_cases hj : j=0
    · simp [skip,hj]
    · have sub := Nat.size_le_size (Nat.sub_le j 1)
      cases xs <;> simp [enc,skip,hj,encode,prodCode,pairBits_length,Nat.size_eq_bits_len] <;> omega
  let loop := ((skipP e a).iterateLinear 0 grow).comp (fuel.pair (Procedure.identity enc))
  let head := ((Procedure.first e (encode e)).comp (uncons e a)).comp (xs.comp loop)
  exact head.congrFun (fun ⟨j,l⟩ => by
    change (skip^[(encode e l).length] (j,l)).2.headD a = _
    rw [skip_iter]
    have len := length_le e l
    by_cases hj : j≤(encode e l).length
    · rw [min_eq_left hj]; simp [List.headD_eq_head?_getD]
    · have endAt : l.length≤(encode e l).length := len
      simp [min_eq_right (by omega : (encode e l).length≤j),List.drop_eq_nil_iff.mpr endAt,
        List.getElem?_eq_none (by omega : l.length≤j)])

end BinaryDelimitedList

end BinaryTapeArrays

section BinaryTapeFold

-- BinaryTapeFold
namespace BinaryDelimitedList
open OAI.ExactQuantumFactoring.BitStackProgram
variable {A C D X : Type}

private abbrev foldCode (ec : C → Word) (ea : A → Word) (ed : D → Word) :=
  prodCode ec (prodCode (encode ea) ed)

private def advanceFold (f : C × A × D → D) : C × List A × D → C × List A × D
  | (c,[],a) => (c,[],a)
  | (c,x::xs,a) => (c,xs,f (c,x,a))

private noncomputable def advanceFoldP (ec : C → Word) (ea : A → Word) (ed : D → Word) (a : A)
    {f : C × A × D → D} (p : Procedure (prodCode ec (prodCode ea ed)) ed f) :
    Procedure (foldCode ec ea ed) (foldCode ec ea ed) (advanceFold f) := by
  let record := prodCode (encode ea) ed
  let ctx := Procedure.first ec record
  let pair := Procedure.second ec record
  let xs := (Procedure.first (encode ea) ed).comp pair
  let acc := (Procedure.second (encode ea) ed).comp pair
  let raw := ((Procedure.identity (id : Word → Word)).precompose (encode ea)).comp xs
  let test := Procedure.head.comp raw
  let cut := (uncons ea a).comp xs
  let item := (Procedure.first ea (encode ea)).comp cut
  let tail := (Procedure.second ea (encode ea)).comp cut
  let next := ctx.pair (tail.pair (p.comp (ctx.pair (item.pair acc))))
  exact (Procedure.conditional test next (Procedure.identity (foldCode ec ea ed))).congrFun
    (by rintro ⟨c,(_|⟨x,xs⟩),d⟩ <;> rfl)

private theorem fold_iter (f : C × A × D → D) (i : ℕ) (c : C) (xs : List A) (a : D) :
    (advanceFold f)^[i] (c,xs,a) =
    (c,xs.drop i,(xs.take i).foldl (fun r x => f (c,x,r)) a) := by
  induction i generalizing xs a with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil => simpa [advanceFold] using ih [] a
    | cons x xs => simpa [advanceFold] using ih xs (f (c,x,a))

theorem encode_drop_length (e : A → Word) (xs : List A) (i : ℕ) :
    (encode e (xs.drop i)).length ≤ (encode e xs).length := by
  induction i generalizing xs with
  | zero => simp
  | succ i ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      exact (ih xs).trans (by simp [encode,pairBits_length]; omega)

/-- Fold a parsed list on an actual binary tape. A polynomial bound on the encoded
accumulator is required only for prefixes of the supplied, valid input. -/
noncomputable def foldInput {ex : X → Word} (ec : C → Word) (ea : A → Word) (ed : D → Word)
    (a : A) {f : C × A × D → D} (p : Procedure (prodCode ec (prodCode ea ed)) ed f)
    {c : X → C} {items : X → List A} {start : X → D} {fuel : X → ℕ}
    (ctx : Procedure ex ec c) (tokens : Procedure ex (encode ea) items)
    (initial : Procedure ex ed start) (driver : Procedure ex unaryCode fuel)
    (enough : ∀ x, (items x).length ≤ fuel x)
    (R : Polynomial ℕ) (size : ∀ x i, i≤fuel x →
      (ed (((items x).take i).foldl (fun r t => f (c x,t,r)) (start x))).length ≤
      R.eval (fuel x+(foldCode ec ea ed (c x,items x,start x)).length)) :
    Procedure ex ed (fun x => (items x).foldl (fun r t => f (c x,t,r)) (start x)) := by
  let setup := ctx.pair (tokens.pair initial)
  let Q := Polynomial.X+R
  have growth (x : X) (i : ℕ) (hi : i≤fuel x) :
      (foldCode ec ea ed ((advanceFold f)^[i] (c x,items x,start x))).length ≤
      Q.eval (fuel x+(foldCode ec ea ed (c x,items x,start x)).length) := by
    rw [fold_iter]
    have hd := encode_drop_length ea (items x) i
    have ha := size x i hi
    simp only [foldCode,prodCode,pairBits_length,Q,Polynomial.eval_add,Polynomial.eval_X] at *
    omega
  let loop := Procedure.runLoop driver setup (advanceFoldP ec ea ed a p) Q growth
  let acc := (Procedure.second (encode ea) ed).comp (Procedure.second ec (prodCode (encode ea) ed))
  exact (acc.comp loop).congrFun (fun x => by simp [Function.comp_def,fold_iter,List.take_of_length_le (enough x)])

end BinaryDelimitedList

end BinaryTapeFold

section BinaryTapeGuard

-- BinaryTapeGuard
namespace OAI.ExactQuantumFactoring.BitStackProgram.Procedure
open MetricMSO.Archive
variable {A B : Type} {ea : A → List Bool} {eb : B → List Bool}

/-- Dispatch on a computed bit with access to its proven value in each branch.
The register machine prefixes that bit, inspects it, and runs the corresponding program. -/
noncomputable def guarded {c : A → Bool} {f : A → B} (test : Procedure ea boolCode c)
    (yes : Procedure (fun x : {x // c x=true} => ea x.val) eb (fun x => f x.val))
    (no : Procedure (fun x : {x // c x=false} => ea x.val) eb (fun x => f x.val)) :
    Procedure ea eb f := by
  let tag : (x : A) → {x // c x=false} ⊕ {x // c x=true} := fun x =>
    if h : c x=true then .inr ⟨x,h⟩ else .inl ⟨x,Bool.eq_false_iff.mpr h⟩
  let enc := caseCode (fun x : {x // c x=false} => ea x.val) (fun x : {x // c x=true} => ea x.val)
  let raw := (identity (id : List Bool → List Bool)).precompose ea
  let mark : Procedure ea enc tag := (cons.comp (test.pair raw)).result (fun x => by
    by_cases h : c x=true
    · simp [tag,enc,caseCode,h,Function.comp_def]
    · simp [tag,enc,caseCode,h,Bool.eq_false_iff.mpr h,Function.comp_def])
  exact ((caseProcedure no yes).comp mark).congrFun (fun x => by
    by_cases h : c x=true <;> simp [tag,h,Function.comp_def])

/-- A sum view lets a parser retain the fields specific to the branch it selected. -/
noncomputable def caseView {L R : Type} {f : A → B} (view : A → L ⊕ R) (left : L → A) (right : R → A)
    (restore : ∀ a, Sum.elim left right (view a) = a)
    (select : Procedure ea boolCode (fun a => (view a).isRight))
    (p : Procedure (ea ∘ left) eb (f ∘ left)) (q : Procedure (ea ∘ right) eb (f ∘ right)) :
    Procedure ea eb f := by
  let enc := caseCode (ea ∘ left) (ea ∘ right)
  let raw := (identity (id : List Bool → List Bool)).precompose ea
  let mark : Procedure ea enc view := (cons.comp (select.pair raw)).result (fun a => by
    have eq := restore a
    cases h : view a with
    | inl x => simp only [h,Sum.elim_inl] at eq; simp [enc,caseCode,h,Function.comp_def,eq]
    | inr x => simp only [h,Sum.elim_inr] at eq; simp [enc,caseCode,h,Function.comp_def,eq])
  exact ((caseProcedure p q).comp mark).congrFun (fun a => by
    have eq := restore a
    cases h : view a with
    | inl x => simp only [h,Sum.elim_inl] at eq; simp [h,Function.comp_def,eq]
    | inr x => simp only [h,Sum.elim_inr] at eq; simp [h,Function.comp_def,eq])


end OAI.ExactQuantumFactoring.BitStackProgram.Procedure

end BinaryTapeGuard

section BinaryTapeLengthLists

-- BinaryTapeLengthLists
namespace BinaryDelimitedList
open OAI.ExactQuantumFactoring.BitStackProgram ExponomialAssortment.FPTAS
variable {A : Type}

/-- Flat binary length followed by the concatenation of the element encodings. -/
def flat (wire : A → Word) (xs : List A) := encodeNat xs.length ++ xs.flatMap wire

private abbrev S (A : Type) := List A × Word × List A
private def data (wire : A → Word) (s : S A) := (s.1.length,s.1.flatMap wire ++ s.2.1,s.2.2)
private abbrev fields (e : A → Word) := prodCode Nat.bits (prodCode (id : Word → Word) (encode e))
private def sc (wire e : A → Word) (s : S A) := fields e (data wire s)
private def step : S A → S A
  | ([],tail,acc) => ([],tail,acc)
  | (a::xs,tail,acc) => (xs,tail,a::acc)
private def nilState (x : Word × List A) : S A := ([],x)
private def consState (x : A × S A) : S A := (x.1::x.2.1,x.2.2)
private def view : S A → (Word × List A) ⊕ (A × S A)
  | ([],t) => .inl t
  | (a::xs,t) => .inr (a,xs,t)

private noncomputable def readStep (wire e : A → Word)
    (read : Procedure (fun x : A × Word => wire x.1 ++ x.2) (prodCode e (id : Word → Word)) id) :
    Procedure (sc wire e) (sc wire e) step := by
  let d := (Procedure.identity (fields e)).precompose (data wire)
  let n := (Procedure.first Nat.bits (prodCode (id : Word → Word) (encode e))).comp d
  let rest := (Procedure.second Nat.bits (prodCode (id : Word → Word) (encode e))).comp d
  let raw := (Procedure.first (id : Word → Word) (encode e)).comp rest
  let acc := (Procedure.second (id : Word → Word) (encode e)).comp rest
  let test := Procedure.boolNot.comp (Procedure.binaryZero.comp n)
  apply Procedure.caseView view nilState consState (by rintro ⟨xs,t⟩; cases xs <;> rfl)
  · exact test.congrFun (by rintro ⟨xs,t⟩; cases xs <;> simp [data,view,Function.comp_def])
  · exact (Procedure.identity (sc wire e)).precompose nilState
  · let inp := sc wire e ∘ consState
    let source : Procedure inp (fun x : A × Word => wire x.1 ++ x.2)
        (fun x => (x.1,x.2.1.flatMap wire ++ x.2.2.1)) :=
      (raw.precompose consState).result (by intro x; simp [consState,data,Function.comp_def,List.append_assoc])
    let parsed := read.comp source
    let item := (Procedure.first e (id : Word → Word)).comp parsed
    let tail := (Procedure.second e (id : Word → Word)).comp parsed
    let head := (cons e).comp (item.pair (acc.precompose consState))
    let num := Procedure.binarySub.comp ((n.precompose consState).pair (Procedure.constant inp Nat.bits 1))
    exact (num.pair (tail.pair head)).result (by intro x; rfl)

private theorem orbit (i : ℕ) (xs : List A) (tail : Word) (acc : List A) :
    step^[i] (xs,tail,acc) = (xs.drop i,tail,(xs.take i).reverse++acc) := by
  induction i generalizing xs acc with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil => simpa [step] using ih [] acc
    | cons a xs => simpa [step,List.append_assoc] using ih xs (a::acc)

theorem record_length (wire : A → Word) (xs : List A) (x : A) (h : x∈xs) :
    (wire x).length ≤ (xs.flatMap wire).length := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp
    · exact (ih h).trans (by simp)

private theorem count_flat (wire : A → Word) (hw : ∀ x, 0<(wire x).length) (xs : List A) :
    xs.length ≤ (xs.flatMap wire).length := by
  induction xs with
  | nil => simp
  | cons a xs ih => have pos := hw a; simp only [List.length_cons,List.flatMap_cons,List.length_append]; omega

/-- Read a flat length-prefixed list and leave the entire following word accessible.
An arbitrary polynomial element parser can be nested, including for ragged matrices. -/
noncomputable def parseFlat (wire e : A → Word) (a : A) (hw : ∀ x, 0<(wire x).length)
    (read : Procedure (fun x : A × Word => wire x.1 ++ x.2) (prodCode e (id : Word → Word)) id) :
    Procedure (fun x : List A × Word => flat wire x.1 ++ x.2) (prodCode (encode e) (id : Word → Word)) id := by
  let source := fun x : List A × Word => encodeNat x.1.length ++ (x.1.flatMap wire ++ x.2)
  let dec := BinaryTM2.self_delimiting_arithmetic_codecs.1.1.some
  let parsed := dec.precompose (fun x : List A × Word => (x.1.length,x.1.flatMap wire ++ x.2))
  let n := (Procedure.first Nat.bits (id : Word → Word)).comp parsed
  let raw := (Procedure.second Nat.bits (id : Word → Word)).comp parsed
  let start : Procedure source (sc wire e) (fun x => (x.1,x.2,[])) :=
    (n.pair (raw.pair (Procedure.constant source (encode e) []))).result (fun _ => rfl)
  let fuel := Procedure.length.precompose source
  let Q : Polynomial ℕ := 6*Polynomial.X+5+Polynomial.X*(2*(Polynomial.X+read.bound)+2)
  have size (x : List A × Word) (i : ℕ) (_hi : i≤(source x).length) :
      (sc wire e (step^[i] (x.1,x.2,[]))).length ≤
        Q.eval ((source x).length+(sc wire e (x.1,x.2,[])).length) := by
    let N := (source x).length+(sc wire e (x.1,x.2,[])).length
    have rawlen : (x.1.flatMap wire).length+x.2.length ≤ N := by
      dsimp only [N,source]; simp only [List.length_append]; omega
    have xn : x.1.length ≤ N := (count_flat wire hw x.1).trans (by omega)
    have rest : ((x.1.drop i).flatMap wire).length ≤ (x.1.flatMap wire).length := by
      have h := congrArg (fun ys : List A => (ys.flatMap wire).length) (List.take_append_drop i x.1)
      simp only [List.flatMap_append,List.length_append] at h; omega
    have hbound (v) (hv : v∈(x.1.take i).reverse) : (e v).length ≤ N+read.bound.eval N := by
      have mem : v∈x.1 := List.mem_of_mem_take (List.mem_reverse.mp hv)
      have wl := record_length wire x.1 v mem
      have vn : (wire v).length≤N := by omega
      have cap := read.output_length_le (v,[])
      simp only [prodCode,pairBits_length,List.append_nil,List.length_nil,id_eq] at cap
      exact (by omega : (e v).length ≤ (wire v).length+read.bound.eval (wire v).length).trans
        (Nat.add_le_add vn (Procedure.eval_nat_mono _ vn))
    have cnt : (x.1.take i).reverse.length≤N := by simp; omega
    have encoded := (encode_length_le e _ _ hbound).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ cnt) 1)
    have dim : (x.1.drop i).length ≤ N := by simp; omega
    have dimbits : (x.1.drop i).length.bits.length≤N := by
      rw [Nat.size_eq_bits_len]; exact (Nat.size_le.mpr (Nat.lt_two_pow_self (n:=(x.1.drop i).length))).trans dim
    rw [orbit,List.append_nil]
    change (sc wire e (_ ,x.2,_)).length ≤ Q.eval N
    simp only [sc,data,fields,prodCode,pairBits_length,id_eq,List.length_append,Q,Polynomial.eval_mul,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat]
    omega
  let loop := Procedure.runLoop fuel start (readStep wire e read) Q size
  let d := (Procedure.identity (fields e)).precompose (data wire)
  let payload := (Procedure.second Nat.bits (prodCode (id : Word → Word) (encode e))).comp (d.comp loop)
  let tail := (Procedure.first (id : Word → Word) (encode e)).comp payload
  let acc := (Procedure.second (id : Word → Word) (encode e)).comp payload
  let out := ((reverse e a).comp acc).pair tail
  have done : Procedure source (prodCode (encode e) (id : Word → Word)) id := out.congrFun (fun x => by
    have enough : x.1.length ≤ (source x).length := (count_flat wire hw x.1).trans (by
      simp [source] <;> omega)
    change ((step^[(source x).length] (x.1,x.2,[])).2.2.reverse,
      (data wire (step^[(source x).length] (x.1,x.2,[]))).2.1) = x
    rw [orbit]; simp [data,List.drop_eq_nil_iff.mpr enough,List.take_of_length_le enough])
  exact done.congrEncoding (by intro x; simp [source,flat,List.append_assoc]) (fun _ => rfl)

end BinaryDelimitedList

end BinaryTapeLengthLists

section CourcelleModelHeader

-- CourcelleModelHeader
namespace MetricMSO.Compiled.Header
open OAI.ExactQuantumFactoring.BitStackProgram
open ExponomialAssortment.FPTAS (encodeNat)
open HMBinPacking (OutputsWithin)

private abbrev Word := List Bool
private abbrev U := Bool × ℕ × Word
private abbrev ue := prodCode Procedure.boolCode (prodCode unaryCode (id : Word → Word))
private def afterBit (b : Bool) (s : U) : U :=
  if s.1 then (true,s.2.1,b::s.2.2)
  else if b then (false,s.2.1+1,s.2.2) else (true,s.2.1,s.2.2)

private noncomputable def afterP (b : Bool) : Procedure ue ue (afterBit b) := by
  let flag := Procedure.first Procedure.boolCode (prodCode unaryCode (id : Word → Word))
  let dataP := Procedure.second Procedure.boolCode (prodCode unaryCode (id : Word → Word))
  let n := (Procedure.first unaryCode (id : Word → Word)).comp dataP
  let val := (Procedure.second unaryCode (id : Word → Word)).comp dataP
  let yes := Procedure.constant ue Procedure.boolCode true
  let no := Procedure.constant ue Procedure.boolCode false
  let push := Procedure.cons.comp ((Procedure.constant ue Procedure.boolCode b).pair val)
  let suffix := yes.pair (n.pair push)
  let more := no.pair ((Procedure.unarySuccessor.comp n).pair val)
  let separator := yes.pair (n.pair val)
  cases b
  · exact (Procedure.conditional flag suffix separator).congrFun (by rintro ⟨flag,n,val⟩; cases flag <;> rfl)
  · exact (Procedure.conditional flag suffix more).congrFun (by rintro ⟨flag,n,val⟩; cases flag <;> rfl)

private theorem after_growth (b : Bool) (s : U) : (ue (afterBit b s)).length ≤ (ue s).length+2 := by
  rcases s with ⟨flag,n,v⟩
  cases flag <;> cases b <;> simp [afterBit,prodCode,pairBits_length,unaryCode,Procedure.boolCode] <;> omega

private lemma suffix (xs acc : Word) (n : ℕ) :
    xs.foldl (bitAction (afterBit false) (afterBit true)) (true,n,acc) = (true,n,xs.reverse++acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [List.foldl_cons,bitAction,afterBit,ih,List.append_assoc]

private lemma unary_read (n a : ℕ) (tail : Word) :
    (List.replicate n true ++ false::tail).foldl (bitAction (afterBit false) (afterBit true)) (false,a,[]) =
      (true,a+n,tail.reverse) := by
  induction n generalizing a with
  | zero => simp [bitAction,afterBit,suffix]
  | succ n ih => simp [List.replicate_succ,List.cons_append,bitAction,afterBit,ih,Nat.add_right_comm] <;> omega

private def unaryPlain (x : ℕ × Word) := List.replicate x.1 true ++ false::x.2

private noncomputable def parseUnary : Procedure unaryPlain (prodCode unaryCode (id : Word → Word)) id := by
  let dataP := Procedure.second Procedure.boolCode (prodCode unaryCode (id : Word → Word))
  let n := (Procedure.first unaryCode (id : Word → Word)).comp dataP
  let val := (Procedure.second unaryCode (id : Word → Word)).comp dataP
  let start := (Procedure.identity (id : Word → Word)).pair (Procedure.constant id ue (false,0,[]))
  let scan := (Procedure.foldBitsLinear (afterP false) (afterP true) 2 (after_growth false) (after_growth true)).comp start
  let out := (n.pair (Procedure.reverse.comp val)).comp scan
  exact (out.precompose unaryPlain).congrFun (fun ⟨i,x⟩ => by
    change (((unaryPlain (i,x)).foldl (bitAction (afterBit false) (afterBit true)) (false,0,[])).2.1,
      ((unaryPlain (i,x)).foldl (bitAction (afterBit false) (afterBit true)) (false,0,[])).2.2.reverse) = _
    simp only [unaryPlain,unary_read,Nat.zero_add,List.reverse_reverse,id_eq])

private abbrev S := ℕ × Word × Word
private abbrev se := prodCode Nat.bits (prodCode (id : Word → Word) id)
private def splitBit (b : Bool) (s : S) : S :=
  if s.1=0 then (0,s.2.1,b::s.2.2) else (s.1-1,b::s.2.1,s.2.2)

private noncomputable def splitP (b : Bool) : Procedure se se (splitBit b) := by
  let n := Procedure.first Nat.bits (prodCode (id : Word → Word) id)
  let fields := Procedure.second Nat.bits (prodCode (id : Word → Word) id)
  let l := (Procedure.first (id : Word → Word) (id : Word → Word)).comp fields
  let r := (Procedure.second (id : Word → Word) (id : Word → Word)).comp fields
  let val := Procedure.constant se Procedure.boolCode b
  let low := Procedure.binarySub.comp (n.pair (Procedure.constant se Nat.bits 1))
  let yes := (Procedure.constant se Nat.bits 0).pair (l.pair (Procedure.cons.comp (val.pair r)))
  let no := low.pair ((Procedure.cons.comp (val.pair l)).pair r)
  exact (Procedure.conditional (Procedure.binaryZero.comp n) yes no).congrFun (by
    intro s; simp [splitBit,Function.comp_def])

private lemma split_growth (b : Bool) (s : S) : (se (splitBit b s)).length ≤ (se s).length+2 := by
  rcases s with ⟨n,l,r⟩
  have sub := Nat.size_le_size (Nat.sub_le n 1)
  by_cases h : n=0 <;>
    simp [splitBit,h,prodCode,pairBits_length,Nat.size_eq_bits_len] <;> omega

private lemma split_value (xs : Word) (n : ℕ) (l r : Word) :
    xs.foldl (bitAction (splitBit false) (splitBit true)) (n,l,r) =
      (n-xs.length,(xs.take n).reverse++l,(xs.drop n).reverse++r) := by
  induction xs generalizing n l r with
  | nil => simp
  | cons b xs ih =>
    cases n with
    | zero => cases b <;> simp [bitAction,splitBit,ih,List.append_assoc]
    | succ n => cases b <;> simp [bitAction,splitBit,ih,List.append_assoc]

noncomputable def takeDrop : Procedure (prodCode Nat.bits (id : Word → Word))
    (prodCode (id : Word → Word) id) (fun x => (x.2.take x.1,x.2.drop x.1)) := by
  let e := prodCode Nat.bits (id : Word → Word)
  let n := Procedure.first Nat.bits (id : Word → Word)
  let w := Procedure.second Nat.bits (id : Word → Word)
  let nilP := Procedure.constant e (id : Word → Word) ([] : Word)
  let start := w.pair (n.pair (nilP.pair nilP))
  let scan := (Procedure.foldBitsLinear (splitP false) (splitP true) 2 (split_growth false) (split_growth true)).comp start
  let lr := (Procedure.second Nat.bits (prodCode (id : Word → Word) id)).comp scan
  exact ((Procedure.reverse.parallel Procedure.reverse).comp lr).congrFun (fun ⟨n,w⟩ => by
    change ((w.foldl (bitAction (splitBit false) (splitBit true)) (n,[],[])).2.1.reverse,
      (w.foldl (bitAction (splitBit false) (splitBit true)) (n,[],[])).2.2.reverse) = _
    simp [split_value])

private def underUnary {α : Type} (e : α → Word) (x : ℕ × α) := unaryPlain (x.1,e x.2)
def underNat {α : Type} (e : α → Word) (x : ℕ × α) := encodeNat x.1 ++ e x.2
private def vector (x : Word × Word) := encodeNat x.1.length ++ x.1 ++ x.2

private noncomputable def readVector : Procedure vector (prodCode (id : Word → Word) id) id := by
  let decoder := BinaryTM2.self_delimiting_arithmetic_codecs.1.1.some
  let P := (takeDrop.comp decoder).precompose (fun x : Word × Word => (x.1.length,x.1++x.2))
  have eq : (fun x : Word × Word => encodeNat x.1.length ++ (x.1++x.2)) = vector := by
    funext x; simp [vector,List.append_assoc]
  rw [← eq]; exact P.congrFun (by intro x; simp [Function.comp_def])

private noncomputable def unaryField {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β}
    (p : Procedure ea eb f) : Procedure (underUnary ea) (prodCode unaryCode eb) (fun x => (x.1,f x.2)) := by
  let q := parseUnary.precompose (fun x : ℕ × α => (x.1,ea x.2))
  let lifted : Procedure (underUnary ea) (prodCode unaryCode ea) id := q.result (fun _ => rfl)
  exact ((Procedure.identity unaryCode).parallel p).comp lifted

noncomputable def natField {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β}
    (p : Procedure ea eb f) : Procedure (underNat ea) (prodCode Nat.bits eb) (fun x => (x.1,f x.2)) := by
  let dec := BinaryTM2.self_delimiting_arithmetic_codecs.1.1.some
  let q := dec.precompose (fun x : ℕ × α => (x.1,ea x.2))
  let lifted : Procedure (underNat ea) (prodCode Nat.bits ea) id := q.result (fun _ => rfl)
  exact ((Procedure.identity Nat.bits).parallel p).comp lifted

/-- The evaluator's header, with a framed copy of the actual final-state flags and
the unevaluated complete prefix-coded weighted tree. -/
abbrev output := prodCode Nat.bits (prodCode unaryCode (prodCode unaryCode (prodCode (id : Word → Word) id)))

theorem model_header_machine : ∃ (M : Turing.TM2ComputableAux Bool Bool) (t : Polynomial ℕ),
    ∀ (task : Task) (p : Model), OutputsWithin M (p.encode task)
      (output (task.index,p.maxState,p.witnessLength,p.final,encodeTerm p.tree)) (t.eval (p.encode task).length+1) := by
  let P := natField (unaryField (unaryField readVector))
  obtain ⟨M,hM⟩ := BinaryTM2.run_bitstack_procedure P
  refine ⟨M,P.bound,?_⟩
  intro task p
  have eq : p.encode task = underNat (underUnary (underUnary vector))
      (task.index,p.maxState,p.witnessLength,p.final,encodeTerm p.tree) := by
    simp [Model.encode,underNat,underUnary,unaryPlain,vector,List.append_assoc]
    change (List.replicate p.maxState true ++ [false]) ++ ((List.replicate p.witnessLength true ++ [false]) ++ _) = _
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [eq]; exact hM _

def input (x : Task × Model) := x.2.encode x.1
def parts (x : Task × Model) := (x.1.index,x.2.maxState,x.2.witnessLength,x.2.final,encodeTerm x.2.tree)

noncomputable def parse : Procedure input output parts := by
  let P := natField (unaryField (unaryField readVector))
  apply (P.precompose parts).congrEncoding _ (fun _ => rfl)
  intro x
  change underNat (underUnary (underUnary vector)) (parts x) = x.2.encode x.1
  symm
  simp [parts,Model.encode,underNat,underUnary,unaryPlain,vector,List.append_assoc]
  change (List.replicate x.2.maxState true ++ [false]) ++ ((List.replicate x.2.witnessLength true ++ [false]) ++ _) = _
  simp only [List.append_assoc,List.cons_append,List.nil_append]

end MetricMSO.Compiled.Header

end CourcelleModelHeader

section BinaryTapeStreams

-- BinaryTapeStreams
namespace BinaryDelimitedList
open OAI.ExactQuantumFactoring.BitStackProgram
variable {A B C : Type}

/-- Run one fixed indexed table program with a context-dependent unary bound. -/
noncomputable def rangeIn {ec : C → Word} {eb : B → Word} {f : C × ℕ → B} {bound : C → ℕ}
    (n : Procedure ec unaryCode bound) (body : Procedure (prodCode ec Nat.bits) eb f) :
    Procedure ec (encode eb) (fun x => (List.range (bound x)).map (fun i => f (x,i))) :=
  (tabulate ec eb body).comp (n.pair (Procedure.identity ec))

/-- Retain a consumed prefix in its original representation, using the measured length
of the remaining suffix. This preserves even leading zero coordinates. -/
noncomputable def retainPrefix (wire : A → Word)
    (tail : Procedure (fun x : A × Word => wire x.1 ++ x.2) (id : Word → Word) Prod.snd) :
    Procedure (fun x : A × Word => wire x.1 ++ x.2) (prodCode wire (id : Word → Word)) id := by
  let raw := (Procedure.identity (id : Word → Word)).precompose (fun x : A × Word => wire x.1 ++ x.2)
  let n := Procedure.unarySub.comp ((Procedure.length.comp raw).pair (Procedure.length.comp tail))
  let P := MetricMSO.Compiled.Header.takeDrop.comp ((Procedure.unaryToBits.comp n).pair raw)
  exact P.result (fun ⟨a,t⟩ => by simp [Function.comp_def,prodCode])

private def streamData (wire : A → Word) (x : List A × List A) := (x.1.flatMap wire,x.2)
private abbrev accE (e : A → Word) := prodCode (id : Word → Word) (encode e)
private def memE (wire e : A → Word) := accE e ∘ streamData wire
private def advance : List A × List A → List A × List A
  | ([],acc) => ([],acc)
  | (x::xs,acc) => (xs,x::acc)

private def streamView : List A × List A → List A ⊕ (A × List A × List A)
  | ([],acc) => .inl acc
  | (x::xs,acc) => .inr (x,xs,acc)
private def nilS (acc : List A) : List A × List A := ([],acc)
private def consS (s : A × List A × List A) := (s.1::s.2.1,s.2.2)

private noncomputable def stepP (wire e : A → Word) (hw : ∀ x, 0<(wire x).length)
    (read : Procedure (fun x : A × Word => wire x.1 ++ x.2) (prodCode e (id : Word → Word)) id) :
    Procedure (memE wire e) (memE wire e) advance := by
  let p := (Procedure.identity (accE e)).precompose (streamData wire)
  let raw := (Procedure.first (id : Word → Word) (encode e)).comp p
  let acc := (Procedure.second (id : Word → Word) (encode e)).comp p
  let test := Procedure.boolNot.comp (Procedure.isEmpty.comp raw)
  apply Procedure.caseView streamView nilS consS (by rintro ⟨xs,acc⟩; cases xs <;> rfl)
  · exact test.congrFun (by
      rintro ⟨xs,acc⟩
      cases xs with
      | nil => rfl
      | cons a xs =>
        change (!(wire a ++ xs.flatMap wire).isEmpty) = true
        have pos := hw a; cases h : wire a <;> simp_all)
  · exact (Procedure.identity (memE wire e)).precompose nilS
  · let inp := memE wire e ∘ consS
    let src : Procedure inp (fun x : A × Word => wire x.1 ++ x.2) (fun x => (x.1,x.2.1.flatMap wire)) :=
      (raw.precompose consS).result (fun _ => rfl)
    let val := read.comp src
    let a := (Procedure.first e (id : Word → Word)).comp val
    let tail := (Procedure.second e (id : Word → Word)).comp val
    exact (tail.pair ((cons e).comp (a.pair (acc.precompose consS)))).result (fun _ => rfl)

private theorem run (i : ℕ) (xs acc : List A) :
    advance^[i] (xs,acc) = (xs.drop i,(xs.take i).reverse++acc) := by
  induction i generalizing xs acc with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil => simpa [advance] using ih [] acc
    | cons a xs => simpa [advance,List.append_assoc] using ih xs (a::acc)

/-- Tokenize a flat stream with a polynomial prefix reader. No token count is supplied.
Reverse order suits a stack evaluator for prefix-coded binary terms. -/
noncomputable def parseReverse (wire e : A → Word) (hw : ∀ x, 0<(wire x).length)
    (read : Procedure (fun x : A × Word => wire x.1 ++ x.2) (prodCode e (id : Word → Word)) id) :
    Procedure (List.flatMap wire) (encode e) List.reverse := by
  let src := List.flatMap wire
  let raw := (Procedure.identity (id : Word → Word)).precompose src
  let fuel := Procedure.length.comp raw
  let start : Procedure src (memE wire e) (fun xs => (xs,[])) :=
    (raw.pair (Procedure.constant src (encode e) [])).result (fun _ => rfl)
  let Q : Polynomial ℕ := 3*Polynomial.X+4+Polynomial.X*(2*(Polynomial.X+read.bound)+2)
  have count (xs : List A) : xs.length ≤ (src xs).length := by
    induction xs with
    | nil => rfl
    | cons a xs ih => have := hw a; simp only [src,List.flatMap_cons,List.length_append,List.length_cons] at *; omega
  have growth (xs : List A) (i : ℕ) (_ : i≤(src xs).length) :
      (memE wire e (advance^[i] (xs,[]))).length ≤ Q.eval ((src xs).length+(memE wire e (xs,[])).length) := by
    let N := (src xs).length+(memE wire e (xs,[])).length
    have base : (xs.flatMap wire).length≤N := Nat.le_add_right _ _
    have xlen := (count xs).trans base
    have rest : ((xs.drop i).flatMap wire).length≤N := by
      have eq := congrArg (fun ys : List A => (ys.flatMap wire).length) (List.take_append_drop i xs)
      simp only [List.flatMap_append,List.length_append] at eq; omega
    have cell (v) (hv : v∈(xs.take i).reverse) : (e v).length ≤ N+read.bound.eval N := by
      have vn := (record_length wire xs v (List.mem_of_mem_take (List.mem_reverse.mp hv))).trans base
      have cap := read.output_length_le (v,[])
      simp only [prodCode,pairBits_length,List.append_nil,List.length_nil,id_eq] at cap
      exact (by omega : (e v).length ≤ (wire v).length+read.bound.eval (wire v).length).trans
        (Nat.add_le_add vn (Procedure.eval_nat_mono _ vn))
    have nle : (xs.take i).reverse.length≤N := by simp; omega
    have acc := (encode_length_le e _ _ cell).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ nle) 1)
    rw [run,List.append_nil]
    change (memE wire e (_,_)).length ≤ Q.eval N
    simp only [memE,Function.comp_apply,accE,streamData,prodCode,pairBits_length,id_eq,Q,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
    omega
  let loop := Procedure.runLoop fuel start (stepP wire e hw read) Q growth
  let acc := (Procedure.second (id : Word → Word) (encode e)).comp ((Procedure.identity (accE e)).precompose (streamData wire))
  exact (acc.comp loop).congrFun (fun xs => by
    change (advance^[(src xs).length] (xs,[])).2 = _
    rw [run,List.append_nil,List.take_of_length_le (count xs)])

end BinaryDelimitedList

end BinaryTapeStreams

section BinaryTapeListQueries

-- BinaryTapeListQueries
namespace BinaryDelimitedList
open OAI.ExactQuantumFactoring.BitStackProgram
variable {A B C : Type}

namespace FileLocalBinaryTapeListQueriesunitE
abbrev unitE := fun _ : Unit => ([] : Word)
end FileLocalBinaryTapeListQueriesunitE
open FileLocalBinaryTapeListQueriesunitE (unitE)

noncomputable def countP (e : A → Word) (a : A) : Procedure (encode e) unaryCode List.length := by
  let state := prodCode unitE (prodCode e unaryCode)
  let value := (Procedure.second e unaryCode).comp (Procedure.second unitE (prodCode e unaryCode))
  let step := Procedure.unarySuccessor.comp value
  let ctx := Procedure.constant (encode e) unitE ()
  let xs := Procedure.identity (encode e)
  let empty := Procedure.constant (encode e) unaryCode 0
  let fuel := Procedure.length.comp ((Procedure.identity (id : Word → Word)).precompose (encode e))
  have size (ys : List A) (k : ℕ) : ys.foldl (fun n _ => n+1) k = k+ys.length := by
    induction ys generalizing k with
    | nil => simp
    | cons x ys ih => simp [ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  let P := foldInput unitE e unaryCode a step ctx xs empty fuel (length_le e) Polynomial.X (by
    intro ys i hi
    change (unaryCode (((ys.take i).foldl (fun n _ => n+1) 0))).length ≤ _
    rw [size]; simp only [unaryCode,List.length_replicate,Nat.zero_add,Polynomial.eval_X]
    exact (List.length_take_le _ _).trans (Nat.le_add_right_of_le (by exact hi)))
  exact P.congrFun (fun ys => by simpa using size ys 0)

noncomputable def mapWith (ec : C → Word) (ea : A → Word) (eb : B → Word) (a : A)
    {f : C × A → B} (p : Procedure (prodCode ec ea) eb f) :
    Procedure (prodCode ec (encode ea)) (encode eb) (fun x => x.2.map (fun y => f (x.1,y))) := by
  let base := prodCode ec (encode ea)
  let ctx := Procedure.first ec (encode ea)
  let xs := Procedure.second ec (encode ea)
  let n := (countP ea a).comp xs
  let whole := Procedure.first base Nat.bits
  let i := Procedure.second base Nat.bits
  let elem := (get ea a).comp (i.pair (xs.comp whole))
  let item := p.comp ((ctx.comp whole).pair elem)
  let P := rangeIn n item
  exact P.congrFun (fun z => by
    apply List.ext_getElem
    · simp [Function.comp_def]
    · intro i hi hj
      have h : i<z.2.length := by simpa using hj
      simp [Function.comp_def,List.getElem?_eq_getElem h])

theorem wire_sublist (e : A → Word) {xs ys : List A} (h : xs.Sublist ys) :
    (encode e xs).length ≤ (encode e ys).length := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => simp only [encode,List.length_cons,pairBits_length]; omega
  | cons_cons a _ ih => simp only [encode,List.length_cons,pairBits_length]; omega

theorem wire_append (e : A → Word) (xs ys : List A) :
    (encode e (xs++ys)).length+1 = (encode e xs).length+(encode e ys).length := by
  induction xs with
  | nil => simp [encode,Nat.add_comm]
  | cons x xs ih =>
    simp only [List.cons_append,encode,List.length_cons,pairBits_length] at *
    omega

theorem wire_reverse (e : A → Word) (xs : List A) : (encode e xs.reverse).length = (encode e xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons]
    have h := wire_append e xs.reverse [x]
    simp only [encode,List.length_cons,pairBits_length,List.length_nil] at h ⊢
    omega

private theorem select_acc (p : A → Bool) (xs acc : List A) :
    xs.foldl (fun r x => if p x then x::r else r) acc = (xs.filter p).reverse++acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h,ih,List.append_assoc]

/-- Filter a tape list using a context-dependent decision procedure and preserve
its original order. The selected fields are a sublist of the input. -/
noncomputable def filterWith (ec : C → Word) (e : A → Word) (a : A)
    {f : C × A → Bool} (p : Procedure (prodCode ec e) Procedure.boolCode f) :
    Procedure (prodCode ec (encode e)) (encode e) (fun x => x.2.filter (fun y => f (x.1,y))) := by
  let ex := prodCode ec (encode e)
  let ctx := Procedure.first ec (encode e)
  let xs := Procedure.second ec (encode e)
  let n := (countP e a).comp xs
  let cx := Procedure.first ec (prodCode e (encode e))
  let fields := Procedure.second ec (prodCode e (encode e))
  let head := (Procedure.first e (encode e)).comp fields
  let pile := (Procedure.second e (encode e)).comp fields
  let step := Procedure.conditional (p.comp (cx.pair head)) ((cons e).comp fields) pile
  let P := foldInput ec e (encode e) a step ctx xs (Procedure.constant ex (encode e) []) n
    (fun _ => le_rfl) Polynomial.X (by
      rintro ⟨c,xs⟩ i hi
      change (encode e ((xs.take i).foldl (fun acc x => if f (c,x) then x::acc else acc) [])).length ≤ _
      rw [select_acc,List.append_nil,wire_reverse]
      have sub := (List.filter_sublist (l:=xs.take i) (p:=fun x => f (c,x))).trans (List.take_sublist i xs)
      have h := wire_sublist e sub
      simp only [Function.comp_apply,Polynomial.eval_X,prodCode,pairBits_length]
      omega)
  exact ((reverse e a).comp P).congrFun (by
    rintro ⟨c,xs⟩
    change ((xs.foldl (fun r x => if f (c,x) then x::r else r) []).reverse) = _
    simp [select_acc])

end BinaryDelimitedList

end BinaryTapeListQueries

section BinaryTapeListAssembly

-- BinaryTapeListAssembly
namespace BinaryDelimitedList
open OAI.ExactQuantumFactoring.BitStackProgram
variable {A : Type}

namespace FileLocalBinaryTapeListAssemblybits
abbrev bits := (id : Word → Word)
end FileLocalBinaryTapeListAssemblybits
open FileLocalBinaryTapeListAssemblybits (bits)
private def records (e : A → Word) (xs : List A) := xs.flatMap (fun x => true::quoteBits (e x))

private theorem as_records (e : A → Word) (xs : List A) : encode e xs = records e xs ++ [false] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encode,records,pairBits,ih,List.append_assoc]

noncomputable def appendP (e : A → Word) : Procedure (prodCode (encode e) (encode e)) (encode e)
    (fun x => x.1++x.2) := by
  let ex := prodCode (encode e) (encode e)
  let asBits := (Procedure.identity bits).precompose (encode e)
  let a := asBits.comp (Procedure.first (encode e) (encode e))
  let b := asBits.comp (Procedure.second (encode e) (encode e))
  let len := Procedure.unaryToBits.comp (Procedure.length.comp a)
  let n := Procedure.binarySub.comp (len.pair (Procedure.constant ex Nat.bits 1))
  let front := (Procedure.first bits bits).comp (MetricMSO.Compiled.Header.takeDrop.comp (n.pair a))
  exact (Procedure.append.comp (front.pair b)).result (fun x => by
    simp [Function.comp_def,as_records,records,List.append_assoc])

private theorem flatten_acc (xs : List (List A)) (acc : List A) :
    xs.foldl (·++·) acc = acc++xs.flatten := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simpa [List.append_assoc] using ih (acc++x)

private theorem flatten_bound (e : A → Word) (xs : List (List A)) :
    (encode e xs.flatten).length ≤ (encode (encode e) xs).length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have h := wire_append e x xs.flatten
    simp only [List.flatten_cons,encode,List.length_cons,pairBits_length]
    omega

noncomputable def flattenP (e : A → Word) : Procedure (encode (encode e)) (encode e) List.flatten := by
  let unitE := fun _ : Unit => ([] : Word)
  let ex := encode (encode e)
  let r := Procedure.second unitE (prodCode (encode e) (encode e))
  let st := (appendP e).comp ((Procedure.swap (encode e) (encode e)).comp r)
  let P := foldInput unitE (encode e) (encode e) [] st (Procedure.constant ex unitE ()) (Procedure.identity ex)
    (Procedure.constant ex (encode e) []) (countP (encode e) []) (fun _ => le_rfl) Polynomial.X (by
      intro xs i _
      change (encode e ((xs.take i).foldl (·++·) [])).length ≤ _
      rw [flatten_acc,List.nil_append]
      have h := (flatten_bound e (xs.take i)).trans (wire_sublist (encode e) (List.take_sublist i xs))
      simp only [Polynomial.eval_X]
      change _ ≤ xs.length+(prodCode unitE (prodCode ex (encode e)) ((),xs,[])).length
      simp only [prodCode,pairBits_length]
      change _ ≤ xs.length+(2*(unitE ()).length+(2*(encode (encode e) xs).length+_+1)+1)
      omega)
  exact P.congrFun (fun xs => by simpa using flatten_acc xs [])

end BinaryDelimitedList

end BinaryTapeListAssembly

section BinaryTapeFirstIndex

-- BinaryTapeFirstIndex
namespace OAI.ExactQuantumFactoring.BitStackProgram.Procedure
variable {A : Type} (e : A → List Bool)
private abbrev countPair := prodCode unaryCode unaryCode
private abbrev stateFrame := prodCode e countPair

private def descend (pred : A → ℕ → Bool) (x : A × ℕ × ℕ) :=
  let j := x.2.1-1
  (x.1,j,if pred x.1 j then j else x.2.2)

private noncomputable def descendP {pred : A → ℕ → Bool}
    (p : Procedure (prodCode unaryCode e) boolCode (fun z => pred z.2 z.1)) :
    Procedure (stateFrame e) (stateFrame e) (descend pred) := by
  let ctx := first e countPair
  let t := second e countPair
  let j := unaryPred.comp ((first unaryCode unaryCode).comp t)
  let saved := (second unaryCode unaryCode).comp t
  let test := p.comp (j.pair ctx)
  exact (ctx.pair (j.pair (conditional test j saved))).congrFun (fun _ => rfl)

private theorem descending {pred : A → ℕ → Bool} (c : A) (n a : ℕ) :
    ((descend pred)^[n] (c,n,a)).2.2 = ((List.range n).find? (pred c)).getD a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change ((descend pred)^[n] (c,n,if pred c n then n else a)).2.2 = _
    rw [ih,List.range_succ,List.find?_append]
    cases h : (List.range n).find? (pred c) <;> cases j : pred c n <;> simp [h,j]

private theorem bounds {pred : A → ℕ → Bool} (i n a : ℕ) (c : A) :
    let z := (descend pred)^[i] (c,n,a)
    z.1=c ∧ z.2.1≤n ∧ z.2.2≤n+a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize (descend pred)^[i] (c,n,a) = z at *
    obtain ⟨hc,hj,hk⟩ := ih
    refine ⟨hc,?_,?_⟩
    · change z.2.1-1 ≤ n; omega
    · change (if pred z.1 (z.2.1-1) then z.2.1-1 else z.2.2) ≤ n+a
      split <;> omega

/-- Search the first successful index below an explicitly supplied unary bound.
Both the predicate's input index and the default are ordinary tape data. -/
noncomputable def firstIndex {pred : A → ℕ → Bool}
    (p : Procedure (prodCode unaryCode e) boolCode (fun z => pred z.2 z.1)) :
    Procedure (stateFrame e) unaryCode (fun x => ((List.range x.2.1).find? (pred x.1)).getD x.2.2) := by
  let t := second e countPair
  let n := (first unaryCode unaryCode).comp t
  let Q : Polynomial ℕ := 3*Polynomial.X+4
  let P := runLoop n (identity (stateFrame e)) (descendP e p) Q (by
    rintro ⟨c,n,a⟩ i _
    obtain ⟨hc,hj,ha⟩ := bounds (pred:=pred) i n a c
    change (stateFrame e ((descend pred)^[i] (c,n,a))).length ≤ Q.eval (n+(stateFrame e (c,n,a)).length)
    generalize (descend pred)^[i] (c,n,a) = z at *
    change z.1=c at hc; change z.2.1≤n at hj; change z.2.2≤n+a at ha
    simp only [stateFrame,countPair,prodCode,pairBits_length,unaryCode,List.length_replicate,
      id_eq,Function.comp_apply,Q,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,hc]
    omega)
  exact (((second unaryCode unaryCode).comp t).comp P).congrFun (by rintro ⟨c,n,a⟩; exact descending c n a)

end OAI.ExactQuantumFactoring.BitStackProgram.Procedure

end BinaryTapeFirstIndex

section BinaryUnaryPairing

-- BinaryUnaryPairing
namespace OAI.ExactQuantumFactoring.BitStackProgram.Procedure
private abbrev uu := prodCode unaryCode unaryCode

noncomputable def unaryLt : Procedure uu boolCode (fun x => decide (x.1<x.2)) := by
  let a := first unaryCode unaryCode
  let b := second unaryCode unaryCode
  exact (unaryLe.comp ((unarySuccessor.comp a).pair b)).congrFun (fun _ => rfl)

/-- Mathlib's numerical pairing, on unary parameter tapes. -/
noncomputable def pairNatUnary : Procedure uu unaryCode (fun x => Nat.pair x.1 x.2) := by
  let a := first unaryCode unaryCode
  let b := second unaryCode unaryCode
  let bb := unaryMul.comp (b.pair b)
  let aa := unaryMul.comp (a.pair a)
  let left := unaryAdd.comp (bb.pair a)
  let right := unaryAdd.comp ((unaryAdd.comp (aa.pair a)).pair b)
  exact (conditional unaryLt left right).congrFun (fun x => by simp [Function.comp_def,Nat.pair])

noncomputable def sqrtUnary : Procedure unaryCode unaryCode Nat.sqrt := by
  let j := first unaryCode unaryCode
  let n := second unaryCode unaryCode
  let jp := unarySuccessor.comp j
  let test := unaryLt.comp (n.pair (unaryMul.comp (jp.pair jp)))
  let P := (firstIndex unaryCode (pred:=fun n j => decide (n<(j+1)*(j+1))) test).comp
    ((identity unaryCode).pair (unarySuccessor.pair (constant unaryCode unaryCode 0)))
  exact P.congrFun (fun n => by
    have hh : (List.range (n+1)).find? (fun j => decide (n<(j+1)*(j+1))) = some n.sqrt := by
      apply List.find?_range_eq_some.mpr
      refine ⟨decide_eq_true (Nat.sqrt_lt.mp (Nat.lt_succ_self _)),List.mem_range.mpr (Nat.lt_succ_of_le (Nat.sqrt_le_self n)),?_⟩
      intro j hj
      have := Nat.le_sqrt.mp (Nat.succ_le_of_lt hj)
      simp [Nat.not_lt.mpr this]
    change ((List.range (n+1)).find? (fun j => decide (n<(j+1)*(j+1)))).getD 0 = n.sqrt
    rw [hh]; rfl)

noncomputable def unpairNatUnary : Procedure unaryCode uu Nat.unpair := by
  let n := identity unaryCode
  let s := sqrtUnary
  let d := unarySub.comp (n.pair (unaryMul.comp (s.pair s)))
  let yes := d.pair s
  let no := s.pair (unarySub.comp (d.pair s))
  exact (conditional (unaryLt.comp (d.pair s)) yes no).congrFun (fun n => by simp [Function.comp_def,Nat.unpair])

end OAI.ExactQuantumFactoring.BitStackProgram.Procedure

end BinaryUnaryPairing

section CourcelleIncidenceEnvironment

-- CourcelleIncidenceEnvironment
namespace MetricMSO.Incidence
open scoped Classical
noncomputable section

abbrev Edge (I : Instance) := ↥I.G.edgeSet
abbrev Entity (I : Instance) := Fin I.n ⊕ Edge I

def vertexSet (I : Instance) (S : Finset (Fin I.n)) : Finset (Entity I) :=
  S.map ⟨Sum.inl,Sum.inl_injective⟩

def edgeSet (I : Instance) (S : Finset (Sym2 (Fin I.n))) : Finset (Entity I) :=
  Finset.univ.filter fun x => match x with | .inl _ => False | .inr e => e.val ∈ S

def field (I : Instance) (ρ : Env I.n) : Kind → List (Finset (Entity I))
  | .v => ρ.v.map fun a => {Sum.inl a}
  | .e => ρ.e.map fun a => edgeSet I {a}
  | .vs => ρ.s.map (vertexSet I)
  | .es => ρ.es.map (edgeSet I)

def entry {E : Type} (xs : List (Finset E)) (j : ℕ) := xs[j]?.getD ∅

def vertexFlag (I : Instance) : Entity I → Bool | .inl _ => true | .inr _ => false

def vertexPredicate (I : Instance) (j : ℕ) : Entity I → Prop
  | .inl a => ∃ h : j < I.q, a ∈ I.vpred ⟨j,h⟩
  | .inr _ => False

def edgePredicate (I : Instance) (j : ℕ) : Entity I → Prop
  | .inl _ => False
  | .inr a => ∃ h : j < I.q', a.val ∈ I.epred ⟨j,h⟩

def graphRelation (I : Instance) : Entity I → Entity I → Prop
  | .inl a,.inl b => I.G.Adj a b
  | .inr d,.inl a => a ∈ d.val
  | _,_ => False

def Legal (I : Instance) (ρ : Env I.n) : Prop :=
  (∀ d ∈ ρ.e, d ∈ I.G.edgeSet) ∧ ∀ S ∈ ρ.es, ∀ d ∈ S, d ∈ I.G.edgeSet

structure Reads {k : ℕ} {L : Type} (I : Instance) (ρ : Env I.n)
    (c : Alphabet k L) (v : Entity I → L) : Prop where
  vertex : ∀ x, c.vertex (v x) = vertexFlag I x
  vp : ∀ j x, c.vp j (v x) = true ↔ vertexPredicate I j x
  ep : ∀ j x, c.ep j (v x) = true ↔ edgePredicate I j x
  slot : ∀ s j x, c.slot s j (v x) = true ↔ x ∈ entry (field I ρ s) j
  depth : ∀ s, c.depth s = (field I ρ s).length

/-- One actual binding, carrying a proof of graph membership for edge values. -/
inductive Binding (I : Instance)
  | vert (a : Fin I.n)
  | edge (d : Edge I)
  | vertices (S : Finset (Fin I.n))
  | edges (D : Finset (Edge I))

namespace Binding
variable {I : Instance}
def kind : Binding I → Kind | .vert _ => .v | .edge _ => .e | .vertices _ => .vs | .edges _ => .es
def values : Binding I → Finset (Entity I)
  | .vert a => {.inl a}
  | .edge d => {.inr d}
  | .vertices S => vertexSet I S
  | .edges D => D.map ⟨Sum.inr,Sum.inr_injective⟩

def applyEnv (b : Binding I) (ρ : Env I.n) : Env I.n :=
  match b with
  | .vert a => {ρ with v := ρ.v ++ [a]}
  | .edge d => {ρ with e := ρ.e ++ [d.val]}
  | .vertices S => {ρ with s := ρ.s ++ [S]}
  | .edges D => {ρ with es := ρ.es ++ [D.map (Function.Embedding.subtype _)]}

theorem legal (b : Binding I) (ρ : Env I.n) (h : Legal I ρ) : Legal I (b.applyEnv ρ) := by
  obtain ⟨he,hs⟩ := h
  cases b with
  | vert | vertices => exact ⟨he,hs⟩
  | edge d => exact ⟨by intro e h; rcases List.mem_append.mp h with hi|hi; exact he _ hi; simpa using (List.mem_singleton.mp hi ▸ d.property),hs⟩
  | edges D =>
    refine ⟨he,?_⟩
    intro S h e he'
    rcases List.mem_append.mp h with hi|hi
    · exact hs _ hi _ he'
    · obtain rfl := List.mem_singleton.mp hi
      obtain ⟨d,_,rfl⟩ := Finset.mem_map.mp he'
      exact d.property

theorem tagged (b : Binding I) {x : Entity I} (hx : x ∈ b.values) :
    vertexFlag I x = b.kind.vertex := by
  cases b <;> cases x <;> simp_all [values,kind,Kind.vertex,vertexFlag,vertexSet]

theorem single (b : Binding I) (h : b.kind.point = true) : b.values.card = 1 := by
  cases b <;> simp_all [kind,Kind.point,values]

private lemma edge_single (a : Edge I) : edgeSet I {a.val} = {Sum.inr a} := by
  ext e
  cases e <;> simp [edgeSet,Subtype.ext_iff]

private lemma edge_many (D : Finset (Edge I)) :
    edgeSet I (D.map (Function.Embedding.subtype _)) = D.map ⟨Sum.inr,Sum.inr_injective⟩ := by
  ext e
  cases e <;> simp [edgeSet,Function.Embedding.coe_subtype,Subtype.ext_iff]

theorem fields (b : Binding I) (ρ : Env I.n) (s : Kind) :
    field I (b.applyEnv ρ) s =
      if s = b.kind then field I ρ s ++ [b.values] else field I ρ s := by
  cases b <;> cases s <;> simp [applyEnv,field,kind,values,edge_single,edge_many]

end Binding

theorem entry_append {E : Type} (xs : List (Finset E)) (S : Finset E) (j : ℕ) :
    entry (xs++[S]) j = if j=xs.length then S else entry xs j := by
  by_cases h : j=xs.length
  · subst j; simp [entry,List.getElem?_append_right]
  · by_cases low : j < xs.length
    · simp [entry,List.getElem?_append_left low,h]
    · have hi : (xs++[S]).length ≤ j := by simp; omega
      simp [entry,List.getElem?_eq_none hi,List.getElem?_eq_none (by omega : xs.length ≤ j),h]

variable {k : ℕ} {L : Type} {I : Instance} {ρ : Env I.n} {c : Alphabet k L} {v : Entity I → L}

theorem Reads.extend (h : Reads I ρ c v) (b : Binding I) (m : Entity I → Bool)
    (hm : ∀ x, (c.typed b.kind (v x) && m x) = true ↔ x ∈ b.values) :
    Reads I (b.applyEnv ρ) (c.extend b.kind) (fun e => (v e,m e)) := by
  refine ⟨h.vertex,h.vp,h.ep,?_,?_⟩
  · intro s j x
    change (if s=b.kind ∧ j=c.depth b.kind then c.typed b.kind (v x) && m x else c.slot s j (v x)) = true ↔ _
    rw [Binding.fields]
    by_cases eq : s=b.kind
    · subst s
      simp only [if_true,true_and,entry_append,h.depth]
      by_cases hj : j=(field I ρ b.kind).length <;> simp [hj,hm,h.slot]
    · simp only [eq,false_and,if_false,h.slot]
  · intro s
    simp only [Alphabet.extend,h.depth,Binding.fields]
    by_cases eq : s=b.kind <;> simp [eq]

/-- Convert all legal typed masks back to public graph values, including unordered edges.
An individual binding exists exactly when its typed set has cardinality one. -/
theorem binding_of_set (I : Instance) (s : Kind) (S : Finset (Entity I))
    (typed : ∀ x ∈ S, vertexFlag I x = s.vertex) (single : s.point = true → S.card = 1) :
    ∃ b : Binding I, b.kind = s ∧ b.values = S := by
  classical
  cases s with
  | v =>
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (single rfl)
    subst S
    have tag := typed x (Finset.mem_singleton_self _)
    cases x with
    | inl a => exact ⟨.vert a,rfl,rfl⟩
    | inr d => contradiction
  | e =>
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (single rfl)
    subst S
    have tag := typed x (Finset.mem_singleton_self _)
    cases x with
    | inl a => contradiction
    | inr d => exact ⟨.edge d,rfl,rfl⟩
  | vs =>
    refine ⟨.vertices (Finset.univ.filter fun a => Sum.inl a ∈ S),rfl,?_⟩
    ext x
    cases x with
    | inl a => simp [Binding.values,vertexSet]
    | inr d =>
      have h : Sum.inr d ∉ S := fun he => Bool.noConfusion (typed _ he)
      simp [Binding.values,vertexSet,h]
  | es =>
    refine ⟨.edges (Finset.univ.filter fun d => Sum.inr d ∈ S),rfl,?_⟩
    ext x
    cases x with
    | inr a => simp [Binding.values]
    | inl v =>
      have h : Sum.inl v ∉ S := fun he => Bool.noConfusion (typed _ he)
      simp [Binding.values,h]

theorem choose_binding {s : Kind} (reads : Reads I ρ c v) (Q : Binding I → Prop)
    (P : (Entity I → Bool) → Prop)
    (hp : ∀ b : Binding I, b.kind = s → ∀ m,
      (∀ e, (c.typed s (v e) && m e) = true ↔ e ∈ b.values) → (P m ↔ Q b)) :
    choose c v s P ↔ ∃ b, b.kind = s ∧ Q b := by
  classical
  constructor
  · rintro ⟨m,size,good⟩
    let S := Finset.univ.filter fun e => (c.typed s (v e) && m e) = true
    have mem (e) : (c.typed s (v e) && m e) = true ↔ e ∈ S := by simp [S]
    have typed (e) (he : e ∈ S) : vertexFlag I e = s.vertex := by
      have first := (Bool.and_eq_true_iff.mp ((mem e).mpr he)).1
      simpa [Alphabet.typed,reads.vertex] using first
    obtain ⟨b,hb,hS⟩ := binding_of_set I s S typed size
    exact ⟨b,hb,(hp b hb m (fun e => hS ▸ mem e)).mp good⟩
  · rintro ⟨b,hb,hQ⟩
    subst s
    let m := fun e => decide (e ∈ b.values)
    have mem (e) : (c.typed b.kind (v e) && m e) = true ↔ e ∈ b.values := by
      simp only [m,Bool.and_eq_true,decide_eq_true_eq,and_iff_right_iff_imp]
      intro he
      simp [Alphabet.typed,reads.vertex,b.tagged he]
    refine ⟨m,?_,(hp b rfl m mem).mpr hQ⟩
    intro pt
    have hS : (Finset.univ.filter fun e => (c.typed b.kind (v e) && m e) = true) = b.values := by
      ext e; simp [mem]
    unfold amount
    rw [hS]; exact b.single pt

end
end MetricMSO.Incidence

end CourcelleIncidenceEnvironment

section CourcelleOrderedEntities

-- CourcelleOrderedEntities
namespace MetricMSO.Compiler
open MetricMSO.Incidence
open scoped Classical
noncomputable section

abbrev Pair (I : Instance) := Fin I.n × Fin I.n
def oriented (I : Instance) (z : Pair I) := z.1 < z.2 ∧ I.G.Adj z.1 z.2

def pairs (I : Instance) := ((List.finRange I.n) ×ˢ (List.finRange I.n)).filter (fun z => decide (oriented I z))

theorem mem_pairs (I : Instance) (z : Pair I) : z∈pairs I ↔ oriented I z  := by rcases z with ⟨a,b⟩; simp [pairs,List.mem_product]

private def toEdge (I : Instance) (z : {p // p∈pairs I}) : Edge I :=
  ⟨s(z.val.1,z.val.2),((mem_pairs I z.val).mp z.property).2⟩

def orderedEdges (I : Instance) := (pairs I).attach.map (toEdge I)

private theorem strict_injective (I : Instance) : Function.Injective (toEdge I) := by
  intro x y h
  have eq := Sym2.mk_eq_mk_iff.mp (congrArg Subtype.val h)
  rcases eq with eq|eq
  · exact Subtype.ext eq
  · have hx := ((mem_pairs I x.val).mp x.property).1
    have hy := ((mem_pairs I y.val).mp y.property).1
    change x.val=y.val.swap at eq
    rw [eq] at hx
    exact False.elim (lt_asymm hy hx)

private theorem edge_mem (I : Instance) (d : Edge I) : d∈orderedEdges I := by
  rcases d with ⟨d,hd⟩
  induction d using Sym2.inductionOn with
  | _ a b =>
    change I.G.Adj a b at hd
    rcases lt_trichotomy a b with hab|rfl|hba
    · let z : {p // p∈pairs I} := ⟨(a,b),(mem_pairs I _).mpr ⟨hab,hd⟩⟩
      exact List.mem_map.mpr ⟨z,List.mem_attach _ _,rfl⟩
    · exact (I.G.loopless.irrefl _ hd).elim
    · let z : {p // p∈pairs I} := ⟨(b,a),(mem_pairs I _).mpr ⟨hba,I.G.symm.symm a b hd⟩⟩
      exact List.mem_map.mpr ⟨z,List.mem_attach _ _,Subtype.ext Sym2.eq_swap⟩

/-- The public vertex order followed by the single increasing orientation of each edge. -/
def entities (I : Instance) : List (Entity I) :=
  (List.finRange I.n).map Sum.inl ++ (orderedEdges I).map Sum.inr

theorem entities_nodup (I : Instance) : (entities I).Nodup := by
  have hp : (pairs I).Nodup := ((List.nodup_finRange I.n).product (List.nodup_finRange I.n)).filter _
  have he : (orderedEdges I).Nodup := hp.attach.map (strict_injective I)
  apply List.Nodup.append ((List.nodup_finRange I.n).map Sum.inl_injective) (he.map Sum.inr_injective)
  intro x hx hy
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  simpa using hy

theorem entities_complete (I : Instance) (e : Entity I) : e∈entities I := by
  cases e <;> simp [entities,edge_mem]

def entityPair (I : Instance) : Entity I → ℕ × ℕ
  | .inl a => (a.val,a.val)
  | .inr d => (d.val.inf.val,d.val.sup.val)

theorem encoded_entities (I : Instance) :
    (entities I).map (entityPair I) =
    (List.range I.n).map (fun a => (a,a)) ++ (pairs I).map (fun p => (p.1.val,p.2.val)) := by
  simp only [entities,List.map_append,List.map_map]
  congr 1
  · apply List.ext_getElem <;> simp [entityPair,Function.comp_def]
  · change ((pairs I).attach.map (toEdge I)).map (fun e => (e.val.inf.val,e.val.sup.val)) = _
    rw [List.map_map]
    have h : (fun x : {p // p∈pairs I} => ((toEdge I x).val.inf.val,(toEdge I x).val.sup.val)) =
        (fun x => (x.val.1.val,x.val.2.val)) := by
      funext x
      have lt := ((mem_pairs I x.val).mp x.property).1
      simp [toEdge,inf_eq_left.mpr lt.le,sup_eq_right.mpr lt.le]
    change ((pairs I).attach.map (fun x => ((toEdge I x).val.inf.val,(toEdge I x).val.sup.val))) = _
    rw [h]
    apply List.ext_getElem <;> simp

/-- Reading only the increasing actual edges gives the public weight-row order. -/
theorem map_ordered_edges {A : Type} (I : Instance) (f : Sym2 (Fin I.n) → A) :
    (orderedEdges I).map (fun e => f e.val) =
      (List.ofFn fun a : Fin I.n => (List.ofFn fun b : Fin I.n =>
        if a < b ∧ I.G.Adj a b then [f s(a,b)] else []).flatten).flatten := by
  have simplify (xs : List (Pair I)) : (xs.filter (fun p => decide (oriented I p))).map
      (fun p => f s(p.1,p.2)) = xs.flatMap (fun p => if oriented I p then [f s(p.1,p.2)] else []) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => by_cases h : oriented I x <;> simp [h,ih]
  have cast : (orderedEdges I).map (fun e => f e.val) = (pairs I).map (fun p => f s(p.1,p.2)) := by
    unfold orderedEdges
    rw [List.map_map]
    apply List.ext_getElem <;> simp [toEdge,Function.comp_def]
  rw [cast,pairs,simplify]
  change (((List.finRange I.n).flatMap fun a => (List.finRange I.n).map (fun b => (a,b)))).flatMap _ = _
  simp only [List.ofFn_eq_map,←List.flatMap_def,List.flatMap_assoc,List.flatMap_map,Function.comp_def,oriented]
  congr 1;funext a;congr 1;funext b
  by_cases h : a < b ∧ I.G.Adj a b <;> simp [h]

end
end MetricMSO.Compiler

end CourcelleOrderedEntities

section CourcelleCompilerInput

-- CourcelleCompilerInput
namespace MetricMSO.Compiler
open OAI.ExactQuantumFactoring.BitStackProgram
open ExponomialAssortment.FPTAS (encodeNat)

abbrev Word := List Bool
namespace FileLocalCourcelleCompilerInputbits
abbrev bits := (id : Word → Word)
end FileLocalCourcelleCompilerInputbits
open FileLocalCourcelleCompilerInputbits (bits)
private abbrev pairBitsCode := prodCode bits bits

structure Input where
  task : Task
  I : Instance
  rV : ℕ
  rE : ℕ
  φ : Formula
  w : Weights I rV rE

noncomputable def Input.code (x : Input) := encodeInput x.task x.I x.φ x.rV x.rE x.w

open Classical in
noncomputable def adjBits (I : Instance) :=
  (List.ofFn fun a : Fin I.n => List.ofFn fun b : Fin I.n => decide (I.G.Adj a b)).flatten

open Classical in
noncomputable def vertexBits (I : Instance) :=
  (List.ofFn fun j => List.ofFn fun a : Fin I.n => decide (a ∈ I.vpred j)).flatten

open Classical in
noncomputable def edgeBits (I : Instance) :=
  (List.ofFn fun j => (List.ofFn fun a : Fin I.n => List.ofFn fun b : Fin I.n =>
    decide (s(a,b) ∈ I.epred j)).flatten).flatten

theorem rectangle {A : Type} (m n : ℕ) (f : Fin m → Fin n → A) :
    (List.ofFn fun i => List.ofFn (f i)).flatten.length = m*n := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ]; simp [ih,Nat.succ_mul,Nat.add_comm]

private theorem rectangle3 {A : Type} (q m n : ℕ) (f : Fin q → Fin m → Fin n → A) :
    (List.ofFn fun i => (List.ofFn fun j => List.ofFn (f i j)).flatten).flatten.length = q*(m*n) := by
  induction q with
  | zero => simp
  | succ q ih => rw [List.ofFn_succ,List.flatten_cons,List.length_append,rectangle,ih,Nat.succ_mul]; omega

noncomputable def suffix (x : Input) := x.φ.encode ++ encodeNat x.rV ++ encodeNat x.rE ++
  (if x.task.weighted then encodeWeights x.w else [])

private noncomputable def edges (x : Input) := encodeNat x.I.q' ++ edgeBits x.I ++ suffix x
private noncomputable def vertices (x : Input) := encodeNat x.I.q ++ vertexBits x.I ++ edges x
private noncomputable def graph (x : Input) := encodeNat x.I.n ++ adjBits x.I ++ vertices x

private theorem input_eq (x : Input) : x.code = encodeNat x.task.index ++ graph x := by
  simp [Input.code,encodeInput,encodeInstance,encodeGraph,graph,vertices,edges,adjBits,vertexBits,edgeBits,suffix,List.append_assoc]

variable {A : Type} {ea : A → Word}

private noncomputable def number {n : A → ℕ} {tail : A → Word}
    (p : Procedure ea bits (fun x => encodeNat (n x) ++ tail x)) :
    Procedure ea (prodCode Nat.bits bits) (fun x => (n x,tail x)) := by
  let parser := BinaryTM2.self_delimiting_arithmetic_codecs.1.1.some
  let raw := p.result (ec:=fun z : ℕ × Word => encodeNat z.1 ++ z.2) (h:=fun x => (n x,tail x)) (fun _ => rfl)
  exact parser.comp raw

private noncomputable def block {front tail : A → Word}
    (size : Procedure ea Nat.bits (fun x => (front x).length))
    (p : Procedure ea bits (fun x => front x ++ tail x)) :
    Procedure ea pairBitsCode (fun x => (front x,tail x)) :=
  (Compiled.Header.takeDrop.comp (size.pair p)).congrFun (by intro x; simp [Function.comp_def])

def recordCode := prodCode Nat.bits (prodCode Nat.bits (prodCode bits (prodCode Nat.bits
  (prodCode bits (prodCode Nat.bits (prodCode bits bits))))))

noncomputable def record (x : Input) :=
  (x.task.index,x.I.n,adjBits x.I,x.I.q,vertexBits x.I,x.I.q',edgeBits x.I,suffix x)

/-- Read each public adjacency and predicate matrix directly from the input, in its
specified order. Zero-dimensional blocks consume no bits even with a large signature. -/
noncomputable def parseInput : Procedure Input.code recordCode record := by
  let raw := ((Procedure.identity bits).precompose Input.code).congrFun input_eq
  let head := number raw
  let tag := (Procedure.first Nat.bits bits).comp head
  let graphP := (Procedure.second Nat.bits bits).comp head
  let parseN := number (n:=fun x : Input => x.I.n) (tail:=fun x => adjBits x.I++vertices x)
    (graphP.congrFun (by intro x; simp [Function.comp_def,graph,List.append_assoc]))
  let n := (Procedure.first Nat.bits bits).comp parseN
  let matrix := (Procedure.second Nat.bits bits).comp parseN
  let square := Procedure.binaryMul.comp (n.pair n)
  let G := block (front:=fun x : Input => adjBits x.I) (tail:=vertices)
    (square.congrFun (by intro x; symm; exact rectangle _ _ _)) matrix
  let graphData := (Procedure.first bits bits).comp G
  let vRaw := (Procedure.second bits bits).comp G
  let parseV := number (n:=fun x : Input => x.I.q) (tail:=fun x => vertexBits x.I++edges x)
    (vRaw.congrFun (by intro x; simp [Function.comp_def,vertices,List.append_assoc]))
  let q := (Procedure.first Nat.bits bits).comp parseV
  let V := block (front:=fun x : Input => vertexBits x.I) (tail:=edges)
    ((Procedure.binaryMul.comp (q.pair n)).congrFun (by intro x; symm; exact rectangle _ _ _))
    ((Procedure.second Nat.bits bits).comp parseV)
  let vertexData := (Procedure.first bits bits).comp V
  let eRaw := (Procedure.second bits bits).comp V
  let parseE := number (n:=fun x : Input => x.I.q') (tail:=fun x => edgeBits x.I++suffix x)
    (eRaw.congrFun (by intro x; simp [Function.comp_def,edges,List.append_assoc]))
  let q' := (Procedure.first Nat.bits bits).comp parseE
  let E := block (front:=fun x : Input => edgeBits x.I) (tail:=suffix)
    ((Procedure.binaryMul.comp (q'.pair square)).congrFun (by intro x; symm; exact rectangle3 _ _ _ _))
    ((Procedure.second Nat.bits bits).comp parseE)
  exact tag.pair (n.pair (graphData.pair (q.pair (vertexData.pair (q'.pair E)))))

end MetricMSO.Compiler

end CourcelleCompilerInput

section CourcelleGraphEntitiesMachine

-- CourcelleGraphEntitiesMachine
namespace MetricMSO.Compiler
open OAI.ExactQuantumFactoring.BitStackProgram
namespace FileLocalCourcelleGraphEntitiesMachinebits
abbrev bits := (id : Word → Word)
end FileLocalCourcelleGraphEntitiesMachinebits
open FileLocalCourcelleGraphEntitiesMachinebits (bits)
abbrev graphE := prodCode unaryCode bits
abbrev pointE := prodCode Nat.bits Nat.bits
abbrev pointsE := BinaryDelimitedList.encode pointE

theorem flat_bit {m n : ℕ} (f : Fin m → Fin n → Bool) (a : Fin m) (b : Fin n) :
    ((List.ofFn fun i => List.ofFn (f i)).flatten[a.val*n+b.val]?) = some (f a b) := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    refine Fin.cases ?_ (fun i => ?_) a
    · rw [List.ofFn_succ,List.flatten_cons,List.getElem?_append_left (by simp [b.isLt])]
      simp [b.isLt]
    · rw [List.ofFn_succ,List.flatten_cons,List.getElem?_append_right (by simp [Nat.succ_mul]; omega)]
      simp only [List.length_ofFn,Fin.val_succ,Nat.succ_mul]
      rw [show i.val*n+n+b.val-n = i.val*n+b.val by omega]
      exact ih _ i

def grid (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => (List.range n).map (fun j => (i,j))

noncomputable def gridP : Procedure unaryCode pointsE grid := by
  let context := prodCode unaryCode Nat.bits
  let n := Procedure.first unaryCode Nat.bits
  let ci := Procedure.first context Nat.bits
  let i := (Procedure.second unaryCode Nat.bits).comp ci
  let j := Procedure.second context Nat.bits
  let row := BinaryDelimitedList.rangeIn n (i.pair j)
  let rows := BinaryDelimitedList.rangeIn (Procedure.identity unaryCode) row
  exact ((BinaryDelimitedList.flattenP pointE).comp rows).congrFun (fun n => by simp [Function.comp_def,grid,List.flatMap_def])

def edgeTest (x : ℕ × Word) (p : ℕ × ℕ) := decide (p.1<p.2) && ((x.2[p.1*x.1+p.2]?).getD false)

noncomputable def edgeTestP : Procedure (prodCode graphE pointE) Procedure.boolCode (fun z => edgeTest z.1 z.2) := by
  let ctx := Procedure.first graphE pointE
  let n := (Procedure.unaryToBits.comp (Procedure.first unaryCode bits)).comp ctx
  let matrix := (Procedure.second unaryCode bits).comp ctx
  let p := Procedure.second graphE pointE
  let a := (Procedure.first Nat.bits Nat.bits).comp p
  let b := (Procedure.second Nat.bits Nat.bits).comp p
  let lt := Procedure.boolNot.comp (Procedure.binaryLe.comp (b.pair a))
  let off := Procedure.binaryAdd.comp ((Procedure.binaryMul.comp (a.pair n)).pair b)
  let read := Procedure.head.comp ((Procedure.second bits bits).comp (Compiled.Header.takeDrop.comp (off.pair matrix)))
  exact (Procedure.boolAnd.comp (lt.pair read)).congrFun (fun x => by
    simp [Function.comp_def,edgeTest,List.headD_eq_head?_getD,List.head?_drop]
    by_cases h : x.2.1<x.2.2 <;> simp_all [Nat.not_le.mpr, Nat.le_of_not_gt])

def points (x : ℕ × Word) := (List.range x.1).map (fun a => (a,a)) ++ (grid x.1).filter (edgeTest x)

noncomputable def pointsP : Procedure graphE pointsE points := by
  let n := Procedure.first unaryCode bits
  let a := Procedure.second graphE Nat.bits
  let vs := BinaryDelimitedList.rangeIn n (a.pair a)
  let es := (BinaryDelimitedList.filterWith graphE pointE (0,0) edgeTestP).comp
    ((Procedure.identity graphE).pair (gridP.comp n))
  exact (BinaryDelimitedList.appendP pointE).comp (vs.pair es)

private theorem grids (n : ℕ) :
    (((List.finRange n) ×ˢ (List.finRange n)).map (fun p => (p.1.val,p.2.val))) = grid n := by
  have h : (List.finRange n).map Fin.val = List.range n := by apply List.ext_getElem <;> simp
  change ((List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (i,j)))).map _ = _
  rw [grid,←h]
  simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]

/-- The computed entity order agrees with the graph's vertices and increasing undirected
edges, using exactly the ordering of the public adjacency and weight matrices. -/
theorem points_correct (I : Instance) : points (I.n,adjBits I) = (entities I).map (entityPair I) := by
  classical
  rw [encoded_entities]
  unfold points
  congr 1
  rw [←grids]
  simp only [pairs,List.filter_map]
  congr 1
  apply List.filter_congr
  intro p _
  apply Bool.eq_iff_iff.mpr
  simp [edgeTest,adjBits,flat_bit,oriented]
  exact Iff.of_eq (@decide_eq_true_eq (oriented I p) (Classical.propDecidable _)).symm

end MetricMSO.Compiler

end CourcelleGraphEntitiesMachine

section BinaryTapeListUpdate

-- BinaryTapeListUpdate
namespace BinaryDelimitedList
open OAI.ExactQuantumFactoring.BitStackProgram
variable {A : Type}

noncomputable def isEmptyP (e : A → Word) : Procedure (encode e) Procedure.boolCode List.isEmpty := by
  let raw := (Procedure.identity (id : Word → Word)).precompose (encode e)
  exact (Procedure.boolNot.comp (Procedure.head.comp raw)).congrFun (by rintro (_|⟨a,xs⟩) <;> rfl)

/-- Write one record at the indicated binary index; an out-of-range write leaves the list intact. -/
noncomputable def setP (e : A → Word) (a : A) :
    Procedure (prodCode Nat.bits (prodCode e (encode e))) (encode e) (fun z => z.2.2.set z.1 z.2.1) := by
  let enc := prodCode Nat.bits (prodCode e (encode e))
  let atIdx := Procedure.first Nat.bits (prodCode e (encode e))
  let args := Procedure.second Nat.bits (prodCode e (encode e))
  let xs := (Procedure.second e (encode e)).comp args
  let n := (countP e a).comp xs
  let base := Procedure.first enc Nat.bits
  let i := Procedure.second enc Nat.bits
  let old := (get e a).comp (i.pair (xs.comp base))
  let newValue := ((Procedure.first e (encode e)).comp args).comp base
  let eq := Procedure.boolAnd.comp ((Procedure.binaryLe.comp (i.pair (atIdx.comp base))).pair
    (Procedure.binaryLe.comp ((atIdx.comp base).pair i)))
  let out := rangeIn n (Procedure.conditional eq newValue old)
  exact out.congrFun (by
    rintro ⟨j,b,xs⟩
    apply List.ext_getElem
    · simp [Function.comp_def]
    · intro i hi hj
      have ix : i<xs.length := by simpa using hj
      by_cases eq : i=j
      · subst j; simp [Function.comp_def,ix,List.getElem_set]
      · have h : ¬(i ≤ j ∧ j ≤ i) := fun p => eq (Nat.le_antisymm p.1 p.2)
        have v : ((decide (i ≤ j)) && (decide (j ≤ i)))=false := by simpa using h
        simp [Function.comp_def,ix,List.getElem_set,eq,Ne.symm eq,v] <;> omega)

theorem set_size (e : A → Word) (a x : A) (xs : List A) (j d : ℕ)
    (budget : (e x).length ≤ (e ((xs[j]?).getD a)).length+d) :
    (encode e (xs.set j x)).length ≤ (encode e xs).length+2*d := by
  induction xs generalizing j with
  | nil => simp [encode]
  | cons y ys ih =>
    cases j with
    | zero =>
      change (e x).length ≤ (e y).length+d at budget
      simp only [List.set_cons_zero,encode,List.length_cons,pairBits_length]
      omega
    | succ j =>
      have h := ih j budget
      simp only [List.set_cons_succ,encode,List.length_cons,pairBits_length]
      omega

end BinaryDelimitedList

end BinaryTapeListUpdate

section WeightedTreeAutomatonArithmetic

-- WeightedTreeAutomatonArithmetic
namespace BinaryTreeAutomata.Optimum
open OAI.ExactQuantumFactoring.BitStackProgram
open HMBinPacking (OutputsWithin)

private abbrev Fields := Bool × ℤ × ℕ × ℕ
def fields : Optimum → Fields
  | .impossible => (false,0,0,0)
  | .value c n k => (true,c,n,k)

private abbrev natPair := prodCode Nat.bits Nat.bits
private abbrev payload := prodCode intCode natPair
private abbrev encoding := prodCode Procedure.boolCode payload

/-- A feasibility bit, a signed binary cost, a binary count, and a binary witness key. -/
def binaryCode (x : Optimum) : List Bool := encoding (fields x)

private noncomputable def feasible := (Procedure.first Procedure.boolCode payload).precompose fields
private noncomputable def dataP := (Procedure.second Procedure.boolCode payload).precompose fields
private noncomputable def costP := (Procedure.first intCode natPair).comp dataP
private noncomputable def numbersP := (Procedure.second intCode natPair).comp dataP
private noncomputable def waysP := (Procedure.first Nat.bits Nat.bits).comp numbersP
private noncomputable def keyP := (Procedure.second Nat.bits Nat.bits).comp numbersP

private abbrev inputCode := prodCode binaryCode binaryCode

noncomputable def combineProcedure : Procedure inputCode binaryCode (fun x => combine x.1 x.2) := by
  let a := Procedure.first binaryCode binaryCode
  let b := Procedure.second binaryCode binaryCode
  let has := Procedure.boolAnd.comp ((feasible.comp a).pair (feasible.comp b))
  let c := Procedure.intAdd.comp ((costP.comp a).pair (costP.comp b))
  let n := Procedure.binaryMul.comp ((waysP.comp a).pair (waysP.comp b))
  let k := Procedure.binaryAdd.comp ((keyP.comp a).pair (keyP.comp b))
  let yes := (Procedure.constant inputCode Procedure.boolCode true).pair (c.pair (n.pair k))
  let no := Procedure.constant inputCode encoding (fields .impossible)
  apply (Procedure.conditional has yes no).result
  rintro ⟨x,y⟩
  cases x <;> cases y <;> rfl

noncomputable def chooseProcedure : Procedure inputCode binaryCode (fun x => choose x.1 x.2) := by
  let a := Procedure.first binaryCode binaryCode
  let b := Procedure.second binaryCode binaryCode
  let ca := costP.comp a
  let cb := costP.comp b
  let lt := Procedure.intSign.comp (Procedure.intSub.comp (ca.pair cb))
  let gt := Procedure.intSign.comp (Procedure.intSub.comp (cb.pair ca))
  let na := waysP.comp a
  let nb := waysP.comp b
  let ka := keyP.comp a
  let kb := keyP.comp b
  let n := Procedure.binaryAdd.comp (na.pair nb)
  let k := Procedure.conditional (Procedure.binaryLe.comp (ka.pair kb)) kb ka
  let tied := (Procedure.constant inputCode Procedure.boolCode true).pair (ca.pair (n.pair k))
  let left := ((Procedure.identity encoding).precompose fields).comp a
  let right := ((Procedure.identity encoding).precompose fields).comp b
  let order := Procedure.conditional lt left (Procedure.conditional gt right tied)
  apply (Procedure.conditional (feasible.comp a) (Procedure.conditional (feasible.comp b) order left) right).result
  rintro ⟨x,y⟩
  cases x with
  | impossible => cases y <;> rfl
  | value c n k =>
    cases y with
    | impossible => rfl
    | value d m j =>
      change encoding (if decide (c-d < 0) then fields (.value c n k)
        else if decide (d-c < 0) then fields (.value d m j)
        else (true,c,n+m,if decide (k≤j) then j else k)) =
          encoding (fields (choose (.value c n k) (.value d m j)))
      simp only [decide_eq_true_eq,sub_neg,choose]
      congr 1
      split_ifs <;> simp_all [fields,max_def]

/-- Two fixed finite-alphabet machines perform the two semiring operations, with a
polynomial bound in the total bit length of their operands. -/
theorem binary_arithmetic_machines :
    ∃ (A M : Turing.TM2ComputableAux Bool Bool) (p q : Polynomial ℕ), ∀ x y : Optimum,
      OutputsWithin A (prodCode binaryCode binaryCode (x,y)) (binaryCode (choose x y))
        (p.eval (prodCode binaryCode binaryCode (x,y)).length + 1) ∧
      OutputsWithin M (prodCode binaryCode binaryCode (x,y)) (binaryCode (combine x y))
        (q.eval (prodCode binaryCode binaryCode (x,y)).length + 1) := by
  obtain ⟨A,ha⟩ := BinaryTM2.run_bitstack_procedure chooseProcedure
  obtain ⟨M,hm⟩ := BinaryTM2.run_bitstack_procedure combineProcedure
  exact ⟨A,M,chooseProcedure.bound,combineProcedure.bound,fun x y => ⟨ha (x,y),hm (x,y)⟩⟩

end BinaryTreeAutomata.Optimum

end WeightedTreeAutomatonArithmetic

section CourcelleLeafMachine

-- CourcelleLeafMachine
namespace MetricMSO.Compiled
open BinaryTreeAutomata ExponomialAssortment.FPTAS
open OAI.ExactQuantumFactoring.BitStackProgram
open HMBinPacking (OutputsWithin)

private abbrev Word := List Bool
private abbrev rawRow := ℕ × ℕ × ℤ × ℕ × Word
private def data (l : Leaf) (tail : Word) : rawRow := (l.off,l.on,l.weight,l.key,tail)
private abbrev nums := prodCode Nat.bits (id : Word → Word)
private abbrev costs := prodCode intCode nums
private abbrev second := prodCode Nat.bits costs
private abbrev decoded := prodCode Nat.bits second
def leafWire (l : Leaf) := encodeTerm (.leaf l)

private def underInt {α : Type} (e : α → Word) (x : ℤ × α) := encodeInt x.1 ++ e x.2

private noncomputable def intField {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β}
    (p : Procedure ea eb f) : Procedure (underInt ea) (prodCode intCode eb) (fun x => (x.1,f x.2)) := by
  let dec := BinaryTM2.self_delimiting_arithmetic_codecs.2.1.1.some
  let q := dec.precompose (fun x : ℤ × α => (x.1,ea x.2))
  let lifted : Procedure (underInt ea) (prodCode intCode ea) id := q.result (fun _ => rfl)
  exact ((Procedure.identity intCode).parallel p).comp lifted

private noncomputable def parseLeaf :
    Procedure (fun x : Leaf × Word => leafWire x.1 ++ x.2) decoded (fun x => data x.1 x.2) := by
  let rest := Procedure.identity (id : Word → Word)
  let fields := Header.natField (Header.natField (intField (Header.natField rest)))
  let code := Header.underNat (Header.underNat (underInt (Header.underNat (id : Word → Word))))
  let parse := (fields.comp (Procedure.unprefix code false)).precompose (fun x : Leaf × Word => data x.1 x.2)
  have eq : (fun x : Leaf × Word => false::code (data x.1 x.2)) = (fun x => leafWire x.1 ++ x.2) := by
    funext x; simp [code,data,leafWire,Header.underNat,underInt,encodeTerm,List.append_assoc]
  rw [← eq]; exact parse

noncomputable def leafTail : Procedure (fun x : Leaf × Word => leafWire x.1 ++ x.2)
    (id : Word → Word) Prod.snd :=
  (Procedure.second Nat.bits (id : Word → Word)).comp
    ((Procedure.second intCode nums).comp ((Procedure.second Nat.bits costs).comp
      ((Procedure.second Nat.bits second).comp parseLeaf)))

private noncomputable def parseOne : Procedure leafWire decoded (fun l => data l []) := by
  let P := parseLeaf.precompose (fun l : Leaf => (l,[]))
  simpa only [List.append_nil] using P

private noncomputable def equalP : Procedure (prodCode Nat.bits Nat.bits) Procedure.boolCode
    (fun x => decide (x.1=x.2)) := by
  let swap := Procedure.swap Nat.bits Nat.bits
  let out := Procedure.boolAnd.comp (Procedure.binaryLe.pair (Procedure.binaryLe.comp swap))
  exact out.congrFun (by
    rintro ⟨a,b⟩
    change (decide (a≤b) && decide (b≤a)) = decide (a=b)
    rcases lt_trichotomy a b with h|rfl|h
    · simp [h.le,not_le_of_gt h,h.ne]
    · simp
    · simp [h.le,not_le_of_gt h,h.ne'])

private abbrev leafInput := prodCode unaryCode (prodCode Nat.bits leafWire)
def scoreAt (weighted maximize : Bool) (s q : ℕ) (l : Leaf) : Optimum :=
  (if l.off%(s+1)=q then .value 0 1 0 else .impossible) +
  (if l.on%(s+1)=q then (if weighted then .value (objective maximize l.weight) 1 l.key else .value 0 1 0) else .impossible)

noncomputable def scoreP (weighted maximize : Bool) : Procedure leafInput Optimum.binaryCode
    (fun x => scoreAt weighted maximize x.1 x.2.1 x.2.2) := by
  let size := (Procedure.unaryToBits.comp (Procedure.first unaryCode (prodCode Nat.bits leafWire)))
  let bound := Procedure.successor.comp size
  let payload := Procedure.second unaryCode (prodCode Nat.bits leafWire)
  let target := (Procedure.first Nat.bits leafWire).comp payload
  let leaf := parseOne.comp ((Procedure.second Nat.bits leafWire).comp payload)
  let off := (Procedure.first Nat.bits second).comp leaf
  let rest := (Procedure.second Nat.bits second).comp leaf
  let on := (Procedure.first Nat.bits costs).comp rest
  let pair := (Procedure.second Nat.bits costs).comp rest
  let cost := (Procedure.first intCode nums).comp pair
  let key := (Procedure.first Nat.bits (id : Word → Word)).comp ((Procedure.second intCode nums).comp pair)
  let offFit := equalP.comp ((Procedure.binaryMod.comp (off.pair bound)).pair target)
  let onFit := equalP.comp ((Procedure.binaryMod.comp (on.pair bound)).pair target)
  let yes := Procedure.constant leafInput Procedure.boolCode true
  let sign := Procedure.constant leafInput Procedure.boolCode maximize
  let money := Procedure.conditional sign (Procedure.intNeg.comp cost) cost
  let one := Procedure.constant leafInput Nat.bits 1
  let value := (yes.pair (money.pair (one.pair key))).result (ec:=Optimum.binaryCode)
    (h:=fun x => Optimum.value (objective maximize x.2.2.weight) 1 x.2.2.key)
    (fun x => by cases maximize <;> rfl)
  let absent := Procedure.constant leafInput Optimum.binaryCode .impossible
  let unit := Procedure.constant leafInput Optimum.binaryCode (.value 0 1 0)
  let a := Procedure.conditional offFit unit absent
  let selected := Procedure.conditional (Procedure.constant leafInput Procedure.boolCode weighted) value unit
  let b := Procedure.conditional onFit selected absent
  exact (Optimum.chooseProcedure.comp (a.pair b)).congrFun (by
    rintro ⟨s,q,l⟩
    simp [Function.comp_def,scoreAt,data]; rfl)

/-- Evaluate a single leaf state directly from its prefix encoding, the unary state
bound and a binary target index. Both transitions are tested, even when their
destinations coincide. Negative weights and the secondary witness key are preserved. -/
theorem encoded_leaf_cell_machine (maximize : Bool) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (t : Polynomial ℕ),
      ∀ (p : Model) (l : Leaf) (q : Fin (p.maxState+1)),
        let w := fun a b => Optimum.value (leafScores maximize a b).1 1 (leafScores maximize a b).2
        let cell := ((p.automaton.weightTable w (.leaf l))[q.val]?).getD 0
        let input := leafInput (p.maxState,q.val,l)
        OutputsWithin M input (Optimum.binaryCode cell) (t.eval input.length+1) := by
  let P := scoreP true maximize
  obtain ⟨M,run⟩ := BinaryTM2.run_bitstack_procedure P
  refine ⟨M,P.bound,?_⟩
  intro p l q
  apply (show scoreAt true maximize p.maxState q.val l =
      (((p.automaton.weightTable (fun a b => Optimum.value (leafScores maximize a b).1 1
        (leafScores maximize a b).2) (.leaf l))[q.val]?).getD 0) from ?_) ▸ run (p.maxState,q.val,l)
  simp [Automaton.weightTable,Model.automaton,List.getElem?_map,
    q.isLt,scoreAt,leafScores,Fin.ext_iff] <;> rfl

end MetricMSO.Compiled

end CourcelleLeafMachine

section CourcelleModelTokens

-- CourcelleModelTokens
namespace MetricMSO.Compiled.Eval
open BinaryTreeAutomata ExponomialAssortment.FPTAS OAI.ExactQuantumFactoring.BitStackProgram
open MetricMSO.Archive

abbrev Word := List Bool
abbrev Token := Leaf ⊕ Rows
abbrev rowCode := BinaryDelimitedList.encode Nat.bits
abbrev matrixCode := BinaryDelimitedList.encode rowCode

private def bare (l : Leaf) := encodeNat l.off ++ encodeNat l.on ++ encodeInt l.weight ++ encodeNat l.key
private abbrev rowWire := BinaryDelimitedList.flat encodeNat
private abbrev matrixWire := BinaryDelimitedList.flat rowWire

def tokenWire := caseCode bare matrixWire
def tokenCode := caseCode leafWire matrixCode

private theorem natPos (n : ℕ) : 0<(encodeNat n).length := by simp [encodeNat]
private theorem rowPos (r : List ℕ) : 0<(rowWire r).length := by
  have := natPos r.length; simp only [rowWire,BinaryDelimitedList.flat,List.length_append]; omega

private noncomputable def readMatrix : Procedure (fun x : Rows × Word => matrixWire x.1 ++ x.2)
    (prodCode matrixCode (id : Word → Word)) id :=
  BinaryDelimitedList.parseFlat rowWire rowCode [] rowPos
    (BinaryDelimitedList.parseFlat encodeNat Nat.bits 0 natPos BinaryTM2.self_delimiting_arithmetic_codecs.1.1.some)

private abbrev leafRaw (x : Leaf × Word) := bare x.1 ++ x.2
private noncomputable def readL : Procedure leafRaw (prodCode tokenCode (id : Word → Word))
    (fun x => (Sum.inl x.1,x.2)) := by
  let attach : Procedure leafRaw (fun x : Leaf × Word => leafWire x.1 ++ x.2) id :=
    (Procedure.prepend leafRaw [false]).result (fun _ => rfl)
  let pair := (BinaryDelimitedList.retainPrefix leafWire leafTail).comp attach
  let head := (Procedure.first leafWire (id : Word → Word)).comp pair
  let label : Procedure leafRaw tokenCode (fun x => Sum.inl x.1) :=
    ((Procedure.prepend leafWire [false]).comp head).result (fun _ => rfl)
  exact label.pair ((Procedure.second leafWire (id : Word → Word)).comp pair)

private abbrev nodeRaw (x : Rows × Word) := matrixWire x.1 ++ x.2
private noncomputable def readN : Procedure nodeRaw (prodCode tokenCode (id : Word → Word))
    (fun x => (Sum.inr x.1,x.2)) := by
  let head := (Procedure.first matrixCode (id : Word → Word)).comp readMatrix
  let label : Procedure nodeRaw tokenCode (fun x => Sum.inr x.1) :=
    ((Procedure.prepend matrixCode [true]).comp head).result (fun _ => rfl)
  exact label.pair ((Procedure.second matrixCode (id : Word → Word)).comp readMatrix)

private noncomputable def tokenReader :
    Procedure (fun x : Token × Word => tokenWire x.1 ++ x.2) (prodCode tokenCode (id : Word → Word)) id := by
  let v : Token × Word → (Leaf × Word) ⊕ (Rows × Word) := fun x => match x.1 with
    | .inl l => .inl (l,x.2) | .inr t => .inr (t,x.2)
  let P := (caseProcedure readL readN).precompose v
  have eq (x : Token × Word) : caseCode leafRaw nodeRaw (v x) = tokenWire x.1 ++ x.2 := by
    rcases x with ⟨l|r,t⟩ <;> rfl
  exact (P.congrEncoding eq (fun _ => rfl)).congrFun (by rintro ⟨l|r,t⟩ <;> rfl)

def preorder : Term Leaf Rows → List Token
  | .leaf l => [.inl l]
  | .node t l r => .inr t :: (preorder l ++ preorder r)

def post (t : Term Leaf Rows) := (preorder t).reverse

theorem prefix_wire (t : Term Leaf Rows) : (preorder t).flatMap tokenWire = encodeTerm t := by
  induction t with
  | leaf l => simp [preorder,tokenWire,caseCode,bare,encodeTerm]
  | node b l r il ir =>
    simp only [preorder,List.flatMap_cons,List.flatMap_append,il,ir]
    change (true :: matrixWire b) ++ (encodeTerm l ++ encodeTerm r) =
      true :: ((matrixWire b ++ encodeTerm l) ++ encodeTerm r)
    simp [List.append_assoc]

/-- Parse every node from the unframed public tree suffix. The output order puts both
children before the parent, with the left child on top of the reduction stack. -/
noncomputable def tokenize : Procedure encodeTerm (BinaryDelimitedList.encode tokenCode) post := by
  have pos (a : Token) : 0<(tokenWire a).length := by cases a <;> simp [tokenWire,caseCode]
  let P := (BinaryDelimitedList.parseReverse tokenWire tokenCode pos tokenReader).precompose preorder
  exact P.congrEncoding prefix_wire (fun _ => rfl)

end MetricMSO.Compiled.Eval

end CourcelleModelTokens

section WeightedTreeAutomatonContraction

-- WeightedTreeAutomatonContraction
namespace BinaryTreeAutomata.Optimum
open MetricMSO.Archive OAI.ExactQuantumFactoring.BitStackProgram
open HMBinPacking (OutputsWithin)

private abbrev Word := List Bool
private abbrev Entry := Optimum × Optimum
private abbrev entryCode := prodCode binaryCode binaryCode

/-- One record for each contributing pair of child states, in iteration order. -/
abbrev rowInput := BinaryDelimitedList.encode entryCode

private def empty : Entry := (.impossible,.impossible)
private abbrev record := prodCode entryCode rowInput
private abbrev state := prodCode rowInput binaryCode

private noncomputable def pop :
    Procedure rowInput record (fun xs => (xs.headD empty,xs.tail)) :=
  BinaryDelimitedList.uncons entryCode empty

private def step (s : List Entry × Optimum) : List Entry × Optimum :=
  let p := s.1.headD empty
  (s.1.tail,choose s.2 (combine p.1 p.2))

private noncomputable def stepP : Procedure state state step := by
  let list := Procedure.first rowInput binaryCode
  let acc := Procedure.second rowInput binaryCode
  let dataP := pop.comp list
  let pair := (Procedure.first entryCode rowInput).comp dataP
  let rest := (Procedure.second entryCode rowInput).comp dataP
  let product := combineProcedure.comp pair
  exact (rest.pair (chooseProcedure.comp (acc.pair product))).congrFun (fun _ => rfl)

theorem binaryCode_value_length (c : ℤ) (n k : ℕ) :
    (binaryCode (.value c n k)).length = 11+2*c.natAbs.size+2*n.size+k.size := by
  simp [binaryCode,fields,prodCode,intCode,intData,Procedure.boolCode,pairBits_length,Nat.size_eq_bits_len]
  omega

private theorem bits_add (a b : ℕ) : (a+b).size ≤ a.size+b.size+1 := by
  apply Nat.size_le.mpr
  have ha : a < 2^(a.size+b.size) := (Nat.lt_size_self a).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : b < 2^(a.size+b.size) := (Nat.lt_size_self b).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pow_succ]; omega

private theorem bits_mul (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact (Nat.mul_le_mul_left a (Nat.lt_size_self b).le).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (by positivity))

private theorem product_length (a b : Optimum) :
    (binaryCode (combine a b)).length ≤ (binaryCode a).length+(binaryCode b).length := by
  cases a with
  | impossible => simp [combine]
  | value c n k =>
    cases b with
    | impossible => simp [combine]
    | value d m j =>
      have v := (Nat.size_le_size (Int.natAbs_add_le c d)).trans (bits_add c.natAbs d.natAbs)
      have h := bits_mul n m
      have w := bits_add k j
      simp only [combine,binaryCode_value_length]; omega

private theorem choice_length (a b : Optimum) :
    (binaryCode (choose a b)).length ≤ (binaryCode a).length+(binaryCode b).length := by
  cases a with
  | impossible => simp [choose]
  | value c n k =>
    cases b with
    | impossible => simp [choose]
    | value d m j =>
      simp only [choose]
      split_ifs
      · simp
      · simp
      · rw [binaryCode_value_length,binaryCode_value_length,binaryCode_value_length]
        have h := bits_add n m
        rcases le_total k j with le|le <;> simp [max_eq_left,max_eq_right,le] <;> omega

private theorem nochange (acc : Optimum) : step ([],acc) = ([],acc) := by
  cases acc <;> rfl

private theorem grows (s : List Entry × Optimum) : (state (step s)).length ≤ (state s).length+1 := by
  rcases s with ⟨xs,acc⟩
  cases xs with
  | nil => rw [nochange]; omega
  | cons p ps =>
    have h := (choice_length acc (combine p.1 p.2)).trans (Nat.add_le_add_left (product_length p.1 p.2) _)
    simp only [step,List.headD_cons,List.tail_cons,prodCode,pairBits_length,BinaryDelimitedList.encode,List.length_cons]
    simp only [rowInput] at *
    omega

private theorem finish (xs : List Entry) (acc : Optimum) (n : ℕ) (hn : xs.length ≤ n) :
    (step^[n] (xs,acc)).2 = acc+(xs.map (fun x => x.1*x.2)).sum := by
  induction n generalizing xs acc with
  | zero => have e : xs=[] := List.length_eq_zero_iff.mp (by omega); subst xs; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil => rw [nochange]; exact ih [] acc (by simp)
    | cons p ps =>
      change (step^[n] (ps,acc+p.1*p.2)).2 = _
      rw [ih _ _ (by simpa using hn)]
      simp [add_assoc]

noncomputable def contractionProcedure : Procedure rowInput binaryCode
    (fun xs => (xs.map (fun x => x.1*x.2)).sum) := by
  let raw := (Procedure.identity (id : Word → Word)).precompose rowInput
  let count := Procedure.length.comp raw
  let start := (Procedure.identity rowInput).pair (Procedure.constant rowInput binaryCode .impossible)
  let loop := (stepP.iterateLinear 1 grows).comp (count.pair start)
  exact ((Procedure.second rowInput binaryCode).comp loop).congrFun (fun xs => by
    change (step^[(rowInput xs).length] (xs,0)).2 = _
    rw [finish _ _ _ (BinaryDelimitedList.length_le entryCode xs),zero_add])

/-- The materialized result of a contraction has linear bit length even for
arbitrary inputs, without valid-state or preprocessing assumptions. -/
theorem contraction_length (xs : List (Optimum × Optimum)) :
    (binaryCode (xs.map (fun x => x.1*x.2)).sum).length ≤ (rowInput xs).length+11 := by
  induction xs with
  | nil => decide
  | cons p xs ih =>
    let v := (xs.map (fun x => x.1*x.2)).sum
    have b := (choice_length (combine p.1 p.2) v).trans
      (Nat.add_le_add_right (product_length p.1 p.2) _)
    change (binaryCode (choose (combine p.1 p.2) v)).length ≤ _
    change (binaryCode v).length ≤ _ at ih
    simp only [rowInput,BinaryDelimitedList.encode,List.length_cons,prodCode,pairBits_length]
    simp only [rowInput] at *
    omega

/-- Sum a whole row of products on one literal binary machine, including the products
of counts, signed sums, tie handling, and all intermediate buffers. -/
theorem contraction_machine :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (t : Polynomial ℕ), ∀ xs : List (Optimum × Optimum),
      OutputsWithin M (rowInput xs) (binaryCode (xs.map (fun x => x.1*x.2)).sum)
        (t.eval (rowInput xs).length+1) := by
  obtain ⟨M,hm⟩ := BinaryTM2.run_bitstack_procedure contractionProcedure
  exact ⟨M,contractionProcedure.bound,hm⟩

end BinaryTreeAutomata.Optimum

end WeightedTreeAutomatonContraction

section CourcelleDenseTransition

-- CourcelleDenseTransition
namespace MetricMSO.Compiled.Eval
open BinaryTreeAutomata OAI.ExactQuantumFactoring.BitStackProgram

abbrev Table := List Optimum
abbrev tableCode := BinaryDelimitedList.encode Optimum.binaryCode
abbrev childCode := prodCode tableCode tableCode
abbrev branchCode := prodCode matrixCode childCode
abbrev Context := ℕ × Rows × Table × Table
abbrev ctxCode := prodCode unaryCode branchCode
private abbrev qCode := prodCode ctxCode Nat.bits
private abbrev xCode := prodCode qCode Nat.bits
private abbrev yCode := prodCode xCode Nat.bits
private abbrev pairCode := prodCode Optimum.binaryCode Optimum.binaryCode

def lookupD {A : Type} (xs : List A) (n : ℕ) (a : A) := (xs[n]?).getD a

noncomputable def natEq : Procedure (prodCode Nat.bits Nat.bits) Procedure.boolCode
    (fun x => decide (x.1=x.2)) := by
  let swap := Procedure.swap Nat.bits Nat.bits
  let P := Procedure.boolAnd.comp (Procedure.binaryLe.pair (Procedure.binaryLe.comp swap))
  exact P.congrFun (by
    rintro ⟨a,b⟩
    change (decide (a≤b) && decide (b≤a)) = decide (a=b)
    rcases lt_trichotomy a b with h|rfl|h
    · simp [h.le,not_le_of_gt h,h.ne]
    · simp
    · simp [h.le,not_le_of_gt h,h.ne'])

private def contribution (c : Context) (q x y : ℕ) : Optimum × Optimum :=
  if (lookupD (lookupD c.2.1 y []) x 0)%(c.1+1)=q then
    (lookupD c.2.2.1 x .impossible,lookupD c.2.2.2 y .impossible)
  else (.impossible,.impossible)

private noncomputable def contributionP : Procedure yCode pairCode
    (fun z => contribution z.1.1.1 z.1.1.2 z.1.2 z.2) := by
  let y := Procedure.second xCode Nat.bits
  let prev := Procedure.first xCode Nat.bits
  let x := (Procedure.second qCode Nat.bits).comp prev
  let cq := (Procedure.first qCode Nat.bits).comp prev
  let q := (Procedure.second ctxCode Nat.bits).comp cq
  let c := (Procedure.first ctxCode Nat.bits).comp cq
  let size := (Procedure.first unaryCode branchCode).comp c
  let n := Procedure.successor.comp (Procedure.unaryToBits.comp size)
  let record := (Procedure.second unaryCode branchCode).comp c
  let tab := (Procedure.first matrixCode childCode).comp record
  let children := (Procedure.second matrixCode childCode).comp record
  let left := (Procedure.first tableCode tableCode).comp children
  let right := (Procedure.second tableCode tableCode).comp children
  let row := (BinaryDelimitedList.get rowCode []).comp (y.pair tab)
  let route := (BinaryDelimitedList.get Nat.bits 0).comp (x.pair row)
  let eq := natEq.comp ((Procedure.binaryMod.comp (route.pair n)).pair q)
  let a := (BinaryDelimitedList.get Optimum.binaryCode .impossible).comp (x.pair left)
  let b := (BinaryDelimitedList.get Optimum.binaryCode .impossible).comp (y.pair right)
  let zero := Procedure.constant yCode pairCode (Optimum.impossible,Optimum.impossible)
  exact (Procedure.conditional eq (a.pair b) zero).congrFun (fun z => by
    simp [Function.comp_def,contribution,lookupD]
    rfl)

private def sideSum (c : Context) (q x : ℕ) : Optimum :=
  ((List.range (c.1+1)).map (fun y => let t := contribution c q x y; t.1*t.2)).sum

private def stateSum (c : Context) (q : ℕ) : Optimum :=
  ((List.range (c.1+1)).map (sideSum c q)).sum

def nodeTable (c : Context) : Table := (List.range (c.1+1)).map (stateSum c)

/-- Compute the full parent vector from the routing matrix and both child vectors,
including ragged rows, out-of-range data, and modulus reduction. -/
noncomputable def nodeP : Procedure ctxCode tableCode nodeTable := by
  let n := Procedure.unarySuccessor.comp (Procedure.first unaryCode branchCode)
  let nq := n.comp (Procedure.first ctxCode Nat.bits)
  let nx := nq.comp (Procedure.first qCode Nat.bits)
  let inner := BinaryDelimitedList.rangeIn nx contributionP
  let row : Procedure xCode Optimum.binaryCode (fun x => sideSum x.1.1 x.1.2 x.2) :=
    (Optimum.contractionProcedure.comp inner).congrFun (fun x => by simp [Function.comp_def,sideSum,List.map_map])
  let scalar := row.pair (Procedure.constant xCode Optimum.binaryCode (1 : Optimum))
  let middle := BinaryDelimitedList.rangeIn nq scalar
  let cell : Procedure qCode Optimum.binaryCode (fun x => stateSum x.1 x.2) :=
    (Optimum.contractionProcedure.comp middle).congrFun (fun x => by simp [Function.comp_def,stateSum,List.map_map])
  exact BinaryDelimitedList.rangeIn n cell

theorem indexedMap {B : Type} (s : ℕ) (f : ℕ → B) :
    (List.range s).map f = (List.finRange s).map (fun i => f i.val) := by
  apply List.ext_getElem <;> simp

theorem indexedSum {B : Type} [AddCommMonoid B] (s : ℕ) (f : ℕ → B) :
    ((List.range s).map f).sum = ∑ i ∈ (List.finRange s).toFinset, f i.val := by
  rw [List.sum_toFinset _ (List.nodup_finRange s),indexedMap]

theorem idxOfFin {k : ℕ} [BEq (Fin k)] [LawfulBEq (Fin k)] (q : Fin k) :
    (List.finRange k).idxOf q = q.val := by
  simpa using (List.nodup_finRange k).idxOf_getElem q

theorem idxOfDec {k : ℕ} (d : DecidableEq (Fin k)) (q : Fin k) :
    @List.idxOf (Fin k) (@instBEqOfDecidableEq (Fin k) d) q (List.finRange k) = q.val := by
  letI : DecidableEq (Fin k) := d
  exact @idxOfFin k (@instBEqOfDecidableEq (Fin k) d) (by infer_instance) q

theorem modelIndex (p : Model) (q : Fin (p.maxState+1)) :
    @List.idxOf (Fin (p.maxState+1)) (@instBEqOfDecidableEq (Fin _) p.automaton.decState)
      q (List.finRange _) = q.val := idxOfDec p.automaton.decState q

/-- The concrete vector operation agrees with one recursion of the mathematical
semiring automaton for arbitrary leaf weights and arbitrary subtrees. -/
theorem node_correct (p : Model) (w : Leaf → Bool → Optimum) (tab : Rows) (l r : Term Leaf Rows) :
    nodeTable (p.maxState,tab,p.automaton.weightTable w l,p.automaton.weightTable w r) =
      p.automaton.weightTable w (.node tab l r) := by
  classical
  let left := p.automaton.weightTable w l
  let right := p.automaton.weightTable w r
  rw [Automaton.weightTable]
  change (List.range (p.maxState+1)).map _ = (List.finRange (p.maxState+1)).map _
  rw [indexedMap]
  apply List.map_congr_left
  intro q _
  simp only [stateSum,indexedSum,sideSum,contribution,lookupD,Model.automaton,List.idxOf_finRange,Fin.ext_iff]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  let idx (u : Fin (p.maxState+1)) := @List.idxOf (Fin _) (@instBEqOfDecidableEq (Fin _) p.automaton.decState) u (List.finRange _)
  by_cases h : (tab[y.val]?.getD [])[x.val]?.getD 0 % (p.maxState+1) = q.val
  · simp only [h,if_true]
    change (left[x.val]?).getD 0 * (right[y.val]?).getD 0 = (left[idx x]?).getD 0 * (right[idx y]?).getD 0
    rw [show idx x = x.val from modelIndex p x,show idx y = y.val from modelIndex p y]
  · simp only [h,if_false]; rfl

end MetricMSO.Compiled.Eval

end CourcelleDenseTransition

section BinaryTapeEquality

-- BinaryTapeEquality
namespace BinaryDelimitedList
open OAI.ExactQuantumFactoring.BitStackProgram

namespace FileLocalBinaryTapeEqualitybits
abbrev bits := (id : Word → Word)
end FileLocalBinaryTapeEqualitybits
open FileLocalBinaryTapeEqualitybits (bits)
def sealed (w : Word) := w.foldr Nat.bit 1
private theorem sealed_pos (w : Word) : sealed w ≠ 0 := by
  induction w with
  | nil => decide
  | cons b w h => exact Nat.bit_ne_zero b h

theorem sealed_bits (w : Word) : (sealed w).bits = w++[true] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (Nat.bit b (sealed w)).bits = _
    rw [Nat.bits_append_bit _ _ (fun h => (sealed_pos w h).elim),ih]; rfl

theorem sealed_injective : Function.Injective sealed := by
  intro x y h
  exact List.append_cancel_right (by simpa only [sealed_bits] using congrArg Nat.bits h)

noncomputable def sealP : Procedure bits Nat.bits sealed :=
  (Procedure.append.comp ((Procedure.identity bits).pair (Procedure.constant bits bits [true]))).result
    (fun x => (sealed_bits x).symm)

/-- Compare arbitrary binary words, including their trailing zeroes. -/
noncomputable def wordEq : Procedure (prodCode bits bits) Procedure.boolCode (fun z => decide (z.1=z.2)) := by
  let x := sealP.comp (Procedure.first bits bits)
  let y := sealP.comp (Procedure.second bits bits)
  exact (MetricMSO.Compiled.Eval.natEq.comp (x.pair y)).congrFun (fun z => by
    simp only [Function.comp_apply,sealed_injective.eq_iff])

noncomputable def wireEq {A : Type} [DecidableEq A] (e : A → Word) (hinj : Function.Injective e) :
    Procedure (prodCode e e) Procedure.boolCode (fun z => decide (z.1=z.2)) :=
  (wordEq.precompose (fun z : A × A => (e z.1,e z.2))).congrFun (fun z => by simp [Function.comp_def,hinj.eq_iff])

variable {A : Type} [DecidableEq A]

noncomputable def memberP (e : A → Word) (a : A) (eq : Procedure (prodCode e e) Procedure.boolCode
    (fun z => decide (z.1=z.2))) : Procedure (prodCode e (encode e)) Procedure.boolCode
      (fun z => decide (z.1∈z.2)) := by
  let flt := filterWith e e a eq
  exact (Procedure.boolNot.comp ((isEmptyP e).comp flt)).congrFun (by
    rintro ⟨x,xs⟩; apply Bool.eq_iff_iff.mpr
    by_cases h : x∈xs
    · have v : x∈xs.filter (fun y => decide (x=y)) := List.mem_filter.mpr ⟨h,by simp⟩
      have ne := List.ne_nil_of_mem v
      simp [Function.comp_def,h,ne]
    · have em : xs.filter (fun y => decide (x=y)) = [] := List.filter_eq_nil_iff.mpr (by
        intro y hy; by_cases eq : x=y
        · subst y; contradiction
        · simp [eq])
      simp [Function.comp_def,h,em])

private theorem idx_fold (xs : List A) (x : A) :
    xs.foldr (fun v i => if x=v then 0 else i+1) 0 = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x=y
    · subst y; simp
    · simp [h,ih,List.idxOf_cons_ne _ (Ne.symm h)]

noncomputable def indexP (e : A → Word) (a : A) (eq : Procedure (prodCode e e) Procedure.boolCode
    (fun z => decide (z.1=z.2))) :
    Procedure (prodCode e (encode e)) unaryCode (fun z => z.2.idxOf z.1) := by
  let ctx := Procedure.first e (encode e)
  let xs := Procedure.second e (encode e)
  let rev := (reverse e a).comp xs
  let ec := prodCode e (prodCode e unaryCode)
  let x := Procedure.first e (prodCode e unaryCode)
  let r := Procedure.second e (prodCode e unaryCode)
  let same := eq.comp (x.pair ((Procedure.first e unaryCode).comp r))
  let k := (Procedure.second e unaryCode).comp r
  let step := Procedure.conditional same (Procedure.constant ec unaryCode 0) (Procedure.unarySuccessor.comp k)
  let P := foldInput e e unaryCode a step ctx rev (Procedure.constant (prodCode e (encode e)) unaryCode 0)
    ((countP e a).comp xs) (by simp [Function.comp_def]) Polynomial.X (by
      rintro ⟨x,xs⟩ i hi
      change (unaryCode ((xs.reverse.take i).foldl (fun n v => if decide (x=v) then 0 else n+1) 0)).length ≤ _
      simp only [decide_eq_true_eq,unaryCode,List.length_replicate,←List.foldr_reverse,idx_fold,Polynomial.eval_X]
      exact List.idxOf_le_length.trans ((by simp : ((xs.reverse.take i).reverse).length ≤ xs.length).trans (Nat.le_add_right _ _)))
  exact P.congrFun (by rintro ⟨x,xs⟩; simp [Function.comp_def,List.foldl_reverse,idx_fold])

private theorem dedup_fold (xs : List A) :
    xs.foldr (fun v s => if v∈s then s else v::s) [] = xs.dedup := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons,ih,List.dedup_cons']

noncomputable def dedupP (e : A → Word) (a : A) (eq : Procedure (prodCode e e) Procedure.boolCode
    (fun z => decide (z.1=z.2))) : Procedure (encode e) (encode e) List.dedup := by
  let unitE := fun _ : Unit => ([] : Word)
  let r := Procedure.second unitE (prodCode e (encode e))
  let step := (Procedure.conditional (memberP e a eq) (Procedure.second e (encode e)) (cons e)).comp r
  let xs := reverse e a
  let P := foldInput unitE e (encode e) a step (Procedure.constant (encode e) unitE ()) xs
    (Procedure.constant (encode e) (encode e) []) (countP e a) (by simp) Polynomial.X (by
      intro xs i hi
      change (encode e ((xs.reverse.take i).foldl (fun s v => if decide (v∈s) then s else v::s) [])).length ≤ _
      simp only [decide_eq_true_eq,←List.foldr_reverse,dedup_fold,Polynomial.eval_X]
      have sub := wire_sublist e (List.dedup_sublist (l:=((xs.reverse.take i).reverse)))
      rw [wire_reverse] at sub
      have h := wire_sublist e (List.take_sublist i xs.reverse)
      change _ ≤ xs.length+(prodCode unitE (prodCode (encode e) (encode e)) ((),xs.reverse,[])).length
      simp only [prodCode,pairBits_length]; omega)
  exact P.congrFun (fun xs => by simp [Function.comp_def,List.foldl_reverse,dedup_fold])

end BinaryDelimitedList

end BinaryTapeEquality

section CourcelleFirstBag

-- CourcelleFirstBag
namespace MetricMSO.Incidence

/-- Scan finite indices in numerical order. The default is used exactly when the
predicate holds nowhere. -/
def firstIndex {N : ℕ} (fallback : Fin N) (pred : Fin N → Bool) : Fin N :=
  ((List.finRange N).find? pred).getD fallback

theorem firstIndex_hits {N : ℕ} (fallback : Fin N) (pred : Fin N → Bool)
    (hit : ∃ i, pred i = true) : pred (firstIndex fallback pred) = true := by
  unfold firstIndex
  cases eq : (List.finRange N).find? pred with
  | none =>
    obtain ⟨i,hi⟩ := hit
    exact False.elim ((List.find?_eq_none.mp eq i (by simp)) hi)
  | some i => exact List.find?_some eq

end MetricMSO.Incidence

end CourcelleFirstBag

section CourcelleNeighborhoodLayout

-- CourcelleNeighborhoodLayout
namespace BinaryTreeAutomata.Relational.Layout
variable {E : Type} [DecidableEq E]

/-- Outgoing and incoming neighborhoods across a cut, within the given universe. -/
def profile (R : E → E → Bool) (U : Finset E) (xs : List E) (e : E) :
    Finset E × Finset E :=
  ((U \ xs.toFinset).filter fun y => R e y, (U \ xs.toFinset).filter fun y => R y e)

def palette (R : E → E → Bool) (U : Finset E) (xs : List E) := (xs.map (profile R U xs)).dedup

def index (R : E → E → Bool) (U : Finset E) (k : ℕ) (xs : List E) (e : E) : Fin (k+1) :=
  ⟨(palette R U xs).idxOf (profile R U xs e) % (k+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

private theorem profile_of_index {R : E → E → Bool} {U : Finset E} {k : ℕ} {xs : List E}
    {a b : E} (ha : a ∈ xs) (hb : b ∈ xs) (hw : (palette R U xs).length ≤ k+1)
    (hi : index R U k xs a = index R U k xs b) : profile R U xs a = profile R U xs b := by
  have incl (x : E) (hx : x ∈ xs) : profile R U xs x ∈ palette R U xs :=
    List.mem_dedup.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have eq := congrArg Fin.val hi
  change _ % _ = _ % _ at eq
  rw [Nat.mod_eq_of_lt ((List.idxOf_lt_length_of_mem (incl a ha)).trans_le hw),
    Nat.mod_eq_of_lt ((List.idxOf_lt_length_of_mem (incl b hb)).trans_le hw)] at eq
  have h1 := List.getElem?_idxOf (incl a ha)
  rw [eq,List.getElem?_idxOf (incl b hb)] at h1
  exact (Option.some.inj h1).symm

private theorem agree {R : E → E → Bool} {U : Finset E} {xs : List E} {a b z : E}
    (h : profile R U xs a = profile R U xs b) (hu : z ∈ U) (out : z ∉ xs) :
    R a z = R b z ∧ R z a = R z b := by
  have f := congrArg (fun p : Finset E × Finset E => z ∈ p.1) h
  have g := congrArg (fun p : Finset E × Finset E => z ∈ p.2) h
  simp only [profile,Finset.mem_filter,Finset.mem_sdiff,List.mem_toFinset,hu,out,not_false_eq_true,
    and_self,true_and] at f g
  exact ⟨Bool.eq_iff_iff.mpr (Iff.of_eq f),Bool.eq_iff_iff.mpr (Iff.of_eq g)⟩

private theorem coarsen {R : E → E → Bool} {U : Finset E} {xs ys : List E} {a b : E}
    (sub : ∀ x ∈ xs, x ∈ ys) (h : profile R U xs a = profile R U xs b) :
    profile R U ys a = profile R U ys b := by
  apply Prod.ext <;> ext z <;> simp only [profile,Finset.mem_filter,Finset.mem_sdiff,List.mem_toFinset]
  · by_cases hz : z ∈ U ∧ z ∉ ys
    · rw [(agree h hz.1 (fun e => hz.2 (sub _ e))).1]
    · simp [hz]
  · by_cases hz : z ∈ U ∧ z ∉ ys
    · rw [(agree h hz.1 (fun e => hz.2 (sub _ e))).2]
    · simp [hz]

def rep (R : E → E → Bool) (U : Finset E) (k : ℕ) (xs : List E) (i : Fin (k+1)) :=
  xs.find? fun e => index R U k xs e == i

private theorem exists_rep {R : E → E → Bool} {U : Finset E} {k : ℕ} {xs : List E}
    {e : E} (he : e ∈ xs) :
    ∃ a ∈ xs, rep R U k xs (index R U k xs e) = some a ∧ index R U k xs a = index R U k xs e := by
  cases eq : rep R U k xs (index R U k xs e) with
  | none =>
    have bad := List.find?_eq_none.mp eq e he
    simp at bad
  | some a =>
    exact ⟨a,List.mem_of_find?_eq_some eq,rfl,beq_iff_eq.mp (List.find?_some (p:=fun a => index R U k xs a == index R U k xs e) eq)⟩

def up (R : E → E → Bool) (U : Finset E) (k : ℕ) (xs ys : List E) (i : Fin (k+1)) :=
  ((rep R U k xs i).map (index R U k ys)).getD 0

def across (R : E → E → Bool) (U : Finset E) (k : ℕ) (xs ys : List E)
    (i j : Fin (k+1)) : Bool :=
  match rep R U k xs i, rep R U k ys j with
  | some x,some y => R x y
  | _,_ => false

private theorem up_exact {R : E → E → Bool} {U : Finset E} {k : ℕ} {xs ys : List E} {e : E}
    (he : e ∈ xs) (sub : ∀ x ∈ xs, x ∈ ys) (h : (palette R U xs).length ≤ k+1) :
    up R U k xs ys (index R U k xs e) = index R U k ys e := by
  obtain ⟨a,ha,repA,idA⟩ := exists_rep (R:=R) (U:=U) (k:=k) he
  have hp := coarsen sub (profile_of_index ha he h idA)
  unfold up
  rw [repA]
  change index R U k ys a = index R U k ys e
  simp only [index,hp]

private theorem across_exact {R : E → E → Bool} {U : Finset E} {k : ℕ} {xs ys : List E}
    {a b : E} (ha : a ∈ xs) (hb : b ∈ ys)
    (hx : ∀ e ∈ xs, e ∈ U) (hy : ∀ e ∈ ys, e ∈ U)
    (dis : ∀ e ∈ xs, e ∉ ys)
    (wx : (palette R U xs).length ≤ k+1) (wy : (palette R U ys).length ≤ k+1) :
    across R U k xs ys (index R U k xs a) (index R U k ys b) = R a b := by
  obtain ⟨x,hx',repX,idX⟩ := exists_rep (R:=R) (U:=U) (k:=k) ha
  obtain ⟨y,hy',repY,idY⟩ := exists_rep (R:=R) (U:=U) (k:=k) hb
  have p := (agree (profile_of_index hx' ha wx idX) (hy _ hy') (fun h => dis _ h hy')).1
  have q := (agree (profile_of_index hy' hb wy idY) (hx _ ha) (dis _ ha)).2
  simpa [across,repX,repY] using p.trans q

def op (R : E → E → Bool) (U : Finset E) (k : ℕ) (xs ys : List E) : Join (k+1) :=
  ⟨up R U k xs (xs++ys),up R U k ys (xs++ys),across R U k xs ys,across R U k ys xs⟩

def build (R : E → E → Bool) (U : Finset E) (k : ℕ) : Term E Unit → Term E (Join (k+1))
  | .leaf e => .leaf e
  | .node _ l r => .node (op R U k l.leafList r.leafList) (build R U k l) (build R U k r)

def Fits (R : E → E → Bool) (U : Finset E) (k : ℕ) (t : Term E Unit) : Prop :=
  (palette R U t.leafList).length ≤ k+1 ∧
    match t with
    | .leaf _ => True
    | .node _ l r => Fits R U k l ∧ Fits R U k r

theorem Fits.width {R : E → E → Bool} {U : Finset E} {k : ℕ} {t : Term E Unit}
    (h : Fits R U k t) : (palette R U t.leafList).length ≤ k+1 := by
  cases t <;> exact h.1

theorem leafList_build (R : E → E → Bool) (U : Finset E) (k : ℕ) (t : Term E Unit) :
    (build R U k t).leafList = t.leafList := by
  induction t with
  | leaf => rfl
  | node b l r il ir => simp [build,Term.leafList,il,ir]

private theorem build_spec {R : E → E → Bool} {U : Finset E} {k : ℕ}
    (loopless : ∀ e, R e e = false) (t : Term E Unit) (hn : t.leafList.Nodup)
    (hu : ∀ e ∈ t.leafList, e ∈ U) (hw : Fits R U k t) :
    let v := build R U k t
    (∀ x : v.Pos, color (fun _ => 0) v x = index R U k t.leafList (v.labelAt x)) ∧
      ∀ x y : v.Pos, relation (fun _ => 0) v x y ↔ R (v.labelAt x) (v.labelAt y) = true := by
  induction t with
  | leaf e =>
    constructor
    · intro x; simp [build,Term.labelAt,Term.leafList,color,index,palette]
    · intro x y; simp [build,Term.labelAt,relation,loopless]
  | node b l r il ir =>
    obtain ⟨nl,nr,nd⟩ := List.nodup_append.mp hn
    obtain ⟨_,wl,wr⟩ := hw
    let L := build R U k l
    let W := build R U k r
    have ul (e) (he : e ∈ l.leafList) : e ∈ U := hu _ (List.mem_append_left _ he)
    have ur (e) (he : e ∈ r.leafList) : e ∈ U := hu _ (List.mem_append_right _ he)
    have dis (e) (he : e ∈ l.leafList) (hf : e ∈ r.leafList) := nd _ he _ hf rfl
    have left (x : L.Pos) : L.labelAt x ∈ l.leafList :=
      (leafList_build R U k l) ▸ Term.mem_leafList.mpr ⟨x,rfl⟩
    have right (x : W.Pos) : W.labelAt x ∈ r.leafList :=
      (leafList_build R U k r) ▸ Term.mem_leafList.mpr ⟨x,rfl⟩
    obtain ⟨lc,lr⟩ := il nl ul wl
    obtain ⟨rc,rr⟩ := ir nr ur wr
    constructor
    · rintro (x|y)
      · change up R U k l.leafList _ (color _ L x) = _
        rw [lc]; exact up_exact (left x) (fun _ he => List.mem_append_left _ he) wl.width
      · change up R U k r.leafList _ (color _ W y) = _
        rw [rc]; exact up_exact (right y) (fun _ he => List.mem_append_right _ he) wr.width
    · rintro (x|x) (y|y)
      · exact lr x y
      · change across R U k l.leafList r.leafList (color _ L x) (color _ W y) = true ↔ _
        rw [lc,rc,across_exact (left x) (right y) ul ur dis wl.width wr.width]; rfl
      · change across R U k r.leafList l.leafList (color _ W x) (color _ L y) = true ↔ _
        rw [rc,lc,across_exact (right x) (left y) ur ul (fun e he hf => dis e hf he) wr.width wl.width]; rfl
      · exact rr x y

/-- Construct a color expression from the partition tree of the elements using only the
distinct incoming/outgoing neighborhood profiles across each cut. -/
theorem build_represents (R : E → E → Bool) (t : Term E Unit) (k : ℕ)
    (loopless : ∀ e, R e e = false) (hn : t.leafList.Nodup)
    (hw : Fits R t.leafList.toFinset k t) :
    let v := build R t.leafList.toFinset k t
    v.leafList = t.leafList ∧
      ∀ x y : v.Pos, relation (fun _ => 0) v x y ↔ R (v.labelAt x) (v.labelAt y) = true :=
  ⟨leafList_build _ _ _ _,(build_spec loopless t hn (fun _ he => List.mem_toFinset.mpr he) hw).2⟩

end BinaryTreeAutomata.Relational.Layout

end CourcelleNeighborhoodLayout

section CourcelleSeparatorColors

-- CourcelleSeparatorColors
namespace BinaryTreeAutomata.Relational.Layout
variable {E : Type} [DecidableEq E]

/-- A separator intercepts every directed pair crossing this cut in either direction. -/
def CutSeparator (R : E → E → Bool) (U : Finset E) (xs : List E) (S : Finset E) : Prop :=
  ∀ x ∈ xs, x ∉ S → ∀ y ∈ U, y ∉ xs → y ∉ S → R x y = false ∧ R y x = false

theorem palette_le_of_separator {R : E → E → Bool} {U S : Finset E} {xs : List E}
    (sep : CutSeparator R U xs S) :
    (palette R U xs).length ≤ S.card+(2^S.card)*(2^S.card) := by
  let p := profile R U xs
  have ids : (palette R U xs).toFinset = xs.toFinset.image p := by
    ext a; simp [palette,p]
  have subset : xs.toFinset.image p ⊆ S.image p ∪ (S.powerset ×ˢ S.powerset) := by
    intro pair hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    have inside := List.mem_toFinset.mp hx
    by_cases hs : x ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,hs,rfl⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_powerset.mpr
        intro y hy
        obtain ⟨hu',hr⟩ := Finset.mem_filter.mp hy
        obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hu'
        by_contra no
        have z := (sep x inside hs y hu (fun yy => hn (List.mem_toFinset.mpr yy)) no).1
        simp [z] at hr
      · apply Finset.mem_powerset.mpr
        intro y hy
        obtain ⟨hu',hr⟩ := Finset.mem_filter.mp hy
        obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hu'
        by_contra no
        have z := (sep x inside hs y hu (fun yy => hn (List.mem_toFinset.mpr yy)) no).2
        simp [z] at hr
  rw [← List.toFinset_card_of_nodup (show (palette R U xs).Nodup from List.nodup_dedup _),ids]
  apply (Finset.card_le_card subset).trans
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add (Finset.card_image_le) (by simp)

def HasBoundedSeparators (R : E → E → Bool) (U : Finset E) (w : ℕ) (t : Term E Unit) : Prop :=
  (∃ S, S.card ≤ w ∧ CutSeparator R U t.leafList S) ∧
    match t with
    | .leaf _ => True
    | .node _ l r => HasBoundedSeparators R U w l ∧ HasBoundedSeparators R U w r

theorem fits_of_separators {R : E → E → Bool} {U : Finset E} {w : ℕ} {t : Term E Unit}
    (h : HasBoundedSeparators R U w t) : Fits R U (w+2^w*2^w) t := by
  have bound {xs : List E} (sep : ∃ S, S.card ≤ w ∧ CutSeparator R U xs S) :
      (palette R U xs).length ≤ w+2^w*2^w+1 := by
    obtain ⟨S,hw,here⟩ := sep
    have pw := Nat.pow_le_pow_right (show 0<2 by decide) hw
    exact (palette_le_of_separator here).trans ((Nat.add_le_add hw (Nat.mul_le_mul pw pw)).trans (Nat.le_succ _))
  induction t with
  | leaf => exact ⟨bound h.1,trivial⟩
  | node b l r il ir => exact ⟨bound h.1,il h.2.1,ir h.2.2⟩

end BinaryTreeAutomata.Relational.Layout

end CourcelleSeparatorColors

section CourcelleBagSeparator

-- CourcelleBagSeparator
namespace MetricMSO.Incidence
open BinaryTreeAutomata.Relational.Layout Lax689794.GraphWords
open scoped Classical
noncomputable section

abbrev Node (D : List ℕ) := Fin (nodeCount D)

structure Homes (I : Instance) (D : List ℕ) where
  addr : Entity I → Node D
  vert : ∀ a, a ∈ bagAt I.n D (addr (.inl a)).val
  edge : ∀ d : Edge I, ∀ a ∈ d.val, a ∈ bagAt I.n D (addr (.inr d)).val

/-- Assign each entity to the first encoded bag that contains it. -/
def homeAddress (I : Instance) (D : List ℕ) (hn : 0<nodeCount D) : Entity I → Node D :=
  let fallback : Node D := ⟨0,hn⟩
  Sum.elim (fun a => firstIndex fallback (fun i => decide (a∈bagAt I.n D i.val)))
    (fun e => firstIndex fallback (fun i => decide (e.val.toFinset ⊆ bagAt I.n D i.val)))

def encodedHomes {I : Instance} {D : List ℕ} {w : ℕ} (hd : NiceDecomposition I.G w D) :
    Homes I D := by
  classical
  have vcover (a : Fin I.n) : ∃ i : Node D, a ∈ bagAt I.n D i.val := by
    obtain ⟨i,hi,ha⟩ := hd.covers a; exact ⟨⟨i,hi⟩,ha⟩
  have ecover (d : Sym2 (Fin I.n)) (he : d ∈ I.G.edgeSet) :
      ∃ i : Node D, ∀ a ∈ d, a ∈ bagAt I.n D i.val := by
    induction d using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨i,hi,ha,hb⟩ := hd.edges a b he
      refine ⟨⟨i,hi⟩,?_⟩
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl|rfl
      · exact ha
      · exact hb
  let fallback : Node D := ⟨0,hd.nonempty⟩
  let V := fun (a : Fin I.n) (i : Node D) => decide (a ∈ bagAt I.n D i.val)
  let E := fun (e : Edge I) (i : Node D) => decide (e.val.toFinset ⊆ bagAt I.n D i.val)
  refine ⟨homeAddress I D hd.nonempty,?_,?_⟩
  · intro a
    obtain ⟨i,h⟩ := vcover a
    exact of_decide_eq_true (firstIndex_hits fallback (V a) ⟨i,decide_eq_true h⟩)
  · intro e a ha
    obtain ⟨i,hi⟩ := ecover e.val e.property
    have sub : e.val.toFinset ⊆ bagAt I.n D i.val := fun x hx => hi x (Sym2.mem_toFinset.mp hx)
    have fit : e.val.toFinset ⊆ bagAt I.n D (firstIndex fallback (E e)).val :=
      of_decide_eq_true (firstIndex_hits fallback (E e) ⟨i,decide_eq_true sub⟩)
    exact fit (Sym2.mem_toFinset.mpr ha)

theorem homes_exist {I : Instance} {D : List ℕ} {w : ℕ} (hd : NiceDecomposition I.G w D) :
    Nonempty (Homes I D) := ⟨encodedHomes hd⟩

def graphBits (I : Instance) (x y : Entity I) : Bool := decide (graphRelation I x y)

theorem graphBits_loopless (I : Instance) (e : Entity I) : graphBits I e e = false := by
  apply decide_eq_false_iff_not.mpr
  cases e <;> simp [graphRelation]

private lemma walk_constant {V : Type} {G : SimpleGraph V} (side : V → Bool)
    (h : ∀ {a b}, G.Adj a b → side a = side b) {i j : V} (p : G.Walk i j) :
    side i = side j := by
  induction p with
  | nil => rfl
  | cons adj _ ih => exact (h adj).trans ih

/-- A cut of bag nodes can use any selection of the components after removing the top bag. -/
def Sides (D : List ℕ) (top : Node D) (side : Node D → Bool) : Prop :=
  ∀ i j, (treeGraph D).Adj i j → i ≠ top → j ≠ top → side i = side j

private theorem side_constant {I : Instance} {D : List ℕ} {w : ℕ}
    (hd : NiceDecomposition I.G w D) {top : Node D} {side : Node D → Bool}
    (hs : Sides D top side) {a : Fin I.n} (notTop : a ∉ bagAt I.n D top.val)
    {i j : Node D} (hi : a ∈ bagAt I.n D i.val) (hj : a ∈ bagAt I.n D j.val) :
    side i = side j := by
  let S := {i : Node D | a ∈ bagAt I.n D i.val}
  obtain ⟨p⟩ := (hd.connected a).preconnected (⟨i,hi⟩ : S) (⟨j,hj⟩ : S)
  apply walk_constant (fun v : S => side v.val) _ p
  rintro ⟨x,hx⟩ ⟨y,hy⟩ edge
  exact hs x y edge (fun eq => notTop (eq ▸ hx)) (fun eq => notTop (eq ▸ hy))

/-- Vertices in the top bag intercept every incidence or adjacency crossing the cut.
Items hosted in that bag may be split in any order, including multiple edge items. -/
theorem bag_separates {I : Instance} {D : List ℕ} {w : ℕ}
    (hd : NiceDecomposition I.G w D) (home : Homes I D) (top : Node D) (side : Node D → Bool)
    (hs : Sides D top side) (xs : List (Entity I)) (U : Finset (Entity I))
    (membership : ∀ e, home.addr e ≠ top → (e ∈ xs ↔ side (home.addr e) = true)) :
    CutSeparator (graphBits I) U xs (vertexSet I (bagAt I.n D top.val)) ∧
      (vertexSet I (bagAt I.n D top.val)).card ≤ w+1 := by
  let B := bagAt I.n D top.val
  have vertex_at {a : Fin I.n} (ha : a ∉ B) (i : Node D) (hi : a ∈ bagAt I.n D i.val) :
      (Sum.inl a : Entity I) ∈ xs ↔ side i = true := by
    have away : home.addr (.inl a) ≠ top := by
      intro eq; apply ha; change a ∈ bagAt I.n D top.val; rw [← eq]; exact home.vert a
    rw [membership _ away]
    rw [side_constant hd hs ha (home.vert a) hi]
  have same {x y : Entity I} (hx : x ∉ vertexSet I B) (hy : y ∉ vertexSet I B)
      (r : graphRelation I x y) : (x ∈ xs ↔ y ∈ xs) := by
    cases x with
    | inl a => cases y with
      | inl b =>
        have xout : a ∉ B := by simpa [vertexSet] using hx
        have yout : b ∉ B := by simpa [vertexSet] using hy
        obtain ⟨i,hi,ha,hb⟩ := hd.edges a b r
        exact (vertex_at xout ⟨i,hi⟩ ha).trans (vertex_at yout ⟨i,hi⟩ hb).symm
      | inr d => exact False.elim r
    | inr d => cases y with
      | inr _ => exact False.elim r
      | inl a =>
        have out : a ∉ B := by simpa [vertexSet] using hy
        have hmem := home.edge d a r
        have away : home.addr (.inr d) ≠ top := by
          intro eq; apply out; change a ∈ bagAt I.n D top.val; rw [← eq]; exact hmem
        exact (membership _ away).trans (vertex_at out _ hmem).symm
  constructor
  · intro x hx hx' y _ hy hy'
    have p : ¬ graphRelation I x y := fun r => hy ((same hx' hy' r).mp hx)
    have q : ¬ graphRelation I y x := fun r => hy ((same hy' hx' r).mpr hx)
    simp [graphBits,p,q]
  · simpa [vertexSet] using hd.width top.val top.isLt

end
end MetricMSO.Incidence

end CourcelleBagSeparator

section CourcelleGraphRelationMachine

-- CourcelleGraphRelationMachine
namespace MetricMSO.Compiler
open OAI.ExactQuantumFactoring.BitStackProgram MetricMSO.Incidence
namespace FileLocalCourcelleGraphRelationMachinebits
abbrev bits := (id : Word → Word)
end FileLocalCourcelleGraphRelationMachinebits
open FileLocalCourcelleGraphRelationMachinebits (bits)
abbrev VertexPair := ℕ × ℕ

def diagonal (p : VertexPair) := decide (p.1=p.2)

def relationBits (g : ℕ × Word) (p q : VertexPair) : Bool :=
  diagonal q && (if diagonal p then ((g.2[p.1*g.1+q.1]?).getD false)
    else decide (p.1=q.1) || decide (p.2=q.1))

private noncomputable def diagonalP : Procedure pointE Procedure.boolCode diagonal := Compiled.Eval.natEq

noncomputable def relationP : Procedure (prodCode graphE (prodCode pointE pointE)) Procedure.boolCode
    (fun z => relationBits z.1 z.2.1 z.2.2) := by
  let g := Procedure.first graphE (prodCode pointE pointE)
  let pair := Procedure.second graphE (prodCode pointE pointE)
  let p := (Procedure.first pointE pointE).comp pair
  let q := (Procedure.second pointE pointE).comp pair
  let u := (Procedure.first Nat.bits Nat.bits).comp p
  let v := (Procedure.second Nat.bits Nat.bits).comp p
  let w := (Procedure.first Nat.bits Nat.bits).comp q
  let dim := (Procedure.unaryToBits.comp (Procedure.first unaryCode bits)).comp g
  let m := (Procedure.second unaryCode bits).comp g
  let j := Procedure.binaryAdd.comp ((Procedure.binaryMul.comp (u.pair dim)).pair w)
  let dataP := (Procedure.second bits bits).comp (Compiled.Header.takeDrop.comp (j.pair m))
  let touch := Procedure.boolOr.comp ((Compiled.Eval.natEq.comp (u.pair w)).pair (Compiled.Eval.natEq.comp (v.pair w)))
  let r := Procedure.conditional (diagonalP.comp p) (Procedure.head.comp dataP) touch
  exact (Procedure.boolAnd.comp ((diagonalP.comp q).pair r)).congrFun (by
    intro x; simp [relationBits,Function.comp_def,List.headD_eq_head?_getD,List.head?_drop])

theorem sorted_edge {n : ℕ} (d : Sym2 (Fin n)) : s(d.inf,d.sup) = d := by
  induction d using Sym2.inductionOn with
  | _ a b =>
    rcases le_total a b with h|h
    · simp [inf_eq_left.mpr h,sup_eq_right.mpr h]
    · simpa [inf_eq_right.mpr h,sup_eq_left.mpr h] using (Sym2.eq_swap (a:=b) (b:=a))

theorem ends_ne {I : Instance} (e : Edge I) : e.val.inf.val ≠ e.val.sup.val := by
  have edge : I.G.Adj e.val.inf e.val.sup := by change s(e.val.inf,e.val.sup)∈I.G.edgeSet; rw [sorted_edge]; exact e.property
  intro h; exact edge.ne (Fin.ext h)

theorem entityPair_injective (I : Instance) : Function.Injective (entityPair I) := by
  rintro (a|e) (b|d) eq
  · exact congrArg Sum.inl (Fin.ext (congrArg Prod.fst eq))
  · exact (ends_ne d ((congrArg Prod.fst eq).symm.trans (congrArg Prod.snd eq))).elim
  · exact (ends_ne e ((congrArg Prod.fst eq).trans (congrArg Prod.snd eq).symm)).elim
  · apply congrArg Sum.inr; apply Subtype.ext
    rw [← sorted_edge e.val,← sorted_edge d.val]
    exact congrArg₂ (fun a b => s(a,b)) (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))

theorem relation_correct (I : Instance) (x y : Entity I) :
    relationBits (I.n,adjBits I) (entityPair I x) (entityPair I y) = graphBits I x y := by
  classical
  apply Bool.eq_iff_iff.mpr
  have flag : graphBits I x y = true ↔ graphRelation I x y :=
    Iff.of_eq (@decide_eq_true_eq (graphRelation I x y) (Classical.propDecidable _))
  rw [flag]
  cases x with
  | inl a =>
    cases y with
    | inl b => simp [relationBits,diagonal,entityPair,graphRelation,adjBits,flat_bit]
    | inr d => simp [relationBits,diagonal,entityPair,ends_ne,graphRelation]
  | inr e =>
    cases y with
    | inr d => simp [relationBits,diagonal,entityPair,ends_ne,graphRelation]
    | inl b =>
      have touch : b∈e.val ↔ b=e.val.inf ∨ b=e.val.sup := calc
        _ ↔ b∈s(e.val.inf,e.val.sup) := by rw [sorted_edge]
        _ ↔ _ := Sym2.mem_iff
      change relationBits _ (e.val.inf.val,e.val.sup.val) (b.val,b.val)=true ↔ b∈e.val
      rw [touch]
      have hv : diagonal (b.val,b.val)=true := decide_eq_true rfl
      have he : diagonal (e.val.inf.val,e.val.sup.val)=false := decide_eq_false (ends_ne e)
      simp only [relationBits,hv,he,if_false,Bool.false_eq_true,Bool.true_and,Bool.or_eq_true,decide_eq_true_eq]
      exact or_congr ⟨fun h => Fin.ext h.symm,fun h => (congrArg Fin.val h).symm⟩
        ⟨fun h => Fin.ext h.symm,fun h => (congrArg Fin.val h).symm⟩

noncomputable def pairEqP : Procedure (prodCode pointE pointE) Procedure.boolCode (fun z => decide (z.1=z.2)) := by
  let a := Procedure.first pointE pointE
  let b := Procedure.second pointE pointE
  let fst := Procedure.first Nat.bits Nat.bits
  let snd := Procedure.second Nat.bits Nat.bits
  let eq := Compiled.Eval.natEq
  exact (Procedure.boolAnd.comp ((eq.comp ((fst.comp a).pair (fst.comp b))).pair
    (eq.comp ((snd.comp a).pair (snd.comp b))))).congrFun (by
      rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; apply Bool.eq_iff_iff.mpr; simp [Function.comp_def,Prod.ext_iff])

end MetricMSO.Compiler

end CourcelleGraphRelationMachine

section BinaryTapeSerialization

-- BinaryTapeSerialization
namespace BinaryDelimitedList
open OAI.ExactQuantumFactoring.BitStackProgram
variable {A : Type}

namespace FileLocalBinaryTapeSerializationbits
abbrev bits := (id : Word → Word)
end FileLocalBinaryTapeSerializationbits
open FileLocalBinaryTapeSerializationbits (bits)
namespace FileLocalBinaryTapeSerializationunitE
abbrev unitE := fun (_ : Unit) => ([] : Word)
end FileLocalBinaryTapeSerializationunitE
open FileLocalBinaryTapeSerializationunitE (unitE)

private theorem data_length (e : A → Word) (xs : List A) : (xs.flatMap e).length ≤ (encode e xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,encode,List.length_cons,pairBits_length]; omega

private theorem append_data (xs : List A) (e : A → Word) (acc : Word) :
    xs.foldl (fun w x => w++e x) acc = acc++xs.flatMap e := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih,List.append_assoc]

/-- Emit the contents of each framed field in sequence, removing the list framing. -/
noncomputable def concatP (e : A → Word) (a : A) : Procedure (encode e) bits (List.flatMap e) := by
  let args := Procedure.second unitE (prodCode e bits)
  let f := ((Procedure.identity bits).precompose e).comp ((Procedure.first e bits).comp args)
  let acc := (Procedure.second e bits).comp args
  let step := Procedure.append.comp (acc.pair f)
  let P := foldInput unitE e bits a step (Procedure.constant (encode e) unitE ()) (Procedure.identity (encode e))
    (Procedure.constant (encode e) bits []) (countP e a) (fun _ => le_rfl) Polynomial.X (by
      intro xs i _
      change (((xs.take i).foldl (fun w x => w++e x) ([] : Word))).length ≤ _
      rw [append_data,List.nil_append]
      have h := (data_length e (xs.take i)).trans (wire_sublist e (List.take_sublist i xs))
      simp only [Polynomial.eval_X]
      change _ ≤ xs.length+(prodCode unitE (prodCode (encode e) bits) ((),xs,[])).length
      simp only [prodCode,pairBits_length]; omega)
  exact P.congrFun (fun xs => by simpa using append_data xs e [])

noncomputable def flagsP : Procedure (encode Procedure.boolCode) bits id :=
  (concatP Procedure.boolCode false).congrFun (by intro xs; simp [Procedure.boolCode])

end BinaryDelimitedList

end BinaryTapeSerialization

section CourcelleProfileMachine

-- CourcelleProfileMachine
namespace MetricMSO.Compiler.LayoutTape
open OAI.ExactQuantumFactoring.BitStackProgram BinaryTreeAutomata.Relational.Layout Incidence

abbrev Point := VertexPair
abbrev Signature := Word × Word
namespace FileLocalCourcelleProfileMachinebits
abbrev bits := (id : Word → Word)
end FileLocalCourcelleProfileMachinebits
open FileLocalCourcelleProfileMachinebits (bits)
abbrev sigE := prodCode bits bits
abbrev Env := (ℕ × Word) × List Point × List Point
abbrev envE := prodCode graphE (prodCode pointsE pointsE)

def sig (c : Env) (x : Point) : Signature :=
  let bit := fun y => !(decide (y∈c.2.2))
  (c.2.1.map (fun y => bit y && relationBits c.1 x y),
   c.2.1.map (fun y => bit y && relationBits c.1 y x))

noncomputable def sigEq : Procedure (prodCode sigE sigE) Procedure.boolCode (fun z => decide (z.1 = z.2)) := by
  let l := Procedure.first sigE sigE
  let r := Procedure.second sigE sigE
  let f := Procedure.first bits bits
  let s := Procedure.second bits bits
  let a := BinaryDelimitedList.wordEq.comp ((f.comp l).pair (f.comp r))
  let b := BinaryDelimitedList.wordEq.comp ((s.comp l).pair (s.comp r))
  exact (Procedure.boolAnd.comp (a.pair b)).congrFun (by
    rintro ⟨⟨u,v⟩,⟨x,y⟩⟩; apply Bool.eq_iff_iff.mpr; simp [Function.comp_def,Prod.ext_iff])

noncomputable def sigP : Procedure (prodCode envE pointE) sigE (fun z => sig z.1 z.2) := by
  let arg := prodCode envE pointE
  let c := Procedure.first envE pointE
  let x := Procedure.second envE pointE
  let g := (Procedure.first graphE (prodCode pointsE pointsE)).comp c
  let pair := (Procedure.second graphE (prodCode pointsE pointsE)).comp c
  let all := (Procedure.first pointsE pointsE).comp pair
  let xs := (Procedure.second pointsE pointsE).comp pair
  let cx := Procedure.first arg pointE
  let y := Procedure.second arg pointE
  let outside := Procedure.boolNot.comp ((BinaryDelimitedList.memberP pointE (0,0) pairEqP).comp (y.pair (xs.comp cx)))
  let forward := relationP.comp ((g.comp cx).pair ((x.comp cx).pair y))
  let backward := relationP.comp ((g.comp cx).pair (y.pair (x.comp cx)))
  let applyAll {f : (Env × Point) × Point → Bool} (p : Procedure (prodCode arg pointE) Procedure.boolCode f) :=
    BinaryDelimitedList.flagsP.comp ((BinaryDelimitedList.mapWith arg pointE Procedure.boolCode (0,0) p).comp
      ((Procedure.identity arg).pair all))
  let P := (applyAll (Procedure.boolAnd.comp (outside.pair forward))).pair (applyAll (Procedure.boolAnd.comp (outside.pair backward)))
  exact P.congrFun (by
    intro z
    apply Prod.ext <;> apply List.map_congr_left <;> intro v hv <;> dsimp only [Function.comp_apply,id_eq,sig] <;>
      apply Bool.eq_iff_iff.mpr <;> simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not])

def colors (c : Env) := (c.2.2.map (sig c)).dedup

noncomputable def colorsP : Procedure envE (BinaryDelimitedList.encode sigE) colors := by
  let r := Procedure.second graphE (prodCode pointsE pointsE)
  let xs := (Procedure.second pointsE pointsE).comp r
  let sigs := (BinaryDelimitedList.mapWith envE pointE sigE (0,0) sigP).comp ((Procedure.identity envE).pair xs)
  exact (BinaryDelimitedList.dedupP sigE ([],[]) sigEq).comp sigs

def indexValue (c : Env) (x : Point) := @List.idxOf Signature (instBEqOfDecidableEq) (sig c x) (colors c)

noncomputable def indexP : Procedure (prodCode envE pointE) Nat.bits (fun z => indexValue z.1 z.2) := by
  let colors := colorsP.comp (Procedure.first envE pointE)
  exact Procedure.unaryToBits.comp ((BinaryDelimitedList.indexP sigE ([],[]) sigEq).comp (sigP.pair colors))

open scoped Classical in
noncomputable def label {E : Type} [DecidableEq E] (all : List E) (s : Finset E × Finset E) : Signature :=
  (all.map (fun x => decide (x∈s.1)),all.map (fun x => decide (x∈s.2)))

private theorem label_inj {E : Type} [DecidableEq E] (all : List E) (full : ∀ x, x∈all) :
    Function.Injective (label all) := by
  intro p q eq
  have a := congrArg Prod.fst eq
  have b := congrArg Prod.snd eq
  apply Prod.ext <;> ext x
  · have h := List.map_inj_left.mp a x (full x)
    exact Iff.of_eq (by simpa only [decide_eq_true_eq] using congrArg (fun v => v=true) h)
  · have h := List.map_inj_left.mp b x (full x)
    exact Iff.of_eq (by simpa only [decide_eq_true_eq] using congrArg (fun v => v=true) h)

noncomputable def context (I : Instance) (xs : List (Entity I)) : Env :=
  ((I.n,adjBits I),(entities I).map (entityPair I),xs.map (entityPair I))

theorem sig_spec (I : Instance) (xs : List (Entity I)) (e : Entity I) :
    sig (context I xs) (entityPair I e) =
      label (entities I) (profile (graphBits I) (entities I).toFinset xs e) := by
  classical
  have has (v : Entity I) : entityPair I v ∈ xs.map (entityPair I) ↔ v∈xs := by
    rw [List.mem_map]; constructor
    · rintro ⟨a,ha,h⟩; rwa [←entityPair_injective I h]
    · exact fun h => ⟨v,h,rfl⟩
  apply Prod.ext <;> simp only [sig,context,label,List.map_map] <;> apply List.map_congr_left <;>
    intro v hv <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [Function.comp_apply,relation_correct,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
      decide_eq_true_eq,has,profile,Finset.mem_filter,Finset.mem_sdiff,List.mem_toFinset,hv,true_and]

theorem colors_spec (I : Instance) (xs : List (Entity I)) :
    colors (context I xs) = (palette (graphBits I) (entities I).toFinset xs).map (label (entities I)) := by
  classical
  change ((xs.map (entityPair I)).map (sig (context I xs))).dedup = _
  have same : (xs.map (entityPair I)).map (sig (context I xs)) =
      (xs.map (profile (graphBits I) (entities I).toFinset xs)).map (label (entities I)) := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left (fun e _ => sig_spec I xs e)
  rw [same,List.dedup_map_of_injective (label_inj _ (entities_complete I))]
  rfl

private theorem idx_map {A B : Type} [BEq A] [LawfulBEq A] [BEq B] [LawfulBEq B] (f : A → B)
    (inj : Function.Injective f) (xs : List A) (x : A) : (xs.map f).idxOf (f x) = xs.idxOf x := by
  classical
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y=x
    · subst y; simp
    · rw [List.map_cons,List.idxOf_cons_ne _ (fun he => h (inj he)),List.idxOf_cons_ne _ h,ih]

theorem index_spec (I : Instance) (xs : List (Entity I)) (x : Entity I) :
    indexValue (context I xs) (entityPair I x) =
      (palette (graphBits I) (entities I).toFinset xs).idxOf (profile (graphBits I) (entities I).toFinset xs x) := by
  classical
  rw [indexValue,colors_spec,sig_spec]
  exact @idx_map _ Signature _ _ instBEqOfDecidableEq _ _ (label_inj _ (entities_complete I)) _ _

end MetricMSO.Compiler.LayoutTape

end CourcelleProfileMachine

section CourcelleJoinCells

-- CourcelleJoinCells
namespace MetricMSO.Compiler.LayoutTape
open OAI.ExactQuantumFactoring.BitStackProgram BinaryTreeAutomata.Relational.Layout Incidence

abbrev Search := ℕ × Env
abbrev searchE := prodCode unaryCode envE
abbrev Query := Search × ℕ
abbrev queryE := prodCode searchE Nat.bits

def shade (a : Search) (p : Point) := indexValue a.2 p % (a.1+1)

noncomputable def shadeP : Procedure (prodCode searchE pointE) Nat.bits (fun z => shade z.1 z.2) := by
  let a := Procedure.first searchE pointE
  let m := Procedure.successor.comp (Procedure.unaryToBits.comp ((Procedure.first unaryCode envE).comp a))
  let e := (Procedure.second unaryCode envE).comp a
  let x := Procedure.second searchE pointE
  exact Procedure.binaryMod.comp ((indexP.comp (e.pair x)).pair m)

def chosen (a : Search) (i : ℕ) := a.2.2.2.find? (fun p => decide (shade a p=i))

private noncomputable def matchColorP : Procedure (prodCode queryE pointE) Procedure.boolCode
    (fun z => decide (shade z.1.1 z.2=z.1.2)) := by
  let q := Procedure.first queryE pointE
  let a := (Procedure.first searchE Nat.bits).comp q
  let i := (Procedure.second searchE Nat.bits).comp q
  let p := Procedure.second queryE pointE
  exact Compiled.Eval.natEq.comp ((shadeP.comp (a.pair p)).pair i)

abbrev choiceE := prodCode Procedure.boolCode pointE
def choice (p : Option Point) := (p.isSome,p.getD (0,0))

noncomputable def chosenP : Procedure queryE choiceE (fun z => choice (chosen z.1 z.2)) := by
  let s := Procedure.first searchE Nat.bits
  let env := (Procedure.second unaryCode envE).comp s
  let xy := (Procedure.second graphE (prodCode pointsE pointsE)).comp env
  let xs := (Procedure.second pointsE pointsE).comp xy
  let flt := (BinaryDelimitedList.filterWith queryE pointE (0,0) matchColorP).comp ((Procedure.identity queryE).pair xs)
  let yes := Procedure.boolNot.comp ((BinaryDelimitedList.isEmptyP pointE).comp flt)
  let first := ((Procedure.first pointE pointsE).comp (BinaryDelimitedList.uncons pointE (0,0))).comp flt
  exact (yes.pair first).congrFun (by
    rintro ⟨s,i⟩
    let vs := s.2.2.2.filter (fun p => decide (shade s p=i))
    change (!vs.isEmpty,vs.headD (0,0)) = choice (chosen s i)
    have eq : chosen s i=vs.head? := List.head?_filter.symm
    rw [eq]; cases vs <;> rfl)

abbrev NodeData := ℕ × (ℕ × Word) × List Point × List Point × List Point
abbrev nodeE := prodCode unaryCode (prodCode graphE (prodCode pointsE (prodCode pointsE pointsE)))

def left (d : NodeData) : Search := (d.1,d.2.1,d.2.2.1,d.2.2.2.1)
def right (d : NodeData) : Search := (d.1,d.2.1,d.2.2.1,d.2.2.2.2)
def parent (d : NodeData) : Search := (d.1,d.2.1,d.2.2.1,d.2.2.2.1++d.2.2.2.2)

private abbrev tailE := prodCode pointsE (prodCode pointsE pointsE)
private abbrev bodyE := prodCode graphE tailE
private noncomputable def graphP' := (Procedure.first graphE tailE).comp (Procedure.second unaryCode bodyE)
private noncomputable def listsP := (Procedure.second graphE tailE).comp (Procedure.second unaryCode bodyE)
private noncomputable def childrenP := (Procedure.second pointsE (prodCode pointsE pointsE)).comp listsP
private noncomputable def mkSearch {f : NodeData → List Point} (xs : Procedure nodeE pointsE f) :=
  (Procedure.first unaryCode bodyE).pair (graphP'.pair (((Procedure.first pointsE (prodCode pointsE pointsE)).comp listsP).pair xs))

noncomputable def leftP : Procedure nodeE searchE left := mkSearch ((Procedure.first pointsE pointsE).comp childrenP)
noncomputable def rightP : Procedure nodeE searchE right := mkSearch ((Procedure.second pointsE pointsE).comp childrenP)
noncomputable def parentP : Procedure nodeE searchE parent := mkSearch ((BinaryDelimitedList.appendP pointE).comp childrenP)

def upCell (side : NodeData → Search) (d : NodeData) (i : ℕ) :=
  ((chosen (side d) i).map (shade (parent d))).getD 0

noncomputable def upP {side : NodeData → Search} (sideP : Procedure nodeE searchE side) :
    Procedure (prodCode nodeE Nat.bits) Nat.bits (fun z => upCell side z.1 z.2) := by
  let e := prodCode nodeE Nat.bits
  let node := Procedure.first nodeE Nat.bits
  let c := chosenP.comp ((sideP.comp node).pair (Procedure.second nodeE Nat.bits))
  let yes := (Procedure.first Procedure.boolCode pointE).comp c
  let x := (Procedure.second Procedure.boolCode pointE).comp c
  let color := shadeP.comp ((parentP.comp node).pair x)
  exact (Procedure.conditional yes color (Procedure.constant e Nat.bits 0)).congrFun (by
    rintro ⟨a,i⟩; change (if (chosen (side a) i).isSome then shade (parent a) ((chosen (side a) i).getD (0,0)) else 0) = _
    unfold upCell; cases chosen (side a) i <;> rfl)

def crossCell (a b : NodeData → Search) (d : NodeData) (i j : ℕ) : Bool :=
  match chosen (a d) i, chosen (b d) j with
  | some x,some y => relationBits d.2.1 x y
  | _,_ => false

noncomputable def crossP {a b : NodeData → Search} (p : Procedure nodeE searchE a) (q : Procedure nodeE searchE b) :
    Procedure (prodCode (prodCode nodeE Nat.bits) Nat.bits) Procedure.boolCode
      (fun z => crossCell a b z.1.1 z.1.2 z.2) := by
  let ei := prodCode nodeE Nat.bits
  let pair := Procedure.first ei Nat.bits
  let d := (Procedure.first nodeE Nat.bits).comp pair
  let i := (Procedure.second nodeE Nat.bits).comp pair
  let j := Procedure.second ei Nat.bits
  let u := chosenP.comp ((p.comp d).pair i)
  let v := chosenP.comp ((q.comp d).pair j)
  let flag := Procedure.first Procedure.boolCode pointE
  let out := Procedure.second Procedure.boolCode pointE
  let yes := Procedure.boolAnd.comp ((flag.comp u).pair (flag.comp v))
  let r := relationP.comp ((graphP'.comp d).pair ((out.comp u).pair (out.comp v)))
  exact (Procedure.boolAnd.comp (yes.pair r)).congrFun (by
    rintro ⟨⟨d,i⟩,j⟩
    change (((chosen (a d) i).isSome && (chosen (b d) j).isSome) && relationBits d.2.1 ((chosen (a d) i).getD (0,0)) ((chosen (b d) j).getD (0,0))) = _
    unfold crossCell; cases chosen (a d) i <;> cases chosen (b d) j <;> rfl)

end MetricMSO.Compiler.LayoutTape

end CourcelleJoinCells

section CourcelleJoinTables

-- CourcelleJoinTables
namespace MetricMSO.Compiler.LayoutTape
open OAI.ExactQuantumFactoring.BitStackProgram BinaryTreeAutomata BinaryTreeAutomata.Relational
open BinaryTreeAutomata.Relational.Layout Incidence

abbrev Table := List ℕ × List ℕ × Word × Word
namespace FileLocalCourcelleJoinTablesbits
abbrev bits := (id : Word → Word)
end FileLocalCourcelleJoinTablesbits
open FileLocalCourcelleJoinTablesbits (bits)
private abbrev numbers := BinaryDelimitedList.encode Nat.bits
abbrev opE := prodCode numbers (prodCode numbers (prodCode bits bits))

def plane (n : ℕ) (f : ℕ → ℕ → Bool) := (List.range n).flatMap (fun i => (List.range n).map (f i))

def operator (d : NodeData) : Table :=
  let n := d.1+1
  ((List.range n).map (upCell left d),(List.range n).map (upCell right d),
   plane n (crossCell left right d),plane n (crossCell right left d))

private noncomputable def planeP {f : NodeData → ℕ → ℕ → Bool}
    (p : Procedure (prodCode (prodCode nodeE Nat.bits) Nat.bits) Procedure.boolCode (fun z => f z.1.1 z.1.2 z.2)) :
    Procedure nodeE bits (fun d => plane (d.1+1) (f d)) := by
  let size := Procedure.unarySuccessor.comp (Procedure.first unaryCode (prodCode graphE (prodCode pointsE (prodCode pointsE pointsE))))
  let row := BinaryDelimitedList.flagsP.comp (BinaryDelimitedList.rangeIn (size.comp (Procedure.first nodeE Nat.bits)) p)
  let all := BinaryDelimitedList.rangeIn size row
  exact ((BinaryDelimitedList.concatP bits []).comp all).congrFun (by intro d; simp [Function.comp_def,plane,List.flatMap_def])

noncomputable def operatorP : Procedure nodeE opE operator := by
  let n := Procedure.unarySuccessor.comp (Procedure.first unaryCode (prodCode graphE (prodCode pointsE (prodCode pointsE pointsE))))
  exact (BinaryDelimitedList.rangeIn n (upP leftP)).pair ((BinaryDelimitedList.rangeIn n (upP rightP)).pair
    ((planeP (crossP leftP rightP)).pair (planeP (crossP rightP leftP))))

def finPlane {n : ℕ} (f : Fin n → Fin n → Bool) := (List.finRange n).flatMap (fun i => (List.finRange n).map (f i))

def tableOf {n : ℕ} (b : Join n) : Table := ((List.finRange n).map (fun i => (b.left i).val),
  (List.finRange n).map (fun i => (b.right i).val),finPlane b.forward,finPlane b.backward)

noncomputable def nodeData (I : Instance) (m : ℕ) (xs ys : List (Entity I)) : NodeData :=
  (m,(I.n,adjBits I),(entities I).map (entityPair I),xs.map (entityPair I),ys.map (entityPair I))

private theorem shade_spec (I : Instance) (m : ℕ) (xs : List (Entity I)) (x : Entity I) :
    shade (m,context I xs) (entityPair I x) =
      (index (graphBits I) (entities I).toFinset m xs x).val := by rw [shade,index,index_spec]

private theorem chosen_spec (I : Instance) (m : ℕ) (xs : List (Entity I)) (i : Fin (m+1)) :
    chosen (m,context I xs) i.val = (rep (graphBits I) (entities I).toFinset m xs i).map (entityPair I) := by
  unfold chosen rep
  change ((xs.map (entityPair I)).find? _) = _
  rw [List.find?_map]
  congr 2
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,shade_spec,decide_eq_true_eq,beq_iff_eq]
  exact ⟨fun eq => Fin.ext eq,fun eq => congrArg Fin.val eq⟩

private theorem up_spec (I : Instance) (m : ℕ) (xs zs : List (Entity I)) (i : Fin (m+1)) :
    ((chosen (m,context I xs) i.val).map (shade (m,context I zs))).getD 0 =
      (up (graphBits I) (entities I).toFinset m xs zs i).val := by
  rw [chosen_spec,up]
  cases rep (graphBits I) (entities I).toFinset m xs i with
  | none => rfl
  | some e => exact shade_spec I m zs e

private theorem cross_spec (I : Instance) (m : ℕ) (xs ys : List (Entity I)) (i j : Fin (m+1)) :
    (match chosen (m,context I xs) i.val,chosen (m,context I ys) j.val with
    | some p,some q => relationBits (I.n,adjBits I) p q | _,_ => false) =
      across (graphBits I) (entities I).toFinset m xs ys i j := by
  rw [chosen_spec,chosen_spec,across]
  cases rep (graphBits I) (entities I).toFinset m xs i <;>
    cases rep (graphBits I) (entities I).toFinset m ys j <;> first | rfl | apply relation_correct

private theorem plane_eq {n : ℕ} (f : ℕ → ℕ → Bool) (g : Fin n → Fin n → Bool)
    (h : ∀ i j : Fin n, f i.val j.val = g i j) : plane n f = finPlane g := by
  unfold plane finPlane
  simp only [List.flatMap_def]
  congr 1
  rw [Compiled.Eval.indexedMap]
  apply List.map_congr_left
  intro i _
  rw [Compiled.Eval.indexedMap]
  exact List.map_congr_left (fun j _ => h i j)

/-- Serialize both relabelings and both directed edge matrices of a join. Each color
number is computed from neighborhoods in the actual graph. -/
theorem operator_spec (I : Instance) (m : ℕ) (xs ys : List (Entity I)) :
    operator (nodeData I m xs ys) = tableOf (op (graphBits I) (entities I).toFinset m xs ys) := by
  let d := nodeData I m xs ys
  have l : left d=(m,context I xs) := rfl
  have r : right d=(m,context I ys) := rfl
  have par : parent d=(m,context I (xs++ys)) := by simp [d,parent,nodeData,context]
  have upL (i : Fin (m+1)) : upCell left d i.val = (up (graphBits I) (entities I).toFinset m xs (xs++ys) i).val := by
    rw [upCell,l,par,up_spec]
  have upR (i : Fin (m+1)) : upCell right d i.val = (up (graphBits I) (entities I).toFinset m ys (xs++ys) i).val := by
    rw [upCell,r,par,up_spec]
  have F (i j : Fin (m+1)) : crossCell left right d i.val j.val = across (graphBits I) (entities I).toFinset m xs ys i j := by
    rw [crossCell,l,r]; exact cross_spec I m xs ys i j
  have B (i j : Fin (m+1)) : crossCell right left d i.val j.val = across (graphBits I) (entities I).toFinset m ys xs i j := by
    rw [crossCell,r,l]; exact cross_spec I m ys xs i j
  change ((List.range (m+1)).map (upCell left d),(List.range (m+1)).map (upCell right d),_,_) = _
  unfold tableOf op
  apply Prod.ext
  · rw [Compiled.Eval.indexedMap]; exact List.map_congr_left (fun i _ => upL i)
  · apply Prod.ext
    · change (List.range (m+1)).map (upCell right d) = _
      rw [Compiled.Eval.indexedMap]; exact List.map_congr_left (fun i _ => upR i)
    · exact Prod.ext (plane_eq _ _ F) (plane_eq _ _ B)

end MetricMSO.Compiler.LayoutTape

end CourcelleJoinTables

section CourcelleNumericRelation

-- CourcelleNumericRelation
namespace BinaryTreeAutomata.Numeric
set_option maxHeartbeats 800000
open Relational MetricMSO.Compiler.LayoutTape

def getColor (row : List ℕ) (i : ℕ) := (row[i]?).getD 0
def readPair (k : ℕ) (row : List Bool) (i j : ℕ) := (row[i*k+j]?).getD false

def state (p q : ℕ) (b : Bool) := Nat.pair p (Nat.pair q b.toNat)

def coloredStates (k : ℕ) : List ℕ :=
  let dom := List.range k
  let sets := dom.sublists.map (pack dom)
  sets.flatMap fun p => sets.flatMap fun q => [state p q false,state p q true]

def markColor (k : ℕ) (base : ℕ) (b : Bool) := pack (List.range k) (if b then [base] else [])

def liftColors (k : ℕ) (l r : List ℕ) (a b : ℕ) :=
  let dom := List.range k
  pack dom (((unpack dom a).map (getColor l))++((unpack dom b).map (getColor r)))

def touches (k : ℕ) (v : List Bool) (a b : ℕ) :=
  (unpack (List.range k) a).any fun x => (unpack (List.range k) b).any (readPair k v x)

def mergeCode (k : ℕ) (op : Table) (a b : ℕ) :=
  let x := a.unpair
  let y := b.unpair
  let u := x.2.unpair
  let v := y.2.unpair
  state (liftColors k op.1 op.2.1 x.1 y.1) (liftColors k op.1 op.2.1 u.1 v.1)
    (decide (u.2=1) || decide (v.2=1) || touches k op.2.2.1 x.1 v.1 || touches k op.2.2.2 y.1 u.1)

def relationData (k n base : ℕ) (p q : List Bool) (op : Table) := Data.make (coloredStates k) n
  (fun i => state (markColor k base (mark p i)) (markColor k base (mark q i)) false)
  (mergeCode k op) (fun s => decide (s.unpair.2.unpair.2=1))

private noncomputable def col {k : ℕ} (P : Finset (Fin k)) := setCode (List.finRange k) Fin.val P
noncomputable def encodeColors {k : ℕ} (s : State k) := state (col s.1) (col s.2.1) s.2.2

private theorem col_injective (k : ℕ) : Function.Injective (@col k) :=
  setCode_injective _ (fun _ => by simp) Fin.val_injective

private theorem codes_mem {k : ℕ} (P : Finset (Fin k)) (v : ℕ) :
    v∈unpack (List.range k) (col P) ↔ ∃ q∈P, q.val=v := by
  rw [range_values k]; exact setCode_mem _ _ (fun _ => by simp) P v

private theorem col_eq {k : ℕ} (vs : List ℕ) (P : Finset (Fin k))
    (h : ∀ v,v∈vs ↔ ∃ q∈P, q.val=v) : pack (List.range k) vs = col P := by
  rw [range_values k]; exact pack_as_set vs P h

private theorem get_table {k : ℕ} (f : Fin k → Fin k) (i : Fin k) :
    getColor ((List.finRange k).map (fun q => (f q).val)) i.val = (f i).val := by
  have h : i.val < (List.finRange k).length := by simpa using i.isLt
  simp [getColor,List.getElem?_map,List.getElem?_eq_getElem h]

private theorem plane_table {k : ℕ} (f : Fin k → Fin k → Bool) (i j : Fin k) :
    readPair k (finPlane f) i.val j.val = f i j := by
  have eq : finPlane f = (List.ofFn fun x => List.ofFn (f x)).flatten := by
    simp [finPlane,List.ofFn_eq_map,List.flatMap_def]
  simp only [readPair,eq,MetricMSO.Compiler.flat_bit,Option.getD_some]

private theorem lift_spec {k : ℕ} (l r : Fin k → Fin k) (P Q : Finset (Fin k)) :
    liftColors k ((List.finRange k).map fun q => (l q).val) ((List.finRange k).map fun q => (r q).val)
      (col P) (col Q) = col (P.image l ∪ Q.image r) := by
  apply col_eq
  intro v
  simp only [List.mem_append,List.mem_map,codes_mem,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro (⟨_,⟨a,ha,rfl⟩,eq⟩|⟨_,⟨a,ha,rfl⟩,eq⟩)
    · exact ⟨l a,Or.inl ⟨a,ha,rfl⟩,(get_table l a).symm.trans eq⟩
    · exact ⟨r a,Or.inr ⟨a,ha,rfl⟩,(get_table r a).symm.trans eq⟩
  · rintro ⟨b,(⟨a,ha,rfl⟩|⟨a,ha,rfl⟩),rfl⟩
    · exact Or.inl ⟨_,⟨a,ha,rfl⟩,get_table l a⟩
    · exact Or.inr ⟨_,⟨a,ha,rfl⟩,get_table r a⟩

private theorem touch_spec {k : ℕ} (f : Fin k → Fin k → Bool) (P Q : Finset (Fin k)) :
    touches k (finPlane f) (col P) (col Q) = cross f P Q := by
  apply Bool.eq_iff_iff.mpr
  simp only [touches,List.any_eq_true,codes_mem,cross,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,h⟩; exact ⟨i,hi,j,hj,(plane_table f i j).symm.trans h⟩
  · rintro ⟨i,hi,j,hj,h⟩; exact ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,(plane_table f i j).trans h⟩

private theorem flag_col {k : ℕ} (i : Fin k) (b : Bool) :
    markColor k i.val b = col (if b then {i} else ∅) := by
  apply col_eq
  intro x; cases b <;> simp [eq_comm]

private theorem state_order (k : ℕ) :
    ((List.range k).sublists.map (pack (List.range k))) =
      (((List.finRange k).sublists.map List.toFinset).map col) := by
  rw [range_values k,List.sublists_map,List.map_map,List.map_map]
  apply List.map_congr_left
  intro xs _
  apply pack_as_set
  intro j; simp

/-- The two subset fields encode exactly the currently occupied colors. Both cross
directions and both relabelings use the actual serialized join symbol. -/
theorem relation_rep {L : Type} {k : ℕ} (base : L → Fin k) (p q : L → Bool) (op : Join k) (labels : ℕ → L)
    (n color : ℕ) (P Q : List Bool) (bc : ∀ i<n, (base (labels i)).val=color)
    (hp : ∀ i<n, mark P i=p (labels i)) (hq : ∀ i<n, mark Q i=q (labels i)) :
    Represents (relationData k n color P Q (tableOf op)) (recognizer base p q) labels op n encodeColors := by
  apply make_represents
  · rintro ⟨a,b,u⟩ ⟨c,d,v⟩ h
    have eq := congrArg Nat.unpair h
    simp only [encodeColors,state,Nat.unpair_pair,Prod.mk.injEq] at eq
    have eq' := congrArg Nat.unpair eq.2
    simp only [Nat.unpair_pair,Prod.mk.injEq] at eq'
    exact Prod.ext (col_injective _ eq.1) (Prod.ext (col_injective _ eq'.1) (by cases u <;> cases v <;> simp_all))
  · unfold coloredStates
    dsimp only
    rw [state_order]
    change (((((List.finRange k).sublists.map List.toFinset).map col)).flatMap _) = (((List.finRange k).sublists.map List.toFinset).flatMap
      (fun p => ((List.finRange k).sublists.map List.toFinset).flatMap (fun q => [(p,q,false),(p,q,true)]))).map encodeColors
    simp [List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def,encodeColors]
  · intro i hi
    rw [hp i hi,hq i hi,←bc i hi,flag_col,flag_col]; rfl
  · rintro ⟨x,p,b⟩ ⟨y,q,c⟩
    change mergeCode k (tableOf op) (state (col x) (col p) b) (state (col y) (col q) c) =
      state (col (x.image op.left ∪ y.image op.right)) (col (p.image op.left ∪ q.image op.right)) _
    unfold mergeCode
    simp only [state,Nat.unpair_pair,tableOf,lift_spec,touch_spec]
    cases b <;> cases c <;> rfl
  · rintro ⟨x,y,b⟩
    change decide ((Nat.unpair (Nat.unpair (state (col x) (col y) b)).2).2=1) = b
    simp only [state,Nat.unpair_pair]; cases b <;> rfl

end BinaryTreeAutomata.Numeric

end CourcelleNumericRelation

section CourcelleFPTBounds

-- CourcelleFPTBounds
namespace MetricMSO.Archive

/-- A bivariate time bound with a computable parameter factor and a uniform input exponent. -/
def FPTBound (cost : ℕ → ℕ → ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧ ∃ d : ℕ, ∀ k n, cost k n ≤ f k*(n+1)^d

namespace FPTBound

theorem parameter {f : ℕ → ℕ} (hf : Computable f) : FPTBound (fun k _ => f k) :=
  ⟨f,hf,0,fun _ _ => by simp⟩

theorem constant (a : ℕ) : FPTBound (fun _ _ => a) := parameter (Computable.const a)

theorem input : FPTBound (fun _ n => n) :=
  ⟨fun _ => 1,Computable.const 1,1,fun _ _ => by simp⟩

theorem add {u v : ℕ → ℕ → ℕ} (hu : FPTBound u) (hv : FPTBound v) :
    FPTBound (fun k n => u k n + v k n) := by
  obtain ⟨f,hf,d,h₁⟩ := hu
  obtain ⟨g,hg,e,h₂⟩ := hv
  refine ⟨_,Primrec.nat_add.to_comp.comp hf hg,max d e,?_⟩
  intro k n
  change _ ≤ (f k + g k)*_
  rw [Nat.add_mul]
  exact Nat.add_le_add ((h₁ k n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (Nat.succ_pos _) (le_max_left _ _)))) ((h₂ k n).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))))

theorem mul {u v : ℕ → ℕ → ℕ} (hu : FPTBound u) (hv : FPTBound v) :
    FPTBound (fun k n => u k n * v k n) := by
  obtain ⟨f,hf,d,h₁⟩ := hu
  obtain ⟨g,hg,e,h₂⟩ := hv
  refine ⟨_,Primrec.nat_mul.to_comp.comp hf hg,d+e,?_⟩
  intro k n
  change _ ≤ (f k * g k)*_
  rw [pow_add]
  nlinarith only [Nat.mul_le_mul (h₁ k n) (h₂ k n)]

theorem pow {u : ℕ → ℕ → ℕ} (hu : FPTBound u) (e : ℕ) :
    FPTBound (fun k n => (u k n)^e) := by
  induction e with
  | zero => simpa using constant 1
  | succ e ih => simpa only [pow_succ] using ih.mul hu

theorem poly {u : ℕ → ℕ → ℕ} (hu : FPTBound u) (p : Polynomial ℕ) :
    FPTBound (fun k n => p.eval (u k n)) := by
  induction p using Polynomial.recOnHorner with
  | M0 => simpa using constant 0
  | MC p a _ _ ih => simpa only [Polynomial.eval_add,Polynomial.eval_C] using ih.add (constant a)
  | MX p _ ih => simpa only [Polynomial.eval_mul,Polynomial.eval_X] using ih.mul hu

theorem bodlaender_factor (c : ℕ) : FPTBound (fun k _ => 2^(c*k^3)) := by
  apply parameter
  have hp : Primrec₂ (fun a b : ℕ => a^b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact hp.to_comp.comp (Computable.const 2) (Primrec.nat_mul.to_comp.comp (Computable.const c)
    (hp.to_comp.comp Computable.id (Computable.const 3)))

end FPTBound
end MetricMSO.Archive

end CourcelleFPTBounds

section BinaryMachineOutputGrowth

-- BinaryMachineOutputGrowth
namespace BinaryTM2
open Turing Function HMBinPacking
attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin
  Turing.FinTM2.Γk₀Fin

noncomputable section
lemma init_stk (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    (initList tm s).stk = update (fun _ => []) tm.k₀ s := by
  funext k; by_cases h : k = tm.k₀
  · subst k; simp [initList]
  · simp [h, initList, update]

lemma halt_stk (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk = update (fun _ => []) tm.k₁ s := by
  funext k; by_cases h : k = tm.k₁
  · subst k; simp [haltList]
  · simp [h, haltList, update]

private def depth {K Λ σ : Type} {Γ : K → Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => depth q + 1
  | .pop _ _ q => depth q
  | .peek _ _ q => depth q
  | .load _ q => depth q
  | .branch _ q r => max (depth q) (depth r)
  | .goto _ | .halt => 0

private theorem stackBound {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (p : TM2.Stmt Γ Λ σ) (v : σ) (s : ∀ i, List (Γ i)) (i : K) :
    ((TM2.stepAux p v s).stk i).length ≤ (s i).length + depth p := by
  induction p generalizing v s with
  | push k f p ih =>
    simp only [TM2.stepAux,depth]
    refine (ih _ _).trans ?_
    by_cases h : i = k
    · subst i
      simp <;> omega
    · simp [Function.update_of_ne h] <;> omega
  | pop k f p ih =>
    simp only [TM2.stepAux,depth]
    refine (ih _ _).trans ?_
    by_cases h : i = k
    · subst i
      simp <;> omega
    · simp [Function.update_of_ne h]
  | peek k f p ih => exact ih _ _
  | load f p ih => exact ih _ _
  | branch f p q hp hq =>
    cases h : f v
    · simpa only [TM2.stepAux,h,cond_false,depth] using
        (hq v s).trans (Nat.add_le_add_left (le_max_right (depth p) (depth q)) _)
    · simpa only [TM2.stepAux,h,cond_true,depth] using
        (hp v s).trans (Nat.add_le_add_left (le_max_left (depth p) (depth q)) _)
  | goto => simp [TM2.stepAux,depth]
  | halt => simp [TM2.stepAux,depth]

def outputGrowth (P : Turing.TM2ComputableAux Bool Bool) : ℕ :=
  ∑ l, depth (P.tm.m l)

theorem length_of_output (P : Turing.TM2ComputableAux Bool Bool) {q w : List Bool} {N : ℕ}
    (h : OutputsWithin P q w N) : w.length ≤ q.length + N * outputGrowth P := by
  classical
  obtain ⟨h⟩ := h
  let c₀ := initList P.tm (q.map P.inputAlphabet.symm)
  have atStep (j : ℕ) (c : P.tm.Cfg)
      (hr : (flip Option.bind P.tm.step)^[j] (some c₀) = some c) (i : P.tm.K) :
      (c.stk i).length ≤ q.length + j * outputGrowth P := by
    induction j generalizing c with
    | zero =>
      change some c₀ = some c at hr
      cases hr
      change ((initList P.tm (q.map P.inputAlphabet.symm)).stk i).length ≤ _
      rw [init_stk]
      by_cases hi : i = P.tm.k₀
      · subst i; simp
      · simp [Function.update_of_ne hi]
    | succ j ih =>
      rw [Function.iterate_succ_apply'] at hr
      cases hp : (flip Option.bind P.tm.step)^[j] (some c₀) with
      | none => rw [hp] at hr; contradiction
      | some b =>
        rw [hp] at hr
        change P.tm.step b = some c at hr
        rcases b with ⟨l,v,s⟩
        cases l with
        | none => contradiction
        | some l =>
          change some (TM2.stepAux (P.tm.m l) v s) = some c at hr
          cases hr
          have hdep : depth (P.tm.m l) ≤ outputGrowth P := Finset.single_le_sum
            (f := fun l => depth (P.tm.m l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
          have hprev := ih _ hp
          have ht := stackBound (P.tm.m l) v s i
          change (s i).length ≤ _ at hprev
          rw [Nat.succ_mul]
          omega
  have hout := atStep h.steps (haltList P.tm (w.map P.outputAlphabet.symm))
    h.evals_in_steps P.tm.k₁
  rw [halt_stk] at hout
  simp only [Function.update_self,List.length_map] at hout
  exact hout.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.steps_le_m) _)

end
end BinaryTM2

end BinaryMachineOutputGrowth

section BinaryTapeSubroutine

-- BinaryTapeSubroutine
namespace BinaryTM2
open MetricMSO.Archive OAI.ExactQuantumFactoring.BitStackProgram HMBinPacking

private abbrev Word := List Bool
private abbrev TapeMachine := Turing.TM2ComputableAux Bool Bool
private abbrev wordE := (id : Word → Word)
private abbrev pairE := prodCode wordE wordE

private theorem pair_flat (x y : Word) : pairBits x y = x.flatMap (fun b => [true,b]) ++ false::y := by
  simp [pairBits,quoteBits,List.append_assoc]

private def callFrame (z : Word × Word) := false :: pairBits z.1 (true::z.2)
private def answerFrame (z : Word) := true::z

private noncomputable def controller :
    Procedure (caseCode pairE (fun z : Word => true::z)) wordE (Sum.elim callFrame answerFrame) := by
  let x := Procedure.first wordE wordE
  let s := Procedure.second wordE wordE
  let keep : Procedure pairE wordE (fun z => true::z.2) := ((Procedure.prepend wordE [true]).comp s).result (fun _ => rfl)
  let packed := ((Procedure.identity wordE).precompose pairE).comp (x.pair keep)
  let ask : Procedure pairE wordE callFrame := ((Procedure.prepend wordE [false]).comp packed).result (fun _ => rfl)
  let drop : Procedure (fun w : Word => true::w) wordE id :=
    (Procedure.tail.precompose (fun w : Word => true::w)).congrFun (fun _ => rfl)
  let finish : Procedure (fun z : Word => true::z) wordE answerFrame := ((Procedure.prepend wordE [true]).comp drop).result (fun _ => rfl)
  exact caseProcedure ask finish

/-- A binary subroutine can transform the first framed argument while the caller
retains arbitrary data. Bounds charge for copying the query, saved context and answer. -/
theorem run_with_context (S : TapeMachine) :
    ∃ (M : TapeMachine) (P : Polynomial ℕ), ∀ q s a : Word, ∀ t,
      OutputsWithin S q a t →
      OutputsWithin M (pairBits q s) (pairBits s a) (P.eval (q.length+s.length+a.length+t+1)) := by
  let C := controller
  obtain ⟨H,hH⟩ := BinaryTM2.run_bitstack_procedure C
  obtain ⟨M,c,hm⟩ := BinaryTM2.run_dialogue_with_partial_subroutine H S
  let X := (Polynomial.X : Polynomial ℕ)
  let T := C.bound.comp (3*X+4)+1
  let P : Polynomial ℕ := Polynomial.C c * (2*(T+3*X+4*X+12)+2)*(2*X+1)
  refine ⟨M,P,?_⟩
  intro q s a t ha
  let N := q.length+s.length+a.length+t+1
  let step (i : ℕ) := if i=0 then false::pairBits q s else pairBits (true::s) a
  have qn : q.length ≤ N := by dsimp [N]; omega
  have sn : (true::s).length ≤ N := by simp [N]; omega
  have an : a.length ≤ N := by dsimp [N]; omega
  have before := hH (Sum.inl (q,s))
  have after := hH (Sum.inr (pairBits s a))
  have run₁ : OutputsWithin H (false::pairBits q s) (false::pairBits q (true::s)) (T.eval N) := by
    obtain ⟨r⟩ := before
    refine ⟨⟨⟨r.steps,r.evals_in_steps⟩,r.steps_le_m.trans ?_⟩⟩
    change C.bound.eval (false::pairBits q s).length+1 ≤ _
    have h : (false::pairBits q s).length ≤ 3*N+4 := by simp [pairBits_length,N]; omega
    simpa [T,X] using Nat.add_le_add_right (Procedure.eval_nat_mono C.bound h) 1
  have run₂ : OutputsWithin H (pairBits (true::s) a) (true::pairBits s a) (T.eval N) := by
    obtain ⟨r⟩ := after
    refine ⟨⟨⟨r.steps,r.evals_in_steps⟩,r.steps_le_m.trans ?_⟩⟩
    change C.bound.eval (true::true::pairBits s a).length+1 ≤ _
    have h : (true::true::pairBits s a).length ≤ 3*N+4 := by simp [pairBits_length,N]; omega
    simpa [T,X] using Nat.add_le_add_right (Procedure.eval_nat_mono C.bound h) 1
  let O := fun _ : Word => a
  obtain ⟨r⟩ := hm O (pairBits q s) (pairBits s a) 1 (T.eval N) N N t step (fun _ => q)
    (fun _ => true::s) rfl (by
      intro i hi
      have hi0 : i=0 := by omega
      subst i
      refine ⟨?_,qn,sn,an,ha,?_⟩
      · simpa only [step,if_pos rfl,←pair_flat] using run₁
      · simp [step,O,←pair_flat] <;> rfl) run₂
  refine ⟨⟨⟨r.steps,r.evals_in_steps⟩,r.steps_le_m.trans ?_⟩⟩
  change c*((1+1)*(T.eval N+3*N+4*N+12)+2)*(t+N+1) ≤ P.eval N
  simp only [P,X,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one]
  gcongr <;> dsimp [N] <;> omega

end BinaryTM2

end BinaryTapeSubroutine

section BinaryPrimitiveMachines

-- BinaryPrimitiveMachines
namespace BinaryTM2.Parameter
open OAI.ExactQuantumFactoring.BitStackProgram HMBinPacking
abbrev Machine := Turing.TM2ComputableAux Bool Bool
abbrev Word := List Bool

/-- A tape representation with primitive-recursive encoded length. -/
structure Format (A : Type) [Primcodable A] where
  encode : A → Word
  size : Primrec (fun x => (encode x).length)

variable {A B C D : Type} [Primcodable A] [Primcodable B] [Primcodable C] [Primcodable D]

def unary : Format ℕ where
  encode := unaryCode
  size := Primrec.id.of_eq (by intro n; simp [unaryCode])

def Format.prod (a : Format A) (b : Format B) : Format (A × B) where
  encode := prodCode a.encode b.encode
  size := by
    have h := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (a.size.comp Primrec.fst)) (b.size.comp Primrec.snd)) (Primrec.const 1)
    exact h.of_eq (fun x => by simp [prodCode,pairBits_length])

theorem polyPrim (P : Polynomial ℕ) : Primrec (fun i : ℕ => P.eval i) := by
  induction P using Polynomial.recOnHorner with
  | M0 => simpa using Primrec.const (α:=ℕ) 0
  | MC p a _ _ ih => simpa only [Polynomial.eval_add,Polynomial.eval_C] using Primrec.nat_add.comp ih (Primrec.const a)
  | MX p _ ih => simpa only [Polynomial.eval_mul,Polynomial.eval_X,id_eq] using Primrec.nat_mul.comp ih Primrec.id

/-- A genuine binary machine with a primitive-recursive running-time majorant on data.
This is used for parameter-only computations, so the majorant may grow arbitrarily fast
within the primitive-recursive functions. -/
def Realizes (a : Format A) (b : Format B) (f : A → B) : Prop :=
  Primrec f ∧ ∃ (M : Machine) (time : A → ℕ), Primrec time ∧
    ∀ x, OutputsWithin M (a.encode x) (b.encode (f x)) (time x)

namespace Realizes
variable {a : Format A} {b : Format B} {c : Format C} {d : Format D}
variable {f : A → B} {g : B → C}

theorem ofProcedure (P : Procedure a.encode b.encode f) (hf : Primrec f) : Realizes a b f := by
  obtain ⟨M,hm⟩ := run_bitstack_procedure P
  exact ⟨hf,M,_,Primrec.nat_add.comp ((polyPrim P.bound).comp a.size) (Primrec.const 1),hm⟩

theorem comp (hg : Realizes b c g) (hf : Realizes a b f) : Realizes a c (g ∘ f) := by
  obtain ⟨cf,M,t,ht,hm⟩ := hf
  obtain ⟨cg,N,u,hu,hn⟩ := hg
  obtain ⟨W,hw⟩ := compose_outputs_within M N
  refine ⟨cg.comp cf,W,_,Primrec.nat_add.comp (Primrec.nat_add.comp ht (hu.comp cf))
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp (b.size.comp cf) (Primrec.const 1))),?_⟩
  exact fun x => hw _ _ _ _ _ (hm x) (hn (f x))

theorem congrFun {f' : A → B} (h : Realizes a b f) (eq : ∀ x, f x=f' x) : Realizes a b f' :=
  (funext eq) ▸ h

theorem framed (hf : Realizes a b f) (s : Format C) :
    Realizes (a.prod s) (s.prod b) (fun x => (x.2,f x.1)) := by
  obtain ⟨cf,M,t,ht,hm⟩ := hf
  obtain ⟨W,P,hw⟩ := run_with_context M
  let total (x : A × C) := (a.encode x.1).length+(s.encode x.2).length+(b.encode (f x.1)).length+t x.1+1
  refine ⟨Primrec.snd.pair (cf.comp Primrec.fst),W,(fun x => P.eval (total x)),(polyPrim P).comp (g:=total) ?_,?_⟩
  · exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
      (a.size.comp Primrec.fst) (s.size.comp Primrec.snd)) (b.size.comp (cf.comp Primrec.fst)))
      (ht.comp Primrec.fst)) (Primrec.const 1)
  · exact fun x => hw _ _ _ _ (hm x.1)

theorem pair {h : A → C} (hf : Realizes a b f) (hh : Realizes a c h) :
    Realizes a (b.prod c) (fun x => (f x,h x)) := by
  have copy : Realizes a (a.prod a) (fun x => (x,x)) :=
    ofProcedure ((Procedure.identity a.encode).pair (Procedure.identity a.encode)) (Primrec.id.pair Primrec.id)
  exact ((hh.framed b).comp ((hf.framed a).comp copy)).congrFun (fun _ => rfl)

end Realizes
end BinaryTM2.Parameter

end BinaryPrimitiveMachines

section BinaryPrimitiveRecursion

-- BinaryPrimitiveRecursion
namespace BinaryTM2.Parameter.Recursion
open OAI.ExactQuantumFactoring.BitStackProgram HMBinPacking MetricMSO.Archive
private abbrev Ctx := ℕ × ℕ × ℕ
private abbrev St := Ctx × ℕ
private abbrev ctxF := unary.prod (unary.prod unary)
private abbrev regF := ctxF.prod unary
namespace FileLocalBinaryPrimitiveRecursionbits
abbrev bits := (id : Word → Word)
end FileLocalBinaryPrimitiveRecursionbits
open FileLocalBinaryPrimitiveRecursionbits (bits)

private def request (s : St) := Nat.pair s.1.1 (Nat.pair s.1.2.2 s.2)
private def nextCtx (s : St) : Ctx := (s.1.1,s.1.2.1,s.1.2.2+1)
private def drive (s : St) : Word :=
  if s.1.2.2 < s.1.2.1 then false :: pairBits (unaryCode (request s)) (true::ctxF.encode (nextCtx s))
  else true::unaryCode s.2

private noncomputable def driveP : Procedure regF.encode bits drive := by
  let ctx := Procedure.first ctxF.encode unaryCode
  let val := Procedure.second ctxF.encode unaryCode
  let z := (Procedure.first unaryCode (unary.prod unary).encode).comp ctx
  let rest := (Procedure.second unaryCode (unary.prod unary).encode).comp ctx
  let n := (Procedure.first unaryCode unaryCode).comp rest
  let i := (Procedure.second unaryCode unaryCode).comp rest
  let query := Procedure.pairNatUnary.comp (z.pair (Procedure.pairNatUnary.comp (i.pair val)))
  let newCx := z.pair (n.pair (Procedure.unarySuccessor.comp i))
  let keep := (Procedure.prepend ctxF.encode [true]).comp newCx
  let queryBits := ((Procedure.identity bits).precompose unaryCode).comp query
  let saved : Procedure regF.encode bits (fun s => true::ctxF.encode (nextCtx s)) := keep.result (fun _ => rfl)
  let pair := ((Procedure.identity bits).precompose (prodCode bits bits)).comp (queryBits.pair saved)
  let ask : Procedure regF.encode bits (fun s => false::pairBits (unaryCode (request s)) (true::ctxF.encode (nextCtx s))) :=
    ((Procedure.prepend bits [false]).comp pair).result (fun _ => rfl)
  let doneP : Procedure regF.encode bits (fun s => true::unaryCode s.2) :=
    ((Procedure.prepend unaryCode [true]).comp val).result (fun _ => rfl)
  exact (Procedure.conditional (Procedure.unaryLt.comp (i.pair n)) ask doneP).congrFun
    (fun s => by simp [Function.comp_def,drive])

private abbrev markedE := caseCode regF.encode (fun s : St => true::regF.encode s)

private noncomputable def controller : Procedure markedE bits (Sum.elim drive drive) :=
  caseProcedure driveP (driveP.comp (Procedure.unprefix regF.encode true))

private def val (f g : ℕ → ℕ) (z : ℕ) : ℕ → ℕ :=
  Nat.rec (f z) (fun i a => g (Nat.pair z (Nat.pair i a)))

private theorem val_prim {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec₂ (val f g) :=
  Primrec₂.unpaired'.1 (Nat.Primrec.prec (Primrec.nat_iff.mp hf) (Primrec.nat_iff.mp hg))

private def maximum (f : ℕ → ℕ → ℕ) (z : ℕ) : ℕ → ℕ :=
  Nat.rec (f z 0) (fun i a => max a (f z (i+1)))

private theorem maximum_prim {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) : Primrec₂ (maximum f) := by
  unfold maximum
  apply Primrec.nat_rec (g:=fun z x => max x.2 (f z (x.1+1))) (hf.comp Primrec.id (Primrec.const 0))
  exact (Primrec.nat_max.comp (Primrec.snd.comp Primrec.snd)
    (hf.comp Primrec.fst (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)))).to₂

private theorem below (f : ℕ → ℕ → ℕ) (z : ℕ) {i n : ℕ} (hi : i ≤ n) : f z i ≤ maximum f z n := by
  induction n with
  | zero =>
    have h0 : i=0 := by omega
    subst i; rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl|h
    · exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

private def inputF (f : ℕ → ℕ) (hf : Primrec f) : Format (ℕ × ℕ) where
  encode x := regF.encode ((x.1,x.2,0),f x.1)
  size := regF.size.comp ((Primrec.fst.pair (Primrec.snd.pair (Primrec.const 0))).pair (hf.comp Primrec.fst))

private theorem initial {f : ℕ → ℕ} (hf : Realizes unary unary f) :
    Realizes (unary.prod unary) (inputF f hf.1) id := by
  let z := Procedure.first unaryCode unaryCode
  let n := Procedure.second unaryCode unaryCode
  have ctx : Realizes (unary.prod unary) ctxF (fun x => (x.1,x.2,0)) :=
    Realizes.ofProcedure (z.pair (n.pair (Procedure.constant (unary.prod unary).encode unaryCode 0)))
      (Primrec.fst.pair (Primrec.snd.pair (Primrec.const 0)))
  have start := ctx.pair (hf.comp (Realizes.ofProcedure (a:=unary.prod unary) (b:=unary) z Primrec.fst))
  obtain ⟨_,M,t,ht,hm⟩ := start
  exact ⟨Primrec.id,M,t,ht,hm⟩

private theorem widen {M : Machine} {x y : Word} {t u : ℕ} (h : OutputsWithin M x y t) (le : t≤u) :
    OutputsWithin M x y u := by
  obtain ⟨r⟩ := h
  exact ⟨⟨⟨r.steps,r.evals_in_steps⟩,r.steps_le_m.trans le⟩⟩

/-- Primitive recursion calls the body machine once per index. The saved tape
contains only the parameter, the limit and the next index. -/
theorem realizeRec {f g : ℕ → ℕ} (hf : Realizes unary unary f) (hg : Realizes unary unary g) :
    Realizes (unary.prod unary) unary (fun x => val f g x.1 x.2) := by
  obtain ⟨cg,S,t,ct,hs⟩ := hg
  have cv := val_prim hf.1 cg
  let q (z i : ℕ) := Nat.pair z (Nat.pair i (val f g z i))
  have cq : Primrec₂ q := (Primrec₂.natPair.comp Primrec.fst (Primrec₂.natPair.comp Primrec.snd cv)).to₂
  let charge (z i : ℕ) := val f g z i + q z i + t (q z i)
  have cc : Primrec₂ charge := (Primrec.nat_add.comp (Primrec.nat_add.comp cv cq) (ct.comp cq)).to₂
  let cap (z n : ℕ) := z+n+maximum charge z n+1
  have cb : Primrec₂ cap := (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)
    (maximum_prim cc)) (Primrec.const 1)).to₂
  obtain ⟨C,hC⟩ := run_bitstack_procedure controller
  obtain ⟨M,c,hm⟩ := run_dialogue_with_partial_subroutine C S
  let X := (Polynomial.X : Polynomial ℕ)
  let L := 20*X+20
  let T := controller.bound.comp L+1
  let P : Polynomial ℕ := Polynomial.C c*((X+1)*(T+3*X+4*L+12)+2)*(X+X+1)
  have run : Realizes (inputF f hf.1) unary (fun x => val f g x.1 x.2) := by
    refine ⟨cv,M,(fun x => P.eval (cap x.1 x.2)),(polyPrim P).comp cb,?_⟩
    rintro ⟨z,n⟩
    let B := cap z n
    let state (i : ℕ) : St := ((z,n,i),val f g z i)
    let inp := regF.encode (state 0)
    let sigma (i : ℕ) := if i=0 then false::regF.encode (state i) else true::true::regF.encode (state i)
    let query (i : ℕ) := unaryCode (q z i)
    let saved (i : ℕ) := true::ctxF.encode (nextCtx (state i))
    let oracle (w : Word) := unaryCode (g w.length)
    have bz : z≤B := by dsimp [B,cap]; omega
    have bn : n≤B := by dsimp [B,cap]; omega
    have bounds (i : ℕ) (hi : i≤n) : val f g z i ≤ B ∧ q z i ≤ B ∧ t (q z i) ≤ B := by
      have h := below charge z hi
      change val f g z i + q z i + t (q z i) ≤ maximum charge z n at h
      dsimp [B,cap]; omega
    have ctrl (i : ℕ) (hi : i≤n) : OutputsWithin C (sigma i) (drive (state i)) (T.eval B) := by
      let mark : St ⊕ St := if i=0 then .inl (state i) else .inr (state i)
      have hv := (bounds i hi).1
      have eq : markedE mark = sigma i := by by_cases h : i=0 <;> simp [mark,sigma,h,caseCode]
      have eqV : Sum.elim drive drive mark = drive (state i) := by by_cases h : i=0 <;> simp [mark,h]
      have capI : (markedE mark).length ≤ L.eval B := by
        rw [eq]; simp only [sigma,L,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
        split <;> simp [state,Format.prod,unary,prodCode,pairBits_length,unaryCode] <;> omega
      have h := widen (hC mark) (Nat.add_le_add_right (Procedure.eval_nat_mono controller.bound capI) 1)
      rw [eq,eqV] at h
      simpa only [bits,id_eq,T,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_one] using h
    have mid (i : ℕ) (hi : i<n) : OutputsWithin C (sigma i) (false::pairBits (query i) (saved i)) (T.eval B) := by
      simpa [drive,state,hi,request,query,q,saved,nextCtx] using ctrl i hi.le
    have stop : OutputsWithin C (sigma n) (true::unaryCode (val f g z n)) (T.eval B) := by
      simpa [drive,state] using ctrl n le_rfl
    have quoted (x y : Word) : pairBits x y=x.flatMap (fun b => [true,b]) ++ false::y := by
      simp [pairBits,quoteBits,List.append_assoc]
    obtain ⟨r⟩ := hm oracle inp (unaryCode (val f g z n)) n (T.eval B) B (L.eval B) B sigma query saved rfl
      (by
        intro i hi
        have qlen : (query i).length = q z i := by simp [query,unaryCode]
        have ans : oracle (query i) = unaryCode (val f g z (i+1)) := by simp [oracle,qlen,val,q]
        have b := bounds i hi.le
        have ba := (bounds (i+1) hi).1
        refine ⟨by simpa only [←quoted] using mid i hi,qlen ▸ b.2.1,?_,?_,?_,?_⟩
        · simp [saved,nextCtx,state,Format.prod,unary,prodCode,pairBits_length,unaryCode,L,X]; omega
        · rw [ans]; simp [unaryCode,L,X]; omega
        · change OutputsWithin S (unaryCode (q z i)) (unaryCode (g (query i).length)) B
          rw [qlen]; exact widen (hs _) b.2.2
        · change sigma (i+1) = (saved i).flatMap (fun b => [true,b]) ++ false::oracle (query i)
          rw [←quoted,ans]
          simp [sigma,saved,nextCtx,state,pairBits,regF,Format.prod] <;> rfl
      ) stop
    refine ⟨⟨⟨r.steps,r.evals_in_steps⟩,r.steps_le_m.trans ?_⟩⟩
    change c*((n+1)*(T.eval B+3*B+4*L.eval B+12)+2)*(B+B+1) ≤ P.eval B
    simp only [P,X,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one]
    gcongr
  exact run.comp (initial hf)

end BinaryTM2.Parameter.Recursion

end BinaryPrimitiveRecursion

section BinaryPrimitivePrecomputation

-- BinaryPrimitivePrecomputation
namespace BinaryTM2.Parameter
open OAI.ExactQuantumFactoring.BitStackProgram HMBinPacking

/-- Every primitive-recursive numerical parameter computation can actually be run on a
binary stack Turing machine. Both writing the unary answer and running the recursion are
charged to a primitive-recursive majorant. -/
theorem realize_primitive {f : ℕ → ℕ} (h : Primrec f) : Realizes unary unary f := by
  have unpair : Realizes unary (unary.prod unary) Nat.unpair := Realizes.ofProcedure
    Procedure.unpairNatUnary Primrec.unpair
  have left : Realizes (unary.prod unary) unary Prod.fst := Realizes.ofProcedure
    (Procedure.first unaryCode unaryCode) Primrec.fst
  have right : Realizes (unary.prod unary) unary Prod.snd := Realizes.ofProcedure
    (Procedure.second unaryCode unaryCode) Primrec.snd
  have pair : Realizes (unary.prod unary) unary (fun z => Nat.pair z.1 z.2) :=
    Realizes.ofProcedure Procedure.pairNatUnary Primrec₂.natPair
  replace h : Nat.Primrec f := Primrec.nat_iff.mp h
  induction h with
  | zero => exact Realizes.ofProcedure (Procedure.constant unaryCode unaryCode 0) (Primrec.const 0)
  | succ => exact Realizes.ofProcedure Procedure.unarySuccessor (Primrec.nat_iff.mpr Nat.Primrec.succ)
  | left => exact left.comp unpair
  | right => exact right.comp unpair
  | pair _ _ ih ij => exact pair.comp (ih.pair ij)
  | comp _ _ ih ij => exact ih.comp ij
  | prec _ _ ih ij => exact (Recursion.realizeRec ih ij).comp unpair

theorem unary_parameter_precomputation {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ (M : Machine) (T : ℕ → ℕ), Computable T ∧ ∀ n,
      OutputsWithin M (List.replicate n true) (List.replicate (f n) true) (T n) := by
  obtain ⟨_,M,T,hT,hm⟩ := realize_primitive hf
  exact ⟨M,T,hT.to_comp,hm⟩

end BinaryTM2.Parameter

end BinaryPrimitivePrecomputation

section BinaryFPTProcedures

-- BinaryFPTProcedures
namespace BinaryTM2.Parameter
open MetricMSO.Archive HMBinPacking OAI.ExactQuantumFactoring.BitStackProgram

private abbrev Tape := List Bool
namespace FileLocalBinaryFPTProceduresbits
abbrev bits := (id : Tape → Tape)
end FileLocalBinaryFPTProceduresbits
open FileLocalBinaryFPTProceduresbits (bits)
variable {X : Type} {key : X → ℕ} {raw answer extra : X → Tape}

/-- The machine receives only the raw word. The parameter is available to the time
bound, regardless of whether its value can be read from the input. -/
def Computes (key : X → ℕ) (raw answer : X → Tape) : Prop :=
  ∃ (M : Machine) (T : ℕ → ℕ → ℕ), FPTBound T ∧ ∀ x, OutputsWithin M (raw x) (answer x)
    (T (key x) (raw x).length)

theorem weak_time {M : Machine} {a b : Tape} {t u : ℕ}
    (h : OutputsWithin M a b t) (le : t ≤ u) : OutputsWithin M a b u := by
  obtain ⟨r⟩ := h
  exact ⟨⟨⟨r.steps,r.evals_in_steps⟩,r.steps_le_m.trans le⟩⟩

theorem Computes.bound (h : Computes key raw answer) :
    ∃ (M : Machine) (T : ℕ → ℕ → ℕ), FPTBound T ∧
      ∀ x, OutputsWithin M (raw x) (answer x) (T (key x) (raw x).length) ∧
        (answer x).length ≤ T (key x) (raw x).length := by
  obtain ⟨M,S,hs,run⟩ := h
  refine ⟨M,fun k n => S k n + (n+S k n*outputGrowth M),
    hs.add (FPTBound.input.add (hs.mul (FPTBound.constant _))),?_⟩
  intro x
  have len := length_of_output M (run x)
  exact ⟨weak_time (run x) (by dsimp; omega),by dsimp; omega⟩

theorem ofProcedure {Y : Type} {ex : X → Tape} {ey : Y → Tape} {f : X → Y}
    (p : Procedure ex ey f) : Computes key ex (ey ∘ f) := by
  obtain ⟨M,hm⟩ := run_bitstack_procedure p
  exact ⟨M,fun _ n => p.bound.eval n + 1,
    (FPTBound.input.poly p.bound).add (FPTBound.constant 1),hm⟩

/-- Sequential composition preserves the original parameter, even when the intermediate
word no longer determines it. Copying the intermediate output costs real transitions. -/
theorem Computes.thenRun (h : Computes key raw answer) (g : Computes key answer extra) :
    Computes key raw extra := by
  obtain ⟨M,T,hT,run⟩ := h.bound
  obtain ⟨S,U,⟨u,hu,d,ub⟩,sub⟩ := g
  obtain ⟨Z,join⟩ := BinaryTM2.compose_outputs_within M S
  have cap := (FPTBound.parameter hu).mul ((hT.add (FPTBound.constant 1)).pow d)
  refine ⟨Z,_,(hT.add cap).add ((FPTBound.constant 2).mul (hT.add (FPTBound.constant 1))),?_⟩
  intro x
  obtain ⟨hm,hl⟩ := run x
  have z := join _ _ _ _ _ hm (sub x)
  apply weak_time z
  have b := (ub (key x) (answer x).length).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right hl 1) d))
  exact Nat.add_le_add (Nat.add_le_add_left b _) (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hl 1))

theorem Computes.post {Y Z : Type} {e : Y → Tape} {s : Z → Tape} {f : X → Y} {g : Y → Z}
    (h : Computes key raw (e ∘ f)) (p : Procedure e s g) : Computes key raw (s ∘ g ∘ f) :=
  h.thenRun (ofProcedure (p.precompose f))

/-- Evaluate a binary transformation and retain a copy of its entire input. -/
theorem Computes.retain (h : Computes key raw answer) :
    Computes key raw (fun x => pairBits (raw x) (answer x)) := by
  obtain ⟨S,T,hT,run⟩ := h.bound
  obtain ⟨C,P,withCtx⟩ := run_with_context S
  let dup := (Procedure.identity bits).pair (Procedure.identity bits)
  obtain ⟨D,hD⟩ := run_bitstack_procedure dup
  obtain ⟨M,join⟩ := BinaryTM2.compose_outputs_within D C
  let U := fun k n => n+n+T k n+T k n+1
  have boundU : FPTBound U := ((((FPTBound.input.add FPTBound.input).add hT).add hT).add (FPTBound.constant 1))
  have copyBound := (FPTBound.constant 2).mul ((((FPTBound.constant 2).mul FPTBound.input).add FPTBound.input).add (FPTBound.constant 2))
  refine ⟨M,_,((((FPTBound.input.poly dup.bound).add (FPTBound.constant 1)).add (boundU.poly P)).add copyBound),?_⟩
  intro x
  obtain ⟨hm,hl⟩ := run x
  have r := withCtx _ (raw x) _ _ hm
  have both := join _ _ _ _ _ (hD (raw x)) r
  apply weak_time both
  have le : (raw x).length+(raw x).length+(answer x).length+T (key x) (raw x).length+1 ≤ U (key x) (raw x).length := by
    dsimp [U]; omega
  have cap := Procedure.eval_nat_mono P le
  change dup.bound.eval (raw x).length+1+_+2*((pairBits (raw x) (raw x)).length+1) ≤ _
  rw [pairBits_length]; dsimp only [bits,id_eq] at cap ⊢; omega

/-- A saved word can accompany an FPT computation on the same mathematical instance. -/
theorem Computes.withContext (h : Computes key raw answer) (context : X → Tape) :
    Computes key (fun x => pairBits (raw x) (context x)) (fun x => pairBits (context x) (answer x)) := by
  obtain ⟨S,T,⟨v,hv,d,ub⟩,run⟩ := h.bound
  obtain ⟨M,P,sub⟩ := run_with_context S
  let U := fun k n => v k*(n+1)^d
  have hu : FPTBound U := (FPTBound.parameter hv).mul ((FPTBound.input.add (FPTBound.constant 1)).pow d)
  refine ⟨M,_,(((((FPTBound.input.add FPTBound.input).add hu).add hu).add (FPTBound.constant 1)).poly P),?_⟩
  intro x
  obtain ⟨hm,hl⟩ := run x
  apply weak_time (sub _ (context x) _ _ hm)
  apply Procedure.eval_nat_mono
  let N := (pairBits (raw x) (context x)).length
  have hr : (raw x).length ≤ N := by dsimp [N]; rw [pairBits_length]; omega
  have hc : (context x).length ≤ N := by dsimp [N]; rw [pairBits_length]; omega
  have hT : T (key x) (raw x).length ≤ U (key x) N :=
    (ub _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hr 1) d))
  change _ ≤ N+N+U (key x) N+U (key x) N+1
  omega

theorem Computes.pair (h : Computes key raw answer) (g : Computes key raw extra) :
    Computes key raw (fun x => pairBits (answer x) (extra x)) :=
  h.retain.thenRun (g.withContext answer)

def upper (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (f 0) (fun n a => max a (f (n+1)))

theorem upper_computable {f : ℕ → ℕ} (hf : Computable f) : Computable (upper f) :=
  Computable.nat_rec Computable.id (Computable.const (f 0))
    (h:=fun (_ : ℕ) z => max z.2 (f (z.1+1)))
    ((Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂)

theorem below_upper (f : ℕ → ℕ) {i n : ℕ} (h : i ≤ n) : f i ≤ upper f n := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; exact le_rfl
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h|rfl
    · exact (ih (by omega)).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- An actual unary parameter bound may be smaller than the abstract parameter of the
theorem. Primitive recursive processing of that word is uniform. -/
theorem parameterRun {n : X → ℕ} {g b : ℕ → ℕ} (hg : Primrec g) (hb : Computable b)
    (small : ∀ x, n x ≤ b (key x)) : Computes key (unaryCode ∘ n) (unaryCode ∘ g ∘ n) := by
  obtain ⟨M,T,hT,run⟩ := unary_parameter_precomputation hg
  exact ⟨M,fun k _ => upper T (b k),FPTBound.parameter ((upper_computable hT).comp hb),
    fun x => weak_time (run (n x)) (below_upper T (small x))⟩

end BinaryTM2.Parameter

end BinaryFPTProcedures

section BinaryParameterTables

-- BinaryParameterTables
namespace BinaryTM2.Parameter
open OAI.ExactQuantumFactoring.BitStackProgram
namespace FileLocalBinaryParameterTablesbits
abbrev bits := (id : List Bool → List Bool)
end FileLocalBinaryParameterTablesbits
open FileLocalBinaryParameterTablesbits (bits)

theorem bit_primrec : Primrec₂ Nat.bit := by
  exact (Primrec.cond (Primrec.fst : Primrec (Prod.fst : Bool × ℕ → Bool))
    (Primrec.nat_double_succ.comp Primrec.snd) (Primrec.nat_double.comp Primrec.snd)).to₂.of_eq
      (fun b n => by cases b <;> simp [Nat.bit_val])

theorem sealed_primrec : Primrec BinaryDelimitedList.sealed :=
  Primrec.list_foldr Primrec.id (Primrec.const 1)
    (h:=fun (_ : List Bool) pair => Nat.bit pair.1 pair.2) ((bit_primrec.comp Primrec.fst Primrec.snd).comp₂ Primrec₂.right)

theorem quote_primrec : Primrec quoteBits := by
  have singleton : Primrec (fun b : Bool => [true,b]) := Primrec.list_cons.comp (Primrec.const true)
    (Primrec.list_cons.comp Primrec.id (Primrec.const []))
  exact Primrec.list_append.comp (Primrec.list_flatMap Primrec.id (singleton.comp₂ Primrec₂.right)) (Primrec.const [false])

theorem pair_primrec : Primrec₂ pairBits := (Primrec.list_append.comp (quote_primrec.comp Primrec.fst) Primrec.snd).to₂

theorem fields_primrec {A : Type} [Primcodable A] {e : A → List Bool} (he : Primrec e) :
    Primrec (BinaryDelimitedList.encode e) := by
  let step := fun (x : A × List Bool) => true::pairBits (e x.1) x.2
  have ps : Primrec step := Primrec.list_cons.comp (Primrec.const true) (pair_primrec.comp (he.comp Primrec.fst) Primrec.snd)
  have P := Primrec.list_foldr (Primrec.id : Primrec (id : List A → List A)) (Primrec.const [false])
    (h:=fun (_ : List A) z => step z) (ps.comp₂ Primrec₂.right)
  apply P.of_eq
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change step (x,xs.foldr (fun b s => step (b,s)) [false]) = _
    change xs.foldr (fun b s => step (b,s)) [false] = _ at ih
    rw [ih]; rfl

/-- All locally indexed parameter-only answers through b, in a physically framed array. -/
def dictionary (h : ℕ → List Bool) (b : ℕ) := (List.range (b+1)).map h

def tablePadding (h : ℕ → List Bool) (b : ℕ) := BinaryDelimitedList.sealed (BinaryDelimitedList.encode bits (dictionary h b))

theorem table_padding_primrec {h : ℕ → List Bool} (ph : Primrec h) : Primrec (tablePadding h) :=
  sealed_primrec.comp ((fields_primrec Primrec.id).comp (Primrec.list_map
    (Primrec.list_range.comp Primrec.succ) (ph.comp₂ Primrec₂.right)))

/-- Recover the dictionary from its unary precomputation output on the real tape.
The high sentinel distinguishes arbitrary terminal zero bits in the serialized table. -/
noncomputable def readPadding (h : ℕ → List Bool) :
    Procedure (fun b => unaryCode (tablePadding h b)) (BinaryDelimitedList.encode bits) (dictionary h) := by
  let raw := fun b => unaryCode (tablePadding h b)
  let n := Procedure.unaryToBits.precompose (tablePadding h)
  let all := ((Procedure.identity bits).precompose Nat.bits).comp n
  let len := Procedure.unaryToBits.comp (Procedure.length.comp all)
  let first := Procedure.binarySub.comp (len.pair (Procedure.constant raw Nat.bits 1))
  let part := (Procedure.first bits bits).comp (MetricMSO.Compiled.Header.takeDrop.comp (first.pair all))
  exact part.result (fun b => by
    change ((tablePadding h b).bits.take ((tablePadding h b).bits.length-1)) = _
    simp [tablePadding,BinaryDelimitedList.sealed_bits])

theorem dictionary_get {h : ℕ → List Bool} {b j : ℕ} (hj : j≤b) :
    ((dictionary h b)[j]?).getD [] = h j := by
  simp [dictionary,List.getElem?_eq_getElem (show j<(List.range (b+1)).length by simpa using Nat.lt_succ_of_le hj)]

end BinaryTM2.Parameter

end BinaryParameterTables

section BinaryPrimitiveFunctions

-- BinaryPrimitiveFunctions
namespace BinaryTM2.Parameter.PR
variable {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]

attribute [fun_prop] Primrec
attribute [fun_prop] Primrec.id Primrec.const Primrec.fst Primrec.snd Primrec.list_length Primrec.list_range
  Primrec.list_reverse Primrec.nat_bodd Primrec.nat_div2 Primrec.succ Primrec.unpair Primrec.encode Primrec.decode

@[fun_prop] theorem compose {f : B → C} {g : A → B} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f (g x)) := hf.comp hg

@[fun_prop] theorem pair {f : A → B} {g : A → C} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => (f x,g x)) := hf.pair hg

@[fun_prop] theorem add {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x+g x) := Primrec.nat_add.comp hf hg
@[fun_prop] theorem sub {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x-g x) := Primrec.nat_sub.comp hf hg
@[fun_prop] theorem mul {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x*g x) := Primrec.nat_mul.comp hf hg
@[fun_prop] theorem div {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x/g x) := Primrec.nat_div.comp hf hg
@[fun_prop] theorem mod {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x%g x) := Primrec.nat_mod.comp hf hg
@[fun_prop] theorem pow {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x^g x) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp hf hg
@[fun_prop] theorem min {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => Min.min (f x) (g x)) := Primrec.nat_min.comp hf hg
@[fun_prop] theorem pairNat {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => Nat.pair (f x) (g x)) := Primrec₂.natPair.comp hf hg
@[fun_prop] theorem neg {f : A → Bool} (hf : Primrec f) : Primrec (fun x => !(f x)) :=
  (Primrec.dom_bool Bool.not).comp hf
@[fun_prop] theorem andB {f g : A → Bool} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x && g x) := (Primrec.dom_bool₂ (· && ·)).comp hf hg
@[fun_prop] theorem orB {f g : A → Bool} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x || g x) := (Primrec.dom_bool₂ (· || ·)).comp hf hg
@[fun_prop] theorem boolean {f : A → Bool} (hf : Primrec f) : Primrec (fun x => (f x).toNat) :=
  (Primrec.dom_bool Bool.toNat).comp hf
@[fun_prop] theorem eqB [DecidableEq B] {f g : A → B} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => decide (f x=g x)) := Primrec.beq.comp hf hg
@[fun_prop] theorem ltB {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => decide (f x<g x)) := Primrec.nat_lt.decide.comp hf hg
@[fun_prop] theorem cond {c : A → Bool} {f g : A → B} (hc : Primrec c) (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => if c x then f x else g x) :=
  (Primrec.cond hc hf hg).of_eq (fun x => by cases e : c x <;> simp [e])
@[fun_prop] theorem cons {f : A → B} {g : A → List B} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x::g x) := Primrec.list_cons.comp hf hg
@[fun_prop] theorem append {f g : A → List B} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x++g x) := Primrec.list_append.comp hf hg
@[fun_prop] theorem map {f : A → List B} {g : A × B → C} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a).map (fun b => g (a,b))) := Primrec.list_map hf hg.to₂
@[fun_prop] theorem flatMap {f : A → List B} {g : A × B → List C} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a).flatMap (fun b => g (a,b))) := Primrec.list_flatMap hf hg.to₂
@[fun_prop] theorem get {f : A → List B} {g : A → ℕ} {a : A → B} (hf : Primrec f) (hg : Primrec g) (ha : Primrec a) :
    Primrec (fun x => ((f x)[g x]?).getD (a x)) :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp hf hg) ha
@[fun_prop] theorem idx {f : A → B} {g : A → List B} [DecidableEq B] (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => (g x).idxOf (f x)) := Primrec.list_idxOf.comp hf hg

end BinaryTM2.Parameter.PR

end BinaryPrimitiveFunctions

section BinaryPrimitiveLists

-- BinaryPrimitiveLists
namespace BinaryTM2.Parameter.PR
variable {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]

@[fun_prop] theorem getD {f : A → Option B} {d : A → B} (hf : Primrec f) (hd : Primrec d) :
    Primrec (fun x => (f x).getD (d x)) := Primrec.option_getD.comp hf hd
@[fun_prop] theorem getElem {f : A → List B} {i : A → ℕ} (hf : Primrec f) (hi : Primrec i) :
    Primrec (fun x => (f x)[i x]?) := Primrec.list_getElem?.comp hf hi
@[fun_prop] theorem someP {f : A → B} (hf : Primrec f) : Primrec (fun x => some (f x)) := Primrec.option_some.comp hf
@[fun_prop] theorem filter {f : A → List B} {g : A × B → Bool} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a).filter (fun b => g (a,b))) := by
  have h := Primrec.listFilterMap hf (g:=fun a b => if g (a,b) then some b else none)
    ((PR.cond (c:=g) hg (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂)
  exact h.of_eq (fun a => by induction f a with | nil => rfl | cons b l ih => cases e : g (a,b) <;> simp [e,ih])

@[fun_prop] theorem member [DecidableEq B] {f : A → B} {l : A → List B} (hf : Primrec f) (hl : Primrec l) :
    Primrec (fun a => decide (f a ∈ l a)) :=
  (ltB (idx hf hl) (Primrec.list_length.comp hl)).of_eq (fun a => by
    apply Bool.eq_iff_iff.mpr; simp [List.idxOf_lt_length_iff])

@[fun_prop] theorem any {f : A → List B} {p : A × B → Bool} (hf : Primrec f) (hp : Primrec p) :
    Primrec (fun a => (f a).any (fun b => p (a,b))) := by
  have h := Primrec.list_foldr hf (Primrec.const false)
    (h:=fun a z => p (a,z.1) || z.2)
    ((orB (hp.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd)).to₂)
  exact h.of_eq (fun a => by induction f a with | nil => rfl | cons b l ih => simp [ih,List.any_cons])

@[fun_prop] theorem sublists : Primrec (@List.sublists B) := by
  have h := Primrec.list_foldr (Primrec.id : Primrec (id : List B → _)) (Primrec.const ([[]] : List (List B)))
    (h:=fun (_ : List B) z => z.2.flatMap fun l => [l,z.1::l])
    (by change Primrec (fun x : List B × (B × List (List B)) => x.2.2.flatMap (fun l => [l,x.2.1::l]))
        apply Primrec.list_flatMap
        · fun_prop
        · change Primrec (fun z : (List B × (B × List (List B))) × List B => [z.2,z.1.2.1::z.2])
          fun_prop)
  apply h.of_eq
  intro l; induction l with
  | nil => rfl
  | cons x l ih =>
    change (l.foldr (fun x xs => xs.flatMap (fun t => [t,x::t])) [[]]).flatMap _ = _
    change (l.foldr (fun x xs => xs.flatMap (fun t => [t,x::t])) [[]]) = _ at ih
    rw [ih,List.sublists_cons]; rfl

@[fun_prop] theorem natIdx {f : A → ℕ} {g : A → List ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (g a).idxOf (f a)) :=
  (Primrec.list_idxOf.comp hf hg).of_eq (fun a => by
    induction g a with
    | nil => rfl
    | cons x xs ih => by_cases e : x=f a <;> simp [e,List.idxOf_cons_ne,ih])

end BinaryTM2.Parameter.PR

end BinaryPrimitiveLists

section BinaryPrimitiveCombinators

-- BinaryPrimitiveCombinators
namespace BinaryTM2.Parameter.PR
variable {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]

@[fun_prop] theorem mapCtx {l : A → List B} {f : A → B → C} (hl : Primrec l)
    (hf : Primrec (fun p : A × B => f p.1 p.2)) : Primrec (fun a => (l a).map (f a)) :=
  Primrec.list_map hl hf.to₂

@[fun_prop] theorem flatCtx {l : A → List B} {f : A → B → List C} (hl : Primrec l)
    (hf : Primrec (fun p : A × B => f p.1 p.2)) : Primrec (fun a => (l a).flatMap (f a)) :=
  Primrec.list_flatMap hl hf.to₂

@[fun_prop] theorem filterCtx {l : A → List B} {f : A → B → Bool} (hl : Primrec l)
    (hf : Primrec (fun p : A × B => f p.1 p.2)) : Primrec (fun a => (l a).filter (f a)) :=
  filter (g:=fun p => f p.1 p.2) hl hf

@[fun_prop] theorem anyCtx {l : A → List B} {f : A → B → Bool} (hl : Primrec l)
    (hf : Primrec (fun p : A × B => f p.1 p.2)) : Primrec (fun a => (l a).any (f a)) :=
  any (p:=fun p => f p.1 p.2) hl hf

@[fun_prop] theorem foldrCtx {l : A → List B} {init : A → C} {f : A → B → C → C}
    (hl : Primrec l) (hi : Primrec init) (hf : Primrec (fun p : A × B × C => f p.1 p.2.1 p.2.2)) :
    Primrec (fun a => (l a).foldr (f a) (init a)) :=
  Primrec.list_foldr hl hi (h:=fun a p => f a p.1 p.2) hf.to₂

@[fun_prop] theorem takeP {n : A → ℕ} {l : A → List B} (hn : Primrec n) (hl : Primrec l) :
    Primrec (fun a => (l a).take (n a)) := Primrec.list_take.comp hn hl
@[fun_prop] theorem dropP {n : A → ℕ} {l : A → List B} (hn : Primrec n) (hl : Primrec l) :
    Primrec (fun a => (l a).drop (n a)) := Primrec.list_drop.comp hn hl
@[fun_prop] theorem leB {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => decide (f x ≤ g x)) := Primrec.nat_le.decide.comp hf hg
@[fun_prop] theorem bitP {f : A → Bool} {g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => Nat.bit (f a) (g a)) := bit_primrec.comp hf hg

attribute [fun_prop] Primrec.list_tail Primrec.list_head? Primrec.list_flatten

example : Primrec (fun z : List ℕ × List ℕ =>
    z.1.flatMap (fun x => z.2.map fun y => Nat.pair x y)) := by fun_prop

end BinaryTM2.Parameter.PR

end BinaryPrimitiveCombinators

section CourcelleNumericPrimitive

-- CourcelleNumericPrimitive
namespace BinaryTreeAutomata.Numeric
open BinaryTM2.Parameter
open MetricMSO.Compiler.LayoutTape
variable {X : Type} [Primcodable X]

@[fun_prop] theorem prStates : Primrec Data.states := Primrec.fst
@[fun_prop] theorem prLeaf {d : X → Data} {i : X → ℕ} (hd : Primrec d) (hi : Primrec i) :
    Primrec (fun x => Data.leaf (d x) (i x)) := by unfold Data.leaf; fun_prop
@[fun_prop] theorem prNode {d : X → Data} {a b : X → ℕ} (hd : Primrec d) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => Data.node (d x) (a x) (b x)) := by unfold Data.node; fun_prop
@[fun_prop] theorem prAccept {d : X → Data} {a : X → ℕ} (hd : Primrec d) (ha : Primrec a) :
    Primrec (fun x => Data.accepts (d x) (a x)) := by unfold Data.accepts; fun_prop

theorem prMake {s : X → List ℕ} {n : X → ℕ} {leaf : X → ℕ → ℕ} {node : X → ℕ → ℕ → ℕ}
    {acc : X → ℕ → Bool} (hs : Primrec s) (hn : Primrec n)
    (hf : Primrec (fun p : X × ℕ => leaf p.1 p.2))
    (hg : Primrec (fun p : X × ℕ × ℕ => node p.1 p.2.1 p.2.2))
    (hh : Primrec (fun p : X × ℕ => acc p.1 p.2)) :
    Primrec (fun x => Data.make (s x) (n x) (leaf x) (node x) (acc x)) := by
  unfold Data.make
  apply PR.pair hs
  apply PR.pair (PR.mapCtx (Primrec.list_range.comp hn) hf)
  apply PR.pair _ (PR.mapCtx hs hh)
  apply PR.mapCtx hs
  apply PR.mapCtx (hs.comp Primrec.fst)
  exact hg.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))

@[fun_prop] theorem prNeg : Primrec neg := by unfold neg; fun_prop

@[fun_prop] theorem prProduct {n : X → ℕ} {d e : X → Data} (hn : Primrec n) (hd : Primrec d) (he : Primrec e) :
    Primrec (fun x => product (n x) (d x) (e x)) := by unfold product; apply prMake <;> fun_prop

@[fun_prop] theorem prPack {s t : X → List ℕ} (hs : Primrec s) (ht : Primrec t) :
    Primrec (fun x => pack (s x) (t x)) := by unfold pack; fun_prop

@[fun_prop] theorem prUnpack {s : X → List ℕ} {t : X → ℕ} (hs : Primrec s) (ht : Primrec t) :
    Primrec (fun x => unpack (s x) (t x)) := by unfold unpack; fun_prop

@[fun_prop] theorem prPowerset {n : X → ℕ} {d : X → Data} (hn : Primrec n) (hd : Primrec d) :
    Primrec (fun x => powerset (n x) (d x)) := by unfold powerset; apply prMake <;> fun_prop

@[fun_prop] theorem prMark {f : X → List Bool} {i : X → ℕ} (hf : Primrec f) (hi : Primrec i) :
    Primrec (fun x => mark (f x) (i x)) := by unfold mark; fun_prop
@[fun_prop] theorem prCounter {n t : X → ℕ} {f : X → List Bool} (hn : Primrec n) (ht : Primrec t) (hf : Primrec f) :
    Primrec (fun x => counter (n x) (t x) (f x)) := by unfold counter; apply prMake <;> fun_prop
@[fun_prop] theorem prResidue {n t m : X → ℕ} {f : X → List Bool} (hn : Primrec n) (ht : Primrec t)
    (hm : Primrec m) (hf : Primrec f) :
    Primrec (fun x => residue (n x) (t x) (m x) (f x)) := by unfold residue; apply prMake <;> fun_prop
@[fun_prop] theorem prState {a b : X → ℕ} {c : X → Bool} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec (fun x => state (a x) (b x) (c x)) := by unfold state; fun_prop
@[fun_prop] theorem prColoredStates : Primrec coloredStates := by unfold coloredStates; fun_prop
@[fun_prop] theorem prMarkColor {k a : X → ℕ} {b : X → Bool} (hk : Primrec k) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => markColor (k x) (a x) (b x)) := by unfold markColor; fun_prop
@[fun_prop] theorem prLift {k a b : X → ℕ} {l r : X → List ℕ} (hk : Primrec k) (hl : Primrec l) (hr : Primrec r)
    (ha : Primrec a) (hb : Primrec b) : Primrec (fun x => liftColors (k x) (l x) (r x) (a x) (b x)) := by
  unfold liftColors getColor; fun_prop
@[fun_prop] theorem prTouches {k a b : X → ℕ} {v : X → List Bool} (hk : Primrec k) (hv : Primrec v)
    (ha : Primrec a) (hb : Primrec b) : Primrec (fun x => touches (k x) (v x) (a x) (b x)) := by
  unfold touches readPair; fun_prop
@[fun_prop] theorem prMerge {k a b : X → ℕ} {o : X → Table} (hk : Primrec k) (ho : Primrec o)
    (ha : Primrec a) (hb : Primrec b) : Primrec (fun x => mergeCode (k x) (o x) (a x) (b x)) := by
  let getL := fun z : ℕ => z.unpair.1
  let getR := fun z : ℕ => z.unpair.2
  have pl : Primrec getL := Primrec.fst.comp Primrec.unpair
  have pr : Primrec getR := Primrec.snd.comp Primrec.unpair
  let ap := pl.comp ha
  let aq := pl.comp (pr.comp ha)
  let bp := pl.comp hb
  let bq := pl.comp (pr.comp hb)
  let flag := fun u : ℕ => decide (getR (getR u)=1)
  have pf : Primrec flag := PR.eqB (pr.comp pr) (Primrec.const 1)
  let ll := Primrec.fst.comp ho
  let rr := Primrec.fst.comp (Primrec.snd.comp ho)
  let ff := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ho))
  let bb := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ho))
  exact prState (prLift hk ll rr ap bp) (prLift hk ll rr aq bq)
    (PR.orB (PR.orB (PR.orB (pf.comp ha) (pf.comp hb)) (prTouches hk ff ap bq)) (prTouches hk bb bp aq))
@[fun_prop] theorem prRelation {k n c : X → ℕ} {p q : X → List Bool} {o : X → Table}
    (hk : Primrec k) (hn : Primrec n) (hc : Primrec c) (hp : Primrec p) (hq : Primrec q) (ho : Primrec o) :
    Primrec (fun x => relationData (k x) (n x) (c x) (p x) (q x) (o x)) := by
  unfold relationData; apply prMake <;> fun_prop

end BinaryTreeAutomata.Numeric

end CourcelleNumericPrimitive

section CourcelleChoiceBits

-- CourcelleChoiceBits
namespace BinaryTreeAutomata.ChoiceBits
variable {E X B : Type}

/-- A block of independent choices followed by conversion of their little-endian word to an
original automaton leaf state. Structural leaves have one admissible dummy choice. -/
inductive Op (E B : Type) | digit | emit (label : E) | join (label : B)

def digits : List X → Term (Option X) (Op E B)
  | [] => .leaf none
  | x::xs => .node .digit (.leaf (some x)) (digits xs)

def expand (fields : E → List X) : Term E B → Term (Option X) (Op E B)
  | .leaf a => .node (.emit a) (digits (fields a)) (.leaf none)
  | .node b l r => .node (.join b) (expand fields l) (expand fields r)

def number : List Bool → ℕ | [] => 0 | b::xs => Nat.bit b (number xs)

theorem number_bound (xs : List Bool) : number xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih => cases b <;> simp [number,Nat.bit_val,pow_succ] <;> omega

abbrev WordState (r : ℕ) := Fin (2^(r+1))
abbrev Q (r : ℕ) (S : Type) := Option (WordState r ⊕ S)
def word (r n : ℕ) : WordState r := ⟨n % _,Nat.mod_lt _ (by positivity)⟩
def getLeaf (r : ℕ) {S : Type} : Option X × Bool → Q r S
  | (none,true) => none
  | (none,false) => some (.inl (word r 0))
  | (some _,b) => some (.inl (word r b.toNat))

def getNode (A : Automaton (E × ℕ) B) (r : ℕ) : Op E B → Q r A.State → Q r A.State → Q r A.State
  | .digit,some (.inl a),some (.inl b) => some (.inl (word r (Nat.bit (decide (a.val≠0)) b.val)))
  | .emit l,some (.inl v),some (.inl _) => some (.inr (A.atLeaf (l,v.val)))
  | .join b,some (.inr x),some (.inr y) => some (.inr (A.atNode b x y))
  | _,_,_ => none

def machine (A : Automaton (E × ℕ) B) (r : ℕ) : Automaton (Option X × Bool) (Op E B) where
  State := Q r A.State
  decState := inferInstance
  states := none :: ((List.finRange (2^(r+1))).map (some ∘ Sum.inl) ++ A.states.map (some ∘ Sum.inr))
  complete := by
    rintro (_|⟨i|s⟩) <;> simp [A.complete,Function.comp_def]
  atLeaf := getLeaf r
  atNode := getNode A r
  accept | some (.inr q) => A.accept q | _ => false

def marking (m : X → Bool) : (t : Term (Option X) (Op E B)) → t.Marking
  | .leaf none => false
  | .leaf (some x) => m x
  | .node _ l r => (marking m l,marking m r)

private theorem digits_state (A : Automaton (E × ℕ) B) (r : ℕ) (m : X → Bool)
    (xs : List X) (h : xs.length ≤ r) :
    (machine A r).eval ((digits xs).marked (marking m _)) = some (.inl (word r (number (xs.map m)))) := by
  have small (z : ℕ) (hz : z < 2^(r+1)) : (word r z).val=z := Nat.mod_eq_of_lt hz
  have two : 1 < 2^(r+1) := by simpa using Nat.one_lt_pow (n:=r+1) (by omega) (by decide : 1<2)
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have sub : xs.length ≤ r := by simp only [List.length_cons] at h; omega
    have hv := number_bound (xs.map m)
    rw [List.length_map] at hv
    have bound := hv.trans_le (Nat.pow_le_pow_right (by decide) (show xs.length ≤ r+1 by omega))
    change getNode A r .digit (some (.inl (word r (m x).toNat))) ((machine A r).eval ((digits xs).marked (marking m (digits xs)))) = _
    rw [ih sub]
    simp [getNode,small _ bound,small _ (show (m x).toNat < 2^(r+1) by cases m x <;> simp <;> omega),
      number]

/-- One marking bit per actual coordinate, with the exact original state at every encoded
node for a coordinate mask. The additional states depend only on the maximum block width. -/
theorem expand_state (A : Automaton (E × ℕ) B) (r : ℕ) (fields : E → List X)
    (hf : ∀ a, (fields a).length ≤ r) (m : X → Bool) (t : Term E B) :
    (machine A r).eval ((expand fields t).marked (marking m _)) =
      some (.inr (A.eval (t.mapLeaves fun e => (e,number ((fields e).map m))))) := by
  induction t with
  | leaf e =>
    change getNode A r (.emit e) ((machine A r).eval ((digits (fields e)).marked (marking m (digits (fields e))))) (some (.inl (word r 0))) = _
    rw [digits_state A r m (fields e) (hf _)]
    have h := number_bound ((fields e).map m)
    rw [List.length_map] at h
    have small := h.trans_le (Nat.pow_le_pow_right (by decide) ((hf e).trans (Nat.le_succ _)))
    simp [getNode,word,Nat.mod_eq_of_lt small,Term.mapLeaves,Automaton.eval]
  | node b l q il iq =>
    change getNode A r (.join b) ((machine A r).eval ((expand fields l).marked (marking m (expand fields l))))
      ((machine A r).eval ((expand fields q).marked (marking m (expand fields q)))) = _
    rw [il,iq]; rfl

theorem machine_size (A : Automaton (E × ℕ) B) (r : ℕ) :
    (machine (X:=X) A r).states.length = 2^(r+1)+A.states.length+1 := by simp [machine]

def clean : (t : Term (Option X) (Op E B)) → t.Marking → Prop
  | .leaf none,b => b=false
  | .leaf (some _),_ => True
  | .node _ l q,z => clean l z.1 ∧ clean q z.2

private theorem strict_left (A : Automaton (E × ℕ) B) (r : ℕ) (b : Op E B) (z : Q r A.State) :
    getNode A r b none z = none := by cases b <;> rfl
private theorem strict_right (A : Automaton (E × ℕ) B) (r : ℕ) (b : Op E B) (z : Q r A.State) :
    getNode A r b z none = none := by cases b <;> rcases z with _|⟨i|s⟩ <;> rfl

theorem clean_of_state (A : Automaton (E × ℕ) B) (r : ℕ) (t : Term (Option X) (Op E B))
    (z : t.Marking) (h : (machine A r).eval (t.marked z) ≠ none) : clean t z := by
  induction t with
  | leaf x => cases x with
    | none => cases z <;> simp_all [clean,Term.marked,Automaton.eval,machine,getLeaf] <;> rfl
    | some => trivial
  | node b l q il iq =>
    rcases z with ⟨zl,zr⟩
    change getNode A r b ((machine A r).eval (l.marked zl)) ((machine A r).eval (q.marked zr)) ≠ none at h
    exact ⟨il zl (fun hh => h (by rw [hh];exact strict_left A r b _)),
      iq zr (fun hh => h (by rw [hh];exact strict_right A r b _))⟩

end BinaryTreeAutomata.ChoiceBits

end CourcelleChoiceBits

section CourcelleChoiceMasks

-- CourcelleChoiceMasks
namespace BinaryTreeAutomata.ChoiceBits
variable {E X B : Type} [DecidableEq X]

def items (t : Term (Option X) (Op E B)) := t.leafList.filterMap id

def picked : (t : Term (Option X) (Op E B)) → t.Marking → Finset X
  | .leaf none,_ => ∅
  | .leaf (some x),b => cond b {x} ∅
  | .node _ l r,z => picked l z.1 ∪ picked r z.2

private lemma items_node (b : Op E B) (l r : Term (Option X) (Op E B)) :
    items (.node b l r) = items l ++ items r := by simp [items,Term.leafList]

private theorem picked_inside (t : Term (Option X) (Op E B)) (z : t.Marking) {e : X}
    (h : e∈picked t z) : e∈items t := by
  induction t with
  | leaf x =>
    cases x with
    | none => simpa [picked] using h
    | some a => cases z <;> simp_all [items,picked,Term.leafList]
  | node b l r il ir =>
    rw [items_node,List.mem_append]
    rcases Finset.mem_union.mp h with hl|hr
    · exact Or.inl (il _ hl)
    · exact Or.inr (ir _ hr)

theorem picked_marking (t : Term (Option X) (Op E B)) (m : X → Bool) (e : X) :
    e ∈ picked t (marking m t) ↔ e∈items t ∧ m e=true := by
  induction t with
  | leaf a =>
    cases a with
    | none => simp [picked,marking,items,Term.leafList]
    | some a => cases h : m a <;> simp [picked,marking,items,Term.leafList,h] <;> grind
  | node b l r il ir =>
    change e∈picked l (marking m l) ∪ picked r (marking m r) ↔ _
    rw [Finset.mem_union,il,ir,items_node,List.mem_append]; tauto

theorem recover (t : Term (Option X) (Op E B)) (z : t.Marking) (hn : (items t).Nodup)
    (valid : clean t z) (m : X → Bool) (eq : ∀ e ∈ items t, decide (e ∈ picked t z) = m e) :
    z = marking m t := by
  induction t with
  | leaf a =>
    cases a with
    | none => exact valid
    | some a =>
      have hh := eq a (by simp [items,Term.leafList])
      cases z <;> cases mv : m a <;> simp_all [marking,picked] <;> rfl
  | node b l r il ir =>
    rw [items_node] at hn eq
    obtain ⟨nl,nr,dis⟩ := List.nodup_append.mp hn
    rcases z with ⟨zl,zr⟩
    have left (e) (he : e ∈ items l) : decide (e ∈ picked l zl) = m e := by
      have no : e ∉ picked r zr := fun h => dis e he e (picked_inside r zr h) rfl
      simpa [picked,no] using eq e (List.mem_append_left _ he)
    have right (e) (he : e ∈ items r) : decide (e ∈ picked r zr) = m e := by
      have no : e ∉ picked l zl := fun h => dis e (picked_inside l zl h) e he rfl
      simpa [picked,no] using eq e (List.mem_append_right _ he)
    exact Prod.ext (il zl nl valid.1 left) (ir zr nr valid.2 right)

def bitScore (w : X → ℤ × ℕ) (a : Option X) (b : Bool) : ℤ × ℕ :=
  if b then a.elim 0 w else 0

theorem scores_eq_sum (t : Term (Option X) (Op E B)) (hn : (items t).Nodup) (z : t.Marking)
    (w : X → ℤ × ℕ) : t.scores (bitScore w) z = ∑ e ∈ picked t z, w e := by
  induction t with
  | leaf a => cases a <;> cases z <;> simp [Term.scores,bitScore,picked]
  | node b l r il ir =>
    obtain ⟨nl,nr,dis⟩ := List.nodup_append.mp ((items_node b l r) ▸ hn)
    rcases z with ⟨zl,zr⟩
    change _+_ = ∑ e ∈ picked l zl ∪ picked r zr, w e
    have d : Disjoint (picked l zl) (picked r zr) := Finset.disjoint_left.mpr (fun _ he hf =>
      dis _ (picked_inside l zl he) _ (picked_inside r zr hf) rfl)
    rw [Finset.sum_union d]
    exact congrArg₂ (·+·) (il nl zl) (ir nr zr)

def acceptsMask (A : Automaton (E × ℕ) B) (fields : E → List X) (t : Term E B) (P : Finset X) :=
  A.accept (A.eval (t.mapLeaves fun e => (e,number ((fields e).map (fun x => decide (x∈P)))))) = true

/-- Accepted expanded markings and satisfying coordinate masks have precisely the same
multiplicity. Dummy structural leaves and absent coordinates create no spurious solutions. -/
def acceptedMaskEquiv (A : Automaton (E × ℕ) B) (r : ℕ) (fields : E → List X)
    (hf : ∀ e, (fields e).length ≤ r) (t : Term E B)
    (hn : (items (expand fields t)).Nodup) (cover : ∀ x, x∈items (expand fields t)) :
    {z : (expand fields t).Marking // (machine A r).accept ((machine A r).eval ((expand fields t).marked z)) = true} ≃
      {P : Finset X // acceptsMask A fields t P} := by
  let T := expand fields t
  have eq (P : Finset X) :
      (machine A r).accept ((machine A r).eval (T.marked (marking (fun x => decide (x∈P)) T))) = true ↔
      acceptsMask A fields t P := by
    dsimp only [T]; rw [expand_state A r fields hf]; rfl
  have canonical (z : T.Marking) (hz : (machine A r).accept ((machine A r).eval (T.marked z)) = true) :
      z = marking (fun x => decide (x∈picked T z)) T := by
    apply recover T z hn _ _ (fun _ _ => rfl)
    apply clean_of_state A r
    intro h
    rw [h] at hz; contradiction
  exact {
    toFun z := ⟨picked T z.val,(eq _).mp ((canonical z.val z.property) ▸ z.property)⟩
    invFun P := ⟨marking (fun x => decide (x∈P.val)) T,(eq _).mpr P.property⟩
    left_inv z := Subtype.ext (canonical z.val z.property).symm
    right_inv P := Subtype.ext (by ext e; simp [picked_marking,T,cover]) }

end BinaryTreeAutomata.ChoiceBits

end CourcelleChoiceMasks

section CourcelleBagFrontier

-- CourcelleBagFrontier
namespace MetricMSO.Incidence
open Lax689794.GraphWords

/-- Eliminate bags in their encoded order, redirecting the current bag to its parent.
The result is the first not-yet-eliminated bag on the parent chain of the given home. -/
def frontier {N : ℕ} (parent : Fin N → Fin N) : ℕ → Fin N → Fin N
  | 0,x => x
  | i+1,x =>
    let y := frontier parent i x
    if y.val=i then parent y else y

variable {N : ℕ} {P : Fin N → Fin N}

private def Increasing (P : Fin N → Fin N) := ∀ x, x.val+1<N → x.val < (P x).val

theorem frontier_stays (P : Fin N → Fin N) (i : ℕ) (x : Fin N) (hx : i ≤ x.val) :
    frontier P i x = x := by
  induction i with
  | zero => rfl
  | succ i ih => simp [frontier,ih (by omega),show x.val ≠ i by omega]

theorem frontier_lower (hi : Increasing P) (i : ℕ) (x : Fin N) (hn : i < N) :
    i ≤ (frontier P i x).val := by
  induction i with
  | zero => omega
  | succ i ih =>
    have h := ih (by omega)
    change i+1 ≤ (if (frontier P i x).val=i then _ else frontier P i x).val
    split
    · rename_i eq
      have := hi (frontier P i x) (by omega); omega
    · omega

private theorem frontier_link (hp : Increasing P) (i : ℕ) (x : Fin N) (hi : i < N)
    (low : x.val < i) : frontier P i x = frontier P i (P x) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : x.val < i
    · change (if (frontier P i x).val=i then _ else _) = (if (frontier P i (P x)).val=i then _ else _)
      rw [ih (by omega) h]
    · have eq : i=x.val := by omega
      have up := hp x (by omega)
      rw [frontier_stays P (i+1) (P x) (by omega)]
      change (if (frontier P i x).val = i then P (frontier P i x) else _) = _
      rw [frontier_stays P i x (by omega),if_pos eq.symm]

/-- For a fixed active bag, membership in its cluster is constant across every tree
edge whose two ends are different from that bag. -/
theorem frontier_side {P : Fin N → Fin N} (hp : ∀ x, x.val+1<N → x.val < (P x).val)
    {i : ℕ} (hi : i<N) (top x y : Fin N) (hx : x≠top) (hy : y≠top)
    (adj : (x.val<y.val ∧ P x=y) ∨ (y.val<x.val ∧ P y=x)) :
    decide (frontier P i x=top) = decide (frontier P i y=top) := by
  have one (a b : Fin N) (ha : a≠top) (hb : b≠top) (lt : a.val<b.val) (h : P a=b) :
      decide (frontier P i a=top) = decide (frontier P i b=top) := by
    by_cases low : a.val < i
    · rw [frontier_link hp i a hi low,h]
    · simp [frontier_stays P i a (by omega),frontier_stays P i b (by omega),ha,hb]
  rcases adj with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact one x y hx hy h1 h2
  · exact (one y x hy hx h1 h2).symm

private theorem child_lt {n w : ℕ} {G : SimpleGraph (Fin n)} {D : List ℕ}
    (hd : NiceDecomposition G w D) {x y : ℕ} (h : IsChild D x y) : x<y := by
  obtain ⟨hy,he⟩ := h
  rcases he with ⟨_,rfl⟩|⟨hj,hx⟩
  · omega
  · rcases hx with hx|hx
    · omega
    · rcases hd.shape y hy with h|⟨_,h,_,_⟩|⟨_,h,_,_⟩|⟨_,_,low,_⟩ <;> omega

private def childBit (D : List ℕ) (x y : Fin (nodeCount D)) : Bool :=
  decide (((kind D y.val = 1 ∨ kind D y.val = 2) ∧ x.val+1=y.val) ∨
    (kind D y.val=3 ∧ (x.val+1=y.val ∨ x.val=other D y.val)))

private theorem childBit_iff (D : List ℕ) (x y : Fin (nodeCount D)) :
    childBit D x y = true ↔ IsChild D x.val y.val := by
  simp [childBit,IsChild,y.isLt]

def encodedParent (D : List ℕ) (i : Fin (nodeCount D)) : Fin (nodeCount D) :=
  firstIndex i (childBit D i)

/-- Extract the parent links and their strict order from the exact public decomposition format. -/
theorem encodedParent_correct {n w : ℕ} {G : SimpleGraph (Fin n)} {D : List ℕ}
    (hd : NiceDecomposition G w D) :
    (∀ x : Fin (nodeCount D), x.val+1<nodeCount D → x.val < (encodedParent D x).val) ∧
    ∀ x y, (treeGraph D).Adj x y →
      (x.val<y.val ∧ encodedParent D x=y) ∨ (y.val<x.val ∧ encodedParent D y=x) := by
  let P := encodedParent D
  have real (x : Fin (nodeCount D)) (low : x.val+1<nodeCount D) : IsChild D x.val (P x).val := by
    obtain ⟨q,hq⟩ := (hd.parent x.val low).exists
    apply (childBit_iff D x (P x)).mp
    exact firstIndex_hits x (childBit D x) ⟨⟨q,hq.1⟩,(childBit_iff _ _ _).mpr hq⟩
  have parent (x y : Fin (nodeCount D)) (h : IsChild D x.val y.val) : x.val<y.val ∧ P x=y := by
    have lt := child_lt hd h
    have low : x.val+1 < nodeCount D := by have := y.isLt; omega
    exact ⟨lt,Fin.ext ((hd.parent x.val low).unique (real x low) h)⟩
  refine ⟨fun x low => child_lt hd (real x low),?_⟩
  · intro x y adj
    rcases adj.2 with h|h
    · exact Or.inl (parent x y h)
    · exact Or.inr (parent y x h)

theorem parents_exist {n w : ℕ} {G : SimpleGraph (Fin n)} {D : List ℕ}
    (hd : NiceDecomposition G w D) :
    ∃ P : Fin (nodeCount D) → Fin (nodeCount D),
      (∀ x, x.val+1<nodeCount D → x.val < (P x).val) ∧
      ∀ x y, (treeGraph D).Adj x y →
        (x.val<y.val ∧ P x=y) ∨ (y.val<x.val ∧ P y=x) := ⟨encodedParent D,encodedParent_correct hd⟩

end MetricMSO.Incidence

end CourcelleBagFrontier

section CourcellePartitionTree

-- CourcellePartitionTree
namespace MetricMSO.Incidence.Partition
open BinaryTreeAutomata
variable {E : Type} {N : ℕ}

def Every (P : List E → Prop) : Term E Unit → Prop
  | .leaf e => P [e]
  | .node _ l r => P (l.leafList++r.leafList) ∧ Every P l ∧ Every P r

abbrev Cluster (E : Type) := Option (Term E Unit)
def contents : Cluster E → List E | none => [] | some t => t.leafList
private def good (P : List E → Prop) : Cluster E → Prop | none => True | some t => Every P t
def merge : Cluster E → Cluster E → Cluster E
  | none,y => y
  | x,none => x
  | some x,some y => some (.node () x y)

private theorem merge_contents (x y : Cluster E) : contents (merge x y) = contents x ++ contents y := by
  cases x <;> cases y <;> simp [merge,contents,Term.leafList]

private theorem merge_good {P : List E → Prop} {x y : Cluster E} (hx : good P x) (hy : good P y)
    (h : P (contents x ++ contents y)) : good P (merge x y) := by
  cases x <;> cases y
  · trivial
  · exact hy
  · exact hx
  · exact ⟨h,hx,hy⟩

def localTree : List E → Cluster E
  | [] => none
  | e::xs => merge (some (.leaf e)) (localTree xs)

private theorem local_contents (xs : List E) : contents (localTree xs) = xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih => rw [localTree,merge_contents,ih]; rfl

private theorem local_good (P : List E → Prop) (xs : List E)
    (h : ∀ ys, (∀ e ∈ ys, e ∈ xs) → P ys) : good P (localTree xs) := by
  induction xs with
  | nil => trivial
  | cons e xs ih =>
    apply merge_good
    · exact h [e] (by intro a ha; simpa using Or.inl (List.mem_singleton.mp ha))
    · exact ih (fun ys sub => h ys (fun a ha => List.mem_cons_of_mem _ (sub _ ha)))
    · rw [local_contents]; exact h (e::xs) (fun _ he => he)

def move (old : Fin N → Cluster E) (i p b : Fin N) : Cluster E :=
  if b=i then none else if b=p then merge (old i) (old p) else old b

def forest [DecidableEq E] (all : List E) (home : E → Fin N) (parent : Fin N → Fin N) :
    ℕ → Fin N → Cluster E
  | 0,b => localTree (all.filter fun e => home e == b)
  | i+1,b =>
    if hi : i < N then move (forest all home parent i) ⟨i,hi⟩ (parent ⟨i,hi⟩) b
    else forest all home parent i b

private theorem step_formula (parent : Fin N → Fin N) (i : Fin N) (x : Fin N) :
    frontier parent (i.val+1) x =
      if frontier parent i.val x = i then parent i else frontier parent i.val x := by
  change (if (frontier parent i.val x).val=i.val then parent _ else _) = _
  by_cases h : frontier parent i.val x=i
  · simp [h]
  · have n : (frontier parent i.val x).val ≠ i.val := fun e => h (Fin.ext e)
    simp [n,h]

private structure Valid (P : List E → Prop) (o : Cluster E) (member : E → Prop) : Prop where
  mem : ∀ e, e ∈ contents o ↔ member e
  unique : (contents o).Nodup
  cuts : good P o

private theorem forest_invariant [DecidableEq E] (all : List E) (ha : all.Nodup) (cover : ∀ e, e∈all)
    (home : E → Fin N) (parent : Fin N → Fin N) (inc : ∀ x, x.val+1<N → x.val < (parent x).val)
    (P : List E → Prop) (local_ok : ∀ b xs, (∀ e ∈ xs, home e=b) → P xs)
    (cluster_ok : ∀ i<N, ∀ b xs, (∀ e, e∈xs ↔ frontier parent i (home e)=b) → P xs)
    (i : ℕ) (hi : i<N) (b : Fin N) :
    Valid P (forest all home parent i b) (fun e => frontier parent i (home e)=b) := by
  induction i generalizing b with
  | zero =>
    refine ⟨?_,?_,?_⟩
    · intro e; simp [forest,local_contents,frontier,cover]
    · exact (local_contents _).symm ▸ ha.filter _
    · apply local_good
      intro ys sub
      exact local_ok b ys (fun e he => beq_iff_eq.mp (List.mem_filter.mp (sub _ he)).2)
  | succ i ih =>
    let cur : Fin N := ⟨i,by omega⟩
    let par := parent cur
    let A := forest all home parent i
    have up := inc cur hi
    have neq : cur ≠ par := fun h => (Nat.ne_of_lt up) (congrArg Fin.val h)
    have step (e : E) : frontier parent (i+1) (home e) =
        (if frontier parent i (home e)=cur then par else frontier parent i (home e)) :=
      step_formula parent cur (home e)
    change Valid P (if hi : i<N then move A ⟨i,hi⟩ (parent ⟨i,hi⟩) b else A b) _
    rw [dif_pos (by omega)]
    by_cases first : b=cur
    · subst b
      change Valid P (move A cur par cur) _
      rw [move,if_pos rfl]
      refine ⟨?_,List.nodup_nil,trivial⟩
      intro e; rw [step]; by_cases h : frontier parent i (home e)=cur <;> simp [contents,h,par,neq.symm,cur] at *
    · by_cases next : b=par
      · subst b
        have l := ih (by omega) cur
        have r := ih (by omega) par
        have both (e : E) : e∈contents (A cur) ++ contents (A par) ↔ frontier parent (i+1) (home e)=par := by
          rw [List.mem_append,l.mem,r.mem,step]
          by_cases he : frontier parent i (home e)=cur <;> simp [he]
        have dis : ∀ e ∈ contents (A cur), ∀ f ∈ contents (A par), e ≠ f := by
          rintro e he f hf rfl; exact neq ((l.mem e).mp he |>.symm.trans ((r.mem e).mp hf))
        change Valid P (move A cur par par) _
        rw [move,if_neg neq.symm,if_pos rfl]
        refine ⟨?_,?_,merge_good l.cuts r.cuts (cluster_ok (i+1) hi par _ both)⟩
        · intro e; rw [merge_contents]; exact both e
        · rw [merge_contents]; exact List.nodup_append.mpr ⟨l.unique,r.unique,dis⟩
      · change Valid P (move A cur par b) _
        rw [move,if_neg first,if_neg next]
        have old := ih (by omega) b
        refine ⟨?_,old.unique,old.cuts⟩
        intro e; rw [old.mem,step]
        by_cases he : frontier parent i (home e)=cur <;> simp [he,Ne.symm first,Ne.symm next]

/-- Removing bags in increasing order constructs a partition tree even when many bags
contain no home elements. Every leaf is an actual item and each item occurs exactly once. -/
theorem partition_tree_at_root [DecidableEq E] [Nonempty E] (hn : 0<N) (all : List E) (ha : all.Nodup)
    (cover : ∀ e, e∈all) (home : E → Fin N) (parent : Fin N → Fin N)
    (inc : ∀ x, x.val+1<N → x.val < (parent x).val)
    (P : List E → Prop) (local_ok : ∀ b xs, (∀ e ∈ xs, home e=b) → P xs)
    (cluster_ok : ∀ i<N, ∀ b xs, (∀ e, e∈xs ↔ frontier parent i (home e)=b) → P xs) :
    ∃ t : Term E Unit, forest all home parent (N-1) ⟨N-1,by omega⟩ = some t ∧ t.leafList.Nodup ∧ (∀ e, e∈t.leafList) ∧ Every P t := by
  let root : Fin N := ⟨N-1,by omega⟩
  have h := forest_invariant all ha cover home parent inc P local_ok cluster_ok root.val root.isLt root
  have all_in (e : E) : e∈contents (forest all home parent root.val root) := by
    apply (h.mem e).mpr
    have low := frontier_lower inc root.val (home e) root.isLt
    apply Fin.ext
    have up := (frontier parent root.val (home e)).isLt
    dsimp [root] at *; omega
  cases hc : forest all home parent root.val root with
  | none =>
    obtain ⟨e⟩ := ‹Nonempty E›
    have no := all_in e
    rw [hc] at no; contradiction
  | some t =>
    rw [hc] at h all_in
    exact ⟨t,rfl,h.unique,all_in,h.cuts⟩

theorem partition_tree [DecidableEq E] [Nonempty E] (hn : 0<N) (all : List E) (ha : all.Nodup)
    (cover : ∀ e, e∈all) (home : E → Fin N) (parent : Fin N → Fin N)
    (inc : ∀ x, x.val+1<N → x.val < (parent x).val)
    (P : List E → Prop) (local_ok : ∀ b xs, (∀ e ∈ xs, home e=b) → P xs)
    (cluster_ok : ∀ i<N, ∀ b xs, (∀ e, e∈xs ↔ frontier parent i (home e)=b) → P xs) :
    ∃ t : Term E Unit, t.leafList.Nodup ∧ (∀ e, e∈t.leafList) ∧ Every P t := by
  obtain ⟨t,_,h⟩ := partition_tree_at_root hn all ha cover home parent inc P local_ok cluster_ok
  exact ⟨t,h⟩

end MetricMSO.Incidence.Partition

end CourcellePartitionTree

section CourcelleIncidenceSatisfaction

-- CourcelleIncidenceSatisfaction
namespace MetricMSO.Incidence
open scoped Classical
open BinaryTreeAutomata BinaryTreeAutomata.Relational
noncomputable section

variable {I : Instance} {k : ℕ} {L : Type} {ρ : Env I.n} {c : Alphabet k L} {v : Entity I → L}

private lemma mapped_entry {A E : Type} (xs : List A) (f : A → Finset E) (j : ℕ) (e : E) :
    e ∈ entry (xs.map f) j ↔ ∃ a, xs[j]? = some a ∧ e ∈ f a := by
  simp only [entry,List.getElem?_map]
  cases xs[j]? <;> simp

private lemma vslot (reads : Reads I ρ c v) (j : ℕ) (u : Entity I) :
    c.slot .v j (v u) = true ↔ ∃ a, ρ.v[j]? = some a ∧ u = .inl a := by
  rw [reads.slot]; simp [field,mapped_entry]

private lemma eslot (reads : Reads I ρ c v) (j : ℕ) (u : Entity I) :
    c.slot .e j (v u) = true ↔ ∃ a : Edge I, ρ.e[j]? = some a.val ∧ u = .inr a := by
  rw [reads.slot]; cases u <;> simp [field,mapped_entry,edgeSet]

private lemma vmem (reads : Reads I ρ c v) (j : ℕ) (a : Fin I.n) :
    c.slot .vs j (v (.inl a)) = true ↔ ∃ S, ρ.s[j]? = some S ∧ a ∈ S := by
  rw [reads.slot]; simp [field,mapped_entry,vertexSet]

private lemma emem (reads : Reads I ρ c v) (j : ℕ) (d : Edge I) :
    c.slot .es j (v (.inr d)) = true ↔ ∃ S, ρ.es[j]? = some S ∧ d.val ∈ S := by
  rw [reads.slot]; simp [field,mapped_entry,edgeSet]

private lemma pointV (reads : Reads I ρ c v) (x : ℕ) (P : Entity I → Prop) :
    (∃ u, c.slot .v x (v u) = true ∧ P u) ↔
      ∃ a, ρ.v[x]? = some a ∧ P (.inl a) := by
  simp only [vslot reads]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,hp⟩; exact ⟨a,ha,hp⟩
  · rintro ⟨a,ha,hp⟩; exact ⟨_,⟨a,ha,rfl⟩,hp⟩

private lemma pointE (reads : Reads I ρ c v) (x : ℕ) (P : Entity I → Prop) :
    (∃ u, c.slot .e x (v u) = true ∧ P u) ↔
      ∃ a : Edge I, ρ.e[x]? = some a.val ∧ P (.inr a) := by
  simp only [eslot reads]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,hp⟩; exact ⟨a,ha,hp⟩
  · rintro ⟨a,ha,hp⟩; exact ⟨_,⟨a,ha,rfl⟩,hp⟩

private theorem raw_edge (h : Legal I ρ) (j : ℕ) (P : Sym2 (Fin I.n) → Prop) :
    (∃ a : Edge I, ρ.e[j]? = some a.val ∧ P a.val) ↔ ∃ e, ρ.e[j]? = some e ∧ P e := by
  constructor
  · rintro ⟨a,h1,h2⟩; exact ⟨_,h1,h2⟩
  · rintro ⟨a,ha,hp⟩; exact ⟨⟨a,h.1 a (List.mem_of_getElem? ha)⟩,ha,hp⟩

private theorem slot_amount (reads : Reads I ρ c v) (s : Kind) (j : ℕ) :
    amount (fun e => c.slot s j (v e)) = (entry (field I ρ s) j).card := by
  unfold amount
  congr 1; ext e; simp [reads.slot]

private def actualEdges (I : Instance) (S : Finset (Sym2 (Fin I.n))) : Finset (Edge I) :=
  Finset.univ.filter fun x => x.val ∈ S

private theorem actualEdges_map (I : Instance) (S : Finset (Sym2 (Fin I.n)))
    (h : ∀ e ∈ S, e ∈ I.G.edgeSet) :
    (actualEdges I S).map (Function.Embedding.subtype _) = S := by
  ext e
  simp only [Finset.mem_map,actualEdges,Finset.mem_filter,Finset.mem_univ,true_and,Function.Embedding.coe_subtype]
  exact ⟨fun ⟨x,hx,he⟩ => he ▸ hx,fun he => ⟨⟨e,h _ he⟩,he,rfl⟩⟩

private theorem edge_card (I : Instance) (S : Finset (Sym2 (Fin I.n))) (h : ∀ e ∈ S, e ∈ I.G.edgeSet) :
    (edgeSet I S).card = S.card := by
  let E := actualEdges I S
  have eq : edgeSet I S = E.map ⟨Sum.inr,Sum.inr_injective⟩ := by
    ext e; cases e <;> simp [edgeSet,E,actualEdges]
  rw [eq,Finset.card_map,← actualEdges_map I S h,Finset.card_map]

private lemma vertex_mod (reads : Reads I ρ c v) (a m j : ℕ) :
    residue c v .vs a m j ↔ Sat I ρ (.cardV a m j) := by
  rw [residue,reads.depth,slot_amount reads]
  simp only [field,List.length_map,Sat,entry,List.getElem?_map]
  cases hj : ρ.s[j]? with
  | none =>
    have hi := List.getElem?_eq_none_iff.mp hj
    simp_all
  | some S =>
    have hi := List.getElem?_eq_some_iff.mp hj
    simp [vertexSet,hi.1]

private lemma edge_mod (reads : Reads I ρ c v) (legal : Legal I ρ) (a m j : ℕ) :
    residue c v .es a m j ↔ Sat I ρ (.cardE a m j) := by
  rw [residue,reads.depth,slot_amount reads]
  simp only [field,List.length_map,Sat,entry,List.getElem?_map]
  cases hj : ρ.es[j]? with
  | none =>
    have hi := List.getElem?_eq_none_iff.mp hj
    simp_all
  | some S =>
    have hi := List.getElem?_eq_some_iff.mp hj
    simp [edge_card I S (legal.2 _ (List.mem_of_getElem? hj)),hi.1]

private def binder : Kind → Formula → Formula
  | .v => .exV | .e => .exE | .vs => .exVS | .es => .exES

private theorem bound_values (s : Kind) (φ : Formula) :
    (∃ b : Binding I, b.kind=s ∧ Sat I (b.applyEnv ρ) φ) ↔ Sat I ρ (binder s φ) := by
  constructor
  · rintro ⟨b,rfl,h⟩
    cases b with
    | vert a => exact ⟨a,h⟩
    | edge d => exact ⟨_,d.property,h⟩
    | vertices S => exact ⟨S,h⟩
    | edges D =>
      refine ⟨_,?_,h⟩
      intro e he
      obtain ⟨d,_,rfl⟩ := Finset.mem_map.mp he
      exact d.property
  · cases s with
    | v => rintro ⟨a,h⟩; exact ⟨.vert a,rfl,h⟩
    | e => rintro ⟨e,he,h⟩; exact ⟨.edge ⟨e,he⟩,rfl,h⟩
    | vs => rintro ⟨S,h⟩; exact ⟨.vertices S,rfl,h⟩
    | es =>
      rintro ⟨S,hS,h⟩
      refine ⟨.edges (actualEdges I S),rfl,?_⟩
      simpa [Binding.applyEnv,actualEdges_map I S hS] using h

private theorem bind_sat (s : Kind) (φ : Formula) (reads : Reads I ρ c v)
    (legal : Legal I ρ)
    (ih : ∀ (ρ' : Env I.n) (m : Entity I → Bool),
      Reads I ρ' (c.extend s) (fun e => (v e,m e)) → Legal I ρ' →
      (denotes (graphRelation I) φ (c.extend s) (fun e => (v e,m e)) ↔ Sat I ρ' φ)) :
    choose c v s (fun m => denotes (graphRelation I) φ (c.extend s) (fun e => (v e,m e))) ↔
      Sat I ρ (binder s φ) := by
  apply Iff.trans _ (bound_values s φ)
  apply choose_binding reads
  intro b hb m hm
  subst s
  exact ih _ m (reads.extend b m hm) (b.legal ρ legal)

/-- The finite-structure query has exactly the public graph semantics, including edge subsets,
unbound predicate indices, invalid counting moduli and all four quantifiers. -/
theorem denotes_iff_sat (φ : Formula) (reads : Reads I ρ c v) (legal : Legal I ρ) (hφ : NoMetric φ) :
    denotes (graphRelation I) φ c v ↔ Sat I ρ φ := by
  induction φ generalizing L ρ with
  | ff => rfl
  | sp | eqgc => cases hφ
  | eqV x y =>
    unfold denotes overlap Sat
    rw [pointV reads]
    simp only [vslot reads,Sum.inl.injEq]
    grind
  | eqE x y =>
    unfold denotes overlap Sat
    rw [pointE reads]
    simp only [eslot reads,Sum.inr.injEq,exists_eq_right_right]
    constructor
    · rintro ⟨a,hx,_,hy,rfl⟩; exact ⟨_,_,hx,hy,rfl⟩
    · rintro ⟨a,_,hx,hy,rfl⟩
      let d : Edge I := ⟨a,legal.1 _ (List.mem_of_getElem? hx)⟩
      exact ⟨d,hx,d,hy,rfl⟩
  | memV x j =>
    unfold denotes overlap Sat
    rw [pointV reads]; simp only [vmem reads]; grind
  | memE x j =>
    unfold denotes overlap Sat
    rw [pointE reads]; simp only [emem reads]
    rw [raw_edge legal x (fun d => ∃ S, ρ.es[j]? = some S ∧ d ∈ S)]; grind
  | vpred j x =>
    unfold denotes overlap Sat
    rw [pointV reads]; simp only [reads.vp,vertexPredicate]; grind
  | epred j x =>
    unfold denotes overlap Sat
    rw [pointE reads]; simp only [reads.ep,edgePredicate]
    rw [raw_edge legal x (fun d => ∃ h : j < I.q', d ∈ I.epred ⟨j,h⟩)]; grind
  | adj x y =>
    unfold denotes pairIn Sat
    simp only [vslot reads]
    constructor
    · rintro ⟨_,_,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,h⟩; exact ⟨a,b,ha,hb,h⟩
    · rintro ⟨a,b,ha,hb,h⟩; exact ⟨_,_,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,h⟩
  | inc x y =>
    unfold denotes pairIn Sat
    simp only [eslot reads,vslot reads]
    constructor
    · rintro ⟨_,_,⟨d,hd,rfl⟩,⟨a,ha,rfl⟩,hr⟩; exact ⟨d.val,a,hd,ha,hr⟩
    · rintro ⟨d,a,hd,ha,hr⟩
      exact ⟨_,_,⟨⟨d,legal.1 _ (List.mem_of_getElem? hd)⟩,hd,rfl⟩,⟨a,ha,rfl⟩,hr⟩
  | cardV a m j => exact vertex_mod reads a m j
  | cardE a m j => exact edge_mod reads legal a m j
  | neg φ ih => exact not_congr (ih reads legal hφ)
  | and φ ψ ih ij =>
    obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp hφ
    exact and_congr (ih reads legal hp) (ij reads legal hq)
  | exV φ ih | exE φ ih | exVS φ ih | exES φ ih =>
    apply bind_sat _ φ reads legal
    intro ρ' m matchEnv valid
    exact ih matchEnv valid hφ

/-- On a term representing each vertex and edge once, the automaton compiled from the
paper's formula accepts precisely its satisfying environments. -/
theorem recognizes_CMSO_graph (t : Term (Entity I) (Join k))
    (hn : t.leafList.Nodup) (cover : ∀ e, e ∈ t.leafList)
    (rel : ∀ x y, relation (c.color ∘ v) t x y ↔ graphRelation I (t.labelAt x) (t.labelAt y))
    (φ : Formula) (hφ : NoMetric φ) (h : Reads I ρ c v) (legal : Legal I ρ) :
    (query φ c).compile.accept ((query φ c).compile.eval (t.mapLeaves v)) = true ↔ Sat I ρ φ :=
  (query_correct t hn cover φ c v rel).trans (denotes_iff_sat φ h legal hφ)

end
end MetricMSO.Incidence

end CourcelleIncidenceSatisfaction

section CourcelleIncidenceStateBound

-- CourcelleIncidenceStateBound
namespace MetricMSO.Incidence
open BinaryTreeAutomata BinaryTreeAutomata.Relational

private def height : Formula → ℕ
  | .neg p | .exV p | .exE p | .exVS p | .exES p => height p+1
  | .and p q => max (height p) (height q)+1
  | _ => 0

private theorem height_le (φ : Formula) : height φ ≤ φ.length := by
  induction φ <;> simp_all [height,Formula.length,Formula.encode,Formula.tag] <;> omega

private def seed (h : ℕ) := 2^(2*h+4)
private def grow (n : ℕ) := 2^(3*(n+1)^2)
private def ceiling (h : ℕ) : ℕ → ℕ := Nat.rec (seed h) (fun _ a => grow a)

/-- A primitive-recursive bound on the state enumeration, uniform in the graph and input readers. -/
def stateBound (h : ℕ) := ceiling h h

theorem stateBound_computable : Computable stateBound := by
  have pw : Primrec₂ (fun a b : ℕ => a^b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have start : Primrec seed := pw.comp (Primrec.const 2)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 4))
  have step : Primrec grow := pw.comp (Primrec.const 2)
    (Primrec.nat_mul.comp (Primrec.const 3) (pw.comp (Primrec.nat_add.comp Primrec.id
      (Primrec.const 1)) (Primrec.const 2)))
  have h := Primrec.nat_rec' Primrec.id start (h:=fun (_ : ℕ) z => grow z.2)
    (step.comp₂ (Primrec.snd.comp₂ Primrec₂.right))
  exact h.to_comp

private theorem le_grow (x : ℕ) : x ≤ grow x := by
  apply le_trans _ (Nat.lt_two_pow_self (n:=3*(x+1)^2)).le
  nlinarith [Nat.zero_le (x^2)]

private theorem ceiling_mono (h : ℕ) : Monotone (ceiling h) :=
  monotone_nat_of_le_succ (fun i => le_grow (ceiling h i))

/-- Enlarging the formula and palette budget preserves the state bound. -/
theorem stateBound_mono : Monotone stateBound := by
  have growth : Monotone grow := by
    intro a b hab
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 3
      (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) 2))
  intro a b hab
  have base (j : ℕ) : ceiling a j ≤ ceiling b j := by
    induction j with
    | zero => exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hab) 4)
    | succ j prev => exact growth prev
  exact (base a).trans (ceiling_mono b hab)

private theorem seed_three (h : ℕ) : 3 ≤ seed h := by
  have b := Nat.pow_le_pow_right (show 0<2 by decide) (show 2 ≤ 2*h+4 by omega)
  unfold seed; omega

private theorem product_size {L B : Type} (A D : Automaton L B) :
    (A.intersect D).states.length = A.states.length*D.states.length := by
  simp [Automaton.intersect,List.length_flatMap,Function.comp_def]

private theorem bind_size {L : Type} {k : ℕ} (c : Alphabet k L) (s : Kind)
    (q : SetQuery (Join k) (L × Bool)) :
    ((bind c s q).compile.states.length) ≤ 2^(3*q.compile.states.length) := by
  unfold bind
  by_cases pt : s.point = true
  · rw [if_pos pt]
    simp only [SetQuery.compile,Automaton.project,List.length_map,List.length_sublists,product_size]
    simp [exactCount]
  · rw [if_neg pt]
    simp only [SetQuery.compile,Automaton.project,List.length_map,List.length_sublists]
    exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem modulo_size {L : Type} {k : ℕ} (c : Alphabet k L) (s : Kind) (a m j h : ℕ)
    (hm : m.bits.length ≤ h) : (modulo c s a m j).compile.states.length ≤ seed h := by
  unfold modulo
  by_cases ok : 2 ≤ m ∧ a < m ∧ j < c.depth s
  · rw [dif_pos ok]
    change (List.finRange m).length ≤ _
    rw [List.length_finRange]
    rw [Nat.size_eq_bits_len] at hm
    apply (Nat.lt_size_self m).le.trans
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [dif_neg ok]; exact seed_three h

private theorem bind_grow {k x : ℕ} {L : Type} (c : Alphabet k L) (s : Kind) (q : SetQuery (Join k) (L × Bool)) (hq : q.compile.states.length ≤ x) :
    (bind c s q).compile.states.length ≤ grow x := by
  apply (bind_size c s q).trans
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [Nat.zero_le (x^2)]

private theorem bound_at {L : Type} {k : ℕ} (φ : Formula) (c : Alphabet k L) (h : ℕ)
    (hk : k ≤ h) (hφ : φ.length ≤ h) : (query φ c).compile.states.length ≤ ceiling h (height φ) := by
  have simple : 2 ≤ seed h := (by omega : 2 ≤ 3).trans (seed_three h)
  have relb : 2^k*(2^k*2) ≤ seed h := by
    have eq : 2^k*(2^k*2) = 2^(k+k+1) := by rw [pow_succ,pow_add]; ring
    rw [eq]; exact Nat.pow_le_pow_right (by decide) (by omega)
  induction φ generalizing L with
  | ff | sp | eqgc => exact seed_three h
  | eqV | eqE | vpred | epred | memV | memE => exact simple
  | adj | inc =>
    change (recognizer _ _ _).states.length ≤ seed h
    rw [recognizer_size]; exact relb
  | cardV a m j | cardE a m j =>
    apply modulo_size c _ a m j h
    simp [Formula.length,Formula.encode,Formula.tag,ExponomialAssortment.FPTAS.encodeNat] at hφ
    omega
  | neg p ih =>
    have low : p.length ≤ h := by simp [Formula.length,Formula.encode,Formula.tag] at hφ ⊢; omega
    exact (ih c low).trans (le_grow _)
  | and p q ip iq =>
    have sub : p.length ≤ h ∧ q.length ≤ h := by
      simp [Formula.length,Formula.encode,Formula.tag] at hφ ⊢
      omega
    let x := ceiling h (max (height p) (height q))
    have pp : (query p c).compile.states.length ≤ x := (ip c sub.1).trans (ceiling_mono h (le_max_left _ _))
    have qq : (query q c).compile.states.length ≤ x := (iq c sub.2).trans (ceiling_mono h (le_max_right _ _))
    change ((query p c).compile.intersect (query q c).compile).states.length ≤ grow x
    rw [product_size]
    apply (Nat.mul_le_mul pp qq).trans
    apply le_trans _ (Nat.lt_two_pow_self (n:=3*(x+1)^2)).le
    nlinarith [Nat.zero_le (x^2)]
  | exV p ih | exE p ih | exVS p ih | exES p ih =>
    have low : p.length ≤ h := by
      simp [Formula.length,Formula.encode,Formula.tag] at hφ ⊢
      omega
    apply bind_grow
    exact ih _ low

theorem states_le {k : ℕ} {L : Type} (φ : Formula) (c : Alphabet k L) :
    (query φ c).compile.states.length ≤ stateBound (φ.length+k) :=
  (bound_at φ c _ (by omega) (by omega)).trans (ceiling_mono _ ((height_le φ).trans (by omega)))

private theorem map_nodes {L E B : Type} (t : Term E B) (v : E → L) :
    (t.mapLeaves v).nodes = t.nodes := by
  induction t with
  | leaf => rfl
  | node b l r il ir => simp [Term.mapLeaves,Term.nodes,il,ir]

/-- The same binary machine works for every ordinary CMSO2 formula on a supplied stream of
explicit automaton tables. Its time is linear in term nodes, with a computable factor in the
formula bits and number of colors. The input to this lemma is the compiled table stream. -/
theorem cmsO2_on_explicit_tables :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (f : ℕ → ℕ), Computable f ∧
      ∀ {k : ℕ} {L : Type} (I : Instance) (ρ : Env I.n) (c : Alphabet k L) (v : Entity I → L)
        (t : Term (Entity I) (Join k)) (φ : Formula), NoMetric φ → Reads I ρ c v → Legal I ρ →
        t.leafList.Nodup → (∀ e, e ∈ t.leafList) →
        (∀ x y, relation (c.color ∘ v) t x y ↔ graphRelation I (t.labelAt x) (t.labelAt y)) →
        ∃ bit : Bool, (bit = true ↔ Sat I ρ φ) ∧
          HMBinPacking.OutputsWithin M ((query φ c).compile.acceptingTables (t.mapLeaves v)).encode
            [bit] (f (φ.length+k)*(t.nodes+1)) := by
  obtain ⟨M,hM⟩ := Automaton.uniform_acceptance_machine
  refine ⟨M,fun h => 32*(stateBound h+1)^3,?_,?_⟩
  · have pw : Primrec₂ (fun a b : ℕ => a^b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
    exact Primrec.nat_mul.to_comp.comp (Computable.const 32) (pw.to_comp.comp
      (Primrec.nat_add.to_comp.comp stateBound_computable (Computable.const 1)) (Computable.const 3))
  · intro k L I ρ c v t φ hm hr hl hn hc rel
    let A := (query φ c).compile
    refine ⟨_,recognizes_CMSO_graph t hn hc rel φ hm hr hl,?_⟩
    obtain ⟨run⟩ := hM _ _ A (t.mapLeaves v)
    refine ⟨⟨⟨run.steps,run.evals_in_steps⟩,run.steps_le_m.trans ?_⟩⟩
    rw [map_nodes]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left
      (Nat.add_le_add_right (states_le φ c) 1) 3))

end MetricMSO.Incidence

end CourcelleIncidenceStateBound

section CourcelleDecompositionExpression

-- CourcelleDecompositionExpression
namespace MetricMSO.Incidence
open BinaryTreeAutomata BinaryTreeAutomata.Relational BinaryTreeAutomata.Relational.Layout
open Lax689794.GraphWords
open scoped Classical
noncomputable section

abbrev colorBudget (w : ℕ) := w+1 + 2^(w+1)*2^(w+1)+1

private lemma all_cuts {E : Type} [DecidableEq E] (R : E → E → Bool) (U : Finset E) (w : ℕ)
    (t : Term E Unit) (h : Partition.Every (fun xs => ∃ S, S.card ≤ w ∧ CutSeparator R U xs S) t) :
    HasBoundedSeparators R U w t := by
  induction t with
  | leaf => exact ⟨h,trivial⟩
  | node _ l r il ir => exact ⟨h.1,il h.2.1,ir h.2.2⟩

private theorem node_count {E B : Type} (t : Term E B) : t.nodes+1 = 2*t.leafList.length := by
  induction t with
  | leaf => rfl
  | node b l r il ir => simp only [Term.nodes,Term.leafList,List.length_append]; omega

/-- The partition tree and its relabeling from an explicit enumeration of the entities. -/
def compiledExpression (I : Instance) (D : List ℕ) (w : ℕ) (hn : 0<nodeCount D)
    (all : List (Entity I)) : Option (Term (Entity I) (Join (colorBudget w))) :=
  let root : Node D := ⟨nodeCount D-1,by omega⟩
  (Partition.forest all (homeAddress I D hn) (encodedParent D) root.val root).map
    (build (graphBits I) all.toFinset (w+1+2^(w+1)*2^(w+1)))

theorem compiledExpression_correct {I : Instance} [Nonempty (Entity I)] {D : List ℕ} {w : ℕ}
    (hd : NiceDecomposition I.G w D) (all : List (Entity I)) (unique : all.Nodup)
    (full : ∀ e, e∈all) :
    ∃ t : Term (Entity I) (Join (colorBudget w)), compiledExpression I D w hd.nonempty all = some t ∧
      t.leafList.Nodup ∧ (∀ e, e∈t.leafList) ∧
      (∀ x y, relation (fun _ => 0) t x y ↔ graphRelation I (t.labelAt x) (t.labelAt y)) ∧
      t.nodes+1 = 2*Fintype.card (Entity I) := by
  classical
  let home := encodedHomes hd
  let parent := encodedParent D
  obtain ⟨inc,edges⟩ := encodedParent_correct hd
  let R := graphBits I
  let U := (Finset.univ : Finset (Entity I))
  let ok := fun xs => ∃ S, S.card ≤ w+1 ∧ CutSeparator R U xs S
  have local_ok (b : Node D) (xs : List (Entity I)) (mask : ∀ e ∈ xs, home.addr e=b) : ok xs := by
    have sep := bag_separates hd home b (fun _ => false) (fun _ _ _ _ _ => rfl) xs U (by
      intro e away; simp; exact fun he => away (mask e he))
    exact ⟨_,sep.2,sep.1⟩
  have cluster_ok (i : ℕ) (hi : i<nodeCount D) (b : Node D) (xs : List (Entity I))
      (mask : ∀ e, e∈xs ↔ frontier parent i (home.addr e)=b) : ok xs := by
    let side := fun j => decide (frontier parent i j=b)
    have hs : Sides D b side := fun x y adj hx hy => frontier_side inc hi b x y hx hy (edges x y adj)
    have sep := bag_separates hd home b side hs xs U (by intro e _; simp [side,mask])
    exact ⟨_,sep.2,sep.1⟩
  obtain ⟨layout,hr,nd,cover,tree⟩ := Partition.partition_tree_at_root hd.nonempty all unique
    full home.addr parent inc ok local_ok cluster_ok
  have univ : layout.leafList.toFinset=U := by ext e; simp [U,cover]
  have sep := all_cuts R U (w+1) layout tree
  rw [← univ] at sep
  let h := w+1 + 2^(w+1)*2^(w+1)
  let t := build R layout.leafList.toFinset h layout
  obtain ⟨same,rep⟩ := build_represents R layout h (graphBits_loopless I) nd (fits_of_separators sep)
  have leaf : t.leafList = layout.leafList := same
  refine ⟨t,?_,leaf ▸ nd,fun e => leaf ▸ cover e,?_,?_⟩
  · have sameU : all.toFinset=U := by ext e; simp [U,full]
    change (Partition.forest all home.addr parent (nodeCount D-1) _).map _ = some t
    rw [hr]; simp only [Option.map_some]
    change some (build R all.toFinset h layout) = some (build R layout.leafList.toFinset h layout)
    rw [sameU,univ]
  · intro x y; exact (rep x y).trans (Iff.of_eq decide_eq_true_eq)
  · calc
      _ = 2*t.leafList.length := node_count t
      _ = _ := by rw [leaf,← List.toFinset_card_of_nodup nd,univ,Finset.card_univ]

/-- Convert a nice decomposition to a binary incidence expression, with one leaf per entity. -/
theorem incidence_term_of_nice {I : Instance} [Nonempty (Entity I)] {D : List ℕ} {w : ℕ}
    (hd : NiceDecomposition I.G w D) :
    ∃ t : Term (Entity I) (Join (colorBudget w)),
      t.leafList.Nodup ∧ (∀ e, e∈t.leafList) ∧
      (∀ x y, relation (fun _ => 0) t x y ↔ graphRelation I (t.labelAt x) (t.labelAt y)) ∧
      t.nodes+1 = 2*Fintype.card (Entity I) := by
  classical
  let U : Finset (Entity I) := Finset.univ
  obtain ⟨t,_,h⟩ := compiledExpression_correct hd U.toList U.nodup_toList (fun _ => by simp [U])
  exact ⟨t,h⟩

def publicReaders (colors : ℕ) (I : Instance) (ρ : Env I.n) : Alphabet (colors+1) (Entity I) where
  color _ := 0
  vertex := vertexFlag I
  vp j e := decide (vertexPredicate I j e)
  ep j e := decide (edgePredicate I j e)
  slot s j e := decide (e ∈ entry (field I ρ s) j)
  depth s := (field I ρ s).length

theorem publicReaders_spec (colors : ℕ) (I : Instance) (ρ : Env I.n) :
    Reads I ρ (publicReaders colors I ρ) id :=
  ⟨fun _ => rfl,fun _ _ => Iff.of_eq decide_eq_true_eq,fun _ _ => Iff.of_eq decide_eq_true_eq,
    fun _ _ _ => Iff.of_eq decide_eq_true_eq,fun _ => rfl⟩

/-- The same width-bounded expression works for every formula and every legal valuation. -/
theorem nice_cmsO2_representation {I : Instance} [Nonempty (Entity I)] {D : List ℕ} {w : ℕ}
    (hd : NiceDecomposition I.G w D) :
    ∃ t : Term (Entity I) (Join (colorBudget w)), t.nodes+1 = 2*Fintype.card (Entity I) ∧
      ∀ (φ : Formula) (ρ : Env I.n), NoMetric φ → Legal I ρ →
        let c := publicReaders (w+1+2^(w+1)*2^(w+1)) I ρ
        (query φ c).compile.accept ((query φ c).compile.eval (t.mapLeaves id)) = true ↔ Sat I ρ φ := by
  obtain ⟨t,hn,cover,rel,size⟩ := incidence_term_of_nice hd
  refine ⟨t,size,?_⟩
  intro φ ρ hm hl
  exact recognizes_CMSO_graph (c:=publicReaders (w+1+2^(w+1)*2^(w+1)) I ρ) (v:=id)
    t hn cover rel φ hm (publicReaders_spec _ I ρ) hl

end
end MetricMSO.Incidence

end CourcelleDecompositionExpression

section CourcelleAssignmentMasks

-- CourcelleAssignmentMasks
namespace MetricMSO

variable {I : Instance} {rV rE : ℕ}

private theorem maskLeft (P : Finset (MembershipItem I rV rE)) (i : Fin rV) (v : Fin I.n) :
    v ∈ (maskAssignment P).1 i ↔ Sum.inl (i,v) ∈ P := by classical simp [maskAssignment]

private theorem maskRight (P : Finset (MembershipItem I rV rE)) (i : Fin rE) (e : Sym2 (Fin I.n)) :
    e ∈ (maskAssignment P).2 i ↔ ∃ he : e ∈ I.G.edgeSet, Sum.inr (i,⟨e,he⟩) ∈ P := by
  classical
  simp only [maskAssignment,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨⟨e,he⟩,h,rfl⟩
    exact ⟨he,h⟩
  · rintro ⟨he,h⟩
    exact ⟨⟨e,he⟩,h,rfl⟩

theorem maskAssignment_legal (P : Finset (MembershipItem I rV rE)) : edgeLegal (maskAssignment P) := by
  intro i e h
  exact ((maskRight P i e).mp h).choose

private theorem left_roundtrip (A : Assignment I rV rE) (h : edgeLegal A) :
    maskAssignment (assignmentMask A) = A := by
  classical
  apply Prod.ext
  · funext i
    ext v
    simp [maskLeft,assignmentMask]
  · funext i
    ext e
    rw [maskRight]
    simp only [assignmentMask,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun ⟨_,hh⟩ => hh, fun hh => ⟨h i e hh,hh⟩⟩

private theorem right_roundtrip (P : Finset (MembershipItem I rV rE)) :
    assignmentMask (maskAssignment P) = P := by
  classical
  ext x
  rcases x with ⟨i,v⟩|⟨i,⟨e,he⟩⟩
  · simp [assignmentMask,maskLeft]
  · simp [assignmentMask,maskRight,he]

/-- Legal tuples of free sets correspond bijectively to Boolean inclusion choices on
tagged vertex and edge coordinates. -/
noncomputable def assignmentMaskEquiv (I : Instance) (rV rE : ℕ) :
    {A : Assignment I rV rE // edgeLegal A} ≃ Finset (MembershipItem I rV rE) where
  toFun A := assignmentMask A.val
  invFun P := ⟨maskAssignment P,maskAssignment_legal P⟩
  left_inv A := Subtype.ext (left_roundtrip _ A.property)
  right_inv := right_roundtrip

/-- The bijection preserves the signed additive objective exactly. -/
theorem weight_maskAssignment (w : Weights I rV rE) (P : Finset (MembershipItem I rV rE)) :
    weight w (maskAssignment P) = ∑ p ∈ P, itemWeight w p := by
  classical
  have all : P = Finset.univ.filter (fun x => x ∈ P) := by simp
  conv_rhs => rw [all]
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,weight,maskAssignment,Finset.sum_map,
    Function.Embedding.coe_subtype,Finset.sum_filter,itemWeight]

/-- Counting and optimization can use the same leaf assignments without counting
a second orientation of an undirected edge. -/
noncomputable def solutionMaskEquiv (I : Instance) (φ : Formula) (rV rE : ℕ) :
    ↥(Sol I φ rV rE) ≃ {P : Finset (MembershipItem I rV rE) // Sat I (maskAssignment P).toEnv φ} where
  toFun A := ⟨assignmentMask A.val, by
    rw [left_roundtrip A.val A.property.1]
    exact A.property.2⟩
  invFun P := ⟨maskAssignment P.val,maskAssignment_legal _,P.property⟩
  left_inv A := Subtype.ext (left_roundtrip _ A.property.1)
  right_inv P := Subtype.ext (right_roundtrip _)

theorem solution_masks_ncard (I : Instance) (φ : Formula) (rV rE : ℕ) :
    (Sol I φ rV rE).ncard =
      ({P : Finset (MembershipItem I rV rE) | Sat I (maskAssignment P).toEnv φ} : Set _).ncard := by
  exact Nat.card_congr (solutionMaskEquiv I φ rV rE)

end MetricMSO

end CourcelleAssignmentMasks

section CourcelleFreeSets

-- CourcelleFreeSets
namespace MetricMSO.Incidence
open BinaryTreeAutomata BinaryTreeAutomata.Relational BinaryTreeAutomata.ChoiceBits
open scoped Classical
noncomputable section

def fields (I : Instance) (rV rE : ℕ) : Entity I → List (MembershipItem I rV rE)
  | .inl a => (List.finRange rV).map fun i => Sum.inl (i,a)
  | .inr e => (List.finRange rE).map fun i => Sum.inr (i,e)

private def owner {I : Instance} {rV rE : ℕ} : MembershipItem I rV rE → Entity I
  | .inl (_,a) => .inl a
  | .inr (_,e) => .inr e

theorem fields_width (I : Instance) (rV rE : ℕ) (e : Entity I) :
    (fields I rV rE e).length ≤ rV+rE := by cases e <;> simp [fields] <;> omega

private theorem fields_owned {I : Instance} {rV rE : ℕ} {e : Entity I} {x : MembershipItem I rV rE}
    (h : x ∈ fields I rV rE e) : owner x=e := by
  cases e <;> obtain ⟨i,_,rfl⟩ := List.mem_map.mp h <;> rfl

private theorem fields_cover {I : Instance} {rV rE : ℕ} (x : MembershipItem I rV rE) :
    x ∈ fields I rV rE (owner x) := by
  rcases x with ⟨i,a⟩|⟨j,e⟩ <;> simp [fields,owner]

private theorem digits_items {E B X : Type} (xs : List X) :
    items (digits (E:=E) (B:=B) xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x :: items (digits (E:=E) (B:=B) xs) = x::xs
    rw [ih]

private theorem expanded_items {B E X : Type} (fs : E → List X) (t : Term E B) :
    items (expand fs t) = t.leafList.flatMap fs := by
  induction t with
  | leaf a =>
    change ((digits (E:=E) (B:=B) (fs a)).leafList ++ [none]).filterMap id = _
    simpa [items,List.filterMap_append,Term.leafList] using (digits_items (E:=E) (B:=B) (fs a))
  | node b l r il ir =>
    change ((expand fs l).leafList ++ (expand fs r).leafList).filterMap id = _
    simpa [items,List.filterMap_append,Term.leafList] using congrArg₂ List.append il ir

theorem coordinates {I : Instance} (rV rE : ℕ) {B : Type} (t : Term (Entity I) B)
    (hn : t.leafList.Nodup) (cover : ∀ e, e∈t.leafList) :
    (items (expand (fields I rV rE) t)).Nodup ∧
      ∀ x, x∈items (expand (fields I rV rE) t) := by
  rw [expanded_items]
  constructor
  · have nd (xs : List (Entity I)) (hi : xs.Nodup) : (xs.flatMap (fields I rV rE)).Nodup := by
      induction xs with
      | nil => simp
      | cons a xs ih =>
        rw [List.flatMap_cons,List.nodup_append]
        refine ⟨?_,ih hi.of_cons,?_⟩
        · cases a <;> apply List.Nodup.map _ (List.nodup_finRange _) <;> intro i j eq <;> simpa using eq
        · intro u hu v hv eq
          obtain ⟨b,hb,hv⟩ := List.mem_flatMap.mp hv
          have same := (fields_owned hu).symm.trans ((congrArg owner eq).trans (fields_owned hv))
          exact hi.notMem (same ▸ hb)
    exact nd _ hn
  · intro x; exact List.mem_flatMap.mpr ⟨owner x,cover _,fields_cover x⟩

private theorem test_number (xs : List Bool) (i : ℕ) :
    (number xs).testBit i = xs[i]?.getD false := by
  induction xs generalizing i with
  | nil => simp [number]
  | cons b xs ih =>
    cases i <;> simp [number,Nat.testBit_bit_zero,Nat.testBit_bit_succ,ih]

def maskReaders (numColors : ℕ) (I : Instance) (rV rE : ℕ) :
    Alphabet (numColors+1) (Entity I × ℕ) where
  color _ := 0
  vertex x := vertexFlag I x.1
  vp j x := decide (vertexPredicate I j x.1)
  ep j x := decide (edgePredicate I j x.1)
  slot s j x := match s,x.1 with
    | .vs,.inl _ => x.2.testBit j
    | .es,.inr _ => x.2.testBit j
    | _,_ => false
  depth | .v | .e => 0 | .vs => rV | .es => rE

def packMask {I : Instance} {rV rE : ℕ} (P : Finset (MembershipItem I rV rE)) (e : Entity I) :=
  (e,number ((fields I rV rE e).map (fun x => decide (x∈P))))

theorem reads_mask (numColors : ℕ) (I : Instance) (rV rE : ℕ) (P : Finset (MembershipItem I rV rE)) :
    Reads I (maskAssignment P).toEnv (maskReaders numColors I rV rE) (packMask P) := by
  classical
  refine ⟨fun _ => rfl,fun _ _ => Iff.of_eq decide_eq_true_eq,fun _ _ => Iff.of_eq decide_eq_true_eq,?_,?_⟩
  · intro s j e
    cases s <;> cases e <;>
      simp [maskReaders,packMask,test_number,fields,field,entry,Assignment.toEnv,maskAssignment,vertexSet,
        edgeSet,List.getElem?_ofFn,List.finRange,Function.Embedding.coe_subtype] <;>
      split_ifs <;> simp_all [Function.Embedding.coe_subtype]
  · intro s; cases s <;> simp [maskReaders,field,Assignment.toEnv]

theorem free_env_legal {I : Instance} {rV rE : ℕ} (P : Finset (MembershipItem I rV rE)) :
    Legal I (maskAssignment P).toEnv := by
  constructor
  · simp [Assignment.toEnv]
  · intro S hs d hd
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hs
    exact maskAssignment_legal P j d hd

end
end MetricMSO.Incidence

end CourcelleFreeSets

section CourcelleNumericReaders

-- CourcelleNumericReaders
namespace BinaryTreeAutomata.Numeric.Reader
open MetricMSO MetricMSO.Incidence
open BinaryTM2.Parameter
abbrev Word := List Bool
abbrev Seed := (ℕ × ℕ) × Bool × Word × Word
abbrev Env := Seed × List (ℕ × ℕ)

def sort : Kind → ℕ | .v => 0 | .e => 1 | .vs => 2 | .es => 3
def vert (s : ℕ) := decide (s=0) || decide (s=2)
def isPoint (s : ℕ) := decide (s<2)
def vflag (e : Env) := e.1.2.1
def rV (e : Env) := e.1.1.1
def rE (e : Env) := e.1.1.2
def predV (e : Env) (j : ℕ) := (e.1.2.2.1[j]?).getD false
def predE (e : Env) (j : ℕ) := (e.1.2.2.2[j]?).getD false
def baseDepth (e : Env) (s : ℕ) := if decide (s=2) then rV e else if decide (s=3) then rE e else 0
def depth (e : Env) (s : ℕ) := baseDepth e s + (e.2.filter (fun f => decide (f.1=s))).length
def typed (e : Env) (s : ℕ) := vflag e == vert s
def extend (e : Env) (s : ℕ) : Env := (e.1,(s,depth e s)::e.2)
def basis (e : Env) := 2^(rV e + rE e + 1 + e.2.length)
def locate (e : Env) (s j : ℕ) := e.2.findIdx fun f => decide (f=(s,j))
def slot (e : Env) (s j u : ℕ) :=
  let t := locate e s j
  if decide (t<e.2.length) then typed e s && u.testBit t
  else (decide (s=2) || decide (s=3)) && typed e s && (u / 2^e.2.length).testBit j

private theorem sort_inj : Function.Injective sort := by intro a b; cases a <;> cases b <;> decide
@[simp] theorem vert_sort (s : Kind) : vert (sort s) = s.vertex := by cases s <;> rfl
@[simp] theorem point_sort (s : Kind) : isPoint (sort s) = s.point := by cases s <;> rfl

theorem basis_extend (e : Env) (s : ℕ) : basis (extend e s) = 2*basis e := by
  change 2^(rV e+rE e+1+(e.2.length+1)) = 2*2^(rV e+rE e+1+e.2.length)
  rw [←Nat.add_assoc,pow_succ,Nat.mul_comm]

theorem depth_extend (e : Env) (s t : ℕ) :
    depth (extend e s) t = depth e t + (decide (t=s)).toNat := by
  by_cases h : s=t <;> simp [depth,extend,baseDepth,rV,rE,h,Ne.symm,List.filter_cons,Nat.add_assoc]

theorem slot_extend (e : Env) (s t j u : ℕ) :
    slot (extend e s) t j u =
    if t=s ∧ j=depth e s then typed e s && decide (u%2=1) else slot e t j (u/2) := by
  by_cases eq : t=s ∧ j=depth e s
  · obtain ⟨rfl,rfl⟩ := eq
    simp [extend,slot,locate,typed,vflag,List.findIdx_cons]
  · have ne : (s,depth e s) ≠ (t,j) := by simpa [Prod.mk.injEq,eq_comm] using eq
    have loc : locate (extend e s) t j = locate e t j + 1 := by simp [locate,extend,List.findIdx_cons,ne]
    rw [if_neg eq]
    unfold slot
    rw [loc]
    simp only [extend,List.length_cons,Nat.add_lt_add_iff_right,decide_eq_true_eq]
    split
    · rw [Nat.testBit_succ]; rfl
    · rw [Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm (2^e.2.length) 2]; rfl

variable {L : Type} {k : ℕ}
structure Agrees (e : Env) (c : Alphabet k L) (lab : ℕ → L) (cap : ℕ) : Prop where
  color : ∀ i, (c.color (lab i)).val=0
  vertex : ∀ i, vflag e = c.vertex (lab i)
  vp : ∀ j<cap, ∀ i, predV e j = c.vp j (lab i)
  ep : ∀ j<cap, ∀ i, predE e j = c.ep j (lab i)
  field : ∀ s j i, slot e (sort s) j i = c.slot s j (lab i)
  levels : ∀ s, depth e (sort s) = c.depth s

theorem Agrees.typeAt {e : Env} {c : Alphabet k L} {lab : ℕ → L} {cap : ℕ} (a : Agrees e c lab cap)
    (s : Kind) (i : ℕ) : typed e (sort s) = c.typed s (lab i) := by
  simp only [typed,vert_sort,Alphabet.typed,a.vertex i]

def double {A : Type} (lab : ℕ → A) (i : ℕ) := (lab (i/2),decide (i%2=1))

theorem Agrees.more {e : Env} {c : Alphabet k L} {lab : ℕ → L} {cap : ℕ}
    (a : Agrees e c lab cap) (s : Kind) :
    Agrees (extend e (sort s)) (c.extend s) (double lab) cap := by
  refine ⟨fun i => a.color (i/2),fun i => a.vertex (i/2),fun j hj i => a.vp j hj (i/2),
    fun j hj i => a.ep j hj (i/2),?_,?_⟩
  · intro t j u
    rw [slot_extend]
    simp only [sort_inj.eq_iff,a.levels,a.typeAt s (u/2),a.field,Alphabet.extend,double]
  · intro t; simp [depth_extend,sort_inj.eq_iff,a.levels,Alphabet.extend]

open Classical in
theorem initial (m : ℕ) (I : Instance) (r d : ℕ) (a : Entity I) (v ed : Word) (cap : ℕ)
    (pv : ∀ j<cap, (v[j]?).getD false = decide (vertexPredicate I j a))
    (pe : ∀ j<cap, (ed[j]?).getD false = decide (edgePredicate I j a)) :
    Agrees (((r,d),vertexFlag I a,v,ed),[]) (maskReaders m I r d) (fun i => (a,i)) cap := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun j hj _ => pv j hj,fun j hj _ => pe j hj,?_,?_⟩
  · intro s j i; cases s <;> cases a <;> simp [slot,locate,typed,vflag,vert,sort,maskReaders,vertexFlag]
  · intro s; cases s <;> rfl

variable {X : Type} [Primcodable X]
@[fun_prop] theorem prTest {u i : X → ℕ} (hu : Primrec u) (hi : Primrec i) :
    Primrec (fun x => (u x).testBit (i x)) := by simp_rw [Nat.testBit_eq_decide_div_mod_eq]; fun_prop
@[fun_prop] theorem prBasis : Primrec basis := by unfold basis rV rE; fun_prop
@[fun_prop] theorem prVp {e : X → Env} {j : X → ℕ} (he : Primrec e) (hj : Primrec j) :
    Primrec (fun x => predV (e x) (j x)) := by unfold predV; fun_prop
@[fun_prop] theorem prEp {e : X → Env} {j : X → ℕ} (he : Primrec e) (hj : Primrec j) :
    Primrec (fun x => predE (e x) (j x)) := by unfold predE; fun_prop
@[fun_prop] theorem prDepth {e : X → Env} {s : X → ℕ} (he : Primrec e) (hs : Primrec s) :
    Primrec (fun x => depth (e x) (s x)) := by unfold depth baseDepth rV rE; fun_prop
@[fun_prop] theorem prExtend {e : X → Env} {s : X → ℕ} (he : Primrec e) (hs : Primrec s) :
    Primrec (fun x => extend (e x) (s x)) := by unfold extend; fun_prop
@[fun_prop] theorem prTyped {e : X → Env} {s : X → ℕ} (he : Primrec e) (hs : Primrec s) :
    Primrec (fun x => typed (e x) (s x)) := by
  have be : Primrec₂ (fun x y : Bool => x==y) := Primrec.dom_bool₂ _
  exact be.comp (by unfold vflag;fun_prop) (by unfold vert;fun_prop)
@[fun_prop] theorem prLocate {e : X → Env} {s j : X → ℕ} (he : Primrec e) (hs : Primrec s) (hj : Primrec j) :
    Primrec (fun x => locate (e x) (s x) (j x)) := by
  unfold locate; apply Primrec.list_findIdx
  · fun_prop
  · change Primrec (fun z : X × (ℕ × ℕ) => decide (z.2=(s z.1,j z.1)))
    fun_prop
@[fun_prop] theorem prSlot {e : X → Env} {s j u : X → ℕ} (he : Primrec e) (hs : Primrec s)
    (hj : Primrec j) (hu : Primrec u) : Primrec (fun x => slot (e x) (s x) (j x) (u x)) := by
  unfold slot; fun_prop

end BinaryTreeAutomata.Numeric.Reader

end CourcelleNumericReaders

section CourcelleFormulaReader

-- CourcelleFormulaReader
namespace MetricMSO.Compiler.Syntax
open OAI.ExactQuantumFactoring.BitStackProgram
open ExponomialAssortment.FPTAS (encodeNat)

namespace FileLocalCourcelleFormulaReaderbits
abbrev bits := (id : Word → Word)
end FileLocalCourcelleFormulaReaderbits
open FileLocalCourcelleFormulaReaderbits (bits)
def kind : Formula → ℕ
  | .ff => 0
  | .adj _ _ => 1
  | .eqV _ _ => 2
  | .eqE _ _ => 3
  | .inc _ _ => 4
  | .memV _ _ => 5
  | .memE _ _ => 6
  | .vpred _ _ => 7
  | .epred _ _ => 8
  | .cardV _ _ _ => 9
  | .cardE _ _ _ => 10
  | .sp _ _ _ => 11
  | .eqgc _ _ _ _ _ => 12
  | .neg _ => 13
  | .and _ _ => 14
  | .exV _ => 15
  | .exE _ => 16
  | .exVS _ => 17
  | .exES _ => 18

def numbers : Formula → List ℕ
  | .adj x y | .eqV x y | .eqE x y | .inc x y | .memV x y | .memE x y |
    .vpred x y | .epred x y => [x,y]
  | .cardV a b c | .cardE a b c | .sp a b c => [a,b,c]
  | .eqgc a b c d e => [a,b,c,d,e]
  | _ => []

def children : Formula → List Formula
  | .neg p | .exV p | .exE p | .exVS p | .exES p => [p]
  | .and p q => [p,q]
  | _ => []

private def numericArity : ℕ → ℕ
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => 2
  | 9 | 10 | 11 => 3
  | 12 => 5
  | _ => 0

private def degree : ℕ → ℕ
  | 13 | 15 | 16 | 17 | 18 => 1
  | 14 => 2
  | _ => 0

def headWire (φ : Formula) := Formula.tag (kind φ) ++ (numbers φ).flatMap encodeNat

theorem head_children (φ : Formula) : φ.encode = headWire φ ++ (children φ).flatMap Formula.encode := by
  cases φ <;> simp [Formula.encode,headWire,kind,numbers,children,List.append_assoc]

private def low : ℕ → Word → ℕ
  | 0,_ => 0
  | n+1,w => if w.headD false then 2*low n w.tail+1 else 2*low n w.tail

/-- Compile a finite lookup on a fixed number of little-endian input bits. -/
private noncomputable def readBits {B : Type} (e : B → Word) (n : ℕ) (f : ℕ → B) :
    Procedure bits e (fun w => f (low n w)) := by
  induction n generalizing f with
  | zero => exact Procedure.constant bits e (f 0)
  | succ n ih =>
    let z := (ih (fun i => f (2*i))).comp Procedure.tail
    let o := (ih (fun i => f (2*i+1))).comp Procedure.tail
    exact (Procedure.conditional Procedure.head o z).congrFun (by
      intro w; cases w with
      | nil => rfl
      | cons b w => cases b <;> rfl)

private theorem codeInfo (φ : Formula) :
    numericArity (low 5 (Formula.tag (kind φ))) = (numbers φ).length ∧
    degree (low 5 (Formula.tag (kind φ))) = (children φ).length := by
  cases φ <;> simp only [kind,numbers,children,List.length_cons,List.length_nil] <;> decide

private abbrev input (x : Formula × Word) := headWire x.1 ++ x.2

/-- Read one constructor, consume exactly its numeric fields and return its number of children. -/
noncomputable def readHead : Procedure input (prodCode Nat.bits bits)
    (fun x => ((children x.1).length,x.2)) := by
  let src := (Procedure.identity bits).precompose input
  let cut := Compiled.Header.takeDrop.comp ((Procedure.constant input Nat.bits 5).pair src)
  let tag : Procedure input bits (fun x => Formula.tag (kind x.1)) :=
    ((Procedure.first bits bits).comp cut).congrFun (fun x => by
      have h : (Formula.tag (kind x.1)).length = 5 := by simp [Formula.tag]
      change (headWire x.1 ++ x.2).take 5 = _
      simp only [headWire,List.append_assoc]; rw [←h,List.take_left])
  let suffixP : Procedure input bits (fun x => (numbers x.1).flatMap encodeNat ++ x.2) :=
    ((Procedure.second bits bits).comp cut).congrFun (fun x => by
      have h : (Formula.tag (kind x.1)).length = 5 := by simp [Formula.tag]
      change (headWire x.1 ++ x.2).drop 5 = _
      simp only [headWire,List.append_assoc]; rw [←h,List.drop_left])
  let a := ((readBits Nat.bits 5 numericArity).comp tag).congrFun (fun x => (codeInfo x.1).1)
  let child := ((readBits Nat.bits 5 degree).comp tag).congrFun (fun x => (codeInfo x.1).2)
  let put := BinaryTM2.self_delimiting_arithmetic_codecs.1.2.some
  let dataP := put.comp (a.pair suffixP)
  let typed : Procedure input (fun y : List ℕ × Word => BinaryDelimitedList.flat encodeNat y.1 ++ y.2)
      (fun x => (numbers x.1,x.2)) := dataP.result (fun _ => by simp [BinaryDelimitedList.flat,List.append_assoc,Function.comp_def])
  let next := BinaryDelimitedList.parseFlat encodeNat Nat.bits 0 (fun n => by simp [encodeNat])
    BinaryTM2.self_delimiting_arithmetic_codecs.1.1.some
  exact child.pair ((Procedure.second (BinaryDelimitedList.encode Nat.bits) bits).comp (next.comp typed))

end MetricMSO.Compiler.Syntax

end CourcelleFormulaReader

section CourcelleSyntaxCodes

-- CourcelleSyntaxCodes
namespace MetricMSO.Compiler.Syntax.Code
open OAI.ExactQuantumFactoring.BitStackProgram
open ExponomialAssortment.FPTAS (encodeNat)
open BinaryTM2.Parameter
abbrev Token := ℕ × List ℕ

def val (w : Word) := w.foldr Nat.bit 0

@[fun_prop] theorem val_pr : Primrec val := by unfold val; fun_prop

theorem val_bits (n : ℕ) : val n.bits = n := by
  have h (w : Word) : val w = binaryValue w := by
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp [val,binaryValue,Nat.bit_val] at *
                     all_goals omega
  exact (h _).trans (binaryValue_bits n)

def readNum (w : Word) : ℕ × Word :=
  let k := (w.takeWhile id).length
  let u := w.drop (k+1)
  (val (u.take k),u.drop k)

@[fun_prop] theorem readNum_pr : Primrec readNum := by
  have hf : Primrec (List.takeWhile (id : Bool → Bool)) := Primrec.list_takeWhile Primrec.id
  unfold readNum; fun_prop

private theorem unaryPrefix (n : ℕ) (w : Word) :
    ((List.replicate n true)++false::w).takeWhile id = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih]

theorem read_num (x : ℕ) (w : Word) : readNum (encodeNat x++w) = (x,w) := by
  simp only [encodeNat,List.append_assoc,List.singleton_append,List.cons_append,readNum,unaryPrefix,List.length_replicate]
  have h (n : ℕ) (u : Word) : (List.replicate n true ++ false::u).drop (n+1) = u := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ] using ih
  rw [h,List.nil_append,List.take_left,List.drop_left,val_bits]

def arity (j : ℕ) := if decide (1≤j) && decide (j≤8) then 2 else
  if decide (9≤j) && decide (j≤11) then 3 else if decide (j=12) then 5 else 0

def deg (j : ℕ) := if decide (j=14) then 2 else
  if decide (13≤j) && decide (j≤18) then 1 else 0

@[fun_prop] theorem arity_pr : Primrec arity := by unfold arity; fun_prop
@[fun_prop] theorem deg_pr : Primrec deg := by unfold deg; fun_prop

def many : ℕ → Word → List ℕ × Word
  | 0, w => ([],w)
  | k+1,w =>
    let z := readNum w
    let u := many k z.2
    (z.1::u.1,u.2)

private theorem many_pr_fixed (k : ℕ) : Primrec (many k) := by
  induction k with
  | zero => change Primrec (fun w : Word => (([] : List ℕ),w)); fun_prop
  | succ k ih =>
    change Primrec (fun w : Word => ((readNum w).1::(many k (readNum w).2).1,(many k (readNum w).2).2))
    fun_prop

def header (w : Word) : Token × Word :=
  let j := val (w.take 5)
  let raw := w.drop 5
  let z := if decide (arity j=2) then many 2 raw else if decide (arity j=3) then many 3 raw
      else if decide (arity j=5) then many 5 raw else many 0 raw
  ((j,z.1),z.2)

@[fun_prop] theorem header_pr : Primrec header := by
  have h0 := many_pr_fixed 0
  have h2 := many_pr_fixed 2
  have h3 := many_pr_fixed 3
  have h5 := many_pr_fixed 5
  unfold header; fun_prop

private theorem read_many (xs : List ℕ) (w : Word) :
    many xs.length (xs.flatMap encodeNat++w) = (xs,w) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [many,List.append_assoc,read_num,ih]

private theorem val_tag (φ : Formula) : val (Formula.tag (kind φ)) = kind φ := by
  cases φ <;> simp only [kind] <;> decide

theorem header_correct (φ : Formula) (w : Word) :
    header (headWire φ++w) = ((kind φ,numbers φ),w) := by
  have len : (Formula.tag (kind φ)).length = 5 := by simp [Formula.tag]
  simp only [header,headWire,List.append_assoc,←len,List.take_left,List.drop_left,val_tag]
  have eq := read_many (numbers φ) w
  cases φ <;> first | exact congrArg (fun z : List ℕ × Word => ((_,z.1),z.2)) eq | rfl

private theorem many_length (n : ℕ) (w : Word) : (many n w).2.length ≤ w.length := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    apply (ih (readNum w).2).trans
    simp [readNum]

private theorem shorter (w : Word) (h : w ≠ []) : (header w).2.length < w.length := by
  have lt : (w.drop 5).length < w.length := by
    simp only [List.length_drop]; have := List.length_pos_iff.mpr h; omega
  unfold header
  dsimp only
  split_ifs <;> exact (many_length _ _).trans_lt lt

def scan (w : Word) : List Token :=
  if h : w=[] then [] else (header w).1 :: scan (header w).2
termination_by w.length
decreasing_by exact shorter _ h

@[fun_prop] theorem scan_pr : Primrec scan := by
  let children := fun w : Word => if decide (w=[]) then [] else [(header w).2]
  let step := fun (w : Word) (l : List (List Token)) =>
    some (if decide (w=[]) then [] else (header w).1::(l[0]?).getD [])
  apply Primrec.nat_omega_rec' scan (m:=List.length) (l:=children) (g:=step) (by fun_prop)
  · unfold children; fun_prop
  · change Primrec (fun p : Word × List (List Token) => step p.1 p.2)
    unfold step; fun_prop
  · intro w u hu; by_cases h : w=[]
    · simp [children,h] at hu
    · have e : u=(header w).2 := by simpa [children,h] using hu
      subst u; exact shorter _ h
  · intro w; rw [scan]; by_cases h : w=[] <;> simp [step,children,h]

def tokens : Formula → List Token
  | p@(.neg x) | p@(.exV x) | p@(.exE x) | p@(.exVS x) | p@(.exES x) =>
    (kind p,numbers p)::tokens x
  | p@(.and x y) => (kind p,numbers p)::(tokens x++tokens y)
  | p => [(kind p,numbers p)]

theorem scan_encoded (φ : Formula) (w : Word) : scan (φ.encode++w) = tokens φ ++ scan w := by
  have step (p : Formula) (u : Word) : scan (p.encode++u) =
      (kind p,numbers p)::scan ((children p).flatMap Formula.encode++u) := by
    have ne : headWire p ++ ((children p).flatMap Formula.encode++u) ≠ [] := by simp [headWire,Formula.tag]
    rw [head_children p,List.append_assoc,scan,dif_neg ne,header_correct]
  induction φ generalizing w <;> rw [step] <;> clear step <;>
    simp [tokens,children,List.append_assoc, *]

/-- Natural syntax tree. Both child codes are strictly smaller than their parent. -/
def node (t : Token) (a b : ℕ) := Nat.pair t.1 (Nat.pair (Encodable.encode t.2) (Nat.pair a b))+1
def put (t : Token) (s : List ℕ) : List ℕ :=
  let d := deg t.1
  node t (if decide (1≤d) then (s[0]?).getD 0 else 0)
    (if decide (d=2) then (s[1]?).getD 0 else 0) :: s.drop d
def tree : Formula → ℕ
  | p@(.neg x) | p@(.exV x) | p@(.exE x) | p@(.exVS x) | p@(.exES x) =>
    node (kind p,numbers p) (tree x) 0
  | p@(.and x y) => node (kind p,numbers p) (tree x) (tree y)
  | p => node (kind p,numbers p) 0 0

theorem put_tokens (φ : Formula) (s : List ℕ) : (tokens φ).foldr put s = tree φ :: s := by
  induction φ generalizing s <;> simp [tokens,tree,put,List.foldr_append,kind,deg, *]

def parse (w : Word) : ℕ := (((scan w).foldr put [])[0]?).getD 0

@[fun_prop] theorem parse_pr : Primrec parse := by
  unfold parse
  have putp : Primrec (fun p : Token × List ℕ => put p.1 p.2) := by unfold put node; fun_prop
  have fold : Primrec (fun w : Word => (scan w).foldr put []) :=
    PR.foldrCtx (f:=fun _ => put) scan_pr (Primrec.const []) (putp.comp Primrec.snd)
  fun_prop

theorem parse_encoded (φ : Formula) : parse φ.encode = tree φ := by
  have eq := scan_encoded φ []
  have nil : scan []=[] := by rw [scan]; simp
  simp only [List.append_nil,nil] at eq
  simp [parse,eq,put_tokens]

end MetricMSO.Compiler.Syntax.Code

end CourcelleSyntaxCodes

section CourcelleSyntaxFold

-- CourcelleSyntaxFold
namespace MetricMSO.Compiler.Syntax.Code

def tag (t : ℕ) := (t-1).unpair.1
def args (t : ℕ) := (Encodable.decode (α:=List ℕ) (t-1).unpair.2.unpair.1).getD []
def sons (t : ℕ) := (t-1).unpair.2.unpair.2.unpair

@[simp] theorem tag_node (t : Token) (a b : ℕ) : tag (node t a b) = t.1 := by simp [tag,node]
@[simp] theorem args_node (t : Token) (a b : ℕ) : args (node t a b) = t.2 := by simp [args,node]
@[simp] theorem sons_node (t : Token) (a b : ℕ) : sons (node t a b) = (a,b) := by simp [sons,node]

private theorem sons_lt {t : ℕ} (h : t≠0) : (sons t).1 < t ∧ (sons t).2 < t := by
  have h1 := Nat.unpair_right_le (t-1)
  have h2 := Nat.unpair_right_le (t-1).unpair.2
  have h3 := Nat.unpair_left_le (t-1).unpair.2.unpair.2
  have h4 := Nat.unpair_right_le (t-1).unpair.2.unpair.2
  unfold sons; omega

variable {E R : Type} [Primcodable E] [Primcodable R]
variable (base : E → R) (down : ℕ → E → E) (step : Token → E → R → R → R)
private def leftReq (z : ℕ × E) := ((sons z.1).1,down (tag z.1) z.2)
private def rightReq (z : ℕ × E) := ((sons z.1).2,z.2)

def fold (z : ℕ × E) : R :=
  if h : z.1=0 then base z.2 else
    step (tag z.1,args z.1) z.2 (fold (leftReq down z)) (fold (rightReq z))
termination_by z.1
decreasing_by
  · exact (sons_lt h).1
  · exact (sons_lt h).2

theorem fold_node (t : Token) (a b : ℕ) (e : E) :
    fold base down step (node t a b,e) = step t e
      (fold base down step (a,down t.1 e)) (fold base down step (b,e)) := by
  rw [fold]; simp [show node t a b ≠ 0 by simp [node],leftReq,rightReq]

/-- A single primitive-recursive evaluator may change its environment on descent. -/
theorem fold_pr (pb : Primrec base) (pd : Primrec (fun z : ℕ × E => down z.1 z.2))
    (ps : Primrec (fun z : Token × E × R × R => step z.1 z.2.1 z.2.2.1 z.2.2.2)) :
    Primrec (fold base down step) := by
  have pt : Primrec tag := by unfold tag; fun_prop
  have pn : Primrec args := by unfold args; fun_prop
  have pc : Primrec sons := by unfold sons; fun_prop
  have pl : Primrec (leftReq down) := by
    exact ((Primrec.fst.comp pc).comp Primrec.fst).pair (pd.comp ((pt.comp Primrec.fst).pair Primrec.snd))
  have pr : Primrec (@rightReq E) := ((Primrec.snd.comp pc).comp Primrec.fst).pair Primrec.snd
  let deps := fun z : ℕ × E => if decide (z.1=0) then [] else [leftReq down z,rightReq z]
  let join := fun (z : ℕ × E) (l : List R) => some (if decide (z.1=0) then base z.2 else
    step (tag z.1,args z.1) z.2 ((l[0]?).getD (base z.2)) ((l[1]?).getD (base z.2)))
  apply Primrec.nat_omega_rec' (fold base down step) (m:=Prod.fst) (l:=deps) (g:=join) Primrec.fst
  · unfold deps; fun_prop
  · change Primrec (fun p : (ℕ × E) × List R => join p.1 p.2)
    unfold join
    apply BinaryTM2.Parameter.PR.someP
    apply BinaryTM2.Parameter.PR.cond
    · fun_prop
    · fun_prop
    · let input := fun x : (ℕ × E) × List R => ((tag x.1.1,args x.1.1),x.1.2,
        (x.2[0]?).getD (base x.1.2),(x.2[1]?).getD (base x.1.2))
      exact ps.comp (show Primrec input by unfold input; fun_prop)
  · intro z u hu; by_cases h : z.1=0
    · simp [deps,h] at hu
    · have hmem : u=leftReq down z ∨ u=rightReq z := by simpa [deps,h] using hu
      rcases hmem with rfl|rfl
      · exact (sons_lt h).1
      · exact (sons_lt h).2
  · intro z; rw [fold]; by_cases h : z.1=0 <;> simp [deps,join,h]

end MetricMSO.Compiler.Syntax.Code

end CourcelleSyntaxFold

section CourcelleNumericQuery

-- CourcelleNumericQuery
namespace BinaryTreeAutomata.Numeric
open MetricMSO MetricMSO.Incidence MetricMSO.Compiler
open MetricMSO.Compiler.LayoutTape
open BinaryTM2.Parameter
abbrev Context := (ℕ × Table) × Reader.Env

def sample (n : ℕ) (p : ℕ → Bool) := (List.range n).map p
theorem mark_sample (n : ℕ) (p : ℕ → Bool) {i : ℕ} (hi : i<n) : mark (sample n p) i = p i := by
  simp [mark,sample,hi]

def selectBit (e : Reader.Env) (s j u : ℕ) :=
  if decide (s=4) then Reader.predV e j else if decide (s=5) then Reader.predE e j else Reader.slot e s j u

def both (c : Context) (s t i j : ℕ) := neg (counter (Reader.basis c.2) 0
  (sample (Reader.basis c.2) fun u => selectBit c.2 s i u && selectBit c.2 t j u))

def pairTestData (c : Context) (s t i j : ℕ) := relationData c.1.1 (Reader.basis c.2) 0
  (sample (Reader.basis c.2) (Reader.slot c.2 s i)) (sample (Reader.basis c.2) (Reader.slot c.2 t j)) c.1.2

def falseData (e : Reader.Env) := counter (Reader.basis e) 1 []

def modData (c : Context) (s a m j : ℕ) :=
  if decide (2 ≤ m) && decide (a < m) && decide (j<Reader.depth c.2 s)
  then Numeric.residue (Reader.basis c.2) a m (sample (Reader.basis c.2) (Reader.slot c.2 s j))
  else falseData c.2

def bindData (c : Context) (s : ℕ) (v : Data) :=
  let n := Reader.basis c.2
  let marks := sample (2*n) (fun i => Reader.typed c.2 s && decide (i%2=1))
  if Reader.isPoint s then powerset n (product (2*n) (counter (2*n) 1 marks) v) else powerset n v

def down (j : ℕ) (c : Context) : Context :=
  if decide (15≤j) then (c.1,Reader.extend c.2 (j-15)) else c

def stepData (t : Syntax.Code.Token) (c : Context) (l r : Data) : Data :=
  let a := (t.2[0]?).getD 0
  let b := (t.2[1]?).getD 0
  let j := (t.2[2]?).getD 0
  let no := falseData c.2
  let atoms := [no, pairTestData c 0 0 a b, both c 0 0 a b, both c 1 1 a b,
    pairTestData c 1 0 a b, both c 0 2 a b, both c 1 3 a b, both c 0 4 b a, both c 1 5 b a,
    modData c 2 a b j,modData c 3 a b j,no,no,neg l,product (Reader.basis c.2) l r,
    bindData c 0 l,bindData c 1 l,bindData c 2 l,bindData c 3 l]
  (atoms[t.1]?).getD no

def compile := Syntax.Code.fold (fun c : Context => falseData c.2) down stepData

variable {X : Type} [Primcodable X]
@[fun_prop] theorem prSample {n : X → ℕ} {p : X → ℕ → Bool} (hn : Primrec n)
    (hp : Primrec (fun z : X × ℕ => p z.1 z.2)) : Primrec (fun x => sample (n x) (p x)) :=
  PR.mapCtx (Primrec.list_range.comp hn) hp
@[fun_prop] theorem prSelectBit {e : X → Reader.Env} {s j u : X → ℕ}
    (he : Primrec e) (hs : Primrec s) (hj : Primrec j) (hu : Primrec u) :
    Primrec (fun x => selectBit (e x) (s x) (j x) (u x)) := by unfold selectBit; fun_prop
@[fun_prop] theorem prBoth {c : X → Context} {s t i j : X → ℕ} (hc : Primrec c)
    (hs : Primrec s) (ht : Primrec t) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun x => both (c x) (s x) (t x) (i x) (j x)) := by unfold both;fun_prop
@[fun_prop] theorem prPairTest {c : X → Context} {s t i j : X → ℕ} (hc : Primrec c)
    (hs : Primrec s) (ht : Primrec t) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun x => pairTestData (c x) (s x) (t x) (i x) (j x)) := by unfold pairTestData;fun_prop
@[fun_prop] theorem prFalse : Primrec falseData := by unfold falseData; fun_prop
@[fun_prop] theorem prMod {c : X → Context} {s a m j : X → ℕ} (hc : Primrec c)
    (hs : Primrec s) (ha : Primrec a) (hm : Primrec m) (hj : Primrec j) :
    Primrec (fun x => modData (c x) (s x) (a x) (m x) (j x)) := by unfold modData;fun_prop
@[fun_prop] theorem prBind {c : X → Context} {s : X → ℕ} {v : X → Data} (hc : Primrec c)
    (hs : Primrec s) (hv : Primrec v) :
    Primrec (fun x => bindData (c x) (s x) (v x)) := by unfold bindData Reader.isPoint;fun_prop

theorem compile_pr : Primrec compile := by
  apply Syntax.Code.fold_pr
  · fun_prop
  · unfold down; fun_prop
  · unfold stepData; fun_prop

end BinaryTreeAutomata.Numeric

end CourcelleNumericQuery

section CourcelleNumericQueryCorrect

-- CourcelleNumericQueryCorrect
namespace BinaryTreeAutomata.Numeric
open MetricMSO MetricMSO.Incidence MetricMSO.Compiler
open MetricMSO.Compiler.LayoutTape
open Relational
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

abbrev Has {L B : Type} (d : Data) (A : Automaton L B) (lab : ℕ → L) (op : B) (n : ℕ) :=
  ∃ enc : A.State → ℕ, Represents d A lab op n enc

variable {L : Type} {k : ℕ} {op : Join k} {e : Reader.Env} {c : Alphabet k L} {lab : ℕ → L}
private abbrev ctx (op : Join k) (e : Reader.Env) : Context := ((k,tableOf op),e)
private theorem false_rep (e : Reader.Env) (lab : ℕ → L) (op : Join k) :
    Has (falseData e) (never : SetQuery (Join k) L).compile lab op (Reader.basis e) :=
  ⟨_,counter_rep _ 1 [] lab op (fun _ => false) (fun i _ => by simp [mark])⟩

private theorem together_rep (s t i j : ℕ) (p q : L → Bool)
    (hp : ∀ u, selectBit e s i u = p (lab u)) (hq : ∀ u, selectBit e t j u = q (lab u)) :
    Has (both (ctx op e) s t i j) (together (B:=Join k) p q).compile lab op (Reader.basis e) := by
  refine ⟨_,(counter_rep _ 0 _ lab op (fun v => p v && q v) ?_).neg⟩
  intro u hu; rw [mark_sample _ _ hu,hp,hq]

private theorem relation_ok (s t : Kind) (i j cap : ℕ) (a : Reader.Agrees e c lab cap) :
    Has (pairTestData (ctx op e) (Reader.sort s) (Reader.sort t) i j)
      (pairTest c (c.slot s i) (c.slot t j)).compile lab op (Reader.basis e) := by
  refine ⟨_,relation_rep c.color _ _ op lab _ 0 _ _ (fun u _ => a.color u) ?_ ?_⟩
  · intro u hu; rw [mark_sample _ _ hu,a.field]
  · intro u hu; rw [mark_sample _ _ hu,a.field]

private theorem modulo_rep (s : Kind) (v m j cap : ℕ) (a : Reader.Agrees e c lab cap) :
    Has (modData (ctx op e) (Reader.sort s) v m j) (modulo c s v m j).compile lab op (Reader.basis e) := by
  unfold modData modulo
  change Has (if decide (2 ≤ m) && decide (v < m) && decide (j<Reader.depth e (Reader.sort s)) then _ else _) _ _ _ _
  rw [a.levels]
  by_cases h : 2 ≤ m ∧ v < m ∧ j<c.depth s
  · simp only [h.1,h.2.1,h.2.2,decide_true,Bool.and_self,if_true,dif_pos h,SetQuery.compile]
    refine ⟨_,residue_rep _ _ _ (by omega) _ lab op (c.slot s j) ?_⟩
    intro u hu; rw [mark_sample _ _ hu,a.field]
  · have no : (decide (2 ≤ m) && decide (v < m) && decide (j<c.depth s))=false := by simp_all
    rw [no,dif_neg h]; exact false_rep _ _ _

private theorem bind_rep (s : Kind) (v : Data) (q : SetQuery (Join k) (L × Bool)) (cap : ℕ)
    (a : Reader.Agrees e c lab cap)
    (p : Has v q.compile (Reader.double lab) op (Reader.basis (Reader.extend e (Reader.sort s)))) :
    Has (bindData (ctx op e) (Reader.sort s) v) (bind c s q).compile lab op (Reader.basis e) := by
  rw [Reader.basis_extend] at p
  obtain ⟨enc,h⟩ := p
  have marks := counter_rep (2*Reader.basis e) 1
    (sample (2*Reader.basis e) fun i => Reader.typed e (Reader.sort s) && decide (i%2=1))
    (doubleLabel lab) op (fun x => c.typed s x.1 && x.2) (fun i hi => by rw [mark_sample _ _ hi,a.typeAt s (i/2)];rfl)
  unfold bindData Incidence.bind
  rw [Reader.point_sort]
  by_cases pt : s.point = true
  · rw [if_pos pt,if_pos pt]; exact ⟨_,(marks.product h).powerset⟩
  · rw [if_neg pt,if_neg pt]; exact ⟨_,h.powerset⟩

private theorem select_slot (s : Kind) (j cap : ℕ) (a : Reader.Agrees e c lab cap) (u : ℕ) :
    selectBit e (Reader.sort s) j u = c.slot s j (lab u) := by
  have ne : Reader.sort s≠4 ∧ Reader.sort s≠5 := by cases s <;> decide
  simpa only [selectBit,decide_eq_true_eq,if_neg ne.1,if_neg ne.2] using a.field s j u

private theorem number_small {i H : ℕ} (h : i.bits.length≤H) : i < 2^H := by
  rw [Nat.size_eq_bits_len] at h
  exact (Nat.lt_size_self i).trans_le (Nat.pow_le_pow_right (by decide) h)

private theorem run_ff (u : Context) :
    compile (Syntax.Code.tree (Formula.ff),u) = falseData u.2 := by
  change Syntax.Code.fold _ down stepData (Syntax.Code.node (0,[]) 0 0,u) = _
  rw [Syntax.Code.fold_node]; rfl

private theorem run_adj (u : Context) (i j : ℕ) :
    compile (Syntax.Code.tree (Formula.adj i j),u) = pairTestData u 0 0 i j := by
  change Syntax.Code.fold _ down stepData (Syntax.Code.node (1,[i,j]) 0 0,u) = _
  rw [Syntax.Code.fold_node]; rfl

private theorem run_eqV (u : Context) (i j : ℕ) :
    compile (Syntax.Code.tree (Formula.eqV i j),u) = both u 0 0 i j := by
  change Syntax.Code.fold _ down stepData (Syntax.Code.node (2,[i,j]) 0 0,u) = _
  rw [Syntax.Code.fold_node]; rfl

private theorem run_eqE (u : Context) (i j : ℕ) :
    compile (Syntax.Code.tree (Formula.eqE i j),u) = both u 1 1 i j := by
  change Syntax.Code.fold _ down stepData (Syntax.Code.node (3,[i,j]) 0 0,u) = _
  rw [Syntax.Code.fold_node]; rfl

private theorem run_inc (u : Context) (i j : ℕ) :
    compile (Syntax.Code.tree (Formula.inc i j),u) = pairTestData u 1 0 i j := by
  change Syntax.Code.fold _ down stepData (Syntax.Code.node (4,[i,j]) 0 0,u) = _
  rw [Syntax.Code.fold_node]; rfl

private theorem run_memV (u : Context) (i j : ℕ) :
    compile (Syntax.Code.tree (Formula.memV i j),u) = both u 0 2 i j := by
  change Syntax.Code.fold _ down stepData (Syntax.Code.node (5,[i,j]) 0 0,u) = _
  rw [Syntax.Code.fold_node]; rfl

private theorem run_memE (u : Context) (i j : ℕ) :
    compile (Syntax.Code.tree (Formula.memE i j),u) = both u 1 3 i j := by
  change Syntax.Code.fold _ down stepData (Syntax.Code.node (6,[i,j]) 0 0,u) = _
  rw [Syntax.Code.fold_node]; rfl

private theorem run_vpred (u : Context) (j i : ℕ) :
    compile (Syntax.Code.tree (Formula.vpred j i),u) = both u 0 4 i j := by
  change Syntax.Code.fold _ down stepData (Syntax.Code.node (7,[j,i]) 0 0,u) = _
  rw [Syntax.Code.fold_node]; rfl

private theorem run_epred (u : Context) (j i : ℕ) :
    compile (Syntax.Code.tree (Formula.epred j i),u) = both u 1 5 i j := by
  change Syntax.Code.fold _ down stepData (Syntax.Code.node (8,[j,i]) 0 0,u) = _
  rw [Syntax.Code.fold_node]; rfl

private theorem run_cardV (u : Context) (v m j : ℕ) :
    compile (Syntax.Code.tree (Formula.cardV v m j),u) = modData u 2 v m j := by
  change Syntax.Code.fold _ down stepData (Syntax.Code.node (9,[v,m,j]) 0 0,u) = _
  rw [Syntax.Code.fold_node]; rfl

private theorem run_cardE (u : Context) (v m j : ℕ) :
    compile (Syntax.Code.tree (Formula.cardE v m j),u) = modData u 3 v m j := by
  change Syntax.Code.fold _ down stepData (Syntax.Code.node (10,[v,m,j]) 0 0,u) = _
  rw [Syntax.Code.fold_node]; rfl

private theorem run_sp (u : Context) (i j v : ℕ) :
    compile (Syntax.Code.tree (Formula.sp i j v),u) = falseData u.2 := by
  change Syntax.Code.fold _ down stepData (Syntax.Code.node (11,[i,j,v]) 0 0,u) = _
  rw [Syntax.Code.fold_node]; rfl

private theorem run_eqgc (u : Context) (i j v m h : ℕ) :
    compile (Syntax.Code.tree (Formula.eqgc i j v m h),u) = falseData u.2 := by
  change Syntax.Code.fold _ down stepData (Syntax.Code.node (12,[i,j,v,m,h]) 0 0,u) = _
  rw [Syntax.Code.fold_node]; rfl

private theorem run_neg (u : Context) (p : Formula) :
    compile (Syntax.Code.tree (Formula.neg p),u) = neg (compile (Syntax.Code.tree p,u)) := by
  change Syntax.Code.fold _ down stepData (Syntax.Code.node (13,[]) (Syntax.Code.tree p) 0,u) = _
  rw [Syntax.Code.fold_node]; rfl

private theorem run_and (u : Context) (p q : Formula) :
    compile (Syntax.Code.tree (Formula.and p q),u) = product (Reader.basis u.2) (compile (Syntax.Code.tree p,u)) (compile (Syntax.Code.tree q,u)) := by
  change Syntax.Code.fold _ down stepData (Syntax.Code.node (14,[]) (Syntax.Code.tree p) (Syntax.Code.tree q),u) = _
  rw [Syntax.Code.fold_node]; rfl

private theorem run_exV (u : Context) (p : Formula) :
    compile (Syntax.Code.tree (Formula.exV p),u) = bindData u 0 (compile (Syntax.Code.tree p,(u.1,Reader.extend u.2 0))) := by
  change Syntax.Code.fold _ down stepData (Syntax.Code.node (15,[]) (Syntax.Code.tree p) 0,u) = _
  rw [Syntax.Code.fold_node]; rfl

private theorem run_exE (u : Context) (p : Formula) :
    compile (Syntax.Code.tree (Formula.exE p),u) = bindData u 1 (compile (Syntax.Code.tree p,(u.1,Reader.extend u.2 1))) := by
  change Syntax.Code.fold _ down stepData (Syntax.Code.node (16,[]) (Syntax.Code.tree p) 0,u) = _
  rw [Syntax.Code.fold_node]; rfl

private theorem run_exVS (u : Context) (p : Formula) :
    compile (Syntax.Code.tree (Formula.exVS p),u) = bindData u 2 (compile (Syntax.Code.tree p,(u.1,Reader.extend u.2 2))) := by
  change Syntax.Code.fold _ down stepData (Syntax.Code.node (17,[]) (Syntax.Code.tree p) 0,u) = _
  rw [Syntax.Code.fold_node]; rfl

private theorem run_exES (u : Context) (p : Formula) :
    compile (Syntax.Code.tree (Formula.exES p),u) = bindData u 3 (compile (Syntax.Code.tree p,(u.1,Reader.extend u.2 3))) := by
  change Syntax.Code.fold _ down stepData (Syntax.Code.node (18,[]) (Syntax.Code.tree p) 0,u) = _
  rw [Syntax.Code.fold_node]; rfl

/-- Uniform table generation agrees with the public logic compiler at every leaf mask
and every pair of states, for the actual join symbol represented on the tape. -/
theorem compile_rep (φ : Formula) (H : ℕ) (len : φ.length≤H) (op : Join k)
    (e : Reader.Env) (c : Alphabet k L) (lab : ℕ → L) (a : Reader.Agrees e c lab (2^H)) :
    Has (compile (Syntax.Code.tree φ,ctx op e)) (query φ c).compile lab op (Reader.basis e) := by
  induction φ generalizing L e with
  | ff =>
    rw [run_ff]
    exact false_rep _ _ _
  | adj i j =>
    rw [run_adj]
    exact relation_ok .v .v i j _ a
  | eqV i j =>
    rw [run_eqV]
    exact together_rep (Reader.sort .v) (Reader.sort .v) i j _ _ (select_slot .v i _ a) (select_slot .v j _ a)
  | eqE i j =>
    rw [run_eqE]
    exact together_rep (Reader.sort .e) (Reader.sort .e) i j _ _ (select_slot .e i _ a) (select_slot .e j _ a)
  | inc i j =>
    rw [run_inc]
    exact relation_ok .e .v i j _ a
  | memV i j =>
    rw [run_memV]
    exact together_rep (Reader.sort .v) (Reader.sort .vs) i j _ _ (select_slot .v i _ a) (select_slot .vs j _ a)
  | memE i j =>
    rw [run_memE]
    exact together_rep (Reader.sort .e) (Reader.sort .es) i j _ _ (select_slot .e i _ a) (select_slot .es j _ a)
  | vpred j i =>
    rw [run_vpred]
    have hj : j < 2^H := by
      apply number_small
      simp [Formula.length,Formula.encode,Formula.tag,ExponomialAssortment.FPTAS.encodeNat] at len
      omega
    exact together_rep (Reader.sort .v) 4 i j _ _ (select_slot .v i _ a) (a.vp j hj)
  | epred j i =>
    rw [run_epred]
    have hj : j < 2^H := by
      apply number_small
      simp [Formula.length,Formula.encode,Formula.tag,ExponomialAssortment.FPTAS.encodeNat] at len
      omega
    exact together_rep (Reader.sort .e) 5 i j _ _ (select_slot .e i _ a) (a.ep j hj)
  | cardV v m j =>
    rw [run_cardV]
    exact modulo_rep .vs v m j _ a
  | cardE v m j =>
    rw [run_cardE]
    exact modulo_rep .es v m j _ a
  | sp i j v =>
    rw [run_sp]
    exact false_rep _ _ _
  | eqgc i j v m h =>
    rw [run_eqgc]
    exact false_rep _ _ _
  | neg p ih =>
    have low : p.length≤H := by simp [Formula.length,Formula.encode,Formula.tag] at len ⊢;omega
    rw [run_neg]
    obtain ⟨_,rep⟩ := ih low e c lab a
    exact ⟨_,rep.neg⟩
  | and p q ih ij =>
    have low : p.length≤H ∧ q.length≤H := by simp [Formula.length,Formula.encode,Formula.tag] at len ⊢;omega
    obtain ⟨i,l⟩ := ih low.1 e c lab a
    obtain ⟨j,r⟩ := ij low.2 e c lab a
    rw [run_and]; exact ⟨_,l.product r⟩
  | exV p ih =>
    have low : p.length≤H := by simp [Formula.length,Formula.encode,Formula.tag] at len ⊢;omega
    rw [run_exV]
    exact bind_rep .v _ _ _ a (ih low _ _ _ (a.more .v))
  | exE p ih =>
    have low : p.length≤H := by simp [Formula.length,Formula.encode,Formula.tag] at len ⊢;omega
    rw [run_exE]
    exact bind_rep .e _ _ _ a (ih low _ _ _ (a.more .e))
  | exVS p ih =>
    have low : p.length≤H := by simp [Formula.length,Formula.encode,Formula.tag] at len ⊢;omega
    rw [run_exVS]
    exact bind_rep .vs _ _ _ a (ih low _ _ _ (a.more .vs))
  | exES p ih =>
    have low : p.length≤H := by simp [Formula.length,Formula.encode,Formula.tag] at len ⊢;omega
    rw [run_exES]
    exact bind_rep .es _ _ _ a (ih low _ _ _ (a.more .es))

end BinaryTreeAutomata.Numeric

end CourcelleNumericQueryCorrect

section CourcelleChoiceTables

-- CourcelleChoiceTables
namespace BinaryTreeAutomata.Numeric.Choice
open MetricMSO
open ChoiceBits
open BinaryTM2.Parameter
def wtag (u : ℕ) := 2*u+1
def qtag (u : ℕ) := 2*u+2
abbrev modulus (r : ℕ) := 2^(r+1)
def domain (r : ℕ) (d : Data) := 0::((List.range (modulus r)).map wtag ++ (Data.states d).map qtag)

def merge (r mode : ℕ) (d : Data) (x y : ℕ) :=
  if decide (x%2=1) && decide (y%2=1) then
    if decide (mode=0) then wtag (Nat.bit (decide (x/2≠0)) (y/2) % modulus r)
    else if decide (mode=1) then qtag (Data.leaf d (x/2)) else 0
  else if decide (mode=2) && decide (0<x) && decide (0<y) && decide (x%2=0) && decide (y%2=0)
    then qtag (Data.node d (x/2-1) (y/2-1)) else 0

def accepts (d : Data) (x : ℕ) := decide (0<x) && decide (x%2=0) && Data.accepts d (x/2-1)

def rows (r mode : ℕ) (d : Data) : Compiled.Rows :=
  let s := domain r d
  s.map fun y => s.map fun x => s.idxOf (merge r mode d x y)

def finalBits (r : ℕ) (d : Data) := (domain r d).map (accepts d)
def activeLeaf (r : ℕ) (d : Data) (present b : Bool) := (domain r d).idxOf
  (if present then wtag (b.toNat % modulus r) else if b then 0 else wtag 0)

variable {E B X : Type} {A : Automaton (E × ℕ) B} {r : ℕ} {e : E} {op : B}
  {d : Data} {enc : A.State → ℕ}

def wrap {S : Type} (enc : S → ℕ) : Q r S → ℕ
  | none => 0
  | some (.inl i) => wtag i.val
  | some (.inr q) => qtag (enc q)

private theorem wrap_injective (inj : Function.Injective enc) : Function.Injective (wrap (r:=r) enc) := by
  rintro (_|⟨i|q⟩) (_|⟨j|p⟩) h <;> simp only [wrap,wtag,qtag] at h
  all_goals first | rfl | omega | exact congrArg (fun t => some (Sum.inl t)) (Fin.ext (by omega))
                  | exact congrArg (fun t => some (Sum.inr t)) (inj (by omega))

def coded (enc : A.State → ℕ) (x : (machine (X:=X) A r).State) := wrap (r:=r) enc x

variable (rep : Represents d A (fun i => (e,i)) op (modulus r) enc)
include rep
theorem domain_spec : domain r d = (machine (X:=X) A r).states.map (coded (X:=X) (r:=r) enc) := by
  change 0::((List.range (modulus r)).map wtag ++ d.states.map qtag) =
    ((none : Q r A.State)::((List.finRange (modulus r)).map (some ∘ Sum.inl) ++ A.states.map (some ∘ Sum.inr))).map (wrap (r:=r) enc)
  rw [rep.states,range_values]
  simp only [List.map_cons,List.map_append,List.map_map,Function.comp_def]
  rfl

private theorem wrapped_accept (x : (machine (X:=X) A r).State) :
    accepts d (coded (X:=X) (r:=r) enc x) = (machine (X:=X) A r).accept x := by
  rcases x with _|⟨i|q⟩ <;> simp [accepts,coded,wrap,machine,wtag,qtag,rep.accept,Nat.mul_add,Nat.add_mul]

private def modeOf : Op E B → ℕ | .digit => 0 | .emit _ => 1 | .join _ => 2

private theorem merged (m : Op E B) (hm : m=.digit ∨ m=.emit e ∨ m=.join op)
    (x y : (machine (X:=X) A r).State) :
    merge r (modeOf m) d (coded (X:=X) (r:=r) enc x) (coded (X:=X) (r:=r) enc y) = coded (X:=X) (r:=r) enc ((machine (X:=X) A r).atNode m x y) := by
  have oddHalf (u : ℕ) : (2*u+1)/2=u := by omega
  rcases hm with rfl|rfl|rfl <;> rcases x with _|⟨i|q⟩ <;> rcases y with _|⟨j|p⟩ <;>
    simp [merge,coded,wrap,wtag,qtag,modeOf,Nat.mul_add,Nat.add_mul,oddHalf,modulus,machine,getNode,word,rep.atNode] <;>
    first | rfl | rw [rep.atLeaf _ (Fin.isLt _)]

omit rep in
private theorem map_index {U : Type} [DecidableEq U] (f : U → ℕ) (hf : Function.Injective f) (s : List U) (u : U) :
    (s.map f).idxOf (f u) = s.idxOf u := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases h : a=u
    · subst a; simp
    · simp [List.idxOf_cons_ne _ h,List.idxOf_cons_ne _ (hf.ne h),ih]

theorem rows_spec (m : Op E B) (hm : m=.digit ∨ m=.emit e ∨ m=.join op) :
    rows r (modeOf m) d = (machine (X:=X) A r).transitionTable m := by
  unfold rows
  rw [domain_spec (X:=X) rep]
  simp only [List.map_map,Function.comp_def,Automaton.transitionTable]
  apply List.map_congr_left
  intro y _
  apply List.map_congr_left
  intro x _
  change ((machine (X:=X) A r).states.map (coded (X:=X) (r:=r) enc)).idxOf
    (merge r (modeOf m) d (coded (X:=X) (r:=r) enc x) (coded (X:=X) (r:=r) enc y)) = _
  rw [merged (X:=X) rep m hm]
  exact map_index (coded (X:=X) (r:=r) enc) (wrap_injective rep.inj) _ _

theorem final_spec : finalBits r d = (machine (X:=X) A r).states.map (machine (X:=X) A r).accept := by
  rw [finalBits,domain_spec (X:=X) rep,List.map_map]
  apply List.map_congr_left; exact fun x _ => wrapped_accept rep x

theorem leaf_spec (x : Option X) (b : Bool) : activeLeaf r d x.isSome b =
    (machine (X:=X) A r).states.idxOf ((machine (X:=X) A r).atLeaf (x,b)) := by
  unfold activeLeaf
  rw [domain_spec (X:=X) rep]
  have value : (if x.isSome then wtag (b.toNat % modulus r) else if b then 0 else wtag 0) =
      coded (X:=X) (r:=r) enc ((machine (X:=X) A r).atLeaf (x,b)) := by cases x <;> cases b <;> rfl
  rw [value];exact map_index _ (wrap_injective rep.inj) _ _

end BinaryTreeAutomata.Numeric.Choice

end CourcelleChoiceTables

section CourcelleEmptyInstance

-- CourcelleEmptyInstance
namespace MetricMSO.Compiled
open BinaryTreeAutomata

/-- Evaluation on an empty graph. All set variables denote the empty set, but their de
Bruijn levels still matter to the cardinality atoms. -/
def emptyTruth : Formula → ℕ → ℕ → Bool
  | .cardV a m j,s,_ => decide (j < s ∧ 2 ≤ m ∧ a = 0)
  | .cardE a m j,_,s => decide (j < s ∧ 2 ≤ m ∧ a = 0)
  | .neg φ,s,d => !(emptyTruth φ s d)
  | .and φ ψ,s,d => emptyTruth φ s d && emptyTruth ψ s d
  | .exVS φ,s,d => emptyTruth φ (s+1) d
  | .exES φ,s,d => emptyTruth φ s (d+1)
  | _,_,_ => false

private theorem empty_types (I : Instance) (hn : I.n=0) :
    IsEmpty (Fin I.n) ∧ IsEmpty (Sym2 (Fin I.n)) := by
  letI v : IsEmpty (Fin I.n) := ⟨fun x => by have := x.isLt; omega⟩
  refine ⟨v,⟨?_⟩⟩
  intro e
  induction e using Sym2.inductionOn with
  | _ x y => exact isEmptyElim x

theorem emptyTruth_correct (I : Instance) (hn : I.n=0) (φ : Formula) (ρ : Env I.n) :
    emptyTruth φ ρ.s.length ρ.es.length = true ↔ Sat I ρ φ := by
  letI := (empty_types I hn).1
  letI := (empty_types I hn).2
  induction φ generalizing ρ with
  | ff | adj | eqV | eqE | inc | memV | memE | vpred | epred | sp | eqgc | exV | exE =>
    simp [emptyTruth,Sat]
  | cardV a m j =>
    cases hj : ρ.s[j]? with
    | none =>
      have hi := List.getElem?_eq_none_iff.mp hj
      simp [emptyTruth,Sat,hj,show ¬ j<ρ.s.length by omega]
    | some S =>
      have hi := (List.getElem?_eq_some_iff.mp hj).1
      have zero (T : Finset (Fin I.n)) : T.card = 0 := Finset.card_eq_zero.mpr (Subsingleton.elim _ _)
      simp [emptyTruth,Sat,hj,hi,zero]; omega
  | cardE a m j =>
    cases hj : ρ.es[j]? with
    | none =>
      have hi := List.getElem?_eq_none_iff.mp hj
      simp [emptyTruth,Sat,hj,show ¬ j<ρ.es.length by omega]
    | some S =>
      have hi := (List.getElem?_eq_some_iff.mp hj).1
      have zero (T : Finset (Sym2 (Fin I.n))) : T.card = 0 := Finset.card_eq_zero.mpr (Subsingleton.elim _ _)
      simp [emptyTruth,Sat,hj,hi,zero]; omega
  | neg φ ih => simp [emptyTruth,Sat,← ih]
  | and φ ψ ih ij => simp [emptyTruth,Sat,← ih,← ij]
  | exVS φ ih =>
    simp [emptyTruth,Sat,← ih]
  | exES φ ih =>
    simp [emptyTruth,Sat,← ih]

/-- A one-leaf representation of either the unique empty assignment or no assignment.
The unused leaf choice goes to a rejecting state. -/
def emptyModel (yes : Bool) : Model :=
  ⟨1,.leaf ⟨if yes then 1 else 0,0,0,0⟩,[false,true],0⟩

private theorem empty_accepts (yes : Bool) (z : Bool) :
    z ∈ (emptyModel yes).accepted ↔ z=false ∧ yes=true := by
  have mem (p : Model) (a : p.tree.Marking) : a ∈ p.accepted ↔
      p.automaton.accept (p.automaton.eval (p.tree.marked a)) = true := by simp [Model.accepted]
  refine (mem (emptyModel yes) z).trans ?_
  cases yes <;> cases z <;> decide

theorem empty_model_presents (task : Task) (I : Instance) (hn : I.n=0) (φ : Formula)
    (rV rE : ℕ) (w : Weights I rV rE) :
    Presents (emptyModel (emptyTruth φ rV rE)) task I φ rV rE w := by
  classical
  letI := (empty_types I hn).1
  letI := (empty_types I hn).2
  let A : Assignment I rV rE := (fun _ => ∅,fun _ => ∅)
  let yes := emptyTruth φ rV rE
  have ok (a : Assignment I rV rE) : a ∈ Sol I φ rV rE ↔ yes=true := by
    change ((∀ i, ∀ d ∈ a.2 i, d ∈ I.G.edgeSet) ∧ Sat I a.toEnv φ) ↔ _
    rw [← emptyTruth_correct I hn]
    simp [yes,Assignment.toEnv]
  let e : ↥(emptyModel yes).accepted ≃ ↥(Sol I φ rV rE) := {
    toFun u := ⟨A,(ok A).mpr ((empty_accepts yes u.val).mp u.property).2⟩
    invFun u := ⟨false,(empty_accepts yes false).mpr ⟨rfl,(ok u.val).mp u.property⟩⟩
    left_inv u := Subtype.ext ((empty_accepts yes u.val).mp u.property).1.symm
    right_inv _ := Subsingleton.elim _ _ }
  refine ⟨e,?_,?_⟩
  · intro z
    change [] = encodeAssignment A
    have emp {α : Type} (f : Fin I.n → α) : List.ofFn f = [] := by
      apply List.eq_nil_iff_length_eq_zero.mpr; simp [hn]
    simp [encodeAssignment,emp]
  · intro _ z
    change ((emptyModel yes).tree.scores (leafScores false) z.val).1 = weight w A
    have hz := ((empty_accepts yes z.val).mp z.property).1
    rw [hz]
    simp [emptyModel,Term.scores,leafScores,weight,A]

end MetricMSO.Compiled

end CourcelleEmptyInstance

section CourcelleEmptyProgram

-- CourcelleEmptyProgram
namespace MetricMSO.Compiler.Syntax.Code
open BinaryTM2.Parameter
set_option maxHeartbeats 900000
abbrev Counts := ℕ × ℕ

def moreCount (t : ℕ) (c : Counts) :=
  (c.1+(decide (t=17)).toNat,c.2+(decide (t=18)).toNat)

def emptyStep (t : Token) (c : Counts) (l r : Bool) :=
  let args := t.2
  let a := (args[0]?).getD 0
  let m := (args[1]?).getD 0
  let j := (args[2]?).getD 0
  let ok := decide (2 ≤ m) && decide (a=0)
  let values := [false,false,false,false,false,false,false,false,false,decide (j<c.1) && ok,
    decide (j<c.2) && ok,false,false,!l,l && r,false,false,l,l]
  (values[t.1]?).getD false

def emptyTest := fold (fun _ : Counts => false) moreCount emptyStep

@[fun_prop] theorem emptyTest_pr : Primrec emptyTest := by
  apply fold_pr
  · fun_prop
  · unfold moreCount;fun_prop
  · change Primrec (fun p : Token × Counts × Bool × Bool => emptyStep p.1 p.2.1 p.2.2.1 p.2.2.2)
    unfold emptyStep
    dsimp only
    apply PR.get
    · repeat' apply PR.cons
      all_goals fun_prop
    · fun_prop
    · fun_prop

theorem empty_spec (φ : Formula) (v e : ℕ) :
    emptyTest (tree φ,(v,e)) = Compiled.emptyTruth φ v e := by
  induction φ generalizing v e <;> simp only [tree,emptyTest,fold_node,kind,numbers,emptyStep,moreCount,
    Compiled.emptyTruth,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] <;>
    simp_all [emptyTest,moreCount,Bool.and_assoc]

def emptyBody (yes : Bool) := ((Compiled.emptyModel yes).encode .decide).drop (ExponomialAssortment.FPTAS.encodeNat Task.decide.index).length

theorem empty_body (yes : Bool) (t : Task) : ExponomialAssortment.FPTAS.encodeNat t.index ++ emptyBody yes =
    (Compiled.emptyModel yes).encode t := by cases yes <;> cases t <;> rfl

end MetricMSO.Compiler.Syntax.Code

end CourcelleEmptyProgram

section BinaryPrimitiveWire

-- BinaryPrimitiveWire
namespace BinaryTM2.Parameter
open OAI.ExactQuantumFactoring.BitStackProgram
open MetricMSO.Compiler.Syntax.Code (val val_pr val_bits)
open ExponomialAssortment.FPTAS (encodeNat)
abbrev Wire := List Bool

@[fun_prop] theorem bits_pr : Primrec Nat.bits := by
  let deps := fun n : ℕ => if decide (n=0) then [] else [n.div2]
  let step := fun (n : ℕ) (ds : List Wire) => some (if decide (n=0) then [] else n.bodd::(ds[0]?).getD [])
  apply Primrec.nat_omega_rec' Nat.bits (m:=id) (l:=deps) (g:=step) Primrec.id
  · unfold deps;fun_prop
  · change Primrec (fun p : ℕ × List Wire => step p.1 p.2);unfold step;fun_prop
  · intro n v h; by_cases z : n=0
    · simp [deps,z] at h
    · have h' : v=n.div2 := by simpa [deps,z] using h
      subst v; change n/2<n; omega
  · intro n; induction n using Nat.binaryRec' with
    | zero => rfl
    | bit b n hn _ =>
      have nz : Nat.bit b n ≠ 0 := by cases b <;> simp_all [Nat.bit_val] <;> omega
      simp [deps,step,nz,Nat.bits_append_bit _ _ hn]

@[fun_prop] theorem replicate_pr {X A : Type} [Primcodable X] [Primcodable A]
    {n : X → ℕ} {a : X → A} (hn : Primrec n) (ha : Primrec a) :
    Primrec (fun x => List.replicate (n x) (a x)) := by
  have q := PR.mapCtx (f:=fun x _ => a x) (Primrec.list_range.comp hn) (ha.comp Primrec.fst)
  exact q.of_eq (fun x => by simp)
@[fun_prop] theorem encode_nat_pr : Primrec encodeNat := by unfold encodeNat;fun_prop

def unquote : Wire → Wire × Wire
  | true::b::w => let z := unquote w; (b::z.1,z.2)
  | false::w => ([],w)
  | _ => ([],[])

theorem unquote_pair (x y : Wire) : unquote (pairBits x y) = (x,y) := by
  induction x with
  | nil => rfl
  | cons b x ih => change (b::(unquote (pairBits x y)).1,(unquote (pairBits x y)).2) = _;rw [ih]

private theorem unquote_short : ∀ w : Wire,(unquote w).2.length ≤ w.length
  | true::b::w => (unquote_short w).trans (by simp only [List.length_cons];omega)
  | false::w => by simp [unquote]
  | [true] => by decide
  | [] => le_rfl

@[fun_prop] theorem unquote_pr : Primrec unquote := by
  let deps := fun w : Wire => if decide (2≤w.length) then [w.tail.tail] else []
  let step := fun (w : Wire) (ds : List (Wire × Wire)) =>
    let z := (ds[0]?).getD ([],[])
    some (if (w[0]?).getD false then (if decide (2≤w.length) then ((w[1]?).getD false::z.1,z.2) else ([],[]))
      else ([],w.tail))
  apply Primrec.nat_omega_rec' unquote (m:=List.length) (l:=deps) (g:=step) Primrec.list_length
  · unfold deps;fun_prop
  · change Primrec (fun z : Wire × List (Wire × Wire) => step z.1 z.2);unfold step;fun_prop
  · intro w q h; by_cases h2 : 2≤w.length
    · have heq : q=w.tail.tail := by simpa [deps,h2] using h
      subst q;simp only [List.length_tail];omega
    · simp [deps,h2] at h
  · rintro (_|⟨b,(_|⟨c,w⟩)⟩) <;> first | rfl | cases b <;> simp [step,deps,unquote]

def fields (w : Wire) : List Wire :=
  if h : (w[0]?).getD false then (unquote w.tail).1 :: fields (unquote w.tail).2 else []
termination_by w.length
decreasing_by
  have hn : w ≠ [] := by rintro rfl; contradiction
  exact (unquote_short _).trans_lt (by simp only [List.length_tail];have := List.length_pos_iff.mpr hn;omega)

theorem fields_wire {A : Type} (e : A → Wire) (xs : List A) :
    fields (BinaryDelimitedList.encode e xs) = xs.map e := by
  induction xs with
  | nil => rw [fields];rfl
  | cons x xs ih =>
    rw [fields]
    change (unquote (pairBits (e x) (BinaryDelimitedList.encode e xs))).1 ::
      fields (unquote (pairBits (e x) (BinaryDelimitedList.encode e xs))).2 = _
    rw [unquote_pair];simp [ih]

@[fun_prop] theorem fields_pr : Primrec fields := by
  let test := fun w : Wire => (w[0]?).getD false
  let deps := fun w : Wire => if test w then [(unquote w.tail).2] else []
  let step := fun (w : Wire) (ds : List (List Wire)) => some (if test w then
    (unquote w.tail).1 :: (ds[0]?).getD [] else [])
  have t : Primrec test := by unfold test;fun_prop
  apply Primrec.nat_omega_rec' fields (m:=List.length) (l:=deps) (g:=step) Primrec.list_length
  · unfold deps;fun_prop
  · change Primrec (fun z : Wire × List (List Wire) => step z.1 z.2);unfold step;fun_prop
  · intro w q h; by_cases ht : test w = true
    · have heq : q=(unquote w.tail).2 := by simpa [deps,ht] using h
      have hn : w≠[] := by rintro rfl;contradiction
      subst q; exact (unquote_short _).trans_lt (by simp only [List.length_tail];have := List.length_pos_iff.mpr hn;omega)
    · simp [deps,ht] at h
  · intro w; rw [fields]; cases ht : test w <;> simp_all [deps,step,test]

structure Codec (A : Type) [Primcodable A] where
  write : A → Wire
  read : Wire → A
  prWrite : Primrec write
  prRead : Primrec read
  inverse : ∀ a,read (write a)=a

namespace Codec
def bits : Codec Wire := ⟨id,id,Primrec.id,Primrec.id,fun _ => rfl⟩
def nat : Codec ℕ := ⟨Nat.bits,val,bits_pr,val_pr,val_bits⟩
def flag : Codec Bool := ⟨fun b => [b],fun w => (w[0]?).getD false,by fun_prop,by fun_prop,fun _ => rfl⟩
variable {A B : Type} [Primcodable A] [Primcodable B]
def pair (a : Codec A) (b : Codec B) : Codec (A × B) where
  write := prodCode a.write b.write
  read w := (a.read (unquote w).1,b.read (unquote w).2)
  prWrite := pair_primrec.comp (a.prWrite.comp Primrec.fst) (b.prWrite.comp Primrec.snd)
  prRead := (a.prRead.comp (Primrec.fst.comp unquote_pr)).pair (b.prRead.comp (Primrec.snd.comp unquote_pr))
  inverse x := by simp [prodCode,unquote_pair,a.inverse,b.inverse]

def list (a : Codec A) : Codec (List A) where
  write := BinaryDelimitedList.encode a.write
  read w := (fields w).map a.read
  prWrite := fields_primrec a.prWrite
  prRead := Primrec.list_map fields_pr (a.prRead.comp₂ Primrec₂.right)
  inverse x := by simp [fields_wire,List.map_map,Function.comp_def,a.inverse]

end Codec
end BinaryTM2.Parameter

end BinaryPrimitiveWire

section CourcelleLocalProgram

-- CourcelleLocalProgram
namespace MetricMSO.Compiler.Local
open BinaryTreeAutomata BinaryTreeAutomata.Numeric BinaryTreeAutomata.Numeric.Choice
open MetricMSO.Compiler.LayoutTape
open BinaryTM2.Parameter OAI.ExactQuantumFactoring.BitStackProgram
open ExponomialAssortment.FPTAS (encodeNat encodeInt)
abbrev Global := Word × ℕ × ℕ × ℕ
abbrev Surface := Bool × Word × Word × Bool × Table
abbrev Datum := Global × Surface
abbrev tableCodec := (Codec.list Codec.nat).pair ((Codec.list Codec.nat).pair (Codec.bits.pair Codec.bits))
abbrev globalCodec := Codec.bits.pair (Codec.nat.pair (Codec.nat.pair Codec.nat))
abbrev surfaceCodec := Codec.flag.pair (Codec.bits.pair (Codec.bits.pair (Codec.flag.pair tableCodec)))
abbrev datumCodec := globalCodec.pair surfaceCodec
abbrev fragmentE := BinaryDelimitedList.encode (id : Word → Word)

def blank (k : ℕ) : Table := (List.replicate k 0,List.replicate k 0,List.replicate (k*k) false,List.replicate (k*k) false)
def blankJoin (m : ℕ) : Relational.Join (m+1) := ⟨fun _ => 0,fun _ => 0,fun _ _ => false,fun _ _ => false⟩
theorem blank_spec (m : ℕ) : blank (m+1) = tableOf (blankJoin m) := by
  simp [blank,blankJoin,tableOf,finPlane,List.flatMap_def,List.flatten_replicate_replicate]

def env (d : Datum) : Reader.Env := (((d.1.2.1,d.1.2.2.1),d.2.1,d.2.2.1,d.2.2.2.1),[])
def table (d : Datum) := if d.2.2.2.2.1 then d.2.2.2.2.2 else blank d.1.2.2.2

def rowWire (row : Compiled.Rows) := true::(encodeNat row.length ++ row.flatMap
  (fun xs => encodeNat xs.length ++ xs.flatMap encodeNat))

def unary (n : ℕ) := List.replicate n true ++ [false]
def leafHead (p q : ℕ) := false::(encodeNat p++encodeNat q)
def tailLeaf (w : ℤ) (key : ℕ) := encodeInt w++encodeNat key

/-- Each dictionary entry contains only finite tables and fixed record prefixes.
The integer weight and assignment key for an actual coordinate are supplied separately. -/
def pieces (z : Datum) : List Word :=
  let f := Syntax.Code.parse z.1.1
  let v := z.1.2.1
  let e := z.1.2.2.1
  let r := v+e
  let g := Numeric.compile (f,(z.1.2.2.2,table z),env z)
  let final := finalBits r g
  [unary (domain r g).length,encodeNat final.length ++ final,
   rowWire (rows r 0 g),rowWire (rows r 1 g),rowWire (rows r 2 g),
   leafHead (activeLeaf r g false false) (activeLeaf r g false true) ++ tailLeaf 0 0,
   leafHead (activeLeaf r g true false) (activeLeaf r g true true),
   Syntax.Code.emptyBody (Syntax.Code.emptyTest (f,v,e))]

variable {X : Type} [Primcodable X]
@[fun_prop] theorem prDomain {r : X → ℕ} {g : X → Data} (hr : Primrec r) (hg : Primrec g) :
    Primrec (fun x => domain (r x) (g x)) := by unfold domain wtag qtag modulus;fun_prop
@[fun_prop] theorem prMerge {m r a b : X → ℕ} {g : X → Data} (hm : Primrec m) (hr : Primrec r)
    (hg : Primrec g) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => Choice.merge (r x) (m x) (g x) (a x) (b x)) := by
  unfold Choice.merge wtag qtag modulus
  simp only [ne_eq,decide_not];fun_prop
@[fun_prop] theorem prRows {m r : X → ℕ} {g : X → Data} (hr : Primrec r) (hm : Primrec m) (hg : Primrec g) :
    Primrec (fun x => rows (r x) (m x) (g x)) := by unfold rows;fun_prop
@[fun_prop] theorem prFinal {r : X → ℕ} {g : X → Data} (hr : Primrec r) (hg : Primrec g) :
    Primrec (fun x => finalBits (r x) (g x)) := by unfold finalBits Choice.accepts;fun_prop
@[fun_prop] theorem prActive {r : X → ℕ} {g : X → Data} {p b : X → Bool} (hr : Primrec r) (hg : Primrec g)
    (hp : Primrec p) (hb : Primrec b) : Primrec (fun x => activeLeaf (r x) (g x) (p x) (b x)) := by
  unfold activeLeaf wtag modulus;fun_prop

@[fun_prop] theorem row_pr : Primrec rowWire := by unfold rowWire;fun_prop
@[fun_prop] theorem head_pr {i j : X → ℕ} (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun x => leafHead (i x) (j x)) := by unfold leafHead;fun_prop

theorem pieces_pr : Primrec pieces := by
  have pe : Primrec env := by unfold env;fun_prop
  have pb : Primrec blank := by unfold blank;fun_prop
  have pt : Primrec table := by unfold table;fun_prop
  have pc := Numeric.compile_pr
  have pu : Primrec unary := by unfold unary;fun_prop
  have pem : Primrec Syntax.Code.emptyBody := Primrec.dom_bool _
  unfold pieces;fun_prop

def unsealWord (j : ℕ) := j.bits.take (j.bits.length-1)
def dictionaryRow (j : ℕ) := fragmentE (pieces (datumCodec.read (unsealWord j)))
theorem dictionaryRow_pr : Primrec dictionaryRow :=
  (fields_primrec Primrec.id).comp (pieces_pr.comp (datumCodec.prRead.comp (show Primrec unsealWord by unfold unsealWord;fun_prop)))

theorem dictionaryRow_at (z : Datum) : dictionaryRow (BinaryDelimitedList.sealed (datumCodec.write z)) = fragmentE (pieces z) := by
  simp [dictionaryRow,unsealWord,BinaryDelimitedList.sealed_bits,datumCodec.inverse]

end MetricMSO.Compiler.Local

end CourcelleLocalProgram

section CourcelleBinaryAlphabet

-- CourcelleBinaryAlphabet
namespace MetricMSO.Archive
open Lax759944.BinaryWordEncoding

/-- One separating symbol and two digit symbols, encoded with fixed binary blocks. -/
def bits : Symbol → List Bool
  | .separator => [false,false]
  | .zero => [false,true]
  | .one => [true,false]

/-- The reversed symbol order allows both alphabet adapters to stream to their output stack. -/
def wire (xs : List Symbol) : List Bool := xs.reverse.flatMap bits

end MetricMSO.Archive

end CourcelleBinaryAlphabet

section CourcelleDecompositionReader

-- CourcelleDecompositionReader
namespace MetricMSO.Compiler.Decomposition
open OAI.ExactQuantumFactoring.BitStackProgram
open MetricMSO.Archive
open Lax759944.BinaryWordEncoding

abbrev Word := List Bool
private abbrev bitsE := (id : Word → Word)
private def digit (b : Bool) : Word := if b then [true,false] else [false,true]
private def word (bs : Word) := bs.flatMap digit ++ [false,false]
private def numeral (n : ℕ) := word n.bits.reverse
private abbrev twoWords := prodCode bitsE bitsE
private abbrev stateE := prodCode Procedure.boolCode twoWords
private abbrev Scan := Bool × Word × Word

private def scan (s : Scan) : Scan :=
  if s.1 then
    let b := s.2.1.headD false
    let c := s.2.1.tail.headD false
    let rest := s.2.1.tail.tail
    if b || c then (true,rest,b::s.2.2) else (false,rest,s.2.2)
  else s

private noncomputable def scanP : Procedure stateE stateE scan := by
  let go := Procedure.first Procedure.boolCode twoWords
  let pair := Procedure.second Procedure.boolCode twoWords
  let raw := (Procedure.first bitsE bitsE).comp pair
  let acc := (Procedure.second bitsE bitsE).comp pair
  let b := Procedure.head.comp raw
  let more := Procedure.tail.comp raw
  let c := Procedure.head.comp more
  let rest := Procedure.tail.comp more
  let bit := Procedure.boolOr.comp (b.pair c)
  let push := Procedure.cons.comp (b.pair acc)
  let step := bit.pair (rest.pair (Procedure.conditional bit push acc))
  exact (Procedure.conditional go step (Procedure.identity stateE)).congrFun (by
    rintro ⟨flag,raw,acc⟩
    cases flag <;> cases h : raw.headD false <;> cases j : raw.tail.headD false <;>
      simp only [Function.comp_apply,scan,h,j,Bool.or_true,Bool.true_or,Bool.or_false,Bool.false_or,
        Bool.true_eq_false,Bool.false_eq_true,if_true,if_false] <;> rfl)

private theorem growth (s : Scan) : (stateE (scan s)).length ≤ (stateE s).length+1 := by
  rcases s with ⟨g,w,a⟩
  cases g <;> simp only [scan,Bool.true_eq_false,if_true,if_false,Bool.false_eq_true]
  · omega
  · split <;> simp [stateE,twoWords,Procedure.boolCode,prodCode,pairBits_length,List.length_tail] <;> omega

private theorem read_digits (bs suffix acc : Word) :
    scan^[bs.length] (true,word bs ++ suffix,acc) = (true,[false,false]++suffix,bs.reverse++acc) := by
  induction bs generalizing acc with
  | nil => simp [word]
  | cons b bs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have h : scan (true,word (b::bs)++suffix,acc) = (true,word bs++suffix,b::acc) := by
      cases b <;> rfl
    rw [h,ih]; simp [List.append_assoc]

private theorem after_stop (i : ℕ) (suffix acc : Word) :
    scan^[i] (false,suffix,acc) = (false,suffix,acc) := by
  induction i with | zero => rfl | succ i ih => rw [Function.iterate_succ_apply]; exact ih

private theorem finish (n : ℕ) (suffix : Word) (t : ℕ) (h : n.bits.length+1 ≤ t) :
    scan^[t] (true,numeral n++suffix,[]) = (false,suffix,n.bits) := by
  let b := n.bits.reverse
  have eq : t=(t-(b.length+1)) + (b.length+1) := by simp [b]; omega
  rw [eq,Function.iterate_add_apply,Function.iterate_succ_apply']
  change scan^[_] (scan (scan^[b.length] (true,word b++suffix,[]))) = _
  rw [read_digits,List.append_nil]
  change scan^[_] (false,suffix,b.reverse) = _
  rw [after_stop]; simp [b]

private theorem word_size (bs : Word) : (word bs).length = 2*bs.length+2 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [word,List.flatMap_cons,digit,if_true,Bool.false_eq_true,if_false,
      List.length_append,List.length_cons,List.length_nil] at * <;> omega

private noncomputable def readNumber :
    Procedure (fun x : ℕ × Word => numeral x.1++x.2) (prodCode Nat.bits bitsE) id := by
  let input := fun x : ℕ × Word => numeral x.1++x.2
  let raw := (Procedure.identity bitsE).precompose input
  let start := (Procedure.constant input Procedure.boolCode true).pair (raw.pair (Procedure.constant input bitsE []))
  let go := (scanP.iterateLinear 1 growth).comp ((Procedure.length.comp raw).pair start)
  let pair := (Procedure.second Procedure.boolCode twoWords).comp go
  let out := (Procedure.swap bitsE bitsE).comp pair
  exact out.result (fun x => by
    have h : x.1.bits.length+1 ≤ (input x).length := by simp [input,numeral,word_size]; omega
    change pairBits (scan^[(input x).length] (true,numeral x.1++x.2,[])).2.2
      (scan^[(input x).length] (true,numeral x.1++x.2,[])).2.1 = pairBits x.1.bits x.2
    rw [finish x.1 x.2 _ h])

private theorem wire_numeric (D : List ℕ) : wire (encode D) = D.reverse.flatMap numeral := by
  have one (n : ℕ) : wire (encodeNat n) = numeral n := by
    change ((Symbol.separator::n.bits.map _).reverse.flatMap bits) = _
    simp only [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,←List.map_reverse,List.flatMap_map]
    have same : (fun b : Bool => bits (if b then Symbol.one else Symbol.zero)) = digit := by
      funext b; cases b <;> rfl
    rw [same]; rfl
  induction D with
  | nil => rfl
  | cons n D ih =>
    change ((encodeNat n++encode D).reverse.flatMap bits) = _
    simp only [List.reverse_append,List.flatMap_append,List.reverse_cons,List.flatMap_singleton]
    change wire (encode D)++wire (encodeNat n) = _
    rw [ih,one]

/-- Decode the actual binary output of the decomposition machine. Each number becomes
a separately framed binary stack field, in its original order. -/
noncomputable def readDecomposition : Procedure (fun D => wire (encode D))
    (BinaryDelimitedList.encode Nat.bits) id := by
  let parser := BinaryDelimitedList.parseReverse numeral Nat.bits
    (fun n => by simp [numeral,word_size]) readNumber
  let P := parser.precompose (List.reverse (α:=ℕ))
  exact (P.congrEncoding (fun D => (wire_numeric D).symm) (fun _ => rfl)).congrFun (by intro D; simp)

end MetricMSO.Compiler.Decomposition

end CourcelleDecompositionReader

section CourcelleBagMachine

-- CourcelleBagMachine
namespace MetricMSO.Compiler.Decomposition
open OAI.ExactQuantumFactoring.BitStackProgram
open Lax689794.GraphWords

abbrev dCode := BinaryDelimitedList.encode Nat.bits
private abbrev atomCode := prodCode Nat.bits dCode
private abbrev positionCode := prodCode Nat.bits Procedure.boolCode
private abbrev regCode := prodCode atomCode positionCode

def membershipStep (t v a : ℕ) (old : Bool) : Bool :=
  if t=1 then decide (v=a) || old else if t=2 then !(decide (v=a)) && old else if t=3 then old else false

def membership (D : List ℕ) (a : ℕ) : ℕ → Bool
  | 0 => false
  | i+1 => membershipStep (kind D (i+1)) (vertex D (i+1)) a (membership D a i)

theorem membership_spec (n : ℕ) (D : List ℕ) (a : Fin n) (i : ℕ) :
    membership D a.val i = true ↔ a∈bagAt n D i := by
  induction i with
  | zero => simp [membership,bagAt]
  | succ i ih =>
    by_cases hv : vertex D (i+1)<n
    · simp only [membership,bagAt,if_pos hv,membershipStep]
      have eq : a = (⟨vertex D (i+1),hv⟩ : Fin n) ↔ vertex D (i+1)=a.val := ⟨fun h => (congrArg Fin.val h).symm,fun h => Fin.ext h.symm⟩
      split_ifs <;> simp only [Finset.mem_insert,Finset.mem_erase,eq,Bool.or_eq_true,Bool.and_eq_true,
        Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,ih,Finset.notMem_empty,Bool.false_eq_true] <;> tauto
    · have ne : vertex D (i+1)≠a.val := by have := a.isLt; omega
      simp only [membership,bagAt,if_neg hv,membershipStep]
      split_ifs <;> simp [ne,ih]

private def next (s : (ℕ × List ℕ) × ℕ × Bool) :=
  let i := s.2.1+1
  (s.1,i,membershipStep (kind s.1.2 i) (vertex s.1.2 i) s.1.1 s.2.2)

private noncomputable def stepP : Procedure regCode regCode next := by
  let ctx := Procedure.first atomCode positionCode
  let a := (Procedure.first Nat.bits dCode).comp ctx
  let D := (Procedure.second Nat.bits dCode).comp ctx
  let dataP := Procedure.second atomCode positionCode
  let i := Procedure.successor.comp ((Procedure.first Nat.bits Procedure.boolCode).comp dataP)
  let old := (Procedure.second Nat.bits Procedure.boolCode).comp dataP
  let constN (v : ℕ) := Procedure.constant regCode Nat.bits v
  let base := Procedure.binaryMul.comp ((constN 3).pair i)
  let field (v : ℕ) := (BinaryDelimitedList.get Nat.bits 0).comp ((Procedure.binaryAdd.comp ((constN v).pair base)).pair D)
  let kindP := field 1
  let is (v : ℕ) := Compiled.Eval.natEq.comp (kindP.pair (constN v))
  let same := Compiled.Eval.natEq.comp ((field 2).pair a)
  let ins := Procedure.boolOr.comp (same.pair old)
  let del := Procedure.boolAnd.comp ((Procedure.boolNot.comp same).pair old)
  let copy := Procedure.conditional (is 3) old (Procedure.constant regCode Procedure.boolCode false)
  let flag := Procedure.conditional (is 1) ins (Procedure.conditional (is 2) del copy)
  exact (ctx.pair (i.pair flag)).congrFun (fun z => by
    simp [Function.comp_def,next,membershipStep,kind,vertex,List.getD_eq_getElem?_getD] <;> rfl)

private theorem invariant (D : List ℕ) (a : ℕ) (i : ℕ) :
    next^[i] ((a,D),0,false) = ((a,D),i,membership D a i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih]; rfl

/-- Inspect a vertex's membership in any encoded bag. Only that vertex's bit is
maintained while the machine reads the individual decomposition records. -/
noncomputable def membershipP : Procedure (prodCode unaryCode atomCode) Procedure.boolCode
    (fun z => membership z.2.2 z.2.1 z.1) := by
  let e := prodCode unaryCode atomCode
  let n := Procedure.first unaryCode atomCode
  let ctx := Procedure.second unaryCode atomCode
  let start := ctx.pair ((Procedure.constant e Nat.bits 0).pair (Procedure.constant e Procedure.boolCode false))
  let Q : Polynomial ℕ := 3*Polynomial.X+6
  let P := Procedure.runLoop n start stepP Q (by
    rintro ⟨j,a,D⟩ i hi
    rw [invariant]
    have bi : i.bits.length ≤ i := (Nat.size_eq_bits_len _).trans_le (Nat.size_le.mpr Nat.lt_two_pow_self)
    change (regCode ((a,D),i,membership D a i)).length ≤ Q.eval (j+(regCode ((a,D),0,false)).length)
    simp only [regCode,positionCode,prodCode,pairBits_length,Procedure.boolCode,List.length_singleton,
      Q,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
    omega)
  exact (((Procedure.second Nat.bits Procedure.boolCode).comp (Procedure.second atomCode positionCode)).comp P).congrFun
    (by rintro ⟨j,a,D⟩; simp [Function.comp_def,invariant])

end MetricMSO.Compiler.Decomposition

end CourcelleBagMachine

section CourcelleHomeMachine

-- CourcelleHomeMachine
namespace MetricMSO.Compiler.Decomposition
open OAI.ExactQuantumFactoring.BitStackProgram
open Lax689794.GraphWords MetricMSO.Incidence

private abbrev ids := prodCode Nat.bits Nat.bits
private abbrev homeE := prodCode ids dCode

noncomputable def capUnary : Procedure (prodCode Nat.bits unaryCode) unaryCode (fun x => min x.1 x.2) := by
  let rest := ((Procedure.identity (id : Word → Word)).precompose unaryCode).comp (Procedure.second Nat.bits unaryCode)
  let dataP := Compiled.Header.takeDrop.comp ((Procedure.first Nat.bits unaryCode).pair rest)
  let front := (Procedure.first (id : Word → Word) (id : Word → Word)).comp dataP
  exact front.result (fun x => by simp [Function.comp_def,unaryCode,List.take_replicate])

def nodeLimit (D : List ℕ) := min (nodeCount D) (dCode D).length

noncomputable def nodeLimitP : Procedure dCode unaryCode nodeLimit := by
  let n := (BinaryDelimitedList.get Nat.bits 0).comp ((Procedure.constant dCode Nat.bits 0).pair (Procedure.identity dCode))
  let cap := Procedure.length.comp ((Procedure.identity (id : Word → Word)).precompose dCode)
  exact (capUnary.comp (n.pair cap)).congrFun (fun D => by simp [Function.comp_def,nodeLimit,nodeCount,List.getD_eq_getElem?_getD])

theorem nodeLimit_correct {I : Instance} {w : ℕ} {D : List ℕ} (hd : NiceDecomposition I.G w D) :
    nodeLimit D = nodeCount D := by
  have h := BinaryDelimitedList.length_le Nat.bits D
  change D.length ≤ (dCode D).length at h
  have := hd.length_eq
  exact min_eq_left (by omega)

private def keep (z : (ℕ × ℕ) × List ℕ) (i : ℕ) := membership z.2 z.1.1 i && membership z.2 z.1.2 i

def homePair (z : (ℕ × ℕ) × List ℕ) :=
  ((List.range (nodeLimit z.2)).find? (keep z)).getD 0

/-- Locate the first bag containing both numbered endpoints. Repeating a vertex
as both endpoints gives the single-vertex home. The scan bound is read from D. -/
noncomputable def homeP : Procedure homeE unaryCode homePair := by
  let i := Procedure.first unaryCode homeE
  let ctx := Procedure.second unaryCode homeE
  let endpoints := (Procedure.first ids dCode).comp ctx
  let D := (Procedure.second ids dCode).comp ctx
  let a := (Procedure.first Nat.bits Nat.bits).comp endpoints
  let b := (Procedure.second Nat.bits Nat.bits).comp endpoints
  let v := membershipP.comp (i.pair (a.pair D))
  let w := membershipP.comp (i.pair (b.pair D))
  let test : Procedure (prodCode unaryCode homeE) Procedure.boolCode (fun z => keep z.2 z.1) :=
    (Procedure.boolAnd.comp (v.pair w)).congrFun (fun _ => rfl)
  let n := nodeLimitP.comp (Procedure.second ids dCode)
  exact (Procedure.firstIndex homeE test).comp
    ((Procedure.identity homeE).pair (n.pair (Procedure.constant homeE unaryCode 0)))

theorem first_finite (n : ℕ) (defaultIdx : Fin n) (f : ℕ → Bool) :
    ((List.range n).find? f).getD defaultIdx.val =
      (MetricMSO.Incidence.firstIndex defaultIdx (fun i => f i.val)).val := by
  have eq : (List.finRange n).map Fin.val = List.range n := by apply List.ext_getElem <;> simp
  rw [←eq,List.find?_map]
  unfold MetricMSO.Incidence.firstIndex
  change (((List.finRange n).find? (f ∘ Fin.val)).map Fin.val).getD defaultIdx.val =
    (((List.finRange n).find? (f ∘ Fin.val)).getD defaultIdx).val
  cases ((List.finRange n).find? (f ∘ Fin.val)) <;> rfl

theorem home_vertex {I : Instance} {w : ℕ} {D : List ℕ} (hd : NiceDecomposition I.G w D) (v : Fin I.n) :
    homePair ((v.val,v.val),D) = (homeAddress I D hd.nonempty (.inl v)).val := by
  unfold homePair
  rw [nodeLimit_correct hd,show 0 = (⟨0,hd.nonempty⟩ : Fin (nodeCount D)).val from rfl,first_finite]
  congr 2
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [keep,membership_spec]

theorem home_edge {I : Instance} {w : ℕ} {D : List ℕ} (hd : NiceDecomposition I.G w D)
    (a b : Fin I.n) (edge : I.G.Adj a b) :
    homePair ((a.val,b.val),D) = (homeAddress I D hd.nonempty (.inr ⟨s(a,b),edge⟩)).val := by
  unfold homePair
  rw [nodeLimit_correct hd,show 0 = (⟨0,hd.nonempty⟩ : Fin (nodeCount D)).val from rfl,first_finite]
  congr 2
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [keep,Bool.and_eq_true,membership_spec,decide_eq_true_eq]
  constructor
  · rintro ⟨ha,hb⟩ v hv
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv) with rfl|rfl
    · exact ha
    · exact hb
  · intro h; exact ⟨h (Sym2.mem_toFinset.mpr (by simp)),h (Sym2.mem_toFinset.mpr (by simp))⟩

end MetricMSO.Compiler.Decomposition

end CourcelleHomeMachine

section CourcelleBagSizes

-- CourcelleBagSizes
namespace MetricMSO.Compiler.Decomposition
open OAI.ExactQuantumFactoring.BitStackProgram
open Lax689794.GraphWords

private abbrev unaries := BinaryDelimitedList.encode unaryCode
namespace FileLocalCourcelleBagSizesunitE
abbrev unitE := fun _ : Unit => ([] : Word)
end FileLocalCourcelleBagSizesunitE
open FileLocalCourcelleBagSizesunitE (unitE)

private noncomputable def maxP : Procedure (prodCode unaryCode unaryCode) unaryCode (fun x => max x.1 x.2) := by
  let a := Procedure.first unaryCode unaryCode
  let b := Procedure.second unaryCode unaryCode
  let le := Procedure.binaryLe.comp ((Procedure.unaryToBits.comp a).pair (Procedure.unaryToBits.comp b))
  exact (Procedure.conditional le b a).congrFun (by rintro ⟨a,b⟩; by_cases h : a ≤ b <;> simp [Function.comp_def,h,max_def])

def largest (xs : List ℕ) := xs.foldl max 0

private theorem max_bound (xs : List ℕ) (a W : ℕ) (ha : a ≤ W) (bounded : ∀ x ∈ xs, x ≤ W) :
    xs.foldl max a ≤ W := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih => exact ih _ (max_le ha (bounded _ (by simp))) (fun y hy => bounded _ (List.mem_cons_of_mem _ hy))

private theorem le_fold (xs : List ℕ) (a : ℕ) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left _ _).trans (ih _)

private theorem member_le_max (xs : List ℕ) (a : ℕ) {x : ℕ} (hx : x∈xs) : x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · exact (le_max_right _ _).trans (le_fold _ _)
    · exact ih _ hx

private noncomputable def largestP : Procedure unaries unaryCode largest := by
  let args := Procedure.second unitE (prodCode unaryCode unaryCode)
  let step := maxP.comp ((Procedure.swap unaryCode unaryCode).comp args)
  exact BinaryDelimitedList.foldInput unitE unaryCode unaryCode 0 step (Procedure.constant unaries unitE ())
    (Procedure.identity unaries) (Procedure.constant unaries unaryCode 0) (BinaryDelimitedList.countP unaryCode 0)
    (fun _ => le_rfl) Polynomial.X (by
      intro xs i _
      change (unaryCode ((xs.take i).foldl max 0)).length ≤ _
      simp only [unaryCode,List.length_replicate,Polynomial.eval_X]
      apply max_bound _ _ _ (Nat.zero_le _)
      intro x hx
      have h := BinaryDelimitedList.wire_sublist unaryCode
        (List.singleton_sublist.mpr ((List.take_sublist i xs).subset hx))
      change (BinaryDelimitedList.encode unaryCode [x]).length ≤ (unaries xs).length at h
      simp only [BinaryDelimitedList.encode,List.length_cons,pairBits_length,unaryCode,List.length_replicate] at h
      change _ ≤ xs.length+(prodCode unitE (prodCode unaries unaryCode) ((),xs,0)).length
      simp only [prodCode,pairBits_length]
      omega)

def bagSize (D : List ℕ) (n i : ℕ) := ((List.range n).filter (fun a => membership D a i)).length

private abbrev sizeE := prodCode unaryCode (prodCode unaryCode dCode)

noncomputable def bagSizeP : Procedure sizeE unaryCode (fun z => bagSize z.2.2 z.2.1 z.1) := by
  let i := Procedure.first unaryCode (prodCode unaryCode dCode)
  let rest := Procedure.second unaryCode (prodCode unaryCode dCode)
  let n := (Procedure.first unaryCode dCode).comp rest
  let D := (Procedure.second unaryCode dCode).comp rest
  let vertices := BinaryDelimitedList.rangeIn n (Procedure.second sizeE Nat.bits)
  let ctx := prodCode unaryCode dCode
  let c := Procedure.first ctx Nat.bits
  let b := (Procedure.first unaryCode dCode).comp c
  let d := (Procedure.second unaryCode dCode).comp c
  let v := Procedure.second ctx Nat.bits
  let test := membershipP.comp (b.pair (v.pair d))
  let selected := (BinaryDelimitedList.filterWith ctx Nat.bits 0 test).comp ((i.pair D).pair vertices)
  exact ((BinaryDelimitedList.countP Nat.bits 0).comp selected).congrFun (by intro z; simp [Function.comp_def,bagSize])

theorem bagSize_correct (n : ℕ) (D : List ℕ) (i : ℕ) : bagSize D n i = (bagAt n D i).card := by
  let xs := (List.finRange n).filter (fun a => membership D a.val i)
  have h : (List.finRange n).map Fin.val = List.range n := by apply List.ext_getElem <;> simp
  have eq : xs.toFinset = bagAt n D i := by ext a; simp [xs,membership_spec]
  have nd : xs.Nodup := (List.nodup_finRange n).filter _
  rw [←eq,List.toFinset_card_of_nodup nd]
  unfold bagSize
  rw [←h,List.filter_map]; simp [xs,Function.comp_def]

def maxBag (n : ℕ) (D : List ℕ) := largest ((List.range (nodeLimit D)).map (bagSize D n))

noncomputable def maxBagP : Procedure (prodCode unaryCode dCode) unaryCode (fun z => maxBag z.1 z.2) := by
  let e := prodCode unaryCode dCode
  let n := nodeLimitP.comp (Procedure.second unaryCode dCode)
  let c := Procedure.first e Nat.bits
  let j := Procedure.second e Nat.bits
  let driver := nodeLimitP.comp ((Procedure.second unaryCode dCode).comp c)
  let i := capUnary.comp (j.pair driver)
  let sizes := BinaryDelimitedList.rangeIn n (bagSizeP.comp (i.pair c))
  exact (largestP.comp sizes).congrFun (by
    rintro ⟨n,D⟩
    change largest ((List.range (nodeLimit D)).map (fun j => bagSize D n (min j (nodeLimit D)))) = _
    congr 1
    apply List.map_congr_left
    intro j hj
    rw [min_eq_left (List.mem_range.mp hj).le])

/-- Recover a certified width from the bags themselves on the original binary tape. -/
theorem maxBag_spec {I : Instance} {w : ℕ} {D : List ℕ} (hd : NiceDecomposition I.G w D) :
    NiceDecomposition I.G (maxBag I.n D) D ∧ maxBag I.n D ≤ w+1 := by
  let ns := (List.range (nodeLimit D)).map (bagSize D I.n)
  have mem (i : ℕ) (hi : i<nodeCount D) : bagSize D I.n i ∈ ns := List.mem_map.mpr
    ⟨i,List.mem_range.mpr ((nodeLimit_correct hd).symm ▸ hi),rfl⟩
  refine ⟨{ hd with width := ?_ },?_⟩
  · intro i hi
    have h := member_le_max ns 0 (mem i hi)
    rw [bagSize_correct] at h
    change _ ≤ ns.foldl max 0+1; omega
  · apply max_bound _ _ _ (Nat.zero_le _)
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    rw [bagSize_correct]
    apply hd.width
    simpa [nodeLimit_correct hd] using hi

end MetricMSO.Compiler.Decomposition

end CourcelleBagSizes

section CourcelleFormulaBoundary

-- CourcelleFormulaBoundary
namespace MetricMSO.Compiler.Syntax
open OAI.ExactQuantumFactoring.BitStackProgram

namespace FileLocalCourcelleFormulaBoundarybits
abbrev bits := (id : Word → Word)
end FileLocalCourcelleFormulaBoundarybits
open FileLocalCourcelleFormulaBoundarybits (bits)
private abbrev frame := prodCode Nat.bits bits
private abbrev State := List Formula × Word

def remaining (z : State) := z.1.flatMap Formula.encode ++ z.2
private def packed (z : State) := frame (z.1.length,remaining z)
private def move : State → State
  | ([],tail) => ([],tail)
  | (h::t,tail) => (children h++t,tail)

private def splitState : State → Word ⊕ (Formula × List Formula × Word)
  | ([],tail) => .inl tail
  | (h::t,tail) => .inr (h,t,tail)
private def doneS (tail : Word) : State := ([],tail)
private def workS (z : Formula × List Formula × Word) : State := (z.1::z.2.1,z.2.2)

private noncomputable def oneStep : Procedure packed packed move := by
  let src := (Procedure.identity frame).precompose (fun z : State => (z.1.length,remaining z))
  let n := (Procedure.first Nat.bits bits).comp src
  let raw := (Procedure.second Nat.bits bits).comp src
  let isWork := Procedure.boolNot.comp (Procedure.binaryZero.comp n)
  apply Procedure.caseView splitState doneS workS (by rintro ⟨(_|⟨h,t⟩),tail⟩ <;> rfl)
  · exact isWork.congrFun (by rintro ⟨(_|⟨h,t⟩),tail⟩ <;> rfl)
  · exact (Procedure.identity _).result (fun _ => rfl)
  · let enter : Procedure (packed ∘ workS)
        (fun z : Formula × Word => headWire z.1 ++ z.2)
        (fun z => (z.1,remaining (children z.1++z.2.1,z.2.2))) :=
      (raw.precompose workS).result (fun z => by
        simp [Function.comp_def,remaining,workS,head_children z.1,List.append_assoc])
    let node := readHead.comp enter
    let degreeP := (Procedure.first Nat.bits bits).comp node
    let rest := (Procedure.second Nat.bits bits).comp node
    let pred := Procedure.binarySub.comp ((n.precompose workS).pair
      (Procedure.constant (packed ∘ workS) Nat.bits 1))
    let total := Procedure.binaryAdd.comp (degreeP.pair pred)
    exact (total.pair rest).result (fun z => by
      simp [Function.comp_def,workS,move,packed,remaining])

private def depthBits (xs : List Formula) := (xs.flatMap Formula.encode).length
private theorem head_pos (φ : Formula) : 0 < (headWire φ).length := by simp [headWire,Formula.tag]
private theorem formula_pos (φ : Formula) : 0 < φ.encode.length := by
  rw [head_children]; have := head_pos φ; simp only [List.length_append]; omega

private theorem step_lt (p : Formula) (ps : List Formula) :
    depthBits (children p++ps) < depthBits (p::ps) := by
  have := head_pos p
  simp only [depthBits,List.flatMap_append,List.flatMap_cons,List.length_append,head_children p]
  omega

private theorem cardinal_le (ps : List Formula) : ps.length ≤ depthBits ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have := formula_pos p
    simp only [depthBits,List.flatMap_cons,List.length_append,List.length_cons] at *
    omega

private theorem bounds (i : ℕ) (x : State) :
    depthBits (move^[i] x).1 ≤ depthBits x.1 ∧ (move^[i] x).2 = x.2 := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    rcases x with ⟨(_|⟨p,ps⟩),w⟩
    · exact ih ([],w)
    · obtain ⟨h,r⟩ := ih (children p++ps,w)
      exact ⟨h.trans (step_lt p ps).le,r⟩

private theorem finish (n : ℕ) (x : State) (hn : depthBits x.1 ≤ n) :
    (move^[n] x).1 = [] := by
  induction n generalizing x with
  | zero =>
    obtain ⟨ps,w⟩ := x
    apply List.length_eq_zero_iff.mp
    exact Nat.eq_zero_of_le_zero ((cardinal_le ps).trans hn)
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    rcases x with ⟨(_|⟨p,ps⟩),w⟩
    · exact ih ([],w) (Nat.zero_le _)
    · apply ih
      exact Nat.le_of_lt_succ ((step_lt p ps).trans_le hn)

/-- Identify the formula boundary on the public unframed tape, including subformulas
and every coded natural number. Return the exact trailing bits. -/
noncomputable def skipFormula :
    Procedure (fun x : Formula × Word => x.1.encode ++ x.2) bits Prod.snd := by
  let e := fun x : Formula × Word => x.1.encode++x.2
  let raw := (Procedure.identity bits).precompose e
  let fuel := Procedure.length.comp raw
  let initial : Procedure e packed (fun x => ([x.1],x.2)) :=
    ((Procedure.constant e Nat.bits 1).pair raw).result
      (fun x => by simp [packed,remaining,e,Function.comp_def])
  let Q : Polynomial ℕ := 4*Polynomial.X+2
  let loop := Procedure.runLoop fuel initial oneStep Q (by
    rintro ⟨φ,w⟩ i _
    let z := move^[i] ([φ],w)
    let N := (φ.encode++w).length+(packed ([φ],w)).length
    obtain ⟨bound,tail⟩ := bounds i ([φ],w)
    change depthBits z.1 ≤ depthBits [φ] at bound
    change z.2 = w at tail
    have base : depthBits [φ]=φ.encode.length := by simp [depthBits]
    have small := (cardinal_le z.1).trans bound
    have hb : z.1.length.size ≤ z.1.length := Nat.size_le.mpr (Nat.lt_two_pow_self)
    have hw : φ.encode.length+w.length ≤ N := by simp [N]
    change (packed z).length≤Q.eval N
    simp only [packed,frame,prodCode,pairBits_length,remaining,List.length_append,id_eq,Q,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,←Nat.size_eq_bits_len]
    rw [← Nat.size_eq_bits_len] at hb
    change 2*z.1.length.bits.length + (depthBits z.1 + z.2.length) + 1 ≤ _
    rw [tail]
    omega)
  let src := (Procedure.identity frame).precompose (fun z : State => (z.1.length,remaining z))
  exact ((Procedure.second Nat.bits bits).comp (src.comp loop)).congrFun (fun x => by
    let i := (e x).length
    change remaining (move^[i] ([x.1],x.2)) = x.2
    have h : depthBits [x.1] ≤ i := by simp [depthBits,i,e]
    simp [remaining,finish i ([x.1],x.2) h,(bounds i ([x.1],x.2)).2])

end MetricMSO.Compiler.Syntax

end CourcelleFormulaBoundary

section CourcelleCompilerWeights

-- CourcelleCompilerWeights
namespace MetricMSO.Compiler
open OAI.ExactQuantumFactoring.BitStackProgram
open ExponomialAssortment.FPTAS (encodeNat encodeInt)

namespace FileLocalCourcelleCompilerWeightsbits
abbrev bits := (id : Word → Word)
end FileLocalCourcelleCompilerWeightsbits
open FileLocalCourcelleCompilerWeightsbits (bits)

open Classical in
noncomputable def weightNumbers {I : Instance} {rV rE : ℕ} (w : Weights I rV rE) : List ℤ :=
  (List.ofFn fun i => List.ofFn fun a : Fin I.n => w.wV i a).flatten ++
  (List.ofFn fun i => (List.ofFn fun a : Fin I.n => (List.ofFn fun b : Fin I.n =>
    if a < b ∧ I.G.Adj a b then [w.wE i s(a,b)] else []).flatten).flatten).flatten

private theorem flat_flat {A B : Type} (g : A → List B) (xs : List (List A)) :
    xs.flatten.flatMap g = (xs.map (fun l => l.flatMap g)).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem weight_wire {I : Instance} {rV rE : ℕ} (w : Weights I rV rE) :
    (weightNumbers w).flatMap encodeInt = encodeWeights w := by
  classical
  simp only [weightNumbers,encodeWeights,List.flatMap_append,flat_flat,List.map_ofFn,Function.comp_def]
  congr 1
  · simp [List.flatMap_def,List.map_ofFn,Function.comp_def]
  · congr 1; congr 1; funext i; congr 1; congr 1; funext a; congr 1; congr 1; funext b
    split <;> simp

noncomputable def inputWeights (x : Input) := if x.task.weighted then weightNumbers x.w else []
private noncomputable def logicTail (x : Input) :=
  encodeNat x.rV ++ encodeNat x.rE ++ (inputWeights x).flatMap encodeInt

private theorem suffix_logic (x : Input) : suffix x = x.φ.encode ++ logicTail x := by
  cases h : x.task.weighted <;> simp [suffix,logicTail,inputWeights,h,weight_wire,List.append_assoc]

private abbrev weightE := BinaryDelimitedList.encode intCode
abbrev logicE := prodCode bits (prodCode Nat.bits (prodCode Nat.bits weightE))

noncomputable def logicParts (x : Input) := (x.φ.encode,x.rV,x.rE,inputWeights x)

/-- Separate syntax, free arities and signed weights at their actual positions in the input. -/
noncomputable def parseLogic : Procedure suffix logicE logicParts := by
  let F := (BinaryDelimitedList.retainPrefix Formula.encode Syntax.skipFormula).precompose
    (fun x : Input => (x.φ,logicTail x))
  let framed := F.congrEncoding (fun x => (suffix_logic x).symm) (fun _ => rfl)
  let formula := (Procedure.first Formula.encode bits).comp framed
  let dataP := (Procedure.second Formula.encode bits).comp framed
  let read := BinaryDelimitedList.parseReverse encodeInt intCode (fun z => by simp [encodeInt])
    BinaryTM2.self_delimiting_arithmetic_codecs.2.1.1.some
  let ints : Procedure (List.flatMap encodeInt) weightE id := ((BinaryDelimitedList.reverse intCode 0).comp read).congrFun (fun x => by simp [Function.comp_def])
  let args := Compiled.Header.natField (Compiled.Header.natField ints)
  let packed : Procedure suffix (Compiled.Header.underNat (Compiled.Header.underNat (List.flatMap encodeInt)))
      (fun x => (x.rV,x.rE,inputWeights x)) :=
    dataP.result (fun x => by simp [Function.comp_def,logicTail,Compiled.Header.underNat,List.append_assoc])
  let syntaxWord : Procedure suffix bits (fun x => x.φ.encode) := formula.result (fun _ => rfl)
  exact syntaxWord.pair (args.comp packed)

private noncomputable def lastField : Procedure recordCode bits (fun z => z.2.2.2.2.2.2.2) := by
  let t1 := prodCode bits bits
  let t2 := prodCode Nat.bits t1
  let t3 := prodCode bits t2
  let t4 := prodCode Nat.bits t3
  let t5 := prodCode bits t4
  let t6 := prodCode Nat.bits t5
  let a := Procedure.second Nat.bits t6
  let b := (Procedure.second Nat.bits t5).comp a
  let c := (Procedure.second bits t4).comp b
  let d := (Procedure.second Nat.bits t3).comp c
  let e := (Procedure.second bits t2).comp d
  let f := (Procedure.second Nat.bits t1).comp e
  exact (Procedure.second bits bits).comp f

noncomputable def readLogic : Procedure Input.code logicE logicParts := by
  let raw : Procedure Input.code suffix id := (lastField.comp parseInput).result (fun _ => rfl)
  exact parseLogic.comp raw

end MetricMSO.Compiler

end CourcelleCompilerWeights

section CourcelleCompilerPreparation

-- CourcelleCompilerPreparation
namespace MetricMSO.Compiler
open HMBinPacking BinaryTM2.Parameter OAI.ExactQuantumFactoring.BitStackProgram
open Lax759944.BinaryWordEncoding Lax689794.GraphWords PlantedSubgraphLD
open Decomposition
open Archive (wire)
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace FileLocalCourcelleCompilerPreparationbits
abbrev bits := (id : List Bool → List Bool)
end FileLocalCourcelleCompilerPreparationbits
open FileLocalCourcelleCompilerPreparationbits (bits)
abbrev preparedE := prodCode Input.code dCode

noncomputable def graphP : Procedure Input.code graphE (fun x => (x.I.n,adjBits x.I)) := by
  let row := prodCode bits (prodCode Nat.bits (prodCode bits (prodCode Nat.bits (prodCode bits bits))))
  let dataP := (Procedure.second Nat.bits (prodCode Nat.bits row)).comp parseInput
  let n := (Procedure.first Nat.bits row).comp dataP
  let mat := (Procedure.first bits (prodCode Nat.bits (prodCode bits (prodCode Nat.bits (prodCode bits bits))))).comp
    ((Procedure.second Nat.bits row).comp dataP)
  let un := capUnary.comp (n.pair (Procedure.length.comp mat))
  exact (un.pair mat).congrFun (by
    intro x
    change (min x.I.n (adjBits x.I).length,_) = _
    have eq : (adjBits x.I).length=x.I.n*x.I.n := rectangle _ _ _
    rw [eq,min_eq_left (Nat.le_mul_self _)] <;> rfl)

noncomputable def parameter (x : Input) := x.φ.length + tw x.I.G

private noncomputable def decodeSuccess :
    Procedure (fun D => wire (encode (1::D))) dCode id := by
  let r := readDecomposition.precompose (fun D : List ℕ => 1::D)
  exact ((Procedure.second Nat.bits dCode).comp ((BinaryDelimitedList.uncons Nat.bits 0).comp r)).congrFun (fun _ => rfl)

/-- Preserve the instance on the tape while computing and decoding a minimum-width
nice decomposition. Every later phase receives both words on the same machine. -/
theorem prepare_decomposition :
    ∃ D : Input → List ℕ, (∀ x, NiceDecomposition x.I.G (tw x.I.G) (D x)) ∧
      Computes parameter Input.code (fun x => preparedE (x,D x)) := by
  obtain ⟨M,f,hf,d,run⟩ := Archive.tree_decomposition_machine
  have spec (x : Input) := run x.task x.I x.φ x.rV x.rE x.w
  choose D valid ret using spec
  let out := fun x => wire (encode (1::D x))
  have result : Computes parameter Input.code out := by
    refine ⟨M,fun k n => upper f k*(n+1)^d,
      (Archive.FPTBound.parameter (upper_computable hf)).mul
        ((Archive.FPTBound.input.add (Archive.FPTBound.constant 1)).pow d),?_⟩
    intro x
    exact weak_time (ret x) (Nat.mul_le_mul_right _ (below_upper f (Nat.le_add_left _ _)))
  have nums : Computes parameter Input.code (dCode ∘ D) := result.thenRun (ofProcedure (decodeSuccess.precompose D))
  exact ⟨D,valid,nums.retain⟩

noncomputable def widthP : Procedure preparedE unaryCode (fun z => maxBag z.1.I.n z.2) := by
  let x := Procedure.first Input.code dCode
  let n := (Procedure.first unaryCode bits).comp (graphP.comp x)
  exact maxBagP.comp (n.pair (Procedure.second Input.code dCode))

noncomputable def effectiveParameter (z : Input × List ℕ) := z.1.φ.length + maxBag z.1.I.n z.2

noncomputable def effectiveParameterP : Procedure preparedE unaryCode effectiveParameter := by
  let logic := readLogic.comp (Procedure.first Input.code dCode)
  let syntaxWord := (Procedure.first bits (prodCode Nat.bits (prodCode Nat.bits (BinaryDelimitedList.encode intCode)))).comp logic
  let sum := Procedure.append.comp (((Procedure.identity bits).precompose unaryCode).comp (Procedure.length.comp syntaxWord) |>.pair
    (((Procedure.identity bits).precompose unaryCode).comp widthP))
  exact sum.result (fun z => by
    change List.replicate z.1.φ.length true ++ List.replicate (maxBag z.1.I.n z.2) true = List.replicate (z.1.φ.length+maxBag z.1.I.n z.2) true
    rw [List.replicate_add])

/-- Add any computable primitive-recursive unary padding needed by the finite automaton.
The padding is computed uniformly from the measured formula and maximum bag size. -/
theorem prepare_with_padding {g : ℕ → ℕ} (hg : Primrec g) :
    ∃ D : Input → List ℕ, (∀ x, NiceDecomposition x.I.G (tw x.I.G) (D x)) ∧
      Computes parameter Input.code (fun x => prodCode preparedE unaryCode ((x,D x),g (effectiveParameter (x,D x)))) := by
  obtain ⟨D,hd,prep⟩ := prepare_decomposition
  let n := fun x => effectiveParameter (x,D x)
  have read : Computes parameter Input.code (unaryCode ∘ n) := prep.thenRun (ofProcedure (effectiveParameterP.precompose (fun x : Input => (x,D x))))
  have small (x : Input) : n x ≤ parameter x+1 := by
    have h := (maxBag_spec (hd x)).2
    change x.φ.length+maxBag x.I.n (D x) ≤ x.φ.length+tw x.I.G+1; omega
  have padded := read.thenRun (parameterRun hg Computable.succ small)
  exact ⟨D,hd,prep.pair padded⟩

end
end MetricMSO.Compiler

end CourcelleCompilerPreparation

section CourcellePredicateTape

-- CourcellePredicateTape
namespace MetricMSO.Compiler
open OAI.ExactQuantumFactoring.BitStackProgram
open MetricMSO.Incidence
namespace FileLocalCourcellePredicateTapebits
abbrev bits := (id : Word → Word)
end FileLocalCourcellePredicateTapebits
open FileLocalCourcellePredicateTapebits (bits)
abbrev Signature := ℕ × (ℕ × Word) × (ℕ × Word)
abbrev planeE := prodCode unaryCode bits
abbrev signatureE := prodCode Nat.bits (prodCode planeE planeE)

noncomputable def signature (x : Input) : Signature :=
  let cap := BinaryDelimitedList.sealed x.φ.encode
  (x.I.n,(min cap (min x.I.q (vertexBits x.I).length),vertexBits x.I),
    (min cap (min x.I.q' (edgeBits x.I).length),edgeBits x.I))

noncomputable def signatureP : Procedure Input.code signatureE signature := by
  let t1 := prodCode bits bits
  let t2 := prodCode Nat.bits t1
  let t3 := prodCode bits t2
  let t4 := prodCode Nat.bits t3
  let t5 := prodCode bits t4
  let r := (Procedure.second Nat.bits (prodCode Nat.bits t5)).comp parseInput
  let n := (Procedure.first Nat.bits t5).comp r
  let next := (Procedure.second Nat.bits t5).comp r
  let vp := (Procedure.second bits t4).comp next
  let vs := (Procedure.second Nat.bits t3).comp vp
  let vmat := (Procedure.first bits t2).comp vs
  let ep := (Procedure.second bits t2).comp vs
  let es := (Procedure.second Nat.bits t1).comp ep
  let emat := (Procedure.first bits bits).comp es
  let vn := (Procedure.first Nat.bits t3).comp vp
  let en := (Procedure.first Nat.bits t1).comp ep
  let word := (Procedure.first bits (prodCode Nat.bits (prodCode Nat.bits (BinaryDelimitedList.encode intCode)))).comp readLogic
  let cap := BinaryDelimitedList.sealP.comp word
  let vc := Decomposition.capUnary.comp (cap.pair (Decomposition.capUnary.comp (vn.pair (Procedure.length.comp vmat))))
  let ec := Decomposition.capUnary.comp (cap.pair (Decomposition.capUnary.comp (en.pair (Procedure.length.comp emat))))
  exact n.pair ((vc.pair vmat).pair (ec.pair emat))

def vcheck (s : Signature) (p : VertexPair) (j : ℕ) :=
  diagonal p && (s.2.1.2[j*s.1+p.1]?).getD false
def echeck (s : Signature) (p : VertexPair) (j : ℕ) :=
  !diagonal p && (s.2.2.2[(j*s.1+p.1)*s.1+p.2]?).getD false
def flags (s : Signature) (p : VertexPair) :=
  ((List.range s.2.1.1).map (vcheck s p),(List.range s.2.2.1).map (echeck s p))

noncomputable def flagsP : Procedure (prodCode signatureE pointE) (prodCode bits bits) (fun z => flags z.1 z.2) := by
  let arg := prodCode signatureE pointE
  let c := Procedure.first signatureE pointE
  let p := Procedure.second signatureE pointE
  let loop := Procedure.first arg Nat.bits
  let j := Procedure.second arg Nat.bits
  let n := (Procedure.first Nat.bits (prodCode planeE planeE)).comp c
  let both := (Procedure.second Nat.bits (prodCode planeE planeE)).comp c
  let v := (Procedure.first planeE planeE).comp both
  let e := (Procedure.second planeE planeE).comp both
  let a := (Procedure.first Nat.bits Nat.bits).comp p
  let b := (Procedure.second Nat.bits Nat.bits).comp p
  let d := Compiled.Eval.natEq.comp p
  let row := Procedure.binaryAdd.comp ((Procedure.binaryMul.comp (j.pair (n.comp loop))).pair (a.comp loop))
  let cell := Procedure.binaryAdd.comp ((Procedure.binaryMul.comp (row.pair (n.comp loop))).pair (b.comp loop))
  let peek := Procedure.head.comp ((Procedure.second bits bits).comp Compiled.Header.takeDrop)
  let vi := Procedure.boolAnd.comp ((d.comp loop).pair (peek.comp (row.pair (((Procedure.second unaryCode bits).comp v).comp loop))))
  let ei := Procedure.boolAnd.comp ((Procedure.boolNot.comp (d.comp loop)).pair (peek.comp (cell.pair (((Procedure.second unaryCode bits).comp e).comp loop))))
  let vs := BinaryDelimitedList.flagsP.comp (BinaryDelimitedList.rangeIn ((Procedure.first unaryCode bits).comp v) vi)
  let es := BinaryDelimitedList.flagsP.comp (BinaryDelimitedList.rangeIn ((Procedure.first unaryCode bits).comp e) ei)
  exact (vs.pair es).congrFun (fun z => by
    simp [Function.comp_def,flags,vcheck,echeck,diagonal,List.headD_eq_head?_getD,List.head?_drop])

theorem sealed_lower (w : Word) : 2^w.length ≤ BinaryDelimitedList.sealed w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change 2^(w.length+1) ≤ Nat.bit b (BinaryDelimitedList.sealed w)
    rw [pow_succ,Nat.bit_val];omega

theorem sealed_upper (w : Word) : BinaryDelimitedList.sealed w < 2^(w.length+1) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    change 2^(w.length+1+1) > Nat.bit b (BinaryDelimitedList.sealed w)
    rw [pow_succ _ (w.length+1),Nat.bit_val];cases b <;> simp_all <;> omega

private theorem flat_row {A : Type} {q n : ℕ} (f : Fin q → List A) (h : ∀ i,(f i).length=n)
    (i : Fin q) (j : ℕ) (hj : j<n) :
    ((List.ofFn f).flatten[i.val*n+j]?) = (f i)[j]? := by
  induction q with
  | zero => exact Fin.elim0 i
  | succ q ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [List.ofFn_succ,List.flatten_cons,List.getElem?_append_left (by simpa [h] using hj)]
      simp
    · rw [List.ofFn_succ,List.flatten_cons,List.getElem?_append_right (by simp [h,Fin.val_succ,Nat.succ_mul];omega)]
      rw [h,show i.succ.val*n+j-n = i.val*n+j by simp [Fin.val_succ,Nat.succ_mul];omega]
      exact ih _ (fun i => h i.succ) i

private theorem sample_at (n j : ℕ) (f : ℕ → Bool) :
    ((((List.range n).map f)[j]?).getD false) = if j<n then f j else false := by
  by_cases h : j<n <;> simp [h,List.getElem?_range]

open Classical in
theorem flags_spec (x : Input) (p : Entity x.I) (j : ℕ) (hj : j<2^x.φ.length) :
    let f := flags (signature x) (entityPair x.I p)
    ((f.1[j]?).getD false = decide (vertexPredicate x.I j p)) ∧
    ((f.2[j]?).getD false = decide (edgePredicate x.I j p)) := by
  have hc := hj.trans_le (sealed_lower x.φ.encode)
  have nz : 0<x.I.n := by
    rcases p with a|b
    · have := a.isLt;omega
    · have := b.val.inf.isLt;omega
  have qv : x.I.q ≤ (vertexBits x.I).length := by
    change _ ≤ (List.ofFn _).flatten.length
    rw [rectangle];exact Nat.le_mul_of_pos_right _ nz
  have qe : x.I.q' ≤ (edgeBits x.I).length := by
    unfold edgeBits
    have h (q : ℕ) (f : Fin q → Fin x.I.n → Fin x.I.n → Bool) :
        (List.ofFn fun k => (List.ofFn fun a => List.ofFn (f k a)).flatten).flatten.length = q*(x.I.n*x.I.n) := by
      induction q with
      | zero => simp
      | succ q ih => rw [List.ofFn_succ,List.flatten_cons,List.length_append,rectangle,ih,Nat.succ_mul];omega
    rw [h];exact Nat.le_mul_of_pos_right _ (Nat.mul_pos nz nz)
  change ((((List.range _).map _)[j]?).getD false = _) ∧ ((((List.range _).map _)[j]?).getD false = _)
  rw [sample_at,sample_at]
  have vlimit : (signature x).2.1.1=min (BinaryDelimitedList.sealed x.φ.encode) x.I.q := by simp only [signature,min_eq_left qv]
  have elimit : (signature x).2.2.1=min (BinaryDelimitedList.sealed x.φ.encode) x.I.q' := by simp only [signature,min_eq_left qe]
  rw [vlimit,elimit]
  have df (d : Decidable False) : @decide False d = false := @decide_eq_false False d id
  rcases p with a|b
  · by_cases hv : j<x.I.q
    · have idx : j < min (BinaryDelimitedList.sealed x.φ.encode) x.I.q := lt_min hc hv
      simp [idx,hc,entityPair,vcheck,echeck,diagonal,signature,vertexPredicate,edgePredicate,hv,
        qv,qe,vertexBits,flat_bit (fun j a => decide (a∈x.I.vpred j)) (⟨j,hv⟩ : Fin x.I.q) a] <;> exact df _
    · have no : ¬j < min (BinaryDelimitedList.sealed x.φ.encode) x.I.q := fun h => hv (lt_min_iff.mp h).2
      simp [no,hv,entityPair,vcheck,echeck,diagonal,signature,qv,qe,vertexPredicate,edgePredicate] <;> exact df _
  · by_cases he : j<x.I.q'
    · have idx : j < min (BinaryDelimitedList.sealed x.φ.encode) x.I.q' := lt_min hc he
      let val := fun k : Fin x.I.q' => (List.ofFn fun a : Fin x.I.n => List.ofFn fun c : Fin x.I.n =>
        decide (s(a,c)∈x.I.epred k)).flatten
      have small : b.val.inf.val*x.I.n+b.val.sup.val < x.I.n*x.I.n :=
        calc _ < b.val.inf.val*x.I.n+x.I.n := Nat.add_lt_add_left b.val.sup.isLt _
             _ = (b.val.inf.val+1)*x.I.n := by ring
             _ ≤ _ := Nat.mul_le_mul_right _ b.val.inf.isLt
      have cell := flat_row val (fun k => rectangle _ _ _) (⟨j,he⟩ : Fin x.I.q') _ small
      have coord : (j*x.I.n+b.val.inf.val)*x.I.n+b.val.sup.val = j*(x.I.n*x.I.n)+(b.val.inf.val*x.I.n+b.val.sup.val) := by ring
      simp only [val,flat_bit,sorted_edge] at cell
      simp [idx,hc,ends_ne,entityPair,vcheck,echeck,diagonal,signature,vertexPredicate,edgePredicate,he,
        qv,qe,edgeBits,coord,cell] <;> exact df _
    · have no : ¬j < min (BinaryDelimitedList.sealed x.φ.encode) x.I.q' := fun h => he (lt_min_iff.mp h).2
      simp [no,he,entityPair,vcheck,echeck,diagonal,signature,vertexPredicate,edgePredicate,ends_ne,qv,qe] <;> exact df _

end MetricMSO.Compiler

end CourcellePredicateTape

section CourcellePartitionTape

-- CourcellePartitionTape
namespace MetricMSO.Compiler.PartitionTape
open OAI.ExactQuantumFactoring.BitStackProgram BinaryTreeAutomata
open MetricMSO.Incidence.Partition

abbrev Point := ℕ × ℕ
abbrev Token := Option Point
abbrev TapeTree := List Token

def tokenE : Token → Word
  | none => []
  | some p => true::pointE p
abbrev clusterE := BinaryDelimitedList.encode tokenE
abbrev forestE := BinaryDelimitedList.encode clusterE

def join (xs ys : TapeTree) : TapeTree :=
  if xs.isEmpty then ys else if ys.isEmpty then xs else none::(xs++ys)

def termSequence {E : Type} (f : E → Point) : Term E Unit → TapeTree
  | .leaf e => [some (f e)]
  | .node _ l r => none::(termSequence f l++termSequence f r)

def clusterSequence {E : Type} (f : E → Point) : Cluster E → TapeTree
  | none => []
  | some t => termSequence f t

theorem term_nonempty {E : Type} (f : E → Point) (t : Term E Unit) :
    (termSequence f t).isEmpty = false := by cases t <;> rfl

theorem seq_merge {E : Type} (f : E → Point) (x y : Cluster E) :
    clusterSequence f (merge x y) = join (clusterSequence f x) (clusterSequence f y) := by
  cases x <;> cases y <;> simp [merge,clusterSequence,join,term_nonempty,termSequence]

noncomputable def joinP : Procedure (prodCode clusterE clusterE) clusterE (fun z => join z.1 z.2) := by
  let enc := prodCode clusterE clusterE
  let a := Procedure.first clusterE clusterE
  let b := Procedure.second clusterE clusterE
  let empty := BinaryDelimitedList.isEmptyP tokenE
  let body := BinaryDelimitedList.appendP tokenE
  let branch := (BinaryDelimitedList.cons tokenE).comp ((Procedure.constant enc tokenE none).pair body)
  exact Procedure.conditional (empty.comp a) b (Procedure.conditional (empty.comp b) a branch)

theorem join_size (x y : TapeTree) :
    (clusterE (join x y)).length ≤ (clusterE x).length+(clusterE y).length+1 := by
  unfold join
  split
  · omega
  · split
    · omega
    · have eq := BinaryDelimitedList.wire_append tokenE x y
      change (true::pairBits [] (clusterE (x++y))).length ≤ _
      simp only [List.length_cons,pairBits_length,List.length_nil] at *
      change (clusterE (x++y)).length+1 = (clusterE x).length+(clusterE y).length at eq
      omega

private noncomputable def leafP : Procedure pointE clusterE (fun p => [some p]) := by
  let tag := Procedure.prepend pointE [true]
  let head : Procedure pointE tokenE some := tag.result (by intro p; rfl)
  exact (BinaryDelimitedList.cons tokenE).comp (head.pair (Procedure.constant pointE clusterE []))

def localShapes (xs : List Point) := xs.foldr (fun p rest => join [some p] rest) []

theorem local_seq {E : Type} (f : E → Point) (xs : List E) :
    clusterSequence f (localTree xs) = localShapes (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [localTree,seq_merge,ih]; rfl

private theorem local_size (xs : List Point) (acc : TapeTree) :
    (clusterE (xs.foldl (fun a p => join [some p] a) acc)).length ≤ (clusterE acc).length+4*(pointsE xs).length := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    have old := ih (join [some x] acc)
    have one := join_size [some x] acc
    change _ ≤ (clusterE acc).length+4*(true::pairBits (pointE x) (pointsE xs)).length
    change (clusterE (join [some x] acc)).length ≤ (true::pairBits (true::pointE x) [false]).length+_+1 at one
    simp only [List.length_cons,pairBits_length,List.length_nil] at one ⊢
    change (clusterE (xs.foldl _ (join [some x] acc))).length ≤ _
    omega

noncomputable def localShapesP : Procedure pointsE clusterE localShapes := by
  let ctx := fun _ : Unit => ([] : Word)
  let e := prodCode pointE clusterE
  let pair := Procedure.second ctx e
  let a := (Procedure.first pointE clusterE).comp pair
  let b := (Procedure.second pointE clusterE).comp pair
  let step := joinP.comp ((leafP.comp a).pair b)
  let rev := BinaryDelimitedList.reverse pointE (0,0)
  let P := BinaryDelimitedList.foldInput ctx pointE clusterE (0,0) step (Procedure.constant pointsE ctx ())
    rev (Procedure.constant pointsE clusterE []) (BinaryDelimitedList.countP pointE (0,0)) (by simp)
    (4*Polynomial.X+1) (by
      intro xs i _
      change (clusterE (((xs.reverse.take i).foldl (fun a p => join [some p] a) []))).length ≤ _
      have h := local_size (xs.reverse.take i) []
      have sub := BinaryDelimitedList.wire_sublist pointE (List.take_sublist i xs.reverse)
      change (pointsE (xs.reverse.take i)).length ≤ (pointsE xs.reverse).length at sub
      change (clusterE _).length ≤ 1+4*(pointsE (xs.reverse.take i)).length at h
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
      change _ ≤ 4*(xs.length+(prodCode ctx (prodCode pointsE clusterE) ((),xs.reverse,[])).length)+1
      simp only [prodCode,pairBits_length]
      omega)
  exact P.congrFun (by intro xs; simp [localShapes,List.foldl_reverse])

end MetricMSO.Compiler.PartitionTape

end CourcellePartitionTape

section BinaryTapeListSlices

-- BinaryTapeListSlices
namespace BinaryDelimitedList
open OAI.ExactQuantumFactoring.BitStackProgram
variable {A : Type}
namespace FileLocalBinaryTapeListSlicesbits
abbrev bits := (id : Word → Word)
end FileLocalBinaryTapeListSlicesbits
open FileLocalBinaryTapeListSlicesbits (bits)

/-- Split a framed array at a binary offset. The unary loop count is capped at the
number of stored fields, including when the offset has a large binary value. -/
noncomputable def splitP (e : A → Word) (a : A) :
    Procedure (prodCode Nat.bits (encode e)) (prodCode (encode e) (encode e))
      (fun z => (z.2.take z.1,z.2.drop z.1)) := by
  let enc := prodCode Nat.bits (encode e)
  let offset := Procedure.first Nat.bits (encode e)
  let xs := Procedure.second Nat.bits (encode e)
  let length := (countP e a).comp xs
  let n := ((Procedure.identity bits).precompose unaryCode).comp length
  let sizes := MetricMSO.Compiled.Header.takeDrop.comp (offset.pair n)
  let left : Procedure enc unaryCode (fun z => min z.1 z.2.length) :=
    ((Procedure.first bits bits).comp sizes).result (fun z => by simp [Function.comp_def,unaryCode,List.take_replicate])
  let right : Procedure enc unaryCode (fun z => z.2.length-z.1) :=
    ((Procedure.second bits bits).comp sizes).result (fun z => by simp [Function.comp_def,unaryCode,List.drop_replicate])
  let arg := Procedure.first enc Nat.bits
  let j := Procedure.second enc Nat.bits
  let base := xs.comp arg
  let getAt := get e a
  let front := rangeIn left (getAt.comp (j.pair base))
  let plus := Procedure.binaryAdd.comp ((offset.comp arg).pair j)
  let back := rangeIn right (getAt.comp (plus.pair base))
  exact (front.pair back).congrFun (by
    rintro ⟨i,xs⟩
    apply Prod.ext
    · apply List.ext_getElem
      · simp [Function.comp_def]
      · intro j h h'
        have hj : j<xs.length := (by simpa using h' : j < min i xs.length).trans_le (min_le_right _ _)
        simp [Function.comp_def,List.getElem?_eq_getElem hj]
    · apply List.ext_getElem
      · simp [Function.comp_def]
      · intro j h h'
        have hj : i+j<xs.length := by simp at h'; omega
        simp [Function.comp_def,List.getElem?_eq_getElem hj])

end BinaryDelimitedList

end BinaryTapeListSlices

section CourcelleTreeSegments

-- CourcelleTreeSegments
namespace MetricMSO.Compiler.PartitionTape
open OAI.ExactQuantumFactoring.BitStackProgram BinaryTreeAutomata
namespace FileLocalCourcelleTreeSegmentsbits
abbrev bits := (id : Word → Word)
end FileLocalCourcelleTreeSegmentsbits
open FileLocalCourcelleTreeSegmentsbits (bits)
namespace FileLocalCourcelleTreeSegmentsunitE
abbrev unitE := fun _ : Unit => ([] : Word)
end FileLocalCourcelleTreeSegmentsunitE
open FileLocalCourcelleTreeSegmentsunitE (unitE)

noncomputable def leafFlagP : Procedure tokenE Procedure.boolCode Option.isSome :=
  (Procedure.head.precompose tokenE).congrFun (by rintro (_|p) <;> rfl)

noncomputable def valueP : Procedure tokenE pointE (fun u => u.getD (0,0)) := by
  let content := Procedure.tail.precompose tokenE
  let fallback := Procedure.constant tokenE bits (pointE (0,0))
  exact (Procedure.conditional leafFlagP content fallback).result (by rintro (_|p) <;> rfl)

def items (xs : TapeTree) := (xs.filter Option.isSome).map (fun p => p.getD (0,0))

noncomputable def itemsP : Procedure clusterE pointsE items := by
  let test := leafFlagP.comp (Procedure.second unitE tokenE)
  let xs := (BinaryDelimitedList.filterWith unitE tokenE none test).comp
    ((Procedure.constant clusterE unitE ()).pair (Procedure.identity clusterE))
  let unpack := BinaryDelimitedList.mapP tokenE pointE none (0,0) valueP 2 (by
    rintro (_|p)
    · decide
    · simp [tokenE] <;> omega)
  exact unpack.comp xs

theorem items_sequence {E : Type} (f : E → Point) (t : Term E Unit) :
    items (termSequence f t) = t.leafList.map f := by
  induction t with
  | leaf => rfl
  | node _ l r il ir =>
    simp only [termSequence,items,List.filter_cons,Option.isSome_none,Bool.false_eq_true,if_false,
      List.filter_append,List.map_append,Term.leafList] at *; rw [il,ir]

private def scan (s : ℕ × ℕ) (token : Token) : ℕ × ℕ :=
  if s.1=0 then s else (if token.isSome then s.1-1 else s.1+1,s.2+1)

private abbrev counters := prodCode unaryCode unaryCode

private noncomputable def scanP : Procedure (prodCode unitE (prodCode tokenE counters)) counters
    (fun z => scan z.2.2 z.2.1) := by
  let e := prodCode unitE (prodCode tokenE counters)
  let args := Procedure.second unitE (prodCode tokenE counters)
  let t := (Procedure.first tokenE counters).comp args
  let state := (Procedure.second tokenE counters).comp args
  let pending := (Procedure.first unaryCode unaryCode).comp state
  let n := (Procedure.second unaryCode unaryCode).comp state
  let down : Procedure e unaryCode (fun z => z.2.2.1-1) :=
    (Procedure.tail.comp (((Procedure.identity bits).precompose unaryCode).comp pending)).result
      (fun z => by simp [Function.comp_def,unaryCode,List.tail_replicate])
  let count := Procedure.conditional (leafFlagP.comp t) down (Procedure.unarySuccessor.comp pending)
  let empty := Procedure.binaryZero.comp (Procedure.unaryToBits.comp pending)
  exact (Procedure.conditional empty state (count.pair (Procedure.unarySuccessor.comp n))).congrFun (fun z => by simp [Function.comp_def,scan])

private theorem scan_bound (xs : TapeTree) (s : ℕ × ℕ) :
    (xs.foldl scan s).1 ≤ s.1+xs.length ∧ (xs.foldl scan s).2 ≤ s.2+xs.length := by
  induction xs generalizing s with
  | nil => simp
  | cons t ts ih =>
    have h := ih (scan s t)
    simp only [List.foldl_cons,List.length_cons]
    by_cases e : s.1=0 <;> cases b : t.isSome <;> simp [scan,e,b] at h ⊢ <;> omega

def cutLength (xs : TapeTree) := (xs.foldl scan (1,0)).2

noncomputable def cutLengthP : Procedure clusterE unaryCode cutLength := by
  let init := Procedure.constant clusterE counters (1,0)
  let run := BinaryDelimitedList.foldInput unitE tokenE counters none scanP (Procedure.constant clusterE unitE ())
    (Procedure.identity clusterE) init (BinaryDelimitedList.countP tokenE none) (fun _ => le_rfl)
    (3*Polynomial.X+5) (by
      intro xs i hi
      change (counters ((xs.take i).foldl scan (1,0))).length ≤ _
      obtain ⟨a,b⟩ := scan_bound (xs.take i) (1,0)
      have len := List.length_take_le i xs
      simp only [counters,prodCode,pairBits_length,unaryCode,List.length_replicate,
        Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
      dsimp only at a b; omega)
  exact (Procedure.second unaryCode unaryCode).comp run

private theorem stopped (xs : TapeTree) (j : ℕ) : xs.foldl scan (0,j) = (0,j) := by
  induction xs with
  | nil => rfl
  | cons t xs ih => exact ih

private theorem scan_sequence {E : Type} (f : E → Point) (t : Term E Unit) (i j : ℕ) :
    (termSequence f t).foldl scan (i+1,j) = (i,j+(termSequence f t).length) := by
  induction t generalizing i j with
  | leaf => simp [termSequence,scan]
  | node _ l r il ir =>
    change ((termSequence f l++termSequence f r).foldl scan ((i+1)+1,j+1)) = _
    rw [List.foldl_append,il,ir]
    simp [termSequence]; omega

def splitTerm (xs : TapeTree) := (xs.take (cutLength xs),xs.drop (cutLength xs))

noncomputable def splitTermP : Procedure clusterE (prodCode clusterE clusterE) splitTerm :=
  (BinaryDelimitedList.splitP tokenE none).comp ((Procedure.unaryToBits.comp cutLengthP).pair (Procedure.identity clusterE))

theorem split_sequence {E : Type} (f : E → Point) (t : Term E Unit) (tail : TapeTree) :
    splitTerm (termSequence f t++tail) = (termSequence f t,tail) := by
  have len : cutLength (termSequence f t++tail) = (termSequence f t).length := by
    simp [cutLength,List.foldl_append,scan_sequence f t 0 0,stopped]
  simp [splitTerm,len]

end MetricMSO.Compiler.PartitionTape

end CourcelleTreeSegments

section CourcelleLayoutMachine

-- CourcelleLayoutMachine
namespace MetricMSO.Compiler.LayoutTape
open OAI.ExactQuantumFactoring.BitStackProgram MetricMSO.Archive
open BinaryTreeAutomata BinaryTreeAutomata.Relational BinaryTreeAutomata.Relational.Layout Incidence
open PartitionTape (Token TapeTree clusterE tokenE splitTerm items termSequence)

abbrev LayoutInput := ℕ × (ℕ × Word) × List Point
abbrev layoutE := prodCode unaryCode (prodCode graphE pointsE)
abbrev Label := Point ⊕ Table
abbrev labelE := caseCode pointE opE

def describe (c : LayoutInput) (xs : TapeTree) : Label :=
  let head := xs.headD none
  if head.isSome then .inl (head.getD (0,0)) else
    let l := splitTerm xs.tail
    let r := splitTerm l.2
    .inr (operator (c.1,c.2.1,c.2.2,items l.1,items r.1))

noncomputable def describeP : Procedure (prodCode layoutE clusterE) labelE (fun z => describe z.1 z.2) := by
  let arg := prodCode layoutE clusterE
  let c := Procedure.first layoutE clusterE
  let t := (BinaryDelimitedList.uncons tokenE none).comp (Procedure.second layoutE clusterE)
  let head := (Procedure.first tokenE clusterE).comp t
  let tail := (Procedure.second tokenE clusterE).comp t
  let l := PartitionTape.splitTermP.comp tail
  let r := PartitionTape.splitTermP.comp ((Procedure.second clusterE clusterE).comp l)
  let pl := PartitionTape.itemsP.comp ((Procedure.first clusterE clusterE).comp l)
  let pr := PartitionTape.itemsP.comp ((Procedure.first clusterE clusterE).comp r)
  let env := (Procedure.second unaryCode (prodCode graphE pointsE)).comp c
  let g := (Procedure.first graphE pointsE).comp env
  let all := (Procedure.second graphE pointsE).comp env
  let m := (Procedure.first unaryCode (prodCode graphE pointsE)).comp c
  let op := operatorP.comp (m.pair (g.pair (all.pair (pl.pair pr))))
  let v := PartitionTape.valueP.comp head
  let leaf : Procedure arg labelE (fun z => Sum.inl ((z.2.headD none).getD (0,0))) :=
    ((Procedure.prepend pointE [false]).comp v).result (fun _ => rfl)
  let node : Procedure arg labelE (fun z =>
    Sum.inr (operator (z.1.1,z.1.2.1,z.1.2.2,items (splitTerm z.2.tail).1,items (splitTerm (splitTerm z.2.tail).2).1))) :=
    ((Procedure.prepend opE [true]).comp op).result (fun _ => rfl)
  exact Procedure.conditional (PartitionTape.leafFlagP.comp head) leaf node

def describeAll (c : LayoutInput) : TapeTree → List Label
  | [] => []
  | t::ts => describe c (t::ts)::describeAll c ts

noncomputable def layoutP : Procedure (prodCode layoutE clusterE) (BinaryDelimitedList.encode labelE)
    (fun z => describeAll z.1 z.2) := by
  let enc := prodCode layoutE clusterE
  let tokens := Procedure.second layoutE clusterE
  let z := Procedure.first enc Nat.bits
  let j := Procedure.second enc Nat.bits
  let suffix := (Procedure.second clusterE clusterE).comp ((BinaryDelimitedList.splitP tokenE none).comp (j.pair (tokens.comp z)))
  let one := describeP.comp (((Procedure.first layoutE clusterE).comp z).pair suffix)
  let rows := BinaryDelimitedList.rangeIn ((BinaryDelimitedList.countP tokenE none).comp tokens) one
  exact rows.congrFun (by
    rintro ⟨c,xs⟩
    change (List.range xs.length).map (fun i => describe c (xs.drop i)) = describeAll c xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.length_cons,List.range_succ_eq_map]
      simpa only [List.map_cons,List.drop_zero,List.map_map,Function.comp_def,List.drop_succ_cons,describeAll] using congrArg (List.cons (describe c (x::xs))) ih)

def leafLabels {E B : Type} (f : E → Point) (op : B → Table) : Term E B → List Label
  | .leaf x => [.inl (f x)]
  | .node b l r => .inr (op b)::(leafLabels f op l++leafLabels f op r)

open scoped Classical in
theorem describe_sequence (I : Instance) (m : ℕ) (t : Term (Entity I) Unit) (suffix : TapeTree) :
    let c : LayoutInput := (m,(I.n,adjBits I),(entities I).map (entityPair I))
    describeAll c (termSequence (entityPair I) t++suffix) =
      leafLabels (entityPair I) tableOf (build (graphBits I) (entities I).toFinset m t) ++ describeAll c suffix := by
  let f := entityPair I
  let c : LayoutInput := (m,(I.n,adjBits I),(entities I).map f)
  let tree := build (graphBits I) (entities I).toFinset m
  change describeAll c (termSequence f t++suffix) = leafLabels f tableOf (tree t)++describeAll c suffix
  induction t generalizing suffix with
  | leaf x => rfl
  | node _ l r il ir =>
    let ls := termSequence f l
    let rs := termSequence f r
    have head : describe c (none::(ls++(rs++suffix))) =
        .inr (tableOf (op (graphBits I) (entities I).toFinset m l.leafList r.leafList)) := by
      change Sum.inr (operator (m,(I.n,adjBits I),(entities I).map f,
        items (splitTerm (ls++(rs++suffix))).1,items (splitTerm (splitTerm (ls++(rs++suffix))).2).1)) = _
      simp only [ls,rs,PartitionTape.split_sequence,PartitionTape.items_sequence]
      exact congrArg Sum.inr (operator_spec I m l.leafList r.leafList)
    change describeAll c (none::((ls++rs)++suffix)) = _
    rw [List.append_assoc,describeAll,head,il,ir]
    simp [tree,build,leafLabels,List.append_assoc]

end MetricMSO.Compiler.LayoutTape

end CourcelleLayoutMachine

section CourcelleParentMachine

-- CourcelleParentMachine
namespace MetricMSO.Compiler.Decomposition
open OAI.ExactQuantumFactoring.BitStackProgram
open Lax689794.GraphWords MetricMSO.Incidence

private abbrev parentE := prodCode unaryCode dCode
private def candidate (z : ℕ × List ℕ) (y : ℕ) :=
  decide (((kind z.2 y = 1 ∨ kind z.2 y = 2) ∧ z.1+1=y) ∨
    (kind z.2 y=3 ∧ (z.1+1=y ∨ z.1=other z.2 y)))

def findParent (z : ℕ × List ℕ) :=
  ((List.range (nodeLimit z.2)).find? (candidate z)).getD z.1

private noncomputable def candidateP : Procedure (prodCode unaryCode parentE) Procedure.boolCode
    (fun z => candidate z.2 z.1) := by
  let e := prodCode unaryCode parentE
  let y := Procedure.unaryToBits.comp (Procedure.first unaryCode parentE)
  let ctx := Procedure.second unaryCode parentE
  let x := (Procedure.unaryToBits.comp (Procedure.first unaryCode dCode)).comp ctx
  let D := (Procedure.second unaryCode dCode).comp ctx
  let c (v : ℕ) := Procedure.constant e Nat.bits v
  let base := Procedure.binaryMul.comp ((c 3).pair y)
  let field (v : ℕ) := (BinaryDelimitedList.get Nat.bits 0).comp ((Procedure.binaryAdd.comp ((c v).pair base)).pair D)
  let t := field 1
  let eq (v : ℕ) := Compiled.Eval.natEq.comp (t.pair (c v))
  let first := Compiled.Eval.natEq.comp ((Procedure.successor.comp x).pair y)
  let extra := Compiled.Eval.natEq.comp (x.pair (field 3))
  let unary := Procedure.boolAnd.comp ((Procedure.boolOr.comp ((eq 1).pair (eq 2))).pair first)
  let join := Procedure.boolAnd.comp ((eq 3).pair (Procedure.boolOr.comp (first.pair extra)))
  exact (Procedure.boolOr.comp (unary.pair join)).congrFun (fun z => by
    simp [Function.comp_def,candidate,kind,other,List.getD_eq_getElem?_getD] <;> rfl)

/-- Read the parent pointer of any bag in the decomposition's public record format. -/
noncomputable def parentP : Procedure parentE unaryCode findParent := by
  let n := nodeLimitP.comp (Procedure.second unaryCode dCode)
  let x := Procedure.first unaryCode dCode
  exact (Procedure.firstIndex parentE candidateP).comp ((Procedure.identity parentE).pair (n.pair x))

theorem parent_correct {I : Instance} {w : ℕ} {D : List ℕ} (hd : NiceDecomposition I.G w D)
    (x : Fin (nodeCount D)) : findParent (x.val,D) = (encodedParent D x).val := by
  unfold findParent
  rw [nodeLimit_correct hd,first_finite]
  rfl

end MetricMSO.Compiler.Decomposition

end CourcelleParentMachine

section CourcelleForestMachine

-- CourcelleForestMachine
namespace MetricMSO.Compiler.PartitionTape
open OAI.ExactQuantumFactoring.BitStackProgram
open MetricMSO.Incidence Decomposition Lax689794.GraphWords

def belongs (z : ℕ × List ℕ) (p : Point) := decide (homePair (p,z.2) = z.1)

private noncomputable def belongsP : Procedure (prodCode (prodCode Nat.bits dCode) pointE) Procedure.boolCode
    (fun z => belongs z.1 z.2) := by
  let ctx := Procedure.first (prodCode Nat.bits dCode) pointE
  let i := (Procedure.first Nat.bits dCode).comp ctx
  let D := (Procedure.second Nat.bits dCode).comp ctx
  let p := Procedure.second (prodCode Nat.bits dCode) pointE
  let h := Procedure.unaryToBits.comp (homeP.comp (p.pair D))
  exact Compiled.Eval.natEq.comp (h.pair i)

def initial (D : List ℕ) (all : List Point) :=
  (List.range (nodeLimit D)).map (fun b => localShapes (all.filter (belongs (b,D))))

noncomputable def initialP : Procedure (prodCode dCode pointsE) forestE (fun z => initial z.1 z.2) := by
  let enc := prodCode dCode pointsE
  let z := Procedure.first enc Nat.bits
  let i := Procedure.second enc Nat.bits
  let D := (Procedure.first dCode pointsE).comp z
  let pts := (Procedure.second dCode pointsE).comp z
  let flt := (BinaryDelimitedList.filterWith (prodCode Nat.bits dCode) pointE (0,0) belongsP).comp
    ((i.pair D).pair pts)
  exact BinaryDelimitedList.rangeIn (nodeLimitP.comp (Procedure.first dCode pointsE)) (localShapesP.comp flt)

abbrev ForestState := List ℕ × ℕ × List TapeTree
private abbrev stateE := prodCode dCode (prodCode unaryCode forestE)

def advance (s : ForestState) : ForestState :=
  let p := findParent (s.2.1,s.1)
  let j := p-(s.2.1+1)
  let ys := s.2.2.tail
  let patch := join (s.2.2.headD []) ((ys[j]?).getD [])
  (s.1,s.2.1+1,if s.2.1<p then ys.set j patch else ys)

private noncomputable def advanceP : Procedure stateE stateE advance := by
  let D := Procedure.first dCode (prodCode unaryCode forestE)
  let rest := Procedure.second dCode (prodCode unaryCode forestE)
  let i := (Procedure.first unaryCode forestE).comp rest
  let next := Procedure.unarySuccessor.comp i
  let nextBits := Procedure.unaryToBits.comp next
  let par := Procedure.unaryToBits.comp (parentP.comp (i.pair D))
  let j := Procedure.binarySub.comp (par.pair nextBits)
  let row := (BinaryDelimitedList.uncons clusterE []).comp ((Procedure.second unaryCode forestE).comp rest)
  let x := (Procedure.first clusterE forestE).comp row
  let ys := (Procedure.second clusterE forestE).comp row
  let y := (BinaryDelimitedList.get clusterE []).comp (j.pair ys)
  let put := (BinaryDelimitedList.setP clusterE []).comp (j.pair ((joinP.comp (x.pair y)).pair ys))
  let cond := Procedure.binaryLe.comp (nextBits.pair par)
  exact (D.pair (next.pair (Procedure.conditional cond put ys))).congrFun (by
    rintro ⟨D,i,qs⟩; simp only [advance,Function.comp_apply,id_eq,decide_eq_true_eq,Nat.succ_le_iff])

private theorem advance_size (s : ForestState) : (stateE (advance s)).length ≤ (stateE s).length+6 := by
  rcases s with ⟨D,i,qs⟩
  let p := findParent (i,D)
  let j := p-(i+1)
  cases qs with
  | nil =>
    by_cases up : i<p <;> simp [stateE,advance,p,j,up,forestE,BinaryDelimitedList.encode,
      prodCode,pairBits_length,unaryCode] <;> omega
  | cons x ys =>
    let y := (ys[j]?).getD []
    have bound : (clusterE (join x y)).length ≤ (clusterE y).length+((clusterE x).length+1) := by
      have h := join_size x y; omega
    have h := BinaryDelimitedList.set_size clusterE [] (join x y) ys j ((clusterE x).length+1) bound
    change (forestE (ys.set j (join x y))).length ≤ (forestE ys).length+2*((clusterE x).length+1) at h
    have consLen : (forestE (x::ys)).length = 2*(clusterE x).length+(forestE ys).length+2 := by
      simp [forestE,BinaryDelimitedList.encode,pairBits_length] <;> omega
    by_cases up : i<p
    · change (stateE (D,i+1,if i<p then ys.set j (join x y) else ys)).length ≤ _
      rw [if_pos up]
      simp only [stateE,prodCode,pairBits_length,unaryCode,List.length_replicate,consLen]; omega
    · change (stateE (D,i+1,if i<p then ys.set j (join x y) else ys)).length ≤ _
      rw [if_neg up]
      simp only [stateE,prodCode,pairBits_length,unaryCode,List.length_replicate,consLen]; omega

def output (D : List ℕ) (xs : List Point) : TapeTree :=
  ((advance^[(nodeLimit D)-1] (D,0,initial D xs)).2.2).headD []

/-- Process bags in increasing order, removing a finished child from the tape as its
tree is moved to the parent. Each step increases the total live tape by a constant. -/
noncomputable def forestP : Procedure (prodCode dCode pointsE) clusterE (fun z => output z.1 z.2) := by
  let enc := prodCode dCode pointsE
  let D := Procedure.first dCode pointsE
  let n := nodeLimitP.comp D
  let take := Procedure.tail.comp (((Procedure.identity (id : Word → Word)).precompose unaryCode).comp n)
  let fuel : Procedure enc unaryCode (fun z => nodeLimit z.1-1) := take.result (fun z => by simp [Function.comp_def,unaryCode,List.tail_replicate])
  let st := D.pair ((Procedure.constant enc unaryCode 0).pair initialP)
  let loop := (advanceP.iterateLinear 6 advance_size).comp (fuel.pair st)
  let row := (Procedure.second unaryCode forestE).comp ((Procedure.second dCode (prodCode unaryCode forestE)).comp loop)
  exact ((Procedure.first clusterE forestE).comp (BinaryDelimitedList.uncons clusterE [])).comp row

theorem home_entity {I : Instance} {D : List ℕ} {w : ℕ} (hd : NiceDecomposition I.G w D) (e : Entity I) :
    homePair (entityPair I e,D) = (homeAddress I D hd.nonempty e).val := by
  cases e with
  | inl a => exact home_vertex hd a
  | inr e =>
    rcases e with ⟨s,hs⟩
    have pair : s(s.inf,s.sup) = s := by induction s using Sym2.inductionOn with
      | _ a b =>
        rcases le_total a b with h|h
        · simp [inf_eq_left.mpr h,sup_eq_right.mpr h]
        · simpa [inf_eq_right.mpr h,sup_eq_left.mpr h] using (Sym2.eq_swap (a:=b) (b:=a))
    have edge : I.G.Adj s.inf s.sup := by change s(s.inf,s.sup)∈I.G.edgeSet; rwa [pair]
    have h := home_edge hd s.inf s.sup edge
    change homePair ((s.inf.val,s.sup.val),D) = _ 
    convert h using 2 <;> simp [Subtype.ext_iff,pair]

end MetricMSO.Compiler.PartitionTape

end CourcelleForestMachine

section CourcelleForestCorrectness

-- CourcelleForestCorrectness
namespace MetricMSO.Compiler.PartitionTape
open MetricMSO.Incidence Decomposition Lax689794.GraphWords BinaryTreeAutomata
open scoped Classical
noncomputable section

private def row {N : ℕ} (f : Fin N → TapeTree) (i : ℕ) := ((List.finRange N).map f).drop i

private theorem row_length {N : ℕ} (f : Fin N → TapeTree) (i : ℕ) : (row f i).length=N-i := by simp [row]

private theorem row_read {N : ℕ} (f : Fin N → TapeTree) (i j : ℕ) (h : i+j<N) :
    ((row f i)[j]?).getD [] = f ⟨i+j,h⟩ := by
  have hj : j<(row f i).length := by rw [row_length]; omega
  simp [row,List.getElem?_eq_getElem hj,List.getElem_drop,h]

private theorem row_head {N : ℕ} (f : Fin N → TapeTree) (i : ℕ) (h : i<N) :
    (row f i).headD [] = f ⟨i,h⟩ := by
  have h0 := row_read f i 0 (by omega)
  cases z : row f i with
  | nil => simp [z] at h0 ⊢; exact h0
  | cons x xs => simpa [z] using h0

private abbrev slots (I : Instance) (D : List ℕ) (hn : 0<nodeCount D) (i : ℕ) :=
  fun b => clusterSequence (entityPair I)
    (Partition.forest (entities I) (homeAddress I D hn) (encodedParent D) i b)

private theorem initial_eq {I : Instance} {D : List ℕ} {w : ℕ} (hd : NiceDecomposition I.G w D) :
    initial D ((entities I).map (entityPair I)) = row (slots I D hd.nonempty 0) 0 := by
  unfold initial row
  rw [nodeLimit_correct hd,List.drop_zero]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have h : i<nodeCount D := by simpa using hi
    simp only [List.getElem_map,List.getElem_range,List.getElem_finRange]
    change localShapes (((entities I).map (entityPair I)).filter (belongs (i,D))) =
      clusterSequence (entityPair I) (Partition.localTree ((entities I).filter (fun e => homeAddress I D hd.nonempty e == ⟨i,h⟩)))
    rw [local_seq,List.filter_map]
    congr 2
    apply List.filter_congr
    intro e _
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,belongs,home_entity hd,decide_eq_true_eq,beq_iff_eq]
    exact ⟨fun eq => Fin.ext eq,fun eq => congrArg Fin.val eq⟩

private theorem advance_eq {I : Instance} {D : List ℕ} {w : ℕ} (hd : NiceDecomposition I.G w D)
    (i : ℕ) (hi : i+1<nodeCount D) :
    advance (D,i,row (slots I D hd.nonempty i) i) = (D,i+1,row (slots I D hd.nonempty (i+1)) (i+1)) := by
  let N := nodeCount D
  let b : Node D := ⟨i,by omega⟩
  let p := encodedParent D b
  let old := slots I D hd.nonempty i
  have inc : i<p.val := (encodedParent_correct hd).1 b hi
  have par : findParent (i,D) = p.val := parent_correct hd b
  have tail : (row old i).tail = row old (i+1) := List.tail_drop
  have head : (row old i).headD [] = old b := row_head old i b.isLt
  let j := p.val-(i+1)
  have addr : i+1+j=p.val := by dsimp [j]; omega
  have read : ((row old (i+1))[j]?).getD [] = old p := by
    have hr := row_read old (i+1) j (by rw [addr]; exact p.isLt)
    simpa [addr] using hr
  change (D,i+1,if i<findParent (i,D) then ((row old i).tail).set (findParent (i,D)-(i+1))
    (join ((row old i).headD []) ((((row old i).tail)[findParent (i,D)-(i+1)]?).getD [])) else _) = _
  rw [par,if_pos inc,head,tail]
  change (D,i+1,(row old (i+1)).set j (join (old b) (((row old (i+1))[j]?).getD []))) = _
  rw [read]
  congr 2
  apply List.ext_getElem
  · simp only [List.length_set,row_length]
  · intro q hq hq'
    have hqN : i+1+q<nodeCount D := by rw [row_length] at hq'; omega
    let atBag : Node D := ⟨i+1+q,hqN⟩
    have diff : atBag ≠ b := by intro eq; have h := congrArg Fin.val eq; change i+1+q=i at h; omega
    simp only [List.getElem_set,row,List.getElem_drop,List.getElem_map,List.getElem_finRange]
    change (if j=q then join (old b) (old p) else old atBag) =
      clusterSequence _ (Partition.forest _ _ _ (i+1) atBag)
    have ilt : i < nodeCount D := by omega
    rw [Partition.forest,dif_pos ilt]
    change _ = clusterSequence _ (if atBag=b then none else if atBag=p then Partition.merge _ _ else _)
    rw [if_neg diff]
    by_cases eq : j=q
    · have same : atBag=p := Fin.ext (by change i+1+q=p.val; omega)
      rw [if_pos eq,if_pos same,seq_merge]
    · have ne : atBag≠p := by intro e; have h := congrArg Fin.val e; change i+1+q=p.val at h; omega
      rw [if_neg eq,if_neg ne]

/-- The actual tape output is the preorder of the partition tree used in the separator
proof, with the same left/right orientation even when either child has no elements. -/
theorem forest_correct {I : Instance} {D : List ℕ} {w : ℕ} (hd : NiceDecomposition I.G w D) :
    output D ((entities I).map (entityPair I)) =
      slots I D hd.nonempty (nodeCount D-1) ⟨nodeCount D-1,by have := hd.nonempty; omega⟩ := by
  let beginState : ForestState := (D,0,initial D ((entities I).map (entityPair I)))
  have inv (i : ℕ) (hi : i<nodeCount D) :
      advance^[i] beginState = (D,i,row (slots I D hd.nonempty i) i) := by
    induction i with
    | zero => simp [beginState,initial_eq hd]
    | succ i ih => rw [Function.iterate_succ_apply',ih (by omega)]; exact advance_eq hd i hi
  unfold output
  rw [nodeLimit_correct hd]
  have h : nodeCount D-1<nodeCount D := by have := hd.nonempty; omega
  change ((advance^[nodeCount D-1] beginState).2.2).headD [] = _
  rw [inv _ h]
  exact row_head _ _ h

end
end MetricMSO.Compiler.PartitionTape

end CourcelleForestCorrectness

section CourcellePublicLayout

-- CourcellePublicLayout
namespace MetricMSO.Compiler
open OAI.ExactQuantumFactoring.BitStackProgram BinaryTM2.Parameter HMBinPacking
open Incidence Lax689794.GraphWords PlantedSubgraphLD BinaryTreeAutomata BinaryTreeAutomata.Relational
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

abbrev paletteBound (w : ℕ) := w+1+2^(w+1)*2^(w+1)
private theorem palette_primrec : Primrec paletteBound := by
  let pw := (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.succ
  exact Primrec.nat_add.comp Primrec.succ (Primrec.nat_mul.comp pw pw)

def layoutRows (x : Input) (D : List ℕ) (m : ℕ) :=
  let all := points (x.I.n,adjBits x.I)
  let c : LayoutTape.LayoutInput := (m,(x.I.n,adjBits x.I),all)
  LayoutTape.describeAll c (PartitionTape.output D all)

abbrev layoutRecordE := prodCode Input.code (prodCode unaryCode (BinaryDelimitedList.encode LayoutTape.labelE))

private noncomputable def prepareLayoutP : Procedure (prodCode preparedE unaryCode) layoutRecordE
    (fun z => (z.1.1,z.2,layoutRows z.1.1 z.1.2 z.2)) := by
  let pair := Procedure.first preparedE unaryCode
  let x := (Procedure.first Input.code Decomposition.dCode).comp pair
  let D := (Procedure.second Input.code Decomposition.dCode).comp pair
  let m := Procedure.second preparedE unaryCode
  let graph := graphP.comp x
  let all := pointsP.comp graph
  let forest := PartitionTape.forestP.comp (D.pair all)
  let env := m.pair (graph.pair all)
  exact x.pair (m.pair (LayoutTape.layoutP.comp (env.pair forest)))

/-- The raw graph is turned into an explicit ranked incidence expression, with all
four join tables written out on the binary tape. -/
theorem prepare_layout :
    ∃ D : Input → List ℕ, (∀ x, NiceDecomposition x.I.G (tw x.I.G) (D x)) ∧
      let m := fun x => paletteBound (Decomposition.maxBag x.I.n (D x))
      Computes parameter Input.code (fun x => layoutRecordE (x,m x,layoutRows x (D x) (m x))) := by
  obtain ⟨D,valid,prep⟩ := prepare_decomposition
  let w := fun x => Decomposition.maxBag x.I.n (D x)
  have width : Computes parameter Input.code (unaryCode ∘ w) :=
    prep.thenRun (ofProcedure (widthP.precompose (fun x : Input => (x,D x))))
  have small (x : Input) : w x ≤ parameter x+1 := by
    have h := (Decomposition.maxBag_spec (valid x)).2
    change Decomposition.maxBag x.I.n (D x) ≤ x.φ.length+tw x.I.G+1; omega
  let m := fun x => paletteBound (w x)
  let z := fun x : Input => ((x,D x),m x)
  have colors : Computes parameter Input.code (fun x => unaryCode (m x)) :=
    width.thenRun (parameterRun (g:=paletteBound) palette_primrec Computable.succ small)
  have both : Computes parameter Input.code (fun x => prodCode preparedE unaryCode (z x)) :=
    Computes.pair prep colors
  let p := prepareLayoutP.precompose z
  have converted := @ofProcedure Input parameter _ _ _ _ p
  refine ⟨D,valid,?_⟩
  exact both.thenRun converted

theorem layoutRows_correct (x : Input) {D : List ℕ} {w : ℕ} (hd : NiceDecomposition x.I.G w D)
    [Nonempty (Entity x.I)] :
    let m := paletteBound w
    ∃ t : Term (Entity x.I) (Join (m+1)), layoutRows x D m =
      LayoutTape.leafLabels (entityPair x.I) LayoutTape.tableOf t ∧
      t.leafList.Nodup ∧ (∀ e, e∈t.leafList) ∧
      (∀ a b, relation (fun _ => 0) t a b ↔ graphRelation x.I (t.labelAt a) (t.labelAt b)) := by
  obtain ⟨t,ht,nd,full,rel,_⟩ := compiledExpression_correct hd (entities x.I)
    (entities_nodup x.I) (entities_complete x.I)
  refine ⟨t,?_,nd,full,rel⟩
  change (Partition.forest (entities x.I) (homeAddress x.I D hd.nonempty) (encodedParent D) (nodeCount D-1) _).map _ = some t at ht
  rw [Option.map_eq_some_iff] at ht
  obtain ⟨base,raw,built⟩ := ht
  have wire := PartitionTape.forest_correct hd
  change PartitionTape.output D _ = PartitionTape.clusterSequence _ (Partition.forest _ _ _ _ _) at wire
  rw [raw] at wire
  unfold layoutRows
  dsimp only
  rw [points_correct,wire]
  change LayoutTape.describeAll _ (PartitionTape.termSequence (entityPair x.I) base) = _
  have labeled := LayoutTape.describe_sequence x.I (paletteBound w) base []
  simpa only [List.append_nil,LayoutTape.describeAll,built] using labeled

end
end MetricMSO.Compiler

end CourcellePublicLayout

section CourcelleDictionaryTape

-- CourcelleDictionaryTape
namespace MetricMSO.Compiler.Local
open OAI.ExactQuantumFactoring.BitStackProgram BinaryTM2.Parameter
open LayoutTape
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
namespace FileLocalCourcelleDictionaryTapebits
abbrev bits := (id : Word → Word)
end FileLocalCourcelleDictionaryTapebits
open FileLocalCourcelleDictionaryTapebits (bits)
abbrev dictE := BinaryDelimitedList.encode bits
def tableE (b : ℕ) := dictE (dictionary dictionaryRow b)
abbrev emptyTable : Table := ([],[],[],[])

def queryTable (b : ℕ) (z : Datum) :=
  if BinaryDelimitedList.sealed (datumCodec.write z) ≤ b then pieces z else []

noncomputable def lookupP : Procedure (prodCode tableE datumCodec.write) fragmentE (fun x => queryTable x.1 x.2) := by
  let tab := ((Procedure.identity dictE).precompose (dictionary dictionaryRow)).comp
    (Procedure.first tableE datumCodec.write)
  let raw := (Procedure.identity bits).precompose datumCodec.write
  let i := BinaryDelimitedList.sealP.comp (raw.comp (Procedure.second tableE datumCodec.write))
  let entry := (BinaryDelimitedList.get bits [false]).comp (i.pair tab)
  apply entry.result
  intro x
  dsimp only [Function.comp_apply,id_eq,Prod.fst,Prod.snd,queryTable]
  by_cases h : BinaryDelimitedList.sealed (datumCodec.write x.2) ≤ x.1
  · simp [h,dictionary,dictionaryRow_at,List.getElem?_eq_getElem (show BinaryDelimitedList.sealed (datumCodec.write x.2) <
      (List.range (x.1+1)).length by simpa using Nat.lt_succ_of_le h)]
  · simp [h,dictionary,List.getElem?_eq_none (by simp;omega : (List.range (x.1+1)).length ≤
      BinaryDelimitedList.sealed (datumCodec.write x.2)),BinaryDelimitedList.encode]

noncomputable def global (x : Input) (m : ℕ) : Global := (x.φ.encode,x.rV,x.rE,m+1)
noncomputable def globalP : Procedure (prodCode Input.code unaryCode) globalCodec.write (fun z => global z.1 z.2) := by
  let x := Procedure.first Input.code unaryCode
  let logic := readLogic.comp x
  let tailE := prodCode Nat.bits (prodCode Nat.bits (BinaryDelimitedList.encode intCode))
  let tail := (Procedure.second bits tailE).comp logic
  let v := (Procedure.first Nat.bits (prodCode Nat.bits (BinaryDelimitedList.encode intCode))).comp tail
  let e := (Procedure.first Nat.bits (BinaryDelimitedList.encode intCode)).comp
    ((Procedure.second Nat.bits (prodCode Nat.bits (BinaryDelimitedList.encode intCode))).comp tail)
  let k := Procedure.successor.comp (Procedure.unaryToBits.comp (Procedure.second Input.code unaryCode))
  exact ((Procedure.first bits tailE).comp logic).pair (v.pair (e.pair k))

def labelParts : Label → VertexPair × Bool × Table
  | .inl p => (p,false,emptyTable)
  | .inr t => ((0,0),true,t)
abbrev rawPartsE := prodCode pointE (prodCode Procedure.boolCode opE)

noncomputable def labelPartsP : Procedure labelE rawPartsE labelParts := by
  let p := (Procedure.identity pointE).pair (Procedure.constant pointE (prodCode Procedure.boolCode opE) (false,emptyTable))
  let t := (Procedure.constant opE pointE (0,0)).pair ((Procedure.constant opE Procedure.boolCode true).pair (Procedure.identity opE))
  exact (Archive.caseProcedure p t).congrFun (by intro a;cases a <;> rfl)

def surface (s : Signature) (l : Label) : Surface :=
  let p := labelParts l
  let f := flags s p.1
  (diagonal p.1,f.1,f.2,p.2)

noncomputable def surfaceP : Procedure (prodCode signatureE labelE) surfaceCodec.write (fun z => surface z.1 z.2) := by
  let p := labelPartsP.comp (Procedure.second signatureE labelE)
  let point := (Procedure.first pointE (prodCode Procedure.boolCode opE)).comp p
  let signature := Procedure.first signatureE labelE
  let f := flagsP.comp (signature.pair point)
  let kind := Compiled.Eval.natEq.comp point
  let rest := (Procedure.second pointE (prodCode Procedure.boolCode opE)).comp p
  exact kind.pair (((Procedure.first bits bits).comp f).pair (((Procedure.second bits bits).comp f).pair rest))

noncomputable def datum (x : Input) (m : ℕ) (l : Label) : Datum := (global x m,surface (signature x) l)

abbrev dataE := prodCode (prodCode globalCodec.write signatureE) tableE
noncomputable def attachedP : Procedure (prodCode dataE labelE) (prodCode labelE fragmentE)
    (fun z => (z.2,queryTable z.1.2 (z.1.1.1,surface z.1.1.2 z.2))) := by
  let base := Procedure.first dataE labelE
  let l := Procedure.second dataE labelE
  let metadata := (Procedure.first (prodCode globalCodec.write signatureE) tableE).comp base
  let g := (Procedure.first globalCodec.write signatureE).comp metadata
  let s := (Procedure.second globalCodec.write signatureE).comp metadata
  let d : Procedure (prodCode dataE labelE) datumCodec.write (fun z => (z.1.1.1,surface z.1.1.2 z.2)) :=
    g.pair (surfaceP.comp (s.pair l))
  let b := (Procedure.second (prodCode globalCodec.write signatureE) tableE).comp base
  let arg : Procedure (prodCode dataE labelE) (prodCode tableE datumCodec.write)
      (fun z => (z.1.2,z.1.1.1,surface z.1.1.2 z.2)) := b.pair d
  let entry := lookupP.comp arg
  exact l.pair entry

end MetricMSO.Compiler.Local

end CourcelleDictionaryTape

section WeightedTreeAutomata

-- WeightedTreeAutomata
namespace BinaryTreeAutomata
namespace Automaton

private theorem sum_fibers {X Q R : Type} [Fintype X] [Fintype Q] [DecidableEq Q] [AddCommMonoid R]
    (key : X → Q) (v : Q → X → R) :
    (∑ q, ∑ x, if key x = q then v q x else 0) = ∑ x, v (key x) x := by
  rw [Finset.sum_comm]
  simp

private theorem merge_fibers {X Y Q R : Type} [Fintype X] [Fintype Y] [Fintype Q]
    [DecidableEq Q] [Semiring R] (kx : X → Q) (ky : Y → Q) (v : X → R) (w : Y → R)
    (op : Q → Q → Q) (q : Q) :
    (∑ i, ∑ j, if op i j = q then
        (∑ x, if kx x = i then v x else 0) * (∑ y, if ky y = j then w y else 0) else 0) =
    ∑ x, ∑ y, if op (kx x) (ky y) = q then v x * w y else 0 := by
  classical
  let f := fun i j x y => if op i j = q then v x * w y else 0
  calc
    _ = ∑ i, ∑ j, ∑ x, if kx x = i then (∑ y, if ky y = j then f i j x y else 0) else 0 := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      by_cases h : op i j = q
      · simp only [h,if_true,Fintype.sum_mul_sum,f]
        apply Finset.sum_congr rfl; intro x _
        by_cases hx : kx x = i
        · simp only [hx,if_true]
          apply Finset.sum_congr rfl; intro y _
          by_cases hy : ky y = j <;> simp [hy]
        · simp [hx]
      · simp [f,h]
    _ = ∑ i, ∑ x, if kx x = i then (∑ j, ∑ y, if ky y = j then f i j x y else 0) else 0 := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      by_cases h : kx x = i <;> simp [h]
    _ = _ := by
      rw [sum_fibers kx]
      apply Finset.sum_congr rfl; intro x _
      exact sum_fibers ky (fun j y => f (kx x) j x y)

variable {L B R : Type} [Semiring R]

private def fiber (A : Automaton (L × Bool) B) (w : L → Bool → R) (t : Term L B) (q : A.State) : R :=
  ∑ z : t.Marking, if A.eval (t.marked z) = q then t.markingWeight w z else 0

private lemma map_lookup {Q : Type} [DecidableEq Q] (l : List Q) (q : Q) (hq : q ∈ l)
    (f : Q → R) : ((l.map f)[l.idxOf q]?).getD 0 = f q := by
  rw [List.getElem?_map,List.getElem?_idxOf hq]
  rfl

theorem weightTable_state (A : Automaton (L × Bool) B) (w : L → Bool → R)
    (t : Term L B) (q : A.State) :
    ((A.weightTable w t)[A.states.idxOf q]?).getD 0 = fiber A w t q := by
  letI : Fintype A.State := Fintype.ofList A.states A.complete
  have keys : A.states.toFinset = Finset.univ := by ext x; simp [A.complete x]
  induction t generalizing q with
  | leaf a =>
    rw [weightTable,map_lookup _ _ (A.complete q)]
    change _ = ∑ z : Bool, if A.atLeaf (a,z) = q then w a z else 0
    simp [Fintype.sum_bool,add_comm]
  | node b l r il ir =>
    rw [weightTable,map_lookup _ _ (A.complete q)]
    simp_rw [il,ir]
    rw [keys]
    change _ = ∑ p : l.Marking × r.Marking,
      if A.atNode b (A.eval (l.marked p.1)) (A.eval (r.marked p.2)) = q
        then l.markingWeight w p.1 * r.markingWeight w p.2 else 0
    rw [Fintype.sum_prod_type]
    exact merge_fibers (fun x => A.eval (l.marked x)) (fun y => A.eval (r.marked y))
      (l.markingWeight w) (r.markingWeight w) (A.atNode b) q

/-- The materialized state tables give the semiring sum over all accepted leaf assignments.
Taking all leaf weights equal to one in the naturals counts assignments exactly. -/
theorem weightedTotal_eq (A : Automaton (L × Bool) B) (w : L → Bool → R) (t : Term L B) :
    A.weightedTotal w t =
      ∑ z : t.Marking, if A.accept (A.eval (t.marked z)) then t.markingWeight w z else 0 := by
  letI : Fintype A.State := Fintype.ofList A.states A.complete
  have keys : A.states.toFinset = Finset.univ := by ext x; simp [A.complete x]
  unfold weightedTotal
  simp_rw [weightTable_state]
  rw [keys]
  let key := fun z : t.Marking => A.eval (t.marked z)
  calc
    _ = ∑ q, ∑ z : t.Marking, if key z = q then
           (if A.accept q then t.markingWeight w z else 0) else 0 := by
      apply Finset.sum_congr rfl; intro q _
      cases h : A.accept q <;> simp [h,fiber,key]
    _ = _ := sum_fibers key _

end Automaton
end BinaryTreeAutomata

end WeightedTreeAutomata

section WeightedTreeAutomatonOptima

-- WeightedTreeAutomatonOptima
namespace BinaryTreeAutomata
namespace Optimum

private theorem hom_sum {α : Type} (S : Finset α) (v : α → ℕ) (c : ℤ) (hs : S.Nonempty) :
    (∑ z ∈ S, value c 1 (v z)) = value c S.card (S.sup v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert x s hx ih =>
    by_cases h : s.Nonempty
    · rw [Finset.sum_insert hx, ih h, Finset.card_insert_of_notMem hx, Finset.sup_insert]
      change choose (.value c 1 (v x)) (.value c s.card (s.sup v)) = _
      simp [choose,Nat.add_comm]
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      subst s
      simp

private theorem absorb_sum {α : Type} (S : Finset α) (w : α → ℤ) (v : α → ℕ) (c : ℤ) (n k : ℕ)
    (h : ∀ z ∈ S, c < w z) :
    value c n k + (∑ z ∈ S, value (w z) 1 (v z)) = value c n k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.sum_insert hx,← add_assoc]
    have hc := h x (by simp)
    have hm : value c n k + value (w x) 1 (v x) = value c n k := by
      change choose _ _ = _
      simp [choose,hc]
    rw [hm]
    exact ih (fun z hz => h z (by simp [hz]))

/-- A finite nonempty family with known minimum cost has exactly its true optimum multiplicity
and the largest secondary key of a minimizing witness. -/
theorem sum_minimizers {α : Type} (S : Finset α) (w : α → ℤ) (v : α → ℕ) (c : ℤ)
    (lower : ∀ z ∈ S, c ≤ w z) (hit : ∃ z ∈ S, w z = c) :
    (∑ z ∈ S, value (w z) 1 (v z)) =
      value c (S.filter (fun z => w z = c)).card ((S.filter (fun z => w z = c)).sup v) := by
  classical
  let W := S.filter (fun z => w z = c)
  have hn : W.Nonempty := by
    obtain ⟨z,hz,he⟩ := hit
    exact ⟨z,Finset.mem_filter.mpr ⟨hz,he⟩⟩
  have he : (∑ z ∈ W, value (w z) 1 (v z)) = value c W.card (W.sup v) := by
    rw [← hom_sum W v c hn]
    apply Finset.sum_congr rfl
    intro z hz
    rw [(Finset.mem_filter.mp hz).2]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun z => w z = c), he]
  apply absorb_sum
  intro z hz
  obtain ⟨hz,hn⟩ := Finset.mem_filter.mp hz
  exact lt_of_le_of_ne (lower z hz) (Ne.symm hn)

end Optimum

namespace Term

variable {L B : Type}

theorem marking_optimum (w : L → Bool → ℤ × ℕ) (t : Term L B) (z : t.Marking) :
    t.markingWeight (fun a b => Optimum.value (w a b).1 1 (w a b).2) z =
      Optimum.value (t.scores w z).1 1 (t.scores w z).2 := by
  induction t with
  | leaf => rfl
  | node b l r il ir =>
    simp only [markingWeight,il,ir,scores]
    change Optimum.value (_+_) (1*1) (_+_) = _
    rfl

end Term

namespace Automaton

/-- The same tables compute the optimum and its exact multiplicity for signed costs.
The last field can select an optimal witness when markings carry distinct secondary keys. -/
theorem weighted_optimum {L B : Type} (A : Automaton (L × Bool) B)
    (w : L → Bool → ℤ × ℕ) (t : Term L B) (c : ℤ)
    (lower : ∀ z : t.Marking, A.accept (A.eval (t.marked z)) = true → c ≤ (t.scores w z).1)
    (hit : ∃ z : t.Marking, A.accept (A.eval (t.marked z)) = true ∧ (t.scores w z).1 = c) :
    let best := Finset.univ.filter (fun z : t.Marking =>
      A.accept (A.eval (t.marked z)) = true ∧ (t.scores w z).1 = c)
    A.weightedTotal (fun a b => Optimum.value (w a b).1 1 (w a b).2) t =
      Optimum.value c best.card (best.sup fun z => (t.scores w z).2) := by
  classical
  dsimp only
  rw [weightedTotal_eq]
  simp_rw [Term.marking_optimum]
  let valid := Finset.univ.filter (fun z : t.Marking => A.accept (A.eval (t.marked z)) = true)
  have h := Optimum.sum_minimizers valid (fun z => (t.scores w z).1) (fun z => (t.scores w z).2) c
    (fun z hz => lower z (Finset.mem_filter.mp hz).2) (by simpa [valid] using hit)
  rw [← Finset.sum_filter]
  simpa [valid,Finset.filter_filter] using h

end Automaton
end BinaryTreeAutomata

end WeightedTreeAutomatonOptima

section CourcelleCompiledCorrectness

-- CourcelleCompiledCorrectness
namespace MetricMSO.Compiled

open BinaryTreeAutomata
open ExponomialAssortment.FPTAS (encodeNat encodeInt)

private theorem oneWeight {L B : Type} (t : Term L B) (z : t.Marking) :
    t.markingWeight (fun _ _ => (1:ℕ)) z = 1 := by
  induction t with
  | leaf => rfl
  | node b l r il ir => simp [Term.markingWeight,il,ir]

theorem count_eq (p : Model) : p.count = p.accepted.card := by
  unfold Model.count
  rw [Automaton.weightedTotal_eq]
  simp_rw [oneWeight]
  rw [← Finset.sum_filter]
  change (∑ _z ∈ p.accepted, (1:ℕ)) = p.accepted.card
  simp

private theorem mem_accept (p : Model) (z : p.tree.Marking) :
    z ∈ p.accepted ↔ p.automaton.accept (p.automaton.eval (p.tree.marked z)) = true := by
  simp [Model.accepted]

private theorem sign_scores {B : Type} (t : Term Leaf B) (z : t.Marking) (m : Bool) :
    t.scores (leafScores m) z =
      (objective m (t.scores (leafScores false) z).1, (t.scores (leafScores false) z).2) := by
  induction t with
  | leaf l => cases z <;> cases m <;> simp [Term.scores,leafScores,objective]
  | node b l r il ir =>
    simp only [Term.scores,il z.1,ir z.2,Prod.fst_add,Prod.snd_add]
    cases m <;> simp [objective,neg_add,add_comm] <;> rfl

private def better (m : Bool) {I : Instance} {φ : Formula} {rV rE : ℕ}
    (w : Weights I rV rE) : Set (Assignment I rV rE) :=
  {A | A ∈ Sol I φ rV rE ∧ ∀ B ∈ Sol I φ rV rE, objective m (weight w A) ≤ objective m (weight w B)}

private theorem better_false {I : Instance} {φ : Formula} {rV rE : ℕ} (w : Weights I rV rE) :
    better false (φ:=φ) w = MinSol I φ rV rE w := rfl

private theorem better_true {I : Instance} {φ : Formula} {rV rE : ℕ} (w : Weights I rV rE) :
    better true (φ:=φ) w = MaxSol I φ rV rE w := by
  ext A
  simp [better,MaxSol,objective]

private theorem empty_stats (p : Model) (m : Bool) (h : p.accepted = ∅) : p.stats m = .impossible := by
  unfold Model.stats
  rw [Automaton.weightedTotal_eq,← Finset.sum_filter]
  change (∑ z ∈ p.accepted, _) = _
  rw [h,Finset.sum_empty]
  rfl

private theorem best_data {p : Model} {I : Instance} {φ : Formula} {rV rE : ℕ} {w : Weights I rV rE}
    (e : ↥p.accepted ≃ ↥(Sol I φ rV rE))
    (keys : ∀ z, keyWord p.witnessLength (p.tree.scores (leafScores false) z.val).2 = encodeAssignment (e z).val)
    (weights : ∀ z, (p.tree.scores (leafScores false) z.val).1 = weight w (e z).val)
    (m : Bool) (hn : p.accepted.Nonempty) :
    ∃ c n k A, p.stats m = .value c n k ∧ n = (better m (φ:=φ) w).ncard ∧
      A ∈ better m (φ:=φ) w ∧ objective m c = weight w A ∧ keyWord p.witnessLength k = encodeAssignment A := by
  classical
  let sc := fun z : p.tree.Marking => (p.tree.scores (leafScores m) z).1
  let key := fun z : p.tree.Marking => (p.tree.scores (leafScores m) z).2
  obtain ⟨u,hu,low⟩ := p.accepted.exists_min_image sc hn
  let c := sc u
  let K := p.accepted.filter (fun z => sc z = c)
  have uK : u ∈ K := Finset.mem_filter.mpr ⟨hu,rfl⟩
  have eh (z : ↥p.accepted) : sc z.val = objective m (weight w (e z).val) := by
    dsimp only [sc]
    rw [sign_scores,weights z]
  have ek (z : ↥p.accepted) : keyWord p.witnessLength (key z.val) = encodeAssignment (e z).val := by
    dsimp only [key]
    rw [sign_scores]
    exact keys z
  have opt (z : ↥p.accepted) : z.val ∈ K ↔ (e z).val ∈ better m (φ:=φ) w := by
    constructor
    · intro h
      have eqc := (Finset.mem_filter.mp h).2
      refine ⟨(e z).property,?_⟩
      intro B hB
      let y := e.symm ⟨B,hB⟩
      have hy : (e y).val = B := by simp [y]
      rw [← hy,← eh z,← eh y,eqc]
      exact low _ y.property
    · intro h
      apply Finset.mem_filter.mpr
      refine ⟨z.property,le_antisymm ?_ (low _ z.property)⟩
      have hh := h.2 (e ⟨u,hu⟩).val (e ⟨u,hu⟩).property
      change sc z.val ≤ sc u
      rwa [eh z,eh ⟨u,hu⟩]
  let eqv : ↥K ≃ ↥(better m (φ:=φ) w) :=
    { toFun := fun z =>
        let y : ↥p.accepted := ⟨z.val,(Finset.mem_filter.mp z.property).1⟩
        ⟨(e y).val,(opt y).mp z.property⟩
      invFun := fun A =>
        let y := e.symm ⟨A.val,A.property.1⟩
        ⟨y.val,(opt y).mpr (by simpa [y] using A.property)⟩
      left_inv := by intro z; apply Subtype.ext; simp
      right_inv := by intro A; apply Subtype.ext; simp }
  obtain ⟨z,hz,hkey⟩ := Finset.exists_mem_eq_sup K ⟨u,uK⟩ key
  let v : ↥p.accepted := ⟨z,(Finset.mem_filter.mp hz).1⟩
  have hval : p.stats m = .value c K.card (K.sup key) := by
    have h := Automaton.weighted_optimum p.automaton (leafScores m) p.tree c
      (fun x hx => low x ((mem_accept p x).mpr hx)) ⟨u,(mem_accept p u).mp hu,rfl⟩
    simpa only [Model.stats,K,Model.accepted,Finset.filter_filter,sc,key] using h
  refine ⟨c,K.card,K.sup key,(e v).val,hval,?_,(opt v).mp hz,?_,?_⟩
  · change K.card = Nat.card ↥(better m (φ:=φ) w)
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr eqv
  · have hh := (Finset.mem_filter.mp hz).2
    have eqc : c = objective m (weight w (e v).val) := hh.symm.trans (eh v)
    rw [eqc]; cases m <;> simp [objective]
  · rw [hkey]; exact ek v

/-- The DP answer, including the public optimum witness and the counts of all ties,
is a correct answer on every instance represented by the compiled model. -/
theorem model_answer_correct (p : Model) (task : Task) (I : Instance) (φ : Formula)
    (rV rE : ℕ) (w : Weights I rV rE) (h : Presents p task I φ rV rE w) :
    CorrectAnswer task I φ rV rE w (p.answer task) := by
  classical
  obtain ⟨e,keys,weights⟩ := h
  have card : p.count = (Sol I φ rV rE).ncard := by
    rw [count_eq]
    change p.accepted.card = Nat.card ↥(Sol I φ rV rE)
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr e
  have pos : 0 < p.count ↔ (Sol I φ rV rE).Nonempty := card ▸ Set.ncard_pos (Set.toFinite _)
  by_cases hn : p.accepted.Nonempty
  · have get (m : Bool) (h : task.weighted = true) := best_data e keys (weights h) m hn
    cases task with
    | decide => simp only [CorrectAnswer,Model.answer,pos]
    | count => simp only [CorrectAnswer,Model.answer,card]
    | minimize =>
      obtain ⟨c,n,k,A,hs,_,ha,hc,hk⟩ := get false rfl
      exact Or.inr ⟨A,ha,by simp [Model.answer,optimumWord,hs,hc,hk]⟩
    | maximize =>
      obtain ⟨c,n,k,A,hs,_,ha,hc,hk⟩ := get true rfl
      exact Or.inr ⟨A,better_true (φ:=φ) w ▸ ha,by simp [Model.answer,optimumWord,hs,hc,hk]⟩
    | countMin =>
      obtain ⟨c,n,k,A,hs,hc,_,_,_⟩ := get false rfl
      simp [CorrectAnswer,Model.answer,optimumWord,hs,hc,better_false]
    | countMax =>
      obtain ⟨c,n,k,A,hs,hc,_,_,_⟩ := get true rfl
      simp [CorrectAnswer,Model.answer,optimumWord,hs,hc,better_true]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    have hc : p.count = 0 := by rw [count_eq,he,Finset.card_empty]
    have no : Sol I φ rV rE = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      intro hh
      have := pos.mpr hh
      omega
    have lo : MinSol I φ rV rE w = ∅ := by ext A; simp [MinSol,no]
    have hi : MaxSol I φ rV rE w = ∅ := by ext A; simp [MaxSol,no]
    cases task <;> simp [CorrectAnswer,Model.answer,optimumWord,empty_stats p _ he,no,hc,lo,hi]

end MetricMSO.Compiled

end CourcelleCompiledCorrectness

section CourcelleTabulateModel

-- CourcelleTabulateModel
namespace MetricMSO.Compiled

open BinaryTreeAutomata
variable {L B : Type}

def tabulate (A : Automaton (L × Bool) B) (weight : L → ℤ) (key : L → ℕ) :
    Term L B → Term Leaf Rows
  | .leaf l => .leaf ⟨A.states.idxOf (A.atLeaf (l,false)), A.states.idxOf (A.atLeaf (l,true)),
      weight l, key l⟩
  | .node b l r => .node (A.transitionTable b) (tabulate A weight key l) (tabulate A weight key r)

def explicitModel (A : Automaton (L × Bool) B) (weight : L → ℤ) (key : L → ℕ)
    (n : ℕ) (t : Term L B) : Model :=
  ⟨A.states.length,tabulate A weight key t,A.states.map A.accept,n⟩

/-- Tabulating transitions keeps every independent marking, even when two labels coincide. -/
def tabulateMarking (A : Automaton (L × Bool) B) (w : L → ℤ) (key : L → ℕ) :
    (t : Term L B) → t.Marking ≃ (tabulate A w key t).Marking
  | .leaf _ => Equiv.refl Bool
  | .node _ l r => Equiv.prodCongr (tabulateMarking A w key l) (tabulateMarking A w key r)

private lemma state_cell {α : Type} (A : Automaton (L × Bool) B) (f : A.State → α) (x : A.State) :
    (A.states.map f)[A.states.idxOf x]? = some (f x) := by
  rw [List.getElem?_map,List.getElem?_idxOf (A.complete x)]
  rfl

private def lookup (tab : Rows) (x y : ℕ) := (((tab[y]?).getD [])[x]?).getD 0

private lemma cell_value (A : Automaton (L × Bool) B) (b : B) (x y : A.State) :
    ((((A.transitionTable b)[A.states.idxOf y]?).getD [])[A.states.idxOf x]?).getD 0 =
      A.states.idxOf (A.atNode b x y) := by
  unfold Automaton.transitionTable
  rw [state_cell]
  change ((A.states.map _)[A.states.idxOf x]?).getD 0 = _
  rw [state_cell]; rfl

private theorem indexed_state (A : Automaton (L × Bool) B) (w : L → ℤ) (key : L → ℕ)
    (n : ℕ) (root t : Term L B) (z : t.Marking) :
    let p := explicitModel A w key n root
    (p.automaton.eval ((tabulate A w key t).marked (tabulateMarking A w key t z))).val =
      A.states.idxOf (A.eval (t.marked z)) := by
  have mod_idx (x : A.State) : A.states.idxOf x % (A.states.length+1) = A.states.idxOf x :=
    Nat.mod_eq_of_lt ((List.idxOf_lt_length_of_mem (A.complete x)).trans (Nat.lt_succ_self _))
  induction t with
  | leaf l =>
    cases z <;> apply mod_idx
  | node b l r il ir =>
    change lookup (A.transitionTable b)
      ((explicitModel A w key n root).automaton.eval
        ((tabulate A w key l).marked (tabulateMarking A w key l z.1))).val
      ((explicitModel A w key n root).automaton.eval
        ((tabulate A w key r).marked (tabulateMarking A w key r z.2))).val %
      (A.states.length+1) = _
    rw [il,ir]
    unfold lookup
    rw [cell_value,mod_idx]
    rfl

private theorem preserved_scores (A : Automaton (L × Bool) B) (w : L → ℤ) (key : L → ℕ)
    (t : Term L B) (z : t.Marking) :
    (tabulate A w key t).scores (leafScores false) (tabulateMarking A w key t z) =
      t.scores (fun l b => if b then (w l,key l) else (0,0)) z := by
  induction t with
  | leaf l => cases z <;> rfl
  | node b l r il ir =>
    exact congrArg₂ (·+·) (il z.1) (ir z.2)

theorem accepted_tabulation (A : Automaton (L × Bool) B) (w : L → ℤ) (key : L → ℕ)
    (n : ℕ) (t : Term L B) (z : t.Marking) :
    tabulateMarking A w key t z ∈ (explicitModel A w key n t).accepted ↔
      A.accept (A.eval (t.marked z)) = true := by
  have mem (p : Model) (y : p.tree.Marking) : y ∈ p.accepted ↔
      p.automaton.accept (p.automaton.eval (p.tree.marked y)) = true := by simp [Model.accepted]
  refine (mem (explicitModel A w key n t) (tabulateMarking A w key t z)).trans ?_
  change ((A.states.map A.accept)[((explicitModel A w key n t).automaton.eval
    ((tabulate A w key t).marked (tabulateMarking A w key t z))).val]?).getD false =
    true ↔ _
  rw [indexed_state A w key n t t z,state_cell]
  rfl

/-- The finite-state recognizer can be materialized as the public weighted model, with no
promise on state enumeration order or distinctness. All weights, multiplicities and witness
coordinates are preserved by the explicit bijection. -/
theorem tabulation_presents (A : Automaton (L × Bool) B) (w : L → ℤ) (key : L → ℕ)
    (n : ℕ) (t : Term L B) (task : Task) (I : Instance) (φ : Formula) (rV rE : ℕ)
    (weights : Weights I rV rE)
    (e : {z : t.Marking // A.accept (A.eval (t.marked z)) = true} ≃ ↥(Sol I φ rV rE))
    (scores : ∀ z, let v := t.scores (fun l b => if b then (w l,key l) else (0,0)) z.val
      keyWord n v.2 = encodeAssignment (e z).val ∧ (task.weighted = true → v.1 = weight weights (e z).val)) :
    Presents (explicitModel A w key n t) task I φ rV rE weights := by
  let m := tabulateMarking A w key t
  let b := m.subtypeEquiv (p := fun z => A.accept (A.eval (t.marked z)) = true)
    (q := fun z => z ∈ (explicitModel A w key n t).accepted)
    (fun z => (accepted_tabulation A w key n t z).symm)
  refine ⟨b.symm.trans e,?_,?_⟩
  · intro u
    let z := b.symm u
    have h : m z.val = u.val := congrArg Subtype.val (b.apply_symm_apply u)
    change keyWord n ((tabulate A w key t).scores (leafScores false) u.val).2 = _
    rw [← h,preserved_scores]
    exact (scores z).1
  · intro hw u
    let z := b.symm u
    have h : m z.val = u.val := congrArg Subtype.val (b.apply_symm_apply u)
    change ((tabulate A w key t).scores (leafScores false) u.val).1 = _
    rw [← h,preserved_scores]
    exact (scores z).2 hw

end MetricMSO.Compiled

end CourcelleTabulateModel

section CourcelleWitnessKeys

-- CourcelleWitnessKeys
namespace MetricMSO.Compiled

private def value : List Bool → ℕ
  | [] => 0
  | b :: w => Nat.bit b (value w)

private theorem read_value (w : List Bool) : keyWord w.length (value w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    unfold keyWord at ih ⊢
    rw [List.length_cons,List.ofFn_succ]
    simp only [value,Fin.val_zero,Nat.testBit_bit_zero,Fin.val_succ,Nat.testBit_bit_succ]
    rw [ih]

private def chosen {α : Type} [DecidableEq α] (P : Finset α) : Option α → Bool
  | none => false
  | some x => decide (x ∈ P)

private def keyFor {α : Type} [DecidableEq α] (positions : List (Option α)) (x : α) : ℕ :=
  value (positions.map fun j => decide (j = some x))

private theorem sum_keyFor {α : Type} [DecidableEq α] (P : Finset α) (xs : List (Option α)) :
    (∑ x ∈ P, keyFor xs x) = value (xs.map (chosen P)) := by
  induction xs with
  | nil => simp [keyFor,value]
  | cons j xs ih =>
    have step (x : α) : keyFor (j::xs) x = 2*keyFor xs x+(decide (j=some x)).toNat := by
      simp [keyFor,value,Nat.bit_val]
    have head : (∑ x ∈ P, (decide (j=some x)).toNat) = (chosen P j).toNat := by
      cases j with
      | none => simp [chosen]
      | some i =>
        by_cases hi : i ∈ P
        · rw [Finset.sum_eq_single i]
          · simp [chosen,hi]
          · intro b _ h; simp [Ne.symm h]
          · simp [hi]
        · rw [Finset.sum_eq_zero]
          · simp [chosen,hi]
          · intro b hb; have ne : i ≠ b := fun e => hi (e ▸ hb)
            simp [ne]
    simp only [step,Finset.sum_add_distrib,← Finset.mul_sum,ih,head,List.map_cons,value,Nat.bit_val]

open Classical in
/-- One output position for each public membership bit. Nonedges have no membership item;
the two oriented positions of an edge select the same item. -/
noncomputable def outputPositions (I : Instance) (rV rE : ℕ) : List (Option (MembershipItem I rV rE)) :=
  (List.ofFn fun i : Fin rV => List.ofFn fun a : Fin I.n => some (.inl (i,a))).flatten ++
  (List.ofFn fun i : Fin rE => (List.ofFn fun a : Fin I.n => List.ofFn fun b : Fin I.n =>
    if h : s(a,b) ∈ I.G.edgeSet then some (.inr (i,⟨s(a,b),h⟩)) else none).flatten).flatten

noncomputable def itemKey {I : Instance} {rV rE : ℕ} (x : MembershipItem I rV rE) : ℕ := by
  classical
  exact keyFor (outputPositions I rV rE) x

theorem itemKey_fold {I : Instance} {rV rE : ℕ} (x : MembershipItem I rV rE) :
    itemKey x = ((outputPositions I rV rE).map (fun j => decide (j=some x))).foldr Nat.bit 0 := by
  classical
  have eq (bs : List Bool) : value bs = bs.foldr Nat.bit 0 := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [value,ih]
  exact eq _

private theorem encoded_mask {I : Instance} {rV rE : ℕ} (P : Finset (MembershipItem I rV rE)) :
    encodeAssignment (maskAssignment P) = (outputPositions I rV rE).map (chosen P) := by
  classical
  have vert (i : Fin rV) (a : Fin I.n) :
      decide (a ∈ (maskAssignment P).1 i) = chosen P (some (.inl (i,a))) := by
    simp [chosen,maskAssignment]
  have edge (i : Fin rE) (a b : Fin I.n) :
      decide (s(a,b) ∈ (maskAssignment P).2 i) =
      chosen P (if h : s(a,b) ∈ I.G.edgeSet then some (.inr (i,⟨s(a,b),h⟩)) else none) := by
    by_cases h : s(a,b) ∈ I.G.edgeSet
    · simp [chosen,maskAssignment,h,Function.Embedding.coe_subtype]
    · simp [chosen,maskAssignment,h,Function.Embedding.coe_subtype]
  simp only [encodeAssignment,outputPositions,List.map_append,List.map_flatten,
    ← List.ofFn_comp',Function.comp_def,vert,edge]

/-- A secondary key is added once per selected vertex or actual unordered edge, with the
correct number of public output positions. This also reconstructs all leading zero bits. -/
theorem additive_witness_key (I : Instance) (rV rE : ℕ) (P : Finset (MembershipItem I rV rE)) :
    keyWord (outputPositions I rV rE).length (∑ x ∈ P, itemKey x) = encodeAssignment (maskAssignment P) := by
  classical
  change keyWord _ (∑ x ∈ P, keyFor (outputPositions I rV rE) x) = _
  rw [sum_keyFor,encoded_mask]
  simpa only [List.length_map] using read_value ((outputPositions I rV rE).map (chosen P))

private lemma value_lt (xs : List Bool) : value xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih => cases b <;> simp [value,Nat.bit_val,pow_succ] <;> omega

theorem itemKey_size {I : Instance} {rV rE : ℕ} (x : MembershipItem I rV rE) :
    (itemKey x).size ≤ (outputPositions I rV rE).length := by
  classical
  apply Nat.size_le.mpr
  simpa [itemKey,keyFor] using value_lt ((outputPositions I rV rE).map fun j => decide (j=some x))

theorem outputPositions_length (I : Instance) (rV rE : ℕ) :
    (outputPositions I rV rE).length = rV*I.n + rE*(I.n*I.n) := by
  classical
  simp only [outputPositions,List.length_append,List.length_flatten,← List.ofFn_comp',List.length_ofFn]
  simp

end MetricMSO.Compiled

end CourcelleWitnessKeys

section CourcelleTabulatedSize

-- CourcelleTabulatedSize
namespace MetricMSO.Compiled
open BinaryTreeAutomata ExponomialAssortment.FPTAS

private lemma nat_length (a : ℕ) : (encodeNat a).length = 2*a.size+1 := by
  simp [encodeNat,Nat.size_eq_bits_len]; omega

private lemma nat_length_le {a n : ℕ} (h : a ≤ n) : (encodeNat a).length ≤ 2*n+1 := by
  rw [nat_length]
  have hs := Nat.size_le.mpr (Nat.lt_two_pow_self (n:=a))
  omega

private theorem flat_le {α β : Type} (xs : List α) (f : α → List β) (m : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ m) : (xs.flatMap f).length ≤ xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa [List.flatMap_cons,Nat.succ_mul,Nat.add_comm] using
      Nat.add_le_add (h x (by simp)) (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

private theorem row_size {E B : Type} (A : Automaton E B) (b : B) :
    let tab := A.transitionTable b
    let s := A.states.length
    (encodeNat tab.length ++ tab.flatMap (fun row => encodeNat row.length ++ row.flatMap encodeNat)).length ≤
      (2*s+1)*(1+s+s^2) := by
  let s := A.states.length
  let tab := A.transitionTable b
  have len : tab.length = s := by simp [tab,Automaton.transitionTable,s]
  have row (xs : List ℕ) (hx : xs ∈ tab) :
      (encodeNat xs.length ++ xs.flatMap encodeNat).length ≤ 2*s+1+s*(2*s+1) := by
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    rw [List.length_append,List.length_map]
    apply Nat.add_le_add (nat_length_le (le_refl s))
    have all := flat_le (A.states.map fun x => A.states.idxOf (A.atNode b x y)) encodeNat (2*s+1) (by
      intro n hn
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hn
      exact nat_length_le (List.idxOf_lt_length_of_mem (A.complete _)).le)
    simpa [s] using all
  change (encodeNat tab.length ++ _).length ≤ _
  rw [List.length_append]
  have one := nat_length_le (le_of_eq len)
  have all := flat_le tab _ _ row
  rw [len] at all
  nlinarith only [one,all]

private theorem term_length {L B : Type} (A : Automaton (L × Bool) B) (w : L → ℤ) (key : L → ℕ)
    (t : Term L B) (W K : ℕ) (hw : ∀ a, (w a).natAbs.size ≤ W) (hk : ∀ a, (key a).size ≤ K) :
    (encodeTerm (tabulate A w key t)).length ≤
      (10*(A.states.length+1)^3+2*(W+K+1))*t.nodes := by
  let s := A.states.length
  induction t with
  | leaf a =>
    have off := nat_length_le (List.idxOf_lt_length_of_mem (A.complete (A.atLeaf (a,false)))).le
    have on := nat_length_le (List.idxOf_lt_length_of_mem (A.complete (A.atLeaf (a,true)))).le
    have wa := hw a
    have ka := hk a
    simp only [tabulate,encodeTerm,List.length_cons,List.length_append,encodeInt,Term.nodes,Nat.mul_one]
    rw [nat_length (w a).natAbs,nat_length (key a)]
    nlinarith only [off,on,wa,ka,Nat.zero_le (A.states.length^2),Nat.zero_le (A.states.length^3)]
  | node b l r il ir =>
    have rows := row_size A b
    let tab := A.transitionTable b
    change (true :: ((encodeNat tab.length ++ tab.flatMap (fun xs => encodeNat xs.length ++ xs.flatMap encodeNat)) ++
      encodeTerm (tabulate A w key l) ++ encodeTerm (tabulate A w key r))).length ≤ _
    simp only [List.length_cons,List.length_append,Term.nodes,Nat.mul_add,Nat.mul_one]
    dsimp only at rows
    rw [List.length_append] at rows
    dsimp [tab]
    nlinarith only [rows,il,ir,Nat.zero_le (A.states.length^2),Nat.zero_le (A.states.length^3),
      Nat.zero_le (W+K)]

/-- Size in actual binary bits of every field of the tabulated weighted interpreter input,
including all row dimensions and every repeated transition entry. -/
theorem tabulated_size {L B : Type} (A : Automaton (L × Bool) B) (w : L → ℤ) (key : L → ℕ)
    (n : ℕ) (t : Term L B) (W K : ℕ) (hw : ∀ a, (w a).natAbs.size ≤ W)
    (hk : ∀ a, (key a).size ≤ K) (task : Task) :
    ((explicitModel A w key n t).encode task).length ≤
      n+4*A.states.length+18 + (10*(A.states.length+1)^3+2*(W+K+1))*t.nodes := by
  have ht := term_length A w key t W K hw hk
  have head : (encodeNat task.index).length ≤ 13 := by cases task <;> decide
  have len := nat_length_le (le_refl A.states.length)
  change (encodeNat task.index ++ (List.replicate A.states.length true ++ [false]) ++
    (List.replicate n true ++ [false]) ++ encodeNat (A.states.map A.accept).length ++
    (A.states.map A.accept) ++ encodeTerm (tabulate A w key t)).length ≤ _
  simp only [List.length_append,List.length_replicate,List.length_singleton,List.length_map]
  omega

end MetricMSO.Compiled

end CourcelleTabulatedSize

section CourcelleModelExistence

-- CourcelleModelExistence
namespace MetricMSO.Compiled
open BinaryTreeAutomata BinaryTreeAutomata.Relational BinaryTreeAutomata.ChoiceBits
open MetricMSO.Incidence Lax689794.GraphWords
open scoped Classical
noncomputable section

private lemma digit_nodes {B E X : Type} (xs : List X) :
    (digits (E:=E) (B:=B) xs).nodes = 2*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [digits,Term.nodes,ih]; omega

private lemma expanded_nodes {B E X : Type} (fs : E → List X) (r : ℕ) (h : ∀ e, (fs e).length ≤ r)
    (t : Term E B) : (expand fs t).nodes ≤ (2*r+3)*t.nodes := by
  induction t with
  | leaf e =>
    change (digits (E:=E) (B:=B) (fs e)).nodes+1+1 ≤ (2*r+3)*1
    rw [digit_nodes]; have := h e; omega
  | node b l q il iq =>
    change (expand fs l).nodes + (expand fs q).nodes + 1 ≤ (2*r+3)*(l.nodes+q.nodes+1)
    simp only [Nat.mul_add,Nat.mul_one]; omega

private theorem tabulate_nodes {L B : Type} (A : Automaton (L × Bool) B) (w : L → ℤ) (key : L → ℕ)
    (t : Term L B) : (tabulate A w key t).nodes = t.nodes := by
  induction t with
  | leaf => rfl
  | node b l r il ir => simp [tabulate,Term.nodes,il,ir]

private theorem empty_length (task : Task) (yes : Bool) :
    ((emptyModel yes).encode task).length ≤ 70 := by cases task <;> cases yes <;> decide

/-- The concrete weighted model of a specified incidence expression. -/
def fromLayout (m : ℕ) (I : Instance) (φ : Formula) (rV rE : ℕ) (w : Weights I rV rE)
    (t : Term (Entity I) (Join (m+1))) : Model :=
  explicitModel (machine (X:=MembershipItem I rV rE) (query φ (maskReaders m I rV rE)).compile (rV+rE))
    (fun x => x.elim 0 (itemWeight w)) (fun x => x.elim 0 itemKey)
    (outputPositions I rV rE).length (expand (fields I rV rE) t)

/-- Any supplied occurrence-complete incidence expression yields a correct model. -/
theorem fromLayout_presents (m : ℕ) (I : Instance) (φ : Formula) (no : NoMetric φ)
    (rV rE : ℕ) (w : Weights I rV rE) (t : Term (Entity I) (Join (m+1)))
    (nt : t.leafList.Nodup) (covered : ∀ e,e∈t.leafList)
    (rel : ∀ a b,relation (fun _ => 0) t a b ↔ graphRelation I (t.labelAt a) (t.labelAt b))
    (task : Task) : Presents (fromLayout m I φ rV rE w t) task I φ rV rE w := by
  classical
  let c := maskReaders m I rV rE
  let A := (query φ c).compile
  let r := rV+rE
  let J := MembershipItem I rV rE
  let fs := fields I rV rE
  let T := expand fs t
  let B := machine (X:=J) A r
  let score := fun x : J => (itemWeight w x,itemKey x)
  let cost := fun x : Option J => x.elim 0 (itemWeight w)
  let key := fun x : Option J => x.elim 0 itemKey
  let output := (outputPositions I rV rE).length
  let p := explicitModel B cost key output T
  obtain ⟨nd,cover⟩ := coordinates rV rE t nt covered
  have wide := fields_width I rV rE
  let e1 := acceptedMaskEquiv A r fs wide t nd cover
  have check (P : Finset J) : acceptsMask A fs t P ↔ Sat I (maskAssignment P).toEnv φ :=
    recognizes_CMSO_graph (c:=c) (v:=packMask P) t nt covered rel φ no
      (reads_mask _ I rV rE P) (free_env_legal P)
  let e2 := Equiv.subtypeEquivRight check
  let e := (e1.trans e2).trans (solutionMaskEquiv I φ rV rE).symm
  have image (z) : (e z).val = maskAssignment (picked T z.val) := rfl
  have sc (z : T.Marking) :
      T.scores (fun l b => if b then (cost l,key l) else (0,0)) z =
        ∑ x ∈ picked T z, score x := by
    have eq : (fun l b => if b then (cost l,key l) else (0,0)) = bitScore score := by
      funext l b; cases l <;> cases b <;> rfl
    rw [eq]; exact scores_eq_sum T nd z score
  apply tabulation_presents B cost key output T task I φ rV rE w e
  intro z
  dsimp only
  rw [sc,image]
  constructor
  · have proj := map_sum (AddMonoidHom.snd ℤ ℕ) score (picked T z.val)
    change (∑ x ∈ picked T z.val, score x).2 = ∑ x ∈ picked T z.val, itemKey x at proj
    rw [proj]; exact additive_witness_key I rV rE (picked T z.val)
  · intro _
    have proj := map_sum (AddMonoidHom.fst ℤ ℕ) score (picked T z.val)
    exact proj.trans (weight_maskAssignment w (picked T z.val)).symm

/-- A bounded-width graph has a single explicit finite-state weighted model representing
its entire solution family. Each subset and optimal witness is counted with its genuine
multiplicity. The bounds concern the representation before it is executed by a machine. -/
theorem model_exists_of_nice {I : Instance} {D : List ℕ} {tw : ℕ} (hd : NiceDecomposition I.G tw D)
    (φ : Formula) (no : NoMetric φ) (rV rE : ℕ) (w : Weights I rV rE) :
    ∃ p : Model, (∀ task, Presents p task I φ rV rE w) ∧
      p.maxState ≤ 2^(rV+rE+1)+stateBound (φ.length+colorBudget tw)+1 ∧
      p.tree.nodes ≤ (2*(rV+rE)+3)*(2*Fintype.card (Entity I)+1) ∧
      ∀ task W, (∀ x, (itemWeight w x).natAbs.size ≤ W) →
        let L := (outputPositions I rV rE).length
        (p.encode task).length ≤ L+4*p.maxState+18+
          (10*(p.maxState+1)^3+2*(W+L+1))*p.tree.nodes := by
  classical
  by_cases hn : I.n = 0
  · refine ⟨emptyModel (emptyTruth φ rV rE),fun task => empty_model_presents task I hn _ _ _ _,?_,?_,?_⟩
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · change 1 ≤ (2*(rV+rE)+3)*_; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · intro task W _
      apply (empty_length task _).trans
      change 70 ≤ _+4*1+18+(10*(1+1)^3+2*(W+_+1))*1
      omega
  · letI : Nonempty (Entity I) := ⟨.inl ⟨0,by omega⟩⟩
    obtain ⟨t,nt,covered,rel,nodes⟩ := incidence_term_of_nice hd
    let c := maskReaders (tw+1+2^(tw+1)*2^(tw+1)) I rV rE
    let A := (query φ c).compile
    let r := rV+rE
    let J := MembershipItem I rV rE
    let fs := fields I rV rE
    let T := expand fs t
    let B := machine (X:=J) A r
    let score := fun x : J => (itemWeight w x,itemKey x)
    let cost := fun x : Option J => x.elim 0 (itemWeight w)
    let key := fun x : Option J => x.elim 0 itemKey
    let output := (outputPositions I rV rE).length
    let p := explicitModel B cost key output T
    have wide := fields_width I rV rE
    refine ⟨p,fun task => fromLayout_presents _ I φ no rV rE w t nt covered rel task,?_,?_,?_⟩
    · change B.states.length ≤ _
      rw [machine_size]
      exact Nat.add_le_add_right (Nat.add_le_add_left (states_le φ c) _) 1
    · change (tabulate B cost key T).nodes ≤ _
      rw [tabulate_nodes]
      apply (expanded_nodes fs r wide t).trans
      exact Nat.mul_le_mul_left _ (by omega)
    · intro task W hw
      have hc (a : Option J) : (cost a).natAbs.size ≤ W := by cases a <;> simp [cost,hw]
      have hk (a : Option J) : (key a).size ≤ output := by
        cases a with
        | none => simp [key]
        | some x => exact itemKey_size x
      have result := tabulated_size B cost key output T W output hc hk task
      dsimp only
      change _ ≤ output+4*B.states.length+18+(10*(B.states.length+1)^3+2*(W+output+1))*(tabulate B cost key T).nodes
      rw [tabulate_nodes]; exact result

end
end MetricMSO.Compiled

end CourcelleModelExistence

section CourcelleLocalCorrect

-- CourcelleLocalCorrect
namespace MetricMSO.Compiler.Local
open BinaryTreeAutomata BinaryTreeAutomata.Relational BinaryTreeAutomata.Numeric
open ChoiceBits Incidence LayoutTape
open ExponomialAssortment.FPTAS (encodeNat encodeInt)
open scoped Classical
noncomputable section
abbrev item (x : Input) := MembershipItem x.I x.rV x.rE
abbrev autom (x : Input) (m : ℕ) := (query x.φ (maskReaders m x.I x.rV x.rE)).compile
abbrev main (x : Input) (m : ℕ) := machine (X:=item x) (autom x m) (x.rV+x.rE)
def getPiece (xs : List Word) (i : ℕ) := (xs[i]?).getD []

structure Ready (x : Input) (m : ℕ) (p : Entity x.I) (o : Join (m+1)) (ws : List Word) : Prop where
  states : getPiece ws 0 = unary (main x m).states.length
  final : getPiece ws 1 = encodeNat ((main x m).states.map (main x m).accept).length ++
    (main x m).states.map (main x m).accept
  digit : getPiece ws 2 = rowWire ((main x m).transitionTable .digit)
  emit : getPiece ws 3 = rowWire ((main x m).transitionTable (.emit p))
  join : getPiece ws 4 = rowWire ((main x m).transitionTable (.join o))
  dummy : getPiece ws 5 =
    leafHead ((main x m).states.idxOf ((main x m).atLeaf (none,false)))
      ((main x m).states.idxOf ((main x m).atLeaf (none,true))) ++ tailLeaf 0 0
  coord : ∀ a : item x, getPiece ws 6 =
    leafHead ((main x m).states.idxOf ((main x m).atLeaf (some a,false)))
      ((main x m).states.idxOf ((main x m).atLeaf (some a,true)))

theorem diagonal_spec (I : Instance) (a : Entity I) : diagonal (entityPair I a) = vertexFlag I a := by
  cases a <;> simp [diagonal,entityPair,vertexFlag,ends_ne]

private theorem ready (x : Input) (m : ℕ) (l : Label) (p : Entity x.I) (o : Join (m+1))
    (hp : (labelParts l).1=entityPair x.I p) (ht : table (datum x m l)=tableOf o) :
    Ready x m p o (pieces (datum x m l)) := by
  let d := datum x m l
  let q := Numeric.compile (Syntax.Code.tree x.φ,((m+1,tableOf o),env d))
  have arg : Reader.Agrees (env d) (maskReaders m x.I x.rV x.rE) (fun i => (p,i)) (2^x.φ.length) := by
    dsimp only [d,env,datum,global,surface]
    rw [hp,diagonal_spec]
    exact Reader.initial _ _ _ _ _ _ _ _ (fun j hj => (flags_spec x p j hj).1) (fun j hj => (flags_spec x p j hj).2)
  obtain ⟨enc,spec⟩ := compile_rep x.φ x.φ.length le_rfl o (env d) _ _ arg
  have rep : Represents q (autom x m) (fun i => (p,i)) o (Choice.modulus (x.rV+x.rE)) enc := by
    have eq : Reader.basis (env d) = Choice.modulus (x.rV+x.rE) := by rfl
    rw [eq] at spec;exact spec
  let B := main x m
  have dom := congrArg List.length (Choice.domain_spec (X:=item x) rep)
  rw [List.length_map] at dom
  have fin := Choice.final_spec (X:=item x) rep
  have dig := Choice.rows_spec (X:=item x) rep .digit (Or.inl rfl)
  have emit := Choice.rows_spec (X:=item x) rep (.emit p) (Or.inr (Or.inl rfl))
  have join := Choice.rows_spec (X:=item x) rep (.join o) (Or.inr (Or.inr rfl))
  have off := Choice.leaf_spec rep (none : Option (item x)) false
  have on := Choice.leaf_spec rep (none : Option (item x)) true
  have same : Numeric.compile (Syntax.Code.parse d.1.1,(d.1.2.2.2,table d),env d)=q := by
    change Numeric.compile (Syntax.Code.parse x.φ.encode,(m+1,table (datum x m l)),env d)=q
    rw [Syntax.Code.parse_encoded,ht]
  change Ready _ _ _ _ (pieces d)
  constructor
  · change unary (Choice.domain _ _).length=_
    rw [same];exact congrArg unary dom
  · change encodeNat (Choice.finalBits _ _).length ++ Choice.finalBits _ _=_
    rw [same];exact congrArg (fun xs : List Bool => encodeNat xs.length ++ xs) fin
  · change rowWire (Choice.rows _ 0 _)=_;rw [same];exact congrArg rowWire dig
  · change rowWire (Choice.rows _ 1 _)=_;rw [same];exact congrArg rowWire emit
  · change rowWire (Choice.rows _ 2 _)=_;rw [same];exact congrArg rowWire join
  · change leafHead (Choice.activeLeaf _ _ false false) (Choice.activeLeaf _ _ false true) ++ tailLeaf 0 0 = _
    rw [same];exact congrArg (fun xs => xs++tailLeaf 0 0) (congrArg₂ leafHead off on)
  · intro a
    change leafHead (Choice.activeLeaf _ _ true false) (Choice.activeLeaf _ _ true true) = _
    rw [same]; exact congrArg₂ leafHead (Choice.leaf_spec rep (some a) false) (Choice.leaf_spec rep (some a) true)

theorem leaf_ready (x : Input) (m : ℕ) (p : Entity x.I) :
    Ready x m p (blankJoin m) (pieces (datum x m (.inl (entityPair x.I p)))) :=
  ready _ _ _ _ _ rfl (blank_spec m)

theorem join_ready (x : Input) (m : ℕ) (hn : 0<x.I.n) (o : Join (m+1)) :
    Ready x m (.inl ⟨0,hn⟩) o (pieces (datum x m (.inr (tableOf o)))) := ready _ _ _ _ _ rfl rfl

theorem empty_piece (x : Input) (m : ℕ) (l : Label) :
    getPiece (pieces (datum x m l)) 7 = Syntax.Code.emptyBody (Compiled.emptyTruth x.φ x.rV x.rE) := by
  change Syntax.Code.emptyBody (Syntax.Code.emptyTest (Syntax.Code.parse x.φ.encode,x.rV,x.rE))=_
  rw [Syntax.Code.parse_encoded,Syntax.Code.empty_spec]

end
end MetricMSO.Compiler.Local

end CourcelleLocalCorrect

section CourcelleCoordinates

-- CourcelleCoordinates
namespace MetricMSO.Compiler.Coordinates
open MetricMSO.Incidence
open scoped Classical
noncomputable section
abbrev Point := ℕ × ℕ
abbrev Coord := Bool × ℕ × Point

def coords (v e n : ℕ) (pairs : List Point) : List Coord :=
  (List.range v).flatMap (fun i => (List.range n).map (fun a => (true,i,(a,a)))) ++
  (List.range e).flatMap (fun i => pairs.map (fun p => (false,i,p)))

def canon (p : Point) := (min p.1 p.2,max p.1 p.2)
def positions (v e n : ℕ) := coords v e n ((grid n).map canon)
def weightCoords (v e : ℕ) (g : ℕ × Word) := coords v e g.1 ((grid g.1).filter (edgeTest g))

def wire {I : Instance} {v e : ℕ} : MembershipItem I v e → Coord
  | .inl (i,a) => (true,i.val,entityPair I (.inl a))
  | .inr (i,a) => (false,i.val,entityPair I (.inr a))

theorem wire_injective {I : Instance} {r s : ℕ} : Function.Injective (@wire I r s) := by
  rintro (⟨i,a⟩|⟨i,a⟩) (⟨j,b⟩|⟨j,b⟩) h <;> simp only [wire,Prod.mk.injEq] at h
  · exact congrArg Sum.inl (Prod.ext (Fin.ext h.2.1) (Sum.inl.inj (entityPair_injective I h.2.2)))
  · cases h.1
  · cases h.1
  · exact congrArg Sum.inr (Prod.ext (Fin.ext h.2.1) (Sum.inr.inj (entityPair_injective I h.2.2)))

def ordered (I : Instance) (v e : ℕ) : List (MembershipItem I v e) :=
  (List.finRange v).flatMap (fun i => (List.finRange I.n).map (fun a => Sum.inl (i,a))) ++
  (List.finRange e).flatMap (fun i => (orderedEdges I).map (fun a => Sum.inr (i,a)))

theorem ordered_all {I : Instance} {v e : ℕ} (a : MembershipItem I v e) : a∈ordered I v e := by
  rcases a with ⟨i,a⟩|⟨i,a⟩
  · simp [ordered]
  · have all := entities_complete I (.inr a)
    have mem : a∈orderedEdges I := by simpa [entities] using all
    simp [ordered,mem]

private theorem range_nat (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

private theorem edge_order (I : Instance) :
    (grid I.n).filter (edgeTest (I.n,adjBits I)) = (orderedEdges I).map (fun a => entityPair I (.inr a)) := by
  have eq := points_correct I
  simp only [points,entities,List.map_append,List.map_map] at eq
  have head : (List.range I.n).map (fun a => (a,a)) =
      (List.finRange I.n).map (entityPair I ∘ Sum.inl) := by rw [←range_nat,List.map_map];rfl
  rw [head] at eq; exact List.append_cancel_left eq

theorem weight_coords (I : Instance) (v e : ℕ) :
    weightCoords v e (I.n,adjBits I) = (ordered I v e).map wire := by
  simp only [weightCoords,coords,ordered,edge_order,←range_nat,List.map_append,List.map_flatMap,
    List.flatMap_map,List.map_map,Function.comp_def,wire,entityPair]

theorem weights_spec {I : Instance} {v e : ℕ} (w : Weights I v e) :
    weightNumbers w = (ordered I v e).map (itemWeight w) := by
  simp only [weightNumbers,ordered,List.map_append,List.map_flatMap,List.map_map,Function.comp_def,
    itemWeight,map_ordered_edges,List.ofFn_eq_map,←List.flatMap_def]

def weightAt (ls : List Coord) (ws : List ℤ) (a : Coord) := (ws[ls.idxOf a]?).getD 0
def keyAt (ls : List Coord) (a : Coord) := Syntax.Code.val (ls.map (fun b => decide (b=a)))

theorem cost_at {I : Instance} {v e : ℕ} (w : Weights I v e) (a : MembershipItem I v e) :
    weightAt (weightCoords v e (I.n,adjBits I)) (weightNumbers w) (wire a) = itemWeight w a := by
  have hit (xs : List (MembershipItem I v e)) (ha : a∈xs) :
      ((xs.map (itemWeight w))[(xs.map wire).idxOf (wire a)]?).getD 0 = itemWeight w a := by
    induction xs with
    | nil => simp at ha
    | cons b xs ih =>
      by_cases h : b=a
      · subst b;simp
      · have tail : a∈xs := (List.mem_cons.mp ha).resolve_left (Ne.symm h)
        simpa [List.idxOf_cons_ne _ (wire_injective.ne h)] using ih tail
  rw [weightAt,weight_coords,weights_spec];exact hit _ (ordered_all a)

private theorem ordinal_pair {n : ℕ} (a b : Sym2 (Fin n)) :
    (a.inf.val,a.sup.val) = (b.inf.val,b.sup.val) ↔ a=b := by
  constructor
  · intro eq
    rw [←sorted_edge a,←sorted_edge b]
    exact congrArg₂ (fun i j => s(i,j)) (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))
  · rintro rfl;rfl

private theorem edge_flag {I : Instance} {v e : ℕ} (x : MembershipItem I v e) (i : Fin e) (a b : Fin I.n) :
    decide ((false,i.val,canon (a.val,b.val))=wire x) =
      decide ((if h : s(a,b)∈I.G.edgeSet then some (Sum.inr (i,⟨s(a,b),h⟩)) else none) = some x) := by
  rcases x with ⟨j,u⟩|⟨j,u⟩
  · split_ifs <;> simp [wire]
  · have sort : canon (a.val,b.val) = ((s(a,b)).inf.val,(s(a,b)).sup.val) := rfl
    have pair := ordinal_pair s(a,b) u.val
    apply Bool.eq_iff_iff.mpr
    by_cases h : s(a,b)∈I.G.edgeSet
    · simp only [wire,entityPair,dif_pos h,decide_eq_true_eq,Option.some.injEq,Sum.inr.injEq,Prod.mk.injEq,
        true_and,Subtype.mk.injEq,Fin.ext_iff]
      constructor
      · rintro ⟨hi,he⟩;exact ⟨hi,Subtype.ext (pair.mp (sort.symm.trans he))⟩
      · rintro ⟨hi,he⟩;exact ⟨hi,sort.trans (pair.mpr (congrArg Subtype.val he))⟩
    · have ne : s(a,b)≠u.val := fun he => h (he ▸ u.property)
      have bad : (false,i.val,canon (a.val,b.val)) ≠ wire (v:=v) (Sum.inr (j,u)) :=
        fun he => ne (pair.mp (sort.symm.trans (congrArg (fun p : Coord => p.2.2) he)))
      simp [h,bad]

theorem key_at {I : Instance} {v e : ℕ} (x : MembershipItem I v e) :
    keyAt (positions v e I.n) (wire x) = Compiled.itemKey x := by
  rw [Compiled.itemKey_fold]
  unfold keyAt Syntax.Code.val
  congr 1
  have vert (i : Fin v) (a : Fin I.n) : decide ((true,i.val,(a.val,a.val))=wire x) =
      decide (some (Sum.inl (i,a))=some x) := by
    change decide (wire (e:=e) (Sum.inl (i,a))=wire x)=_
    simp [wire_injective.eq_iff]
  simp only [positions,coords,grid,Compiled.outputPositions,←range_nat,List.map_append,List.map_flatMap,
    List.flatMap_map,List.map_map,List.ofFn_eq_map,List.map_flatten,List.flatMap_def,Function.comp_def,
    vert,edge_flag]

theorem positions_length (v e n : ℕ) : (positions v e n).length = v*n+e*(n*n) := by
  simp [positions,coords,grid,List.length_flatMap,Function.comp_def]

end
end MetricMSO.Compiler.Coordinates

end CourcelleCoordinates

section CourcelleCoordinateTape

-- CourcelleCoordinateTape
namespace MetricMSO.Compiler.Coordinates
open OAI.ExactQuantumFactoring.BitStackProgram BinaryTM2.Parameter
namespace FileLocalCourcelleCoordinateTapebits
abbrev bits := (id : Word → Word)
end FileLocalCourcelleCoordinateTapebits
open FileLocalCourcelleCoordinateTapebits (bits)
abbrev coordCodec := Codec.flag.pair (Codec.nat.pair (Codec.nat.pair Codec.nat))
abbrev coordE := prodCode Procedure.boolCode (prodCode Nat.bits pointE)
abbrev coordsE := BinaryDelimitedList.encode coordE
abbrev dimsE := prodCode unaryCode (prodCode unaryCode unaryCode)
abbrev costE := BinaryDelimitedList.encode intCode
abbrev origin : Coord := (false,0,0,0)

noncomputable def eqP : Procedure (prodCode coordE coordE) Procedure.boolCode
    (fun x => decide (x.1=x.2)) := BinaryDelimitedList.wireEq coordE (fun x y h => by
  have eq := congrArg coordCodec.read h
  simpa only [show coordE=coordCodec.write by rfl,coordCodec.inverse] using eq)

private noncomputable def groupsP (b : Bool) : Procedure (prodCode unaryCode pointsE) coordsE
    (fun z => (List.range z.1).flatMap fun i => z.2.map (fun p => (b,i,p))) := by
  let arg := prodCode unaryCode pointsE
  let row := ((Procedure.constant (prodCode Nat.bits pointE) Procedure.boolCode b).pair
    (Procedure.identity (prodCode Nat.bits pointE)))
  let whole := Procedure.first arg Nat.bits
  let j := Procedure.second arg Nat.bits
  let ps := (Procedure.second unaryCode pointsE).comp whole
  let items := (BinaryDelimitedList.mapWith Nat.bits pointE coordE (0,0) row).comp (j.pair ps)
  let table := BinaryDelimitedList.rangeIn (Procedure.first unaryCode pointsE) items
  exact ((BinaryDelimitedList.flattenP coordE).comp table).congrFun
    (by intro z;simp [Function.comp_def,List.flatMap_def])

private noncomputable def coordsP : Procedure (prodCode dimsE pointsE) coordsE
    (fun z => coords z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  let dim := Procedure.first dimsE pointsE
  let v := (Procedure.first unaryCode (prodCode unaryCode unaryCode)).comp dim
  let someDim := (Procedure.second unaryCode (prodCode unaryCode unaryCode)).comp dim
  let e := (Procedure.first unaryCode unaryCode).comp someDim
  let n := (Procedure.second unaryCode unaryCode).comp someDim
  let a := Procedure.second (prodCode dimsE pointsE) Nat.bits
  let vertices := BinaryDelimitedList.rangeIn n (a.pair a)
  let first := (groupsP true).comp (v.pair vertices)
  let second := (groupsP false).comp (e.pair (Procedure.second dimsE pointsE))
  exact ((BinaryDelimitedList.appendP coordE).comp (first.pair second)).congrFun
    (by intro z;simp only [Function.comp_def,coords,List.map_map])

private noncomputable def canonicalP : Procedure pointE pointE canon := by
  let a := Procedure.first Nat.bits Nat.bits
  let b := Procedure.second Nat.bits Nat.bits
  exact ((Procedure.conditional Procedure.binaryLe (a.pair b) (b.pair a))).congrFun
    (by rintro ⟨a,b⟩;by_cases h : a≤b <;> simp [canon,h,le_of_not_ge,Function.comp_def,min_def,max_def] <;> omega)

noncomputable def positionsP : Procedure dimsE coordsE (fun z => positions z.1 z.2.1 z.2.2) := by
  let n := (Procedure.second unaryCode unaryCode).comp (Procedure.second unaryCode (prodCode unaryCode unaryCode))
  let ps := gridP.comp n
  let unitE := fun _ : Unit => ([] : Word)
  let can := canonicalP.comp (Procedure.second unitE pointE)
  let grid := (BinaryDelimitedList.mapWith unitE pointE pointE (0,0) can).comp
    ((Procedure.constant dimsE unitE ()).pair ps)
  exact coordsP.comp ((Procedure.identity dimsE).pair grid)

noncomputable def weightsP : Procedure (prodCode dimsE graphE) coordsE
    (fun z => coords z.1.1 z.1.2.1 z.1.2.2 ((grid z.2.1).filter (edgeTest z.2))) := by
  let graph := Procedure.second dimsE graphE
  let n := (Procedure.first unaryCode bits).comp graph
  let edges := (BinaryDelimitedList.filterWith graphE pointE (0,0) edgeTestP).comp (graph.pair (gridP.comp n))
  exact coordsP.comp ((Procedure.first dimsE graphE).pair edges)

noncomputable def keyP : Procedure (prodCode coordE coordsE) Nat.bits (fun x => keyAt x.2 x.1) := by
  let same : Procedure (prodCode coordE coordE) Procedure.boolCode (fun z => decide (z.2=z.1)) := eqP.congrFun (fun x => by simp [eq_comm])
  let marks := BinaryDelimitedList.flagsP.comp (BinaryDelimitedList.mapWith coordE coordE Procedure.boolCode origin same)
  have eq (w : Word) : Syntax.Code.val w=binaryValue w := by
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp [Syntax.Code.val,binaryValue,Nat.bit_val] at * <;> omega
  exact (Procedure.normalize.comp marks).congrFun (fun z => (eq _).symm)

noncomputable def costP : Procedure (prodCode coordE (prodCode coordsE costE)) intCode
    (fun x => weightAt x.2.1 x.2.2 x.1) := by
  let a := Procedure.first coordE (prodCode coordsE costE)
  let r := Procedure.second coordE (prodCode coordsE costE)
  let i := Procedure.unaryToBits.comp ((BinaryDelimitedList.indexP coordE origin eqP).comp
    (a.pair ((Procedure.first coordsE costE).comp r)))
  let take := (BinaryDelimitedList.get intCode 0).comp (i.pair ((Procedure.second coordsE costE).comp r))
  apply take.congrFun
  rintro ⟨a,ls,ws⟩
  change (ws[_]?).getD 0 = (ws[ls.idxOf a]?).getD 0
  congr 2
  dsimp only [Function.comp_apply,id_eq,Prod.fst,Prod.snd]
  induction ls with
  | nil => rfl
  | cons b ls ih => by_cases h : b=a
                    · subst b;simp
                    · simp only [List.idxOf_cons,beq_false_of_ne h]
                      change (bif decide (b=a) then 0 else _+1) = _
                      simp only [decide_eq_false h,Bool.cond_false,ih]

noncomputable def tailLeafP : Procedure (prodCode intCode Nat.bits) bits (fun z =>
    ExponomialAssortment.FPTAS.encodeInt z.1 ++ ExponomialAssortment.FPTAS.encodeNat z.2) := by
  let z := Procedure.first intCode Nat.bits
  let n := Procedure.second intCode Nat.bits
  let put := BinaryTM2.self_delimiting_arithmetic_codecs
  let suffix := put.1.2.some.comp (n.pair (Procedure.constant (prodCode intCode Nat.bits) bits []))
  let bytes : Procedure (prodCode intCode Nat.bits) bits (fun p => ExponomialAssortment.FPTAS.encodeNat p.2) :=
    suffix.result (fun p => by simp [Function.comp_def])
  exact (put.2.1.2.some.comp (z.pair bytes)).result (fun _ => rfl)

end MetricMSO.Compiler.Coordinates

end CourcelleCoordinateTape

section CourcelleFragmentTape

-- CourcelleFragmentTape
namespace MetricMSO.Compiler.Local
open OAI.ExactQuantumFactoring.BitStackProgram
open Coordinates LayoutTape
namespace FileLocalCourcelleFragmentTapebits
abbrev bits := (id : Word → Word)
end FileLocalCourcelleFragmentTapebits
open FileLocalCourcelleFragmentTapebits (bits)

abbrev Scores := List Coord × List Coord × List ℤ
abbrev scoresE := prodCode coordsE (prodCode coordsE costE)
abbrev World := (ℕ × ℕ) × Scores
abbrev worldE := prodCode (prodCode unaryCode unaryCode) scoresE
abbrev Decorated := Label × List Word
abbrev decorE := prodCode labelE fragmentE
abbrev defaultDecor : Decorated := (.inl (0,0),[])

def charge (c : Scores) (a : Coord) := tailLeaf (weightAt c.2.1 c.2.2 a) (keyAt c.1 a)
def chunk (w : World) (d : Decorated) : Word :=
  let get := fun i : ℕ => (d.2[i]?).getD []
  let info := labelParts d.1
  let p := info.1
  let v := diagonal p
  if info.2.1 then get 4 else
    get 3 ++ (List.range (if v then w.1.1 else w.1.2)).flatMap
      (fun i => get 2 ++ (get 6 ++ charge w.2 (v,i,p))) ++ (get 5 ++ get 5)

noncomputable def chargeP : Procedure (prodCode scoresE coordE) bits (fun z => charge z.1 z.2) := by
  let base := Procedure.first scoresE coordE
  let a := Procedure.second scoresE coordE
  let w := Coordinates.costP.comp (a.pair ((Procedure.second coordsE (prodCode coordsE costE)).comp base))
  let k := Coordinates.keyP.comp (a.pair ((Procedure.first coordsE (prodCode coordsE costE)).comp base))
  exact Coordinates.tailLeafP.comp (w.pair k)

noncomputable def chunkP : Procedure (prodCode worldE decorE) bits (fun z => chunk z.1 z.2) := by
  let arg := prodCode worldE decorE
  let world := Procedure.first worldE decorE
  let decor := Procedure.second worldE decorE
  let parts := labelPartsP.comp ((Procedure.first labelE fragmentE).comp decor)
  let p := (Procedure.first pointE (prodCode Procedure.boolCode opE)).comp parts
  let node := (Procedure.first Procedure.boolCode opE).comp ((Procedure.second pointE (prodCode Procedure.boolCode opE)).comp parts)
  let v := Compiled.Eval.natEq.comp p
  let ar := (Procedure.first (prodCode unaryCode unaryCode) scoresE).comp world
  let n := Procedure.conditional v ((Procedure.first unaryCode unaryCode).comp ar) ((Procedure.second unaryCode unaryCode).comp ar)
  let fs := (Procedure.second labelE fragmentE).comp decor
  let elem (i : ℕ) := (BinaryDelimitedList.get bits []).comp ((Procedure.constant arg Nat.bits i).pair fs)
  let src := Procedure.first arg Nat.bits
  let i := Procedure.second arg Nat.bits
  let a := (v.comp src).pair (i.pair (p.comp src))
  let scores := (Procedure.second (prodCode unaryCode unaryCode) scoresE).comp world
  let ch := chargeP.comp ((scores.comp src).pair a)
  let onew := Procedure.append.comp (((elem 6).comp src).pair ch)
  let cell := Procedure.append.comp (((elem 2).comp src).pair onew)
  let all := (BinaryDelimitedList.concatP bits []).comp (BinaryDelimitedList.rangeIn n cell)
  let pref := Procedure.append.comp ((elem 3).pair all)
  let tail := Procedure.append.comp ((elem 5).pair (elem 5))
  exact (Procedure.conditional node (elem 4) (Procedure.append.comp (pref.pair tail))).congrFun
    (by rintro ⟨w,d⟩;simp [Function.comp_def,chunk,diagonal,List.flatMap_def])

noncomputable def entireP : Procedure (prodCode worldE (BinaryDelimitedList.encode decorE)) bits
    (fun z => z.2.flatMap (chunk z.1)) := by
  let all := BinaryDelimitedList.mapWith worldE decorE bits defaultDecor chunkP
  exact ((BinaryDelimitedList.concatP bits []).comp all).congrFun (by intro z;simp [Function.comp_def,List.flatMap_def])

end MetricMSO.Compiler.Local

end CourcelleFragmentTape

section CourcelleAssignmentBounds

-- CourcelleAssignmentBounds
namespace MetricMSO

private def setLevels : Formula → List (Bool × ℕ)
  | .memV _ i | .cardV _ _ i | .sp i _ _ | .eqgc i _ _ _ _ => [(false, i)]
  | .memE _ i | .cardE _ _ i => [(true, i)]
  | .neg φ | .exV φ | .exE φ | .exVS φ | .exES φ => setLevels φ
  | .and φ ψ => setLevels φ ++ setLevels ψ
  | _ => []

private lemma mem_setLevels (φ : Formula) (i : ℕ) :
    ((false,i) ∈ setLevels φ ↔ φ.usesVS i = true) ∧
    ((true,i) ∈ setLevels φ ↔ φ.usesES i = true) := by
  induction φ <;> simp_all [setLevels, Formula.usesVS, Formula.usesES] <;> grind

private lemma length_setLevels (φ : Formula) : (setLevels φ).length ≤ φ.length := by
  induction φ <;> simp_all [setLevels, Formula.length, Formula.encode, Formula.tag] <;> omega

/-- Each free set variable consumes a distinct occurrence in the input formula. -/
theorem freeSetArity_le_length {φ : Formula} {rV rE : ℕ} (h : IsFormulaIn φ rV rE) :
    rV + rE ≤ φ.length := by
  classical
  let levels := (setLevels φ).toFinset
  let embed : Fin rV ⊕ Fin rE → ↥levels := fun x => match x with
    | .inl i => ⟨(false, i.val), List.mem_toFinset.mpr ((mem_setLevels φ i.val).1.mpr (h.2.1 _ i.isLt))⟩
    | .inr i => ⟨(true, i.val), List.mem_toFinset.mpr ((mem_setLevels φ i.val).2.mpr (h.2.2 _ i.isLt))⟩
  have inj : Function.Injective embed := by
    rintro (i | i) (j | j) he <;> simp_all [embed, Subtype.ext_iff] <;> exact Fin.ext he
  have card := Fintype.card_le_of_injective embed inj
  have hcard : rV + rE ≤ levels.card := by simpa using card
  exact hcard.trans ((List.toFinset_card_le _).trans (length_setLevels φ))

theorem card_pairs_le (n : ℕ) : Fintype.card (Sym2 (Fin n)) ≤ n*n := by
  have h : Function.Surjective (fun p : Fin n × Fin n => s(p.1, p.2)) := by
    intro z
    induction z using Sym2.inductionOn with
    | _ a b => exact ⟨(a,b),rfl⟩
  simpa using Fintype.card_le_of_surjective _ h

/-- Any family of assignments, including either optimal subfamily, fits the same count bound. -/
theorem assignmentFamily_card_le {I : Instance} {rV rE : ℕ}
    (S : Set (Assignment I rV rE)) :
    S.ncard ≤ 2 ^ (I.n * rV + (I.n * I.n) * rE) := by
  classical
  have h : S.ncard ≤ Fintype.card (Assignment I rV rE) := by
    simpa only [Nat.card_eq_fintype_card] using S.ncard_le_card
  have hp := card_pairs_le I.n
  simp only [Assignment, Fintype.card_prod, Fintype.card_fun, Fintype.card_finset,
    Fintype.card_fin, ← pow_mul, ← pow_add] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (by gcongr))

private lemma flat_rows_length {α : Type*} {n m : ℕ} (rows : Fin n → List α)
    (h : ∀ i, (rows i).length = m) : (List.ofFn rows).flatten.length = n*m := by
  rw [List.length_flatten, ← List.ofFn_comp']
  simp [Function.comp_def, h]

/-- The public input contains both the formula and the entire adjacency matrix. -/
theorem input_geometry (task : Task) (I : Instance) (φ : Formula) (rV rE : ℕ)
    (w : Weights I rV rE) :
    I.n * I.n + φ.length ≤ (encodeInput task I φ rV rE w).length := by
  classical
  simp only [encodeInput, encodeInstance, encodeGraph, List.length_append, Formula.length]
  have rows := flat_rows_length (fun a : Fin I.n => List.ofFn fun b : Fin I.n => decide (I.G.Adj a b))
    (m := I.n) (fun _ => List.length_ofFn)
  omega

/-- Binary counts on the three counting tasks have quadratically many input bits at most. -/
theorem assignmentFamily_count_bits {I : Instance} {φ : Formula} {rV rE : ℕ}
    (h : IsFormulaIn φ rV rE) (task : Task) (w : Weights I rV rE)
    (S : Set (Assignment I rV rE)) :
    (ExponomialAssortment.FPTAS.encodeNat S.ncard).length ≤
      2 * (encodeInput task I φ rV rE w).length ^ 2 + 3 := by
  let N := (encodeInput task I φ rV rE w).length
  have dims : I.n * I.n + φ.length ≤ N := input_geometry .. 
  have hn : I.n ≤ I.n * I.n := Nat.le_mul_self _
  have ar := freeSetArity_le_length h
  have exp_le : I.n * rV + (I.n * I.n) * rE ≤ N^2 := calc
    _ ≤ (I.n * I.n) * (rV + rE) := by rw [Nat.mul_add]; gcongr
    _ ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := (sq _).symm
  have bits := Nat.size_le_size (assignmentFamily_card_le S)
  rw [Nat.size_pow] at bits
  simp only [ExponomialAssortment.FPTAS.encodeNat, List.length_append, List.length_replicate,
    List.length_singleton]
  change S.ncard.bits.length + 1 + S.ncard.bits.length ≤ 2 * N ^ 2 + 3
  rw [Nat.size_eq_bits_len]
  omega

end MetricMSO

end CourcelleAssignmentBounds

section CourcelleFinishTape

-- CourcelleFinishTape
namespace MetricMSO.Compiler.Local
open OAI.ExactQuantumFactoring.BitStackProgram
open Coordinates LayoutTape
open ExponomialAssortment.FPTAS (encodeNat)
namespace FileLocalCourcelleFinishTapebits
abbrev bits := (id : Word → Word)
end FileLocalCourcelleFinishTapebits
open FileLocalCourcelleFinishTapebits (bits)
abbrev rowsE := BinaryDelimitedList.encode labelE

noncomputable def world (x : Input) : World :=
  let v := min x.rV x.φ.length
  let e := min x.rE x.φ.length
  ((v,e),positions v e x.I.n,weightCoords v e (x.I.n,adjBits x.I),inputWeights x)

noncomputable def worldP : Procedure Input.code worldE world := by
  let L := readLogic
  let tailE := prodCode Nat.bits (prodCode Nat.bits costE)
  let raw := (Procedure.first bits tailE).comp L
  let tail := (Procedure.second bits tailE).comp L
  let other := (Procedure.second Nat.bits (prodCode Nat.bits costE)).comp tail
  let bound := Procedure.length.comp raw
  let v := Decomposition.capUnary.comp (((Procedure.first Nat.bits (prodCode Nat.bits costE)).comp tail).pair bound)
  let e := Decomposition.capUnary.comp (((Procedure.first Nat.bits costE).comp other).pair bound)
  let n := (Procedure.first unaryCode bits).comp graphP
  let dims := v.pair (e.pair n)
  let pos := positionsP.comp dims
  let ws := weightsP.comp (dims.pair graphP)
  let cs := (Procedure.second Nat.bits costE).comp other
  exact (v.pair e).pair (pos.pair (ws.pair cs))

noncomputable def output (x : Input) (m : ℕ) (ls : List Label) (b : ℕ) : Word :=
  let ctx := world x
  let result := fun l => queryTable b (datum x m l)
  let hd := result (.inl (0,0))
  let get := fun (i : ℕ) => (hd[i]?).getD []
  encodeNat x.task.index ++ (if x.I.n=0 then get 7 else
    get 0 ++ unary ctx.2.1.length ++ get 1 ++ ls.flatMap (fun l => chunk ctx (l,result l)))

noncomputable def finishP : Procedure (prodCode layoutRecordE tableE) bits
    (fun z => output z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  let arg := prodCode layoutRecordE tableE
  let recd := Procedure.first layoutRecordE tableE
  let tab := Procedure.second layoutRecordE tableE
  let x := (Procedure.first Input.code (prodCode unaryCode rowsE)).comp recd
  let rest := (Procedure.second Input.code (prodCode unaryCode rowsE)).comp recd
  let m := (Procedure.first unaryCode rowsE).comp rest
  let ls := (Procedure.second unaryCode rowsE).comp rest
  let global := globalP.comp (x.pair m)
  let ctx := ((global.pair (signatureP.comp x)).pair tab)
  let source := worldP.comp x
  let attached := (BinaryDelimitedList.mapWith dataE labelE decorE (.inl (0,0)) attachedP).comp (ctx.pair ls)
  let tree := entireP.comp (source.pair attached)
  let basis := attachedP.comp (ctx.pair (Procedure.constant arg labelE (.inl (0,0))))
  let hd := (Procedure.second labelE fragmentE).comp basis
  let get (i : ℕ) := (BinaryDelimitedList.get bits []).comp ((Procedure.constant arg Nat.bits i).pair hd)
  let score := (Procedure.second (prodCode unaryCode unaryCode) scoresE).comp source
  let positions := (Procedure.first coordsE (prodCode coordsE costE)).comp score
  let len := (BinaryDelimitedList.countP coordE origin).comp positions
  let unaryRaw := (Procedure.identity bits).precompose unaryCode
  let wit := Procedure.append.comp ((unaryRaw.comp len).pair (Procedure.constant arg bits [false]))
  let body := Procedure.append.comp ((Procedure.append.comp ((Procedure.append.comp ((get 0).pair wit)).pair (get 1))).pair tree)
  let tag := (Procedure.first Nat.bits (prodCode Nat.bits (prodCode bits (prodCode Nat.bits (prodCode bits
    (prodCode Nat.bits (prodCode bits bits))))))).comp (parseInput.comp x)
  let n := Procedure.unaryToBits.comp ((Procedure.first unaryCode bits).comp (graphP.comp x))
  let selected := Procedure.conditional (Procedure.binaryZero.comp n) (get 7) body
  let send := BinaryTM2.self_delimiting_arithmetic_codecs.1.2.some.comp (tag.pair selected)
  apply send.result
  intro z
  simp [Function.comp_def,output,world,datum,unary,unaryCode,List.flatMap_map]
  rfl

end MetricMSO.Compiler.Local

end CourcelleFinishTape

section CourcelleLookupBound

-- CourcelleLookupBound
namespace MetricMSO.Compiler.Local
open OAI.ExactQuantumFactoring.BitStackProgram BinaryTM2.Parameter
open LayoutTape BinaryTreeAutomata BinaryTreeAutomata.Relational
def plen (a b : ℕ) := 2*a+b+1
def numBound (k : ℕ) := (2*k+2)*k+1
def opBound (k : ℕ) := plen (numBound k) (plen (numBound k) (plen (k*k) (k*k)))
def byteBudget (s : ℕ) :=
  let k := s+1
  let q := 2^(s+1)
  plen (plen s (plen s (plen s k))) (plen 1 (plen q (plen q (plen 1 (opBound k)))))
def dictBound (s : ℕ) := 2^(byteBudget s+1)

theorem bound_pr : Primrec dictBound := by unfold dictBound byteBudget opBound numBound plen;fun_prop

private theorem plen_mono {a b c d : ℕ} (ha : a≤b) (hc : c≤d) : plen a c ≤ plen b d := by unfold plen;omega
private theorem bits_length_le (n : ℕ) : n.bits.length≤n := by
  rw [Nat.size_eq_bits_len];exact Nat.size_le.mpr Nat.lt_two_pow_self

private theorem numbers_len {k : ℕ} (xs : List ℕ) (hb : ∀ x∈xs,x ≤ k) :
    (BinaryDelimitedList.encode Nat.bits xs).length ≤ (2*k+2)*xs.length+1 := by
  induction xs with
  | nil => simp [BinaryDelimitedList.encode]
  | cons a xs ih =>
    have ha := (bits_length_le a).trans (hb a (by simp))
    have hh := ih (fun x hx => hb x (by simp [hx]))
    simp only [BinaryDelimitedList.encode,List.length_cons,pairBits_length,Nat.mul_succ];omega

def Allowed (m : ℕ) : Label → Prop
  | .inl _ => True
  | .inr t => ∃ o : Join (m+1),t=tableOf o

theorem allowed_term {E : Type} {m : ℕ} (f : E → VertexPair) (t : Term E (Join (m+1))) :
    ∀ l∈leafLabels f tableOf t,Allowed m l := by
  induction t with
  | leaf e =>
    intro l h;have eq : l=.inl (f e) := by simpa [leafLabels] using h
    subst l;trivial
  | node o a b ia ib =>
    intro l h
    simp only [leafLabels,List.mem_cons,List.mem_append] at h
    rcases h with rfl|h|h
    · exact ⟨o,rfl⟩
    · exact ia l h
    · exact ib l h

private theorem numeric_bound {k : ℕ} (f : Fin k → Fin k) :
    (BinaryDelimitedList.encode Nat.bits ((List.finRange k).map fun a => (f a).val)).length ≤ numBound k := by
  have h := numbers_len ((List.finRange k).map fun a => (f a).val) (k:=k) (by
    intro v hv;obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv;exact (f a).isLt.le)
  simpa [numBound] using h

private theorem plane_len {k : ℕ} (p : Fin k → Fin k → Bool) : (finPlane p).length = k*k := by
  simp [finPlane,List.length_flatMap,Function.comp_def]
private theorem actual_bound {n k : ℕ} (o : Join n) (hn : n≤k) : (opE (tableOf o)).length ≤ opBound k := by
  have en (f : Fin n → Fin n) := (numeric_bound f).trans
    (show numBound n≤numBound k by unfold numBound;gcongr)
  simp only [opE,prodCode,pairBits_length,tableOf,id_eq,plane_len]
  exact plen_mono (en _) (plen_mono (en _) (plen_mono (Nat.mul_le_mul hn hn) (Nat.mul_le_mul hn hn)))

theorem lookup_bound (x : Input) (m : ℕ) (scope : IsFormulaIn x.φ x.rV x.rE) (l : Label) (hl : Allowed m l) :
    BinaryDelimitedList.sealed (datumCodec.write (datum x m l)) ≤ dictBound (x.φ.length+m) := by
  let s := x.φ.length+m
  have ar := freeSetArity_le_length scope
  have hφ : x.φ.length ≤ s := by dsimp [s];omega
  have hv := (bits_length_le x.rV).trans (show x.rV ≤ s by dsimp [s];omega)
  have he := (bits_length_le x.rE).trans (show x.rE ≤ s by dsimp [s];omega)
  have hm : m+1 ≤ s+1 := by dsimp [s];omega
  have hk := (bits_length_le (m+1)).trans hm
  have global_size : (globalCodec.write (global x m)).length ≤ plen s (plen s (plen s (s+1))) := by
    change (pairBits x.φ.encode (pairBits x.rV.bits (pairBits x.rE.bits (m+1).bits))).length ≤ _
    simp only [pairBits_length];exact plen_mono hφ (plen_mono hv (plen_mono he hk))
  have cap := (sealed_upper x.φ.encode).le.trans
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.add_le_add_right hφ 1))
  have vf : ((flags (signature x) (labelParts l).1).1).length ≤ 2^(s+1) := by
    simp only [flags,signature,List.length_map,List.length_range]; exact (min_le_left _ _).trans cap
  have ef : ((flags (signature x) (labelParts l).1).2).length ≤ 2^(s+1) := by
    simp only [flags,signature,List.length_map,List.length_range]; exact (min_le_left _ _).trans cap
  have op : (opE (labelParts l).2.2).length ≤ opBound (s+1) := by
    cases l with
    | inl p =>
      change 7 ≤ opBound (s+1)
      unfold opBound numBound plen;omega
    | inr t =>
      obtain ⟨o,rfl⟩ := hl;exact actual_bound o hm
  have db : (datumCodec.write (datum x m l)).length ≤ byteBudget s := by
    change (pairBits (globalCodec.write (global x m)) (pairBits [diagonal (labelParts l).1]
      (pairBits (flags (signature x) (labelParts l).1).1 (pairBits (flags (signature x) (labelParts l).1).2
        (pairBits [(labelParts l).2.1] (opE (labelParts l).2.2)))))).length ≤ _
    simp only [pairBits_length,List.length_singleton]
    exact plen_mono global_size (plen_mono le_rfl (plen_mono vf (plen_mono ef (plen_mono le_rfl op))))
  exact (sealed_upper _).le.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right db 1))

theorem table_hit (x : Input) (m : ℕ) (scope : IsFormulaIn x.φ x.rV x.rE) (l : Label) (hl : Allowed m l) :
    queryTable (dictBound (x.φ.length+m)) (datum x m l) = pieces (datum x m l) :=
  if_pos (lookup_bound x m scope l hl)

end MetricMSO.Compiler.Local

end CourcelleLookupBound

section CourcelleAssemblyCorrect

-- CourcelleAssemblyCorrect
namespace MetricMSO.Compiler.Local
open BinaryTreeAutomata BinaryTreeAutomata.Relational BinaryTreeAutomata.ChoiceBits
open Incidence Coordinates LayoutTape Compiled
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

def objectiveWeights (x : Input) : Weights x.I x.rV x.rE :=
  if x.task.weighted then x.w else ⟨fun _ _ => 0,fun _ _ => 0⟩
def price (x : Input) (a : Option (item x)) := a.elim 0 (itemWeight (objectiveWeights x))
def key (x : Input) (a : Option (item x)) := a.elim 0 itemKey

private theorem world_spec (x : Input) (scope : IsFormulaIn x.φ x.rV x.rE) :
    world x = ((x.rV,x.rE),positions x.rV x.rE x.I.n,
      weightCoords x.rV x.rE (x.I.n,adjBits x.I),inputWeights x) := by
  have a := freeSetArity_le_length scope
  simp only [world,min_eq_left (by omega : x.rV≤x.φ.length),min_eq_left (by omega : x.rE≤x.φ.length)]

private theorem charge_spec (x : Input) (scope : IsFormulaIn x.φ x.rV x.rE) (a : item x) :
    charge (world x).2 (wire a) = tailLeaf (price x (some a)) (key x (some a)) := by
  rw [world_spec x scope]
  simp only [charge,key_at,price,key,Option.elim_some]
  cases hw : x.task.weighted with
  | true => simp [inputWeights,objectiveWeights,hw,cost_at]
  | false => rcases a with ⟨i,a⟩|⟨i,b⟩ <;> simp [inputWeights,objectiveWeights,hw,weightAt,itemWeight]

private theorem field_order (x : Input) (p : Entity x.I) :
    ((List.range (if diagonal (entityPair x.I p) then x.rV else x.rE)).map
      (fun i => (diagonal (entityPair x.I p),i,entityPair x.I p))) =
      (fields x.I x.rV x.rE p).map wire := by
  have ran (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by apply List.ext_getElem <;> simp
  rw [diagonal_spec]
  cases p <;> simp only [vertexFlag,if_true,Bool.false_eq_true,if_false,fields,List.map_map,
    ←ran,List.map_map,Function.comp_def,wire]

private theorem node_bytes (tab : Rows) (l r : Term Leaf Rows) :
    encodeTerm (.node tab l r) = rowWire tab ++ (encodeTerm l ++ encodeTerm r) := by
  change true::(((_ ++ _) ++ encodeTerm l) ++ encodeTerm r) = (true::(_ ++ _)) ++ _
  simp [List.append_assoc]

private theorem leaf_bytes (a b : ℕ) (z : ℤ) (s : ℕ) :
    encodeTerm (.leaf ⟨a,b,z,s⟩) = leafHead a b ++ tailLeaf z s := by
  simp [encodeTerm,leafHead,tailLeaf,List.append_assoc]

private def emitTree (x : Input) (m : ℕ) (t : Term (Option (item x)) (Op (Entity x.I) (Join (m+1)))) :=
  encodeTerm (tabulate (main x m) (price x) (key x) t)

private theorem emitNode (x : Input) (m : ℕ) (o : Op (Entity x.I) (Join (m+1))) (l r) :
    emitTree x m (.node o l r) = rowWire ((main x m).transitionTable o) ++ (emitTree x m l ++ emitTree x m r) :=
  node_bytes .. 

private theorem emitLeaf (x : Input) (m : ℕ) (a : Option (item x)) :
    emitTree x m (.leaf a) = leafHead ((main x m).states.idxOf ((main x m).atLeaf (a,false)))
      ((main x m).states.idxOf ((main x m).atLeaf (a,true))) ++ tailLeaf (price x a) (key x a) :=
  leaf_bytes ..

private theorem digits_correct (x : Input) (m : ℕ) (p : Entity x.I) (fs : List Word)
    (r : Ready x m p (blankJoin m) fs) (scope : IsFormulaIn x.φ x.rV x.rE) (as : List (item x)) :
    as.flatMap (fun a => getPiece fs 2 ++ (getPiece fs 6 ++ charge (world x).2 (wire a))) ++
      getPiece fs 5 = emitTree x m (digits as) := by
  induction as with
  | nil => rw [List.flatMap_nil,List.nil_append,r.dummy];exact (emitLeaf x m none).symm
  | cons a as ih =>
    rw [digits,emitNode,emitLeaf,List.flatMap_cons,←ih,r.digit,r.coord a,charge_spec x scope a]
    simp only [List.append_assoc]

private theorem chunk_leaf (x : Input) (m : ℕ) (p : Entity x.I) (fs : List Word)
    (r : Ready x m p (blankJoin m) fs) (scope : IsFormulaIn x.φ x.rV x.rE) :
    chunk (world x) (.inl (entityPair x.I p),fs) =
      emitTree x m (expand (fields x.I x.rV x.rE) (.leaf p)) := by
  let choices := fun a : Coord => getPiece fs 2 ++ (getPiece fs 6 ++ charge (world x).2 a)
  have hw := world_spec x scope
  have arr (v : Bool) : (if v then (world x).1.1 else (world x).1.2) =
      (if v then x.rV else x.rE) := by rw [hw]
  have eq := congrArg (List.flatMap choices) (field_order x p)
  simp only [List.flatMap_map,Function.comp_def] at eq
  have dig : (fields x.I x.rV x.rE p).flatMap (fun a => choices (wire a)) ++ getPiece fs 5 =
      emitTree x m (digits (fields x.I x.rV x.rE p)) := digits_correct x m p fs r scope _
  have dummy : emitTree x m (.leaf none) = getPiece fs 5 := (emitLeaf x m none).trans r.dummy.symm
  change getPiece fs 3 ++
    (List.range (if diagonal (entityPair x.I p) then (world x).1.1 else (world x).1.2)).flatMap
      (fun i => choices (diagonal (entityPair x.I p),i,entityPair x.I p)) ++
    (getPiece fs 5 ++ getPiece fs 5) = _
  rw [arr,eq,expand,emitNode,r.emit,←dig,dummy]
  simp only [List.append_assoc]

private theorem tree_correct (x : Input) (m : ℕ) (t : Term (Entity x.I) (Join (m+1))) (hn : 0<x.I.n)
    (scope : IsFormulaIn x.φ x.rV x.rE) :
    (leafLabels (entityPair x.I) tableOf t).flatMap (fun l => chunk (world x) (l,pieces (datum x m l))) =
      emitTree x m (expand (fields x.I x.rV x.rE) t) := by
  induction t with
  | leaf p => simpa only [leafLabels,List.flatMap_singleton] using chunk_leaf x m p _ (leaf_ready x m p) scope
  | node o l r ih ij =>
    simp only [leafLabels,List.flatMap_cons,List.flatMap_append,expand,emitNode,ih,ij]
    exact congrArg (fun w => w ++ _) (join_ready x m hn o).join

theorem output_nonempty (x : Input) (m : ℕ) (t : Term (Entity x.I) (Join (m+1))) (hn : 0<x.I.n)
    (scope : IsFormulaIn x.φ x.rV x.rE) :
    output x m (leafLabels (entityPair x.I) tableOf t) (dictBound (x.φ.length+m)) =
      (fromLayout m x.I x.φ x.rV x.rE (objectiveWeights x) t).encode x.task := by
  let zero : Entity x.I := .inl ⟨0,hn⟩
  let ls := leafLabels (entityPair x.I) tableOf t
  have head : entityPair x.I zero=(0,0) := rfl
  have h := leaf_ready x m zero
  rw [head] at h
  have cells : ls.flatMap (fun l => chunk (world x) (l,queryTable (dictBound (x.φ.length+m)) (datum x m l))) =
      ls.flatMap (fun l => chunk (world x) (l,pieces (datum x m l))) := by
    apply List.flatMap_congr;intro l hl;rw [table_hit x m scope l (allowed_term _ t l hl)]
  have length : (world x).2.1.length=(outputPositions x.I x.rV x.rE).length := by
    rw [world_spec x scope];exact (positions_length ..).trans (outputPositions_length ..).symm
  unfold output
  dsimp only
  rw [if_neg (Nat.ne_of_gt hn),table_hit x m scope (.inl (0,0)) trivial,cells,tree_correct x m t hn scope,length]
  change _ ++ (getPiece _ 0 ++ _ ++ getPiece _ 1 ++ _) = _
  rw [h.states,h.final]
  simp only [fromLayout,explicitModel,Model.encode,emitTree,price,key,List.append_assoc] <;> rfl

theorem output_empty (x : Input) (m : ℕ) (ls : List Label) (hn : x.I.n=0) (scope : IsFormulaIn x.φ x.rV x.rE) :
    output x m ls (dictBound (x.φ.length+m)) = (emptyModel (emptyTruth x.φ x.rV x.rE)).encode x.task := by
  unfold output;dsimp only;rw [if_pos hn,table_hit x m scope (.inl (0,0)) trivial]
  change _ ++ getPiece _ 7=_
  rw [empty_piece,Syntax.Code.empty_body]

end
end MetricMSO.Compiler.Local

end CourcelleAssemblyCorrect

section CourcelleCompilerMachine

-- CourcelleCompilerMachine
namespace MetricMSO.Compiler.Local
open OAI.ExactQuantumFactoring.BitStackProgram BinaryTM2.Parameter
open PlantedSubgraphLD Lax689794.GraphWords
namespace FileLocalCourcelleCompilerMachinebits
abbrev bits := (id : Word → Word)
end FileLocalCourcelleCompilerMachinebits
open FileLocalCourcelleCompilerMachinebits (bits)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

private noncomputable def measured : Procedure layoutRecordE unaryCode (fun z => z.1.φ.length+z.2.1) := by
  let x := Procedure.first Input.code (prodCode unaryCode rowsE)
  let m := (Procedure.first unaryCode rowsE).comp (Procedure.second Input.code (prodCode unaryCode rowsE))
  let f := (Procedure.first bits (prodCode Nat.bits (prodCode Nat.bits (BinaryDelimitedList.encode intCode)))).comp (readLogic.comp x)
  let lift := (Procedure.identity bits).precompose unaryCode
  let both := Procedure.append.comp ((lift.comp (Procedure.length.comp f)).pair (lift.comp m))
  exact both.result (fun z => by
    change List.replicate z.1.φ.length true ++ List.replicate z.2.1 true = List.replicate (z.1.φ.length+z.2.1) true
    rw [List.replicate_add])

private def cap (k : ℕ) := k + paletteBound (k+1)
private theorem cap_pr : Primrec cap := by unfold cap paletteBound;fun_prop

private theorem scale (k : ℕ) {n : ℕ} (h : n≤k+1) : paletteBound n ≤ paletteBound (k+1) := by
  unfold paletteBound;gcongr <;> decide

private theorem tables {X : Type} (key : X → ℕ) (raw : X → Word) (n : X → ℕ)
    (h : ℕ → Word) (b cap : ℕ → ℕ) (ph : Primrec h) (pb : Primrec b) (pc : Computable cap)
    (hn : ∀ x, n x ≤ cap (key x)) (reads : Computes key raw (unaryCode ∘ n)) :
    Computes key raw (fun x => dictE (dictionary h (b (n x)))) := by
  let g := tablePadding h ∘ b
  have pg : Primrec g := (table_padding_primrec ph).comp pb
  have mid := @parameterRun X key n g cap pg pc hn
  have pad := @Computes.thenRun X key raw (unaryCode ∘ n) (unaryCode ∘ g ∘ n) reads mid
  let p := (readPadding h).precompose (b ∘ n)
  have cv := @ofProcedure X key _ _ _ _ p
  exact @Computes.thenRun X key raw (unaryCode ∘ g ∘ n) (fun x => dictE (dictionary h (b (n x)))) pad cv

private theorem tableE_eq (n : ℕ) : dictE (dictionary dictionaryRow n) = tableE n := rfl

attribute [local irreducible] dictionaryRow dictBound tableE output

/-- A uniform binary machine writes out the locally tabulated model, including
all public signed-weight and witness fields, with FPT time in the original raw input. -/
theorem model_wire_machine :
    ∃ D : Input → List ℕ, (∀ x,NiceDecomposition x.I.G (tw x.I.G) (D x)) ∧
      let m := fun x => paletteBound (Decomposition.maxBag x.I.n (D x))
      Computes parameter Input.code (fun x => output x (m x) (layoutRows x (D x) (m x)) (dictBound (x.φ.length+m x))) := by
  obtain ⟨D,hd,layout⟩ := prepare_layout
  let m := fun x : Input => paletteBound (Decomposition.maxBag x.I.n (D x))
  let s := fun x : Input => x.φ.length + m x
  let z := fun x : Input => (x,m x,layoutRows x (D x) (m x))
  have small (x : Input) : s x ≤ cap (parameter x) := by
    have h := (Decomposition.maxBag_spec (hd x)).2
    have t : tw x.I.G ≤ parameter x := Nat.le_add_left _ _
    exact Nat.add_le_add (Nat.le_add_right _ _) (scale _ (h.trans (Nat.succ_le_succ t)))
  let lcode := layoutRecordE ∘ z
  have firstRun : Computes parameter Input.code lcode := layout
  let mp := measured.precompose z
  have computesS : Computes parameter lcode (unaryCode ∘ s) := @ofProcedure Input parameter _ _ _ _ mp
  have measuredRun := @Computes.thenRun Input parameter Input.code lcode (unaryCode ∘ s) firstRun computesS
  let b := dictBound ∘ s
  let dcode := tableE ∘ b
  have rawDict := @tables Input parameter Input.code s dictionaryRow dictBound cap dictionaryRow_pr bound_pr
    cap_pr.to_comp small measuredRun
  have deq : (fun x : Input => dictE (dictionary dictionaryRow (dictBound (s x)))) = dcode := by
    funext x
    dsimp only [dcode,b,Function.comp_apply]
    exact tableE_eq _
  have dict := (congrArg (Computes parameter Input.code) deq).mp rawDict
  let args := fun x => (z x,b x)
  let acode := prodCode layoutRecordE tableE ∘ args
  have paired := @Computes.pair Input parameter Input.code lcode dcode firstRun dict
  have aeq : (fun x => pairBits (lcode x) (dcode x)) = acode := by
    funext x
    dsimp only [lcode,dcode,acode,args,prodCode,Function.comp_apply]
  have both := (congrArg (Computes parameter Input.code) aeq).mp paired
  let result := fun x => output x (m x) (layoutRows x (D x) (m x)) (b x)
  let last := finishP.precompose args
  have cv := @ofProcedure Input parameter _ _ _ _ last
  have oe : ((id : Word → Word) ∘ (fun z : (Input × ℕ × List LayoutTape.Label) × ℕ =>
      output z.1.1 z.1.2.1 z.1.2.2 z.2) ∘ args) = result := by
    funext x
    dsimp only [Function.comp_apply,id_eq,args,z,result]
  have converted := (congrArg (Computes parameter acode) oe).mp cv
  refine ⟨D,hd,?_⟩
  exact @Computes.thenRun Input parameter Input.code acode result both converted

end MetricMSO.Compiler.Local

end CourcelleCompilerMachine

section CourcelleCompleteCompiler

-- CourcelleCompleteCompiler
namespace MetricMSO.Compiled
open MetricMSO.Compiler MetricMSO.Compiler.Local BinaryTM2.Parameter
open Lax689794.GraphWords PlantedSubgraphLD
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

/-- Compile the six public CMSO₂ tasks from their raw graph, syntax and binary
weights. The same machine suffices for every task and computes its own decomposition. -/
theorem hasModelCompiler : HasModelCompiler := by
  obtain ⟨D,hd,comp⟩ := model_wire_machine
  obtain ⟨M,T,⟨f,hf,c,ub⟩,run⟩ := comp.bound
  refine ⟨f,hf,c,fun task => ⟨M,?_⟩⟩
  intro I rV rE φ w no scope
  let x : Input := ⟨task,I,rV,rE,φ,w⟩
  let v := Decomposition.maxBag I.n (D x)
  let m := paletteBound v
  let ls := layoutRows x (D x) m
  let b := Local.dictBound (φ.length+m)
  have target : ∃ p : Model, Presents p task I φ rV rE w ∧ Local.output x m ls b = p.encode task := by
    by_cases hz : I.n=0
    · exact ⟨emptyModel (emptyTruth φ rV rE),empty_model_presents task I hz φ rV rE w,
        Local.output_empty x m ls hz scope⟩
    · have nz : 0<I.n := Nat.pos_of_ne_zero hz
      letI : Nonempty (Incidence.Entity x.I) := ⟨.inl ⟨0,nz⟩⟩
      have measured := (Decomposition.maxBag_spec (hd x)).1
      obtain ⟨t,wire,nd,full,rel⟩ := layoutRows_correct x measured
      let p := fromLayout m I φ rV rE (objectiveWeights x) t
      have present := fromLayout_presents m I φ no rV rE (objectiveWeights x) t nd full rel task
      obtain ⟨bijection,keys,weights⟩ := present
      refine ⟨p,⟨bijection,keys,?_⟩,?_⟩
      · intro hw
        have same : objectiveWeights x=w := by change (if task.weighted then w else _)=w;rw [if_pos hw]
        exact same ▸ weights hw
      · change Local.output x m (layoutRows x (D x) m) b = _
        rw [wire]
        exact Local.output_nonempty x m t nz scope
  obtain ⟨p,present,wire⟩ := target
  have res := run x
  change HMBinPacking.OutputsWithin M x.code (Local.output x m ls b) (T (parameter x) x.code.length) ∧
    (Local.output x m ls b).length ≤ T (parameter x) x.code.length at res
  rw [wire] at res
  exact ⟨p,present,res.2.trans (ub _ _),weak_time res.1 (ub _ _)⟩

end
end MetricMSO.Compiled

end CourcelleCompleteCompiler

theorem solution : MetricMSO.Compiled.HasModelCompiler := MetricMSO.Compiled.hasModelCompiler
