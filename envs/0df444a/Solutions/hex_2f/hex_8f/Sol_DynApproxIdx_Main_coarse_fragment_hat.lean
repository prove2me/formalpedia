-- Prove2me | solution 1 for DynApproxIdx.Main.coarse_fragment_hat
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:25:23.011124+00:00
-- url     : https://prove2.me/submissions/f1aafeba-64df-416d-b74f-87c748320871

import Definitions.hex_c2.hex_6a.Def_DynApproxIdx_Main_FragmentHat
import Theorems.hex_60.hex_8b.Thm_DynApproxIdx_Main_context_insensitive_fragment_cover
import Theorems.hex_20.hex_61.Thm_DynApproxIdx_Main_shared_recompression_depth

open DynApproxIdx.Main

private abbrev W := List ParseSymbol
private def boundary (ok : ParseSymbol → ParseSymbol → Prop) (a b : W) :=
  ∀ x∈a.getLast?,∀ y∈b.head?,ok x y

private theorem shortened {ok : ParseSymbol → ParseSymbol → Prop} {x : ParseSymbol}
    {a b : W} (h : boundary ok (x::a) b) : boundary ok a b := by
  cases a with
  | nil => simp [boundary]
  | cons y ys => simpa [boundary] using h

private theorem rows_cons (x : ParseSymbol) (s : W) :
    ∃ n r, parseRuns (x::s)=(x,n+1)::r := by
  cases h : parseRuns s with
  | nil => exact ⟨0,[],by simp [parseRuns,h]⟩
  | cons p r =>
    obtain ⟨y,n⟩ := p
    by_cases eq : x=y
    · exact ⟨n,r,by simp [parseRuns,h,eq]⟩
    · exact ⟨0,(y,n)::r,by simp [parseRuns,h,eq]⟩

private theorem elem_rows (x : ParseSymbol) (s : W) {y n r}
    (eq : parseRuns s = (y,n)::r) :
    parseRuns (x::s) = if x=y then (x,n+1)::r else (x,1)::(y,n)::r := by
  rw [parseRuns,eq]

private theorem stable_rows (p s : W) (h : boundary (· ≠ ·) p s) :
    parseRuns (p++s)=parseRuns p ++ parseRuns s := by
  induction p with
  | nil => simp [parseRuns]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases s with
      | nil => rfl
      | cons y ys =>
        obtain ⟨n,r,eq⟩ := rows_cons y ys
        have hn : x≠y := h x (by simp) y (by simp)
        change parseRuns (x::y::ys) = (x,1)::parseRuns (y::ys)
        rw [elem_rows x _ eq,if_neg hn,eq]
    | cons y ys =>
      have recEq := ih (shortened h)
      obtain ⟨n,r,eq⟩ := rows_cons y ys
      rw [eq] at recEq
      rw [List.cons_append,elem_rows x _ recEq,elem_rows x _ eq]
      by_cases hn : x=y <;> simp [hn]

private theorem stable_run (p s : W) (h : boundary (· ≠ ·) p s) :
    runLevel (p++s)=runLevel p ++ runLevel s := by simp [runLevel,stable_rows p s h]

private theorem initial_spec (x : ParseSymbol) (s : W) :
    s=List.replicate (takeInitial x s).1 x ++ (takeInitial x s).2 ∧
    ∀ y∈(takeInitial x s).2.head?, x≠y := by
  induction s with
  | nil => simp [takeInitial]
  | cons y ys ih =>
    by_cases h : x=y
    · subst y
      simp only [takeInitial,if_true,List.replicate_succ,List.cons_append]
      exact ⟨congrArg (x::·) ih.1,ih.2⟩
    · simp [takeInitial,h]

private theorem rep_rows (x : ParseSymbol) (n : ℕ) :
    parseRuns (List.replicate (n+1) x)=[(x,n+1)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ (n := n+1),parseRuns,ih]
    simp

private theorem empty_half (s : W) : halfLevel ∅ s=s := by
  induction s using halfLevel.induct ∅ with
  | case1 => rfl
  | case2 _ => rfl
  | case3 _ _ _ hit _ => simp at hit
  | case4 x y xs _ ih => rw [halfLevel]; simp [ih]

private theorem pass_spelling (op : FragmentPass) (s : W) :
    fragmentSpelling (op.apply s)=fragmentSpelling s := by
  cases op with
  | runs =>
    have eq := (shared_recompression_depth [s] 0).1 ∅
    simpa [FragmentPass.apply,nextForest,empty_half] using eq
  | half L =>
    change fragmentSpelling (halfLevel L s)=_
    induction s using halfLevel.induct L with
    | case1 => rfl
    | case2 _ => rfl
    | case3 x y xs hit ih =>
      rw [halfLevel,if_pos hit]
      simpa [fragmentSpelling,ParseSymbol.spell,List.append_assoc] using congrArg (fun t => x.spell++(y.spell++t)) ih
    | case4 x y xs miss ih =>
      rw [halfLevel,if_neg miss]
      exact congrArg (x.spell++·) ih


private abbrev vol (s : W) := (fragmentSpelling s).length

@[local simp] private theorem vn : vol []=0 := rfl
@[local simp] private theorem vc (x : ParseSymbol) (s : W) : vol (x::s)=x.spell.length+vol s := by simp [vol,fragmentSpelling]
@[local simp] private theorem va (a b : W) : vol (a++b)=vol a+vol b := by simp [vol,fragmentSpelling]
@[local simp] private theorem vr (x : ParseSymbol) (n : ℕ) : vol (List.replicate n x)=n*x.spell.length := by
  simp [vol,fragmentSpelling]
@[local simp] private theorem vp (x : ParseSymbol) (n : ℕ) : (ParseSymbol.power x n).spell.length=n*x.spell.length := by
  simp [ParseSymbol.spell]
@[local simp] private theorem vpair (x y : ParseSymbol) : (ParseSymbol.pair x y).spell.length=x.spell.length+y.spell.length := by simp [ParseSymbol.spell]
@[local simp] private theorem vrun (s : W) : vol (runLevel s)=vol s := congrArg List.length (pass_spelling .runs s)

private def InCell (s : W) (lo hi : ℕ) : Prop :=
  ∃ (p : W) (x : ParseSymbol) (q : W), s=p++x::q ∧ vol p ≤ lo ∧ hi ≤ vol p+x.spell.length

private theorem run_cell (a b : W) (x : ParseSymbol) (n : ℕ) :
    InCell (runLevel (a++List.replicate (n+1) x++b)) (vol a) (vol a+vol (List.replicate (n+1) x)) := by
  cases qa : takeInitial x a.reverse with
  | mk i pre =>
    cases qb : takeInitial x b with
    | mk j post =>
      have ha := initial_spec x a.reverse
      have hb := initial_spec x b
      rw [qa] at ha
      rw [qb] at hb
      have ae : a=pre.reverse++List.replicate i x := by simpa using congrArg List.reverse ha.1
      have be : b=List.replicate j x++post := hb.1
      let z := i+(n+1)+j
      have zp : 0 < z := by dsimp [z]; omega
      obtain ⟨k,ke⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt zp)
      have raw : a++List.replicate (n+1) x++b=pre.reverse++List.replicate z x++post := by
        have rel : a++List.replicate (n+1) x++b =
            pre.reverse++(List.replicate i x++List.replicate (n+1) x++List.replicate j x)++post := by
          rw [ae,be,List.append_assoc]; simp only [List.append_assoc]
        simpa [z] using rel
      have ls : boundary (· ≠ ·) pre.reverse (List.replicate z x++post) := by
        intro u hu v hv
        have hv' : x=v := by simpa [ke,List.replicate_succ] using hv
        exact hv' ▸ (ha.2 u (by simpa using hu)).symm
      have rs : boundary (· ≠ ·) (List.replicate z x) post := by
        intro u hu v hv
        have hu' : x=u := by simpa [ke,List.getLast?_replicate] using hu
        exact hu' ▸ hb.2 v hv
      have packed : runLevel (List.replicate z x)=[.power x z] := by simp [ke,runLevel,rep_rows]
      refine ⟨runLevel pre.reverse,.power x z,runLevel post,?_,?_,?_⟩
      · rw [raw,List.append_assoc,stable_run _ _ ls,stable_run _ _ rs,packed]
        rfl
      · simp only [ae,va,vr,vrun]; omega
      · simp only [ae,z,va,vr,vrun,vp,Nat.add_mul]; omega

private theorem push_cell (x : ParseSymbol) {s : W} {lo hi : ℕ} (h : InCell s lo hi) :
    InCell (x::s) (x.spell.length+lo) (x.spell.length+hi) := by
  obtain ⟨p,y,q,eq,low,high⟩ := h
  refine ⟨x::p,y,q,by simp [eq],by simp only [vc]; omega,by simp only [vc]; omega⟩

private theorem half_first (L : Finset ParseSymbol) (x : ParseSymbol) (b : W) :
    InCell (halfLevel L (x::b)) 0 x.spell.length := by
  cases b with
  | nil => exact ⟨[],x,[],rfl,le_rfl,by simp⟩
  | cons y ys =>
    by_cases hit : x∈L ∧ y∉L
    · exact ⟨[],.pair x y,halfLevel L ys,by rw [halfLevel,if_pos hit];rfl,le_rfl,by simp⟩
    · exact ⟨[],x,halfLevel L (y::ys),by rw [halfLevel,if_neg hit];rfl,le_rfl,by simp⟩

private theorem half_cell (L : Finset ParseSymbol) (a b : W) (x : ParseSymbol) :
    InCell (halfLevel L (a++x::b)) (vol a) (vol a+x.spell.length) := by
  induction a using halfLevel.induct L with
  | case1 => simpa using half_first L x b
  | case2 y =>
    by_cases hit : y∈L ∧ x∉L
    · refine ⟨[],.pair y x,halfLevel L b,?_,by simp,by simp⟩
      change halfLevel L (y::x::b)=_
      rw [halfLevel,if_pos hit]
      rfl
    · change InCell (halfLevel L (y::x::b)) _ _
      rw [halfLevel,if_neg hit]
      simpa using push_cell y (half_first L x b)
  | case3 y z ys hit ih =>
    rw [List.cons_append,List.cons_append,halfLevel,if_pos hit]
    simpa [Nat.add_assoc] using push_cell (.pair y z) ih
  | case4 y z ys miss ih =>
    rw [List.cons_append,List.cons_append,halfLevel,if_neg miss]
    simpa [Nat.add_assoc] using push_cell y ih

private theorem rising (op : FragmentPass) {s : W} {lo hi : ℕ} (h : InCell s lo hi) :
    InCell (op.apply s) lo hi := by
  obtain ⟨a,x,b,rfl,start,finish⟩ := h
  have raw : InCell (op.apply (a++x::b)) (vol a) (vol a+x.spell.length) := by
    cases op with
    | runs => simpa [FragmentPass.apply,List.replicate_succ] using run_cell a b x 0
    | half L => exact half_cell L a b x
  obtain ⟨p,y,q,eq,sa,sz⟩ := raw
  exact ⟨p,y,q,eq,sa.trans start,finish.trans sz⟩

private theorem clip_unit (L : Finset ParseSymbol) (rev : Bool) (s : W)
    (r : FragmentRow) (h : r∈(clipFragmentEnd (.half L) rev s).1) : r.2=1 := by
  cases s with
  | nil => simp [clipFragmentEnd] at h
  | cons x xs =>
    cases rev <;> by_cases q : x∈L <;> simp [clipFragmentEnd,q] at h
    all_goals subst r; rfl

private theorem edge_birth (lv : ℕ) {r : Option FragmentRow} {p : FragmentPiece}
    (h : p∈edgePiece lv r) : p.level=lv ∧ ∃ x∈r, p.arity=x.2 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  exact ⟨rfl,x,by simpa using hx,rfl⟩

private theorem births (lv : ℕ) (s : W) (ops : List FragmentPass) (p : FragmentPiece)
    (h : p∈fragmentCover lv s ops) : lv ≤ p.level ∧
    (1 < p.arity → ops[p.level-lv]?=some .runs) := by
  induction ops generalizing lv s with
  | nil =>
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    simp
  | cons op ops ih =>
    let z := fragmentCut op s
    have allowed (row : FragmentRow) (mem : row∈z.left ∨ row∈z.right) (big : 1 < row.2) : op=.runs := by
      cases op with
      | runs => rfl
      | half L =>
        have unit : row.2=1 := by
          rcases mem with l | r
          · exact clip_unit L false s _ l
          · exact clip_unit L true (clipFragmentEnd (.half L) false s).2.reverse _ r
        omega
    change p∈edgePiece lv z.left++fragmentCover (lv+1) (op.apply z.middle) ops++edgePiece lv z.right at h
    simp only [List.mem_append] at h
    rcases h with (left | middle) | right
    · obtain ⟨eq,row,mem,val⟩ := edge_birth lv left
      exact ⟨by omega,fun big => by simp [eq,allowed row (Or.inl mem) (by omega)]⟩
    · obtain ⟨start,cond⟩ := ih _ _ middle
      refine ⟨by omega,fun big => ?_⟩
      have index : p.level-lv = (p.level-(lv+1))+1 := by omega
      rw [index,List.getElem?_cons_succ]
      exact cond big
    · obtain ⟨eq,row,mem,val⟩ := edge_birth lv right
      exact ⟨by omega,fun big => by simp [eq,allowed row (Or.inr mem) (by omega)]⟩

private theorem path_at (layer : ℕ → W) (lv : ℕ) (ops : List FragmentPass)
    (path : CompressionPath layer lv ops) (k : ℕ) (op : FragmentPass)
    (eq : ops[k]?=some op) : layer (lv+k+1)=op.apply (layer (lv+k)) := by
  induction ops generalizing lv k with
  | nil => simp at eq
  | cons f fs ih =>
    cases k with
    | zero =>
      have e : f=op := by simpa using eq
      simpa [←e] using path.1
    | succ k =>
      have r := ih (lv+1) path.2 k (by simpa using eq)
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using r

private theorem advance (layer : ℕ → W) (lv : ℕ) (ops : List FragmentPass)
    (path : CompressionPath layer lv ops) {i lo hi : ℕ} (min : lv ≤ i)
    (initial : InCell (layer i) lo hi) (d : ℕ) (within : i+d ≤ lv+ops.length) :
    InCell (layer (i+d)) lo hi := by
  induction d with
  | zero => exact initial
  | succ d ih =>
    let k := i+d-lv
    have hk : k < ops.length := by dsimp [k]; omega
    have stage := path_at layer lv ops path k ops[k] (List.getElem?_eq_getElem hk)
    have ix : lv+k=i+d := by dsimp [k]; omega
    rw [ix] at stage
    rw [show i+(d+1)=i+d+1 by omega,stage]
    exact rising _ (ih (by omega))

private theorem owner_at (p b : W) (x : ParseSymbol) (t : ℕ) (low : vol p ≤ t)
    (high : t < vol p+x.spell.length) : fragmentOwner (p++x::b) t=p.length := by
  induction p generalizing t with
  | nil => simpa [fragmentOwner] using high
  | cons y ys ih =>
    simp only [vc] at low high
    rw [List.cons_append,fragmentOwner,if_neg (by omega)]
    rw [ih _ (by omega) (by omega)]
    simp [Nat.add_comm]

private theorem one_hat {s : W} {lo n : ℕ} (h : InCell s lo (lo+n)) :
    (fragmentHat s lo n).card ≤ 1 := by
  obtain ⟨p,x,q,rfl,start,finish⟩ := h
  have sub : fragmentHat (p++x::q) lo n ⊆ {p.length} := by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
    have lt := Finset.mem_range.mp ht
    simpa using owner_at p q x (lo+t) (by omega) (by omega)
  simpa using Finset.card_le_card sub

private theorem hat_concat (s : W) (lo u v : ℕ) :
    (fragmentHat s lo (u+v)).card ≤ (fragmentHat s lo u).card+(fragmentHat s (lo+u) v).card := by
  apply le_trans (Finset.card_le_card (t := fragmentHat s lo u ∪ fragmentHat s (lo+u) v) ?_)
    (Finset.card_union_le _ _)
  intro w hw
  obtain ⟨t,mt,rfl⟩ := Finset.mem_image.mp hw
  have ht := Finset.mem_range.mp mt
  by_cases first : t < u
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr first,rfl⟩))
  · apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨t-u,Finset.mem_range.mpr (by omega),congrArg (fragmentOwner s) (by omega)⟩

private theorem piece_moves (layer : ℕ → W) (lv j : ℕ) (ops : List FragmentPass)
    (path : CompressionPath layer lv ops) (within : j ≤ lv+ops.length)
    (p : FragmentPiece) (off : ℕ) (whereAt : PieceLocated layer off p)
    (min : lv ≤ p.level) (above : p.level < j)
    (bigRun : 1 < p.arity → ops[p.level-lv]?=some .runs) :
    InCell (layer j) off (off+vol p.tokens) := by
  obtain ⟨pos,a,b,base,tag⟩ := whereAt
  change vol a=off at tag
  by_cases single : p.arity=1
  · have one : p.tokens=[p.symbol] := by simp [FragmentPiece.tokens,single]
    have first : InCell (layer p.level) off (off+vol p.tokens) :=
      ⟨a,p.symbol,b,by simpa [one,List.append_assoc] using base,by omega,by simp only [one,←tag,vc,vn,Nat.add_zero,le_refl]⟩
    have moved := advance layer lv ops path min first (j-p.level) (by omega)
    rwa [show p.level+(j-p.level)=j by omega] at moved
  · have big : 1 < p.arity := by omega
    have first := path_at layer lv ops path (p.level-lv) .runs (bigRun big)
    rw [show lv+(p.level-lv)=p.level by omega] at first
    obtain ⟨n,ne⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    have nt : p.tokens=List.replicate (n+1) p.symbol := by simp [FragmentPiece.tokens,ne]
    have nxt : InCell (layer (p.level+1)) off (off+vol p.tokens) := by
      rw [first,base,nt,←tag]
      exact run_cell a b p.symbol n
    have moved := advance layer lv ops path (by omega) nxt (j-(p.level+1)) (by omega)
    rwa [show p.level+1+(j-(p.level+1))=j by omega] at moved

private theorem tiling_hat (layer : ℕ → W) (j : ℕ) (pieces : List FragmentPiece) (off : ℕ)
    (h : CoverLocated layer off pieces)
    (one : ∀ p∈pieces, ∀ atPos, PieceLocated layer atPos p →
      InCell (layer j) atPos (atPos+vol p.tokens)) :
    (fragmentHat (layer j) off (coverSpelling pieces).length).card ≤ pieces.length := by
  induction pieces generalizing off with
  | nil => simp [fragmentHat,coverSpelling]
  | cons p ps ih =>
    have self := one_hat (one p (by simp) _ h.1)
    have tail := ih (off+vol p.tokens) h.2 (fun z hz => one z (by simp [hz]))
    have cut := hat_concat (layer j) off (vol p.tokens) (coverSpelling ps).length
    change (fragmentHat (layer j) off ((fragmentSpelling p.tokens)++coverSpelling ps).length).card ≤ _
    rw [List.length_append]
    simp only [List.length_cons]
    exact cut.trans (by omega)

theorem solution (s a b : List ParseSymbol) (ops : List FragmentPass)
    (layer : ℕ → List ParseSymbol) (level j : ℕ)
    (path : CompressionPath layer level ops) (base : layer level=a++s++b)
    (within : j ≤ level+ops.length)
    (above : ∀ p∈fragmentCover level s ops, p.level < j) :
    (fragmentHat (layer j) (fragmentSpelling a).length (fragmentSpelling s).length).card ≤
        (fragmentCover level s ops).length ∧
    (fragmentHat (layer j) (fragmentSpelling a).length (fragmentSpelling s).length).card ≤
        2*ops.length+(layer (level+ops.length)).length := by
  obtain ⟨words,proof⟩ := context_insensitive_fragment_cover level s ops
  obtain ⟨located,bounded⟩ := proof layer a b path base
  have hat := tiling_hat layer j _ _ located (fun p hp off loc => by
    obtain ⟨min,runs⟩ := births level s ops p hp
    exact piece_moves layer level j ops path within p off loc min (above p hp) runs)
  rw [words] at hat
  exact ⟨hat,hat.trans bounded⟩
