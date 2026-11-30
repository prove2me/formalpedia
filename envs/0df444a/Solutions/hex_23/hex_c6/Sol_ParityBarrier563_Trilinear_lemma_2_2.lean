-- Prove2me | solution 1 for ParityBarrier563.Trilinear.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:03:25.551824+00:00
-- url     : https://prove2.me/submissions/2cf7bca0-eeac-4cc5-bd0a-a6c4102556b2

import Mathlib
import Definitions.hex_06.hex_13.Def_ParityBarrier563_Trilinear_Circuit
import Definitions.hex_9e.hex_63.Def_ParityBarrier563_Trilinear_CNF
import Definitions.hex_e7.hex_21.Def_ParityBarrier563_Trilinear_Restriction
import Definitions.hex_d9.hex_3b.Def_ParityBarrier563_Trilinear_DepthReductionWitness
import Definitions.hex_bd.hex_5d.Def_MantriCVQ_ACCircuit
import Definitions.hex_e7.hex_6e.Def_HypercliqueAC0_FixedDepth_Switching
import Theorems.hex_6f.hex_5d.Thm_HypercliqueAC0_FixedDepth_circuit_collapse

set_option autoImplicit false


namespace ParityBarrier563.Trilinear.L22Aux
open ParityBarrier563.Trilinear

variable {V : Type}

theorem gvUpTo_stable (C : Circuit V) (x : V → Bool) :
    ∀ (m' m : ℕ) (h : m ≤ m') (h' : m' ≤ C.size) (j : Fin m),
      C.gateValsUpTo x m (h.trans h') j = C.gateValsUpTo x m' h' (Fin.castLE h j) := by
  intro m'
  induction m' with
  | zero => intro m h h' j; exact absurd j.isLt (by omega)
  | succ m' ih =>
    intro m h h' j
    rcases Nat.lt_or_ge m (m' + 1) with hm | hm
    · have hc : Fin.castLE h j = Fin.castSucc (Fin.castLE (by omega) j) := Fin.ext rfl
      rw [hc]
      simp only [Circuit.gateValsUpTo, Fin.lastCases_castSucc]
      exact ih m (by omega) (by omega) j
    · have : m = m' + 1 := by omega
      subst this
      rfl

theorem gdUpTo_stable (C : Circuit V) :
    ∀ (m' m : ℕ) (h : m ≤ m') (h' : m' ≤ C.size) (j : Fin m),
      C.gateDepthsUpTo m (h.trans h') j = C.gateDepthsUpTo m' h' (Fin.castLE h j) := by
  intro m'
  induction m' with
  | zero => intro m h h' j; exact absurd j.isLt (by omega)
  | succ m' ih =>
    intro m h h' j
    rcases Nat.lt_or_ge m (m' + 1) with hm | hm
    · have hc : Fin.castLE h j = Fin.castSucc (Fin.castLE (by omega) j) := Fin.ext rfl
      rw [hc]
      simp only [Circuit.gateDepthsUpTo, Fin.lastCases_castSucc]
      exact ih m (by omega) (by omega) j
    · have : m = m' + 1 := by omega
      subst this
      rfl

def gv (C : Circuit V) (i : Fin C.size) (x : V → Bool) : Bool :=
  C.gateValsUpTo x C.size le_rfl i

def gd (C : Circuit V) (i : Fin C.size) : ℕ := C.gateDepthsUpTo C.size le_rfl i

def nodeFn (C : Circuit V) {i : ℕ} (hi : i ≤ C.size) (nd : Node V i) (x : V → Bool) : Bool :=
  Node.eval x (fun j : Fin i => gv C (Fin.castLE hi j) x) nd

def nodeDepth (C : Circuit V) {i : ℕ} (hi : i ≤ C.size) (nd : Node V i) : ℕ :=
  Node.depth (fun j : Fin i => gd C (Fin.castLE hi j)) nd

theorem gateValsUpTo_eq (C : Circuit V) (x : V → Bool) (m : ℕ) (h : m ≤ C.size) (j : Fin m) :
    C.gateValsUpTo x m h j = gv C (Fin.castLE h j) x :=
  gvUpTo_stable C x C.size m h le_rfl j

theorem gateDepthsUpTo_eq (C : Circuit V) (m : ℕ) (h : m ≤ C.size) (j : Fin m) :
    C.gateDepthsUpTo m h j = gd C (Fin.castLE h j) :=
  gdUpTo_stable C C.size m h le_rfl j

theorem gv_rec (C : Circuit V) (i : Fin C.size) (x : V → Bool) :
    gv C i x = Circuit.applyGate (C.kind i) ((C.inputs i).map (nodeFn C (Nat.le_of_lt i.isLt) · x)) := by
  have h1 : gv C i x = C.gateValsUpTo x (i.val + 1) i.isLt (Fin.last i.val) := by
    rw [gateValsUpTo_eq]; rfl
  rw [h1]
  simp only [Circuit.gateValsUpTo, Fin.lastCases_last]
  have : (fun nd => Node.eval x (C.gateValsUpTo x i.val (Nat.le_of_lt i.isLt)) nd) =
      (fun nd => nodeFn C (Nat.le_of_lt i.isLt) nd x) := by
    funext nd
    unfold nodeFn
    congr 1
    funext j
    rw [gateValsUpTo_eq]
  exact congrArg (fun f => Circuit.applyGate (C.kind i) ((C.inputs i).map f)) this

theorem gd_rec (C : Circuit V) (i : Fin C.size) :
    gd C i = 1 + ((C.inputs i).map (nodeDepth C (Nat.le_of_lt i.isLt))).foldr max 0 := by
  have h1 : gd C i = C.gateDepthsUpTo (i.val + 1) i.isLt (Fin.last i.val) := by
    rw [gateDepthsUpTo_eq]; rfl
  rw [h1]
  simp only [Circuit.gateDepthsUpTo, Fin.lastCases_last]
  have : (fun nd => Node.depth (C.gateDepthsUpTo i.val (Nat.le_of_lt i.isLt)) nd) =
      (fun nd => nodeDepth C (Nat.le_of_lt i.isLt) nd) := by
    funext nd
    unfold nodeDepth
    congr 1
    funext j
    rw [gateDepthsUpTo_eq]
  exact congrArg (fun f => 1 + ((C.inputs i).map f).foldr max 0) this

theorem eval_eq (C : Circuit V) (x : V → Bool) : C.eval x = nodeFn C le_rfl C.output x := by
  unfold Circuit.eval nodeFn
  congr 1

theorem depth_eq (C : Circuit V) : C.depth = nodeDepth C le_rfl C.output := by
  unfold Circuit.depth nodeDepth
  congr 1


def toSrc {g : ℕ} : Node V g → MantriCVQ.Src V
  | .lit v pos => .lit v pos
  | .const c => .const c
  | .gate j => .gate j.val

def toGate (C : Circuit V) (i : Fin C.size) : MantriCVQ.ACGate V :=
  ⟨decide (C.kind i = GateKind.and), (C.inputs i).map toSrc⟩

def gatesList (C : Circuit V) (m : ℕ) (h : m ≤ C.size) : List (MantriCVQ.ACGate V) :=
  List.ofFn (fun j : Fin m => toGate C (Fin.castLE h j))

theorem gatesList_length (C : Circuit V) (m : ℕ) (h : m ≤ C.size) :
    (gatesList C m h).length = m := by simp [gatesList]

theorem src_eval {m : ℕ} (x : V → Bool) (vals : Fin m → Bool) (nd : Node V m) :
    MantriCVQ.Src.eval x (List.ofFn vals) (toSrc nd) = Node.eval x vals nd := by
  cases nd with
  | lit v pos => cases pos <;> cases h : x v <;> simp [toSrc, MantriCVQ.Src.eval, Node.eval, h]
  | const c => rfl
  | gate j => simp [toSrc, MantriCVQ.Src.eval, Node.eval, List.getD_eq_getElem?_getD]

theorem src_depth {m : ℕ} (ds : Fin m → ℕ) (nd : Node V m) :
    MantriCVQ.Src.depth (List.ofFn ds) (toSrc nd) = Node.depth ds nd := by
  cases nd with
  | lit v pos => rfl
  | const c => rfl
  | gate j => simp [toSrc, MantriCVQ.Src.depth, Node.depth, List.getD_eq_getElem?_getD]

theorem foldl_vals (C : Circuit V) (x : V → Bool) :
    ∀ (m : ℕ) (h : m ≤ C.size),
    (gatesList C m h).foldl (fun vals g => vals ++
      [if g.isAnd then g.inputs.all (MantriCVQ.Src.eval x vals)
        else g.inputs.any (MantriCVQ.Src.eval x vals)]) [] = List.ofFn (C.gateValsUpTo x m h) := by
  intro m
  induction m with
  | zero => intro h; simp [gatesList]
  | succ m ih =>
    intro h
    have hl : gatesList C (m + 1) h = gatesList C m (by omega) ++ [toGate C ⟨m, h⟩] := by
      simp only [gatesList]
      rw [List.ofFn_succ_last]
      rfl
    rw [hl, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [List.ofFn_succ_last]
    simp only [Circuit.gateValsUpTo, Fin.lastCases_castSucc, Fin.lastCases_last]
    congr 2
    cases hk : C.kind ⟨m, h⟩ <;>
      simp [toGate, hk, Circuit.applyGate, List.all_map, List.any_map, Function.comp_def, src_eval]

theorem foldl_depths (C : Circuit V) :
    ∀ (m : ℕ) (h : m ≤ C.size),
    (gatesList C m h).foldl (fun ds g => ds ++
      [1 + (g.inputs.map (MantriCVQ.Src.depth ds)).foldr max 0]) [] =
      List.ofFn (C.gateDepthsUpTo m h) := by
  intro m
  induction m with
  | zero => intro h; simp [gatesList]
  | succ m ih =>
    intro h
    have hl : gatesList C (m + 1) h = gatesList C m (by omega) ++ [toGate C ⟨m, h⟩] := by
      simp only [gatesList]
      rw [List.ofFn_succ_last]
      rfl
    rw [hl, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [List.ofFn_succ_last]
    simp only [Circuit.gateDepthsUpTo, Fin.lastCases_castSucc, Fin.lastCases_last]
    congr 3
    simp only [toGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro nd _
    simp [src_depth _ nd]

def acOf (C : Circuit V) (i : Fin C.size) : MantriCVQ.ACCircuit V where
  gates := gatesList C C.size le_rfl
  output := .gate i.val
  wf := by
    intro k hk s hs j hsj
    simp only [gatesList, List.getElem_ofFn, toGate] at hs
    obtain ⟨nd, _, rfl⟩ := List.mem_map.1 hs
    cases nd with
    | lit v pos => simp [toSrc] at hsj
    | const c => simp [toSrc] at hsj
    | gate j' =>
      simp only [toSrc, MantriCVQ.Src.gate.injEq] at hsj
      subst hsj
      exact j'.isLt
  wf_output := by
    intro j hj
    simp only [MantriCVQ.Src.gate.injEq] at hj
    rw [gatesList_length]; omega

theorem acOf_length (C : Circuit V) (i : Fin C.size) : (acOf C i).gates.length = C.size :=
  gatesList_length C C.size le_rfl

theorem acOf_eval (C : Circuit V) (i : Fin C.size) (x : V → Bool) :
    (acOf C i).eval x = gv C i x := by
  unfold MantriCVQ.ACCircuit.eval
  simp only [acOf]
  rw [foldl_vals C x C.size le_rfl]
  simp [MantriCVQ.Src.eval, List.getD_eq_getElem?_getD, gv]

theorem acOf_depth (C : Circuit V) (i : Fin C.size) : (acOf C i).depth = gd C i := by
  unfold MantriCVQ.ACCircuit.depth
  simp only [acOf]
  rw [foldl_depths C C.size le_rfl]
  simp [MantriCVQ.Src.depth, List.getD_eq_getElem?_getD, gd]

end ParityBarrier563.Trilinear.L22Aux


namespace ParityBarrier563.Trilinear.L22Aux
open ParityBarrier563.Trilinear
open HypercliqueAC0.FixedDepth

theorem dt_mono {X : Type} {t : ℕ} {f : (X → Bool) → Bool} (h : DTDepthLE t f) :
    ∀ {t'}, t ≤ t' → DTDepthLE t' f := by
  induction h with
  | const t b => intro t' _; exact DTDepthLE.const t' b
  | query t i f h0 h1 ih0 ih1 =>
    intro t' ht'
    obtain ⟨t'', rfl⟩ : ∃ t'', t' = t'' + 1 := ⟨t' - 1, by omega⟩
    exact DTDepthLE.query t'' i f (ih0 (by omega)) (ih1 (by omega))

theorem dt_const {X : Type} {t : ℕ} {f : (X → Bool) → Bool} (b : Bool) (h : ∀ x, f x = b) :
    DTDepthLE t f := by
  have : f = fun _ => b := funext h
  rw [this]; exact DTDepthLE.const t b

def ext {V : Type} (ρ : Restriction V) (z : Live ρ → Bool) : V → Bool :=
  fun v => if h : ρ v = none then z ⟨v, h⟩ else false

section ClassicalSub
attribute [local instance] Classical.propDecidable Classical.decEq

theorem upd_self' {α β : Type} [DecidableEq α] (g : α → β) (i : α) (c : β) (h : g i = c) :
    Function.update g i c = g := by subst h; exact Function.update_eq_self _ _

def GoodSub {X W : Type} (e : (W → Bool) → (X → Bool)) : Prop :=
  ∀ i : X, (∃ c : Bool, ∀ z, e z i = c) ∨
    (∃ j : W, (∀ z, e z i = z j) ∧ ∀ z b, e (Function.update z j b) = Function.update (e z) i b)

theorem dt_sub {X W : Type} (e : (W → Bool) → (X → Bool))
    (he : GoodSub e) {t : ℕ} {f : (X → Bool) → Bool} (h : DTDepthLE t f) :
    DTDepthLE t (fun z => f (e z)) := by
  induction h with
  | const t b => exact DTDepthLE.const t b
  | query t i f h0 h1 ih0 ih1 =>
    rcases he i with ⟨c, hc⟩ | ⟨j, hj1, hj2⟩
    · have hf : ∀ z, f (e z) = f (Function.update (e z) i c) := by
        intro z
        rw [upd_self' (e z) i c (hc z)]
      cases c
      · have h := dt_mono ih0 (Nat.le_succ t)
        simp only [← hf] at h
        exact h
      · have h := dt_mono ih1 (Nat.le_succ t)
        simp only [← hf] at h
        exact h
    · refine DTDepthLE.query t j _ ?_ ?_
      · simp only [hj2]; exact ih0
      · simp only [hj2]; exact ih1

theorem ext_good {V : Type} (ρ : Restriction V) : GoodSub (ext ρ) := by
  intro i
  unfold ext
  by_cases hi : ρ i = none
  · right
    refine ⟨⟨i, hi⟩, fun z => by simp [hi], ?_⟩
    intro z b
    funext v
    by_cases hv : v = i
    · subst hv; simp [hi]
    · have hne : ∀ h : ρ v = none, (⟨v, h⟩ : Live ρ) ≠ ⟨i, hi⟩ := by
        intro h hh; exact hv (congrArg Subtype.val hh)
      simp only [Function.update_of_ne hv]
      split_ifs with h
      · unfold Function.update; rw [dif_neg (hne h)]
      · rfl
  · left
    exact ⟨false, fun z => by simp [hi]⟩

end ClassicalSub

theorem fill_of_none {V : Type} (ρ : Restriction V) (z : Live ρ → Bool) (v : V) (h : ρ v = none) :
    fill ρ z v = z ⟨v, h⟩ := by
  unfold fill
  split
  · rfl
  · next c hc => rw [h] at hc; cases hc

theorem fill_of_some {V : Type} (ρ : Restriction V) (z : Live ρ → Bool) (v : V) (c : Bool)
    (h : ρ v = some c) : fill ρ z v = c := by
  unfold fill
  split
  · next hc => rw [h] at hc; cases hc
  · next c' hc => rw [h] at hc; cases hc; rfl

theorem restrictFn_ext {V : Type} (ρ : Restriction V) (f : (V → Bool) → Bool) (z : Live ρ → Bool) :
    restrictFn ρ f (ext ρ z) = restrict ρ f z := by
  unfold restrictFn restrict
  congr 1
  funext v
  cases h : ρ v with
  | none => rw [fill_of_none ρ z v h]; simp [ext, h]
  | some c => rw [fill_of_some ρ z v c h]; simp [h]

theorem dt_restrict {V : Type} (ρ : Restriction V) {t : ℕ}
    {f : (V → Bool) → Bool} (h : DTDepthLE t (restrictFn ρ f)) :
    DTDepthLE t (restrict ρ f) := by
  have := dt_sub (ext ρ) (ext_good ρ) h
  simpa only [restrictFn_ext] using this

theorem dt_coord {X : Type} (v : X) (g : Bool → Bool) : DTDepthLE 1 (fun x => g (x v)) := by
  refine DTDepthLE.query 0 v _ ?_ ?_
  · exact dt_const (g false) (fun x => by simp)
  · exact dt_const (g true) (fun x => by simp)

theorem dt_restrictFn_coord {V : Type} (ρ : Restriction V) (v : V) (g : Bool → Bool) {t : ℕ}
    (ht : 1 ≤ t) : DTDepthLE t (restrictFn ρ (fun x => g (x v))) := by
  have e : restrictFn ρ (fun x => g (x v)) = fun x => g ((ρ v).getD (x v)) := rfl
  rw [e]
  cases h : ρ v with
  | none => exact dt_mono (dt_coord v g) ht
  | some c => exact dt_const (g c) (fun x => by simp)


theorem width_insert {W : Type} [DecidableEq W] (l : Literal W) (π : LitSet W) :
    width (insert l π) ≤ width π + 1 := by
  unfold width
  rw [Finset.image_insert]
  exact Finset.card_insert_le _ _

theorem dt_dnf {W : Type} [DecidableEq W] {t : ℕ} {f : (W → Bool) → Bool} (h : DTDepthLE t f) :
    ∃ D : Finset (LitSet W), D.card ≤ 2 ^ t ∧ (∀ π ∈ D, width π ≤ t) ∧
      ∀ x, (f x = true ↔ ∃ π ∈ D, TermSat π x) := by
  induction h with
  | const t b =>
    cases b
    · exact ⟨∅, by simp, by simp, by simp⟩
    · refine ⟨{∅}, by simp [Nat.one_le_two_pow], by simp [width], ?_⟩
      intro x; simp [TermSat]
  | query t i f h0 h1 ih0 ih1 =>
    obtain ⟨D0, c0, w0, s0⟩ := ih0
    obtain ⟨D1, c1, w1, s1⟩ := ih1
    beta_reduce at s0 s1
    have s0 : ∀ x, f (Function.update x i false) = true ↔ ∃ π ∈ D0, TermSat π x := by
      intro x; convert s0 x
    have s1 : ∀ x, f (Function.update x i true) = true ↔ ∃ π ∈ D1, TermSat π x := by
      intro x; convert s1 x
    refine ⟨D0.image (insert (i, false)) ∪ D1.image (insert (i, true)), ?_, ?_, ?_⟩
    · calc _ ≤ (D0.image (insert (i, false))).card + (D1.image (insert (i, true))).card :=
            Finset.card_union_le _ _
        _ ≤ D0.card + D1.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ 2 ^ (t + 1) := by rw [pow_succ]; omega
    · intro π hπ
      rcases Finset.mem_union.1 hπ with hπ | hπ
      · obtain ⟨π', hπ', rfl⟩ := Finset.mem_image.1 hπ
        exact (width_insert _ _).trans (by have := w0 π' hπ'; omega)
      · obtain ⟨π', hπ', rfl⟩ := Finset.mem_image.1 hπ
        exact (width_insert _ _).trans (by have := w1 π' hπ'; omega)
    · intro x
      have hts : ∀ (b : Bool) (π : LitSet W), TermSat (insert (i, b) π) x ↔ x i = b ∧ TermSat π x := by
        intro b π; simp [TermSat]
      cases hx : x i
      · have : f x = f (Function.update x i false) := by rw [← hx, Function.update_eq_self]
        rw [this, s0]
        simp only [Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨π, hπ, hs⟩
          exact ⟨_, Or.inl ⟨π, hπ, rfl⟩, (hts _ _).2 ⟨hx, hs⟩⟩
        · rintro ⟨_, (⟨π, hπ, rfl⟩ | ⟨π, hπ, rfl⟩), hs⟩
          · exact ⟨π, hπ, ((hts _ _).1 hs).2⟩
          · exact absurd ((hts _ _).1 hs).1 (by simp [hx])
      · have : f x = f (Function.update x i true) := by rw [← hx, Function.update_eq_self]
        rw [this, s1]
        simp only [Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨π, hπ, hs⟩
          exact ⟨_, Or.inr ⟨π, hπ, rfl⟩, (hts _ _).2 ⟨hx, hs⟩⟩
        · rintro ⟨_, (⟨π, hπ, rfl⟩ | ⟨π, hπ, rfl⟩), hs⟩
          · exact absurd ((hts _ _).1 hs).1 (by simp [hx])
          · exact ⟨π, hπ, ((hts _ _).1 hs).2⟩

theorem dt_cnf {W : Type} [DecidableEq W] {t : ℕ} {f : (W → Bool) → Bool} (h : DTDepthLE t f) :
    IsCNF t f := by
  induction h with
  | const t b =>
    cases b
    · refine ⟨{∅}, le_top, by simp [width], ?_⟩
      intro x; simp [ClauseSat]
    · exact ⟨∅, le_top, by simp, by simp⟩
  | query t i f h0 h1 ih0 ih1 =>
    obtain ⟨D0, _, w0, s0⟩ := ih0
    obtain ⟨D1, _, w1, s1⟩ := ih1
    beta_reduce at s0 s1
    have s0 : ∀ x, f (Function.update x i false) = true ↔ ∀ C ∈ D0, ClauseSat C x := by
      intro x; convert s0 x
    have s1 : ∀ x, f (Function.update x i true) = true ↔ ∀ C ∈ D1, ClauseSat C x := by
      intro x; convert s1 x
    refine ⟨D0.image (insert (i, true)) ∪ D1.image (insert (i, false)), le_top, ?_, ?_⟩
    · intro π hπ
      rcases Finset.mem_union.1 hπ with hπ | hπ
      · obtain ⟨π', hπ', rfl⟩ := Finset.mem_image.1 hπ
        exact (width_insert _ _).trans (by have := w0 π' hπ'; omega)
      · obtain ⟨π', hπ', rfl⟩ := Finset.mem_image.1 hπ
        exact (width_insert _ _).trans (by have := w1 π' hπ'; omega)
    · intro x
      have hcs : ∀ (b : Bool) (C : LitSet W), ClauseSat (insert (i, b) C) x ↔ x i = b ∨ ClauseSat C x := by
        intro b C; simp [ClauseSat]
      simp only [Finset.mem_union, Finset.mem_image]
      cases hx : x i
      · have : f x = f (Function.update x i false) := by rw [← hx, Function.update_eq_self]
        rw [this, s0]
        constructor
        · rintro hall _ (⟨C, hC, rfl⟩ | ⟨C, hC, rfl⟩)
          · exact (hcs _ _).2 (Or.inr (hall C hC))
          · exact (hcs _ _).2 (Or.inl hx)
        · intro hall C hC
          have := (hcs _ _).1 (hall _ (Or.inl ⟨C, hC, rfl⟩))
          rcases this with h | h
          · simp [hx] at h
          · exact h
      · have : f x = f (Function.update x i true) := by rw [← hx, Function.update_eq_self]
        rw [this, s1]
        constructor
        · rintro hall _ (⟨C, hC, rfl⟩ | ⟨C, hC, rfl⟩)
          · exact (hcs _ _).2 (Or.inl hx)
          · exact (hcs _ _).2 (Or.inr (hall C hC))
        · intro hall C hC
          have := (hcs _ _).1 (hall _ (Or.inr ⟨C, hC, rfl⟩))
          rcases this with h | h
          · simp [hx] at h
          · exact h


theorem cnf_termFn {W : Type} [DecidableEq W] {w : ℕ} (hw : 1 ≤ w) (π : LitSet W) :
    IsCNF w (termFn π) := by
  classical
  refine ⟨π.image (fun l => {l}), le_top, ?_, ?_⟩
  · intro C hC
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hC
    simp [width, hw]
  · intro x
    have e1 : termFn π x = true ↔ TermSat π x := by unfold termFn; exact decide_eq_true_iff
    rw [e1]
    simp only [TermSat, ClauseSat, Finset.mem_image]
    constructor
    · rintro h _ ⟨l, hl, rfl⟩
      exact ⟨l, by simp, h l hl⟩
    · intro h l hl
      obtain ⟨l', hl', he⟩ := h {l} ⟨l, hl, rfl⟩
      rw [Finset.mem_singleton] at hl'
      subst hl'
      exact he

theorem cnf_all {W : Type} [DecidableEq W] {w : ℕ} {α : Type} (L : List α) (f : α → BoolFn W)
    (h : ∀ a ∈ L, IsCNF w (f a)) : IsCNF w (fun x => L.all (fun a => f a x)) := by
  classical
  induction L with
  | nil => exact ⟨∅, le_top, by simp, by simp⟩
  | cons a L ih =>
    obtain ⟨Fa, _, wa, sa⟩ := h a (by simp)
    obtain ⟨FL, _, wL, sL⟩ := ih (fun b hb => h b (by simp [hb]))
    refine ⟨Fa ∪ FL, le_top, ?_, ?_⟩
    · intro C hC
      rcases Finset.mem_union.1 hC with hC | hC
      · exact wa C hC
      · exact wL C hC
    · intro x
      simp only [List.all_cons, Bool.and_eq_true]
      rw [sa, sL]
      simp only [Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩ C (hC | hC)
        · exact h1 C hC
        · exact h2 C hC
      · intro hh
        exact ⟨fun C hC => hh C (Or.inl hC), fun C hC => hh C (Or.inr hC)⟩

end ParityBarrier563.Trilinear.L22Aux


namespace ParityBarrier563.Trilinear.L22Aux
open ParityBarrier563.Trilinear

section Prob
variable {V : Type} [Fintype V] [DecidableEq V]

theorem restrProb_eq_hc (p : ℝ) (E : Restriction V → Prop) :
    restrProb p E = HypercliqueAC0.FixedDepth.restrictionProb p E := by
  classical
  unfold restrProb restrExpect HypercliqueAC0.FixedDepth.restrictionProb
  have hw : ∀ ρ : Restriction V, restrictionWeight p ρ =
      HypercliqueAC0.FixedDepth.restrictionWeight p ρ := by
    intro ρ
    unfold restrictionWeight HypercliqueAC0.FixedDepth.restrictionWeight
    apply Finset.prod_congr rfl
    intro v _
    cases ρ v <;> rfl
  convert (Finset.sum_congr rfl (fun ρ (_ : ρ ∈ Finset.univ) => (show
    restrictionWeight p ρ * (if E ρ then (1:ℝ) else 0) =
      (if E ρ then HypercliqueAC0.FixedDepth.restrictionWeight p ρ else 0) by
        rw [hw ρ]; split_ifs <;> simp))) using 2
  exact congrArg (@Finset.univ (Restriction V)) (Subsingleton.elim _ _)

omit [DecidableEq V] in
theorem weight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : Restriction V) :
    0 ≤ restrictionWeight p ρ := by
  unfold restrictionWeight
  apply Finset.prod_nonneg
  intro v _
  split <;> linarith

theorem restrProb_total (p : ℝ) (E : Restriction V → Prop) :
    restrProb p E + restrProb p (fun ρ => ¬ E ρ) = 1 := by
  unfold restrProb restrExpect
  rw [← Finset.sum_add_distrib]
  beta_reduce
  refine Eq.trans (Finset.sum_congr rfl (fun ρ _ => by split_ifs <;> simp_all)) (?_ : ∑ ρ : Restriction V, restrictionWeight p ρ = 1)
  let g : V → Option Bool → ℝ := fun _ o => match o with
    | none => p
    | some _ => (1 - p) / 2
  have h1 : ∀ ρ : Restriction V, restrictionWeight p ρ = ∏ v, g v (ρ v) := by
    intro ρ; unfold restrictionWeight; apply Finset.prod_congr rfl; intro v _; cases ρ v <;> rfl
  rw [Finset.sum_congr rfl (fun ρ _ => h1 ρ)]
  rw [← Fintype.prod_sum g]
  have : ∀ v, ∑ o : Option Bool, g v o = 1 := by
    intro v; simp [g, Fintype.sum_option]; ring
  simp [this]

theorem restrProb_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {E E' : Restriction V → Prop}
    (h : ∀ ρ, E ρ → E' ρ) : restrProb p E ≤ restrProb p E' := by
  classical
  unfold restrProb restrExpect
  apply Finset.sum_le_sum
  intro ρ _
  have := weight_nonneg hp0 hp1 ρ
  by_cases h1 : E ρ
  · simp [h1, h ρ h1]
  · simp only [h1, if_false, mul_zero]; split_ifs <;> simp [this]

theorem restrProb_union {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ι : Type} (S : Finset ι)
    (A : ι → Restriction V → Prop) :
    restrProb p (fun ρ => ∃ i ∈ S, A i ρ) ≤ ∑ i ∈ S, restrProb p (A i) := by
  classical
  unfold restrProb restrExpect
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ρ _
  have hw := weight_nonneg hp0 hp1 ρ
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hw
  beta_reduce
  split_ifs with h
  · obtain ⟨i, hi, hA⟩ := h
    calc (1:ℝ) = if A i ρ then 1 else 0 := by simp [hA]
      _ ≤ ∑ j ∈ S, (if A j ρ then (1:ℝ) else 0) :=
        Finset.single_le_sum (f := fun j => if A j ρ then (1:ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) hi
  · exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)

end Prob

end ParityBarrier563.Trilinear.L22Aux
namespace ParityBarrier563.Trilinear.L22Aux
open ParityBarrier563.Trilinear
open HypercliqueAC0.FixedDepth

def Cov {W : Type} (U : Finset (BoolFn W)) (f : BoolFn W) : Prop :=
  ∀ z, f z = true → ∃ H ∈ U, (∀ y, H y = true → f y = true) ∧ H z = true

theorem cov_mono {W : Type} {U U' : Finset (BoolFn W)} (h : U ⊆ U') {f : BoolFn W}
    (hf : Cov U f) : Cov U' f := by
  intro z hz
  obtain ⟨H, hH, h1, h2⟩ := hf z hz
  exact ⟨H, h hH, h1, h2⟩

theorem cov_any {W : Type} {U : Finset (BoolFn W)} {α : Type} (L : List α) (g : α → BoolFn W)
    (h : ∀ a ∈ L, Cov U (g a)) : Cov U (fun z => L.any (fun a => g a z)) := by
  intro z hz
  obtain ⟨a, ha, hga⟩ := List.any_eq_true.1 hz
  obtain ⟨H, hH, hle, hHz⟩ := h a ha z hga
  exact ⟨H, hH, fun y hy => List.any_eq_true.2 ⟨a, ha, hle y hy⟩, hHz⟩

theorem cov_self {W : Type} {U : Finset (BoolFn W)} {f : BoolFn W} (hf : f ∈ U) : Cov U f :=
  fun z hz => ⟨f, hf, fun _ hy => hy, hz⟩

theorem termFn_iff {W : Type} (π : LitSet W) (z : W → Bool) : termFn π z = true ↔ TermSat π z := by
  classical
  unfold termFn; exact decide_eq_true_iff

theorem le_foldr_max (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with h | h
    · subst h; exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem orOfCNFs_mono {W : Type} [DecidableEq W] {k : ℕ} {M M' : ℝ} {F : BoolFn W}
    (h : IsOrOfCNFs k M F) (hM : M ≤ M') : IsOrOfCNFs k M' F := by
  obtain ⟨m, H, hm, h1, h2⟩ := h
  exact ⟨m, H, hm.trans hM, h1, h2⟩

section Cover
variable {V : Type} [Fintype V] [DecidableEq V]

theorem input_depth_le (C : Circuit V) (i : Fin C.size) (nd : Node V i.val)
    (hnd : nd ∈ C.inputs i) : nodeDepth C (Nat.le_of_lt i.isLt) nd + 1 ≤ gd C i := by
  rw [gd_rec]
  have := le_foldr_max _ _ (List.mem_map_of_mem (f := nodeDepth C (Nat.le_of_lt i.isLt)) hnd)
  omega

theorem restrict_gate_and (C : Circuit V) (ρ : Restriction V) (i : Fin C.size)
    (hk : C.kind i = GateKind.and) :
    restrict ρ (gv C i) = fun z => (C.inputs i).all
      (fun nd => restrict ρ (nodeFn C (Nat.le_of_lt i.isLt) nd) z) := by
  funext z
  simp only [restrict, gv_rec, hk, Circuit.applyGate, List.all_map]
  rfl

theorem restrict_gate_or (C : Circuit V) (ρ : Restriction V) (i : Fin C.size)
    (hk : C.kind i = GateKind.or) :
    restrict ρ (gv C i) = fun z => (C.inputs i).any
      (fun nd => restrict ρ (nodeFn C (Nat.le_of_lt i.isLt) nd) z) := by
  funext z
  simp only [restrict, gv_rec, hk, Circuit.applyGate, List.any_map]
  rfl

theorem cover_main (C : Circuit V) (d w : ℕ) (hd3 : 3 ≤ d) (hw : 1 ≤ w) (hdep : C.depth ≤ d)
    (hor : C.OutputIsOr) (ρ : Restriction V)
    (hgood : ∀ i, gd C i ≤ d - 2 → DTDepthLE w (restrictFn ρ (gv C i))) :
    IsOrOfCNFs w (((C.size + 2 * Fintype.card V + 2) * 2 ^ w + C.size : ℕ) : ℝ)
      (restrict ρ C.eval) := by
  classical
  set D := d - 2 with hD
  let litF : V × Bool → BoolFn V := fun l x => if l.2 then x l.1 else !x l.1
  let B : Finset (BoolFn V) := ((Finset.univ.filter (fun i => gd C i ≤ D)).image (gv C)) ∪
    (Finset.univ.image litF) ∪ {fun _ => true, fun _ => false}
  have hBcard : B.card ≤ C.size + 2 * Fintype.card V + 2 := by
    have h1 : ((Finset.univ.filter (fun i => gd C i ≤ D)).image (gv C)).card ≤ C.size :=
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
    have h2 : ((Finset.univ : Finset (V × Bool)).image litF).card ≤ 2 * Fintype.card V := by
      refine Finset.card_image_le.trans ?_
      simp [Fintype.card_prod, Fintype.card_bool, mul_comm]
    have h3 : ({fun _ => true, fun _ => false} : Finset (BoolFn V)).card ≤ 2 := Finset.card_le_two
    calc B.card ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ (_ + _) + _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ _ := by omega
  have hBdt : ∀ f ∈ B, DTDepthLE w (restrictFn ρ f) := by
    intro f hf
    simp only [B, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with ((⟨i, hi, rfl⟩ | ⟨l, rfl⟩) | rfl | rfl)
    · exact hgood i hi
    · exact dt_restrictFn_coord ρ l.1 (fun b => if l.2 then b else !b) hw
    · exact dt_const true (fun _ => rfl)
    · exact dt_const false (fun _ => rfl)
  have hnodeB : ∀ (m : ℕ) (hm : m ≤ C.size) (nd : Node V m), nodeDepth C hm nd ≤ D →
      nodeFn C hm nd ∈ B := by
    intro m hm nd hnd
    simp only [B, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton]
    cases nd with
    | lit v pos => exact Or.inl (Or.inr ⟨(v, pos), rfl⟩)
    | const c =>
      cases c
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
    | gate j => exact Or.inl (Or.inl ⟨Fin.castLE hm j, hnd, rfl⟩)
  have hex : ∀ f ∈ B, ∃ Df : Finset (LitSet (Live ρ)), Df.card ≤ 2 ^ w ∧
      (∀ π ∈ Df, width π ≤ w) ∧ ∀ z, (restrict ρ f z = true ↔ ∃ π ∈ Df, TermSat π z) :=
    fun f hf => dt_dnf (dt_restrict ρ (hBdt f hf))
  let Dsel : BoolFn V → Finset (LitSet (Live ρ)) :=
    fun f => if h : f ∈ B then Classical.choose (hex f h) else ∅
  have hDsel : ∀ f ∈ B, (Dsel f).card ≤ 2 ^ w ∧
      ∀ z, (restrict ρ f z = true ↔ ∃ π ∈ Dsel f, TermSat π z) := by
    intro f hf
    have := Classical.choose_spec (hex f hf)
    simp only [Dsel, dif_pos hf]
    exact ⟨this.1, this.2.2⟩
  let U1 : Finset (BoolFn (Live ρ)) := B.biUnion (fun f => (Dsel f).image termFn)
  have hU1card : U1.card ≤ B.card * 2 ^ w := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ f ∈ B, ((Dsel f).image termFn).card ≤ ∑ _f ∈ B, 2 ^ w :=
          Finset.sum_le_sum (fun f hf => Finset.card_image_le.trans (hDsel f hf).1)
      _ = B.card * 2 ^ w := by simp
  have hU1cnf : ∀ H ∈ U1, IsCNF w H := by
    intro H hH
    obtain ⟨f, _, hH⟩ := Finset.mem_biUnion.1 hH
    obtain ⟨π, _, rfl⟩ := Finset.mem_image.1 hH
    exact cnf_termFn hw π
  have hcovB : ∀ f ∈ B, Cov U1 (restrict ρ f) := by
    intro f hf z hz
    obtain ⟨π, hπ, hsat⟩ := ((hDsel f hf).2 z).1 hz
    refine ⟨termFn π, Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_image_of_mem _ hπ⟩, ?_, ?_⟩
    · intro y hy
      exact ((hDsel f hf).2 y).2 ⟨π, hπ, (termFn_iff π y).1 hy⟩
    · exact (termFn_iff π z).2 hsat
  have hcovN : ∀ (m : ℕ) (hm : m ≤ C.size) (nd : Node V m), nodeDepth C hm nd ≤ D →
      Cov U1 (restrict ρ (nodeFn C hm nd)) :=
    fun m hm nd hnd => hcovB _ (hnodeB m hm nd hnd)
  let U2 : Finset (BoolFn (Live ρ)) :=
    (Finset.univ.filter (fun i => gd C i ≤ d - 1 ∧ C.kind i = GateKind.and)).image
      (fun i => restrict ρ (gv C i))
  have hU2card : U2.card ≤ C.size :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
  have hU2cnf : ∀ H ∈ U2, IsCNF w H := by
    intro H hH
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hH
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [restrict_gate_and C ρ i hi.2]
    apply cnf_all
    intro nd hnd
    have h1 := input_depth_le C i nd hnd
    exact dt_cnf (dt_restrict ρ (hBdt _ (hnodeB _ _ nd (by omega))))
  let U := U1 ∪ U2
  obtain ⟨i0, hout, hkind⟩ := hor
  have hdep0 : gd C i0 ≤ d := by
    rw [depth_eq, hout] at hdep
    simpa [nodeDepth, Node.depth] using hdep
  have hcovIn : ∀ nd ∈ C.inputs i0,
      Cov U (restrict ρ (nodeFn C (Nat.le_of_lt i0.isLt) nd)) := by
    intro nd hnd
    have h1 := input_depth_le C i0 nd hnd
    by_cases hle : nodeDepth C (Nat.le_of_lt i0.isLt) nd ≤ D
    · exact cov_mono Finset.subset_union_left (hcovN _ _ nd hle)
    · cases nd with
      | lit v pos => simp [nodeDepth, Node.depth] at hle
      | const c => simp [nodeDepth, Node.depth] at hle
      | gate j =>
        set j' := Fin.castLE (Nat.le_of_lt i0.isLt) j
        have hj : nodeDepth C (Nat.le_of_lt i0.isLt) (Node.gate j) = gd C j' := rfl
        have hf : nodeFn C (Nat.le_of_lt i0.isLt) (Node.gate j) = gv C j' := rfl
        rw [hj] at hle h1
        rw [hf]
        cases hk : C.kind j'
        · apply cov_self
          refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨j', ?_, rfl⟩)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by omega, hk⟩
        · rw [restrict_gate_or C ρ j' hk]
          apply cov_any
          intro nd' hnd'
          have h2 := input_depth_le C j' nd' hnd'
          exact cov_mono Finset.subset_union_left (hcovN _ _ nd' (by omega))
  have hevalF : restrict ρ C.eval = restrict ρ (gv C i0) := by
    funext z
    simp only [restrict, eval_eq, hout, nodeFn, Node.eval]
    rfl
  have hcovOut : Cov U (restrict ρ C.eval) := by
    rw [hevalF, restrict_gate_or C ρ i0 hkind]
    exact cov_any _ _ hcovIn
  let S := U.filter (fun H => ∀ y, H y = true → restrict ρ C.eval y = true)
  refine ⟨S.card, fun k => (S.equivFin.symm k).1, ?_, ?_, ?_⟩
  · have hS : S.card ≤ U.card := Finset.card_filter_le _ _
    have hU : U.card ≤ U1.card + U2.card := Finset.card_union_le _ _
    have : S.card ≤ (C.size + 2 * Fintype.card V + 2) * 2 ^ w + C.size := by
      have := Nat.mul_le_mul_right (2 ^ w) hBcard
      omega
    exact_mod_cast this
  · intro k
    have hk := (S.equivFin.symm k).2
    simp only [S, Finset.mem_filter] at hk
    rcases Finset.mem_union.1 hk.1 with h | h
    · exact hU1cnf _ h
    · exact hU2cnf _ h
  · intro x
    constructor
    · intro hx
      obtain ⟨H, hH, hle, hHx⟩ := hcovOut x hx
      have hHS : H ∈ S := Finset.mem_filter.2 ⟨hH, hle⟩
      refine ⟨S.equivFin ⟨H, hHS⟩, ?_⟩
      simp [hHx]
    · rintro ⟨k, hk⟩
      have hk' := (S.equivFin.symm k).2
      simp only [S, Finset.mem_filter] at hk'
      exact hk'.2 x hk

end Cover

end ParityBarrier563.Trilinear.L22Aux
namespace ParityBarrier563.Trilinear.L22Aux
open ParityBarrier563.Trilinear
open HypercliqueAC0.FixedDepth

noncomputable def wf (s : ℕ) : ℕ := ⌈2 * Real.logb 2 s⌉₊ + 3

noncomputable def qf (d s : ℕ) : ℝ := (1 / 32) * (1 / (32 * (wf s : ℝ))) ^ (d - 3)

theorem logb_ge_one {s : ℕ} (hs : 2 ≤ s) : 1 ≤ Real.logb 2 s := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  simp only [Real.rpow_one]
  exact_mod_cast hs

theorem wf_bounds {s : ℕ} (hs : 2 ≤ s) :
    2 * Real.logb 2 s + 3 ≤ (wf s : ℝ) ∧ (wf s : ℝ) ≤ 2 * Real.logb 2 s + 4 := by
  have hL := logb_ge_one hs
  have h0 : 0 ≤ 2 * Real.logb 2 s := by linarith
  unfold wf
  push_cast
  constructor
  · have := Nat.le_ceil (2 * Real.logb 2 s); linarith
  · have := Nat.ceil_lt_add_one h0; linarith

theorem two_pow_logb {s : ℕ} (hs : 2 ≤ s) : (2 : ℝ) ^ (Real.logb 2 s) = s :=
  Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.2 (by omega))

theorem two_rpow_key {s : ℕ} (hs : 2 ≤ s) (c : ℝ) :
    (2 : ℝ) ^ (Real.logb 2 s * 2 + c) = (2 : ℝ) ^ c * (s : ℝ) ^ 2 := by
  rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), two_pow_logb hs, Real.rpow_two]
  ring

theorem two_pow_wf_ge {s : ℕ} (hs : 2 ≤ s) : 8 * (s : ℝ) ^ 2 ≤ (2 : ℝ) ^ (wf s) := by
  have hb := (wf_bounds hs).1
  have e : (2:ℝ) ^ (wf s) = (2:ℝ) ^ ((wf s : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
  have k := two_rpow_key hs 3
  rw [show (2:ℝ) ^ (3:ℝ) = 8 by norm_num] at k
  rw [e, ← k]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem two_pow_wf_le {s : ℕ} (hs : 2 ≤ s) : (2 : ℝ) ^ (wf s) ≤ 16 * (s : ℝ) ^ 2 := by
  have hb := (wf_bounds hs).2
  have e : (2:ℝ) ^ (wf s) = (2:ℝ) ^ ((wf s : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
  have k := two_rpow_key hs 4
  rw [show (2:ℝ) ^ (4:ℝ) = 16 by norm_num] at k
  rw [e, ← k]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem count_le {s n c : ℕ} (hs : 2 ≤ s) (hn : n ≤ s) (hc : c ≤ s) :
    (((n + 2 * c + 2) * 2 ^ (wf s) + n : ℕ) : ℝ) ≤ (s : ℝ) ^ (10 : ℝ) := by
  have h16 := two_pow_wf_le hs
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hn' : (n : ℝ) ≤ s := by exact_mod_cast hn
  have hc' : (c : ℝ) ≤ s := by exact_mod_cast hc
  rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  push_cast
  have hp : (0 : ℝ) ≤ 2 ^ wf s := by positivity
  have h1 : ((n : ℝ) + 2 * c + 2) * 2 ^ wf s ≤ (4 * s) * (16 * (s : ℝ) ^ 2) := by
    apply mul_le_mul _ h16 hp (by positivity)
    linarith
  have h7 : (128 : ℝ) ≤ (s : ℝ) ^ 7 := by
    calc (128 : ℝ) = 2 ^ 7 := by norm_num
      _ ≤ (s : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hs' 7
  have hs3 : (0 : ℝ) ≤ (s : ℝ) ^ 3 := by positivity
  have h10 : (s : ℝ) ^ 10 = (s : ℝ) ^ 3 * (s : ℝ) ^ 7 := by ring
  have hss : (s : ℝ) ≤ (s : ℝ) ^ 3 := by nlinarith
  nlinarith

theorem qf_inv (d s : ℕ) (hs : 2 ≤ s) : 1 / qf d s = 32 * (32 * (wf s : ℝ)) ^ (d - 3) := by
  have hw : (0 : ℝ) < wf s := by
    have := (wf_bounds hs).1; have := logb_ge_one hs; linarith
  unfold qf
  rw [one_div_pow]
  field_simp

theorem qf_pos (d s : ℕ) (hs : 2 ≤ s) : 0 < qf d s := by
  have hw : (0 : ℝ) < wf s := by
    have := (wf_bounds hs).1; have := logb_ge_one hs; linarith
  unfold qf; positivity

theorem qf_le_one (d s : ℕ) (hs : 2 ≤ s) : qf d s ≤ 1 := by
  have hw : (1 : ℝ) ≤ wf s := by
    have := (wf_bounds hs).1; have := logb_ge_one hs; linarith
  unfold qf
  have h1 : 1 / (32 * (wf s : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have h2 : (1 / (32 * (wf s : ℝ))) ^ (d - 3) ≤ 1 := pow_le_one₀ (by positivity) h1
  have h3 : (0 : ℝ) ≤ (1 / (32 * (wf s : ℝ))) ^ (d - 3) := by positivity
  nlinarith

section Main
variable {V : Type} [Fintype V] [DecidableEq V]

theorem bad_bound (d : ℕ) (hd : 3 ≤ d) (s : ℕ) (hs : 2 ≤ s) (C : Circuit V) (hCs : C.size ≤ s) :
    restrProb (qf d s) (fun ρ => ¬ ∀ i, gd C i ≤ d - 2 →
      DTDepthLE (wf s) (restrictFn ρ (gv C i))) ≤ 1 / 8 := by
  classical
  have hq0 := (qf_pos d s hs).le
  have hq1 := qf_le_one d s hs
  have hw1 : 1 ≤ wf s := by unfold wf; omega
  set w := wf s with hwdef
  have hrw : ∀ ρ : Restriction V, (¬ ∀ i, gd C i ≤ d - 2 → DTDepthLE w (restrictFn ρ (gv C i))) →
      ∃ i ∈ Finset.univ.filter (fun i => gd C i ≤ d - 2), ¬ DTDepthLE w (restrictFn ρ (gv C i)) := by
    intro ρ h
    push Not at h
    obtain ⟨i, hi, hn⟩ := h
    exact ⟨i, by simp [hi], hn⟩
  refine (restrProb_mono hq0 hq1 hrw).trans ((restrProb_union hq0 hq1 _ _).trans ?_)
  have hone : ∀ i ∈ Finset.univ.filter (fun i => gd C i ≤ d - 2),
      restrProb (qf d s) (fun ρ => ¬ DTDepthLE w (restrictFn ρ (gv C i))) ≤
        (C.size : ℝ) * (2 : ℝ) ^ (-(w : ℝ)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hcc := circuit_collapse (d - 2) w (by omega) hw1 (acOf C i) (by rw [acOf_depth]; exact hi)
    rw [acOf_length, show d - 2 - 1 = d - 3 by omega] at hcc
    have hfun : (acOf C i).eval = gv C i := funext (acOf_eval C i)
    rw [hfun] at hcc
    rw [restrProb_eq_hc]
    exact hcc
  refine (Finset.sum_le_sum hone).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : ((Finset.univ.filter (fun i => gd C i ≤ d - 2)).card : ℝ) ≤ s := by
    have : (Finset.univ.filter (fun i => gd C i ≤ d - 2)).card ≤ s :=
      (Finset.card_filter_le _ _).trans (by simpa using hCs)
    exact_mod_cast this
  have hCs' : (C.size : ℝ) ≤ s := by exact_mod_cast hCs
  have h8 := two_pow_wf_ge hs
  have hneg : (2 : ℝ) ^ (-(w : ℝ)) = 1 / (2 : ℝ) ^ w := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  rw [hneg]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  have hs2 : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 (by omega)
  calc ((Finset.univ.filter (fun i => gd C i ≤ d - 2)).card : ℝ) * ((C.size : ℝ) * (1 / 2 ^ w))
      ≤ (s : ℝ) * ((s : ℝ) * (1 / 2 ^ w)) := by
        apply mul_le_mul hc _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hCs' (by positivity)
    _ = (s : ℝ) ^ 2 / 2 ^ w := by ring
    _ ≤ 1 / 8 := by
        rw [div_le_iff₀ hpos]; linarith

end Main

theorem witness (d : ℕ) (hd : 3 ≤ d) : DepthReductionWitness d wf (qf d) 10 := by
  refine ⟨fun s hs => ⟨qf_pos d s hs, qf_le_one d s hs⟩, ?_, ?_, ?_⟩
  · refine ⟨1, 6, by norm_num, by norm_num, fun s hs => ⟨?_, ?_⟩⟩
    · have := (wf_bounds hs).1; have := logb_ge_one hs; linarith
    · have := (wf_bounds hs).2; have := logb_ge_one hs; linarith
  · refine ⟨1, 32 * 192 ^ (d - 3), by norm_num, by positivity, fun s hs => ⟨?_, ?_⟩⟩
    · rw [qf_inv d s hs, one_mul]
      have hL := logb_ge_one hs
      have hb := (wf_bounds hs).1
      have h1 : Real.logb 2 s ≤ 32 * (wf s : ℝ) := by linarith
      have h2 : (Real.logb 2 s) ^ (d - 3) ≤ (32 * (wf s : ℝ)) ^ (d - 3) :=
        pow_le_pow_left₀ (by linarith) h1 _
      have h3 : (0 : ℝ) ≤ (32 * (wf s : ℝ)) ^ (d - 3) := by positivity
      linarith
    · rw [qf_inv d s hs]
      have hL := logb_ge_one hs
      have hb := (wf_bounds hs)
      have h1 : 32 * (wf s : ℝ) ≤ 192 * Real.logb 2 s := by linarith [hb.2]
      have h0 : (0 : ℝ) ≤ 32 * (wf s : ℝ) := by positivity
      have h2 : (32 * (wf s : ℝ)) ^ (d - 3) ≤ (192 * Real.logb 2 s) ^ (d - 3) :=
        pow_le_pow_left₀ h0 h1 _
      calc 32 * (32 * (wf s : ℝ)) ^ (d - 3) ≤ 32 * (192 * Real.logb 2 s) ^ (d - 3) := by linarith
        _ = 32 * 192 ^ (d - 3) * Real.logb 2 s ^ (d - 3) := by rw [mul_pow]; ring
  · intro s hs V _ _ hV2 hVs C hCs hCd hor
    have hq0 := (qf_pos d s hs).le
    have hq1 := qf_le_one d s hs
    have hw1 : 1 ≤ wf s := by unfold wf; omega
    have hsub : ∀ ρ : Restriction V, (∀ i, gd C i ≤ d - 2 → DTDepthLE (wf s) (restrictFn ρ (gv C i))) →
        IsOrOfCNFs (wf s) ((s : ℝ) ^ (10 : ℝ)) (restrict ρ C.eval) := by
      intro ρ hρ
      exact orOfCNFs_mono (cover_main C d (wf s) hd hw1 hCd hor ρ hρ)
        (count_le hs hCs hVs)
    have htot := restrProb_total (qf d s) (fun ρ : Restriction V =>
      ∀ i, gd C i ≤ d - 2 → DTDepthLE (wf s) (restrictFn ρ (gv C i)))
    have hbad := bad_bound d hd s hs C hCs
    have hmono := restrProb_mono hq0 hq1 hsub
    linarith

end ParityBarrier563.Trilinear.L22Aux

theorem solution (d : ℕ) (hd : 3 ≤ d) :
    ∃ (k : ℕ → ℕ) (q : ℕ → ℝ) (A : ℝ), ParityBarrier563.Trilinear.DepthReductionWitness d k q A :=
  ⟨_, _, _, ParityBarrier563.Trilinear.L22Aux.witness d hd⟩
