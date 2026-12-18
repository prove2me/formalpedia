-- Prove2me | solution 1 for WeldedTreeHard.lemma_4_24
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:00:48.6162+00:00
-- url     : https://prove2.me/submissions/78ec298b-9046-4265-89c2-9f457874cffd

import Mathlib
import Definitions.hex_a8.hex_42.Def_WeldedTreeHard_Escape
import Theorems.hex_7d.hex_a2.Thm_WeldedPath_observation_3_3

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace L424

open WeldedTreeHard

variable {n : ℕ}

/-! ### Support of a vector on a set of basis states -/

/-- `v` is supported on the basis states satisfying `P`. -/
def Supp {X : Type*} (P : X → Prop) (v : Hil X) : Prop := ∀ x, ¬ P x → v x = 0

lemma Supp_zero {X : Type*} (P : X → Prop) : Supp P (0 : Hil X) := by
  intro x _; rfl

lemma Supp_add {X : Type*} {P : X → Prop} {v w : Hil X} (hv : Supp P v) (hw : Supp P w) :
    Supp P (v + w) := by
  intro x hx
  rw [PiLp.add_apply, hv x hx, hw x hx, add_zero]

lemma Supp_smul {X : Type*} {P : X → Prop} (c : ℂ) {v : Hil X} (hv : Supp P v) :
    Supp P (c • v) := by
  intro x hx
  rw [PiLp.smul_apply, hv x hx, smul_zero]

lemma Supp_sum {X ι : Type*} {P : X → Prop} (s : Finset ι) (f : ι → Hil X)
    (h : ∀ i ∈ s, Supp P (f i)) : Supp P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Supp_zero P
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Supp_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma Supp_ket {X : Type*} [DecidableEq X] {P : X → Prop} (x : X) (hx : P x) :
    Supp P (WeldedPath.ket x) := by
  intro y hy
  have : y ≠ x := fun h => hy (h ▸ hx)
  simp [WeldedPath.ket, PiLp.single_apply, this]

lemma Supp_mono {X : Type*} {P P' : X → Prop} (h : ∀ x, P x → P' x) {v : Hil X} (hv : Supp P v) :
    Supp P' v := fun x hx => hv x (fun hp => hx (h x hp))

lemma diagProj_of_Supp {X : Type*} [Fintype X] [DecidableEq X] (P : X → Prop) [DecidablePred P]
    (v : Hil X) (hv : Supp P v) : diagProj P v = v := by
  ext y
  unfold diagProj
  rw [ContinuousLinearMap.sum_apply]
  simp only [WeldedPath.ketBra, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WeldedPath.ket,
    EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]
  by_cases hy : P y
  · rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩) h
  · rw [hv y hy]
    apply Finset.sum_eq_zero
    intro b hb
    have hb' : b ≠ y := by
      rintro rfl; exact hy (Finset.mem_filter.mp hb).2
    simp [Ne.symm hb']

lemma ketTensor_Supp {A X : Type*} {Q : X → Prop} (u : Hil A) (w : Hil X) (hw : Supp Q w) :
    Supp (fun p : A × X => Q p.2) (ketTensor u w) := by
  intro p hp
  show u p.1 * w p.2 = 0
  rw [hw p.2 hp, mul_zero]

lemma inner_ket_left {X : Type*} [Fintype X] [DecidableEq X] (a : X) (v : Hil X) :
    inner ℂ (WeldedPath.ket a) v = v a := by
  simp [WeldedPath.ket, EuclideanSpace.inner_single_left]

lemma partImg_Supp {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {P : X → Prop} (T : Hil A →L[ℂ] Hil A) (a : A) (set : A → X)
    (h : ∀ a', inner ℂ (WeldedPath.ket a') (T (WeldedPath.ket a)) ≠ 0 → P (set a')) :
    Supp P (partImg T a set) := by
  unfold partImg
  apply Supp_sum
  intro a' _
  by_cases ha : inner ℂ (WeldedPath.ket a') (T (WeldedPath.ket a)) = 0
  · rw [ha, zero_smul]; exact Supp_zero P
  · exact Supp_smul _ (Supp_ket _ (h a' ha))

lemma ofBasis_ket {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] (f : X → Hil Y) (p : X) :
    ofBasis f (WeldedPath.ket p) = f p := by
  unfold ofBasis
  rw [ContinuousLinearMap.sum_apply]
  simp only [WeldedPath.ketBra, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [Finset.sum_eq_single p]
  · rw [inner_ket_left]; simp [WeldedPath.ket]
  · intro b _ hb
    rw [inner_ket_left]
    simp [WeldedPath.ket, PiLp.single_apply, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ p) h

lemma vec_expand {X : Type*} [Fintype X] [DecidableEq X] (v : Hil X) :
    v = ∑ x : X, (v x) • WeldedPath.ket x := by
  ext y
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WeldedPath.ket, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pCF_sub_apply {X : Type*} [Fintype X] (ψ₁ ψ₂ x : Hil X) :
    (pCF ψ₁ ψ₂ - 1) x = (inner ℂ ψ₂ x - inner ℂ ψ₁ x) • ψ₁ + (inner ℂ ψ₁ x - inner ℂ ψ₂ x) • ψ₂ := by
  unfold pCF
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply, WeldedPath.ketBra, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  rw [sub_smul, sub_smul]
  abel

/-! ### Basis relations of operators -/

/-- `T` maps every basis state `|p⟩` into the span of the `|p'⟩` with `R p p'`. -/
def HasRel {X : Type*} [Fintype X] [DecidableEq X] (T : Hil X →L[ℂ] Hil X)
    (R : X → X → Prop) : Prop :=
  ∀ p, Supp (R p) (T (WeldedPath.ket p))

lemma Supp_apply {X : Type*} [Fintype X] [DecidableEq X] {T : Hil X →L[ℂ] Hil X}
    {R : X → X → Prop} (hT : HasRel T R) {P : X → Prop} {v : Hil X} (hv : Supp P v) :
    Supp (fun y => ∃ x, P x ∧ R x y) (T v) := by
  rw [vec_expand v, map_sum]
  apply Supp_sum
  intro x _
  rw [map_smul]
  by_cases hx : P x
  · exact Supp_smul _ (Supp_mono (fun y hy => ⟨x, hx, hy⟩) (hT x))
  · rw [hv x hx, zero_smul]; exact Supp_zero _

/-- A block operator `1 + Σ_{I ∈ S} (pCF(ψ_I, |I⟩) − 1)` stays inside the classes of an equivalence
relation `E` when each `ψ_I` lies in the class of `I`. -/
lemma blockOp_Supp {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X) (ψ : X → Hil X)
    (E : X → X → Prop) (hrefl : ∀ x, E x x) (hsymm : ∀ x y, E x y → E y x)
    (htrans : ∀ x y z, E x y → E y z → E x z)
    (hψ : ∀ I ∈ S, Supp (E I) (ψ I)) (L : X) :
    Supp (E L) ((1 + ∑ I ∈ S, (pCF (ψ I) (WeldedPath.ket I) - 1)) (WeldedPath.ket L)) := by
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.sum_apply]
  refine Supp_add (Supp_ket _ (hrefl L)) (Supp_sum _ _ ?_)
  intro I hI
  rw [pCF_sub_apply]
  by_cases h2 : I = L
  · subst h2
    exact Supp_add (Supp_smul _ (hψ I hI)) (Supp_smul _ (Supp_ket _ (hrefl I)))
  · have hin2 : inner ℂ (WeldedPath.ket I) (WeldedPath.ket L) = 0 := by
      rw [inner_ket_left]; simp [WeldedPath.ket, PiLp.single_apply, Ne.symm h2]
    by_cases h1 : inner ℂ (ψ I) (WeldedPath.ket L) = 0
    · rw [h1, hin2]; simp only [sub_zero, zero_smul, add_zero]; exact Supp_zero _
    · have hIL : E I L := by
        by_contra hn
        apply h1
        rw [← inner_conj_symm, inner_ket_left, hψ I hI L hn, map_zero]
      have hLI : E L I := hsymm _ _ hIL
      exact Supp_add (Supp_smul _ (Supp_mono (fun y hy => htrans _ _ _ hLI hy) (hψ I hI)))
        (Supp_smul _ (Supp_ket _ hLI))

/-! ### Injective databases: agreeing off one record -/

/-- `A` and `B` agree at every point other than `i`. -/
def EqOffDom {s : ℕ} (i : Fin s) (A B : InjDb s) : Prop := ∀ u, u ≠ i → A u = B u

/-- The value `o` with the image value `x` removed. -/
def offIm {s : ℕ} (x : Fin s) (o : Option (Fin s)) : Option (Fin s) := if o = some x then none else o

/-- `A` and `B` agree once the record with image `x` is removed from each. -/
def EqOffIm {s : ℕ} (x : Fin s) (A B : InjDb s) : Prop := ∀ u, offIm x (A u) = offIm x (B u)

lemma EqOffDom.refl {s : ℕ} (i : Fin s) (A : InjDb s) : EqOffDom i A A := fun _ _ => rfl
lemma EqOffDom.symm {s : ℕ} {i : Fin s} {A B : InjDb s} (h : EqOffDom i A B) : EqOffDom i B A :=
  fun u hu => (h u hu).symm
lemma EqOffDom.trans {s : ℕ} {i : Fin s} {A B C : InjDb s} (h1 : EqOffDom i A B)
    (h2 : EqOffDom i B C) : EqOffDom i A C := fun u hu => (h1 u hu).trans (h2 u hu)

lemma EqOffIm.refl {s : ℕ} (x : Fin s) (A : InjDb s) : EqOffIm x A A := fun _ => rfl
lemma EqOffIm.symm {s : ℕ} {x : Fin s} {A B : InjDb s} (h : EqOffIm x A B) : EqOffIm x B A :=
  fun u => (h u).symm
lemma EqOffIm.trans {s : ℕ} {x : Fin s} {A B C : InjDb s} (h1 : EqOffIm x A B)
    (h2 : EqOffIm x B C) : EqOffIm x A C := fun u => (h1 u).trans (h2 u)

lemma size_eq_card {s : ℕ} (A : InjDb s) :
    A.size = (Finset.univ.filter fun u => (A u).isSome).card := rfl

lemma card_eq_x_le {s : ℕ} (A : InjDb s) (x : Fin s) :
    (Finset.univ.filter fun u => A u = some x).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  have h1 := (A.eq_some_iff).2 ha.2
  have h2 := (A.eq_some_iff).2 hb.2
  rw [h1] at h2
  exact Option.some_injective _ h2

lemma EqOffDom.size_le {s : ℕ} {i : Fin s} {A B : InjDb s} (h : EqOffDom i A B) :
    A.size ≤ B.size + 1 := by
  rw [size_eq_card, size_eq_card]
  calc (Finset.univ.filter fun u => (A u).isSome).card
      ≤ (insert i (Finset.univ.filter fun u => (B u).isSome)).card := by
        apply Finset.card_le_card
        intro u hu
        rw [Finset.mem_filter] at hu
        rw [Finset.mem_insert, Finset.mem_filter]
        by_cases hui : u = i
        · left; exact hui
        · right; exact ⟨Finset.mem_univ _, by rw [← h u hui]; exact hu.2⟩
    _ ≤ _ := Finset.card_insert_le _ _

lemma offIm_isSome {s : ℕ} {x : Fin s} {o : Option (Fin s)} (h : (offIm x o).isSome) :
    o.isSome ∧ offIm x o = o := by
  unfold offIm at h ⊢
  split_ifs at h ⊢ with h1
  · simp at h
  · exact ⟨h, rfl⟩

lemma size_le_offIm {s : ℕ} (x : Fin s) (A : InjDb s) :
    A.size ≤ (Finset.univ.filter fun u => (offIm x (A u)).isSome).card + 1 := by
  rw [size_eq_card]
  calc (Finset.univ.filter fun u => (A u).isSome).card
      ≤ ((Finset.univ.filter fun u => (offIm x (A u)).isSome) ∪
          (Finset.univ.filter fun u => A u = some x)).card := by
        apply Finset.card_le_card
        intro u hu
        rw [Finset.mem_filter] at hu
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases hux : A u = some x
        · right; exact ⟨Finset.mem_univ _, hux⟩
        · left; refine ⟨Finset.mem_univ _, ?_⟩
          unfold offIm; rw [if_neg hux]; exact hu.2
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left (card_eq_x_le A x) _

lemma offIm_card_le {s : ℕ} (x : Fin s) (A : InjDb s) :
    (Finset.univ.filter fun u => (offIm x (A u)).isSome).card ≤ A.size := by
  rw [size_eq_card]
  apply Finset.card_le_card
  intro u hu
  rw [Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, (offIm_isSome hu.2).1⟩

lemma EqOffIm.size_le {s : ℕ} {x : Fin s} {A B : InjDb s} (h : EqOffIm x A B) :
    A.size ≤ B.size + 1 := by
  have h1 := size_le_offIm x A
  have h2 : (Finset.univ.filter fun u => (offIm x (A u)).isSome) =
      (Finset.univ.filter fun u => (offIm x (B u)).isSome) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, h u]
  rw [h2] at h1
  have h3 := offIm_card_le x B
  omega

/-! ### `addPair` keeps the other records -/

lemma addPair_apply {s : ℕ} (I : InjDb s) (x y : Fin s) (hx : I x = none)
    (hy : I.symm y = none) (u : Fin s) :
    (I.addPair x y) u = if u = x then some y else I u := by
  unfold InjDb.addPair
  rw [dif_pos ⟨hx, hy⟩]
  rfl

lemma addPair_of_not {s : ℕ} (I : InjDb s) (x y : Fin s) (h : ¬ (I x = none ∧ I.symm y = none)) :
    I.addPair x y = I := by
  unfold InjDb.addPair
  rw [dif_neg h]

lemma EqOffDom_addPair {s : ℕ} (I : InjDb s) (x y : Fin s) : EqOffDom x I (I.addPair x y) := by
  intro u hu
  by_cases h : I x = none ∧ I.symm y = none
  · rw [addPair_apply I x y h.1 h.2, if_neg hu]
  · rw [addPair_of_not I x y h]

lemma EqOffIm_addPair {s : ℕ} (I : InjDb s) (v x : Fin s) : EqOffIm x I (I.addPair v x) := by
  intro u
  by_cases h : I v = none ∧ I.symm x = none
  · rw [addPair_apply I v x h.1 h.2]
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl, h.1]
      simp [offIm]
    · rw [if_neg huv]
  · rw [addPair_of_not I v x h]

/-! ### The compression operators on one injective database -/

/-! ### Edge databases: agreeing off one record -/

/-- `C'` agrees with `C` outside the record of `e` in the class `b` (the record at `e` if `dir`, the
record onto `e` otherwise). -/
def EdgeEq {l : ℕ} {G : WeldedInstance n} (b : PClass n l) (e : ↥(G.classEdges l b.1)) (dir : Bool)
    (C C' : EdgeDb l G) : Prop :=
  (∀ b', b' ≠ b → C b' = C' b') ∧
    (if dir then EqOffDom (edgeIdx l G b e) (C b) (C' b) else EqOffIm (edgeIdx l G b e) (C b) (C' b))

lemma EdgeEq.refl {l : ℕ} {G : WeldedInstance n} (b : PClass n l) (e : ↥(G.classEdges l b.1))
    (dir : Bool) (C : EdgeDb l G) : EdgeEq b e dir C C := by
  refine ⟨fun _ _ => rfl, ?_⟩
  cases dir
  · exact EqOffIm.refl _ _
  · exact EqOffDom.refl _ _

lemma EdgeEq.symm {l : ℕ} {G : WeldedInstance n} {b : PClass n l} {e : ↥(G.classEdges l b.1)}
    {dir : Bool} {C C' : EdgeDb l G} (h : EdgeEq b e dir C C') : EdgeEq b e dir C' C := by
  refine ⟨fun b' hb' => (h.1 b' hb').symm, ?_⟩
  have h2 := h.2
  cases dir
  · exact EqOffIm.symm h2
  · exact EqOffDom.symm h2

lemma EdgeEq.trans {l : ℕ} {G : WeldedInstance n} {b : PClass n l} {e : ↥(G.classEdges l b.1)}
    {dir : Bool} {C C' C'' : EdgeDb l G} (h : EdgeEq b e dir C C') (h' : EdgeEq b e dir C' C'') :
    EdgeEq b e dir C C'' := by
  refine ⟨fun b' hb' => (h.1 b' hb').trans (h'.1 b' hb'), ?_⟩
  have h2 := h.2
  have h2' := h'.2
  cases dir
  · exact EqOffIm.trans h2 h2'
  · exact EqOffDom.trans h2 h2'

lemma EdgeEq_update {l : ℕ} {G : WeldedInstance n} (b : PClass n l) (e : ↥(G.classEdges l b.1))
    (dir : Bool) (C : EdgeDb l G) (D : InjDb (classSize l G b))
    (hD : if dir then EqOffDom (edgeIdx l G b e) (C b) D else EqOffIm (edgeIdx l G b e) (C b) D) :
    EdgeEq b e dir C (Function.update C b D) := by
  refine ⟨fun b' hb' => (Function.update_of_ne hb' _ _).symm, ?_⟩
  rw [Function.update_self]
  exact hD

lemma EdgeEq.size_le {l : ℕ} {G : WeldedInstance n} {b : PClass n l} {e : ↥(G.classEdges l b.1)}
    {dir : Bool} {C C' : EdgeDb l G} (h : EdgeEq b e dir C C') :
    edgeSize C' ≤ edgeSize C + 1 := by
  unfold edgeSize
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), ← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
  have hrest : ∑ x ∈ Finset.univ.erase b, (C' x).size = ∑ x ∈ Finset.univ.erase b, (C x).size := by
    apply Finset.sum_congr rfl
    intro b' hb'
    rw [h.1 b' (Finset.ne_of_mem_erase hb')]
  have hb : (C' b).size ≤ (C b).size + 1 := by
    have h2 := h.2
    cases dir
    · exact EqOffIm.size_le (EqOffIm.symm h2)
    · exact EqOffDom.size_le (EqOffDom.symm h2)
  omega

lemma plusFresh_Supp' {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (C : EdgeDb l G)
    (b : PClass n l) (e : ↥(G.classEdges l b.1)) (dir : Bool) :
    Supp (EdgeEq b e dir C) (plusFresh (L, C) b e dir) := by
  unfold plusFresh
  apply Supp_smul
  apply Supp_sum
  intro f _
  apply Supp_ket
  cases dir
  · simp only [Bool.false_eq_true, if_false]
    unfold addRec
    exact EdgeEq_update b e false C _
      (by simp only [Bool.false_eq_true, if_false]; exact EqOffIm_addPair _ _ _)
  · simp only [if_true]
    unfold addRec
    exact EdgeEq_update b e true C _ (by simp only [if_true]; exact EqOffDom_addPair _ _ _)

lemma pCfreshOp_rel {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (b : PClass n l)
    (e : ↥(G.classEdges l b.1)) (dir : Bool) (C : EdgeDb l G) :
    Supp (EdgeEq b e dir C) (pCfreshOp L b e dir (WeldedPath.ket C)) := by
  classical
  unfold pCfreshOp
  exact blockOp_Supp _ _ (EdgeEq b e dir) (EdgeEq.refl b e dir) (fun _ _ h => h.symm)
    (fun _ _ _ h1 h2 => h1.trans h2) (fun C0 _ => plusFresh_Supp' L C0 b e dir) C

/-! ### The relations of the seven primitives on `X ⊗ Y ⊗ L ⊗ C` -/

/-- The edge slot `(b, e, dir)` queried by the edge compression at `(q, L)`. -/
noncomputable def eSlot (l : ℕ) (G : WeldedInstance n) (q : QReg n) (L : LabelDb n) :
    Option ((b : PClass n l) × ↥(G.classEdges l b.1) × Bool) :=
  if bitsToNat q.1.1 = 0 then none else (invL L (bitsToNat q.1.1)).bind fun v => permData l G v q.1.2

/-- The edge relation of an edge compression at the slot `s`. -/
def EdgeRel {l : ℕ} {G : WeldedInstance n}
    (s : Option ((b : PClass n l) × ↥(G.classEdges l b.1) × Bool)) (C C' : EdgeDb l G) : Prop :=
  match s with
  | none => C = C'
  | some ⟨b, e, dir⟩ => EdgeEq b e dir C C'

lemma EdgeRel.symm {l : ℕ} {G : WeldedInstance n}
    {s : Option ((b : PClass n l) × ↥(G.classEdges l b.1) × Bool)} {C C' : EdgeDb l G}
    (h : EdgeRel s C C') : EdgeRel s C' C := by
  rcases s with _ | ⟨b, e, dir⟩
  · exact (show C = C' from h).symm
  · exact (show EdgeEq b e dir C C' from h).symm

lemma EdgeRel.trans {l : ℕ} {G : WeldedInstance n}
    {s : Option ((b : PClass n l) × ↥(G.classEdges l b.1) × Bool)} {C C' C'' : EdgeDb l G}
    (h : EdgeRel s C C') (h' : EdgeRel s C' C'') : EdgeRel s C C'' := by
  rcases s with _ | ⟨b, e, dir⟩
  · exact (show C = C' from h).trans h'
  · exact (show EdgeEq b e dir C C' from h).trans h'

lemma EdgeRel.size_le {l : ℕ} {G : WeldedInstance n}
    {s : Option ((b : PClass n l) × ↥(G.classEdges l b.1) × Bool)} {C C' : EdgeDb l G}
    (h : EdgeRel s C C') : edgeSize C' ≤ edgeSize C + 1 := by
  rcases s with _ | ⟨b, e, dir⟩
  · rw [(show C = C' from h)]; omega
  · exact (show EdgeEq b e dir C C' from h).size_le

/-- The relation of `pC_edg` and `p̃C_edg`. -/
def Redge {l : ℕ} {G : WeldedInstance n} (p p' : QReg n × Db l G) : Prop :=
  p'.1 = p.1 ∧ p'.2.1 = p.2.1 ∧ EdgeRel (eSlot l G p.1 p.2.1) p.2.2 p'.2.2

lemma pCedgFresh_rel' {l : ℕ} {G : WeldedInstance n} : HasRel (pCedgFresh l G) Redge := by
  intro p
  unfold pCedgFresh
  rw [ofBasis_ket]
  simp only
  by_cases hx : bitsToNat p.1.1.1 = 0
  · rw [if_pos hx]
    exact Supp_ket _ ⟨rfl, rfl, by simp [EdgeRel, eSlot, hx]⟩
  · rw [if_neg hx]
    rcases h1 : invL p.2.1 (bitsToNat p.1.1.1) with _ | v
    · exact Supp_ket _ ⟨rfl, rfl, by simp [EdgeRel, eSlot, hx, h1]⟩
    · simp only
      rcases h2 : permData l G v p.1.1.2 with _ | ⟨b, e, t⟩
      · exact Supp_ket _ ⟨rfl, rfl, by simp [EdgeRel, eSlot, hx, h1, h2]⟩
      · simp only
        have hs : eSlot l G p.1 p.2.1 = some ⟨b, e, t⟩ := by simp [eSlot, hx, h1, h2]
        apply partImg_Supp
        intro C' hC'
        refine ⟨rfl, rfl, ?_⟩
        rw [hs]
        show EdgeEq b e t p.2.2 C'
        by_contra hn
        apply hC'
        rw [inner_ket_left]
        exact pCfreshOp_rel p.2.1 b e t p.2.2 C' hn

/-! ### Symmetry of the relations and the invariance of the queried slots -/

/-! ### One oracle call adds at most two label records and one edge record -/

/-! ### Runs of an algorithm -/

/-! ### The support of a database -/

lemma card_domL_le (L : LabelDb n) : (domL L).card ≤ L.size := by
  unfold domL
  exact Finset.card_image_le

lemma card_filter_eq_le {s : ℕ} (A : InjDb s) :
    ((Finset.univ ×ˢ Finset.univ).filter fun jj : Fin s × Fin s => A jj.1 = some jj.2).card ≤
      A.size := by
  rw [size_eq_card]
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro jj hjj
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at hjj ⊢
    simp [hjj]
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at ha hb
    apply Prod.ext hab
    rw [hab] at ha
    rw [ha] at hb
    exact Option.some_injective _ hb

lemma card_recs_le {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) :
    (recs C).card ≤ edgeSize C := by
  unfold recs edgeSize
  refine (Finset.card_biUnion_le).trans ?_
  apply Finset.sum_le_sum
  intro b _
  exact Finset.card_image_le.trans (card_filter_eq_le (C b))

lemma supp_card_le {l : ℕ} {G : WeldedInstance n} (I : Db l G) :
    (supp I).card ≤ I.1.size + 4 * edgeSize I.2 := by
  unfold supp suppOf
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : ((domL I.1).filter (· ∈ Vperm l G)).card ≤ I.1.size :=
    (Finset.card_filter_le _ _).trans (card_domL_le I.1)
  have h2 : ((recs I.2).biUnion fun θ =>
      ({θ.1.tail, θ.1.head n, θ.2.tail, θ.2.head n} : Finset ℕ)).card ≤ (recs I.2).card * 4 := by
    apply Finset.card_biUnion_le_card_mul
    intro θ _
    have e1 := Finset.card_insert_le θ.1.tail ({θ.1.head n, θ.2.tail, θ.2.head n} : Finset ℕ)
    have e2 := Finset.card_insert_le (θ.1.head n) ({θ.2.tail, θ.2.head n} : Finset ℕ)
    have e3 := Finset.card_insert_le θ.2.tail ({θ.2.head n} : Finset ℕ)
    have e4 := Finset.card_singleton (θ.2.head n)
    omega
  have h3 := card_recs_le I.2
  omega


/-! ### Welded-graph facts -/

lemma eAlpha_spec (G : WeldedInstance n) (v : ℕ) (α : Fin 3) (e : Edge)
    (h : G.eAlpha v α = some e) : e ∈ G.edges ∧ G.color e = α ∧ e.Incident n v := by
  unfold eAlpha at h
  split_ifs at h with h'
  cases h
  exact Classical.choose_spec h'

lemma color_of_wld {l : ℕ} (G : WeldedInstance n) (α : Fin 3) (e : Edge)
    (he : e ∈ G.classEdges l (.wld α)) : G.color e = α := by
  unfold classEdges at he
  rw [Finset.mem_filter] at he
  obtain ⟨_, hb⟩ := he
  cases e with
  | tree v =>
    simp only [bEdge] at hb
    split_ifs at hb <;> simp at hb
  | weld u w =>
    simp only [bEdge, Option.some.injEq, EdgeClass.wld.injEq] at hb
    exact hb

lemma rho_classes {l : ℕ} {G : WeldedInstance n} (ρ : Fin 3 × Edge × Edge)
    (hρ : ρ ∈ weldRecords l G) :
    ρ.2.1 ∈ G.classEdges l (.wld ρ.1) ∧ ρ.2.2 ∈ G.classEdges l (.wld ρ.1) := by
  unfold weldRecords at hρ
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_product] at hρ
  obtain ⟨α, ⟨e₀, f₀⟩, ⟨he₀, hf₀⟩, hρeq⟩ := hρ
  rw [← hρeq]
  exact ⟨he₀, hf₀⟩

lemma permData_spec {l : ℕ} (G : WeldedInstance n) (v : ℕ) (α : Fin 3) (b : PClass n l)
    (e : ↥(G.classEdges l b.1)) (t : Bool) (h : permData l G v α = some ⟨b, e, t⟩) :
    G.eAlpha v α = some e.1 ∧ t = decide (v = e.1.tail) ∧ (v = e.1.tail ∨ v = e.1.head n) := by
  unfold permData at h
  split_ifs at h with hv
  rcases he : G.eAlpha v α with _ | e0
  · rw [he] at h; simp at h
  · rw [he] at h
    simp only at h
    split_ifs at h with h'
    simp only [Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨hb, hrest⟩ := h
    subst hb
    simp only [heq_eq_eq, Prod.mk.injEq] at hrest
    obtain ⟨he', ht⟩ := hrest
    subst he'
    obtain ⟨_, _, _, hinc⟩ := h'.2
    exact ⟨rfl, ht.symm, hinc⟩

lemma wld_weld {l : ℕ} (G : WeldedInstance n) (α : Fin 3) (e : Edge)
    (he : e ∈ G.classEdges l (.wld α)) : ∃ u w, e = Edge.weld u w ∧ (u, w) ∈ G.weld := by
  unfold classEdges at he
  rw [Finset.mem_filter] at he
  obtain ⟨hmem, hb⟩ := he
  cases e with
  | tree v =>
    simp only [bEdge] at hb
    split_ifs at hb <;> simp at hb
  | weld u w =>
    refine ⟨u, w, rfl, ?_⟩
    unfold WeldedInstance.edges at hmem
    rw [Finset.mem_union] at hmem
    rcases hmem with h | h
    · unfold treeEdges at h
      rw [Finset.mem_image] at h
      obtain ⟨_, _, h'⟩ := h
      exact absurd h' (by simp)
    · unfold weldEdges at h
      rw [Finset.mem_image] at h
      obtain ⟨p, hp, h'⟩ := h
      simp only [Edge.weld.injEq] at h'
      rw [← h'.1, ← h'.2]
      exact hp

/-! ### Lemma 4.24: the action of `Π_ρ p̃C_edg` on a basis state holding `ρ` at its slot -/

lemma liftOracle_rel' {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W]
    (O : Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G))
    {R : QReg n × Db l G → QReg n × Db l G → Prop} (hO : HasRel O R) :
    HasRel (liftOracle (W := W) O) (fun x y => y.1.2 = x.1.2 ∧ R (x.1.1, x.2) (y.1.1, y.2)) := by
  intro x
  unfold liftOracle
  rw [ofBasis_ket]
  apply partImg_Supp
  intro a' ha'
  refine ⟨rfl, ?_⟩
  by_contra hn
  apply ha'
  rw [inner_ket_left]
  exact hO (x.1.1, x.2) a' hn

lemma partImg_apply_set {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    (T : Hil A →L[ℂ] Hil A) (a : A) (set : A → X) (hset : Function.Injective set) (a0 : A) :
    (partImg T a set) (set a0) = (T (WeldedPath.ket a)) a0 := by
  unfold partImg
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single a0]
  · rw [inner_ket_left]
    simp [WeldedPath.ket, PiLp.single_apply]
  · intro b _ hb
    have : set a0 ≠ set b := fun h => hb (hset h).symm
    simp [WeldedPath.ket, PiLp.single_apply, this]
  · intro h; exact absurd (Finset.mem_univ a0) h

lemma liftOracle_diag {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W]
    (O : Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G)) (x : (QReg n × W) × Db l G) :
    (liftOracle (W := W) O (WeldedPath.ket x)) x =
      (O (WeldedPath.ket (x.1.1, x.2))) (x.1.1, x.2) := by
  unfold liftOracle
  rw [ofBasis_ket]
  have hinj : Function.Injective (fun q : QReg n × Db l G => ((q.1, x.1.2), q.2)) := by
    intro q1 q2 h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 h.2
  exact partImg_apply_set O (x.1.1, x.2) _ hinj (x.1.1, x.2)

lemma vec_of_Supp_single {X : Type*} [Fintype X] [DecidableEq X] (v : Hil X) (x : X)
    (h : Supp (fun y => y = x) v) : v = (v x) • WeldedPath.ket x := by
  ext y
  by_cases hy : y = x
  · subst hy; simp [WeldedPath.ket, PiLp.single_apply]
  · rw [h y hy]; simp [WeldedPath.ket, PiLp.single_apply, hy]

lemma diagProj_apply {X : Type*} [Fintype X] [DecidableEq X] (P : X → Prop) [DecidablePred P]
    (v : Hil X) (y : X) : (diagProj P v) y = if P y then v y else 0 := by
  unfold diagProj
  rw [ContinuousLinearMap.sum_apply]
  simp only [WeldedPath.ketBra, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WeldedPath.ket,
    EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]
  by_cases hy : P y
  · rw [if_pos hy, Finset.sum_eq_single y]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩) h
  · rw [if_neg hy]
    apply Finset.sum_eq_zero
    intro b hb
    have hb' : b ≠ y := by
      rintro rfl; exact hy (Finset.mem_filter.mp hb).2
    simp [Ne.symm hb']

lemma mem_recs_iff {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) (b : PClass n l)
    (e f : ↥(G.classEdges l b.1)) (h : (e.1, f.1) ∈ recs C) :
    C b (edgeIdx l G b e) = some (edgeIdx l G b f) := by
  simp only [recs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product, Prod.mk.injEq] at h
  obtain ⟨b', ⟨i, j⟩, hij, hie, hjf⟩ := h
  have hb : b' = b := by
    have h1 : ((edgeIdx l G b').symm i).1 ∈ G.classEdges l b'.1 := ((edgeIdx l G b').symm i).2
    rw [hie] at h1
    have h2 := e.2
    unfold classEdges at h1 h2
    rw [Finset.mem_filter] at h1 h2
    apply Subtype.ext
    exact Option.some_injective _ (h1.2.symm.trans h2.2)
  subst hb
  have hi : i = edgeIdx l G b' e := (Equiv.symm_apply_eq _).mp (Subtype.ext hie)
  have hj : j = edgeIdx l G b' f := (Equiv.symm_apply_eq _).mp (Subtype.ext hjf)
  rw [← hi, ← hj]
  exact hij

lemma edgeEq_eq_of_rec {l : ℕ} {G : WeldedInstance n} (b : PClass n l) (e' : ↥(G.classEdges l b.1))
    (t : Bool) (C C' : EdgeDb l G) (h : EdgeEq b e' t C C') (g : ↥(G.classEdges l b.1))
    (hC : if t then C b (edgeIdx l G b e') = some (edgeIdx l G b g)
      else C b (edgeIdx l G b g) = some (edgeIdx l G b e'))
    (hC' : if t then C' b (edgeIdx l G b e') = some (edgeIdx l G b g)
      else C' b (edgeIdx l G b g) = some (edgeIdx l G b e')) :
    C = C' := by
  obtain ⟨h1, h2⟩ := h
  have hb : C b = C' b := by
    apply PEquiv.ext
    intro u
    cases t
    · simp only [Bool.false_eq_true, if_false] at h2 hC hC'
      by_cases hu : u = edgeIdx l G b g
      · rw [hu, hC, hC']
      · have hx : C b u ≠ some (edgeIdx l G b e') := by
          intro hcu
          apply hu
          have h3 := ((C b).eq_some_iff).2 hcu
          rw [((C b).eq_some_iff).2 hC] at h3
          exact (Option.some_injective _ h3).symm
        have hx' : C' b u ≠ some (edgeIdx l G b e') := by
          intro hcu
          apply hu
          have h3 := ((C' b).eq_some_iff).2 hcu
          rw [((C' b).eq_some_iff).2 hC'] at h3
          exact (Option.some_injective _ h3).symm
        have h4 := h2 u
        unfold offIm at h4
        rw [if_neg hx, if_neg hx'] at h4
        exact h4
    · simp only [if_true] at h2 hC hC'
      by_cases hu : u = edgeIdx l G b e'
      · rw [hu, hC, hC']
      · exact h2 u hu
  funext b'
  by_cases hb' : b' = b
  · subst hb'; exact hb
  · exact h1 b' hb'

lemma slot_rec {l : ℕ} {G : WeldedInstance n} (hG : G.IsValid) (ρ : Fin 3 × Edge × Edge)
    (hρ : ρ ∈ weldRecords l G) (q : QReg n) (L : LabelDb n) (hcol : q.1.2 = ρ.1)
    (hinv : invL L (bitsToNat q.1.1) = some ρ.2.1.tail ∨
      invL L (bitsToNat q.1.1) = some (ρ.2.2.head n))
    (b : PClass n l) (e' : ↥(G.classEdges l b.1)) (t : Bool)
    (hs : eSlot l G q L = some ⟨b, e', t⟩) :
    ∃ g : ↥(G.classEdges l b.1), ∀ C : EdgeDb l G, (ρ.2.1, ρ.2.2) ∈ recs C →
      (if t then C b (edgeIdx l G b e') = some (edgeIdx l G b g)
        else C b (edgeIdx l G b g) = some (edgeIdx l G b e')) := by
  obtain ⟨hcl1, hcl2⟩ := rho_classes ρ hρ
  have hce := color_of_wld G ρ.1 ρ.2.1 hcl1
  have hcf := color_of_wld G ρ.1 ρ.2.2 hcl2
  have hme : ρ.2.1 ∈ G.edges := (Finset.mem_filter.1 hcl1).1
  have hmf : ρ.2.2 ∈ G.edges := (Finset.mem_filter.1 hcl2).1
  unfold eSlot at hs
  split_ifs at hs with hlab
  rcases hv : invL L (bitsToNat q.1.1) with _ | v
  · rw [hv] at hs; simp at hs
  · rw [hv, Option.bind_some] at hs
    rw [hv] at hinv
    obtain ⟨heα, ht, hinc⟩ := permData_spec G v _ b e' t hs
    obtain ⟨hmem', hcol', hinc'⟩ := eAlpha_spec G v _ e'.1 heα
    have hbe' : G.bEdge l e'.1 = some b.1 := (Finset.mem_filter.1 e'.2).2
    rcases hinv with hv1 | hv2
    · have hv1 : v = ρ.2.1.tail := Option.some_injective _ hv1
      have he'e : e'.1 = ρ.2.1 := by
        by_contra hne
        exact hG.2 e'.1 hmem' ρ.2.1 hme hne ⟨v, hinc', Or.inl hv1⟩ (by rw [hcol', hcol, hce])
      have htt : t = true := by rw [ht, he'e, hv1]; simp
      have hb1 : b.1 = .wld ρ.1 := by
        have h0 := (Finset.mem_filter.1 hcl1).2
        rw [← he'e, hbe'] at h0
        exact Option.some_injective _ h0
      have hf' : ρ.2.2 ∈ G.classEdges l b.1 := by rw [hb1]; exact hcl2
      refine ⟨⟨ρ.2.2, hf'⟩, fun C hC => ?_⟩
      rw [htt, if_pos rfl]
      apply mem_recs_iff C b e' ⟨ρ.2.2, hf'⟩
      rw [he'e]; exact hC
    · have hv2 : v = ρ.2.2.head n := Option.some_injective _ hv2
      have he'f : e'.1 = ρ.2.2 := by
        by_contra hne
        exact hG.2 e'.1 hmem' ρ.2.2 hmf hne ⟨v, hinc', Or.inr hv2⟩ (by rw [hcol', hcol, hcf])
      have htf : t = false := by
        rw [ht, he'f, hv2]
        obtain ⟨u, w, hfw, huw⟩ := wld_weld G ρ.1 ρ.2.2 hcl2
        rw [hfw]
        have c1 := (hG.1.1 _ huw).2.1
        have c2 := (hG.1.1 _ huw).2.2.2
        have hwu : w ≠ u := by
          intro h
          simp only at c1 c2
          rw [h] at c2
          omega
        exact decide_eq_false hwu
      have hb1 : b.1 = .wld ρ.1 := by
        have h0 := (Finset.mem_filter.1 hcl2).2
        rw [← he'f, hbe'] at h0
        exact Option.some_injective _ h0
      have he' : ρ.2.1 ∈ G.classEdges l b.1 := by rw [hb1]; exact hcl1
      refine ⟨⟨ρ.2.1, he'⟩, fun C hC => ?_⟩
      rw [htf]
      simp only [Bool.false_eq_true, if_false]
      apply mem_recs_iff C b ⟨ρ.2.1, he'⟩ e'
      rw [he'f]; exact hC

lemma proj_V_single {l : ℕ} {G : WeldedInstance n} (hG : G.IsValid) {W : Type} [Fintype W]
    [DecidableEq W] (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords l G)
    (x : (QReg n × W) × Db l G) (hx : (ρ.2.1, ρ.2.2) ∈ recs x.2.2) (hcol : qCol x.1 = ρ.1)
    (hinv : invL x.2.1 (qLab x.1) = some ρ.2.1.tail ∨
      invL x.2.1 (qLab x.1) = some (ρ.2.2.head n)) :
    Supp (fun y => y = x) (projRho l G W ρ (liftOracle (pCedgFresh l G) (WeldedPath.ket x))) := by
  intro y hy
  unfold projRho
  rw [diagProj_apply]
  split_ifs with hyρ
  · by_contra hne
    have hrel : y.1.2 = x.1.2 ∧ Redge (x.1.1, x.2) (y.1.1, y.2) := by
      by_contra hn
      exact hne (liftOracle_rel' (pCedgFresh l G) pCedgFresh_rel' x y hn)
    obtain ⟨h1, h2, h3, h4⟩ := hrel
    dsimp only at h1 h2 h3 h4
    apply hy
    have hC : y.2.2 = x.2.2 := by
      rcases hs : eSlot l G x.1.1 x.2.1 with _ | ⟨b, e', t⟩
      · rw [hs] at h4; exact (show x.2.2 = y.2.2 from h4).symm
      · rw [hs] at h4
        obtain ⟨g, hg⟩ := slot_rec hG ρ hρ x.1.1 x.2.1 hcol hinv b e' t hs
        exact (edgeEq_eq_of_rec b e' t x.2.2 y.2.2 h4 g (hg _ hx) (hg _ hyρ)).symm
    exact Prod.ext (Prod.ext h2 h1) (Prod.ext h3 hC)
  · rfl

lemma pCfreshOp_diag {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (b : PClass n l)
    (e : ↥(G.classEdges l b.1)) (dir : Bool) (C : EdgeDb l G)
    (hC : ¬ (if dir then C b (edgeIdx l G b e) = none else (C b).symm (edgeIdx l G b e) = none)) :
    (pCfreshOp L b e dir (WeldedPath.ket C)) C =
      1 - ∑ C0 ∈ Finset.univ.filter (fun C0 : EdgeDb l G =>
          (if dir then C0 b (edgeIdx l G b e) = none else (C0 b).symm (edgeIdx l G b e) = none) ∧
            (avail (L, C0) b dir).Nonempty),
        ((Complex.normSq ((plusFresh (L, C0) b e dir) C) : ℝ) : ℂ) := by
  classical
  unfold pCfreshOp
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.sum_apply,
    PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
  have hk : (WeldedPath.ket C : Hil (EdgeDb l G)) C = 1 := by
    simp [WeldedPath.ket, PiLp.single_apply]
  rw [hk, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro C0 hC0
  rw [Finset.mem_filter] at hC0
  have hne : C0 ≠ C := by
    intro h; subst h; exact hC hC0.2.1
  rw [pCF_sub_apply]
  have h1 : inner ℂ (WeldedPath.ket C0) (WeldedPath.ket C) = 0 := by
    rw [inner_ket_left]; simp [WeldedPath.ket, PiLp.single_apply, hne]
  have h2 : (WeldedPath.ket C0 : Hil (EdgeDb l G)) C = 0 := by
    simp [WeldedPath.ket, PiLp.single_apply, Ne.symm hne]
  rw [h1, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, h2]
  rw [← inner_conj_symm, inner_ket_left]
  simp only [smul_eq_mul, mul_zero, add_zero, zero_sub]
  rw [Complex.normSq_eq_conj_mul_self]
  ring

lemma plusFresh_apply_ne {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (C0 C : EdgeDb l G)
    (b : PClass n l) (e : ↥(G.classEdges l b.1)) (dir : Bool)
    (h : (plusFresh (L, C0) b e dir) C ≠ 0) :
    ∃ f ∈ avail (L, C0) b dir, (if dir then addRec C0 b e f else addRec C0 b f e) = C := by
  by_contra hno
  push_neg at hno
  apply h
  unfold plusFresh
  rw [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_zero, smul_zero]
  intro f hf
  simp [WeldedPath.ket, PiLp.single_apply, Ne.symm (hno f hf)]

/-! ### Counting the available set -/

/-- `C0 ⊆ C` record-wise. -/
def DbSub {l : ℕ} {G : WeldedInstance n} (C0 C : EdgeDb l G) : Prop :=
  ∀ b u v, C0 b u = some v → C b u = some v

lemma recs_mono {l : ℕ} {G : WeldedInstance n} {C0 C : EdgeDb l G} (h : DbSub C0 C) :
    recs C0 ⊆ recs C := by
  intro θ hθ
  simp only [recs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product] at hθ ⊢
  obtain ⟨b, jj, hjj, hθ⟩ := hθ
  exact ⟨b, jj, h b jj.1 jj.2 hjj, hθ⟩

lemma supp_mono {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) {C0 C : EdgeDb l G}
    (h : DbSub C0 C) : supp ((L, C0) : Db l G) ⊆ supp (L, C) := by
  unfold supp suppOf
  exact Finset.union_subset_union (subset_refl _)
    (Finset.biUnion_subset_biUnion_of_subset_left _ (recs_mono h))

lemma avail_mono {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) {C0 C : EdgeDb l G}
    (h : DbSub C0 C) (b : PClass n l) (dir : Bool) :
    avail ((L, C) : Db l G) b dir ⊆ avail (L, C0) b dir := by
  intro f hf
  simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨?_, ?_, fun h4 => h3 (supp_mono L h h4)⟩
  · rcases h5 : C0 b (edgeIdx l G b f) with _ | v
    · rfl
    · have := h b _ v h5
      rw [h1] at this; exact absurd this (by simp)
  · rcases h5 : (C0 b).symm (edgeIdx l G b f) with _ | u
    · rfl
    · have h6 := h b u _ ((C0 b).eq_some_iff.1 h5)
      rw [((C b).eq_some_iff).2 h6] at h2; exact absurd h2 (by simp)

/-- The color of an edge class. -/
def ecColor : EdgeClass → Fin 3
  | .tr _ α => α
  | .wld α => α

lemma bEdge_color {l : ℕ} (G : WeldedInstance n) (e : Edge) (b : EdgeClass)
    (h : G.bEdge l e = some b) : G.color e = ecColor b := by
  cases e with
  | tree v =>
    simp only [bEdge] at h
    split_ifs at h with hc
    all_goals first | (cases h; rfl) | exact absurd h (by simp)
  | weld u w =>
    simp only [bEdge] at h
    cases h; rfl

lemma class_color {l : ℕ} (G : WeldedInstance n) (b : EdgeClass) (e e' : Edge)
    (he : e ∈ G.classEdges l b) (he' : e' ∈ G.classEdges l b) : G.color e = G.color e' := by
  unfold classEdges at he he'
  rw [Finset.mem_filter] at he he'
  rw [bEdge_color G e b he.2, bEdge_color G e' b he'.2]

lemma endpoint_inj {l : ℕ} (G : WeldedInstance n) (hG : G.IsProperColoring) (b : EdgeClass)
    (dir : Bool) (e e' : Edge) (he : e ∈ G.classEdges l b) (he' : e' ∈ G.classEdges l b)
    (h : (if dir then e.head n else e.tail) = (if dir then e'.head n else e'.tail)) : e = e' := by
  by_contra hne
  have hc := class_color G b e e' he he'
  have hmem : e ∈ G.edges := (Finset.mem_filter.1 he).1
  have hmem' : e' ∈ G.edges := (Finset.mem_filter.1 he').1
  apply hG e hmem e' hmem' hne _ hc
  cases dir
  · simp only [Bool.false_eq_true, if_false] at h
    exact ⟨e.tail, Or.inl rfl, Or.inl h⟩
  · simp only [if_true] at h
    exact ⟨e.head n, Or.inr rfl, Or.inr h⟩

lemma avail_card_ge {l : ℕ} {G : WeldedInstance n} (hG : G.IsProperColoring) (I : Db l G)
    (b : PClass n l) (dir : Bool) :
    (G.classEdges l b.1).card ≤
      (avail I b dir).card + 2 * edgeSize I.2 + (I.1.size + 4 * edgeSize I.2) := by
  classical
  have hcard : (G.classEdges l b.1).card = (Finset.univ : Finset ↥(G.classEdges l b.1)).card := by
    rw [Finset.card_univ, Fintype.card_coe]
  let A1 := (Finset.univ : Finset ↥(G.classEdges l b.1)).filter
    (fun f => I.2 b (edgeIdx l G b f) ≠ none)
  let A2 := (Finset.univ : Finset ↥(G.classEdges l b.1)).filter
    (fun f => (I.2 b).symm (edgeIdx l G b f) ≠ none)
  let A3 := (Finset.univ : Finset ↥(G.classEdges l b.1)).filter
    (fun f => (if dir then f.1.head n else f.1.tail) ∈ supp I)
  have hsub : (Finset.univ : Finset ↥(G.classEdges l b.1)) ⊆ avail I b dir ∪ A1 ∪ A2 ∪ A3 := by
    intro f _
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, avail, A1, A2, A3]
    tauto
  have hA1 : A1.card ≤ (I.2 b).size := by
    rw [size_eq_card]
    apply Finset.card_le_card_of_injOn (fun f => edgeIdx l G b f)
    · intro f hf
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, A1] at hf ⊢
      exact Option.ne_none_iff_isSome.mp hf
    · intro f1 _ f2 _ h
      exact (edgeIdx l G b).injective h
  have hA2 : A2.card ≤ (I.2 b).size := by
    rw [size_eq_card]
    apply Finset.card_le_card_of_injOn
      (fun f => ((I.2 b).symm (edgeIdx l G b f)).getD (edgeIdx l G b f))
    · intro f hf
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, A2] at hf ⊢
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hf
      rw [hu]
      simp only [Option.getD_some]
      rw [((I.2 b).eq_some_iff).1 hu]
      rfl
    · intro f1 hf1 f2 hf2 h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, A2] at hf1 hf2
      obtain ⟨u1, hu1⟩ := Option.ne_none_iff_exists'.mp hf1
      obtain ⟨u2, hu2⟩ := Option.ne_none_iff_exists'.mp hf2
      simp only [hu1, hu2, Option.getD_some] at h
      subst h
      have e1 := ((I.2 b).eq_some_iff).1 hu1
      have e2 := ((I.2 b).eq_some_iff).1 hu2
      rw [e1] at e2
      exact (edgeIdx l G b).injective (Option.some_injective _ e2)
  have hA3 : A3.card ≤ (supp I).card := by
    apply Finset.card_le_card_of_injOn (fun f => if dir then f.1.head n else f.1.tail)
    · intro f hf
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, A3] at hf
      exact hf
    · intro f1 _ f2 _ h
      exact Subtype.ext (endpoint_inj G hG b.1 dir f1.1 f2.1 f1.2 f2.2 h)
  have hsz : (I.2 b).size ≤ edgeSize I.2 :=
    Finset.single_le_sum (f := fun b => (I.2 b).size) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ b)
  have hsupp := supp_card_le I
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (avail I b dir ∪ A1 ∪ A2) A3
  have h3 := Finset.card_union_le (avail I b dir ∪ A1) A2
  have h4 := Finset.card_union_le (avail I b dir) A1
  omega

/-! ### The diagonal coefficient -/

lemma addRec_true {l : ℕ} {G : WeldedInstance n} (C0 C : EdgeDb l G) (b : PClass n l)
    (e f : ↥(G.classEdges l b.1)) (h0 : C0 b (edgeIdx l G b e) = none)
    (hC : ¬ C b (edgeIdx l G b e) = none) (h : addRec C0 b e f = C) :
    C b (edgeIdx l G b e) = some (edgeIdx l G b f) ∧
      (∀ u, u ≠ edgeIdx l G b e → C b u = C0 b u) ∧ (∀ b', b' ≠ b → C b' = C0 b') := by
  unfold addRec at h
  by_cases hc : C0 b (edgeIdx l G b e) = none ∧ (C0 b).symm (edgeIdx l G b f) = none
  · have hb : C b = (C0 b).addPair (edgeIdx l G b e) (edgeIdx l G b f) := by
      rw [← h, Function.update_self]
    refine ⟨?_, ?_, ?_⟩
    · rw [hb, addPair_apply _ _ _ hc.1 hc.2, if_pos rfl]
    · intro u hu
      rw [hb, addPair_apply _ _ _ hc.1 hc.2, if_neg hu]
    · intro b' hb'
      rw [← h, Function.update_of_ne hb']
  · exfalso
    rw [addPair_of_not _ _ _ hc, Function.update_eq_self] at h
    rw [← h] at hC
    exact hC h0

lemma addRec_false {l : ℕ} {G : WeldedInstance n} (C0 C : EdgeDb l G) (b : PClass n l)
    (e f : ↥(G.classEdges l b.1)) (h0 : (C0 b).symm (edgeIdx l G b e) = none)
    (hC : ¬ (C b).symm (edgeIdx l G b e) = none) (h : addRec C0 b f e = C) :
    C b (edgeIdx l G b f) = some (edgeIdx l G b e) ∧ C0 b (edgeIdx l G b f) = none ∧
      (∀ u, u ≠ edgeIdx l G b f → C b u = C0 b u) ∧ (∀ b', b' ≠ b → C b' = C0 b') := by
  unfold addRec at h
  by_cases hc : C0 b (edgeIdx l G b f) = none ∧ (C0 b).symm (edgeIdx l G b e) = none
  · have hb : C b = (C0 b).addPair (edgeIdx l G b f) (edgeIdx l G b e) := by
      rw [← h, Function.update_self]
    refine ⟨?_, hc.1, ?_, ?_⟩
    · rw [hb, addPair_apply _ _ _ hc.1 hc.2, if_pos rfl]
    · intro u hu
      rw [hb, addPair_apply _ _ _ hc.1 hc.2, if_neg hu]
    · intro b' hb'
      rw [← h, Function.update_of_ne hb']
  · exfalso
    rw [addPair_of_not _ _ _ hc, Function.update_eq_self] at h
    rw [← h] at hC
    exact hC h0

lemma dbSub_of_char {l : ℕ} {G : WeldedInstance n} (C0 C : EdgeDb l G) (b : PClass n l)
    (x : Fin (classSize l G b)) (h0 : C0 b x = none) (h1 : ∀ u, u ≠ x → C b u = C0 b u)
    (h2 : ∀ b', b' ≠ b → C b' = C0 b') : DbSub C0 C := by
  intro b' u v huv
  by_cases hb : b' = b
  · subst hb
    by_cases hu : u = x
    · rw [hu, h0] at huv; exact absurd huv (by simp)
    · rw [h1 u hu]; exact huv
  · rw [h2 b' hb]; exact huv

lemma eq_of_char {l : ℕ} {G : WeldedInstance n} (C0 C0' C : EdgeDb l G) (b : PClass n l)
    (x : Fin (classSize l G b)) (h0 : C0 b x = none) (h1 : ∀ u, u ≠ x → C b u = C0 b u)
    (h2 : ∀ b', b' ≠ b → C b' = C0 b') (h0' : C0' b x = none)
    (h1' : ∀ u, u ≠ x → C b u = C0' b u) (h2' : ∀ b', b' ≠ b → C b' = C0' b') : C0 = C0' := by
  funext b'
  by_cases hb : b' = b
  · subst hb
    apply PEquiv.ext
    intro u
    by_cases hu : u = x
    · rw [hu, h0, h0']
    · rw [← h1 u hu, ← h1' u hu]
  · rw [← h2 b' hb, ← h2' b' hb]

lemma plusFresh_normSq_le {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (C0 C : EdgeDb l G)
    (b : PClass n l) (e : ↥(G.classEdges l b.1)) (dir : Bool)
    (h0 : if dir then C0 b (edgeIdx l G b e) = none else (C0 b).symm (edgeIdx l G b e) = none)
    (hC : ¬ (if dir then C b (edgeIdx l G b e) = none else (C b).symm (edgeIdx l G b e) = none)) :
    Complex.normSq ((plusFresh (L, C0) b e dir) C) ≤ 1 / ((avail (L, C0) b dir).card : ℝ) := by
  classical
  set F := (avail (L, C0) b dir).filter
    (fun f => C = (if dir then addRec C0 b e f else addRec C0 b f e)) with hF
  have hsum : (∑ f ∈ avail (L, C0) b dir,
      (WeldedPath.ket (if dir then addRec C0 b e f else addRec C0 b f e) : Hil (EdgeDb l G))) C =
      (F.card : ℂ) := by
    rw [WithLp.ofLp_sum, Finset.sum_apply, hF, Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro f _
    simp [WeldedPath.ket, PiLp.single_apply]
  have hk : F.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro f1 hf1 f2 hf2
    rw [hF, Finset.mem_filter] at hf1 hf2
    cases dir
    · simp only [Bool.false_eq_true, if_false] at h0 hC hf1 hf2
      have a1 := (addRec_false C0 C b e f1 h0 hC hf1.2.symm).1
      have a2 := (addRec_false C0 C b e f2 h0 hC hf2.2.symm).1
      have e1 := ((C b).eq_some_iff).2 a1
      rw [((C b).eq_some_iff).2 a2] at e1
      exact (edgeIdx l G b).injective (Option.some_injective _ e1).symm
    · simp only [if_true] at h0 hC hf1 hf2
      have a1 := (addRec_true C0 C b e f1 h0 hC hf1.2.symm).1
      have a2 := (addRec_true C0 C b e f2 h0 hC hf2.2.symm).1
      rw [a1] at a2
      exact (edgeIdx l G b).injective (Option.some_injective _ a2)
  unfold plusFresh
  rw [PiLp.smul_apply, hsum, smul_eq_mul, Complex.normSq_mul, Complex.normSq_inv,
    Complex.normSq_ofReal, Complex.normSq_natCast]
  have hm : (0 : ℝ) ≤ ((avail (L, C0) b dir).card : ℝ) := Nat.cast_nonneg _
  rw [Real.mul_self_sqrt hm]
  have hk1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ (F.card : ℝ) := Nat.cast_nonneg _
  have hk' : (F.card : ℝ) * (F.card : ℝ) ≤ 1 := by nlinarith
  rw [one_div]
  calc ((avail (L, C0) b dir).card : ℝ)⁻¹ * ((F.card : ℝ) * (F.card : ℝ))
      ≤ ((avail (L, C0) b dir).card : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hk' (inv_nonneg.mpr hm)
    _ = _ := mul_one _

lemma diag_sum_le {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (b : PClass n l)
    (e : ↥(G.classEdges l b.1)) (dir : Bool) (C : EdgeDb l G)
    (hC : ¬ (if dir then C b (edgeIdx l G b e) = none else (C b).symm (edgeIdx l G b e) = none))
    (K : ℝ) (hK : 0 < K) (hKa : K ≤ ((avail ((L, C) : Db l G) b dir).card : ℝ)) :
    ∑ C0 ∈ Finset.univ.filter (fun C0 : EdgeDb l G =>
          (if dir then C0 b (edgeIdx l G b e) = none else (C0 b).symm (edgeIdx l G b e) = none) ∧
            (avail (L, C0) b dir).Nonempty),
        Complex.normSq ((plusFresh (L, C0) b e dir) C) ≤ 1 / K := by
  classical
  rw [← Finset.sum_filter_ne_zero]
  have hterm : ∀ C0 ∈ (Finset.univ.filter (fun C0 : EdgeDb l G =>
          (if dir then C0 b (edgeIdx l G b e) = none else (C0 b).symm (edgeIdx l G b e) = none) ∧
            (avail (L, C0) b dir).Nonempty)).filter
          (fun C0 => Complex.normSq ((plusFresh (L, C0) b e dir) C) ≠ 0),
      Complex.normSq ((plusFresh (L, C0) b e dir) C) ≤ 1 / K := by
    intro C0 hC0
    rw [Finset.mem_filter, Finset.mem_filter] at hC0
    obtain ⟨⟨_, h0, _⟩, hne⟩ := hC0
    have hne' : (plusFresh (L, C0) b e dir) C ≠ 0 := fun h => hne (by rw [h, map_zero])
    obtain ⟨f, _, hfC⟩ := plusFresh_apply_ne L C0 C b e dir hne'
    have hsub : DbSub C0 C := by
      cases dir
      · simp only [Bool.false_eq_true, if_false] at h0 hC hfC
        obtain ⟨_, a2, a3, a4⟩ := addRec_false C0 C b e f h0 hC hfC
        exact dbSub_of_char C0 C b _ a2 a3 a4
      · simp only [if_true] at h0 hC hfC
        obtain ⟨_, a3, a4⟩ := addRec_true C0 C b e f h0 hC hfC
        exact dbSub_of_char C0 C b _ h0 a3 a4
    have hav := Finset.card_le_card (avail_mono L hsub b dir)
    refine (plusFresh_normSq_le L C0 C b e dir h0 hC).trans ?_
    apply one_div_le_one_div_of_le hK
    exact hKa.trans (by exact_mod_cast hav)
  have hcard : ((Finset.univ.filter (fun C0 : EdgeDb l G =>
          (if dir then C0 b (edgeIdx l G b e) = none else (C0 b).symm (edgeIdx l G b e) = none) ∧
            (avail (L, C0) b dir).Nonempty)).filter
          (fun C0 => Complex.normSq ((plusFresh (L, C0) b e dir) C) ≠ 0)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro C1 hC1 C2 hC2
    rw [Finset.mem_filter, Finset.mem_filter] at hC1 hC2
    obtain ⟨⟨_, h01, _⟩, hne1⟩ := hC1
    obtain ⟨⟨_, h02, _⟩, hne2⟩ := hC2
    obtain ⟨f1, _, hf1⟩ := plusFresh_apply_ne L C1 C b e dir (fun h => hne1 (by rw [h, map_zero]))
    obtain ⟨f2, _, hf2⟩ := plusFresh_apply_ne L C2 C b e dir (fun h => hne2 (by rw [h, map_zero]))
    cases dir
    · simp only [Bool.false_eq_true, if_false] at h01 h02 hC hf1 hf2
      obtain ⟨a1, a2, a3, a4⟩ := addRec_false C1 C b e f1 h01 hC hf1
      obtain ⟨c1, c2, c3, c4⟩ := addRec_false C2 C b e f2 h02 hC hf2
      have hff : edgeIdx l G b f1 = edgeIdx l G b f2 := by
        have e1 := ((C b).eq_some_iff).2 a1
        rw [((C b).eq_some_iff).2 c1] at e1
        exact (Option.some_injective _ e1).symm
      rw [hff] at a2 a3
      exact eq_of_char C1 C2 C b _ a2 a3 a4 c2 c3 c4
    · simp only [if_true] at h01 h02 hC hf1 hf2
      obtain ⟨_, a3, a4⟩ := addRec_true C1 C b e f1 h01 hC hf1
      obtain ⟨_, c3, c4⟩ := addRec_true C2 C b e f2 h02 hC hf2
      exact eq_of_char C1 C2 C b _ h01 a3 a4 h02 c3 c4
  calc _ ≤ _ • (1 / K) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ ≤ 1 / K := by
      rw [nsmul_eq_mul]
      have h1 : (((Finset.univ.filter (fun C0 : EdgeDb l G =>
          (if dir then C0 b (edgeIdx l G b e) = none else (C0 b).symm (edgeIdx l G b e) = none) ∧
            (avail (L, C0) b dir).Nonempty)).filter
          (fun C0 => Complex.normSq ((plusFresh (L, C0) b e dir) C) ≠ 0)).card : ℝ) ≤ 1 := by
        exact_mod_cast hcard
      have hK' : 0 ≤ 1 / K := by positivity
      nlinarith

lemma pCedgFresh_none {l : ℕ} {G : WeldedInstance n} (p : QReg n × Db l G)
    (hs : eSlot l G p.1 p.2.1 = none) : pCedgFresh l G (WeldedPath.ket p) = WeldedPath.ket p := by
  unfold pCedgFresh
  rw [ofBasis_ket]
  unfold eSlot at hs
  by_cases hlab : bitsToNat p.1.1.1 = 0
  · simp only [hlab, if_true]
  · simp only [hlab, if_false] at hs ⊢
    rcases h1 : invL p.2.1 (bitsToNat p.1.1.1) with _ | v
    · rfl
    · rw [h1, Option.bind_some] at hs
      simp only [hs]

lemma pCedgFresh_some {l : ℕ} {G : WeldedInstance n} (p : QReg n × Db l G) (b : PClass n l)
    (e' : ↥(G.classEdges l b.1)) (t : Bool) (hs : eSlot l G p.1 p.2.1 = some ⟨b, e', t⟩) :
    (pCedgFresh l G (WeldedPath.ket p)) p =
      (pCfreshOp p.2.1 b e' t (WeldedPath.ket p.2.2)) p.2.2 := by
  unfold pCedgFresh
  rw [ofBasis_ket]
  unfold eSlot at hs
  by_cases hlab : bitsToNat p.1.1.1 = 0
  · simp only [hlab, if_true] at hs; exact absurd hs (by simp)
  · simp only [hlab, if_false] at hs ⊢
    rcases h1 : invL p.2.1 (bitsToNat p.1.1.1) with _ | v
    · rw [h1] at hs; exact absurd hs (by simp)
    · rw [h1, Option.bind_some] at hs
      simp only [hs]
      have hinj : Function.Injective (fun C' : EdgeDb l G => (p.1, (p.2.1, C'))) := by
        intro C1 C2 h; simp only [Prod.mk.injEq] at h; exact h.2.2
      exact partImg_apply_set _ _ _ hinj p.2.2

lemma coeff_bound {l : ℕ} {G : WeldedInstance n} (hG : G.IsValid) {W : Type} [Fintype W]
    [DecidableEq W] (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords l G)
    (x : (QReg n × W) × Db l G) (hx : (ρ.2.1, ρ.2.2) ∈ recs x.2.2) (hcol : qCol x.1 = ρ.1)
    (hinv : invL x.2.1 (qLab x.1) = some ρ.2.1.tail ∨
      invL x.2.1 (qLab x.1) = some (ρ.2.2.head n))
    (K : ℝ) (hK : 0 < K) (hKb : ∀ (b : PClass n l) (dir : Bool), K ≤ ((avail x.2 b dir).card : ℝ)) :
    ‖(liftOracle (W := W) (pCedgFresh l G) (WeldedPath.ket x)) x - 1‖ ≤ 1 / K := by
  rw [liftOracle_diag]
  rcases hs : eSlot l G x.1.1 x.2.1 with _ | ⟨b, e', t⟩
  · rw [pCedgFresh_none (x.1.1, x.2) hs]
    simp [WeldedPath.ket, PiLp.single_apply]
    positivity
  · rw [pCedgFresh_some (x.1.1, x.2) b e' t hs]
    obtain ⟨g, hg⟩ := slot_rec hG ρ hρ x.1.1 x.2.1 hcol hinv b e' t hs
    have hCx := hg x.2.2 hx
    have hC : ¬ (if t then x.2.2 b (edgeIdx l G b e') = none
        else (x.2.2 b).symm (edgeIdx l G b e') = none) := by
      cases t
      · simp only [Bool.false_eq_true, if_false] at hCx ⊢
        rw [((x.2.2 b).eq_some_iff).2 hCx]; simp
      · simp only [if_true] at hCx ⊢
        rw [hCx]; simp
    rw [pCfreshOp_diag x.2.1 b e' t x.2.2 hC, sub_sub_cancel_left, norm_neg,
      ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))]
    exact diag_sum_le x.2.1 b e' t x.2.2 hC K hK (hKb b t)

lemma norm_le_of_pointwise {X : Type*} [Fintype X] (w v : Hil X) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ y, ‖w y‖ ≤ c * ‖v y‖) : ‖w‖ ≤ c * ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hc,
    ← Real.sqrt_mul (sq_nonneg c)]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h y) 2

end L424

open WeldedTreeHard

/-- **Lemma 4.24** (Querying the weld ρ; Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 4.24, p. 41). Let `ζ`
be a state in the image of `Π_ρ` whose support lies on databases with `|I| ≤ T + 1` in which the query
is the weld edge `ρ` (`qCol = α` and `L^{-1}(l) ∈ {tail(e), head(f)}`). Then
`‖(Π_ρ p̃C_edg Π_ρ − 1)|ζ⟩‖ ≤ 8‖|ζ⟩‖/√N`. -/
theorem solution (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) (σ : Bool) (q : ℕ) (hq : 1 ≤ q)
    (h61 : (2 : ℝ) ^ 14 * ((numSteps q : ℝ) + 1) ^ 4 / Real.sqrt (2 ^ n) < 1) (W : Type) [Fintype W] [DecidableEq W] (ζ : Hil ((QReg n × W) × Db (n / 2) G))
    (hρζ : projRho (n / 2) G W ρ ζ = ζ)
    (hsupp : ∀ p, ζ p ≠ 0 → p.2.1.size + edgeSize p.2.2 ≤ (numSteps q) + 1 ∧ qCol p.1 = ρ.1 ∧
      (invL p.2.1 (qLab p.1) = some ρ.2.1.tail ∨ invL p.2.1 (qLab p.1) = some (ρ.2.2.head n))) :
    ‖((projRho (n / 2) G W ρ).comp ((liftOracle (pCedgFresh (n / 2) G)).comp
        (projRho (n / 2) G W ρ)) - 1) ζ‖ ≤ 8 * ‖ζ‖ / Real.sqrt (2 ^ n) := by
  classical
  have hNpos : 0 < Real.sqrt (2 ^ n) := Real.sqrt_pos.mpr (by positivity)
  -- the permuted classes are large (Observation 3.3)
  have hclass : ∀ b ∈ BEdge n (n / 2),
      Real.sqrt (2 ^ n) / 4 ≤ ((G.classEdges (n / 2) b).card : ℝ) := by
    intro b hb
    have h := WeldedPath.observation_3_3 n (n / 2) hn h16 (by omega) (by omega) G hG b hb
    have h2 : (2 : ℝ) ^ (n - n / 2) = Real.sqrt (2 ^ n) := by
      obtain ⟨k, hk⟩ := hn
      subst hk
      have hk2 : k + k - (k + k) / 2 = k := by omega
      rw [hk2, show (2 : ℝ) ^ (k + k) = (2 ^ k) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [h2] at h
    exact h
  -- the number of steps is small compared with `√N`
  have hT1 : (1 : ℝ) ≤ (numSteps q : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) (numSteps q); linarith
  have h61' : (2 : ℝ) ^ 14 * ((numSteps q : ℝ) + 1) ^ 4 < Real.sqrt (2 ^ n) := by
    rwa [div_lt_one hNpos] at h61
  have hpow : (numSteps q : ℝ) + 1 ≤ ((numSteps q : ℝ) + 1) ^ 4 := by
    calc (numSteps q : ℝ) + 1 = ((numSteps q : ℝ) + 1) ^ 1 := (pow_one _).symm
      _ ≤ ((numSteps q : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hT1 (by norm_num)
  have h48 : 48 * ((numSteps q : ℝ) + 1) ≤ Real.sqrt (2 ^ n) := by nlinarith
  -- every available set at a support point is large
  have hK : ∀ x : (QReg n × W) × Db (n / 2) G, ζ x ≠ 0 → ∀ (b : PClass n (n / 2)) (dir : Bool),
      Real.sqrt (2 ^ n) / 8 ≤ ((avail x.2 b dir).card : ℝ) := by
    intro x hx b dir
    have hA := L424.avail_card_ge hG.2 x.2 b dir
    have hA' : ((G.classEdges (n / 2) b.1).card : ℝ) ≤ ((avail x.2 b dir).card : ℝ) +
        2 * (edgeSize x.2.2 : ℝ) + ((x.2.1.size : ℝ) + 4 * (edgeSize x.2.2 : ℝ)) := by
      exact_mod_cast hA
    have hs' : (x.2.1.size : ℝ) + (edgeSize x.2.2 : ℝ) ≤ (numSteps q : ℝ) + 1 := by
      exact_mod_cast (hsupp x hx).1
    have hc := hclass b.1 b.2
    have he0 : (0 : ℝ) ≤ (edgeSize x.2.2 : ℝ) := Nat.cast_nonneg _
    have hl0 : (0 : ℝ) ≤ (x.2.1.size : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hrec : ∀ x : (QReg n × W) × Db (n / 2) G, ζ x ≠ 0 → (ρ.2.1, ρ.2.2) ∈ recs x.2.2 := by
    intro x hx
    by_contra hn'
    apply hx
    rw [← hρζ]
    unfold projRho
    rw [L424.diagProj_apply, if_neg hn']
  have hcoef : ∀ x, ζ x ≠ 0 →
      ‖(liftOracle (W := W) (pCedgFresh (n / 2) G) (WeldedPath.ket x)) x - 1‖ ≤
        8 / Real.sqrt (2 ^ n) := by
    intro x hx
    obtain ⟨_, hcol, hinv⟩ := hsupp x hx
    have := L424.coeff_bound hG ρ hρ x (hrec x hx) hcol hinv (Real.sqrt (2 ^ n) / 8)
      (by positivity) (hK x hx)
    rwa [one_div_div] at this
  have hsingle : ∀ x, ζ x ≠ 0 →
      projRho (n / 2) G W ρ (liftOracle (W := W) (pCedgFresh (n / 2) G) (WeldedPath.ket x)) =
        ((liftOracle (W := W) (pCedgFresh (n / 2) G) (WeldedPath.ket x)) x) • WeldedPath.ket x := by
    intro x hx
    obtain ⟨_, hcol, hinv⟩ := hsupp x hx
    have hS := L424.proj_V_single hG ρ hρ x (hrec x hx) hcol hinv
    rw [L424.vec_of_Supp_single _ x hS]
    congr 1
    unfold projRho
    rw [L424.diagProj_apply, if_pos (hrec x hx)]
  have hexp : projRho (n / 2) G W ρ (liftOracle (W := W) (pCedgFresh (n / 2) G) ζ) =
      ∑ x, ζ x • projRho (n / 2) G W ρ
        (liftOracle (W := W) (pCedgFresh (n / 2) G) (WeldedPath.ket x)) := by
    conv_lhs => rw [L424.vec_expand ζ]
    rw [map_sum, map_sum]
    simp only [map_smul]
  have hpt : ∀ y, ‖(((projRho (n / 2) G W ρ).comp ((liftOracle (pCedgFresh (n / 2) G)).comp
        (projRho (n / 2) G W ρ)) - 1) ζ) y‖ ≤ (8 / Real.sqrt (2 ^ n)) * ‖ζ y‖ := by
    intro y
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hρζ, hexp, PiLp.sub_apply,
      WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single y]
    · by_cases hy : ζ y = 0
      · simp [hy]
      · rw [hsingle y hy, PiLp.smul_apply, PiLp.smul_apply]
        simp only [WeldedPath.ket, PiLp.single_apply, if_true, smul_eq_mul, mul_one]
        rw [← mul_sub_one, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hcoef y hy) (norm_nonneg _)
    · intro x _ hxy
      by_cases hx : ζ x = 0
      · simp [hx]
      · rw [hsingle x hx, PiLp.smul_apply, PiLp.smul_apply]
        simp [WeldedPath.ket, PiLp.single_apply, hxy.symm]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hfin := L424.norm_le_of_pointwise _ ζ _ (by positivity) hpt
  calc _ ≤ (8 / Real.sqrt (2 ^ n)) * ‖ζ‖ := hfin
    _ = 8 * ‖ζ‖ / Real.sqrt (2 ^ n) := by ring
