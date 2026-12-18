-- Prove2me | solution 1 for WeldedTreeHard.lemma_4_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:08:09.978662+00:00
-- url     : https://prove2.me/submissions/258bf197-bcba-4c72-910a-31e99b15f50a

import Mathlib
import Definitions.hex_a8.hex_42.Def_WeldedTreeHard_Escape
import Theorems.hex_c6.hex_4f.Thm_WeldedTreeHard_observation_4_12
import Theorems.hex_05.hex_f3.Thm_WeldedTreeHard_lemma_4_13

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace L413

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

/-! ### Lemma 4.13: the block operators are isometries -/

lemma pCF_sub_apply' {X : Type*} [Fintype X] (u v w : Hil X) :
    (pCF u v - 1) w = (inner ℂ v w - inner ℂ u w) • (u - v) := by
  rw [pCF_sub_apply, smul_sub]
  rw [show (inner ℂ u w - inner ℂ v w) = -(inner ℂ v w - inner ℂ u w) by ring, neg_smul]
  abel

lemma blockOp_norm {X ι : Type*} [Fintype X] (S : Finset ι) (u v : ι → Hil X)
    (hu : ∀ i ∈ S, inner ℂ (u i) (u i) = 1) (hv : ∀ i ∈ S, inner ℂ (v i) (v i) = 1)
    (huv : ∀ i ∈ S, inner ℂ (u i) (v i) = 0)
    (horth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → inner ℂ (u i) (u j) = 0 ∧ inner ℂ (u i) (v j) = 0 ∧
      inner ℂ (v i) (u j) = 0 ∧ inner ℂ (v i) (v j) = 0) (w : Hil X) :
    ‖(1 + ∑ i ∈ S, (pCF (u i) (v i) - 1)) w‖ = ‖w‖ := by
  classical
  set c : ι → ℂ := fun i => inner ℂ (v i) w - inner ℂ (u i) w with hc
  set d : ι → Hil X := fun i => u i - v i with hdd
  have hP : (1 + ∑ i ∈ S, (pCF (u i) (v i) - 1)) w = w + ∑ i ∈ S, c i • d i := by
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.sum_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact pCF_sub_apply' _ _ _
  have hvu : ∀ i ∈ S, inner ℂ (v i) (u i) = 0 := by
    intro i hi; rw [← inner_conj_symm, huv i hi, map_zero]
  have hd : ∀ i ∈ S, ∀ j ∈ S, inner ℂ (d i) (d j) = if i = j then 2 else 0 := by
    intro i hi j hj
    simp only [hdd, inner_sub_left, inner_sub_right]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, hu i hi, hv i hi, huv i hi, hvu i hi]; ring
    · obtain ⟨h1, h2, h3, h4⟩ := horth i hi j hj hij
      rw [if_neg hij, h1, h2, h3, h4]; ring
  have hwd : ∀ i ∈ S, inner ℂ w (d i) = -(starRingEnd ℂ) (c i) := by
    intro i _
    simp only [hdd, hc, inner_sub_right, map_sub]
    rw [← inner_conj_symm w (u i), ← inner_conj_symm w (v i)]
    ring
  rw [hP]
  have h1 : inner ℂ w (∑ i ∈ S, c i • d i) = -∑ i ∈ S, ((Complex.normSq (c i) : ℝ) : ℂ) := by
    rw [inner_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_smul_right, hwd i hi, Complex.normSq_eq_conj_mul_self]
    ring
  have h2 : inner ℂ (∑ i ∈ S, c i • d i) (∑ i ∈ S, c i • d i) =
      ∑ i ∈ S, ((2 * Complex.normSq (c i) : ℝ) : ℂ) := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, hd i hi i hi, if_pos rfl,
        Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
      push_cast; ring
    · intro j hj hji
      rw [inner_smul_left, inner_smul_right, hd i hi j hj, if_neg (Ne.symm hji)]; ring
    · intro h; exact absurd hi h
  have key : ‖w + ∑ i ∈ S, c i • d i‖ ^ 2 = ‖w‖ ^ 2 := by
    have e1 : RCLike.re (-∑ i ∈ S, ((Complex.normSq (c i) : ℝ) : ℂ)) =
        -∑ i ∈ S, Complex.normSq (c i) := by
      rw [← Complex.ofReal_sum, ← Complex.ofReal_neg]; exact Complex.ofReal_re _
    have e2 : RCLike.re (∑ i ∈ S, ((2 * Complex.normSq (c i) : ℝ) : ℂ)) =
        ∑ i ∈ S, 2 * Complex.normSq (c i) := by
      rw [← Complex.ofReal_sum]; exact Complex.ofReal_re _
    rw [norm_add_sq (𝕜 := ℂ), h1]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (∑ i ∈ S, c i • d i), h2, e1, e2, ← Finset.mul_sum]
    ring
  have h0 : 0 ≤ ‖w + ∑ i ∈ S, c i • d i‖ := norm_nonneg _
  have h0' : 0 ≤ ‖w‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖w + ∑ i ∈ S, c i • d i‖ - ‖w‖), sq_nonneg (‖w + ∑ i ∈ S, c i • d i‖ + ‖w‖)]

lemma inner_ket_ket {X : Type*} [Fintype X] [DecidableEq X] (a b : X) :
    inner ℂ (WeldedPath.ket a) (WeldedPath.ket b) = if a = b then 1 else 0 := by
  rw [inner_ket_left]
  simp [WeldedPath.ket, PiLp.single_apply]

lemma inner_smul_sum_ket {X α β : Type*} [Fintype X] [DecidableEq X] (c d : ℂ) (A : Finset α)
    (B : Finset β) (g : α → X) (h : β → X) :
    inner ℂ (c • ∑ a ∈ A, WeldedPath.ket (g a)) (d • ∑ b ∈ B, WeldedPath.ket (h b)) =
      (starRingEnd ℂ) c * d * ∑ a ∈ A, ∑ b ∈ B, (if g a = h b then (1 : ℂ) else 0) := by
  rw [inner_smul_left, inner_smul_right, sum_inner]
  simp_rw [inner_sum, inner_ket_ket]
  ring

lemma inner_smul_sum_ket_ket {X α : Type*} [Fintype X] [DecidableEq X] (c : ℂ) (A : Finset α)
    (g : α → X) (z : X) :
    inner ℂ (c • ∑ a ∈ A, WeldedPath.ket (g a)) (WeldedPath.ket z) =
      (starRingEnd ℂ) c * ∑ a ∈ A, (if g a = z then (1 : ℂ) else 0) := by
  rw [inner_smul_left, sum_inner]
  simp_rw [inner_ket_ket]

lemma inner_ket_smul_sum_ket {X α : Type*} [Fintype X] [DecidableEq X] (c : ℂ) (A : Finset α)
    (g : α → X) (z : X) :
    inner ℂ (WeldedPath.ket z) (c • ∑ a ∈ A, WeldedPath.ket (g a)) =
      c * ∑ a ∈ A, (if z = g a then (1 : ℂ) else 0) := by
  rw [inner_smul_right, inner_sum]
  simp_rw [inner_ket_ket]

lemma addRec'_not_free {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (C0 : EdgeDb l G)
    (b : PClass n l) (e : ↥(G.classEdges l b.1)) (dir : Bool)
    (h0 : if dir then C0 b (edgeIdx l G b e) = none else (C0 b).symm (edgeIdx l G b e) = none)
    (f : ↥(G.classEdges l b.1)) (hf : f ∈ avail (L, C0) b dir) :
    ¬ (if dir then (if dir then addRec C0 b e f else addRec C0 b f e) b (edgeIdx l G b e) = none
        else ((if dir then addRec C0 b e f else addRec C0 b f e) b).symm (edgeIdx l G b e) =
          none) := by
  simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  cases dir
  · simp only [Bool.false_eq_true, if_false] at h0 hf ⊢
    unfold addRec
    rw [Function.update_self]
    have hpa : ((C0 b).addPair (edgeIdx l G b f) (edgeIdx l G b e)) (edgeIdx l G b f) =
        some (edgeIdx l G b e) := by
      rw [addPair_apply _ _ _ hf.1 h0, if_pos rfl]
    rw [((PEquiv.eq_some_iff _).2 hpa)]
    simp
  · simp only [if_true] at h0 hf ⊢
    unfold addRec
    rw [Function.update_self, addPair_apply _ _ _ h0 hf.2.1, if_pos rfl]
    simp

lemma addRec'_inj {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (C0 : EdgeDb l G)
    (b : PClass n l) (e : ↥(G.classEdges l b.1)) (dir : Bool)
    (h0 : if dir then C0 b (edgeIdx l G b e) = none else (C0 b).symm (edgeIdx l G b e) = none)
    (f1 f2 : ↥(G.classEdges l b.1)) (hf1 : f1 ∈ avail (L, C0) b dir)
    (h : (if dir then addRec C0 b e f1 else addRec C0 b f1 e) =
      (if dir then addRec C0 b e f2 else addRec C0 b f2 e)) : f1 = f2 := by
  have hnf := addRec'_not_free L C0 b e dir h0 f1 hf1
  cases dir
  · simp only [Bool.false_eq_true, if_false] at h0 hnf h
    have a1 := (addRec_false C0 _ b e f1 h0 hnf rfl).1
    have a2 := (addRec_false C0 _ b e f2 h0 hnf h.symm).1
    have e1 := ((PEquiv.eq_some_iff _).2 a1)
    rw [((PEquiv.eq_some_iff _).2 a2)] at e1
    exact (edgeIdx l G b).injective (Option.some_injective _ e1).symm
  · simp only [if_true] at h0 hnf h
    have a1 := (addRec_true C0 _ b e f1 h0 hnf rfl).1
    have a2 := (addRec_true C0 _ b e f2 h0 hnf h.symm).1
    rw [a1] at a2
    exact (edgeIdx l G b).injective (Option.some_injective _ a2)

lemma addRec'_base_eq {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (C0 C1 : EdgeDb l G)
    (b : PClass n l) (e : ↥(G.classEdges l b.1)) (dir : Bool)
    (h0 : if dir then C0 b (edgeIdx l G b e) = none else (C0 b).symm (edgeIdx l G b e) = none)
    (h1 : if dir then C1 b (edgeIdx l G b e) = none else (C1 b).symm (edgeIdx l G b e) = none)
    (f0 f1 : ↥(G.classEdges l b.1)) (hf0 : f0 ∈ avail (L, C0) b dir)
    (h : (if dir then addRec C0 b e f0 else addRec C0 b f0 e) =
      (if dir then addRec C1 b e f1 else addRec C1 b f1 e)) : C0 = C1 := by
  have hnf := addRec'_not_free L C0 b e dir h0 f0 hf0
  cases dir
  · simp only [Bool.false_eq_true, if_false] at h0 h1 hnf h
    obtain ⟨a1, a2, a3, a4⟩ := addRec_false C0 _ b e f0 h0 hnf rfl
    obtain ⟨c1, c2, c3, c4⟩ := addRec_false C1 _ b e f1 h1 hnf h.symm
    have hff : edgeIdx l G b f0 = edgeIdx l G b f1 := by
      have e1 := ((PEquiv.eq_some_iff _).2 a1)
      rw [((PEquiv.eq_some_iff _).2 c1)] at e1
      exact (Option.some_injective _ e1).symm
    rw [hff] at a2 a3
    exact eq_of_char C0 C1 _ b _ a2 a3 a4 c2 c3 c4
  · simp only [if_true] at h0 h1 hnf h
    obtain ⟨_, a3, a4⟩ := addRec_true C0 _ b e f0 h0 hnf rfl
    obtain ⟨_, c3, c4⟩ := addRec_true C1 _ b e f1 h1 hnf h.symm
    exact eq_of_char C0 C1 _ b _ h0 a3 a4 h1 c3 c4

lemma pCfreshOp_norm {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (b : PClass n l)
    (e : ↥(G.classEdges l b.1)) (dir : Bool) (w : Hil (EdgeDb l G)) :
    ‖pCfreshOp L b e dir w‖ = ‖w‖ := by
  classical
  have hnot : ∀ C0 C1 : EdgeDb l G,
      (if dir then C0 b (edgeIdx l G b e) = none else (C0 b).symm (edgeIdx l G b e) = none) →
      (if dir then C1 b (edgeIdx l G b e) = none else (C1 b).symm (edgeIdx l G b e) = none) →
      ∀ f ∈ avail (L, C0) b dir, (if dir then addRec C0 b e f else addRec C0 b f e) ≠ C1 := by
    intro C0 C1 h0 h1 f hf heq
    have hnf := addRec'_not_free L C0 b e dir h0 f hf
    rw [heq] at hnf
    exact hnf h1
  unfold pCfreshOp
  apply blockOp_norm
  · intro C0 hC0
    rw [Finset.mem_filter] at hC0
    obtain ⟨_, h0, hne⟩ := hC0
    unfold plusFresh
    rw [inner_smul_sum_ket]
    have hsum : ∑ f ∈ avail (L, C0) b dir, ∑ f' ∈ avail (L, C0) b dir,
        (if (if dir then addRec C0 b e f else addRec C0 b f e) =
          (if dir then addRec C0 b e f' else addRec C0 b f' e) then (1 : ℂ) else 0) =
        ((avail (L, C0) b dir).card : ℂ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro f hf
      rw [Finset.sum_eq_single f]
      · simp
      · intro f' _ hf'
        rw [if_neg]
        intro h
        exact hf' (addRec'_inj L C0 b e dir h0 f f' hf h).symm
      · intro h; exact absurd hf h
    rw [hsum, ← Complex.normSq_eq_conj_mul_self]
    have hm : (0 : ℝ) < ((avail (L, C0) b dir).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt hm.le]
    have hc : ((avail (L, C0) b dir).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
    push_cast
    field_simp
  · intro C0 _
    rw [inner_ket_ket, if_pos rfl]
  · intro C0 hC0
    rw [Finset.mem_filter] at hC0
    obtain ⟨_, h0, _⟩ := hC0
    unfold plusFresh
    rw [inner_smul_sum_ket_ket]
    rw [Finset.sum_eq_zero, mul_zero]
    intro f hf
    rw [if_neg (hnot C0 C0 h0 h0 f hf)]
  · intro C0 hC0 C1 hC1 hne
    rw [Finset.mem_filter] at hC0 hC1
    obtain ⟨_, h0, _⟩ := hC0
    obtain ⟨_, h1, _⟩ := hC1
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold plusFresh
      rw [inner_smul_sum_ket, Finset.sum_eq_zero, mul_zero]
      intro f hf
      rw [Finset.sum_eq_zero]
      intro f' _
      rw [if_neg]
      intro h
      exact hne (addRec'_base_eq L C0 C1 b e dir h0 h1 f f' hf h)
    · unfold plusFresh
      rw [inner_smul_sum_ket_ket, Finset.sum_eq_zero, mul_zero]
      intro f hf
      rw [if_neg (hnot C0 C1 h0 h1 f hf)]
    · unfold plusFresh
      rw [inner_ket_smul_sum_ket, Finset.sum_eq_zero, mul_zero]
      intro f hf
      rw [if_neg (fun h => hnot C1 C0 h1 h0 f hf h.symm)]
    · rw [inner_ket_ket, if_neg hne]

/-! ### Controlled operators -/

lemma sum_smul_ket_apply {X : Type*} [Fintype X] [DecidableEq X] (c : X → ℂ) (y : X) :
    (∑ x : X, c x • WeldedPath.ket x) y = c y := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WeldedPath.ket, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma controlled_norm {X K Y : Type*} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]
    [Fintype Y] [DecidableEq Y] (e : X ≃ K × Y) (T : Hil X →L[ℂ] Hil X) (P : K → (Hil Y →L[ℂ] Hil Y))
    (hP : ∀ k w, ‖P k w‖ = ‖w‖)
    (hT : ∀ x x', (T (WeldedPath.ket x)) x' =
      if (e x').1 = (e x).1 then (P (e x).1 (WeldedPath.ket (e x).2)) (e x').2 else 0)
    (ψ : Hil X) : ‖T ψ‖ = ‖ψ‖ := by
  classical
  set φ : K → Hil Y := fun k => ∑ y : Y, ψ (e.symm (k, y)) • WeldedPath.ket y with hφ
  have hcoord : ∀ x', (T ψ) x' = (P (e x').1 (φ (e x').1)) (e x').2 := by
    intro x'
    conv_lhs => rw [vec_expand ψ]
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul, hT]
    rw [hφ]
    simp only
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_eq_single (e x').1]
    · apply Finset.sum_congr rfl
      intro y _
      simp
    · intro k _ hk
      apply Finset.sum_eq_zero
      intro y _
      simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hnormsq : ‖T ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Equiv.sum_comp e.symm (fun x => ‖(T ψ) x‖ ^ 2),
      ← Equiv.sum_comp e.symm (fun x => ‖ψ x‖ ^ 2), Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k _
    have h1 : ∀ y, (T ψ) (e.symm (k, y)) = (P k (φ k)) y := by
      intro y; rw [hcoord]; simp
    simp_rw [h1]
    rw [← EuclideanSpace.norm_sq_eq, hP, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro y _
    rw [hφ]
    simp only
    rw [sum_smul_ket_apply]
  have h0 := norm_nonneg (T ψ)
  have h0' := norm_nonneg ψ
  nlinarith [sq_nonneg (‖T ψ‖ - ‖ψ‖), sq_nonneg (‖T ψ‖ + ‖ψ‖)]

lemma partImg_apply_not_mem {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    (T : Hil A →L[ℂ] Hil A) (a : A) (set : A → X) (z : X) (hz : ∀ a', set a' ≠ z) :
    (partImg T a set) z = 0 := by
  unfold partImg
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro a' _
  simp [WeldedPath.ket, PiLp.single_apply, Ne.symm (hz a')]

lemma liftOracle_ket_apply {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W]
    (O : Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G)) (x x' : (QReg n × W) × Db l G) :
    (liftOracle (W := W) O (WeldedPath.ket x)) x' =
      if x'.1.2 = x.1.2 then (O (WeldedPath.ket (x.1.1, x.2))) (x'.1.1, x'.2) else 0 := by
  unfold liftOracle
  rw [ofBasis_ket]
  have hinj : Function.Injective (fun q : QReg n × Db l G => ((q.1, x.1.2), q.2)) := by
    intro q1 q2 h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 h.2
  obtain ⟨⟨q', w'⟩, I'⟩ := x'
  by_cases h : w' = x.1.2
  · subst h
    rw [if_pos rfl]
    exact partImg_apply_set O (x.1.1, x.2) _ hinj (q', I')
  · rw [if_neg h]
    apply partImg_apply_not_mem
    intro a' ha'
    apply h
    simp only [Prod.mk.injEq] at ha'
    exact ha'.1.2.symm

lemma liftOracle_norm {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W]
    (O : Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G)) (hO : ∀ φ, ‖O φ‖ = ‖φ‖)
    (ψ : Hil ((QReg n × W) × Db l G)) : ‖liftOracle (W := W) O ψ‖ = ‖ψ‖ := by
  let e : (QReg n × W) × Db l G ≃ W × (QReg n × Db l G) :=
    { toFun := fun x => (x.1.2, (x.1.1, x.2))
      invFun := fun z => ((z.2.1, z.1), z.2.2)
      left_inv := fun x => rfl
      right_inv := fun z => rfl }
  apply controlled_norm e (liftOracle O) (fun _ => O) (fun _ w => hO w)
  intro x x'
  rw [liftOracle_ket_apply]
  rfl

/-- The edge operator applied in the fiber of `(q, L)`. -/
noncomputable def edgeOp {l : ℕ} {G : WeldedInstance n} (k : QReg n × LabelDb n) :
    Hil (EdgeDb l G) →L[ℂ] Hil (EdgeDb l G) :=
  match eSlot l G k.1 k.2 with
  | none => 1
  | some ⟨b, e', t⟩ => pCfreshOp k.2 b e' t

lemma edgeOp_norm {l : ℕ} {G : WeldedInstance n} (k : QReg n × LabelDb n) (w : Hil (EdgeDb l G)) :
    ‖edgeOp (l := l) (G := G) k w‖ = ‖w‖ := by
  unfold edgeOp
  rcases eSlot l G k.1 k.2 with _ | ⟨b, e', t⟩
  · simp
  · exact pCfreshOp_norm _ _ _ _ _

lemma pCedgFresh_some_vec {l : ℕ} {G : WeldedInstance n} (p : QReg n × Db l G) (b : PClass n l)
    (e' : ↥(G.classEdges l b.1)) (t : Bool) (hs : eSlot l G p.1 p.2.1 = some ⟨b, e', t⟩) :
    pCedgFresh l G (WeldedPath.ket p) =
      partImg (pCfreshOp p.2.1 b e' t) p.2.2 (fun C' => (p.1, (p.2.1, C'))) := by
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

lemma pCedgFresh_ket_apply {l : ℕ} {G : WeldedInstance n} (p p' : QReg n × Db l G) :
    (pCedgFresh l G (WeldedPath.ket p)) p' =
      if (p'.1, p'.2.1) = (p.1, p.2.1) then
        (edgeOp (l := l) (G := G) (p.1, p.2.1) (WeldedPath.ket p.2.2)) p'.2.2 else 0 := by
  have hinj : ∀ (q : QReg n) (L : LabelDb n),
      Function.Injective (fun C'' : EdgeDb l G => (q, (L, C''))) := by
    intro q L C1 C2 h; simp only [Prod.mk.injEq] at h; exact h.2.2
  obtain ⟨q', L', C'⟩ := p'
  rcases hs : eSlot l G p.1 p.2.1 with _ | ⟨b, e', t⟩
  · rw [pCedgFresh_none p hs]
    have h1 : edgeOp (l := l) (G := G) (p.1, p.2.1) = 1 := by simp only [edgeOp, hs]
    rw [h1, ContinuousLinearMap.one_apply]
    simp only [WeldedPath.ket, PiLp.single_apply]
    by_cases h2 : (q', L') = (p.1, p.2.1)
    · rw [if_pos h2]
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      by_cases h3 : C' = p.2.2
      · subst h3; simp
      · have : (p.1, (p.2.1, C')) ≠ p := by
          intro h; apply h3; rw [← h]
        simp [this, h3]
    · rw [if_neg h2]
      have : (q', (L', C')) ≠ p := by
        intro h; apply h2; rw [← h]
      simp [this]
  · rw [pCedgFresh_some_vec p b e' t hs]
    have h1 : edgeOp (l := l) (G := G) (p.1, p.2.1) = pCfreshOp p.2.1 b e' t := by
      simp only [edgeOp, hs]
    rw [h1]
    by_cases h2 : (q', L') = (p.1, p.2.1)
    · rw [if_pos h2]
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact partImg_apply_set _ _ _ (hinj p.1 p.2.1) C'
    · rw [if_neg h2]
      apply partImg_apply_not_mem
      intro C'' hC''
      apply h2
      simp only [Prod.mk.injEq] at hC'' ⊢
      exact ⟨hC''.1.symm, hC''.2.1.symm⟩

lemma pCedgFresh_norm {l : ℕ} {G : WeldedInstance n} (φ : Hil (QReg n × Db l G)) :
    ‖pCedgFresh l G φ‖ = ‖φ‖ := by
  apply controlled_norm ((Equiv.prodAssoc _ _ _).symm) (pCedgFresh l G)
    (fun k => edgeOp (l := l) (G := G) k) (fun k w => edgeOp_norm k w)
  intro x x'
  rw [pCedgFresh_ket_apply]
  rfl

lemma slot_rec2 {l : ℕ} {G : WeldedInstance n} (hG : G.IsValid) (ρ : Fin 3 × Edge × Edge)
    (hρ : ρ ∈ weldRecords l G) (q : QReg n) (L : LabelDb n) (hcol : q.1.2 = ρ.1)
    (hinv : invL L (bitsToNat q.1.1) = some ρ.2.1.tail ∨
      invL L (bitsToNat q.1.1) = some (ρ.2.2.head n))
    (b : PClass n l) (e' : ↥(G.classEdges l b.1)) (t : Bool)
    (hs : eSlot l G q L = some ⟨b, e', t⟩) :
    ∃ g : ↥(G.classEdges l b.1),
      (if t then e'.1 = ρ.2.1 ∧ g.1 = ρ.2.2 else e'.1 = ρ.2.2 ∧ g.1 = ρ.2.1) ∧
      ∀ C : EdgeDb l G, (ρ.2.1, ρ.2.2) ∈ recs C →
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
      refine ⟨⟨ρ.2.2, hf'⟩, by rw [htt, if_pos rfl]; exact ⟨he'e, rfl⟩, fun C hC => ?_⟩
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
      refine ⟨⟨ρ.2.1, he'⟩, by rw [htf]; simp only [Bool.false_eq_true, if_false]; first | exact ⟨he'f, rfl⟩ | exact ⟨he'f, trivial⟩,
        fun C hC => ?_⟩
      rw [htf]
      simp only [Bool.false_eq_true, if_false]
      apply mem_recs_iff C b ⟨ρ.2.1, he'⟩ e'
      rw [he'f]; exact hC


lemma mem_recs_unpack {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) (θ : Edge × Edge)
    (h : θ ∈ recs C) :
    ∃ (b : PClass n l) (i j : Fin (classSize l G b)), C b i = some j ∧
      θ = (((edgeIdx l G b).symm i).1, ((edgeIdx l G b).symm j).1) := by
  simp only [recs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product] at h
  obtain ⟨b, ⟨i, j⟩, hij, hθ⟩ := h
  exact ⟨b, i, j, hij, hθ.symm⟩

lemma mem_recs_pack {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) (b : PClass n l)
    (i j : Fin (classSize l G b)) (h : C b i = some j) :
    (((edgeIdx l G b).symm i).1, ((edgeIdx l G b).symm j).1) ∈ recs C := by
  simp only [recs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product]
  exact ⟨b, (i, j), h, rfl⟩

lemma recs_sub_of_edgeEq {l : ℕ} {G : WeldedInstance n} (b : PClass n l)
    (e' : ↥(G.classEdges l b.1)) (t : Bool) (C C' : EdgeDb l G) (h : EdgeEq b e' t C C')
    (g : ↥(G.classEdges l b.1))
    (hC' : if t then C' b (edgeIdx l G b e') = some (edgeIdx l G b g)
      else C' b (edgeIdx l G b g) = some (edgeIdx l G b e'))
    (θ : Edge × Edge) (hθ : θ ∈ recs C') (hne : θ ≠ (if t then (e'.1, g.1) else (g.1, e'.1))) :
    θ ∈ recs C := by
  obtain ⟨b'', i, j, hij, rfl⟩ := mem_recs_unpack C' θ hθ
  by_cases hb : b'' = b
  · subst hb
    obtain ⟨_, h2⟩ := h
    cases t
    · simp only [Bool.false_eq_true, if_false] at h2 hC' hne
      by_cases hj : j = edgeIdx l G b'' e'
      · exfalso
        apply hne
        have hi : i = edgeIdx l G b'' g := by
          rw [hj] at hij
          have e1 := ((PEquiv.eq_some_iff _).2 hij)
          rw [((PEquiv.eq_some_iff _).2 hC')] at e1
          exact (Option.some_injective _ e1).symm
        rw [hi, hj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      · apply mem_recs_pack
        have h3 := h2 i
        unfold offIm at h3
        have hne' : ¬ C' b'' i = some (edgeIdx l G b'' e') := by
          rw [hij]; intro h4; exact hj (Option.some_injective _ h4)
        rw [if_neg hne', hij] at h3
        split_ifs at h3 with h5
        all_goals first | exact h3 | exact absurd h3 (by simp)
    · simp only [if_true] at h2 hC' hne
      by_cases hi : i = edgeIdx l G b'' e'
      · exfalso
        apply hne
        have hj : j = edgeIdx l G b'' g := by
          rw [hi, hC'] at hij
          exact (Option.some_injective _ hij).symm
        rw [hi, hj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      · apply mem_recs_pack
        rw [h2 i hi]; exact hij
  · apply mem_recs_pack
    rw [h.1 b'' hb]; exact hij

/-! ### The direction operators `A^σ_{ρ,t}` -/

/-- The output condition of `A^σ_{ρ,t}` at the basis state `y`. -/
def Zc {l : ℕ} {G : WeldedInstance n} {W : Type*} (ρ : Fin 3 × Edge × Edge) (σ : Bool)
    (y : (QReg n × W) × Db l G) : Prop :=
  (ρ.2.1, ρ.2.2) ∈ recs y.2.2 ∧ y.1.1.1.2 = ρ.1 ∧
    invL y.2.1 (bitsToNat y.1.1.1.1) = some (if σ then ρ.2.1.tail else ρ.2.2.head n)

lemma DC_iff {l : ℕ} {G : WeldedInstance n} (hG : G.IsValid) {W : Type} [Fintype W]
    [DecidableEq W] (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords l G) (σ : Bool)
    (x y : (QReg n × W) × Db l G)
    (hV : (liftOracle (W := W) (pCedgFresh l G) (WeldedPath.ket x)) y ≠ 0) :
    DirCond l G ρ σ x y ↔ (Zc ρ σ y ∧ x ≠ y) := by
  have hrel : y.1.2 = x.1.2 ∧ Redge (x.1.1, x.2) (y.1.1, y.2) := by
    by_contra hn
    exact hV (liftOracle_rel' (pCedgFresh l G) pCedgFresh_rel' x y hn)
  obtain ⟨h1, h2, h3, h4⟩ := hrel
  dsimp only at h1 h2 h3 h4
  have hx1 : x.1 = y.1 := Prod.ext h2.symm h1.symm
  constructor
  · rintro ⟨d1, d2, d3, d4, d5, d6, d7⟩
    refine ⟨⟨d4, ?_, ?_⟩, ?_⟩
    · rw [← hx1]; exact d6
    · rw [← hx1, ← d2]; exact d7
    · intro hxy; rw [hxy] at d3; exact d3 d4
  · rintro ⟨⟨z1, z2, z3⟩, hxy⟩
    have hcolx : x.1.1.1.2 = ρ.1 := by rw [hx1]; exact z2
    have hinvx : invL x.2.1 (bitsToNat x.1.1.1.1) = some ρ.2.1.tail ∨
        invL x.2.1 (bitsToNat x.1.1.1.1) = some (ρ.2.2.head n) := by
      rw [hx1, ← h3]
      cases σ
      · right; simpa using z3
      · left; simpa using z3
    rcases hs : eSlot l G x.1.1 x.2.1 with _ | ⟨b, e', t⟩
    · rw [hs] at h4
      exfalso; apply hxy
      have h5 : x.2.2 = y.2.2 := h4
      exact Prod.ext hx1 (Prod.ext h3.symm h5)
    · rw [hs] at h4
      have h4' : EdgeEq b e' t x.2.2 y.2.2 := h4
      obtain ⟨g, hid, hg⟩ := slot_rec2 hG ρ hρ x.1.1 x.2.1 hcolx hinvx b e' t hs
      have hρx : (ρ.2.1, ρ.2.2) ∉ recs x.2.2 := by
        intro hin
        apply hxy
        have h5 := edgeEq_eq_of_rec b e' t x.2.2 y.2.2 h4' g (hg _ hin) (hg _ z1)
        exact Prod.ext hx1 (Prod.ext h3.symm h5)
      have hpair : (if t then (e'.1, g.1) else (g.1, e'.1)) = (ρ.2.1, ρ.2.2) := by
        cases t
        · simp only [Bool.false_eq_true, if_false] at hid ⊢; rw [hid.1, hid.2]
        · simp only [if_true] at hid ⊢; rw [hid.1, hid.2]
      refine ⟨hx1, h3.symm, hρx, z1, ?_, hcolx, ?_⟩
      · ext θ
        constructor
        · intro hθ
          rw [Finset.mem_insert]
          by_cases hθρ : θ = (ρ.2.1, ρ.2.2)
          · left; exact hθρ
          · right
            rw [Finset.mem_inter]
            exact ⟨recs_sub_of_edgeEq b e' t x.2.2 y.2.2 h4' g (hg _ z1) θ hθ
              (by rw [hpair]; exact hθρ), hθ⟩
        · intro hθ
          rw [Finset.mem_insert, Finset.mem_inter] at hθ
          rcases hθ with hθ | hθ
          · rw [hθ]; exact z1
          · exact hθ.2
      · rw [hx1, ← h3]; exact z3

lemma edge_stepV {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W] {q : ℕ}
    (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) (t : ℕ)
    (hedge : 1 ≤ t ∧ ((t - 1) % 8 = 2 ∨ (t - 1) % 8 = 6)) :
    stepV l G A t = liftOracle (pCedgFresh l G) := by
  unfold stepV
  rw [if_neg (by omega), if_neg (by omega)]
  unfold freshPrim
  rw [if_neg (by omega), if_pos hedge.2]

open Classical in
lemma Adir_apply {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W] {q : ℕ}
    (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (ρ : Fin 3 × Edge × Edge) (σ : Bool) (t : ℕ) (x y : (QReg n × W) × Db l G) :
    (Adir l G A ρ σ t (WeldedPath.ket x)) y =
      if 1 ≤ t ∧ ((t - 1) % 8 = 2 ∨ (t - 1) % 8 = 6) then
        (if DirCond l G ρ σ x y then (stepV l G A t (WeldedPath.ket x)) y else 0) else 0 := by
  unfold Adir
  split_ifs with h1 h2
  · rw [ofBasis_ket, sum_smul_ket_apply, if_pos h2, inner_ket_left]
  · rw [ofBasis_ket, sum_smul_ket_apply, if_neg h2]
  · simp

lemma lin_apply {X : Type*} [Fintype X] [DecidableEq X] (T : Hil X →L[ℂ] Hil X) (ψ : Hil X)
    (y : X) : (T ψ) y = ∑ x, ψ x * (T (WeldedPath.ket x)) y := by
  conv_lhs => rw [vec_expand ψ]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul]

open Classical in
lemma Adir_term {l : ℕ} {G : WeldedInstance n} (hG : G.IsValid) {W : Type} [Fintype W]
    [DecidableEq W] {q : ℕ} (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords l G) (σ : Bool) (t : ℕ)
    (hedge : 1 ≤ t ∧ ((t - 1) % 8 = 2 ∨ (t - 1) % 8 = 6)) (x y : (QReg n × W) × Db l G) :
    (Adir l G A ρ σ t (WeldedPath.ket x)) y =
      if Zc ρ σ y ∧ x ≠ y then
        (liftOracle (W := W) (pCedgFresh l G) (WeldedPath.ket x)) y else 0 := by
  classical
  rw [Adir_apply, if_pos hedge, edge_stepV A t hedge]
  by_cases hV : (liftOracle (W := W) (pCedgFresh l G) (WeldedPath.ket x)) y = 0
  · rw [hV]; simp
  · have := DC_iff hG ρ hρ σ x y hV
    by_cases hd : DirCond l G ρ σ x y
    · rw [if_pos hd, if_pos (this.1 hd)]
    · rw [if_neg hd, if_neg (fun h => hd (this.2 h))]

open Classical in
lemma Adir_vec {l : ℕ} {G : WeldedInstance n} (hG : G.IsValid) {W : Type} [Fintype W]
    [DecidableEq W] {q : ℕ} (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords l G) (σ : Bool) (t : ℕ)
    (hedge : 1 ≤ t ∧ ((t - 1) % 8 = 2 ∨ (t - 1) % 8 = 6)) (ψ : Hil ((QReg n × W) × Db l G))
    (y : (QReg n × W) × Db l G) :
    (Adir l G A ρ σ t ψ) y =
      if Zc ρ σ y then
        (liftOracle (W := W) (pCedgFresh l G) ψ) y -
          (liftOracle (W := W) (pCedgFresh l G) (WeldedPath.ket y)) y * ψ y
      else 0 := by
  rw [lin_apply, lin_apply (liftOracle (W := W) (pCedgFresh l G)) ψ y]
  simp_rw [Adir_term hG A ρ hρ σ t hedge]
  split_ifs with hz
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ y),
      ← Finset.sum_erase_add (Finset.univ) _ (Finset.mem_univ y)]
    rw [if_neg (fun h => h.2 rfl)]
    have h1 : ∑ x ∈ Finset.univ.erase y, ψ x * (if Zc ρ σ y ∧ x ≠ y then
          (liftOracle (W := W) (pCedgFresh l G) (WeldedPath.ket x)) y else 0) =
        ∑ x ∈ Finset.univ.erase y, ψ x *
          (liftOracle (W := W) (pCedgFresh l G) (WeldedPath.ket x)) y := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [if_pos ⟨hz, Finset.ne_of_mem_erase hx⟩]
    rw [h1]; ring
  · apply Finset.sum_eq_zero
    intro x _
    rw [if_neg (fun h => hz h.1), mul_zero]

lemma wld_mem_BEdge (l : ℕ) (α : Fin 3) : EdgeClass.wld α ∈ BEdge n l := by
  unfold BEdge
  apply Finset.mem_union_right
  exact Finset.mem_image_of_mem _ (Finset.mem_univ α)

lemma Zc_unique {l : ℕ} {G : WeldedInstance n} (hG : G.IsValid) {W : Type*}
    (y : (QReg n × W) × Db l G) (ρ ρ' : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords l G)
    (hρ' : ρ' ∈ weldRecords l G) (σ σ' : Bool) (h : Zc ρ σ y) (h' : Zc ρ' σ' y) :
    ρ = ρ' ∧ σ = σ' := by
  obtain ⟨r1, c1, i1⟩ := h
  obtain ⟨r2, c2, i2⟩ := h'
  have hα : ρ.1 = ρ'.1 := c1.symm.trans c2
  obtain ⟨he1, hf1⟩ := rho_classes ρ hρ
  obtain ⟨he2, hf2⟩ := rho_classes ρ' hρ'
  rw [← hα] at he2 hf2
  have hend : (if σ then ρ.2.1.tail else ρ.2.2.head n) =
      (if σ' then ρ'.2.1.tail else ρ'.2.2.head n) :=
    Option.some_injective _ (i1.symm.trans i2)
  let b : PClass n l := ⟨EdgeClass.wld ρ.1, wld_mem_BEdge l ρ.1⟩
  have key_color : ∀ e ∈ G.classEdges l (EdgeClass.wld ρ.1), G.color e = ρ.1 :=
    fun e he => color_of_wld G ρ.1 e he
  have edges_mem : ∀ e ∈ G.classEdges l (EdgeClass.wld ρ.1), e ∈ G.edges :=
    fun e he => (Finset.mem_filter.1 he).1
  have same : ∀ e1 ∈ G.classEdges l (EdgeClass.wld ρ.1), ∀ e2 ∈ G.classEdges l (EdgeClass.wld ρ.1),
      ∀ v, e1.Incident n v → e2.Incident n v → e1 = e2 := by
    intro e1 h1 e2 h2 v hv1 hv2
    by_contra hne
    exact hG.2 e1 (edges_mem e1 h1) e2 (edges_mem e2 h2) hne ⟨v, hv1, hv2⟩
      (by rw [key_color e1 h1, key_color e2 h2])
  have tail_col : ∀ e ∈ G.classEdges l (EdgeClass.wld ρ.1), col n e.tail = n := by
    intro e he
    obtain ⟨u, w, rfl, huw⟩ := wld_weld G ρ.1 e he
    exact (hG.1.1 _ huw).2.1
  have head_col : ∀ e ∈ G.classEdges l (EdgeClass.wld ρ.1), col n (e.head n) = n + 1 := by
    intro e he
    obtain ⟨u, w, rfl, huw⟩ := wld_weld G ρ.1 e he
    exact (hG.1.1 _ huw).2.2.2
  have rec1 := mem_recs_iff y.2.2 b ⟨ρ.2.1, he1⟩ ⟨ρ.2.2, hf1⟩ r1
  have rec2 := mem_recs_iff y.2.2 b ⟨ρ'.2.1, he2⟩ ⟨ρ'.2.2, hf2⟩ r2
  cases σ <;> cases σ'
  · simp only [Bool.false_eq_true, if_false] at hend
    have hff : ρ.2.2 = ρ'.2.2 := same _ hf1 _ hf2 (ρ.2.2.head n) (Or.inr rfl) (Or.inr hend)
    have hee : ρ.2.1 = ρ'.2.1 := by
      have hf' : (⟨ρ.2.2, hf1⟩ : ↥(G.classEdges l b.1)) = ⟨ρ'.2.2, hf2⟩ := Subtype.ext hff
      rw [← hf'] at rec2
      have e1 := ((PEquiv.eq_some_iff _).2 rec1)
      rw [((PEquiv.eq_some_iff _).2 rec2)] at e1
      have h3 := (edgeIdx l G b).injective (Option.some_injective _ e1)
      exact (congrArg Subtype.val h3).symm
    exact ⟨Prod.ext hα (Prod.ext hee hff), rfl⟩
  · simp only [Bool.false_eq_true, if_false, if_true] at hend
    exfalso
    have h3 := head_col _ hf1
    rw [hend, tail_col _ he2] at h3
    omega
  · simp only [Bool.false_eq_true, if_false, if_true] at hend
    exfalso
    have h3 := tail_col _ he1
    rw [hend, head_col _ hf2] at h3
    omega
  · simp only [if_true] at hend
    have hee : ρ.2.1 = ρ'.2.1 := same _ he1 _ he2 ρ.2.1.tail (Or.inl rfl) (Or.inl hend)
    have hff : ρ.2.2 = ρ'.2.2 := by
      have he' : (⟨ρ.2.1, he1⟩ : ↥(G.classEdges l b.1)) = ⟨ρ'.2.1, he2⟩ := Subtype.ext hee
      rw [← he'] at rec2
      rw [rec1] at rec2
      have h3 := (edgeIdx l G b).injective (Option.some_injective _ rec2)
      exact congrArg Subtype.val h3
    exact ⟨Prod.ext hα (Prod.ext hee hff), rfl⟩

lemma coord_le_norm {X : Type*} [Fintype X] (v : Hil X) (y : X) : ‖v y‖ ≤ ‖v‖ := by
  have h2 : ‖v y‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ y)
  nlinarith [norm_nonneg (v y), norm_nonneg v]


/-! ### Extracted relations of the label compressions -/

lemma plusState_Supp {s : ℕ} (I : InjDb s) (x : Fin s) :
    Supp (EqOffDom x I) (plusState I x) := by
  unfold plusState
  apply Supp_smul
  apply Supp_sum
  intro y _
  exact Supp_ket _ (EqOffDom_addPair I x y)

lemma plusInv_Supp {s : ℕ} (I : InjDb s) (x : Fin s) :
    Supp (EqOffIm x I) (plusInv I x) := by
  unfold plusInv
  apply Supp_smul
  apply Supp_sum
  intro v _
  exact Supp_ket _ (EqOffIm_addPair I v x)

lemma pC_rel {s : ℕ} (x : Fin s) (L : InjDb s) :
    Supp (EqOffDom x L) (pC s x (WeldedPath.ket L)) := by
  unfold pC
  exact blockOp_Supp _ _ (EqOffDom x) (EqOffDom.refl x) (fun _ _ h => h.symm)
    (fun _ _ _ h1 h2 => h1.trans h2) (fun I _ => plusState_Supp I x) L

lemma pCinv_rel {s : ℕ} (x : Fin s) (L : InjDb s) :
    Supp (EqOffIm x L) (pCinv s x (WeldedPath.ket L)) := by
  unfold pCinv
  exact blockOp_Supp _ _ (EqOffIm x) (EqOffIm.refl x) (fun _ _ h => h.symm)
    (fun _ _ _ h1 h2 => h1.trans h2) (fun I _ => plusInv_Supp I x) L

/-- The label relation of an inverse-label step at the queried label `x`. -/
def LabRel (x : ℕ) (L L' : LabelDb n) : Prop :=
  match toIdx n x with
  | some i => EqOffIm i L L'
  | none => L = L'

/-- The relation of `pC^{inv}_lab`. -/
def Rinv {l : ℕ} {G : WeldedInstance n} (p p' : QReg n × Db l G) : Prop :=
  p'.1 = p.1 ∧ p'.2.2 = p.2.2 ∧ LabRel (bitsToNat p.1.1.1) p.2.1 p'.2.1

lemma pCinvLab_rel {l : ℕ} {G : WeldedInstance n} : HasRel (pCinvLab l G) Rinv := by
  intro p
  unfold pCinvLab
  rw [ofBasis_ket]
  rcases h : toIdx n (bitsToNat p.1.1.1) with _ | x
  · exact Supp_ket _ ⟨rfl, rfl, by simp only [LabRel, h]⟩
  · apply partImg_Supp
    intro L' hL'
    refine ⟨rfl, rfl, ?_⟩
    simp only [LabRel, h]
    by_contra hn
    apply hL'
    rw [inner_ket_left]
    exact pCinv_rel x p.2.1 L' hn

/-- The label slot written by the forward-label compression at `p`. -/
noncomputable def fSlot (l : ℕ) (G : WeldedInstance n) (p : QReg n × Db l G) :
    Option (Fin (labelBound n)) :=
  match sF l G (bitsToNat p.1.1.1) p.1.1.2 p.2.1 p.2.2 with
  | none => none
  | some w => if some w = invL p.2.1 (bitsToNat p.1.1.1) ∨ w = 0 then none else toIdx n w

/-- The label relation of a forward-label compression at the slot `s`. -/
def ForRel (s : Option (Fin (labelBound n))) (L L' : LabelDb n) : Prop :=
  match s with
  | none => L = L'
  | some i => EqOffDom i L L'

lemma ForRel.symm {s : Option (Fin (labelBound n))} {L L' : LabelDb n} (h : ForRel s L L') :
    ForRel s L' L := by
  rcases s with _ | i
  · exact (show L = L' from h).symm
  · exact (show EqOffDom i L L' from h).symm

/-- The relation of `pC^{for}_lab`. -/
def Rfor {l : ℕ} {G : WeldedInstance n} (p p' : QReg n × Db l G) : Prop :=
  p'.1 = p.1 ∧ p'.2.2 = p.2.2 ∧ ForRel (fSlot l G p) p.2.1 p'.2.1

lemma pCforLab_rel {l : ℕ} {G : WeldedInstance n} : HasRel (pCforLab l G) Rfor := by
  intro p
  unfold pCforLab
  rw [ofBasis_ket]
  simp only
  rcases h1 : sF l G (bitsToNat p.1.1.1) p.1.1.2 p.2.1 p.2.2 with _ | w
  · have hs : fSlot l G p = none := by unfold fSlot; rw [h1]
    exact Supp_ket _ ⟨rfl, rfl, by rw [hs]; rfl⟩
  · simp only
    by_cases hc : some w = invL p.2.1 (bitsToNat p.1.1.1) ∨ w = 0
    · rw [if_pos hc]
      have hs : fSlot l G p = none := by unfold fSlot; rw [h1]; dsimp only; exact if_pos hc
      exact Supp_ket _ ⟨rfl, rfl, by rw [hs]; rfl⟩
    · rw [if_neg hc]
      rcases h2 : toIdx n w with _ | i
      · have hs : fSlot l G p = none := by unfold fSlot; rw [h1]; dsimp only; rw [if_neg hc]; exact h2
        exact Supp_ket _ ⟨rfl, rfl, by rw [hs]; rfl⟩
      · have hs : fSlot l G p = some i := by unfold fSlot; rw [h1]; dsimp only; rw [if_neg hc]; exact h2
        apply partImg_Supp
        intro L' hL'
        refine ⟨rfl, rfl, ?_⟩
        rw [hs]
        show EqOffDom i p.2.1 L'
        by_contra hn
        apply hL'
        rw [inner_ket_left]
        exact pC_rel i p.2.1 L' hn

lemma toIdx_val {w : ℕ} {i : Fin (labelBound n)} (h : toIdx n w = some i) : i.1 + 1 = w := by
  unfold toIdx at h
  split_ifs at h with hw
  obtain rfl := Option.some.inj h
  show w - 1 + 1 = w
  omega

lemma invL_eqOffDom {L L' : LabelDb n} {i : Fin (labelBound n)} (h : EqOffDom i L L') (x v : ℕ)
    (hv : invL L x = some v) (hvi : v ≠ i.1 + 1) : invL L' x = some v := by
  unfold invL at hv ⊢
  by_cases hx : x = 0
  · rw [if_pos hx] at hv ⊢; exact hv
  · rw [if_neg hx] at hv ⊢
    rcases hj : toIdx n x with _ | j
    · rw [hj] at hv; exact absurd hv (by simp)
    · rw [hj, Option.bind_some] at hv
      rw [Option.bind_some]
      rcases hu : L.symm j with _ | u
      · rw [hu] at hv; exact absurd hv (by simp)
      · rw [hu, Option.map_some, Option.some.injEq] at hv
        have hLu : L u = some j := (L.eq_some_iff).1 hu
        have hui : u ≠ i := by
          intro hui; apply hvi; rw [← hv, hui]
        have hL'u : L' u = some j := by rw [← h u hui]; exact hLu
        rw [(L'.eq_some_iff).2 hL'u, Option.map_some, hv]

lemma fSlot_some {l : ℕ} {G : WeldedInstance n} {p : QReg n × Db l G} {i : Fin (labelBound n)}
    (hs : fSlot l G p = some i) :
    ∃ v, invL p.2.1 (bitsToNat p.1.1.1) = some v ∧ v ≠ i.1 + 1 := by
  unfold fSlot at hs
  rcases hw : sF l G (bitsToNat p.1.1.1) p.1.1.2 p.2.1 p.2.2 with _ | w
  · rw [hw] at hs; exact absurd hs (by simp)
  · rw [hw] at hs
    dsimp only at hs
    by_cases hc : some w = invL p.2.1 (bitsToNat p.1.1.1) ∨ w = 0
    · rw [if_pos hc] at hs; exact absurd hs (by simp)
    · rw [if_neg hc] at hs
      have hw' := hw
      unfold sF at hw'
      rcases hv : invL p.2.1 (bitsToNat p.1.1.1) with _ | v
      · rw [hv] at hw'; exact absurd hw' (by simp)
      · refine ⟨v, rfl, ?_⟩
        have hiw := toIdx_val hs
        intro hvi
        apply hc
        left
        rw [hv]
        congr 1
        omega

lemma fSlot_congr' {l : ℕ} {G : WeldedInstance n} {p p' : QReg n × Db l G} (h1 : p'.1.1 = p.1.1)
    (h2 : p'.2.2 = p.2.2)
    (h3 : invL p'.2.1 (bitsToNat p.1.1.1) = invL p.2.1 (bitsToNat p.1.1.1)) :
    fSlot l G p' = fSlot l G p := by
  unfold fSlot sF
  rw [h1, h2, h3]

lemma Rfor_fSlot {l : ℕ} {G : WeldedInstance n} {p p' : QReg n × Db l G} (h : Rfor p p') :
    fSlot l G p' = fSlot l G p := by
  obtain ⟨h1, h2, h3⟩ := h
  apply fSlot_congr' (by rw [h1]) h2
  rcases hs : fSlot l G p with _ | i
  · rw [hs] at h3
    have e : p.2.1 = p'.2.1 := h3
    rw [e]
  · rw [hs] at h3
    have e : EqOffDom i p.2.1 p'.2.1 := h3
    obtain ⟨v, hv, hvi⟩ := fSlot_some hs
    rw [hv, invL_eqOffDom e _ v hv hvi]

/-! ### Counting the free slots of an injective database -/

lemma sum_some_eq {s : ℕ} (o : Option (Fin s)) :
    ∑ y : Fin s, (if o = some y then (1 : ℕ) else 0) = if o.isSome then 1 else 0 := by
  cases o with
  | none => simp
  | some a => simp [Finset.sum_ite_eq]

lemma size_eq_symm {s : ℕ} (I : InjDb s) :
    (Finset.univ.filter fun y : Fin s => (I.symm y).isSome).card = I.size := by
  unfold InjDb.size
  rw [Finset.card_filter, Finset.card_filter]
  simp_rw [← sum_some_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [PEquiv.eq_some_iff]

lemma card_im_free {s : ℕ} (I : InjDb s) :
    (Finset.univ.filter fun y : Fin s => I.symm y = none).card = s - I.size := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin s))) (fun y : Fin s => (I.symm y).isSome)
  rw [size_eq_symm, Finset.card_univ, Fintype.card_fin] at h
  have e : (Finset.univ.filter fun y : Fin s => ¬ (I.symm y).isSome) =
      Finset.univ.filter fun y : Fin s => I.symm y = none := by
    apply Finset.filter_congr
    intro y _
    simp [Option.not_isSome_iff_eq_none]
  rw [e] at h
  omega

lemma card_dom_free {s : ℕ} (I : InjDb s) :
    (Finset.univ.filter fun v : Fin s => I v = none).card = s - I.size := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin s))) (fun v : Fin s => (I v).isSome)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have e : (Finset.univ.filter fun v : Fin s => ¬ (I v).isSome) =
      Finset.univ.filter fun v : Fin s => I v = none := by
    apply Finset.filter_congr
    intro y _
    simp [Option.not_isSome_iff_eq_none]
  rw [e] at h
  unfold InjDb.size
  omega

lemma size_lt_of_dom {s : ℕ} (I : InjDb s) (x : Fin s) (hx : I x = none) : I.size < s := by
  have h1 : (Finset.univ.filter fun v : Fin s => I v = none).card ≥ 1 :=
    Finset.card_pos.mpr ⟨x, by simp [hx]⟩
  have h2 := card_dom_free I
  have h3 : I.size ≤ s := by
    unfold InjDb.size
    exact (Finset.card_filter_le _ _).trans (by simp)
  omega

lemma size_lt_of_im {s : ℕ} (I : InjDb s) (x : Fin s) (hx : I.symm x = none) : I.size < s := by
  have h1 : (Finset.univ.filter fun v : Fin s => I.symm v = none).card ≥ 1 :=
    Finset.card_pos.mpr ⟨x, by simp [hx]⟩
  have h2 := card_im_free I
  have h3 : I.size ≤ s := by
    unfold InjDb.size
    exact (Finset.card_filter_le _ _).trans (by simp)
  omega

/-! ### Block operators of injective databases are isometries -/

lemma blockGen_norm {X Y : Type*} [Fintype X] [DecidableEq X]
    (S : Finset X) (F : X → Finset Y) (g : X → Y → X) (c : X → ℂ)
    (hc : ∀ I ∈ S, Complex.normSq (c I) * ((F I).card : ℝ) = 1)
    (hinj : ∀ I ∈ S, ∀ y ∈ F I, ∀ y' ∈ F I, g I y = g I y' → y = y')
    (hout : ∀ I ∈ S, ∀ y ∈ F I, ∀ I' ∈ S, g I y ≠ I')
    (hbase : ∀ I ∈ S, ∀ I' ∈ S, ∀ y ∈ F I, ∀ y' ∈ F I', g I y = g I' y' → I = I')
    (w : Hil X) :
    ‖(1 + ∑ I ∈ S, (pCF (c I • ∑ y ∈ F I, WeldedPath.ket (g I y)) (WeldedPath.ket I) - 1)) w‖ =
      ‖w‖ := by
  classical
  apply blockOp_norm
  · intro I hI
    rw [inner_smul_sum_ket]
    have hsum : ∑ y ∈ F I, ∑ y' ∈ F I, (if g I y = g I y' then (1 : ℂ) else 0) =
        ((F I).card : ℂ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' hy' hne
        rw [if_neg]
        intro h
        exact hne (hinj I hI y hy y' hy' h).symm
      · intro h; exact absurd hy h
    rw [hsum, ← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast hc I hI
  · intro I _
    rw [inner_ket_ket, if_pos rfl]
  · intro I hI
    rw [inner_smul_sum_ket_ket, Finset.sum_eq_zero, mul_zero]
    intro y hy
    rw [if_neg (hout I hI y hy I hI)]
  · intro I hI I' hI' hne
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [inner_smul_sum_ket, Finset.sum_eq_zero, mul_zero]
      intro y hy
      apply Finset.sum_eq_zero
      intro y' hy'
      rw [if_neg]
      intro h
      exact hne (hbase I hI I' hI' y hy y' hy' h)
    · rw [inner_smul_sum_ket_ket, Finset.sum_eq_zero, mul_zero]
      intro y hy
      rw [if_neg (hout I hI y hy I' hI')]
    · rw [inner_ket_smul_sum_ket, Finset.sum_eq_zero, mul_zero]
      intro y hy
      rw [if_neg (fun h => hout I' hI' y hy I hI h.symm)]
    · rw [inner_ket_ket, if_neg hne]

lemma normSq_coef {m : ℕ} (hm : 0 < m) :
    Complex.normSq (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) * (m : ℝ) = 1 := by
  rw [Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp

lemma pC_norm {s : ℕ} (x : Fin s) (w : Hil (InjDb s)) : ‖pC s x w‖ = ‖w‖ := by
  classical
  unfold pC plusState
  have key := blockGen_norm (Finset.univ.filter (fun I : InjDb s => I x = none))
    (fun I => Finset.univ.filter (fun y => I.symm y = none)) (fun I y => I.addPair x y)
    (fun I => (((Real.sqrt ((s - I.size : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) ?_ ?_ ?_ ?_ w
  · simpa only [Complex.ofReal_inv] using key
  · intro I hI
    rw [Finset.mem_filter] at hI
    rw [card_im_free]
    exact normSq_coef (by have := size_lt_of_dom I x hI.2; omega)
  · intro I hI y hy y' hy' h
    rw [Finset.mem_filter] at hI hy hy'
    have h1 := congrArg (fun J : InjDb s => J x) h
    simp only [addPair_apply I x y hI.2 hy.2, addPair_apply I x y' hI.2 hy'.2, if_pos rfl,
      if_true, Option.some.injEq] at h1
    exact h1
  · intro I hI y hy I' hI' h
    rw [Finset.mem_filter] at hI hy hI'
    have h1 := congrArg (fun J : InjDb s => J x) h
    simp only [addPair_apply I x y hI.2 hy.2, if_pos rfl, if_true, hI'.2] at h1
    exact absurd h1 (by simp)
  · intro I hI I' hI' y hy y' hy' h
    rw [Finset.mem_filter] at hI hI' hy hy'
    apply PEquiv.ext
    intro u
    by_cases hu : u = x
    · rw [hu, hI.2, hI'.2]
    · have h1 := congrArg (fun J : InjDb s => J u) h
      simp only [addPair_apply I x y hI.2 hy.2, addPair_apply I' x y' hI'.2 hy'.2, if_neg hu] at h1
      exact h1

lemma addPair_symm_apply {s : ℕ} (I : InjDb s) (v x : Fin s) (hv : I v = none)
    (hx : I.symm x = none) : (I.addPair v x).symm x = some v := by
  rw [PEquiv.eq_some_iff, addPair_apply I v x hv hx, if_pos rfl]

lemma pCinv_norm {s : ℕ} (x : Fin s) (w : Hil (InjDb s)) : ‖pCinv s x w‖ = ‖w‖ := by
  classical
  unfold pCinv plusInv
  have key := blockGen_norm (Finset.univ.filter (fun I : InjDb s => I.symm x = none))
    (fun I => Finset.univ.filter (fun v => I v = none)) (fun I v => I.addPair v x)
    (fun I => (((Real.sqrt ((s - I.size : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) ?_ ?_ ?_ ?_ w
  · simpa only [Complex.ofReal_inv] using key
  · intro I hI
    rw [Finset.mem_filter] at hI
    rw [card_dom_free]
    exact normSq_coef (by have := size_lt_of_im I x hI.2; omega)
  · intro I hI v hv v' hv' h
    rw [Finset.mem_filter] at hI hv hv'
    have h1 := congrArg (fun J : InjDb s => J.symm x) h
    simp only [addPair_symm_apply I v x hv.2 hI.2, addPair_symm_apply I v' x hv'.2 hI.2,
      Option.some.injEq] at h1
    exact h1
  · intro I hI v hv I' hI' h
    rw [Finset.mem_filter] at hI hv hI'
    have h1 := congrArg (fun J : InjDb s => J.symm x) h
    simp only [addPair_symm_apply I v x hv.2 hI.2, hI'.2] at h1
    exact absurd h1 (by simp)
  · intro I hI I' hI' v hv v' hv' h
    rw [Finset.mem_filter] at hI hI' hv hv'
    have h1 := congrArg (fun J : InjDb s => J.symm x) h
    simp only [addPair_symm_apply I v x hv.2 hI.2, addPair_symm_apply I' v' x hv'.2 hI'.2,
      Option.some.injEq] at h1
    subst h1
    apply PEquiv.ext
    intro u
    by_cases hu : u = v
    · rw [hu, hv.2, hv'.2]
    · have h2 := congrArg (fun J : InjDb s => J u) h
      simp only [addPair_apply I v x hv.2 hI.2, addPair_apply I' v x hv'.2 hI'.2, if_neg hu] at h2
      exact h2


/-! ### Operators on the label register, controlled by the rest -/

/-- `O` on the label database, the identity on the query register and the edge database. -/
noncomputable def liftL {l : ℕ} {G : WeldedInstance n}
    (O : Hil (LabelDb n) →L[ℂ] Hil (LabelDb n)) :
    Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G) :=
  ofBasis fun p => partImg O p.2.1 fun L' => (p.1, (L', p.2.2))

lemma liftL_ket {l : ℕ} {G : WeldedInstance n} (O : Hil (LabelDb n) →L[ℂ] Hil (LabelDb n))
    (p : QReg n × Db l G) :
    liftL O (WeldedPath.ket p) = partImg O p.2.1 fun L' => (p.1, (L', p.2.2)) := by
  unfold liftL
  rw [ofBasis_ket]

lemma liftL_norm {l : ℕ} {G : WeldedInstance n} (O : Hil (LabelDb n) →L[ℂ] Hil (LabelDb n))
    (hO : ∀ w, ‖O w‖ = ‖w‖) (φ : Hil (QReg n × Db l G)) : ‖liftL O φ‖ = ‖φ‖ := by
  let e : QReg n × Db l G ≃ (QReg n × EdgeDb l G) × LabelDb n :=
    { toFun := fun x => ((x.1, x.2.2), x.2.1)
      invFun := fun z => (z.1.1, (z.2, z.1.2))
      left_inv := fun x => rfl
      right_inv := fun z => rfl }
  apply controlled_norm e (liftL O) (fun _ => O) (fun _ w => hO w)
  intro x x'
  rw [liftL_ket]
  show (partImg O x.2.1 fun L' => (x.1, (L', x.2.2))) x' =
    if (x'.1, x'.2.2) = (x.1, x.2.2) then (O (WeldedPath.ket x.2.1)) x'.2.1 else 0
  by_cases h : (x'.1, x'.2.2) = (x.1, x.2.2)
  · rw [if_pos h]
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hx' : x' = (x.1, (x'.2.1, x.2.2)) := Prod.ext h1 (Prod.ext rfl h2)
    conv_lhs => rw [hx']
    exact partImg_apply_set O x.2.1 (fun L' => (x.1, (L', x.2.2)))
      (fun a b hab => by simpa using hab) x'.2.1
  · rw [if_neg h]
    apply partImg_apply_not_mem
    intro L' hL'
    apply h
    rw [← hL']

/-! ### Fiberwise isometries -/

lemma norm_sq_sum_fiber {X K : Type*} [Fintype X] [DecidableEq X] [DecidableEq K] (π : X → K)
    (s : Finset K) (f : K → Hil X) (hf : ∀ k ∈ s, Supp (fun y => π y = k) (f k)) :
    ‖∑ k ∈ s, f k‖ ^ 2 = ∑ k ∈ s, ‖f k‖ ^ 2 := by
  have hpt : ∀ y, ‖(∑ k ∈ s, f k) y‖ ^ 2 = ∑ k ∈ s, ‖f k y‖ ^ 2 := by
    intro y
    have hz : ∀ k ∈ s, k ≠ π y → f k y = 0 := fun k hk hne => hf k hk y (fun h => hne h.symm)
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    by_cases hy : π y ∈ s
    · rw [Finset.sum_eq_single_of_mem (π y) hy (fun k hk hne => hz k hk hne),
        Finset.sum_eq_single_of_mem (π y) hy (fun k hk hne => by rw [hz k hk hne]; simp)]
    · rw [Finset.sum_eq_zero (fun k hk => hz k hk (fun h => hy (h ▸ hk))),
        Finset.sum_eq_zero (fun k hk => by rw [hz k hk (fun h => hy (h ▸ hk))]; simp)]
      simp
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [hpt]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [EuclideanSpace.norm_sq_eq]

lemma fiber_norm {X K : Type*} [Fintype X] [DecidableEq X] [DecidableEq K] (π : X → K)
    (T : Hil X →L[ℂ] Hil X) (P : K → (Hil X →L[ℂ] Hil X)) (hP : ∀ k w, ‖P k w‖ = ‖w‖)
    (hT : ∀ x, T (WeldedPath.ket x) = P (π x) (WeldedPath.ket x))
    (hS : ∀ x, Supp (fun y => π y = π x) (T (WeldedPath.ket x))) (ψ : Hil X) :
    ‖T ψ‖ = ‖ψ‖ := by
  classical
  set s := Finset.univ.image π with hs
  set φ : K → Hil X := fun k =>
    ∑ x ∈ Finset.univ.filter (fun x => π x = k), ψ x • WeldedPath.ket x with hφ
  have hψ : ψ = ∑ k ∈ s, φ k := by
    conv_lhs => rw [vec_expand ψ]
    rw [hφ]
    simp only
    rw [Finset.sum_fiberwise_of_maps_to (g := π) (fun x _ => Finset.mem_image_of_mem π
      (Finset.mem_univ x))]
  have hTφ : ∀ k, T (φ k) = P k (φ k) := by
    intro k
    rw [hφ]
    simp only
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [map_smul, map_smul, hT x, hx.2]
  have hSφ : ∀ k ∈ s, Supp (fun y => π y = k) (T (φ k)) := by
    intro k _
    rw [hφ]
    simp only
    rw [map_sum]
    apply Supp_sum
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [map_smul]
    apply Supp_smul
    have := hS x
    rw [hx.2] at this
    exact this
  have hSφ' : ∀ k ∈ s, Supp (fun y => π y = k) (φ k) := by
    intro k _
    rw [hφ]
    simp only
    apply Supp_sum
    intro x hx
    rw [Finset.mem_filter] at hx
    apply Supp_smul
    exact Supp_ket _ hx.2
  have h2 : ‖T ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    conv_lhs => rw [hψ, map_sum]
    conv_rhs => rw [hψ]
    rw [norm_sq_sum_fiber π s _ hSφ, norm_sq_sum_fiber π s _ hSφ']
    apply Finset.sum_congr rfl
    intro k _
    rw [hTφ, hP]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-! ### The label compressions are isometries -/

/-- The controlled operator of the inverse-label compression. -/
noncomputable def invOp {l : ℕ} {G : WeldedInstance n} (k : QReg n × EdgeDb l G) :
    Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G) :=
  match toIdx n (bitsToNat k.1.1.1) with
  | some x => liftL (pCinv (labelBound n) x)
  | none => 1

lemma pCinvLab_norm {l : ℕ} {G : WeldedInstance n} (φ : Hil (QReg n × Db l G)) :
    ‖pCinvLab l G φ‖ = ‖φ‖ := by
  classical
  apply fiber_norm (fun p : QReg n × Db l G => (p.1, p.2.2)) (pCinvLab l G) invOp
  · intro k w
    unfold invOp
    split
    · exact liftL_norm _ (pCinv_norm _) w
    · rfl
  · intro p
    unfold pCinvLab invOp
    rw [ofBasis_ket]
    simp only
    cases toIdx n (bitsToNat p.1.1.1) with
    | none => rfl
    | some x => simp only; rw [liftL_ket]
  · intro p
    exact Supp_mono (fun p' h => by
      obtain ⟨h1, h2, _⟩ := h
      show (p'.1, p'.2.2) = (p.1, p.2.2)
      rw [h1, h2]) (pCinvLab_rel p)

/-- The controlled operator of the forward-label compression. -/
noncomputable def forOp {l : ℕ} {G : WeldedInstance n}
    (k : (QReg n × EdgeDb l G) × Option (Fin (labelBound n))) :
    Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G) :=
  match k.2 with
  | some i => liftL (pC (labelBound n) i)
  | none => 1

lemma pCforLab_ket {l : ℕ} {G : WeldedInstance n} (p : QReg n × Db l G) :
    pCforLab l G (WeldedPath.ket p) = forOp ((p.1, p.2.2), fSlot l G p) (WeldedPath.ket p) := by
  unfold pCforLab
  rw [ofBasis_ket]
  simp only
  rcases h1 : sF l G (bitsToNat p.1.1.1) p.1.1.2 p.2.1 p.2.2 with _ | w
  · have hs : fSlot l G p = none := by unfold fSlot; rw [h1]
    rw [hs]; rfl
  · simp only
    by_cases hc : some w = invL p.2.1 (bitsToNat p.1.1.1) ∨ w = 0
    · rw [if_pos hc]
      have hs : fSlot l G p = none := by unfold fSlot; rw [h1]; dsimp only; exact if_pos hc
      rw [hs]; rfl
    · rw [if_neg hc]
      rcases h2 : toIdx n w with _ | i
      · have hs : fSlot l G p = none := by
          unfold fSlot; rw [h1]; dsimp only; rw [if_neg hc]; exact h2
        rw [hs]; rfl
      · have hs : fSlot l G p = some i := by
          unfold fSlot; rw [h1]; dsimp only; rw [if_neg hc]; exact h2
        rw [hs]
        unfold forOp
        simp only
        rw [liftL_ket]

lemma pCforLab_norm {l : ℕ} {G : WeldedInstance n} (φ : Hil (QReg n × Db l G)) :
    ‖pCforLab l G φ‖ = ‖φ‖ := by
  classical
  apply fiber_norm (fun p : QReg n × Db l G => ((p.1, p.2.2), fSlot l G p)) (pCforLab l G) forOp
  · intro k w
    unfold forOp
    split
    · exact liftL_norm _ (pC_norm _) w
    · rfl
  · intro p
    exact pCforLab_ket p
  · intro p
    exact Supp_mono (fun p' h => by
      have hs := Rfor_fSlot h
      obtain ⟨h1, h2, _⟩ := h
      show ((p'.1, p'.2.2), fSlot l G p') = ((p.1, p.2.2), fSlot l G p)
      rw [h1, h2, hs]) (pCforLab_rel p)

/-! ### The XOR operator permutes the basis -/

lemma perm_norm {X : Type*} [Fintype X] [DecidableEq X] (T : Hil X →L[ℂ] Hil X) (f : X → X)
    (hf : Function.Injective f) (hT : ∀ x, T (WeldedPath.ket x) = WeldedPath.ket (f x))
    (ψ : Hil X) : ‖T ψ‖ = ‖ψ‖ := by
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hf
  set e := Equiv.ofBijective f hbij
  have hTψ : T ψ = ∑ x, ψ x • WeldedPath.ket (f x) := by
    conv_lhs => rw [vec_expand ψ]
    rw [map_sum]
    simp_rw [map_smul, hT]
  have happ : ∀ x, (T ψ) (f x) = ψ x := by
    intro x
    rw [hTψ, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single x]
    · simp [WeldedPath.ket]
    · intro b _ hb
      simp [WeldedPath.ket, PiLp.single_apply, hf.ne (Ne.symm hb)]
    · intro h; exact absurd (Finset.mem_univ x) h
  have h2 : ‖T ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro x _
    show ‖(T ψ) (f x)‖ ^ 2 = _
    rw [happ]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-- The XOR shift of the `Y` register. -/
noncomputable def xorShift {l : ℕ} {G : WeldedInstance n} (p : QReg n × Db l G) :
    Qubits (2 * n + 1) :=
  match (sF l G (bitsToNat p.1.1.1) p.1.1.2 p.2.1 p.2.2).bind (lookupL p.2.1) with
  | some y => natToBits (2 * n + 1) y
  | none => 0

lemma xorP_ket {l : ℕ} {G : WeldedInstance n} (p : QReg n × Db l G) :
    xorP l G (WeldedPath.ket p) = WeldedPath.ket ((p.1.1, p.1.2 + xorShift p), p.2) := by
  unfold xorP xorShift
  rw [ofBasis_ket]
  cases (sF l G (bitsToNat p.1.1.1) p.1.1.2 p.2.1 p.2.2).bind (lookupL p.2.1) with
  | none => simp only [add_zero]
  | some y => rfl

lemma xorP_norm {l : ℕ} {G : WeldedInstance n} (φ : Hil (QReg n × Db l G)) :
    ‖xorP l G φ‖ = ‖φ‖ := by
  apply perm_norm (xorP l G) (fun p => ((p.1.1, p.1.2 + xorShift p), p.2)) _ xorP_ket
  intro p1 p2 h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hs : xorShift p1 = xorShift p2 := by
    unfold xorShift
    rw [h1, h3]
  rw [hs] at h2
  have h4 : p1.1.2 = p2.1.2 := add_right_cancel h2
  exact Prod.ext (Prod.ext h1 h4) h3

/-! ### All the steps are isometries -/

lemma liftAlgU_norm {ι κ W D : Type*} [Fintype ι] [Fintype κ] [Fintype W] [Fintype D]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq W] [DecidableEq D]
    (U : Matrix ((ι × κ) × W) ((ι × κ) × W) ℂ)
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) (φ : Hil (((ι × κ) × W) × D)) :
    ‖liftAlgU U φ‖ = ‖φ‖ := by
  apply controlled_norm (Equiv.prodComm _ _) (liftAlgU U)
    (fun _ => Matrix.toEuclideanCLM (n := (ι × κ) × W) (𝕜 := ℂ) U)
    (fun _ w => act_norm_of_mem_unitaryGroup hU w)
  intro x x'
  unfold liftAlgU
  rw [ofBasis_ket]
  show (act U (WeldedPath.ket x.1)) x'.1 * (WeldedPath.ket x.2 : Hil D) x'.2 =
    if x'.2 = x.2 then (act U (WeldedPath.ket x.1)) x'.1 else 0
  by_cases h : x'.2 = x.2
  · rw [if_pos h, h]
    simp [WeldedPath.ket]
  · rw [if_neg h]
    simp [WeldedPath.ket, PiLp.single_apply, h]

lemma freshPrim_norm {l : ℕ} {G : WeldedInstance n} (j : ℕ) (φ : Hil (QReg n × Db l G)) :
    ‖freshPrim l G j φ‖ = ‖φ‖ := by
  unfold freshPrim
  split_ifs
  · exact pCinvLab_norm φ
  · exact pCedgFresh_norm φ
  · exact pCforLab_norm φ
  · exact xorP_norm φ
  · rfl

lemma stepV_norm {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W] {q : ℕ}
    (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) (t : ℕ)
    (φ : Hil ((QReg n × W) × Db l G)) : ‖stepV l G A t φ‖ = ‖φ‖ := by
  unfold stepV
  split_ifs with h0 h1 h2
  · rfl
  · exact liftAlgU_norm _ (A.U ⟨(t - 1) / 8, h2⟩).2 φ
  · rfl
  · exact liftOracle_norm _ (freshPrim_norm _) φ

lemma ketTensor_ket_norm {A D : Type*} [Fintype A] [Fintype D] [DecidableEq D] (u : Hil A)
    (d : D) : ‖ketTensor u (WeldedPath.ket d)‖ = ‖u‖ := by
  have h2 : ‖ketTensor u (WeldedPath.ket d)‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single d]
    · show ‖u a * (WeldedPath.ket d : Hil D) d‖ ^ 2 = ‖u a‖ ^ 2
      simp [WeldedPath.ket]
    · intro b _ hb
      show ‖u a * (WeldedPath.ket d : Hil D) b‖ ^ 2 = 0
      simp [WeldedPath.ket, PiLp.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ d) h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

lemma psi_norm {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W] {q : ℕ}
    (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) :
    ∀ t, ‖psiStep l G A t‖ = 1
  | 0 => by
    show ‖ketTensor A.start (WeldedPath.ket (emptyDb l G))‖ = 1
    rw [ketTensor_ket_norm, A.start_unit]
  | t + 1 => by
    rw [psiStep, stepV_norm, psi_norm A t]

end L413



set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace L414C

open WeldedTreeHard

variable {n : ℕ}

lemma pow_root_ge_two (n : ℕ) : 2 ≤ 2 ^ (n + 1) := by
  have h := Nat.two_pow_pos n
  rw [pow_succ]
  omega

lemma numV_eq (n : ℕ) : numV n = 2 * (2 ^ (n + 1) - 1) := by
  have h := pow_root_ge_two n
  unfold numV
  rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
  omega

lemma col_zero (n : ℕ) : col n 0 = 0 := by
  have h := pow_root_ge_two n
  simp [col, show 0 < 2 ^ (n + 1) - 1 by omega]

lemma col_exit (n : ℕ) : col n (exitIdx n) = 2 * n + 1 := by
  simp [col, exitIdx]

lemma log_left_le (n v : ℕ) (hv : v < 2 ^ (n + 1) - 1) :
    Nat.log 2 (v + 1) ≤ n := by
  have h : v + 1 < 2 ^ (n + 1) := by omega
  have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega : v + 1 ≠ 0)).2 h
  omega

lemma log_right_le (n v : ℕ) (hv : IsVertex n v) (hr : 2 ^ (n + 1) - 1 ≤ v) :
    Nat.log 2 (v - (2 ^ (n + 1) - 1) + 1) ≤ n := by
  have hn := pow_root_ge_two n
  rw [IsVertex, numV_eq] at hv
  have h : v - (2 ^ (n + 1) - 1) + 1 < 2 ^ (n + 1) := by omega
  have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
    (by omega : v - (2 ^ (n + 1) - 1) + 1 ≠ 0)).2 h
  omega

lemma col_left_le (n v : ℕ) (hv : v < 2 ^ (n + 1) - 1) : col n v ≤ n := by
  simpa [col, hv] using log_left_le n v hv

lemma col_right_ge (n v : ℕ) (hv : IsVertex n v) (hr : 2 ^ (n + 1) - 1 ≤ v) :
    n + 1 ≤ col n v := by
  have hd := log_right_le n v hv hr
  simp only [col, if_neg (by omega : ¬ v < 2 ^ (n + 1) - 1)]
  omega

lemma col_bounds (n v : ℕ) (hv : IsVertex n v) : col n v ≤ 2 * n + 1 := by
  by_cases h : v < 2 ^ (n + 1) - 1
  · have := col_left_le n v h
    omega
  · simp only [col, if_neg h]
    omega

lemma parent_spec {n v p : ℕ} (hp : parent n v = some p) :
    IsVertex n v ∧ IsVertex n p ∧
      ((col n p + 1 = col n v ∧ col n v ≤ n) ∨
        (col n v + 1 = col n p ∧ n + 1 ≤ col n v)) := by
  have hb := pow_root_ge_two n
  unfold parent at hp
  split at hp
  next h =>
    have hv := h.1
    have hvleft : v < 2 ^ (n + 1) - 1 := by
      by_contra hh
      have := col_right_ge n v hv (by omega)
      omega
    have hvpos : 1 ≤ v := by
      by_contra hh
      have heq : v = 0 := by omega
      subst v
      simp [col_zero] at h
    have hpval : p = (v - 1) / 2 := by simpa using hp.symm
    have hpv : p < v := by omega
    have hpV : IsVertex n p := by unfold IsVertex at *; omega
    have hpleft : p < 2 ^ (n + 1) - 1 := by omega
    have hdiv : p + 1 = (v + 1) / 2 := by omega
    have hlog : Nat.log 2 (p + 1) = Nat.log 2 (v + 1) - 1 := by
      rw [hdiv, Nat.log_div_base]
    have hcols : col n p + 1 = col n v := by
      simp only [col, if_pos hvleft] at h
      simp only [col, if_pos hpleft, if_pos hvleft]
      omega
    exact ⟨hv, hpV, Or.inl ⟨hcols, h.2.2⟩⟩
  next h =>
    split at hp
    next h' =>
      have hv := h'.1
      have hvright : 2 ^ (n + 1) - 1 ≤ v := by
        by_contra hh
        have := col_left_le n v (by omega)
        omega
      have hvroot : v ≠ 2 ^ (n + 1) - 1 := by
        intro heq
        have hc : col n v = 2 * n + 1 := by
          simpa [heq, exitIdx] using col_exit n
        omega
      have hvbig : 2 ^ (n + 1) ≤ v := by omega
      have hpval : p = (v - 2 ^ (n + 1)) / 2 + 2 ^ (n + 1) - 1 := by
        simpa using hp.symm
      have hpv : p < v := by omega
      have hpV : IsVertex n p := by unfold IsVertex at *; omega
      have hpright : 2 ^ (n + 1) - 1 ≤ p := by omega
      have hdiv : p - (2 ^ (n + 1) - 1) + 1 =
          (v - (2 ^ (n + 1) - 1) + 1) / 2 := by omega
      have hlog : Nat.log 2 (p - (2 ^ (n + 1) - 1) + 1) =
          Nat.log 2 (v - (2 ^ (n + 1) - 1) + 1) - 1 := by
        rw [hdiv, Nat.log_div_base]
      have hd := log_right_le n v hv hvright
      have hdpos : 1 ≤ Nat.log 2 (v - (2 ^ (n + 1) - 1) + 1) := by
        have := Nat.log_pos (by decide : 1 < 2)
          (show 2 ≤ v - (2 ^ (n + 1) - 1) + 1 by omega)
        omega
      have hcols : col n v + 1 = col n p := by
        simp only [col, if_neg (by omega : ¬ v < 2 ^ (n + 1) - 1),
          if_neg (by omega : ¬ p < 2 ^ (n + 1) - 1)]
        omega
      exact ⟨hv, hpV, Or.inr ⟨hcols, h'.2.1⟩⟩
    next h' => simp at hp

lemma parent_eq_exit_imp {n v : ℕ} (hp : parent n v = some (exitIdx n)) :
    v = 2 ^ (n + 1) ∨ v = 2 ^ (n + 1) + 1 := by
  have hs := parent_spec hp
  have hc := col_exit n
  have hb := pow_root_ge_two n
  unfold parent at hp
  split at hp
  next h =>
    rcases hs.2.2 with hleft | hright <;> omega
  next h =>
    split at hp
    next h' =>
      have hvright : 2 ^ (n + 1) - 1 ≤ v := by
        by_contra hh
        have := col_left_le n v (by omega)
        omega
      have hvroot : v ≠ 2 ^ (n + 1) - 1 := by
        intro heq
        have hc' : col n v = 2 * n + 1 := by simpa [heq, exitIdx] using col_exit n
        omega
      simp only [Option.some.injEq, exitIdx] at hp
      omega
    next h' => simp at hp

lemma tree_mem_iff {n : ℕ} {G : WeldedInstance n} {v : ℕ} :
    Edge.tree v ∈ G.edges ↔ IsVertex n v ∧ (parent n v).isSome := by
  simp [WeldedInstance.edges, WeldedInstance.treeEdges, WeldedInstance.weldEdges, IsVertex]

lemma weld_mem_iff {n : ℕ} {G : WeldedInstance n} {u w : ℕ} :
    Edge.weld u w ∈ G.edges ↔ (u, w) ∈ G.weld := by
  simp [WeldedInstance.edges, WeldedInstance.treeEdges, WeldedInstance.weldEdges]

lemma edge_endpoints {n : ℕ} {G : WeldedInstance n} (hG : G.IsValid)
    {e : Edge} (he : e ∈ G.edges) :
    IsVertex n e.tail ∧ IsVertex n (e.head n) ∧
      (col n e.tail + 1 = col n (e.head n) ∨ col n (e.head n) + 1 = col n e.tail) := by
  cases e with
  | tree v =>
    have hv := tree_mem_iff.mp he
    cases hp : parent n v with
    | none => simp [hp] at hv
    | some p =>
      have hs := parent_spec hp
      simp only [Edge.tail, Edge.head, hp, Option.getD_some]
      exact ⟨hs.1, hs.2.1, hs.2.2.elim (fun h => Or.inr h.1) (fun h => Or.inl h.1)⟩
  | weld u w =>
    have hw := hG.1.1 (u, w) (weld_mem_iff.mp he)
    dsimp only at hw
    simp only [Edge.tail, Edge.head]
    exact ⟨hw.1, hw.2.2.1, Or.inl (by omega)⟩

lemma tree_head_col {n : ℕ} {G : WeldedInstance n} {v : ℕ}
    (he : Edge.tree v ∈ G.edges) :
    col n ((Edge.tree v).head n) = if col n v ≤ n then col n v - 1 else col n v + 1 := by
  have hv := tree_mem_iff.mp he
  cases hp : parent n v with
  | none => simp [hp] at hv
  | some p =>
    have hs := (parent_spec hp).2.2
    simp only [Edge.head, hp, Option.getD_some]
    rcases hs with h | h
    · rw [if_pos h.2]
      omega
    · rw [if_neg (by omega : ¬ col n v ≤ n)]
      omega

lemma same_class_cols {n l : ℕ} {G : WeldedInstance n} (hG : G.IsValid)
    {e e' : Edge} (he : e ∈ G.edges) (he' : e' ∈ G.edges)
    (hclass : G.bEdge l e = G.bEdge l e') (hnone : G.bEdge l e ≠ none) :
    col n e.tail = col n e'.tail ∧ col n (e.head n) = col n (e'.head n) := by
  cases e with
  | tree v =>
    have hv : n - l ≤ col n v ∧ col n v ≤ n + l := by
      by_contra h
      simp only [WeldedInstance.bEdge, if_neg h, ne_eq, not_true_eq_false] at hnone
    cases e' with
    | tree w =>
      have hw : n - l ≤ col n w ∧ col n w ≤ n + l := by
        by_contra h
        simp only [WeldedInstance.bEdge, if_pos hv, if_neg h, reduceCtorEq] at hclass
      have hc : col n v = col n w := by
        have hboth : col n v = col n w ∧ G.color (.tree v) = G.color (.tree w) := by
          simpa only [WeldedInstance.bEdge, if_pos hv, if_pos hw,
            Option.some.injEq, EdgeClass.tr.injEq] using hclass
        exact hboth.1
      refine ⟨hc, ?_⟩
      rw [tree_head_col he, tree_head_col he', hc]
    | weld u w => simp [WeldedInstance.bEdge, hv] at hclass
  | weld u w =>
    cases e' with
    | tree v =>
      simp only [WeldedInstance.bEdge] at hclass
      split at hclass <;> simp_all
    | weld u' w' =>
      have hw := hG.1.1 (u, w) (weld_mem_iff.mp he)
      have hw' := hG.1.1 (u', w') (weld_mem_iff.mp he')
      dsimp only at hw hw'
      simp only [Edge.tail, Edge.head]
      exact ⟨by omega, by omega⟩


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

lemma mem_recs_unpack {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) (θ : Edge × Edge)
    (h : θ ∈ recs C) :
    ∃ (b : PClass n l) (i j : Fin (classSize l G b)), C b i = some j ∧
      θ = (((edgeIdx l G b).symm i).1, ((edgeIdx l G b).symm j).1) := by
  simp only [recs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product] at h
  obtain ⟨b, ⟨i, j⟩, hij, hθ⟩ := h
  exact ⟨b, i, j, hij, hθ.symm⟩

lemma mem_recs_pack {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) (b : PClass n l)
    (i j : Fin (classSize l G b)) (h : C b i = some j) :
    (((edgeIdx l G b).symm i).1, ((edgeIdx l G b).symm j).1) ∈ recs C := by
  simp only [recs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product]
  exact ⟨b, (i, j), h, rfl⟩

/-! ### Reading a recorded path -/

lemma lookupL_inv {L : LabelDb n} {w y : ℕ} (h : lookupL L w = some y) (hy : y ≠ 0) :
    invL L y = some w ∧ w ≠ 0 := by
  unfold lookupL at h
  by_cases hw : w = 0
  · rw [if_pos hw] at h; exact absurd (Option.some_injective _ h).symm hy
  · rw [if_neg hw] at h
    refine ⟨?_, hw⟩
    rcases hi : toIdx n w with _ | i
    · rw [hi] at h; simp at h
    · rw [hi, Option.bind_some] at h
      rcases hj : L i with _ | j
      · rw [hj] at h; simp at h
      · rw [hj, Option.map_some, Option.some.injEq] at h
        have hiw : i.1 + 1 = w := by
          unfold toIdx at hi
          split_ifs at hi with hw'
          obtain rfl := Option.some.inj hi
          show w - 1 + 1 = w
          omega
        have hjy : toIdx n y = some j := by
          unfold toIdx
          rw [dif_pos ⟨by omega, by have := j.2; omega⟩]
          congr 1
          apply Fin.ext
          show y - 1 = j.1
          omega
        unfold invL
        rw [if_neg hy, hjy, Option.bind_some, (PEquiv.eq_some_iff L).mpr hj, Option.map_some, hiw]

lemma class_mem {l : ℕ} {G : WeldedInstance n} {b : EdgeClass} {e : Edge}
    (he : e ∈ G.classEdges l b) : e ∈ G.edges ∧ G.bEdge l e = some b := by
  unfold WeldedInstance.classEdges at he
  exact Finset.mem_filter.mp he

lemma bEdge_none_tail {l : ℕ} {G : WeldedInstance n} {e : Edge} (h : G.bEdge l e = none) :
    ¬ (n - l ≤ col n e.tail ∧ col n e.tail ≤ n + l) := by
  cases e with
  | tree u =>
    intro hc
    simp only [WeldedInstance.bEdge, Edge.tail] at h hc
    rw [if_pos hc] at h
    simp at h
  | weld u w => simp [WeldedInstance.bEdge] at h

lemma NbC_step {l : ℕ} {G : WeldedInstance n} (hG : G.IsValid) (C : EdgeDb l G) (v w : ℕ)
    (α : Fin 3) (h : NbC l G C v α = some w) (hne : w ≠ v) :
    (col n w + 1 = col n v ∨ col n v + 1 = col n w) ∧
    ((n - l ≤ col n v ∧ col n v ≤ n + l ∧ n - l ≤ col n w ∧ col n w ≤ n + l) →
      ∃ θ ∈ recs C, (θ.1.tail = v ∧ θ.2.head n = w) ∨ (θ.1.tail = w ∧ θ.2.head n = v)) := by
  unfold NbC at h
  by_cases hv : IsVertex n v
  swap
  · rw [if_pos hv] at h; exact absurd (Option.some_injective _ h).symm hne
  rw [if_neg (not_not.mpr hv)] at h
  rcases he : G.eAlpha v α with _ | e
  · rw [he] at h; exact absurd (Option.some_injective _ h).symm hne
  rw [he] at h
  obtain ⟨hmem, hcol, hinc⟩ := eAlpha_spec G v α e he
  rcases hp : permData l G v α with _ | ⟨b, e', t⟩
  · rw [hp] at h
    simp only at h
    by_cases hb : G.bEdge l e = none
    · rw [if_pos hb] at h
      have hend := (edge_endpoints hG hmem).2.2
      have hnt := bEdge_none_tail hb
      by_cases ht : v = e.tail
      · rw [if_pos ht] at h
        obtain rfl := Option.some_injective _ h
        refine ⟨by rw [ht]; omega, fun hm => absurd ⟨by rw [← ht]; exact hm.1,
          by rw [← ht]; exact hm.2.1⟩ hnt⟩
      · rw [if_neg ht] at h
        by_cases hh : v = e.head n
        · rw [if_pos hh] at h
          obtain rfl := Option.some_injective _ h
          refine ⟨by rw [hh]; omega, fun hm => absurd ⟨hm.2.2.1, hm.2.2.2⟩ hnt⟩
        · rw [if_neg hh] at h; exact absurd (Option.some_injective _ h).symm hne
    · rw [if_neg hb] at h; exact absurd (Option.some_injective _ h).symm hne
  · rw [hp] at h
    simp only at h
    obtain ⟨he', htd, hinc'⟩ := permData_spec G v α b e' t hp
    obtain ⟨he'mem, he'b⟩ := class_mem e'.2
    have hend := (edge_endpoints hG he'mem).2.2
    cases t with
    | true =>
      simp only [if_true] at h
      obtain ⟨j, hj, hjw⟩ := Option.map_eq_some_iff.mp h
      have hvt : v = e'.1.tail := by simpa using htd.symm
      obtain ⟨hfmem, hfb⟩ := class_mem ((edgeIdx l G b).symm j).2
      have hsc := same_class_cols hG he'mem hfmem (by rw [he'b, hfb]) (by rw [he'b]; simp)
      refine ⟨by rw [← hjw, hvt]; omega, fun _ =>
        ⟨(e'.1, ((edgeIdx l G b).symm j).1), ?_, Or.inl ⟨hvt.symm, hjw⟩⟩⟩
      have := mem_recs_pack C b (edgeIdx l G b e') j hj
      simpa using this
    | false =>
      simp only [Bool.false_eq_true, if_false] at h
      obtain ⟨j, hj, hjw⟩ := Option.map_eq_some_iff.mp h
      have hvh : v = e'.1.head n := by
        rcases hinc' with h1 | h1
        · exact absurd h1 (by simpa using htd)
        · exact h1
      have hj' : C b j = some (edgeIdx l G b e') := (PEquiv.eq_some_iff (C b)).mp hj
      obtain ⟨hfmem, hfb⟩ := class_mem ((edgeIdx l G b).symm j).2
      have hsc := same_class_cols hG he'mem hfmem (by rw [he'b, hfb]) (by rw [he'b]; simp)
      refine ⟨by rw [← hjw, hvh]; omega, fun _ =>
        ⟨(((edgeIdx l G b).symm j).1, e'.1), ?_, Or.inr ⟨hjw, hvh.symm⟩⟩⟩
      have := mem_recs_pack C b j (edgeIdx l G b e') hj'
      simpa using this

/-- A recorded edge between columns `n` and `n + 1` is a weld record. -/
lemma weld_of_cross {l : ℕ} {G : WeldedInstance n} (hG : G.IsValid) (C : EdgeDb l G)
    (θ : Edge × Edge) (hθ : θ ∈ recs C) (v w : ℕ) (hv : col n v = n) (hw : col n w = n + 1)
    (hvw : (θ.1.tail = v ∧ θ.2.head n = w) ∨ (θ.1.tail = w ∧ θ.2.head n = v)) :
    ∃ β : Fin 3, θ.1 ∈ G.classEdges l (.wld β) ∧ θ.2 ∈ G.classEdges l (.wld β) ∧
      θ.1.tail = v ∧ θ.2.head n = w := by
  obtain ⟨b, i, j, _, rfl⟩ := mem_recs_unpack C θ hθ
  obtain ⟨h1m, h1b⟩ := class_mem ((edgeIdx l G b).symm i).2
  obtain ⟨h2m, h2b⟩ := class_mem ((edgeIdx l G b).symm j).2
  have hsc := same_class_cols hG h1m h2m (by rw [h1b, h2b]) (by rw [h1b]; simp)
  set x := ((edgeIdx l G b).symm i).1 with hx
  set y := ((edgeIdx l G b).symm j).1 with hy
  rcases hbc : b.1 with ⟨c, α'⟩ | β
  · exfalso
    rw [hbc] at h1b
    cases hx' : x with
    | tree u =>
      rw [hx'] at hsc h1m h1b hvw
      have hhc := tree_head_col h1m
      simp only [Edge.tail] at hsc hvw hhc ⊢
      rcases hvw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1
        have h3 : col n (y.head n) = n + 1 := by rw [h2, hw]
        rw [← hsc.2] at h3
        split_ifs at hhc <;> omega
      · subst h1
        have h3 : col n (y.head n) = n := by rw [h2, hv]
        rw [← hsc.2] at h3
        split_ifs at hhc <;> omega
    | weld u w' =>
      rw [hx'] at h1b
      simp [WeldedInstance.bEdge] at h1b
  · refine ⟨β, ?_, ?_, ?_⟩
    · have : x ∈ G.classEdges l b.1 := ((edgeIdx l G b).symm i).2
      rwa [hbc] at this
    · have : y ∈ G.classEdges l b.1 := ((edgeIdx l G b).symm j).2
      rwa [hbc] at this
    · have hxw : x ∈ G.classEdges l (.wld β) := by
        have : x ∈ G.classEdges l b.1 := ((edgeIdx l G b).symm i).2
        rwa [hbc] at this
      obtain ⟨u, w', hxe, huw⟩ := wld_weld G β x hxw
      have hcu := hG.1.1 (u, w') huw
      dsimp only at hcu
      have htx : col n x.tail = n := by rw [hxe]; simp only [Edge.tail]; omega
      rcases hvw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · exfalso; rw [h1, hw] at htx; omega

/-! ### Walks: discrete intermediate values and reachability -/

lemma ivt_walk (c : ℕ → ℕ) (m : ℕ)
    (hstep : ∀ i < m, c (i + 1) + 1 = c i ∨ c i + 1 = c (i + 1))
    (L0 N R0 : ℕ) (hL : L0 ≤ N) (hR : N + 1 ≤ R0) (h0 : c 0 ≤ L0) (hm : R0 ≤ c m) :
    ∃ a k b, a < k ∧ k ≤ b ∧ b ≤ m ∧ c a = L0 ∧ c b = R0 ∧ c (k - 1) = N ∧ c k = N + 1 ∧
      ∀ i, a ≤ i → i ≤ b → L0 ≤ c i ∧ c i ≤ R0 := by
  classical
  have hexb : ∃ i, i ≤ m ∧ R0 ≤ c i := ⟨m, le_rfl, hm⟩
  set b := Nat.find hexb with hb
  have hbm : b ≤ m := (Nat.find_spec hexb).1
  have hbR : R0 ≤ c b := (Nat.find_spec hexb).2
  have hbmin : ∀ i < b, c i < R0 := by
    intro i hi
    have := Nat.find_min hexb hi
    push_neg at this
    exact this (by omega)
  have hb0 : 0 < b := by
    by_contra h
    have : b = 0 := by omega
    rw [this] at hbR; omega
  have hcb : c b = R0 := by
    have h1 := hbmin (b - 1) (by omega)
    have h2 := hstep (b - 1) (by omega)
    rw [show b - 1 + 1 = b by omega] at h2
    omega
  set a := Nat.findGreatest (fun i => c i ≤ L0) b with ha
  have haP : c a ≤ L0 := Nat.findGreatest_spec (P := fun i => c i ≤ L0) (Nat.zero_le b) h0
  have hab : a ≤ b := Nat.findGreatest_le b
  have hagr : ∀ i, a < i → i ≤ b → L0 < c i := by
    intro i hi1 hi2
    have := Nat.findGreatest_is_greatest (P := fun i => c i ≤ L0) hi1 hi2
    push_neg at this
    exact this
  have hab' : a < b := by
    rcases Nat.lt_or_ge a b with h | h
    · exact h
    · exfalso; have : a = b := by omega
      rw [this, hcb] at haP; omega
  have hca : c a = L0 := by
    have h1 := hagr (a + 1) (by omega) (by omega)
    have h2 := hstep a (by omega)
    omega
  have hexk : ∃ i, a ≤ i ∧ i ≤ b ∧ N + 1 ≤ c i := ⟨b, hab, le_rfl, by omega⟩
  set k := Nat.find hexk with hk
  have hk1 : a ≤ k := (Nat.find_spec hexk).1
  have hk2 : k ≤ b := (Nat.find_spec hexk).2.1
  have hk3 : N + 1 ≤ c k := (Nat.find_spec hexk).2.2
  have hkmin : ∀ i < k, a ≤ i → c i < N + 1 := by
    intro i hi hai
    have := Nat.find_min hexk hi
    push_neg at this
    exact this hai (by omega)
  have hak : a < k := by
    rcases Nat.lt_or_ge a k with h | h
    · exact h
    · exfalso; have : k = a := by omega
      rw [this, hca] at hk3; omega
  have hck1 := hkmin (k - 1) (by omega) (by omega)
  have hst := hstep (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at hst
  refine ⟨a, k, b, hak, hk2, hbm, hca, hcb, by omega, by omega, ?_⟩
  intro i hi1 hi2
  constructor
  · rcases Nat.eq_or_lt_of_le hi1 with h | h
    · rw [← h, hca]
    · exact (hagr i h hi2).le
  · rcases Nat.eq_or_lt_of_le hi2 with h | h
    · rw [h, hcb]
    · exact (hbmin i h).le

lemma reach_walk (E : Finset (Sym2 ℕ)) (f : ℕ → ℕ) (p r : ℕ) (hpr : p ≤ r)
    (h : ∀ i, p ≤ i → i < r → s(f i, f (i + 1)) ∈ E ∧ f i ≠ f (i + 1)) :
    (graphOf E).Reachable (f p) (f r) := by
  induction r, hpr using Nat.le_induction with
  | base => exact SimpleGraph.Reachable.refl _
  | succ r hr ih =>
    have h1 := ih (fun i hi1 hi2 => h i hi1 (by omega))
    have h2 := h r hr (by omega)
    have hadj : (graphOf E).Adj (f r) (f (r + 1)) := by
      unfold graphOf
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨by exact_mod_cast h2.1, h2.2⟩
    exact h1.trans hadj.reachable

/-! ### Reading the candidate path -/

/-- The `i`-th label of a candidate path. -/
def lab (xs : List (Fin 3 × ℕ)) (i : ℕ) : ℕ := (labelsOf xs).getD i 0

/-- The structural vertex carrying the `i`-th label. -/
noncomputable def vtx (L : LabelDb n) (xs : List (Fin 3 × ℕ)) (i : ℕ) : ℕ :=
  (invL L (lab xs i)).getD 0

lemma lab_zero (xs : List (Fin 3 × ℕ)) : lab xs 0 = 0 := by simp [lab, labelsOf]

lemma labelsOf_length (xs : List (Fin 3 × ℕ)) : (labelsOf xs).length = xs.length + 1 := by
  simp [labelsOf]

lemma lab_inj (xs : List (Fin 3 × ℕ)) (hnd : (labelsOf xs).Nodup) {i j : ℕ}
    (hi : i ≤ xs.length) (hj : j ≤ xs.length) (h : lab xs i = lab xs j) : i = j := by
  have hl := labelsOf_length xs
  unfold lab at h
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
  exact (List.Nodup.getElem_inj_iff hnd).mp h

lemma lastD_eq (xs : List (Fin 3 × ℕ)) : (labelsOf xs).getLastD 0 = lab xs xs.length := by
  have hl := labelsOf_length xs
  have hne : labelsOf xs ≠ [] := by simp [labelsOf]
  unfold lab
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, hl,
    Nat.add_sub_cancel]

lemma invL_zero (L : LabelDb n) : invL L 0 = some 0 := by
  unfold invL; rw [if_pos rfl]

lemma read_path {l : ℕ} {G : WeldedInstance n} (xs : List (Fin 3 × ℕ)) (I : Db l G)
    (hp : InPath l G xs I) :
    (∀ i ≤ xs.length, invL I.1 (lab xs i) = some (vtx I.1 xs i) ∧
      lookupL I.1 (vtx I.1 xs i) = some (lab xs i)) ∧
    (∀ i < xs.length,
      NbC l G I.2 (vtx I.1 xs i) ((xs.getD i (0, 0)).1) = some (vtx I.1 xs (i + 1))) ∧
    vtx I.1 xs xs.length = exitIdx n ∧ 1 ≤ xs.length ∧ (labelsOf xs).Nodup := by
  obtain ⟨⟨hne, _, hnd⟩, hexit, hsteps⟩ := hp
  have hlab0 : ∀ i, 1 ≤ i → i ≤ xs.length → lab xs i ≠ 0 := fun i h1 h2 h => by
    have := lab_inj xs hnd (i := i) (j := 0) h2 (Nat.zero_le _) (by rw [h, lab_zero])
    omega
  have hR1 : ∀ i ≤ xs.length, invL I.1 (lab xs i) = some (vtx I.1 xs i) ∧
      lookupL I.1 (vtx I.1 xs i) = some (lab xs i) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have h0 : invL I.1 (lab xs 0) = some 0 := by rw [lab_zero]; exact invL_zero _
      have hv : vtx I.1 xs 0 = 0 := by unfold vtx; rw [h0]; rfl
      refine ⟨by rw [h0, hv], ?_⟩
      rw [hv, lab_zero]; unfold lookupL; rw [if_pos rfl]
    · have hs := hsteps (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at hs
      obtain ⟨w, hw1, hw2⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨hinv, _⟩ := lookupL_inv hw2 (hlab0 i hpos hi)
      have hv : vtx I.1 xs i = w := by unfold vtx lab; rw [hinv]; rfl
      exact ⟨by unfold lab; rw [hinv, hv], by rw [hv]; exact hw2⟩
  have hm1 : 1 ≤ xs.length := List.length_pos_of_ne_nil hne
  refine ⟨hR1, ?_, ?_, hm1, hnd⟩
  · intro i hi
    have hs := hsteps i hi
    obtain ⟨w, hw1, hw2⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨hinv, _⟩ := lookupL_inv hw2 (hlab0 (i + 1) (by omega) (by omega))
    have hv : vtx I.1 xs (i + 1) = w := by
      have := (hR1 (i + 1) (by omega)).1
      unfold lab at this
      rw [hinv] at this; exact (Option.some_injective _ this).symm
    unfold sF at hw1
    have h1 := (hR1 i hi.le).1
    unfold lab at h1
    rw [h1, Option.bind_some] at hw1
    rw [hv]; exact hw1
  · rw [lastD_eq] at hexit
    obtain ⟨hinv, _⟩ := lookupL_inv hexit (hlab0 _ hm1 le_rfl)
    have := (hR1 xs.length le_rfl).1
    rw [hinv] at this
    exact (Option.some_injective _ this).symm

lemma recs_mono {l : ℕ} {G : WeldedInstance n} {I' I : Db l G} (h : DbLe I' I) :
    recs I'.2 ⊆ recs I.2 := by
  intro θ hθ
  obtain ⟨b, i, j, hij, rfl⟩ := mem_recs_unpack I'.2 θ hθ
  exact mem_recs_pack I.2 b i j (h.2 b i j hij)

theorem crossing (hn : Even n) (h16 : 16 ≤ n) {G : WeldedInstance n} (hG : G.IsValid)
    (I : Db (n / 2) G) (hI : MeetsR (n / 2) G I) :
    ∃ ρ ∈ weldRecords (n / 2) G, (ρ.2.1, ρ.2.2) ∈ recs I.2 ∧ ∀ σ, Bdry (n / 2) G I ρ σ := by
  obtain ⟨I', hle, xs, hp⟩ := hI
  obtain ⟨hR1, hR2, hR3, hm1, hnd⟩ := read_path xs I' hp
  set m := xs.length with hm
  set f := vtx I'.1 xs with hf
  have hinj : ∀ i j, i ≤ m → j ≤ m → f i = f j → i = j := by
    intro i j hi hj h
    have h1 := (hR1 i hi).2
    have h2 := (hR1 j hj).2
    rw [h] at h1
    rw [h1] at h2
    exact lab_inj xs hnd hi hj (Option.some_injective _ h2)
  have hstep : ∀ i < m, (col n (f (i + 1)) + 1 = col n (f i) ∨
      col n (f i) + 1 = col n (f (i + 1))) ∧
      ((n - n / 2 ≤ col n (f i) ∧ col n (f i) ≤ n + n / 2 ∧ n - n / 2 ≤ col n (f (i + 1)) ∧
        col n (f (i + 1)) ≤ n + n / 2) →
        ∃ θ ∈ recs I'.2, (θ.1.tail = f i ∧ θ.2.head n = f (i + 1)) ∨
          (θ.1.tail = f (i + 1) ∧ θ.2.head n = f i)) := by
    intro i hi
    exact NbC_step hG I'.2 (f i) (f (i + 1)) _ (hR2 i hi) (fun h => by
      have := hinj (i + 1) i (by omega) hi.le h; omega)
  have hc0 : col n (f 0) = 0 := by
    have : f 0 = 0 := by
      have h0 := (hR1 0 (Nat.zero_le _)).1
      rw [lab_zero, invL_zero] at h0
      exact (Option.some_injective _ h0).symm
    rw [this, col_zero]
  have hcm : col n (f m) = 2 * n + 1 := by rw [hR3, col_exit]
  obtain ⟨a, k, b, hak, hkb, hbm, hca, hcb, hck1, hck, hmid⟩ :=
    ivt_walk (fun i => col n (f i)) m (fun i hi => (hstep i hi).1) (n - n / 2) n (n + n / 2)
      (by omega) (by omega) (by omega) (by omega)
  have hk1 : k - 1 + 1 = k := by omega
  obtain ⟨θ, hθ, hθe⟩ := (hstep (k - 1) (by omega)).2 (by
    rw [hk1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
  rw [hk1] at hθe
  obtain ⟨β, h1, h2, ht, hh⟩ := weld_of_cross hG I'.2 θ hθ (f (k - 1)) (f k) hck1 hck hθe
  refine ⟨(β, θ.1, θ.2), ?_, ?_, ?_⟩
  · unfold weldRecords
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product]
    exact ⟨β, (θ.1, θ.2), ⟨h1, h2⟩, rfl⟩
  · exact recs_mono hle hθ
  · have hlog : ∀ i, a ≤ i → i < b → s(f i, f (i + 1)) ∈ logEdges I := by
      intro i hi1 hi2
      have hm1' := hmid i hi1 (by omega)
      have hm2' := hmid (i + 1) (by omega) (by omega)
      obtain ⟨θ', hθ', hθ'e⟩ := (hstep i (by omega)).2 ⟨hm1'.1, hm1'.2, hm2'.1, hm2'.2⟩
      have hmem : s(θ'.1.tail, θ'.2.head n) ∈ logEdges I := by
        unfold logEdges logEdgesOf
        exact Finset.mem_image_of_mem _ (recs_mono hle hθ')
      rcases hθ'e with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2] at hmem; exact hmem
      · rw [e1, e2, Sym2.eq_swap] at hmem; exact hmem
    have hwe : weldEdge n (β, θ.1, θ.2) = s(f (k - 1), f k) := by
      unfold weldEdge; rw [ht, hh]
    have hne_we : ∀ i, i ≤ m → i + 1 ≤ m → i ≠ k - 1 →
        s(f i, f (i + 1)) ≠ s(f (k - 1), f k) := by
      intro i hi hi' hik heq
      rcases Sym2.eq_iff.mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact hik (hinj i (k - 1) hi (by omega) e1)
      · have := hinj i k hi (by omega) e1
        have := hinj (i + 1) (k - 1) hi' (by omega) e2
        omega
    have hfne : ∀ i < m, f i ≠ f (i + 1) := fun i hi h => by
      have := hinj i (i + 1) hi.le hi h; omega
    intro σ
    cases σ with
    | true =>
      refine ⟨f b, ?_, Or.inr hcb⟩
      show (graphOf (logEdges I \ {weldEdge n (β, θ.1, θ.2)})).Reachable
        (rootOf (n := n) (β, θ.1, θ.2) true) (f b)
      have hroot : rootOf (n := n) (β, θ.1, θ.2) true = f k := by
        unfold rootOf; rw [if_pos rfl]; exact hh
      rw [hroot]
      apply reach_walk _ f k b hkb
      intro i hi1 hi2
      refine ⟨?_, hfne i (by omega)⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton, hwe]
      exact ⟨hlog i (by omega) hi2, hne_we i (by omega) (by omega) (by omega)⟩
    | false =>
      refine ⟨f a, ?_, Or.inl hca⟩
      show (graphOf (logEdges I \ {weldEdge n (β, θ.1, θ.2)})).Reachable
        (rootOf (n := n) (β, θ.1, θ.2) false) (f a)
      have hroot : rootOf (n := n) (β, θ.1, θ.2) false = f (k - 1) := by
        unfold rootOf; rw [if_neg (by decide)]; exact ht
      rw [hroot]
      apply SimpleGraph.Reachable.symm
      apply reach_walk _ f a (k - 1) (by omega)
      intro i hi1 hi2
      refine ⟨?_, hfne i (by omega)⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton, hwe]
      exact ⟨hlog i hi1 (by omega), hne_we i (by omega) (by omega) (by omega)⟩

end L414C



set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace L414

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

lemma diagProj_comp_of_imp {X : Type*} [Fintype X] [DecidableEq X] (P P' : X → Prop)
    [DecidablePred P] [DecidablePred P'] (h : ∀ x, P x → P' x) :
    (diagProj P).comp (diagProj P') = diagProj P := by
  ext v y
  rw [ContinuousLinearMap.comp_apply, diagProj_apply, diagProj_apply, diagProj_apply]
  by_cases hy : P y
  · rw [if_pos hy, if_pos hy, if_pos (h y hy)]
  · rw [if_neg hy, if_neg hy]

lemma diagProj_idem {X : Type*} [Fintype X] [DecidableEq X] (P : X → Prop) [DecidablePred P] :
    (diagProj P).comp (diagProj P) = diagProj P :=
  diagProj_comp_of_imp P P (fun _ h => h)

lemma norm_diagProj_le {X : Type*} [Fintype X] [DecidableEq X] (P P' : X → Prop)
    [DecidablePred P] [DecidablePred P'] (h : ∀ x, P x → P' x) (v : Hil X) :
    ‖diagProj P v‖ ≤ ‖diagProj P' v‖ := by
  have h2 : ‖diagProj P v‖ ^ 2 ≤ ‖diagProj P' v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro y _
    rw [diagProj_apply, diagProj_apply]
    by_cases hy : P y
    · rw [if_pos hy, if_pos (h y hy)]
    · rw [if_neg hy]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]; positivity
  nlinarith [norm_nonneg (diagProj P v), norm_nonneg (diagProj P' v)]

/-! ### The future retained weld projectors -/

variable {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W] {q : ℕ}

lemma retained_zero (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (ρ : Fin 3 × Edge × Edge) (t : ℕ) : retained l G A ρ t 0 = projRho l G W ρ := by
  rw [retained]

lemma retained_succ (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (ρ : Fin 3 × Edge × Edge) (t k : ℕ) :
    retained l G A ρ t (k + 1) = if k + 1 ≤ t then projRho l G W ρ
      else (projRho l G W ρ).comp ((stepV l G A (k + 1)).comp (retained l G A ρ t k)) := by
  rw [retained]

lemma retained_le (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (ρ : Fin 3 × Edge × Edge) (t : ℕ) : ∀ k, k ≤ t → retained l G A ρ t k = projRho l G W ρ
  | 0, _ => retained_zero A ρ t
  | k + 1, hk => by rw [retained_succ, if_pos hk]

lemma retained_comp_proj (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (ρ : Fin 3 × Edge × Edge) (t : ℕ) :
    ∀ k, (retained l G A ρ t k).comp (projRho l G W ρ) = retained l G A ρ t k
  | 0 => by rw [retained_zero]; exact diagProj_idem _
  | k + 1 => by
    rw [retained_succ]
    split_ifs
    · exact diagProj_idem _
    · rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
        retained_comp_proj A ρ t k]

lemma retained_pred (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (ρ : Fin 3 × Edge × Edge) (t' : ℕ) :
    ∀ m, retained l G A ρ t' (t' + 1 + m) =
      (retained l G A ρ (t' + 1) (t' + 1 + m)).comp
        ((stepV l G A (t' + 1)).comp (projRho l G W ρ)) := by
  intro m
  induction m with
  | zero =>
    rw [Nat.add_zero, retained_succ, if_neg (by omega), retained_le A ρ t' t' le_rfl,
      retained_le A ρ (t' + 1) (t' + 1) le_rfl]
  | succ m ih =>
    have e1 : t' + 1 + (m + 1) = (t' + 1 + m) + 1 := by omega
    rw [e1, retained_succ, retained_succ, if_neg (by omega), if_neg (by omega), ih]
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]

lemma Wret_pred (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (ρ : Fin 3 × Edge × Edge) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ numSteps q) :
    Wret l G A ρ (t - 1) =
      (Wret l G A ρ t).comp ((stepV l G A t).comp (projRho l G W ρ)) := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  unfold Wret
  have h := retained_pred (l := l) (G := G) A ρ t' (numSteps q - (t' + 1))
  rw [show t' + 1 + (numSteps q - (t' + 1)) = numSteps q by omega] at h
  rw [Nat.add_sub_cancel]
  exact h

lemma Wret_comp_proj (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (ρ : Fin 3 × Edge × Edge) (t : ℕ) :
    (Wret l G A ρ t).comp (projRho l G W ρ) = Wret l G A ρ t :=
  retained_comp_proj A ρ t _

lemma Wret_last (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (ρ : Fin 3 × Edge × Edge) : Wret l G A ρ (numSteps q) = projRho l G W ρ :=
  retained_le A ρ _ _ le_rfl

lemma recs_bot : recs (fun _ => ⊥ : EdgeDb l G) = ∅ := by
  unfold recs
  apply Finset.eq_empty_of_forall_notMem
  intro θ hθ
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter] at hθ
  obtain ⟨b, jj, ⟨_, hjj⟩, _⟩ := hθ
  simp at hjj

lemma psi0_proj (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (ρ : Fin 3 × Edge × Edge) : projRho l G W ρ (psiStep l G A 0) = 0 := by
  ext y
  unfold projRho
  rw [diagProj_apply]
  split_ifs with hy
  · show A.start y.1 * (WeldedPath.ket (emptyDb l G) : Hil (Db l G)) y.2 = 0
    have hne : y.2 ≠ emptyDb l G := by
      intro h
      rw [h] at hy
      unfold emptyDb at hy
      simp only at hy
      rw [recs_bot] at hy
      simp at hy
    simp [WeldedPath.ket, PiLp.single_apply, hne]
  · rfl

lemma psiStep_succ (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) (k : ℕ) :
    psiStep l G A (k + 1) = stepV l G A (k + 1) (psiStep l G A k) := by
  rw [psiStep]

lemma telescope {n : ℕ} (hn : Even n) (h16 : 16 ≤ n) {G : WeldedInstance n} (hG : G.IsValid)
    {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} (hq : 1 ≤ q)
    (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) :
    ∀ k, k ≤ numSteps q → Wret (n / 2) G A ρ k (psiStep (n / 2) G A k) =
      ∑ s ∈ Finset.range k, Wret (n / 2) G A ρ (s + 1)
        ((Adir (n / 2) G A ρ true (s + 1) + Adir (n / 2) G A ρ false (s + 1))
          (psiStep (n / 2) G A s))
  | 0, _ => by
    simp only [Finset.range_zero, Finset.sum_empty]
    have h1 := Wret_pred (l := n / 2) (G := G) A ρ 1 le_rfl (by unfold numSteps; omega)
    rw [show (1 : ℕ) - 1 = 0 from rfl] at h1
    rw [h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, psi0_proj, map_zero,
      map_zero]
  | k + 1, hk => by
    rw [Finset.sum_range_succ, ← telescope hn h16 hG hq A ρ hρ k (by omega), psiStep_succ]
    have hpred := Wret_pred (l := n / 2) (G := G) A ρ (k + 1) (by omega) hk
    rw [Nat.add_sub_cancel] at hpred
    have h412 := WeldedTreeHard.observation_4_12 n hn h16 G hG W q hq A (k + 1) (by omega) hk ρ hρ
    rw [← h412]
    have hsplit : psiStep (n / 2) G A k = projRho (n / 2) G W ρ (psiStep (n / 2) G A k) +
        (1 - projRho (n / 2) G W ρ) (psiStep (n / 2) G A k) := by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]; abel
    conv_lhs => rw [hsplit]
    rw [map_add, map_add, hpred]
    congr 1
    have hW : ∀ v, Wret (n / 2) G A ρ (k + 1) (projRho (n / 2) G W ρ v) =
        Wret (n / 2) G A ρ (k + 1) v := by
      intro v
      rw [← ContinuousLinearMap.comp_apply, Wret_comp_proj]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hW]

lemma rho_bound {n : ℕ} (hn : Even n) (h16 : 16 ≤ n) {G : WeldedInstance n} (hG : G.IsValid)
    {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} (hq : 1 ≤ q)
    (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (h60 : ∀ ρ ∈ weldRecords (n / 2) G, ∀ t, 1 ≤ t → t ≤ numSteps q → ∀ σ : Bool,
      ‖projBdry (n / 2) G W ρ σ
          (Wret (n / 2) G A ρ t (Adir (n / 2) G A ρ σ t (psiStep (n / 2) G A (t - 1))))‖ ^ 2 ≤
        Γ * ‖Adir (n / 2) G A ρ σ t (psiStep (n / 2) G A (t - 1))‖ ^ 2)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G)
    (Q : (QReg n × W) × Db (n / 2) G → Prop) [DecidablePred Q]
    (hQρ : ∀ x, Q x → (ρ.2.1, ρ.2.2) ∈ recs x.2.2)
    (hQb : ∀ x σ, Q x → Bdry (n / 2) G x.2 ρ σ) :
    ‖diagProj Q (psiStep (n / 2) G A (numSteps q))‖ ^ 2 ≤
      Γ * (2 * numSteps q) * ∑ s ∈ Finset.range (numSteps q), ∑ σ : Bool,
        ‖Adir (n / 2) G A ρ σ (s + 1) (psiStep (n / 2) G A s)‖ ^ 2 := by
  classical
  set T := numSteps q with hT
  have hQ : diagProj Q (psiStep (n / 2) G A T) =
      ∑ s ∈ Finset.range T, ∑ σ : Bool, diagProj Q (Wret (n / 2) G A ρ (s + 1)
        (Adir (n / 2) G A ρ σ (s + 1) (psiStep (n / 2) G A s))) := by
    have e1 : diagProj Q (psiStep (n / 2) G A T) =
        diagProj Q (projRho (n / 2) G W ρ (psiStep (n / 2) G A T)) := by
      rw [← ContinuousLinearMap.comp_apply]
      unfold projRho
      rw [diagProj_comp_of_imp Q _ hQρ]
    rw [e1, ← Wret_last (l := n / 2) (G := G) A ρ, telescope hn h16 hG hq A ρ hρ T le_rfl, map_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Fintype.sum_bool, ContinuousLinearMap.add_apply, map_add, map_add]
  have hterm : ∀ s ∈ Finset.range T, ∀ σ : Bool,
      ‖diagProj Q (Wret (n / 2) G A ρ (s + 1) (Adir (n / 2) G A ρ σ (s + 1)
        (psiStep (n / 2) G A s)))‖ ≤
        Real.sqrt Γ * ‖Adir (n / 2) G A ρ σ (s + 1) (psiStep (n / 2) G A s)‖ := by
    intro s hs σ
    have hs' : s + 1 ≤ T := by rw [Finset.mem_range] at hs; omega
    have h1 := h60 ρ hρ (s + 1) (by omega) hs' σ
    rw [Nat.add_sub_cancel] at h1
    have h2 := norm_diagProj_le Q (fun p : (QReg n × W) × Db (n / 2) G => Bdry (n / 2) G p.2 ρ σ)
      (fun x hx => hQb x σ hx) (Wret (n / 2) G A ρ (s + 1) (Adir (n / 2) G A ρ σ (s + 1)
        (psiStep (n / 2) G A s)))
    have h3 : ‖projBdry (n / 2) G W ρ σ (Wret (n / 2) G A ρ (s + 1)
        (Adir (n / 2) G A ρ σ (s + 1) (psiStep (n / 2) G A s)))‖ ≤
        Real.sqrt Γ * ‖Adir (n / 2) G A ρ σ (s + 1) (psiStep (n / 2) G A s)‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (Adir (n / 2) G A ρ σ (s + 1)
        (psiStep (n / 2) G A s))), ← Real.sqrt_mul hΓ]
      exact Real.sqrt_le_sqrt h1
    exact h2.trans h3
  set a : ℕ × Bool → ℝ := fun p => ‖Adir (n / 2) G A ρ p.2 (p.1 + 1) (psiStep (n / 2) G A p.1)‖
    with ha
  have hnorm : ‖diagProj Q (psiStep (n / 2) G A T)‖ ≤
      Real.sqrt Γ * ∑ p ∈ Finset.range T ×ˢ (Finset.univ : Finset Bool), a p := by
    rw [hQ, Finset.mul_sum, Finset.sum_product]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s hs => ?_))
    refine (norm_sum_le _ _).trans ?_
    exact Finset.sum_le_sum (fun σ _ => hterm s hs σ)
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range T ×ˢ (Finset.univ : Finset Bool)) (f := a)
  rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_bool] at hcs
  have hsum0 : 0 ≤ ∑ p ∈ Finset.range T ×ˢ (Finset.univ : Finset Bool), a p :=
    Finset.sum_nonneg (fun p _ => norm_nonneg _)
  have hsq : ‖diagProj Q (psiStep (n / 2) G A T)‖ ^ 2 ≤
      Γ * (∑ p ∈ Finset.range T ×ˢ (Finset.univ : Finset Bool), a p) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [mul_pow, Real.sq_sqrt hΓ] at h1
    exact h1
  calc ‖diagProj Q (psiStep (n / 2) G A T)‖ ^ 2
      ≤ Γ * (∑ p ∈ Finset.range T ×ˢ (Finset.univ : Finset Bool), a p) ^ 2 := hsq
    _ ≤ Γ * (↑(T * 2) * ∑ p ∈ Finset.range T ×ˢ (Finset.univ : Finset Bool), a p ^ 2) :=
        mul_le_mul_of_nonneg_left hcs hΓ
    _ = Γ * (2 * T) * ∑ s ∈ Finset.range T, ∑ σ : Bool,
        ‖Adir (n / 2) G A ρ σ (s + 1) (psiStep (n / 2) G A s)‖ ^ 2 := by
      rw [Finset.sum_product, ha]; push_cast; ring

lemma psi_norm_le {n : ℕ} {G : WeldedInstance n} (hG : G.IsValid) {W : Type} [Fintype W]
    [DecidableEq W] {q : ℕ} (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (t : ℕ) : ‖psiStep (n / 2) G A t‖ ≤ 1 := (L413.psi_norm A t).le

lemma crossing {n : ℕ} (hn : Even n) (h16 : 16 ≤ n) {G : WeldedInstance n} (hG : G.IsValid)
    (I : Db (n / 2) G) (hI : MeetsR (n / 2) G I) :
    ∃ ρ ∈ weldRecords (n / 2) G, (ρ.2.1, ρ.2.2) ∈ recs I.2 ∧ ∀ σ, Bdry (n / 2) G I ρ σ :=
  L414C.crossing hn h16 hG I hI

open Classical in
/-- A canonical crossed weld record of a database. -/
noncomputable def canon {n : ℕ} (G : WeldedInstance n) (I : Db (n / 2) G) :
    Option (Fin 3 × Edge × Edge) :=
  if h : ∃ ρ ∈ weldRecords (n / 2) G, (ρ.2.1, ρ.2.2) ∈ recs I.2 ∧ ∀ σ, Bdry (n / 2) G I ρ σ
  then some (Classical.choose h) else none

lemma canon_spec {n : ℕ} (G : WeldedInstance n) (I : Db (n / 2) G) (ρ : Fin 3 × Edge × Edge)
    (h : canon G I = some ρ) :
    ρ ∈ weldRecords (n / 2) G ∧ (ρ.2.1, ρ.2.2) ∈ recs I.2 ∧ ∀ σ, Bdry (n / 2) G I ρ σ := by
  unfold canon at h
  split_ifs at h with h1
  · obtain rfl := Option.some_injective _ h
    exact Classical.choose_spec h1

lemma canon_some {n : ℕ} (hn : Even n) (h16 : 16 ≤ n) {G : WeldedInstance n} (hG : G.IsValid)
    (I : Db (n / 2) G) (hI : MeetsR (n / 2) G I) : ∃ ρ, canon G I = some ρ := by
  unfold canon
  rw [dif_pos (crossing hn h16 hG I hI)]
  exact ⟨_, rfl⟩

end L414

open WeldedTreeHard

theorem solution (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (W : Type) [Fintype W] [DecidableEq W] (q : ℕ) (hq : 1 ≤ q) (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (h60 : ∀ ρ ∈ weldRecords (n / 2) G, ∀ t, 1 ≤ t → t ≤ numSteps q → ∀ σ : Bool,
      ‖projBdry (n / 2) G W ρ σ
          (Wret (n / 2) G A ρ t (Adir (n / 2) G A ρ σ t (psiStep (n / 2) G A (t - 1))))‖ ^ 2 ≤
        Γ * ‖Adir (n / 2) G A ρ σ t (psiStep (n / 2) G A (t - 1))‖ ^ 2) :
    ‖projR (n / 2) G W (psiStep (n / 2) G A (numSteps q))‖ ^ 2 ≤
      8 * (numSteps q : ℝ) ^ 2 * Γ := by
  classical
  set T := numSteps q with hT
  set ψ := psiStep (n / 2) G A T with hψ
  have hQ : ∀ ρ ∈ weldRecords (n / 2) G,
      ‖diagProj (fun x : (QReg n × W) × Db (n / 2) G => L414.canon G x.2 = some ρ) ψ‖ ^ 2 ≤
        Γ * (2 * T) * ∑ s ∈ Finset.range T, ∑ σ : Bool,
          ‖Adir (n / 2) G A ρ σ (s + 1) (psiStep (n / 2) G A s)‖ ^ 2 :=
    fun ρ hρ => L414.rho_bound hn h16 hG hq A Γ hΓ h60 ρ hρ _
      (fun x hx => (L414.canon_spec G x.2 ρ hx).2.1)
      (fun x σ hx => (L414.canon_spec G x.2 ρ hx).2.2 σ)
  have hR : ‖projR (n / 2) G W ψ‖ ^ 2 ≤ ∑ ρ ∈ weldRecords (n / 2) G,
      ‖diagProj (fun x : (QReg n × W) × Db (n / 2) G => L414.canon G x.2 = some ρ) ψ‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro y _
    unfold projR
    rw [L414.diagProj_apply]
    simp_rw [L414.diagProj_apply]
    split_ifs with hy
    · obtain ⟨ρ0, h0⟩ := L414.canon_some hn h16 hG y.2 hy
      have hρ0 := (L414.canon_spec G y.2 ρ0 h0).1
      refine le_trans ?_ (Finset.single_le_sum (f := fun ρ =>
        ‖(if L414.canon G y.2 = some ρ then ψ y else 0)‖ ^ 2) (fun ρ _ => by positivity) hρ0)
      simp [h0]
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact Finset.sum_nonneg (fun ρ _ => by positivity)
  have h413 : ∀ s ∈ Finset.range T, ∑ ρ ∈ weldRecords (n / 2) G, ∑ σ : Bool,
      ‖Adir (n / 2) G A ρ σ (s + 1) (psiStep (n / 2) G A s)‖ ^ 2 ≤ 4 := by
    intro s hs
    rw [Finset.mem_range] at hs
    have h1 := lemma_4_13 n hn h16 G hG W q hq A (s + 1) (by omega) (by omega)
      (psiStep (n / 2) G A s)
    have h2 := L414.psi_norm_le hG A s
    have h3 : ‖psiStep (n / 2) G A s‖ ^ 2 ≤ 1 := by
      have := norm_nonneg (psiStep (n / 2) G A s)
      nlinarith
    linarith
  calc ‖projR (n / 2) G W ψ‖ ^ 2
      ≤ ∑ ρ ∈ weldRecords (n / 2) G,
          ‖diagProj (fun x : (QReg n × W) × Db (n / 2) G => L414.canon G x.2 = some ρ) ψ‖ ^ 2 := hR
    _ ≤ ∑ ρ ∈ weldRecords (n / 2) G, Γ * (2 * T) * ∑ s ∈ Finset.range T, ∑ σ : Bool,
          ‖Adir (n / 2) G A ρ σ (s + 1) (psiStep (n / 2) G A s)‖ ^ 2 := Finset.sum_le_sum hQ
    _ = Γ * (2 * T) * ∑ s ∈ Finset.range T, ∑ ρ ∈ weldRecords (n / 2) G, ∑ σ : Bool,
          ‖Adir (n / 2) G A ρ σ (s + 1) (psiStep (n / 2) G A s)‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ Γ * (2 * T) * ∑ s ∈ Finset.range T, (4 : ℝ) := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum h413)
      positivity
    _ = 8 * (T : ℝ) ^ 2 * Γ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
