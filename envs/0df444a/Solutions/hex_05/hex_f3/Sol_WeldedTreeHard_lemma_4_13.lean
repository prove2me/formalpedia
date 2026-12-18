-- Prove2me | solution 1 for WeldedTreeHard.lemma_4_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:24:49.753393+00:00
-- url     : https://prove2.me/submissions/246ef056-db55-4e4a-95d0-842921d8af40

import Mathlib
import Definitions.hex_a8.hex_42.Def_WeldedTreeHard_Escape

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

end L413

open WeldedTreeHard

/-- **Lemma 4.13** (Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 4.13, p. 29). For any `t ∈ [T]` and vector
`|ψ⟩`, `Σ_ρ Σ_{σ ∈ {→,←}} ‖A^σ_{ρ,t} |ψ⟩‖² ≤ 4 ‖|ψ⟩‖²` (58). -/
theorem solution (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (W : Type) [Fintype W] [DecidableEq W] (q : ℕ) (hq : 1 ≤ q) (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ numSteps q)
    (ψ : Hil ((QReg n × W) × Db (n / 2) G)) :
    ∑ ρ ∈ weldRecords (n / 2) G, ∑ σ : Bool, ‖Adir (n / 2) G A ρ σ t ψ‖ ^ 2 ≤ 4 * ‖ψ‖ ^ 2 := by
  classical
  by_cases hedge : 1 ≤ t ∧ ((t - 1) % 8 = 2 ∨ (t - 1) % 8 = 6)
  · set V := liftOracle (W := W) (pCedgFresh (n / 2) G) with hVdef
    set Dψ : Hil ((QReg n × W) × Db (n / 2) G) :=
      ∑ y, ((V (WeldedPath.ket y)) y * ψ y) • WeldedPath.ket y with hDdef
    set w := V ψ - Dψ with hwdef
    have hw : ∀ y, w y = (V ψ) y - (V (WeldedPath.ket y)) y * ψ y := by
      intro y
      rw [hwdef, PiLp.sub_apply, hDdef, L413.sum_smul_ket_apply]
    have hVn : ∀ φ, ‖V φ‖ = ‖φ‖ := fun φ => L413.liftOracle_norm _ L413.pCedgFresh_norm φ
    have hD : ‖Dψ‖ ≤ ‖ψ‖ := by
      have hpt : ∀ y, ‖Dψ y‖ ≤ 1 * ‖ψ y‖ := by
        intro y
        rw [hDdef, L413.sum_smul_ket_apply, norm_mul, one_mul]
        have h1 : ‖(V (WeldedPath.ket y)) y‖ ≤ 1 := by
          calc ‖(V (WeldedPath.ket y)) y‖ ≤ ‖V (WeldedPath.ket y)‖ := L413.coord_le_norm _ _
            _ = ‖(WeldedPath.ket y : Hil ((QReg n × W) × Db (n / 2) G))‖ := hVn _
            _ = 1 := by simp [WeldedPath.ket]
        calc ‖(V (WeldedPath.ket y)) y‖ * ‖ψ y‖ ≤ 1 * ‖ψ y‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = ‖ψ y‖ := one_mul _
      have := L413.norm_le_of_pointwise Dψ ψ 1 zero_le_one hpt
      simpa using this
    have hwn : ‖w‖ ≤ 2 * ‖ψ‖ := by
      calc ‖w‖ ≤ ‖V ψ‖ + ‖Dψ‖ := norm_sub_le _ _
        _ ≤ ‖ψ‖ + ‖ψ‖ := add_le_add (le_of_eq (hVn ψ)) hD
        _ = 2 * ‖ψ‖ := by ring
    have hA : ∀ ρ ∈ weldRecords (n / 2) G, ∀ (σ : Bool) (y : (QReg n × W) × Db (n / 2) G),
        ‖(Adir (n / 2) G A ρ σ t ψ) y‖ ^ 2 = if L413.Zc ρ σ y then ‖w y‖ ^ 2 else 0 := by
      intro ρ hρ σ y
      rw [L413.Adir_vec hG A ρ hρ σ t hedge ψ y]
      split_ifs with hz
      · rw [hw]
      · simp
    have hy : ∀ y : (QReg n × W) × Db (n / 2) G,
        ∑ ρ ∈ weldRecords (n / 2) G, ∑ σ : Bool, ‖(Adir (n / 2) G A ρ σ t ψ) y‖ ^ 2 ≤
          ‖w y‖ ^ 2 := by
      intro y
      rw [Finset.sum_congr rfl (fun ρ hρ => Finset.sum_congr rfl (fun σ _ => hA ρ hρ σ y))]
      by_cases hex : ∃ ρ ∈ weldRecords (n / 2) G, ∃ σ : Bool, L413.Zc ρ σ y
      · obtain ⟨ρ0, hρ0, σ0, hz0⟩ := hex
        rw [Finset.sum_eq_single ρ0]
        · rw [Fintype.sum_eq_single σ0]
          · rw [if_pos hz0]
          · intro σ hσ
            rw [if_neg]
            intro hz
            exact hσ (L413.Zc_unique hG y ρ0 ρ0 hρ0 hρ0 σ σ0 hz hz0).2
        · intro ρ hρ hne
          apply Finset.sum_eq_zero
          intro σ _
          rw [if_neg]
          intro hz
          exact hne (L413.Zc_unique hG y ρ ρ0 hρ hρ0 σ σ0 hz hz0).1
        · intro h; exact absurd hρ0 h
      · push_neg at hex
        rw [Finset.sum_eq_zero]
        · positivity
        · intro ρ hρ
          apply Finset.sum_eq_zero
          intro σ _
          rw [if_neg (hex ρ hρ σ)]
    have hswap : ∑ ρ ∈ weldRecords (n / 2) G, ∑ σ : Bool, ‖Adir (n / 2) G A ρ σ t ψ‖ ^ 2 =
        ∑ y, ∑ ρ ∈ weldRecords (n / 2) G, ∑ σ : Bool, ‖(Adir (n / 2) G A ρ σ t ψ) y‖ ^ 2 := by
      simp_rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_congr rfl (fun ρ _ => Finset.sum_comm), Finset.sum_comm]
    calc ∑ ρ ∈ weldRecords (n / 2) G, ∑ σ : Bool, ‖Adir (n / 2) G A ρ σ t ψ‖ ^ 2
        = ∑ y, ∑ ρ ∈ weldRecords (n / 2) G, ∑ σ : Bool,
            ‖(Adir (n / 2) G A ρ σ t ψ) y‖ ^ 2 := hswap
      _ ≤ ∑ y, ‖w y‖ ^ 2 := Finset.sum_le_sum (fun y _ => hy y)
      _ = ‖w‖ ^ 2 := (EuclideanSpace.norm_sq_eq w).symm
      _ ≤ (2 * ‖ψ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwn 2
      _ = 4 * ‖ψ‖ ^ 2 := by ring
  · have h0 : ∀ ρ σ, Adir (n / 2) G A ρ σ t = 0 := by
      intro ρ σ; unfold Adir; rw [if_neg hedge]
    simp only [h0, ContinuousLinearMap.zero_apply, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    positivity
