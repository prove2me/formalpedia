-- Prove2me | solution 1 for ApproxQCA1D.proposition_2_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:04:41.799457+00:00
-- url     : https://prove2.me/submissions/cd8399ef-4840-409e-8a22-c29216fec395

import Mathlib
import Definitions.hex_9c.hex_80.Def_ApproxQCA1D_OpAlg
import Definitions.hex_e7.hex_1b.Def_ApproxQCA1D_SpinChain

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator

open ApproxQCA1D

namespace P23

section SiteOps
variable {S : Type*} [Fintype S] [DecidableEq S] {d : S → ℕ}

lemma sum_update (τ : Config d) (x : S) (F : Config d → ℂ) :
    ∑ ρ : Config d, (if ∀ y, y ≠ x → ρ y = τ y then F ρ else 0)
      = ∑ c : Fin (d x), F (Function.update τ x c) := by
  rw [← Finset.sum_filter]
  have himg : (Finset.univ.filter fun ρ : Config d => ∀ y, y ≠ x → ρ y = τ y)
      = Finset.univ.image (fun c => Function.update τ x c) := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨ρ x, ?_⟩
      funext y
      by_cases hy : y = x
      · subst hy; simp
      · rw [Function.update_of_ne hy, h y hy]
    · rintro ⟨c, rfl⟩ y hy
      rw [Function.update_of_ne hy]
  rw [himg, Finset.sum_image]
  intro c _ c' _ h
  have := congrFun h x
  simpa using this

lemma siteOp_apply (x : S) (m : Matrix (Fin (d x)) (Fin (d x)) ℂ) (σ τ : Config d) :
    siteOp d x m σ τ = if ∀ y, y ≠ x → σ y = τ y then m (σ x) (τ x) else 0 := rfl

lemma siteOp_mul (x : S) (m m' : Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    siteOp d x m * siteOp d x m' = siteOp d x (m * m') := by
  ext σ τ
  rw [Matrix.mul_apply, siteOp_apply x (m * m')]
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · rw [if_pos h, Matrix.mul_apply]
    have e : ∀ ρ : Config d, siteOp d x m σ ρ * siteOp d x m' ρ τ
        = if ∀ y, y ≠ x → ρ y = τ y then m (σ x) (ρ x) * m' (ρ x) (τ x) else 0 := by
      intro ρ
      rw [siteOp_apply, siteOp_apply]
      by_cases hρ : ∀ y, y ≠ x → ρ y = τ y
      · rw [if_pos hρ, if_pos hρ, if_pos (fun y hy => (h y hy).trans (hρ y hy).symm)]
      · rw [if_neg hρ, if_neg hρ, mul_zero]
    simp only [e]
    rw [sum_update τ x]
    simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro ρ _
    rw [siteOp_apply, siteOp_apply]
    by_cases h1 : ∀ y, y ≠ x → σ y = ρ y
    · by_cases h2 : ∀ y, y ≠ x → ρ y = τ y
      · exact absurd (fun y hy => (h1 y hy).trans (h2 y hy)) h
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma siteOp_mul_ne {x y : S} (hxy : x ≠ y) (m : Matrix (Fin (d x)) (Fin (d x)) ℂ)
    (m' : Matrix (Fin (d y)) (Fin (d y)) ℂ) (σ τ : Config d) :
    (siteOp d x m * siteOp d y m') σ τ
      = if ∀ z, z ≠ x → z ≠ y → σ z = τ z then m (σ x) (τ x) * m' (σ y) (τ y) else 0 := by
  rw [Matrix.mul_apply]
  have e : ∀ ρ : Config d, siteOp d x m σ ρ * siteOp d y m' ρ τ
      = if ∀ z, z ≠ y → ρ z = τ z then
          (if ∀ z, z ≠ x → σ z = ρ z then m (σ x) (ρ x) else 0) * m' (ρ y) (τ y) else 0 := by
    intro ρ
    rw [siteOp_apply, siteOp_apply]
    by_cases hρ : ∀ z, z ≠ y → ρ z = τ z
    · rw [if_pos hρ, if_pos hρ]
    · rw [if_neg hρ, if_neg hρ, mul_zero]
  simp only [e]
  rw [sum_update τ y]
  simp only [Function.update_self, Function.update_of_ne hxy]
  rw [Finset.sum_eq_single (σ y)]
  · by_cases h : ∀ z, z ≠ x → z ≠ y → σ z = τ z
    · rw [if_pos h, if_pos]
      intro z hz
      by_cases hzy : z = y
      · subst hzy; simp
      · rw [Function.update_of_ne hzy]; exact h z hz hzy
    · rw [if_neg h, if_neg]
      · simp
      · intro h'
        apply h
        intro z hz hzy
        have := h' z hz
        rwa [Function.update_of_ne hzy] at this
  · intro c _ hc
    rw [if_neg, zero_mul]
    intro h'
    have := h' y (Ne.symm hxy)
    rw [Function.update_self] at this
    exact hc this.symm
  · simp

lemma siteOp_comm {x y : S} (hxy : x ≠ y) (m : Matrix (Fin (d x)) (Fin (d x)) ℂ)
    (m' : Matrix (Fin (d y)) (Fin (d y)) ℂ) :
    siteOp d x m * siteOp d y m' = siteOp d y m' * siteOp d x m := by
  ext σ τ
  rw [siteOp_mul_ne hxy, siteOp_mul_ne (Ne.symm hxy)]
  have : (∀ z, z ≠ x → z ≠ y → σ z = τ z) ↔ (∀ z, z ≠ y → z ≠ x → σ z = τ z) :=
    ⟨fun h z h1 h2 => h z h2 h1, fun h z h1 h2 => h z h2 h1⟩
  by_cases h : ∀ z, z ≠ x → z ≠ y → σ z = τ z
  · rw [if_pos h, if_pos (this.mp h), mul_comm]
  · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]

lemma siteOp_star (x : S) (m : Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    star (siteOp d x m) = siteOp d x (star m) := by
  ext σ τ
  rw [Matrix.star_apply, siteOp_apply, siteOp_apply]
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · rw [if_pos (fun y hy => (h y hy).symm), if_pos h, Matrix.star_apply]
  · rw [if_neg (fun h' => h (fun y hy => (h' y hy).symm)), if_neg h, star_zero]

lemma siteOp_add (x : S) (m m' : Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    siteOp d x (m + m') = siteOp d x m + siteOp d x m' := by
  ext σ τ
  simp only [Matrix.add_apply, siteOp_apply]
  split_ifs <;> simp

lemma siteOp_smul (x : S) (c : ℂ) (m : Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    siteOp d x (c • m) = c • siteOp d x m := by
  ext σ τ
  simp only [Matrix.smul_apply, siteOp_apply, smul_eq_mul]
  split_ifs <;> simp

lemma siteOp_zero (x : S) : siteOp d x 0 = 0 := by
  ext σ τ; simp [siteOp_apply]

lemma siteOp_one (x : S) : siteOp d x 1 = 1 := by
  ext σ τ
  rw [siteOp_apply]
  have e1 : (1 : Obs d) σ τ = if σ = τ then 1 else 0 := Matrix.one_apply
  rw [e1]
  by_cases h : σ = τ
  · subst h; simp
  · rw [if_neg h]
    by_cases h' : ∀ y, y ≠ x → σ y = τ y
    · rw [if_pos h', Matrix.one_apply_ne]
      intro hx
      apply h
      funext y
      by_cases hy : y = x
      · subst hy; exact hx
      · exact h' y hy
    · rw [if_neg h']

lemma siteOp_sum (x : S) {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    siteOp d x (∑ i ∈ s, f i) = ∑ i ∈ s, siteOp d x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [siteOp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, siteOp_add, ih]

lemma siteOp_mem {X : Set S} {x : S} (hx : x ∈ X) (m : Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    siteOp d x m ∈ regionAlg d X :=
  StarAlgebra.subset_adjoin ℂ _ (Set.mem_biUnion hx (Set.mem_range_self m))

lemma region_comm {Y Z : Set S} (h : Disjoint Y Z) {a b : Obs d} (ha : a ∈ regionAlg d Y)
    (hb : b ∈ regionAlg d Z) : a * b = b * a := by
  have h1 : ∀ x ∈ Y, ∀ m : Matrix (Fin (d x)) (Fin (d x)) ℂ,
      regionAlg d Z ≤ StarSubalgebra.centralizer ℂ {siteOp d x m} := by
    intro x hx m
    apply StarAlgebra.adjoin_le
    intro w hw
    simp only [Set.mem_iUnion, Set.mem_range] at hw
    obtain ⟨z, hz, m', rfl⟩ := hw
    rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    have hxz : x ≠ z := fun e => Set.disjoint_left.mp h hx (e ▸ hz)
    exact ⟨siteOp_comm hxz m m', by rw [siteOp_star]; exact siteOp_comm hxz _ _⟩
  have h2 : regionAlg d Y ≤ StarSubalgebra.centralizer ℂ (regionAlg d Z : Set (Obs d)) := by
    apply StarAlgebra.adjoin_le
    intro w hw
    simp only [Set.mem_iUnion, Set.mem_range] at hw
    obtain ⟨x, hx, m, rfl⟩ := hw
    rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
    intro g hg
    have k1 := ((StarSubalgebra.mem_centralizer_iff ℂ).mp (h1 x hx m hg)) _ rfl
    have k2 := ((StarSubalgebra.mem_centralizer_iff ℂ).mp (h1 x hx m (star_mem hg))) _ rfl
    exact ⟨k1.1.symm, k2.1.symm⟩
  have := ((StarSubalgebra.mem_centralizer_iff ℂ).mp (h2 ha)) b hb
  exact this.1.symm

end SiteOps

end P23

namespace P23

section SignedPerm

/-- index set of the signed permutation matrices on `Fin k`. -/
abbrev SP (k : ℕ) := Equiv.Perm (Fin k) × (Fin k → Bool)

def sgnB (b : Bool) : ℂ := if b then -1 else 1

lemma sgnB_xor (p q : Bool) : sgnB (xor p q) = sgnB p * sgnB q := by
  cases p <;> cases q <;> simp [sgnB]

lemma sgnB_sq (p : Bool) : sgnB p * sgnB p = 1 := by cases p <;> simp [sgnB]

lemma star_sgnB (p : Bool) : star (sgnB p) = sgnB p := by cases p <;> simp [sgnB]

/-- the signed permutation matrix. -/
def spU {k : ℕ} (i : SP k) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun a b => if a = i.1 b then sgnB (i.2 b) else 0

def spMul {k : ℕ} (i j : SP k) : SP k := (i.1 * j.1, fun b => xor (i.2 (j.1 b)) (j.2 b))

lemma spU_apply {k : ℕ} (i : SP k) (a b : Fin k) :
    spU i a b = if a = i.1 b then sgnB (i.2 b) else 0 := rfl

lemma spU_spMul_apply {k : ℕ} (i j : SP k) (a b : Fin k) :
    spU (spMul i j) a b = if a = i.1 (j.1 b) then sgnB (i.2 (j.1 b)) * sgnB (j.2 b) else 0 := by
  rw [spU_apply, ← sgnB_xor]
  rfl

lemma spU_mul {k : ℕ} (i j : SP k) : spU i * spU j = spU (spMul i j) := by
  ext a b
  rw [Matrix.mul_apply, spU_spMul_apply]
  simp only [spU_apply]
  rw [Finset.sum_eq_single (j.1 b)]
  · rw [if_pos rfl]
    split_ifs <;> simp
  · intro c _ hc; rw [if_neg hc, mul_zero]
  · simp

lemma star_spU_apply {k : ℕ} (i : SP k) (a b : Fin k) :
    star (spU i) a b = if b = i.1 a then sgnB (i.2 a) else 0 := by
  rw [Matrix.star_apply, spU_apply]
  split_ifs <;> simp [star_sgnB]

lemma spU_unit {k : ℕ} (i : SP k) : star (spU i) * spU i = 1 ∧ spU i * star (spU i) = 1 := by
  constructor
  · ext a b
    rw [Matrix.mul_apply]
    simp only [star_spU_apply, spU_apply]
    rw [Finset.sum_eq_single (i.1 a)]
    · rw [if_pos rfl]
      by_cases hab : a = b
      · subst hab; rw [if_pos rfl, sgnB_sq, Matrix.one_apply_eq]
      · rw [if_neg (fun h => hab (i.1.injective h)), mul_zero, Matrix.one_apply_ne hab]
    · intro c _ hc; rw [if_neg hc, zero_mul]
    · simp
  · ext a b
    rw [Matrix.mul_apply]
    simp only [star_spU_apply, spU_apply]
    rw [Finset.sum_eq_single (i.1.symm a)]
    · rw [if_pos (by simp)]
      by_cases hab : a = b
      · subst hab; rw [if_pos (by simp), sgnB_sq, Matrix.one_apply_eq]
      · rw [if_neg (by simpa using (fun h => hab h.symm)), mul_zero, Matrix.one_apply_ne hab]
    · intro c _ hc
      rw [if_neg, zero_mul]
      intro h; apply hc; rw [h]; simp
    · simp

lemma spU_mem_unitary {k : ℕ} (i : SP k) : spU i ∈ unitary (Matrix (Fin k) (Fin k) ℂ) :=
  Unitary.mem_iff.mpr (spU_unit i)

lemma spMul_bij {k : ℕ} (i : SP k) : Function.Bijective (spMul i) := by
  rw [← Finite.injective_iff_bijective]
  intro j j' h
  simp only [spMul, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hj1 : j.1 = j'.1 := mul_left_cancel h1
  refine Prod.ext hj1 ?_
  funext b
  have := congrFun h2 b
  rw [hj1] at this
  cases h3 : j.2 b <;> cases h4 : j'.2 b <;> simp_all

lemma single_eq_spU {k : ℕ} (a b : Fin k) :
    Matrix.single a b (1 : ℂ) = (1 / 2 : ℂ) • (spU (Equiv.swap a b, fun _ => false)
      + spU (Equiv.swap a b, fun c => decide (c ≠ b))) := by
  ext a' c
  simp only [Matrix.smul_apply, Matrix.add_apply, spU_apply, smul_eq_mul,
    Matrix.single_apply]
  by_cases hc : c = b
  · subst hc
    simp only [Equiv.swap_apply_right, ne_eq, not_true_eq_false, decide_false]
    by_cases ha : a' = a
    · subst ha; simp [sgnB]; norm_num
    · simp [ha, Ne.symm ha]
  · have : decide (c ≠ b) = true := by simp [hc]
    rw [this]
    simp only [sgnB]
    by_cases h : a' = (Equiv.swap a b) c
    · simp [h, hc, Ne.symm hc]
    · simp [h]
      intro h1 h2; exact hc h2.symm

lemma comm_of_spU {k : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (φ : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] A) (w : A)
    (h : ∀ i, φ (spU i) * w = w * φ (spU i)) (m : Matrix (Fin k) (Fin k) ℂ) :
    φ m * w = w * φ m := by
  have hs : ∀ a b : Fin k, φ (Matrix.single a b 1) * w = w * φ (Matrix.single a b 1) := by
    intro a b
    rw [single_eq_spU, map_smul, map_add, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
      h, h]
  rw [Matrix.matrix_eq_sum_single m]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [show Matrix.single a b (m a b) = m a b • Matrix.single a b 1 by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]]
  rw [map_smul, smul_mul_assoc, mul_smul_comm, hs]

end SignedPerm

section Averages
variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℂ A]

/-- the average of the conjugations by a finite family. -/
noncomputable def avgC {J : Type*} [Fintype J] (U : J → A) (w : A) : A :=
  ((Fintype.card J : ℂ)⁻¹) • ∑ j, U j * w * star (U j)

lemma avgC_sub {J : Type*} [Fintype J] (U : J → A) (w w' : A) :
    avgC U (w - w') = avgC U w - avgC U w' := by
  unfold avgC
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro j _
  rw [mul_sub, sub_mul]

lemma avgC_star {J : Type*} [Fintype J] [StarModule ℂ A] (U : J → A) (w : A) :
    star (avgC U w) = avgC U (star w) := by
  unfold avgC
  rw [star_smul, star_sum]
  congr 1
  · simp
  · apply Finset.sum_congr rfl; intro j _
    rw [star_mul, star_mul, star_star, mul_assoc]

lemma avgC_norm_le {J : Type*} [Fintype J] [Nonempty J] (U : J → A) (hU : ∀ j, U j ∈ unitary A)
    (w : A) : ‖avgC U w‖ ≤ ‖w‖ := by
  unfold avgC
  rw [norm_smul]
  have hcard : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have h1 : ‖∑ j, U j * w * star (U j)‖ ≤ ∑ _j : J, ‖w‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (hU j)),
      CStarRing.norm_mem_unitary_mul _ (hU j)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have : ‖((Fintype.card J : ℂ))⁻¹‖ = ((Fintype.card J : ℝ))⁻¹ := by
    rw [norm_inv]; simp
  rw [this]
  calc (↑(Fintype.card J))⁻¹ * ‖∑ j, U j * w * star (U j)‖
      ≤ (↑(Fintype.card J))⁻¹ * (↑(Fintype.card J) * ‖w‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ‖w‖ := by field_simp

lemma avgC_norm_sub {J : Type*} [Fintype J] [Nonempty J] (U : J → A) (hU : ∀ j, U j ∈ unitary A)
    (w : A) (C : ℝ) (h : ∀ j, ‖U j * w - w * U j‖ ≤ C) : ‖w - avgC U w‖ ≤ C := by
  have hcard : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hw : w = ((Fintype.card J : ℂ)⁻¹) • ∑ _j : J, w := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast hcard.ne'), one_smul]
  have e : w - avgC U w = ((Fintype.card J : ℂ)⁻¹) • ∑ j, (w * U j - U j * w) * star (U j) := by
    unfold avgC
    nth_rewrite 1 [hw]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    have hu := (Unitary.mem_iff.mp (hU j)).2
    rw [sub_mul, mul_assoc w, hu, mul_one]
  rw [e, norm_smul]
  have h1 : ‖∑ j, (w * U j - U j * w) * star (U j)‖ ≤ ∑ _j : J, C := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (hU j)), norm_sub_rev]
    exact h j
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have : ‖((Fintype.card J : ℂ))⁻¹‖ = ((Fintype.card J : ℝ))⁻¹ := by
    rw [norm_inv]; simp
  rw [this]
  calc (↑(Fintype.card J))⁻¹ * ‖∑ j, (w * U j - U j * w) * star (U j)‖
      ≤ (↑(Fintype.card J))⁻¹ * (↑(Fintype.card J) * C) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C := by field_simp

lemma avgC_comm_of {J : Type*} [Fintype J] (U : J → A) (h : A)
    (hc : ∀ j, h * U j = U j * h ∧ h * star (U j) = star (U j) * h) (w : A) :
    h * avgC U w - avgC U w * h = avgC U (h * w - w * h) := by
  unfold avgC
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro j _
  have e1 : h * (U j * w * star (U j)) = U j * (h * w) * star (U j) := by
    rw [← mul_assoc, ← mul_assoc, (hc j).1, mul_assoc (U j) h w]
  have e2 : U j * w * star (U j) * h = U j * (w * h) * star (U j) := by
    rw [mul_assoc, (hc j).2.symm, ← mul_assoc, mul_assoc (U j) w h]
  rw [e1, e2, ← sub_mul, ← mul_sub]

lemma avgC_invariant {J : Type*} [Fintype J] (U : J → A) (hU : ∀ j, U j ∈ unitary A)
    (φ : J → J → J) (hφ : ∀ i, Function.Bijective (φ i)) (hmul : ∀ i j, U i * U j = U (φ i j))
    (w : A) (i : J) : U i * avgC U w = avgC U w * U i := by
  have key : U i * avgC U w * star (U i) = avgC U w := by
    unfold avgC
    rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1
    have e : ∀ j, U i * (U j * w * star (U j)) * star (U i) = U (φ i j) * w * star (U (φ i j)) := by
      intro j
      rw [← hmul, star_mul]
      simp only [mul_assoc]
    simp only [e]
    exact Function.Bijective.sum_comp (hφ i) (fun j => U j * w * star (U j))
  have hu := (Unitary.mem_iff.mp (hU i)).1
  calc U i * avgC U w = U i * avgC U w * (star (U i) * U i) := by rw [hu, mul_one]
    _ = (U i * avgC U w * star (U i)) * U i := by simp only [mul_assoc]
    _ = avgC U w * U i := by rw [key]

lemma avgC_prod {I J : Type*} [Fintype I] [Fintype J] (U : I → A) (V : J → A) (w : A) :
    avgC (fun p : I × J => U p.1 * V p.2) w = avgC U (avgC V w) := by
  unfold avgC
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, ← smul_smul]
  congr 1
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl; intro j _
  rw [star_mul]
  simp only [mul_assoc]

end Averages

end P23

namespace P23

section RegionCommutant
variable {S : Type*} [Fintype S] [DecidableEq S] {d : S → ℕ}

lemma sum_update' (τ : Config d) (x : S) (F : Config d → ℂ) :
    ∑ ρ : Config d, (if ∀ y, y ≠ x → τ y = ρ y then F ρ else 0)
      = ∑ c : Fin (d x), F (Function.update τ x c) := by
  rw [← sum_update τ x F]
  apply Finset.sum_congr rfl
  intro ρ _
  have : (∀ y, y ≠ x → τ y = ρ y) ↔ (∀ y, y ≠ x → ρ y = τ y) :=
    ⟨fun h y hy => (h y hy).symm, fun h y hy => (h y hy).symm⟩
  by_cases h : ∀ y, y ≠ x → ρ y = τ y
  · rw [if_pos h, if_pos (this.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (this.mp h'))]

/-- product matrix units on the sites of `T`. -/
def PU (T : Finset S) (σ0 τ0 : Config d) : Obs d :=
  Matrix.of fun σ τ => if (∀ y ∈ T, σ y = σ0 y ∧ τ y = τ0 y) ∧ (∀ y, y ∉ T → σ y = τ y) then 1 else 0

lemma PU_apply (T : Finset S) (σ0 τ0 σ τ : Config d) :
    PU T σ0 τ0 σ τ = if (∀ y ∈ T, σ y = σ0 y ∧ τ y = τ0 y) ∧ (∀ y, y ∉ T → σ y = τ y) then 1 else 0 :=
  rfl

lemma PU_empty (σ0 τ0 : Config d) : PU ∅ σ0 τ0 = (1 : Obs d) := by
  ext σ τ
  rw [PU_apply]
  have e1 : (1 : Obs d) σ τ = if σ = τ then 1 else 0 := Matrix.one_apply
  rw [e1]
  apply if_congr _ rfl rfl
  simp only [Finset.notMem_empty, false_imp_iff, implies_true, not_false_eq_true, forall_const,
    true_and]
  exact ⟨fun h => funext h, fun h y => congrFun h y⟩

lemma PU_insert {T : Finset S} {y : S} (hy : y ∉ T) (σ0 τ0 : Config d) :
    PU (insert y T) σ0 τ0 = PU T σ0 τ0 * siteOp d y (Matrix.single (σ0 y) (τ0 y) 1) := by
  ext σ τ
  rw [Matrix.mul_apply]
  have e : ∀ ρ : Config d, PU T σ0 τ0 σ ρ * siteOp d y (Matrix.single (σ0 y) (τ0 y) 1) ρ τ
      = if ∀ z, z ≠ y → ρ z = τ z then
          PU T σ0 τ0 σ ρ * Matrix.single (σ0 y) (τ0 y) (1 : ℂ) (ρ y) (τ y) else 0 := by
    intro ρ
    rw [siteOp_apply]
    by_cases h : ∀ z, z ≠ y → ρ z = τ z
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, mul_zero]
  simp only [e]
  rw [sum_update τ y, Finset.sum_eq_single (σ y)]
  · rw [Function.update_self, PU_apply, PU_apply, Matrix.single_apply, ite_zero_mul_ite_zero,
      one_mul]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun z hz => ?_, fun z hz => ?_⟩, ?_⟩
      · have hzy : z ≠ y := fun e => hy (e ▸ hz)
        rw [Function.update_of_ne hzy]
        exact h1 z (Finset.mem_insert_of_mem hz)
      · by_cases hzy : z = y
        · subst hzy; rw [Function.update_self]
        · rw [Function.update_of_ne hzy]
          exact h2 z (by simp [hzy, hz])
      · have := h1 y (Finset.mem_insert_self y T)
        exact ⟨this.1.symm, this.2.symm⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact ⟨h3.1.symm, h3.2.symm⟩
        · have hzy : z ≠ y := fun e => hy (e ▸ hz')
          have := h1 z hz'
          rw [Function.update_of_ne hzy] at this
          exact this
      · have hzy : z ≠ y := fun e => hz (e ▸ Finset.mem_insert_self y T)
        have hzT : z ∉ T := fun h => hz (Finset.mem_insert_of_mem h)
        have := h2 z hzT
        rw [Function.update_of_ne hzy] at this
        exact this
  · intro c _ hc
    rw [PU_apply, if_neg, zero_mul]
    rintro ⟨_, h2⟩
    have := h2 y hy
    rw [Function.update_self] at this
    exact hc this.symm
  · simp

lemma PU_mem (T : Finset S) (σ0 τ0 : Config d) : PU T σ0 τ0 ∈ regionAlg d (T : Set S) := by
  induction T using Finset.induction_on with
  | empty => rw [PU_empty]; exact one_mem _
  | insert y T hy ih =>
    rw [PU_insert hy]
    refine mul_mem (regionAlg_mono d (by simp [Set.subset_insert]) ih) (siteOp_mem (by simp) _)

lemma entry_rel {w : Obs d} {y : S} (hw : ∀ m, siteOp d y m * w = w * siteOp d y m)
    (σ τ : Config d) (a b : Fin (d y)) :
    (if σ y = a then w (Function.update σ y b) τ else 0)
      = (if τ y = b then w σ (Function.update τ y a) else 0) := by
  have h := congrFun (congrFun (hw (Matrix.single a b 1)) σ) τ
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  have e1 : ∀ ρ : Config d, siteOp d y (Matrix.single a b 1) σ ρ * w ρ τ
      = if ∀ z, z ≠ y → σ z = ρ z then Matrix.single a b (1 : ℂ) (σ y) (ρ y) * w ρ τ else 0 := by
    intro ρ; rw [siteOp_apply]; split_ifs <;> simp
  have e2 : ∀ ρ : Config d, w σ ρ * siteOp d y (Matrix.single a b 1) ρ τ
      = if ∀ z, z ≠ y → ρ z = τ z then w σ ρ * Matrix.single a b (1 : ℂ) (ρ y) (τ y) else 0 := by
    intro ρ; rw [siteOp_apply]; split_ifs <;> simp
  simp only [e1, e2] at h
  rw [sum_update' σ y, sum_update τ y] at h
  simp only [Function.update_self, Matrix.single_apply] at h
  rw [Finset.sum_eq_single b, Finset.sum_eq_single a] at h
  · by_cases h1 : σ y = a
    · by_cases h2 : τ y = b
      · simp only [h1, h2, and_self, if_true, one_mul, mul_one] at h ⊢; exact h
      · simp only [h1, h2, and_true, if_true, if_false, one_mul, mul_zero, true_and] at h ⊢
        simpa [Ne.symm h2] using h
    · by_cases h2 : τ y = b
      · simp only [h1, h2, if_true, if_false] at h ⊢
        simpa [Ne.symm h1] using h
      · simp [h1, h2]
  · intro c _ hc; simp [Ne.symm hc]
  · simp
  · intro c _ hc; simp [Ne.symm hc]
  · simp

lemma entry_zero {w : Obs d} {y : S} (hw : ∀ m, siteOp d y m * w = w * siteOp d y m)
    {σ τ : Config d} (h : σ y ≠ τ y) : w σ τ = 0 := by
  have := entry_rel hw σ τ (σ y) (σ y)
  rw [if_pos rfl, Function.update_eq_self, if_neg (Ne.symm h)] at this
  exact this

lemma entry_inv {w : Obs d} {y : S} (hw : ∀ m, siteOp d y m * w = w * siteOp d y m)
    {σ τ : Config d} (h : σ y = τ y) (c : Fin (d y)) :
    w (Function.update σ y c) (Function.update τ y c) = w σ τ := by
  have := entry_rel hw (Function.update σ y c) τ c (σ y)
  rw [Function.update_self, if_pos rfl, Function.update_idem, Function.update_eq_self,
    if_pos h.symm] at this
  exact this.symm

lemma mem_region_of_comm (hd : ∀ x, 0 < d x) (Y : Set S) (w : Obs d)
    (hw : ∀ y, y ∉ Y → ∀ m, siteOp d y m * w = w * siteOp d y m) : w ∈ regionAlg d Y := by
  classical
  set θ : Config d := fun x => ⟨0, hd x⟩ with hθ
  set T : Finset S := Y.toFinset with hT
  have hTY : ∀ y, y ∈ T ↔ y ∈ Y := fun y => Set.mem_toFinset
  set mix : Config d → Config d := fun σ y => if y ∈ T then σ y else θ y with hmix
  -- moving the coordinates off `Y` to `θ`
  have hmove : ∀ F : Finset S, (∀ y ∈ F, y ∉ Y) → ∀ σ τ : Config d, (∀ y ∈ F, σ y = τ y) →
      w (fun y => if y ∈ F then θ y else σ y) (fun y => if y ∈ F then θ y else τ y) = w σ τ := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _ σ τ _
      simp
    | insert y F hy ih =>
      intro hF σ τ hστ
      have e1 : ∀ ρ : Config d, (fun z => if z ∈ insert y F then θ z else ρ z)
          = Function.update (fun z => if z ∈ F then θ z else ρ z) y (θ y) := by
        intro ρ
        funext z
        by_cases hz : z = y
        · subst hz; simp
        · rw [Function.update_of_ne hz]; simp [hz]
      rw [e1 σ, e1 τ, entry_inv (hw y (hF y (Finset.mem_insert_self y F)))]
      · exact ih (fun z hz => hF z (Finset.mem_insert_of_mem hz)) σ τ
          (fun z hz => hστ z (Finset.mem_insert_of_mem hz))
      · simp only [hy, if_false]
        exact hστ y (Finset.mem_insert_self y F)
  have hmix_eq : ∀ σ : Config d, mix σ = fun y => if y ∈ (Finset.univ \ T) then θ y else σ y := by
    intro σ; funext y; by_cases hy : y ∈ T <;> simp [hmix, hy]
  set R := Finset.univ.filter (fun σ0 : Config d => ∀ y, y ∉ T → σ0 y = θ y) with hR
  have hmixR : ∀ σ, mix σ ∈ R := by
    intro σ; simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and]
    intro y hy; simp [hmix, hy]
  have hexp : w = ∑ σ0 ∈ R, ∑ τ0 ∈ R, w σ0 τ0 • PU T σ0 τ0 := by
    ext σ τ
    rw [Matrix.sum_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (mix σ)]
    · rw [Finset.sum_eq_single (mix τ)]
      · rw [PU_apply]
        by_cases hoff : ∀ y, y ∉ T → σ y = τ y
        · rw [if_pos ⟨fun y hy => by simp [hmix, hy], hoff⟩, mul_one, hmix_eq, hmix_eq]
          exact (hmove _ (fun y hy => by simpa [hTY] using hy) σ τ
            (fun y hy => hoff y (by simpa using hy))).symm
        · rw [if_neg (fun h => hoff h.2), mul_zero]
          push Not at hoff
          obtain ⟨y, hyT, hne⟩ := hoff
          exact entry_zero (hw y (by rwa [hTY] at hyT)) hne
      · intro τ0 hτ0 hne
        rw [PU_apply, if_neg, mul_zero]
        rintro ⟨h1, _⟩
        apply hne
        funext y
        by_cases hy : y ∈ T
        · simp [hmix, hy, (h1 y hy).2]
        · simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and] at hτ0
          simp [hmix, hy, hτ0 y hy]
      · intro h; exact absurd (hmixR τ) h
    · intro σ0 hσ0 hne
      apply Finset.sum_eq_zero
      intro τ0 _
      rw [PU_apply, if_neg, mul_zero]
      rintro ⟨h1, _⟩
      apply hne
      funext y
      by_cases hy : y ∈ T
      · simp [hmix, hy, (h1 y hy).1]
      · simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and] at hσ0
        simp [hmix, hy, hσ0 y hy]
    · intro h; exact absurd (hmixR σ) h
  rw [hexp]
  have hTY' : (T : Set S) = Y := by rw [hT, Set.coe_toFinset]
  refine sum_mem fun σ0 _ => sum_mem fun τ0 _ => ?_
  refine SMulMemClass.smul_mem _ ?_
  rw [← hTY']
  exact PU_mem T σ0 τ0

end RegionCommutant

end P23

namespace P23

section RegionExpectation
variable {S : Type*} [Fintype S] [DecidableEq S] {d : S → ℕ}

lemma siteOp_spU_unitary (y : S) (i : SP (d y)) : siteOp d y (spU i) ∈ unitary (Obs d) := by
  rw [Unitary.mem_iff, siteOp_star, siteOp_mul, siteOp_mul, (spU_unit i).1, (spU_unit i).2,
    siteOp_one]
  exact ⟨rfl, rfl⟩

lemma siteOp_spU_mul (y : S) (i j : SP (d y)) :
    siteOp d y (spU i) * siteOp d y (spU j) = siteOp d y (spU (spMul i j)) := by
  rw [siteOp_mul, spU_mul]

/-- `siteOp` as a linear map. -/
def siteOpL (y : S) : Matrix (Fin (d y)) (Fin (d y)) ℂ →ₗ[ℂ] Obs d where
  toFun := siteOp d y
  map_add' := siteOp_add y
  map_smul' := siteOp_smul y

lemma avgC_zero {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℂ A]
    {J : Type*} [Fintype J] (U : J → A) : avgC U 0 = 0 := by
  unfold avgC; simp

/-- iterated single-site averages over a list of sites. -/
noncomputable def EL : List S → Obs d → Obs d
  | [] => fun w => w
  | (y :: L) => fun w => avgC (fun i : SP (d y) => siteOp d y (spU i)) (EL L w)

lemma EL_single_avg (L : List S) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (U : J → Obs d),
      (∀ j, U j ∈ unitary (Obs d)) ∧ (∀ j, U j ∈ regionAlg d {y | y ∈ L}) ∧
      ∀ w, EL L w = avgC U w := by
  induction L with
  | nil =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ => 1, fun _ => one_mem _,
      fun _ => one_mem _, fun w => ?_⟩
    simp [EL, avgC]
  | cons y L ih =>
    obtain ⟨J, hJ, hJn, U, hU1, hU2, hU3⟩ := ih
    refine ⟨SP (d y) × J, inferInstance, inferInstance,
      fun p => siteOp d y (spU p.1) * U p.2, fun p => ?_, fun p => ?_, fun w => ?_⟩
    · exact mul_mem (siteOp_spU_unitary y p.1) (hU1 p.2)
    · refine mul_mem (siteOp_mem (by simp) _) (regionAlg_mono d ?_ (hU2 p.2))
      intro z hz; simp only [Set.mem_setOf_eq, List.mem_cons] at hz ⊢; exact Or.inr hz
    · have hp := avgC_prod (fun i : SP (d y) => siteOp d y (spU i)) U w
      rw [hp]
      show avgC (fun i : SP (d y) => siteOp d y (spU i)) (EL L w) = _
      rw [hU3]

lemma EL_comm (L : List S) (hL : L.Nodup) (w : Obs d) :
    ∀ y ∈ L, ∀ m, siteOp d y m * EL L w = EL L w * siteOp d y m := by
  induction L with
  | nil => intro y hy; simp at hy
  | cons y L ih =>
    intro z hz m
    have hnd := List.nodup_cons.mp hL
    -- commutation with the signed permutations at `z`
    have key : ∀ i : SP (d z), siteOp d z (spU i) * EL (y :: L) w = EL (y :: L) w * siteOp d z (spU i) := by
      intro i
      show siteOp d z (spU i) * avgC (fun i : SP (d y) => siteOp d y (spU i)) (EL L w)
        = avgC (fun i : SP (d y) => siteOp d y (spU i)) (EL L w) * siteOp d z (spU i)
      by_cases hzy : z = y
      · subst hzy
        exact avgC_invariant _ (fun j => siteOp_spU_unitary z j) spMul spMul_bij
          (siteOp_spU_mul z) _ i
      · have hzL : z ∈ L := by
          rcases List.mem_cons.mp hz with h | h
          · exact absurd h hzy
          · exact h
        have hc : ∀ j : SP (d y), siteOp d z (spU i) * siteOp d y (spU j)
            = siteOp d y (spU j) * siteOp d z (spU i) ∧
            siteOp d z (spU i) * star (siteOp d y (spU j))
              = star (siteOp d y (spU j)) * siteOp d z (spU i) := by
          intro j
          refine ⟨siteOp_comm hzy _ _, ?_⟩
          rw [siteOp_star]; exact siteOp_comm hzy _ _
        have h1 := avgC_comm_of (fun j : SP (d y) => siteOp d y (spU j)) (siteOp d z (spU i)) hc
          (EL L w)
        rw [ih hnd.2 z hzL (spU i), sub_self, avgC_zero] at h1
        exact sub_eq_zero.mp h1
    exact comm_of_spU (siteOpL z) (EL (y :: L) w) key m

lemma EL_mem (hd : ∀ x, 0 < d x) (Y : Set S) (L : List S) (hL : L.Nodup)
    (hcov : ∀ y, y ∉ Y → y ∈ L) (w : Obs d) : EL L w ∈ regionAlg d Y := by
  apply mem_region_of_comm hd Y
  intro y hy m
  exact EL_comm L hL w y (hcov y hy) m

lemma EL_norm (Y : Set S) (L : List S) (hsub : ∀ y ∈ L, y ∉ Y) (w : Obs d) (C : ℝ)
    (h : ∀ g ∈ regionAlg d Yᶜ, g ∈ unitary (Obs d) → ‖g * w - w * g‖ ≤ C) :
    ‖w - EL L w‖ ≤ C := by
  obtain ⟨J, hJ, hJn, U, hU1, hU2, hU3⟩ := EL_single_avg (d := d) L
  rw [hU3]
  apply avgC_norm_sub U hU1 w C
  intro j
  apply h _ _ (hU1 j)
  refine regionAlg_mono d ?_ (hU2 j)
  intro z hz
  exact hsub z hz

end RegionExpectation

end P23

namespace P23

section AlphaPart
variable {S : Type*} [Fintype S] [DecidableEq S] {d : S → ℕ} (S₀ : Set S)
  (α : regionAlg d S₀ →⋆ₐ[ℂ] Obs d)

/-- `siteOp` into the domain algebra. -/
def siteOpS {x : S} (hx : x ∈ S₀) : Matrix (Fin (d x)) (Fin (d x)) ℂ →ₗ[ℂ] regionAlg d S₀ where
  toFun m := ⟨siteOp d x m, siteOp_mem hx m⟩
  map_add' m m' := Subtype.ext (siteOp_add x m m')
  map_smul' c m := Subtype.ext (siteOp_smul x c m)

lemma siteOpS_coe {x : S} (hx : x ∈ S₀) (m : Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    ((siteOpS S₀ hx m : regionAlg d S₀) : Obs d) = siteOp d x m := rfl

lemma alpha_site_comm {x x' : S} (hx : x ∈ S₀) (hx' : x' ∈ S₀) (hne : x ≠ x')
    (m : Matrix (Fin (d x)) (Fin (d x)) ℂ) (m' : Matrix (Fin (d x')) (Fin (d x')) ℂ) :
    α (siteOpS S₀ hx m) * α (siteOpS S₀ hx' m') = α (siteOpS S₀ hx' m') * α (siteOpS S₀ hx m) := by
  rw [← map_mul, ← map_mul]
  congr 1
  exact Subtype.ext (siteOp_comm hne m m')

lemma alpha_site_star {x : S} (hx : x ∈ S₀) (m : Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    star (α (siteOpS S₀ hx m)) = α (siteOpS S₀ hx (star m)) := by
  rw [← map_star]
  congr 1
  exact Subtype.ext (siteOp_star x m)

lemma alpha_site_mul {x : S} (hx : x ∈ S₀) (m m' : Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    α (siteOpS S₀ hx m) * α (siteOpS S₀ hx m') = α (siteOpS S₀ hx (m * m')) := by
  rw [← map_mul]
  congr 1
  exact Subtype.ext (siteOp_mul x m m')

lemma alpha_site_one {x : S} (hx : x ∈ S₀) : α (siteOpS S₀ hx 1) = 1 := by
  rw [← map_one α]
  congr 1
  exact Subtype.ext (siteOp_one x)

open Classical in
/-- the unitaries `α(u_x(i))`. -/
noncomputable def Hg (x : S) (i : SP (d x)) : Obs d :=
  if h : x ∈ S₀ then α (siteOpS S₀ h (spU i)) else 1

lemma Hg_pos {x : S} (hx : x ∈ S₀) (i : SP (d x)) : Hg S₀ α x i = α (siteOpS S₀ hx (spU i)) := by
  unfold Hg; rw [dif_pos hx]

lemma Hg_unitary (x : S) (i : SP (d x)) : Hg S₀ α x i ∈ unitary (Obs d) := by
  by_cases hx : x ∈ S₀
  · rw [Hg_pos S₀ α hx, Unitary.mem_iff, alpha_site_star, alpha_site_mul, alpha_site_mul,
      (spU_unit i).1, (spU_unit i).2, alpha_site_one]
    exact ⟨rfl, rfl⟩
  · unfold Hg; rw [dif_neg hx]; exact one_mem _

lemma Hg_mul {x : S} (hx : x ∈ S₀) (i j : SP (d x)) :
    Hg S₀ α x i * Hg S₀ α x j = Hg S₀ α x (spMul i j) := by
  rw [Hg_pos S₀ α hx, Hg_pos S₀ α hx, Hg_pos S₀ α hx, alpha_site_mul, spU_mul]

lemma Hg_comm {x x' : S} (hx : x ∈ S₀) (hx' : x' ∈ S₀) (hne : x ≠ x') (i : SP (d x))
    (j : SP (d x')) :
    Hg S₀ α x i * Hg S₀ α x' j = Hg S₀ α x' j * Hg S₀ α x i ∧
      Hg S₀ α x i * star (Hg S₀ α x' j) = star (Hg S₀ α x' j) * Hg S₀ α x i := by
  rw [Hg_pos S₀ α hx, Hg_pos S₀ α hx', alpha_site_star]
  exact ⟨alpha_site_comm S₀ α hx hx' hne _ _, alpha_site_comm S₀ α hx hx' hne _ _⟩

/-- iterated averages over the images of the site unitaries. -/
noncomputable def Gav : List S → Obs d → Obs d
  | [] => fun w => w
  | (x :: xs) => fun w => avgC (Hg S₀ α x) (Gav xs w)

lemma Gav_norm_le (xs : List S) (w : Obs d) : ‖Gav S₀ α xs w‖ ≤ ‖w‖ := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact (avgC_norm_le _ (Hg_unitary S₀ α x) _).trans ih

lemma Gav_star (xs : List S) (w : Obs d) : star (Gav S₀ α xs w) = Gav S₀ α xs (star w) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show star (avgC (Hg S₀ α x) (Gav S₀ α xs w)) = avgC (Hg S₀ α x) (Gav S₀ α xs (star w))
    rw [avgC_star, ih]

lemma Gav_comm_of (xs : List S) (h : Obs d)
    (hh : ∀ x ∈ xs, ∀ i, h * Hg S₀ α x i = Hg S₀ α x i * h ∧
      h * star (Hg S₀ α x i) = star (Hg S₀ α x i) * h) (w : Obs d) :
    h * Gav S₀ α xs w - Gav S₀ α xs w * h = Gav S₀ α xs (h * w - w * h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show h * avgC (Hg S₀ α x) (Gav S₀ α xs w) - avgC (Hg S₀ α x) (Gav S₀ α xs w) * h
      = avgC (Hg S₀ α x) (Gav S₀ α xs (h * w - w * h))
    rw [avgC_comm_of _ h (hh x (List.mem_cons_self ..)),
      ih (fun x' hx' i => hh x' (List.mem_cons_of_mem _ hx') i)]

lemma Gav_comm (xs : List S) (hnd : xs.Nodup) (hS : ∀ x ∈ xs, x ∈ S₀) (w : Obs d) :
    ∀ x ∈ xs, ∀ i, Hg S₀ α x i * Gav S₀ α xs w = Gav S₀ α xs w * Hg S₀ α x i := by
  induction xs with
  | nil => intro x hx; simp at hx
  | cons y xs ih =>
    intro x hx i
    have hnd' := List.nodup_cons.mp hnd
    show Hg S₀ α x i * avgC (Hg S₀ α y) (Gav S₀ α xs w) = avgC (Hg S₀ α y) (Gav S₀ α xs w) * Hg S₀ α x i
    by_cases hxy : x = y
    · subst hxy
      exact avgC_invariant _ (Hg_unitary S₀ α x) spMul spMul_bij
        (Hg_mul S₀ α (hS x (List.mem_cons_self ..))) _ i
    · have hxs : x ∈ xs := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h hxy
        · exact h
      have h1 := avgC_comm_of (Hg S₀ α y) (Hg S₀ α x i)
        (fun j => Hg_comm S₀ α (hS x hx) (hS y (List.mem_cons_self ..)) hxy i j) (Gav S₀ α xs w)
      rw [ih hnd'.2 (fun z hz => hS z (List.mem_cons_of_mem _ hz)) x hxs i, sub_self,
        avgC_zero] at h1
      exact sub_eq_zero.mp h1

lemma Gav_dist (xs : List S) (hnd : xs.Nodup) (hS : ∀ x ∈ xs, x ∈ S₀) (g : Obs d) (η : ℝ)
    (hb : ∀ x ∈ xs, ∀ i, ‖Hg S₀ α x i * g - g * Hg S₀ α x i‖ ≤ η) :
    ‖g - Gav S₀ α xs g‖ ≤ η * xs.length := by
  induction xs with
  | nil => simp [Gav]
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hS' : ∀ z ∈ xs, z ∈ S₀ := fun z hz => hS z (List.mem_cons_of_mem _ hz)
    have ih' := ih hnd'.2 hS' (fun z hz i => hb z (List.mem_cons_of_mem _ hz) i)
    have h2 : ‖Gav S₀ α xs g - avgC (Hg S₀ α x) (Gav S₀ α xs g)‖ ≤ η := by
      apply avgC_norm_sub _ (Hg_unitary S₀ α x) _ η
      intro i
      have hc : ∀ z ∈ xs, ∀ j, Hg S₀ α x i * Hg S₀ α z j = Hg S₀ α z j * Hg S₀ α x i ∧
          Hg S₀ α x i * star (Hg S₀ α z j) = star (Hg S₀ α z j) * Hg S₀ α x i := by
        intro z hz j
        have hxz : x ≠ z := fun e => hnd'.1 (e ▸ hz)
        exact Hg_comm S₀ α (hS x (List.mem_cons_self ..)) (hS' z hz) hxz i j
      rw [Gav_comm_of S₀ α xs _ hc g]
      exact (Gav_norm_le S₀ α xs _).trans (hb x (List.mem_cons_self ..) i)
    show ‖g - avgC (Hg S₀ α x) (Gav S₀ α xs g)‖ ≤ η * (x :: xs).length
    rw [List.length_cons, Nat.cast_succ]
    calc ‖g - avgC (Hg S₀ α x) (Gav S₀ α xs g)‖
        = ‖(g - Gav S₀ α xs g) + (Gav S₀ α xs g - avgC (Hg S₀ α x) (Gav S₀ α xs g))‖ := by
          congr 1; abel
      _ ≤ ‖g - Gav S₀ α xs g‖ + ‖Gav S₀ α xs g - avgC (Hg S₀ α x) (Gav S₀ α xs g)‖ := norm_add_le _ _
      _ ≤ η * xs.length + η := add_le_add ih' h2
      _ = η * (xs.length + 1) := by ring

/-- commutation with all images of site operators propagates to the image of a region. -/
lemma alpha_region_mem {X : Set S} (hX : X ⊆ S₀) (C : StarSubalgebra ℂ (Obs d))
    (hC : ∀ x (hx : x ∈ X), ∀ m, α (siteOpS S₀ (hX hx) m) ∈ C) (a : regionAlg d S₀)
    (ha : (a : Obs d) ∈ regionAlg d X) : α a ∈ C := by
  have key : ∀ (w : Obs d) (hw : w ∈ regionAlg d X), α ⟨w, regionAlg_mono d hX hw⟩ ∈ C := by
    intro w hw
    induction hw using StarAlgebra.adjoin_induction with
    | mem w hw' =>
      simp only [Set.mem_iUnion, Set.mem_range] at hw'
      obtain ⟨x, hx, m, rfl⟩ := hw'
      exact hC x hx m
    | algebraMap r =>
      have : (⟨algebraMap ℂ (Obs d) r, regionAlg_mono d hX (algebraMap_mem _ r)⟩ : regionAlg d S₀)
          = algebraMap ℂ (regionAlg d S₀) r := rfl
      rw [this, AlgHomClass.commutes]
      exact algebraMap_mem C r
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, regionAlg_mono d hX (add_mem hx hy)⟩ : regionAlg d S₀)
          = ⟨x, regionAlg_mono d hX hx⟩ + ⟨y, regionAlg_mono d hX hy⟩ := rfl
      rw [this, map_add]
      exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      have : (⟨x * y, regionAlg_mono d hX (mul_mem hx hy)⟩ : regionAlg d S₀)
          = ⟨x, regionAlg_mono d hX hx⟩ * ⟨y, regionAlg_mono d hX hy⟩ := rfl
      rw [this, map_mul]
      exact mul_mem ihx ihy
    | star x hx ihx =>
      have : (⟨star x, regionAlg_mono d hX (star_mem hx)⟩ : regionAlg d S₀)
          = star ⟨x, regionAlg_mono d hX hx⟩ := rfl
      rw [this, map_star]
      exact star_mem ihx
  have := key (a : Obs d) ha
  simpa using this

end AlphaPart

end P23

namespace P25
open P23

section ProjEquiv
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma herm_decomp' {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))
      * star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
  conv_lhs => rw [hA.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply]
  rfl

lemma eig_proj {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (h2 : A * A = A) (i : ι) :
    hA.eigenvalues i = 0 ∨ hA.eigenvalues i = 1 := by
  set U := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  set D := Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))
  have hdec := herm_decomp' hA
  have hDD : D * D = D := by
    have : U * (D * D) * star U = U * D * star U := by
      calc U * (D * D) * star U = (U * D * star U) * (U * D * star U) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul]
        _ = A * A := by rw [← hdec]
        _ = A := h2
        _ = U * D * star U := hdec
    have hU2 : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
    calc D * D = star U * (U * (D * D) * star U) * U := by
          simp only [← Matrix.mul_assoc, hU1, Matrix.one_mul]
          rw [Matrix.mul_assoc, hU1, Matrix.mul_one]
      _ = star U * (U * D * star U) * U := by rw [this]
      _ = D := by
          simp only [← Matrix.mul_assoc, hU1, Matrix.one_mul]
          rw [Matrix.mul_assoc, hU1, Matrix.mul_one]
  have := congrFun (congrFun hDD i) i
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at this
  have h' : (hA.eigenvalues i) * (hA.eigenvalues i) = hA.eigenvalues i := by exact_mod_cast this
  have : hA.eigenvalues i * (hA.eigenvalues i - 1) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · left; exact h
  · right; linarith

lemma trace_eq_card {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (h2 : A * A = A) :
    A.trace = ((Finset.univ.filter fun i => hA.eigenvalues i = 1).card : ℂ) := by
  have hsum := hA.trace_eq_sum_eigenvalues
  rw [hsum, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rcases eig_proj hA h2 i with h | h
  · rw [h, if_neg (by norm_num)]; simp
  · rw [h, if_pos rfl]; simp

/-- permutation matrices. -/
def permMat (π : Equiv.Perm ι) : Matrix ι ι ℂ := Matrix.of fun a b => if a = π b then 1 else 0

lemma permMat_unit (π : Equiv.Perm ι) : star (permMat π) * permMat π = 1 ∧ permMat π * star (permMat π) = 1 := by
  constructor
  · ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.star_apply, permMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (π a)]
    · by_cases hab : a = b
      · subst hab; simp
      · rw [if_pos rfl, if_neg (fun h => hab (π.injective h)), Matrix.one_apply_ne hab]; simp
    · intro c _ hc; rw [if_neg hc]; simp
    · simp
  · ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.star_apply, permMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (π.symm a)]
    · by_cases hab : a = b
      · subst hab; simp
      · rw [if_pos (by simp), if_neg (by simpa using fun h => hab h.symm), Matrix.one_apply_ne hab]
        simp
    · intro c _ hc
      rw [if_neg]; · simp
      intro h; apply hc; rw [h]; simp
    · simp

lemma permMat_conj_diag (π : Equiv.Perm ι) (f : ι → ℂ) :
    permMat π * Matrix.diagonal f * star (permMat π) = Matrix.diagonal (fun a => f (π.symm a)) := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (π.symm a)]
  · by_cases hab : a = b
    · subst hab; simp
    · rw [Matrix.diagonal_apply_ne _ hab, if_pos (by simp), if_neg (by simpa using fun h => hab h.symm)]
      simp
  · intro c _ hc
    rw [if_neg]; · simp
    intro h; apply hc; rw [h]; simp
  · simp

lemma proj_equiv {p q : Matrix ι ι ℂ} (hp : p.IsHermitian) (hp2 : p * p = p) (hq : q.IsHermitian)
    (hq2 : q * q = q) (htr : p.trace = q.trace) :
    ∃ Z : Matrix ι ι ℂ, star Z * Z = 1 ∧ Z * star Z = 1 ∧ Z * p * star Z = q := by
  set Up := (hp.eigenvectorUnitary : Matrix ι ι ℂ)
  set Uq := (hq.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUp1 : star Up * Up = 1 := Unitary.star_mul_self_of_mem hp.eigenvectorUnitary.2
  have hUp2 : Up * star Up = 1 := Unitary.mul_star_self_of_mem hp.eigenvectorUnitary.2
  have hUq1 : star Uq * Uq = 1 := Unitary.star_mul_self_of_mem hq.eigenvectorUnitary.2
  have hUq2 : Uq * star Uq = 1 := Unitary.mul_star_self_of_mem hq.eigenvectorUnitary.2
  have hcard : (Finset.univ.filter fun i => hp.eigenvalues i = 1).card
      = (Finset.univ.filter fun i => hq.eigenvalues i = 1).card := by
    have h := htr
    rw [trace_eq_card hp hp2, trace_eq_card hq hq2] at h
    exact_mod_cast h
  have hcard' : Fintype.card {i // hp.eigenvalues i = 1} = Fintype.card {i // hq.eigenvalues i = 1} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]; exact hcard
  set e := Fintype.equivOfCardEq hcard'
  set π := Equiv.extendSubtype e
  have hπ : ∀ a, hq.eigenvalues a = hp.eigenvalues (π.symm a) := by
    intro a
    obtain ⟨b, rfl⟩ : ∃ b, π b = a := ⟨π.symm a, by simp⟩
    rw [Equiv.symm_apply_apply]
    by_cases hb : hp.eigenvalues b = 1
    · rw [hb]
      exact Equiv.extendSubtype_mem e b hb
    · have h1 := Equiv.extendSubtype_not_mem e b hb
      rcases eig_proj hp hp2 b with h | h
      · rw [h]
        rcases eig_proj hq hq2 (π b) with h' | h'
        · exact h'
        · exact absurd h' h1
      · exact absurd h hb
  refine ⟨Uq * permMat π * star Up, ?_, ?_, ?_⟩
  · have := (permMat_unit π).1
    simp only [star_mul, star_star, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star Uq) Uq, hUq1, Matrix.one_mul, ← Matrix.mul_assoc (star (permMat π)),
      this, Matrix.one_mul, hUp2]
  · have := (permMat_unit π).2
    simp only [star_mul, star_star, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star Up) Up, hUp1, Matrix.one_mul, ← Matrix.mul_assoc (permMat π),
      this, Matrix.one_mul, hUq2]
  · conv_lhs => rw [herm_decomp' hp]
    conv_rhs => rw [herm_decomp' hq]
    have e1 : Uq * permMat π * star Up * (Up * Matrix.diagonal (fun i => ((hp.eigenvalues i : ℝ) : ℂ))
        * star Up) * star (Uq * permMat π * star Up)
        = Uq * (permMat π * Matrix.diagonal (fun i => ((hp.eigenvalues i : ℝ) : ℂ)) * star (permMat π))
          * star Uq := by
      simp only [star_mul, star_star, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star Up) Up, hUp1, Matrix.one_mul, ← Matrix.mul_assoc (star Up) Up,
        hUp1, Matrix.one_mul]
    rw [e1, permMat_conj_diag]
    congr 3
    funext a
    rw [hπ a]

end ProjEquiv

end P25

namespace P25
open P23

section MatrixUnits
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

structure IsMU (P : κ → κ → Matrix ι ι ℂ) : Prop where
  mul : ∀ i j k l, P i j * P k l = if j = k then P i l else 0
  star : ∀ i j, star (P i j) = P j i
  sum : ∑ i, P i i = 1

lemma IsMU.mul' {P : κ → κ → Matrix ι ι ℂ} (h : IsMU P) (i j k l : κ) (X : Matrix ι ι ℂ) :
    P i j * (P k l * X) = if j = k then P i l * X else 0 := by
  rw [← Matrix.mul_assoc, h.mul]
  split_ifs <;> simp

lemma IsMU.trace_diag {P : κ → κ → Matrix ι ι ℂ} (h : IsMU P) (θ i : κ) :
    (P i i).trace = (P θ θ).trace := by
  have e1 : P i i = P i θ * P θ i := by rw [h.mul, if_pos rfl]
  have e2 : P θ θ = P θ i * P i θ := by rw [h.mul, if_pos rfl]
  rw [e1, e2, Matrix.trace_mul_comm]

lemma IsMU.card_trace {P : κ → κ → Matrix ι ι ℂ} (h : IsMU P) (θ : κ) :
    (Fintype.card κ : ℂ) * (P θ θ).trace = (1 : Matrix ι ι ℂ).trace := by
  rw [← h.sum, Matrix.trace_sum]
  simp only [h.trace_diag θ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma MU_conj {P e : κ → κ → Matrix ι ι ℂ} (hP : IsMU P) (he : IsMU e) (θ : κ) :
    ∃ W : Matrix ι ι ℂ, star W * W = 1 ∧ W * star W = 1 ∧ ∀ j k, W * P j k * star W = e j k := by
  set p := P θ θ with hp
  set q := e θ θ with hq
  have hpH : p.IsHermitian := by
    unfold Matrix.IsHermitian; rw [← Matrix.star_eq_conjTranspose, hp, hP.star]
  have hqH : q.IsHermitian := by
    unfold Matrix.IsHermitian; rw [← Matrix.star_eq_conjTranspose, hq, he.star]
  have hp2 : p * p = p := by rw [hp, hP.mul, if_pos rfl]
  have hq2 : q * q = q := by rw [hq, he.mul, if_pos rfl]
  have hcard : (Fintype.card κ : ℂ) ≠ 0 := by
    have : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨θ⟩
    exact_mod_cast this.ne'
  have htr : p.trace = q.trace := by
    have h1 := hP.card_trace θ
    have h2 := he.card_trace θ
    rw [← h2] at h1
    exact mul_left_cancel₀ hcard h1
  obtain ⟨Z, hZ1, hZ2, hZ3⟩ := proj_equiv hpH hp2 hqH hq2 htr
  set V := Z * p with hV
  have hVV : V * star V = q := by
    rw [hV, star_mul, ← hZ3]
    have : star p = p := hP.star θ θ
    rw [this]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc p p, hp2, hV, Matrix.mul_assoc]
  have hVsV : star V * V = p := by
    rw [hV, star_mul]
    have : star p = p := hP.star θ θ
    rw [this]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star Z) Z, hZ1, Matrix.one_mul, hp2]
  have hVp : V * p = V := by rw [hV, Matrix.mul_assoc, hp2]
  have hpsV : p * star V = star V := by
    have := congrArg star hVp
    rwa [star_mul, hP.star θ θ] at this
  set W := ∑ i, e i θ * V * P θ i with hW
  have hsW : star W = ∑ i, P i θ * star V * e θ i := by
    rw [hW, star_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [star_mul, star_mul, hP.star, he.star, Matrix.mul_assoc]
  refine ⟨W, ?_, ?_, ?_⟩
  · -- star W * W = 1
    rw [hsW, hW, Finset.sum_mul]
    rw [← hP.sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    simp only [Matrix.mul_assoc]
    simp only [he.mul', ite_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    -- P i θ * (star V * (e θ θ * (V * P θ i))) = P i i
    rw [← Matrix.mul_assoc (e θ θ) V, ← hq, ← hVV]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star V) V, hVsV, ← Matrix.mul_assoc (star V) V, hVsV]
    rw [← Matrix.mul_assoc p p, hp2, hp, hP.mul', if_pos rfl, hP.mul, if_pos rfl]
  · -- W * star W = 1
    rw [hsW, hW, Finset.sum_mul]
    rw [← he.sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    simp only [Matrix.mul_assoc]
    simp only [hP.mul', ite_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    -- e i θ * (V * (P θ θ * (star V * e θ i))) = e i i
    rw [← hp, ← Matrix.mul_assoc p (star V), hpsV, ← Matrix.mul_assoc V (star V), hVV, hq,
      he.mul', if_pos rfl, he.mul, if_pos rfl]
  · intro j k
    rw [hsW, hW, Finset.sum_mul, Finset.sum_mul]
    have : ∀ i, e i θ * V * P θ i * P j k * ∑ l, P l θ * star V * e θ l
        = if i = j then e j θ * V * (P θ k * ∑ l, P l θ * star V * e θ l) else 0 := by
      intro i
      simp only [Matrix.mul_assoc]
      rw [hP.mul']
      split_ifs with h
      · subst h; rfl
      · simp
    simp only [this]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    rw [Finset.mul_sum]
    simp only [Matrix.mul_assoc, hP.mul', ite_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    rw [← hp, ← Matrix.mul_assoc p (star V), hpsV, ← Matrix.mul_assoc V (star V), hVV, hq,
      he.mul', if_pos rfl, he.mul, if_pos rfl]

end MatrixUnits

end P25

namespace P25
open P23

section PUAlgebra
variable {S : Type*} [Fintype S] [DecidableEq S] {d : S → ℕ}

lemma PU_mul (T : Finset S) (a b c e : Config d) :
    PU T a b * PU T c e = if (∀ y ∈ T, b y = c y) then PU T a e else 0 := by
  ext σ τ
  rw [Matrix.mul_apply]
  set ρ0 : Config d := fun y => if y ∈ T then b y else σ y with hρ0
  rw [Finset.sum_eq_single ρ0]
  · simp only [PU_apply]
    by_cases hbc : ∀ y ∈ T, b y = c y
    · rw [if_pos hbc, PU_apply]
      by_cases hfin : (∀ y ∈ T, σ y = a y ∧ τ y = e y) ∧ (∀ y, y ∉ T → σ y = τ y)
      · rw [if_pos hfin, if_pos, if_pos, one_mul]
        · refine ⟨fun y hy => ?_, fun y hy => ?_⟩
          · simp only [hρ0, hy, if_true]; exact ⟨(hbc y hy), (hfin.1 y hy).2⟩
          · simp only [hρ0, hy, if_false]; exact hfin.2 y hy
        · refine ⟨fun y hy => ?_, fun y hy => ?_⟩
          · simp only [hρ0, hy, if_true]; exact ⟨(hfin.1 y hy).1, trivial⟩
          · simp [hρ0, hy]
      · rw [if_neg hfin]
        by_cases h1 : (∀ y ∈ T, σ y = a y ∧ ρ0 y = b y) ∧ (∀ y, y ∉ T → σ y = ρ0 y)
        · rw [if_pos h1, one_mul, if_neg]
          rintro ⟨h2, h3⟩
          apply hfin
          refine ⟨fun y hy => ⟨(h1.1 y hy).1, (h2 y hy).2⟩, fun y hy => ?_⟩
          have := h3 y hy
          simp only [hρ0, hy, if_false] at this
          exact this
        · rw [if_neg h1, zero_mul]
    · rw [if_neg hbc, Matrix.zero_apply]
      by_cases h1 : (∀ y ∈ T, σ y = a y ∧ ρ0 y = b y) ∧ (∀ y, y ∉ T → σ y = ρ0 y)
      · rw [if_pos h1, one_mul, if_neg]
        rintro ⟨h2, _⟩
        apply hbc
        intro y hy
        have := (h2 y hy).1
        simp only [hρ0, hy, if_true] at this
        exact this
      · rw [if_neg h1, zero_mul]
  · intro ρ _ hρ
    rw [PU_apply, if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    apply hρ
    funext y
    by_cases hy : y ∈ T
    · simp only [hρ0, hy, if_true]; exact (h1 y hy).2
    · simp only [hρ0, hy, if_false]; exact (h2 y hy).symm
  · simp

lemma PU_star (T : Finset S) (a b : Config d) : star (PU T a b) = PU T b a := by
  ext σ τ
  rw [Matrix.star_apply, PU_apply, PU_apply]
  have hiff : ((∀ y ∈ T, τ y = a y ∧ σ y = b y) ∧ (∀ y, y ∉ T → τ y = σ y)) ↔
      ((∀ y ∈ T, σ y = b y ∧ τ y = a y) ∧ (∀ y, y ∉ T → σ y = τ y)) :=
    ⟨fun h => ⟨fun y hy => ⟨(h.1 y hy).2, (h.1 y hy).1⟩, fun y hy => (h.2 y hy).symm⟩,
      fun h => ⟨fun y hy => ⟨(h.1 y hy).2, (h.1 y hy).1⟩, fun y hy => (h.2 y hy).symm⟩⟩
  by_cases h : (∀ y ∈ T, σ y = b y ∧ τ y = a y) ∧ (∀ y, y ∉ T → σ y = τ y)
  · rw [if_pos (hiff.mpr h), if_pos h, star_one]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, star_zero]

variable (θ : Config d) (T : Finset S)

/-- the index set of the matrix units on `T`. -/
def RR : Finset (Config d) := Finset.univ.filter (fun σ0 => ∀ y, y ∉ T → σ0 y = θ y)

lemma RR_eq_iff {i j : RR θ T} : (∀ y ∈ T, i.1 y = j.1 y) ↔ i = j := by
  constructor
  · intro h
    apply Subtype.ext
    funext y
    by_cases hy : y ∈ T
    · exact h y hy
    · have hi := (Finset.mem_filter.mp i.2).2 y hy
      have hj := (Finset.mem_filter.mp j.2).2 y hy
      rw [hi, hj]
  · rintro rfl y _; rfl

lemma PU_isMU : IsMU (fun i j : RR θ T => PU T i.1 j.1) := by
  refine ⟨fun i j k l => ?_, fun i j => PU_star T _ _, ?_⟩
  · rw [PU_mul]
    by_cases h : j = k
    · rw [if_pos ((RR_eq_iff θ T).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((RR_eq_iff θ T).mp h')), if_neg h]
  · ext σ τ
    rw [Matrix.sum_apply]
    have hmem : (fun y => if y ∈ T then σ y else θ y) ∈ RR θ T := by
      simp only [RR, Finset.mem_filter, Finset.mem_univ, true_and]
      intro y hy; simp [hy]
    rw [Finset.sum_eq_single ⟨_, hmem⟩]
    · rw [PU_apply]
      have e1 : (1 : Obs d) σ τ = if σ = τ then 1 else 0 := Matrix.one_apply
      rw [e1]
      apply if_congr _ rfl rfl
      constructor
      · rintro ⟨h1, h2⟩
        funext y
        by_cases hy : y ∈ T
        · have h := (h1 y hy).2
          simp only [hy, if_true] at h
          exact h.symm
        · exact h2 y hy
      · rintro rfl
        exact ⟨fun y hy => by simp [hy], fun y _ => rfl⟩
    · intro i _ hi
      rw [PU_apply, if_neg]
      rintro ⟨h1, _⟩
      apply hi
      apply Subtype.ext
      funext y
      by_cases hy : y ∈ T
      · simp only [hy, if_true]; exact (h1 y hy).1.symm
      · simp only [hy, if_false]; exact (Finset.mem_filter.mp i.2).2 y hy
    · simp

end PUAlgebra

end P25

namespace P25
open P23

section Expansion
variable {S : Type*} [Fintype S] [DecidableEq S] {d : S → ℕ}

lemma region_expand (θ : Config d) (Y : Set S) (T : Finset S) (hTY : ∀ y, y ∈ T ↔ y ∈ Y)
    (w : Obs d) (hw : ∀ y, y ∉ Y → ∀ m, siteOp d y m * w = w * siteOp d y m) :
    w = ∑ i : RR θ T, ∑ j : RR θ T, w i.1 j.1 • PU T i.1 j.1 := by
  set mix : Config d → Config d := fun σ y => if y ∈ T then σ y else θ y with hmix
  have hmove : ∀ F : Finset S, (∀ y ∈ F, y ∉ Y) → ∀ σ τ : Config d, (∀ y ∈ F, σ y = τ y) →
      w (fun y => if y ∈ F then θ y else σ y) (fun y => if y ∈ F then θ y else τ y) = w σ τ := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _ σ τ _
      simp
    | insert y F hy ih =>
      intro hF σ τ hστ
      have e1 : ∀ ρ : Config d, (fun z => if z ∈ insert y F then θ z else ρ z)
          = Function.update (fun z => if z ∈ F then θ z else ρ z) y (θ y) := by
        intro ρ
        funext z
        by_cases hz : z = y
        · subst hz; simp
        · rw [Function.update_of_ne hz]; simp [hz]
      rw [e1 σ, e1 τ, entry_inv (hw y (hF y (Finset.mem_insert_self y F)))]
      · exact ih (fun z hz => hF z (Finset.mem_insert_of_mem hz)) σ τ
          (fun z hz => hστ z (Finset.mem_insert_of_mem hz))
      · simp only [hy, if_false]
        exact hστ y (Finset.mem_insert_self y F)
  have hmix_eq : ∀ σ : Config d, mix σ = fun y => if y ∈ (Finset.univ \ T) then θ y else σ y := by
    intro σ; funext y; by_cases hy : y ∈ T <;> simp [hmix, hy]
  have hmixR : ∀ σ, mix σ ∈ RR θ T := by
    intro σ; simp only [RR, Finset.mem_filter, Finset.mem_univ, true_and]
    intro y hy; simp [hmix, hy]
  rw [Finset.sum_coe_sort (RR θ T) (fun σ0 => ∑ j : RR θ T, w σ0 j.1 • PU T σ0 j.1)]
  have hin : ∀ σ0, ∑ j : RR θ T, w σ0 j.1 • PU T σ0 j.1 = ∑ τ0 ∈ RR θ T, w σ0 τ0 • PU T σ0 τ0 :=
    fun σ0 => Finset.sum_coe_sort (RR θ T) (fun τ0 => w σ0 τ0 • PU T σ0 τ0)
  simp only [hin]
  ext σ τ
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (mix σ)]
  · rw [Finset.sum_eq_single (mix τ)]
    · rw [PU_apply]
      by_cases hoff : ∀ y, y ∉ T → σ y = τ y
      · rw [if_pos ⟨fun y hy => by simp [hmix, hy], hoff⟩, mul_one, hmix_eq, hmix_eq]
        exact (hmove _ (fun y hy => by
          have : y ∉ T := by simpa using hy
          rwa [hTY] at this) σ τ (fun y hy => hoff y (by simpa using hy))).symm
      · rw [if_neg (fun h => hoff h.2), mul_zero]
        push Not at hoff
        obtain ⟨y, hyT, hne⟩ := hoff
        exact entry_zero (hw y (by rwa [hTY] at hyT)) hne
    · intro τ0 hτ0 hne
      rw [PU_apply, if_neg, mul_zero]
      rintro ⟨h1, _⟩
      apply hne
      funext y
      by_cases hy : y ∈ T
      · simp [hmix, hy, (h1 y hy).2]
      · simp only [RR, Finset.mem_filter, Finset.mem_univ, true_and] at hτ0
        simp [hmix, hy, hτ0 y hy]
    · intro h; exact absurd (hmixR τ) h
  · intro σ0 hσ0 hne
    apply Finset.sum_eq_zero
    intro τ0 _
    rw [PU_apply, if_neg, mul_zero]
    rintro ⟨h1, _⟩
    apply hne
    funext y
    by_cases hy : y ∈ T
    · simp [hmix, hy, (h1 y hy).1]
    · simp only [RR, Finset.mem_filter, Finset.mem_univ, true_and] at hσ0
      simp [hmix, hy, hσ0 y hy]
  · intro h; exact absurd (hmixR σ) h

end Expansion

section Transport
variable {S : Type*} [Fintype S] [DecidableEq S] {d : S → ℕ} {S₀ : Set S}
  (α : regionAlg d S₀ →⋆ₐ[ℂ] Obs d) (θ : Config d) (T : Finset S) (hTS : (T : Set S) ⊆ S₀)

/-- the matrix units `P_{ij}` inside the domain. -/
def PUS (i j : RR θ T) : regionAlg d S₀ :=
  ⟨PU T i.1 j.1, regionAlg_mono d hTS (PU_mem T _ _)⟩

lemma eU_isMU : IsMU (fun i j : RR θ T => α (PUS θ T hTS i j)) := by
  have hMU := PU_isMU θ T
  refine ⟨fun i j k l => ?_, fun i j => ?_, ?_⟩
  · rw [← map_mul]
    have : PUS θ T hTS i j * PUS θ T hTS k l = if j = k then PUS θ T hTS i l else 0 := by
      apply Subtype.ext
      have h := hMU.mul i j k l
      split_ifs with hjk
      · show PU T i.1 j.1 * PU T k.1 l.1 = PU T i.1 l.1
        rw [h, if_pos hjk]
      · show PU T i.1 j.1 * PU T k.1 l.1 = 0
        rw [h, if_neg hjk]
    rw [this]
    split_ifs <;> simp
  · rw [← map_star]
    congr 1
    exact Subtype.ext (PU_star T _ _)
  · rw [← map_sum]
    have : ∑ i, PUS θ T hTS i i = 1 := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finset_sum]
      exact hMU.sum
    rw [this, map_one]

end Transport

end P25

/-- Proposition 2.5 (arXiv:2603.08702v1, p. 4). -/
theorem solution {S : Type*} [Fintype S] [DecidableEq S] (d : S → ℕ) (hd : ∀ x, 0 < d x)
    (δ : S → S → ℝ) (S₀ : Set S) (α : regionAlg d S₀ →⋆ₐ[ℂ] Obs d) (ε r : ℝ)
    (hα : IsLocSurj δ α ε r) (X : Set S) (hX : X ⊆ S₀) (hXr : nbhd δ X r ⊆ S₀) :
    NearIncl (regionAlg d X : Set (Obs d)) (imgOf α (regionAlg d (nbhd δ X r)))
      (4 * ε * X.ncard) := by
  classical
  haveI : Nonempty (Config d) := ⟨fun x => ⟨0, hd x⟩⟩
  set Y := nbhd δ X r with hY
  set θ : Config d := fun x => ⟨0, hd x⟩ with hθ
  set T : Finset S := Y.toFinset with hT
  have hTY : ∀ y, y ∈ T ↔ y ∈ Y := fun y => Set.mem_toFinset
  have hTS : (T : Set S) ⊆ S₀ := by
    intro y hy; exact hXr ((hTY y).mp (Finset.mem_coe.mp hy))
  have hθR : θ ∈ P25.RR θ T := by simp [P25.RR]
  obtain ⟨W, hW1, hW2, hW3⟩ :=
    P25.MU_conj (P25.PU_isMU θ T) (P25.eU_isMU α θ T hTS) ⟨θ, hθR⟩
  have hWu : W ∈ unitary (Obs d) := Unitary.mem_iff.mpr ⟨hW1, hW2⟩
  -- conjugation by `W` realises `α` on `A_Y`
  have hconj : ∀ (P : Obs d) (hP : P ∈ regionAlg d Y) (hPS : P ∈ regionAlg d S₀),
      W * P * star W = α ⟨P, hPS⟩ := by
    intro P hP hPS
    have hw : ∀ y, y ∉ Y → ∀ m, siteOp d y m * P = P * siteOp d y m := by
      intro y hy m
      exact P23.region_comm (Y := Yᶜ) (Z := Y) disjoint_compl_left
        (P23.siteOp_mem (show y ∈ Yᶜ from hy) m) hP
    have hexp := P25.region_expand θ Y T hTY P hw
    have hS : (⟨P, hPS⟩ : regionAlg d S₀)
        = ∑ i : P25.RR θ T, ∑ j : P25.RR θ T, P i.1 j.1 • P25.PUS θ T hTS i j := by
      apply Subtype.ext
      show P = _
      rw [AddSubmonoidClass.coe_finset_sum]
      conv_lhs => rw [hexp]
      apply Finset.sum_congr rfl; intro i _
      rw [AddSubmonoidClass.coe_finset_sum]
      rfl
    rw [hS, map_sum]
    conv_lhs => rw [hexp]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    exact hW3 i j
  intro z hz
  obtain ⟨xs, hxs_nd, hxs⟩ : ∃ xs : List S, xs.Nodup ∧ ∀ x, x ∈ xs ↔ x ∈ X :=
    ⟨X.toFinset.toList, Finset.nodup_toList _, fun x => by simp⟩
  have hlen : (xs.length : ℝ) = X.ncard := by
    have h1 : xs.toFinset = X.toFinset := by ext x; simp [hxs]
    have h2 : xs.toFinset.card = xs.length := List.toFinset_card_of_nodup hxs_nd
    rw [Set.ncard_eq_toFinset_card', ← h1, h2]
  obtain ⟨L, hL_nd, hL⟩ : ∃ L : List S, L.Nodup ∧ ∀ y, y ∈ L ↔ y ∉ Y :=
    ⟨(Finset.univ.filter (fun y => y ∉ Y)).toList, Finset.nodup_toList _, fun y => by simp⟩
  set v := star W * z * W with hv
  set P := P23.EL L v with hPdef
  have hPY : P ∈ regionAlg d Y := P23.EL_mem hd Y L hL_nd (fun y hy => (hL y).mpr hy) v
  have hPS : P ∈ regionAlg d S₀ := regionAlg_mono d hXr hPY
  refine ⟨α ⟨P, hPS⟩, ⟨⟨P, hPS⟩, hPY, rfl⟩, ?_⟩
  rw [← hconj P hPY hPS]
  have hz' : z = W * v * star W := by
    rw [hv]
    simp only [Matrix.mul_assoc]
    rw [hW2, Matrix.mul_one, ← Matrix.mul_assoc, hW2, Matrix.one_mul]
  have hnorm : ‖z - W * P * star W‖ = ‖v - P‖ := by
    conv_lhs => rw [hz']
    rw [← sub_mul, ← mul_sub, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hWu),
      CStarRing.norm_mem_unitary_mul _ hWu]
  rw [hnorm]
  apply P23.EL_norm Y L (fun y hy => (hL y).mp hy) v
  intro g hg hgu
  set c := W * g * star W with hc
  have hcu : c ∈ unitary (Obs d) := mul_mem (mul_mem hWu hgu) (Unitary.star_mem hWu)
  have hcv : ‖g * v - v * g‖ = ‖c * z - z * c‖ := by
    have : c * z - z * c = W * (g * v - v * g) * star W := by
      rw [hc, hz']
      simp only [Matrix.mul_assoc, mul_sub, sub_mul]
      rw [← Matrix.mul_assoc (star W) W, hW1, Matrix.one_mul, ← Matrix.mul_assoc (star W) W, hW1,
        Matrix.one_mul]
    rw [this, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hWu),
      CStarRing.norm_mem_unitary_mul _ hWu]
  rw [hcv]
  have hcB : ∀ (P' : Obs d) (hP' : P' ∈ regionAlg d Y) (hPS' : P' ∈ regionAlg d S₀),
      α ⟨P', hPS'⟩ * c = c * α ⟨P', hPS'⟩ := by
    intro P' hP' hPS'
    rw [← hconj P' hP' hPS', hc]
    have hPg : P' * g = g * P' := P23.region_comm disjoint_compl_right hP' hg
    calc W * P' * star W * (W * g * star W) = W * (P' * g) * star W := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star W) W, hW1, Matrix.one_mul]
      _ = W * (g * P') * star W := by rw [hPg]
      _ = W * g * star W * (W * P' * star W) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star W) W, hW1, Matrix.one_mul]
  set α₀ : regionAlg d (Set.univ : Set S) →⋆ₐ[ℂ] Obs d := (regionAlg d Set.univ).subtype with hα₀
  have hHg : ∀ x (i : P23.SP (d x)), P23.Hg Set.univ α₀ x i = siteOp d x (P23.spU i) := by
    intro x i; rw [P23.Hg_pos Set.univ α₀ (Set.mem_univ x)]; rfl
  have hS' : ∀ x ∈ xs, x ∈ (Set.univ : Set S) := fun x _ => Set.mem_univ x
  have hb : ∀ x ∈ xs, ∀ i, ‖P23.Hg Set.univ α₀ x i * c - c * P23.Hg Set.univ α₀ x i‖ ≤ 2 * ε := by
    intro x hx i
    rw [hHg]
    have hxX := (hxs x).mp hx
    have hsub : nbhd δ {x} r ⊆ Y := by
      rintro y ⟨x', hx', hle⟩
      rw [Set.mem_singleton_iff] at hx'
      subst hx'
      exact ⟨_, hxX, hle⟩
    have hsubS : nbhd δ {x} r ⊆ S₀ := hsub.trans hXr
    set u := siteOp d x (P23.spU i) with hu_def
    have hu : u ∈ (siteAlg d x : Set (Obs d)) := P23.siteOp_mem (Set.mem_singleton x) _
    obtain ⟨b, ⟨a', ha', rfl⟩, hbd⟩ := hα x (hX hxX) hsubS u hu
    have ha'Y : (a' : Obs d) ∈ regionAlg d Y := regionAlg_mono d hsub ha'
    have hbc : α a' * c = c * α a' := by
      have := hcB (a' : Obs d) ha'Y a'.2
      simpa using this
    have huu : u ∈ unitary (Obs d) := P23.siteOp_spU_unitary x i
    have hn1 : ‖u‖ = 1 := CStarRing.norm_of_mem_unitary huu
    have hc1 : ‖c‖ = 1 := CStarRing.norm_of_mem_unitary hcu
    have e : u * c - c * u = (u - α a') * c - c * (u - α a') := by
      rw [sub_mul, mul_sub, hbc]; abel
    rw [e]
    calc ‖(u - α a') * c - c * (u - α a')‖ ≤ ‖(u - α a') * c‖ + ‖c * (u - α a')‖ := norm_sub_le _ _
      _ ≤ ‖u - α a'‖ * ‖c‖ + ‖c‖ * ‖u - α a'‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖u - α a'‖ := by rw [hc1]; ring
      _ ≤ 2 * (ε * ‖u‖) := by linarith
      _ = 2 * ε := by rw [hn1]; ring
  set c' := P23.Gav Set.univ α₀ xs c with hc'
  have hdist : ‖c - c'‖ ≤ 2 * ε * xs.length :=
    P23.Gav_dist Set.univ α₀ xs hxs_nd hS' c (2 * ε) hb
  have hgen : ∀ w0 : Obs d,
      (∀ x ∈ xs, ∀ i, P23.Hg Set.univ α₀ x i * w0 = w0 * P23.Hg Set.univ α₀ x i) →
      ∀ x ∈ X, ∀ m, siteOp d x m * w0 = w0 * siteOp d x m := by
    intro w0 hw0 x hx m
    exact P23.comm_of_spU (P23.siteOpL x) w0 (fun i => by
      have := hw0 x ((hxs x).mpr hx) i
      rw [hHg] at this
      exact this) m
  have hXc : regionAlg d X ≤ StarSubalgebra.centralizer ℂ ({c'} : Set (Obs d)) := by
    apply StarAlgebra.adjoin_le
    intro w hw
    simp only [Set.mem_iUnion, Set.mem_range] at hw
    obtain ⟨x, hx, m, rfl⟩ := hw
    rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
    intro g0 hg0
    rw [Set.mem_singleton_iff] at hg0
    subst hg0
    constructor
    · exact (hgen _ (P23.Gav_comm Set.univ α₀ xs hxs_nd hS' c) x hx m).symm
    · rw [hc', P23.Gav_star]
      exact (hgen _ (P23.Gav_comm Set.univ α₀ xs hxs_nd hS' (star c)) x hx m).symm
  have hzc : c' * z = z * c' :=
    ((StarSubalgebra.mem_centralizer_iff ℂ).mp (hXc hz) c' rfl).1
  have e : c * z - z * c = (c - c') * z - z * (c - c') := by
    rw [sub_mul, mul_sub, hzc]; abel
  rw [e]
  have hza : 0 ≤ ‖z‖ := norm_nonneg _
  calc ‖(c - c') * z - z * (c - c')‖ ≤ ‖(c - c') * z‖ + ‖z * (c - c')‖ := norm_sub_le _ _
    _ ≤ ‖c - c'‖ * ‖z‖ + ‖z‖ * ‖c - c'‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖c - c'‖ * ‖z‖ := by ring
    _ ≤ 2 * (2 * ε * xs.length) * ‖z‖ := by
        apply mul_le_mul_of_nonneg_right _ hza
        linarith
    _ = 4 * ε * X.ncard * ‖z‖ := by rw [hlen]; ring
