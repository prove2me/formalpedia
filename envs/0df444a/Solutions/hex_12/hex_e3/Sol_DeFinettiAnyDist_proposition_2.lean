-- Prove2me | solution 1 for DeFinettiAnyDist.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:57:56.356918+00:00
-- url     : https://prove2.me/submissions/eafd377d-7a5b-4034-b5b6-0c518bd22a1d

import Mathlib
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_1d.hex_4b.Def_DeFinettiAnyDist_AlmostIID
import Definitions.hex_c7.hex_b0.Def_DeFinettiAnyDist_ChannelSetting

set_option autoImplicit false
set_option linter.all false

open Matrix
open scoped Kronecker ComplexOrder

open DeFinettiAnyDist

namespace P2Aux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product operator `⊗_t M_t`. -/
def prodOp {k : ℕ} (M : Fin k → Matrix ι ι ℂ) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  Matrix.of fun i j => ∏ t, M t (i t) (j t)

/-- Product vector `⊗_t u_t`. -/
def prodVec {k : ℕ} (u : Fin k → ι → ℂ) : (Fin k → ι) → ℂ := fun i => ∏ t, u t (i t)

lemma prodOp_apply {k : ℕ} (M : Fin k → Matrix ι ι ℂ) (i j : Fin k → ι) :
    prodOp M i j = ∏ t, M t (i t) (j t) := rfl

lemma prodOp_mul {k : ℕ} (M N : Fin k → Matrix ι ι ℂ) :
    prodOp M * prodOp N = prodOp (fun t => M t * N t) := by
  ext i j
  simp only [mul_apply, prodOp_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.prod_mul_distrib]

lemma prodOp_mulVec {k : ℕ} (M : Fin k → Matrix ι ι ℂ) (u : Fin k → ι → ℂ) :
    prodOp M *ᵥ prodVec u = prodVec (fun t => M t *ᵥ u t) := by
  ext i
  simp only [mulVec, dotProduct, prodOp_apply, prodVec]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.prod_mul_distrib]

lemma prodOp_conjTranspose {k : ℕ} (M : Fin k → Matrix ι ι ℂ) :
    (prodOp M)ᴴ = prodOp (fun t => (M t)ᴴ) := by
  ext i j
  simp only [conjTranspose_apply, prodOp_apply, star_prod]

lemma trace_prodOp {k : ℕ} (M : Fin k → Matrix ι ι ℂ) :
    (prodOp M).trace = ∏ t, (M t).trace := by
  simp only [trace, diag, prodOp_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma prodOp_one {k : ℕ} : prodOp (fun _ : Fin k => (1 : Matrix ι ι ℂ)) = 1 := by
  ext i j
  simp only [prodOp_apply, one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨t, ht⟩ : ∃ t, i t ≠ j t := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

lemma prodOp_eq_zero {k : ℕ} (M : Fin k → Matrix ι ι ℂ) (t : Fin k) (ht : M t = 0) :
    prodOp M = 0 := by
  ext i j
  simp only [prodOp_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

lemma tpow_eq_prodOp {k : ℕ} (X : Matrix ι ι ℂ) : tpow k X = prodOp (fun _ => X) := rfl

lemma vtpow_eq_prodVec {k : ℕ} (v : ι → ℂ) : vtpow k v = prodVec (fun _ => v) := rfl

lemma proj_prodVec {k : ℕ} (u : Fin k → ι → ℂ) : proj (prodVec u) = prodOp (fun t => proj (u t)) := by
  ext i j
  simp only [proj, vecMulVec_apply, prodOp_apply, prodVec, Pi.star_apply, star_prod]
  rw [← Finset.prod_mul_distrib]

lemma defectProj_eq {α : Type*} [Fintype α] [DecidableEq α] (k j : ℕ) (φ : α → ℂ) :
    defectProj k j φ = ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
      prodOp (fun t => if t ∈ S then 1 - proj φ else proj φ) := by
  unfold defectProj
  apply Finset.sum_congr rfl
  intro S _
  ext i i'
  simp only [Matrix.of_apply, prodOp_apply]
  apply Finset.prod_congr rfl
  intro t _
  split_ifs <;> rfl

section ProjLemmas

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma star_dot_self (φ : α → ℂ) (hφ : IsUnitVec φ) : star φ ⬝ᵥ φ = 1 := by
  unfold IsUnitVec at hφ
  simp only [dotProduct, Pi.star_apply]
  have : ∀ a, star (φ a) * φ a = ((‖φ a‖ ^ 2 : ℝ) : ℂ) := by
    intro a
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  simp_rw [this]
  rw [← Complex.ofReal_sum, hφ, Complex.ofReal_one]

lemma proj_mul_proj (φ : α → ℂ) (hφ : IsUnitVec φ) : proj φ * proj φ = proj φ := by
  unfold proj
  rw [vecMulVec_mul_vecMulVec, star_dot_self φ hφ, one_smul]

lemma proj_mulVec_self (φ : α → ℂ) (hφ : IsUnitVec φ) : proj φ *ᵥ φ = φ := by
  unfold proj
  rw [vecMulVec_mulVec, star_dot_self φ hφ, MulOpposite.op_one, one_smul]

lemma proj_herm (φ : α → ℂ) : (proj φ)ᴴ = proj φ := by
  unfold proj
  rw [conjTranspose_vecMulVec, star_star]

/-- The product projector for a defect set `S`. -/
def Qp {k : ℕ} (φ : α → ℂ) (S : Finset (Fin k)) : Matrix (Fin k → α) (Fin k → α) ℂ :=
  prodOp (fun t => if t ∈ S then 1 - proj φ else proj φ)

lemma Qp_mul {k : ℕ} (φ : α → ℂ) (hφ : IsUnitVec φ) (S T : Finset (Fin k)) :
    Qp φ S * Qp φ T = if S = T then Qp φ S else 0 := by
  unfold Qp
  rw [prodOp_mul]
  have hpp := proj_mul_proj φ hφ
  split_ifs with h
  · subst h
    congr 1
    funext t
    split_ifs
    · rw [sub_mul, one_mul, mul_sub, mul_one, hpp, sub_self, sub_zero]
    · exact hpp
  · obtain ⟨t, ht⟩ : ∃ t, ¬ (t ∈ S ↔ t ∈ T) := by
      by_contra hc
      push Not at hc
      exact h (Finset.ext hc)
    apply prodOp_eq_zero _ t
    by_cases h1 : t ∈ S
    · have h2 : t ∉ T := fun h2 => ht ⟨fun _ => h2, fun _ => h1⟩
      simp only [if_pos h1, if_neg h2]
      rw [sub_mul, one_mul, hpp, sub_self]
    · have h2 : t ∈ T := by by_contra h2; exact ht ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      simp only [if_neg h1, if_pos h2]
      rw [mul_sub, mul_one, hpp, sub_self]

lemma Qp_herm {k : ℕ} (φ : α → ℂ) (S : Finset (Fin k)) : (Qp φ S)ᴴ = Qp φ S := by
  unfold Qp
  rw [prodOp_conjTranspose]
  congr 1
  funext t
  split_ifs
  · rw [conjTranspose_sub, conjTranspose_one, proj_herm]
  · rw [proj_herm]

lemma almostProj_eq {k : ℕ} (r : ℕ) (φ : α → ℂ) :
    almostProj k r φ = ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ r),
      Qp φ S := by
  unfold almostProj
  simp_rw [defectProj_eq]
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_congr
    · ext S
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · intro h; exact ⟨S.card, by omega, rfl⟩
    · intro S _; rfl
  · intro j _ j' _ hjj'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S h1 h2
    rw [Finset.mem_powersetCard] at h1 h2
    omega

lemma almostProj_sq {k : ℕ} (r : ℕ) (φ : α → ℂ) (hφ : IsUnitVec φ) :
    almostProj k r φ * almostProj k r φ = almostProj k r φ := by
  rw [almostProj_eq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  simp_rw [Qp_mul φ hφ]
  rw [Finset.sum_ite_eq]
  rw [if_pos hS]

lemma almostProj_herm {k : ℕ} (r : ℕ) (φ : α → ℂ) : (almostProj k r φ)ᴴ = almostProj k r φ := by
  rw [almostProj_eq, conjTranspose_sum]
  simp_rw [Qp_herm]

/-- Product vectors that equal `φ` outside a set of at most `r` sites lie in the range of `P`. -/
lemma almostProj_prodVec {k : ℕ} (r : ℕ) (φ : α → ℂ) (hφ : IsUnitVec φ) (u : Fin k → α → ℂ)
    (S₀ : Finset (Fin k)) (hS₀ : S₀.card ≤ r) (hu : ∀ t, t ∉ S₀ → u t = φ) :
    almostProj k r φ *ᵥ prodVec u = prodVec u := by
  rw [almostProj_eq, Matrix.sum_mulVec]
  have hzero : ∀ S : Finset (Fin k), ¬ S ⊆ S₀ → Qp φ S *ᵥ prodVec u = 0 := by
    intro S hS
    obtain ⟨t, htS, htS₀⟩ := Finset.not_subset.mp hS
    unfold Qp
    rw [prodOp_mulVec]
    ext i
    simp only [prodVec, Pi.zero_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ t)
    rw [if_pos htS, hu t htS₀, sub_mulVec, one_mulVec, proj_mulVec_self φ hφ, sub_self]
    rfl
  rw [← Finset.sum_subset (s₁ := S₀.powerset)]
  · -- Σ_{S ⊆ S₀} Q_S u = u
    unfold Qp
    simp_rw [prodOp_mulVec]
    ext i
    simp only [Finset.sum_apply, prodVec]
    have key : ∀ t, u t (i t) = (((1 - proj φ) *ᵥ u t) (i t)) + ((proj φ *ᵥ u t) (i t)) := by
      intro t
      rw [sub_mulVec, one_mulVec, Pi.sub_apply]; ring
    have hsplit : ∏ t, u t (i t) = (∏ t ∈ S₀, ((((1 - proj φ) *ᵥ u t) (i t)) + ((proj φ *ᵥ u t) (i t)))) *
        ∏ t ∈ Finset.univ \ S₀, ((proj φ *ᵥ u t) (i t)) := by
      have h1 : ∏ t ∈ S₀, u t (i t) = ∏ t ∈ S₀, ((((1 - proj φ) *ᵥ u t) (i t)) + ((proj φ *ᵥ u t) (i t))) :=
        Finset.prod_congr rfl (fun t _ => key t)
      have h2 : ∏ t ∈ Finset.univ \ S₀, u t (i t) = ∏ t ∈ Finset.univ \ S₀, ((proj φ *ᵥ u t) (i t)) := by
        apply Finset.prod_congr rfl
        intro t ht
        rw [Finset.mem_sdiff] at ht
        rw [hu t ht.2, proj_mulVec_self φ hφ]
      rw [← Finset.prod_sdiff (Finset.subset_univ S₀), h1, h2]
      ring
    have hexp := Finset.prod_add (fun t => ((1 - proj φ) *ᵥ u t) (i t)) (fun t => (proj φ *ᵥ u t) (i t)) S₀
    beta_reduce at hexp
    rw [hsplit, hexp, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.mem_powerset] at hS
    rw [← Finset.prod_sdiff (Finset.subset_univ S₀)]
    rw [mul_comm (∏ t ∈ Finset.univ \ S₀, _), ← Finset.prod_sdiff hS]
    have e1 : ∏ t ∈ S₀ \ S, ((if t ∈ S then 1 - proj φ else proj φ) *ᵥ u t) (i t) =
        ∏ t ∈ S₀ \ S, (proj φ *ᵥ u t) (i t) := by
      apply Finset.prod_congr rfl; intro t ht; rw [Finset.mem_sdiff] at ht; rw [if_neg ht.2]
    have e2 : ∏ t ∈ S, ((if t ∈ S then 1 - proj φ else proj φ) *ᵥ u t) (i t) =
        ∏ t ∈ S, ((1 - proj φ) *ᵥ u t) (i t) := by
      apply Finset.prod_congr rfl; intro t ht; rw [if_pos ht]
    have e3 : ∏ t ∈ Finset.univ \ S₀, ((if t ∈ S then 1 - proj φ else proj φ) *ᵥ u t) (i t) =
        ∏ t ∈ Finset.univ \ S₀, (proj φ *ᵥ u t) (i t) := by
      apply Finset.prod_congr rfl; intro t ht; rw [Finset.mem_sdiff] at ht
      rw [if_neg (fun h => ht.2 (hS h))]
    rw [e1, e2, e3]
    ring
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (Finset.card_le_card hS).trans hS₀⟩
  · intro S _ hS
    rw [Finset.mem_powerset] at hS
    exact hzero S hS

end ProjLemmas

section Weyl

variable {d : ℕ} [NeZero d]

/-- A primitive `d`-th root of unity. -/
noncomputable def ζ (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

lemma ζ_prim : IsPrimitiveRoot (ζ d) d := Complex.isPrimitiveRoot_exp d (NeZero.ne d)

lemma ζ_conj : starRingEnd ℂ (ζ d) = (ζ d)⁻¹ := by
  have h1 : ‖ζ d‖ = 1 := (ζ_prim (d := d)).norm'_eq_one (NeZero.ne d)
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h1]
  simp

lemma geom_root_sum (z : ℂ) (hz : z ^ d = 1) :
    ∑ b : Fin d, z ^ (b : ℕ) = if z = 1 then (d : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun b => z ^ b)]
  split_ifs with h
  · subst h; simp
  · rw [geom_sum_eq h, hz, sub_self, zero_div]

lemma ζ_pow_eq_iff (j j' : Fin d) : (ζ d) ^ (j : ℕ) = (ζ d) ^ (j' : ℕ) ↔ j = j' := by
  constructor
  · intro h
    exact Fin.ext ((ζ_prim (d := d)).pow_inj j.isLt j'.isLt h)
  · rintro rfl; rfl

lemma ζ_pow_pow (n : ℕ) : ((ζ d) ^ n) ^ d = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, (ζ_prim (d := d)).pow_eq_one, one_pow]

lemma ζ_inv_pow_pow (n : ℕ) : ((ζ d)⁻¹ ^ n) ^ d = 1 := by
  rw [inv_pow, inv_pow, ζ_pow_pow, inv_one]

/-- The Weyl (clock-and-shift) operators `X^a Z^b`. -/
noncomputable def W (β : Fin d × Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if i = j + β.1 then (ζ d) ^ ((β.2 : ℕ) * (j : ℕ)) else 0

lemma W_zero : W ((0, 0) : Fin d × Fin d) = 1 := by
  ext i j
  simp only [W, Matrix.of_apply, add_zero, Fin.val_zero, zero_mul, pow_zero, one_apply]

lemma W_mul_conjTranspose (β : Fin d × Fin d) : W β * (W β)ᴴ = 1 := by
  ext i i'
  simp only [mul_apply, conjTranspose_apply, W, Matrix.of_apply, one_apply]
  have hz : ∀ n : ℕ, (ζ d) ^ n * star ((ζ d) ^ n) = 1 := by
    intro n
    rw [star_pow, Complex.star_def, ζ_conj, ← mul_pow, mul_inv_cancel₀ ((ζ_prim (d := d)).ne_zero (NeZero.ne d)),
      one_pow]
  rw [Finset.sum_eq_single (i - β.1)]
  · have h1 : i = (i - β.1) + β.1 := by abel
    rw [if_pos h1]
    by_cases hii : i = i'
    · subst hii; rw [if_pos h1, if_pos rfl, hz]
    · rw [if_neg hii]
      have : ¬ i' = (i - β.1) + β.1 := by rw [← h1]; exact fun h => hii h.symm
      rw [if_neg this, star_zero, mul_zero]
  · intro j _ hj
    have : ¬ i = j + β.1 := by intro h; apply hj; rw [h]; abel
    rw [if_neg this, zero_mul]
  · simp

lemma W_conjTranspose_mul (β : Fin d × Fin d) : (W β)ᴴ * W β = 1 := by
  have h := W_mul_conjTranspose β
  exact mul_eq_one_comm.mp h

lemma W_orth (β γ : Fin d × Fin d) :
    ((W β)ᴴ * W γ).trace = if β = γ then (d : ℂ) else 0 := by
  simp only [trace, diag, mul_apply, conjTranspose_apply, W, Matrix.of_apply]
  have h1 : ∀ j : Fin d, ∑ i : Fin d, star (if i = j + β.1 then (ζ d) ^ ((β.2 : ℕ) * (j : ℕ)) else 0) *
      (if i = j + γ.1 then (ζ d) ^ ((γ.2 : ℕ) * (j : ℕ)) else 0) =
      if β.1 = γ.1 then ((ζ d)⁻¹ ^ (β.2 : ℕ) * (ζ d) ^ (γ.2 : ℕ)) ^ (j : ℕ) else 0 := by
    intro j
    rw [Finset.sum_eq_single (j + β.1)]
    · rw [if_pos rfl, star_pow, Complex.star_def, ζ_conj]
      by_cases hb : β.1 = γ.1
      · rw [if_pos (by rw [hb]), if_pos hb, mul_pow, ← pow_mul, ← pow_mul]
      · rw [if_neg (fun h => hb (add_left_cancel h)), if_neg hb, mul_zero]
    · intro i _ hi
      rw [if_neg hi, star_zero, zero_mul]
    · simp
  rw [Finset.sum_congr rfl (fun j _ => h1 j)]
  by_cases hb : β.1 = γ.1
  · simp only [if_pos hb]
    rw [geom_root_sum]
    · by_cases hc : β.2 = γ.2
      · have : β = γ := Prod.ext hb hc
        rw [if_pos this, hc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ((ζ_prim (d := d)).ne_zero (NeZero.ne d))),
          if_pos rfl]
      · have hne : β ≠ γ := fun h => hc (by rw [h])
        rw [if_neg hne, if_neg]
        intro h
        apply hc
        rw [inv_pow, inv_mul_eq_one₀ (pow_ne_zero _ ((ζ_prim (d := d)).ne_zero (NeZero.ne d)))] at h
        exact (ζ_pow_eq_iff β.2 γ.2).mp h
    · rw [mul_pow, ζ_inv_pow_pow, ζ_pow_pow, one_mul]
  · simp only [if_neg hb, Finset.sum_const_zero]
    rw [if_neg (fun h => hb (by rw [h]))]

lemma W_complete (i j i' j' : Fin d) :
    ∑ β : Fin d × Fin d, W β i j * star (W β i' j') =
      if i = i' ∧ j = j' then (d : ℂ) else 0 := by
  simp only [W, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (i - j)]
  · have h1 : i = j + (i - j) := by abel
    simp only [if_pos h1]
    by_cases hi : i' = j' + (i - j)
    · simp only [if_pos hi]
      have h2 : ∀ b : Fin d, (ζ d) ^ ((b : ℕ) * (j : ℕ)) * star ((ζ d) ^ ((b : ℕ) * (j' : ℕ))) =
          ((ζ d) ^ (j : ℕ) * (ζ d)⁻¹ ^ (j' : ℕ)) ^ (b : ℕ) := by
        intro b
        rw [star_pow, Complex.star_def, ζ_conj, mul_pow, ← pow_mul, ← pow_mul, mul_comm (j : ℕ) (b : ℕ),
          mul_comm (j' : ℕ) (b : ℕ)]
      rw [Finset.sum_congr rfl (fun b _ => h2 b), geom_root_sum]
      · by_cases hj : j = j'
        · subst hj
          have : i = i' := by rw [hi]; exact h1
          rw [if_pos (by rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ ((ζ_prim (d := d)).ne_zero (NeZero.ne d)))]),
            if_pos ⟨this, rfl⟩]
        · rw [if_neg, if_neg (fun h => hj h.2)]
          intro h
          apply hj
          rw [inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ ((ζ_prim (d := d)).ne_zero (NeZero.ne d)))] at h
          exact (ζ_pow_eq_iff j j').mp h
      · rw [mul_pow, ζ_inv_pow_pow, ζ_pow_pow, one_mul]
    · simp only [if_neg hi, star_zero, mul_zero, Finset.sum_const_zero]
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hi h1
  · intro a _ ha
    have : ¬ i = j + a := by intro h; apply ha; rw [h]; abel
    simp only [if_neg this, zero_mul, Finset.sum_const_zero]
  · simp

end Weyl

section Strings

variable {d : ℕ} [NeZero d] {k : ℕ}

/-- Weyl strings `F_α = ⊗_t W_{α_t}`. -/
noncomputable def F (α : Fin k → Fin d × Fin d) : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
  prodOp (fun t => W (α t))

lemma F_mul_conjTranspose (α : Fin k → Fin d × Fin d) : F α * (F α)ᴴ = 1 := by
  unfold F
  rw [prodOp_conjTranspose, prodOp_mul]
  simp_rw [W_mul_conjTranspose]
  exact prodOp_one

lemma F_conjTranspose_mul (α : Fin k → Fin d × Fin d) : (F α)ᴴ * F α = 1 :=
  mul_eq_one_comm.mp (F_mul_conjTranspose α)

lemma F_orth (α β : Fin k → Fin d × Fin d) :
    ((F α)ᴴ * F β).trace = if α = β then (d : ℂ) ^ k else 0 := by
  unfold F
  rw [prodOp_conjTranspose, prodOp_mul, trace_prodOp]
  simp_rw [W_orth]
  split_ifs with h
  · subst h; simp
  · obtain ⟨t, ht⟩ : ∃ t, α t ≠ β t := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

lemma trace_W (β : Fin d × Fin d) : (W β).trace = if β = 0 then (d : ℂ) else 0 := by
  have := W_orth ((0, 0) : Fin d × Fin d) β
  rw [W_zero, conjTranspose_one, one_mul] at this
  rw [this]
  congr 1
  exact propext ⟨fun h => h.symm, fun h => h.symm⟩

lemma F_expand (X : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    X = ∑ α : Fin k → Fin d × Fin d, (((d : ℂ) ^ k)⁻¹ * ((F α)ᴴ * X).trace) • F α := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, trace, diag, mul_apply,
    conjTranspose_apply]
  have hd : ((d : ℂ) ^ k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne d))
  have key : ∀ i' j' : Fin k → Fin d, ∑ α : Fin k → Fin d × Fin d, F α i j * star (F α i' j') =
      if i = i' ∧ j = j' then (d : ℂ) ^ k else 0 := by
    intro i' j'
    simp only [F, prodOp_apply, star_prod]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (t := fun _ => Finset.univ)
      (f := fun t β => W β (i t) (j t) * star (W β (i' t) (j' t)))]
    simp_rw [W_complete]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have : ∃ t, ¬ (i t = i' t ∧ j t = j' t) := by
        by_contra hc; push Not at hc
        exact h ⟨funext fun t => (hc t).1, funext fun t => (hc t).2⟩
      obtain ⟨t, ht⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)
  have : ∑ α : Fin k → Fin d × Fin d, ((d : ℂ) ^ k)⁻¹ * (∑ x, ∑ y, star (F α y x) * X y x) * F α i j =
      ((d : ℂ) ^ k)⁻¹ * ∑ x, ∑ y, X y x * ∑ α : Fin k → Fin d × Fin d, F α i j * star (F α y x) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro α _
    ring
  rw [this]
  simp_rw [key]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp only [and_self, if_true]
      field_simp
    · intro y _ hy; rw [if_neg (fun h => hy h.1.symm)]
    · simp
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro y _
    rw [if_neg (fun h => hx h.2.symm)]
  · simp

end Strings

section Marg

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {k : ℕ}

lemma ptraceSitesR_apply (M : Matrix (Fin k → a × b) (Fin k → a × b) ℂ) (i j : Fin k → a) :
    ptraceSitesR M i j = ∑ x : Fin k → b, M ((regroup a b k).symm (i, x)) ((regroup a b k).symm (j, x)) := by
  rfl

lemma kronSitesProd_one_apply (X : Matrix (Fin k → a) (Fin k → a) ℂ) (p q : Fin k → a × b) :
    kronSitesProd X (1 : Matrix (Fin k → b) (Fin k → b) ℂ) p q =
      X (fun t => (p t).1) (fun t => (q t).1) * (if (fun t => (p t).2) = (fun t => (q t).2) then 1 else 0) := by
  simp only [kronSitesProd, reindex_apply, submatrix_apply, Equiv.symm_symm, kroneckerMap_apply, one_apply]
  rfl

lemma regroup_symm_apply (i : Fin k → a) (x : Fin k → b) :
    (regroup a b k).symm (i, x) = fun t => (i t, x t) := rfl

lemma ptraceR_kron {a' b' : Type*} [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    (X Y : Matrix a' a' ℂ) (N : Matrix (a' × b') (a' × b') ℂ) :
    ptraceR ((X ⊗ₖ (1 : Matrix b' b' ℂ)) * N * (Y ⊗ₖ (1 : Matrix b' b' ℂ))) = X * ptraceR N * Y := by
  ext i j
  simp only [ptraceR, Matrix.of_apply, mul_apply, kroneckerMap_apply, one_apply, Fintype.sum_prod_type]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x1 _
  rw [← Finset.sum_mul]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

lemma reindex_kronSitesProd (X : Matrix (Fin k → a) (Fin k → a) ℂ) :
    reindex (regroup a b k) (regroup a b k) (kronSitesProd X (1 : Matrix (Fin k → b) (Fin k → b) ℂ)) =
      X ⊗ₖ (1 : Matrix (Fin k → b) (Fin k → b) ℂ) := by
  unfold kronSitesProd
  rw [reindex_apply, reindex_apply, submatrix_submatrix]
  simp

lemma marg_kron (X Y : Matrix (Fin k → a) (Fin k → a) ℂ) (M : Matrix (Fin k → a × b) (Fin k → a × b) ℂ) :
    ptraceSitesR (kronSitesProd X (1 : Matrix (Fin k → b) (Fin k → b) ℂ) * M *
      kronSitesProd Y (1 : Matrix (Fin k → b) (Fin k → b) ℂ)) = X * ptraceSitesR M * Y := by
  unfold ptraceSitesR
  have h : ∀ A B : Matrix (Fin k → a × b) (Fin k → a × b) ℂ,
      reindex (regroup a b k) (regroup a b k) (A * B) =
        reindex (regroup a b k) (regroup a b k) A * reindex (regroup a b k) (regroup a b k) B := by
    intro A B
    rw [reindex_apply, reindex_apply, reindex_apply]
    exact (Matrix.submatrix_mul_equiv A B _ (regroup a b k).symm _).symm
  rw [h, h, reindex_kronSitesProd, reindex_kronSitesProd, ptraceR_kron]

lemma trace_ptraceSitesR (M : Matrix (Fin k → a × b) (Fin k → a × b) ℂ) :
    (ptraceSitesR M).trace = M.trace := by
  unfold ptraceSitesR
  have : (reindex (regroup a b k) (regroup a b k) M).trace = M.trace := by
    simp only [trace, diag, reindex_apply, submatrix_apply]
    exact Equiv.sum_comp (regroup a b k).symm (fun p => M p p)
  rw [← this]
  simp only [trace, diag, ptraceR, Matrix.of_apply, Fintype.sum_prod_type]

lemma kronSitesProd_one_one :
    kronSitesProd (1 : Matrix (Fin k → a) (Fin k → a) ℂ) (1 : Matrix (Fin k → b) (Fin k → b) ℂ) = 1 := by
  unfold kronSitesProd
  rw [one_kronecker_one, reindex_apply, submatrix_one_equiv]

lemma trace_kron_mul (X : Matrix (Fin k → a) (Fin k → a) ℂ) (M : Matrix (Fin k → a × b) (Fin k → a × b) ℂ) :
    (kronSitesProd X (1 : Matrix (Fin k → b) (Fin k → b) ℂ) * M).trace = (X * ptraceSitesR M).trace := by
  have := marg_kron X 1 M
  rw [kronSitesProd_one_one, mul_one, mul_one] at this
  rw [← trace_ptraceSitesR, this]

lemma kronSitesProd_prodOp (M : Fin k → Matrix a a ℂ) :
    kronSitesProd (prodOp M) (1 : Matrix (Fin k → b) (Fin k → b) ℂ) =
      prodOp (fun t => M t ⊗ₖ (1 : Matrix b b ℂ)) := by
  ext p q
  simp only [kronSitesProd, reindex_apply, submatrix_apply, Equiv.symm_symm, kroneckerMap_apply,
    prodOp_apply, one_apply]
  rw [Finset.prod_mul_distrib]
  congr 1
  by_cases h : (regroup a b k p).2 = (regroup a b k q).2
  · rw [if_pos h]
    symm
    apply Finset.prod_eq_one
    intro t _
    have := congrFun h t
    exact if_pos this
  · rw [if_neg h]
    symm
    obtain ⟨t, ht⟩ : ∃ t, (p t).2 ≠ (q t).2 := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

lemma marg_proj_vtpow (φ : a × b → ℂ) :
    ptraceSitesR (proj (vtpow k φ)) = tpow k (ptraceR (proj φ)) := by
  ext i j
  rw [ptraceSitesR_apply]
  simp only [proj, vecMulVec_apply, vtpow, tpow, ptraceR, Matrix.of_apply, Pi.star_apply, star_prod,
    regroup_symm_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.prod_mul_distrib]

end Marg

section Perm

variable {γ : Type*} [Fintype γ] [DecidableEq γ] {k : ℕ}

lemma permMat_conj_apply (π : Equiv.Perm (Fin k)) (M : Matrix (Fin k → γ) (Fin k → γ) ℂ)
    (i j : Fin k → γ) :
    (permMat π * M * (permMat π)ᴴ : Matrix (Fin k → γ) (Fin k → γ) ℂ) i j = M (i ∘ π) (j ∘ π) := by
  simp only [mul_apply, permMat, Matrix.of_apply, conjTranspose_apply]
  have h1 : ∀ l, ∑ m, (if i = m ∘ π.symm then (1 : ℂ) else 0) * M m l = M (i ∘ π) l := by
    intro l
    rw [Finset.sum_eq_single (i ∘ π)]
    · rw [if_pos (by ext t; simp), one_mul]
    · intro m _ hm
      rw [if_neg, zero_mul]
      intro h; apply hm; rw [h]; ext t; simp
    · simp
  simp_rw [h1]
  rw [Finset.sum_eq_single (j ∘ π)]
  · rw [if_pos (by ext t; simp), star_one, mul_one]
  · intro l _ hl
    rw [if_neg, star_zero, mul_zero]
    intro h; apply hl; rw [h]; ext t; simp
  · simp

lemma permMat_conjTranspose_mul (π : Equiv.Perm (Fin k)) :
    (permMat π : Matrix (Fin k → γ) (Fin k → γ) ℂ)ᴴ * permMat π = 1 := by
  ext i j
  simp only [mul_apply, permMat, Matrix.of_apply, conjTranspose_apply, one_apply]
  rw [Finset.sum_eq_single (i ∘ π.symm)]
  · rw [if_pos rfl, star_one, one_mul]
    by_cases h : i = j
    · subst h; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h, if_neg]
      intro h'
      apply h
      ext t
      have := congrFun h' (π t)
      simpa using this
  · intro l _ hl
    rw [if_neg (fun h => hl h), star_zero, zero_mul]
  · simp

lemma permMat_mul_conjTranspose (π : Equiv.Perm (Fin k)) :
    (permMat π : Matrix (Fin k → γ) (Fin k → γ) ℂ) * (permMat π)ᴴ = 1 :=
  mul_eq_one_comm.mp (permMat_conjTranspose_mul π)

lemma tpow_perm (π : Equiv.Perm (Fin k)) (X : Matrix γ γ ℂ) :
    permMat π * tpow k X * (permMat π)ᴴ = tpow k X := by
  ext i j
  rw [permMat_conj_apply]
  simp only [tpow, Matrix.of_apply, Function.comp]
  exact Equiv.prod_comp π (fun t => X (i t) (j t))

end Perm

section PermMarg

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {k : ℕ}

lemma marg_perm (π : Equiv.Perm (Fin k)) (M : Matrix (Fin k → a × b) (Fin k → a × b) ℂ) :
    ptraceSitesR (permMat π * M * (permMat π)ᴴ) = permMat π * ptraceSitesR M * (permMat π)ᴴ := by
  ext i j
  rw [permMat_conj_apply, ptraceSitesR_apply, ptraceSitesR_apply]
  simp_rw [permMat_conj_apply]
  rw [← Equiv.sum_comp (Equiv.arrowCongr π (Equiv.refl b))]
  apply Finset.sum_congr rfl
  intro x _
  congr 1 <;> (ext t <;> simp [regroup_symm_apply, Equiv.arrowCongr_apply])

end PermMarg

section PPerm

variable {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}

lemma almostProj_perm (r : ℕ) (φ : α → ℂ) (π : Equiv.Perm (Fin k)) :
    permMat π * almostProj k r φ * (permMat π)ᴴ = almostProj k r φ := by
  ext i j
  rw [permMat_conj_apply, almostProj_eq, Matrix.sum_apply, Matrix.sum_apply]
  apply Finset.sum_nbij' (fun S => S.map π.toEmbedding) (fun S => S.map π.symm.toEmbedding)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_map] at hS ⊢
    exact hS
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_map] at hS ⊢
    exact hS
  · intro S _
    ext t; simp
  · intro S _
    ext t; simp
  · intro S _
    simp only [Qp, prodOp_apply, Function.comp]
    rw [← Equiv.prod_comp π.symm]
    apply Finset.prod_congr rfl
    intro t _
    simp only [Equiv.apply_symm_apply, Finset.mem_map_equiv, Equiv.symm_symm]

end PPerm

section Pair

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {k : ℕ}

lemma kronSitesProd_conjTranspose (X : Matrix (Fin k → a) (Fin k → a) ℂ) :
    (kronSitesProd X (1 : Matrix (Fin k → b) (Fin k → b) ℂ))ᴴ = kronSitesProd Xᴴ (1 : Matrix (Fin k → b) (Fin k → b) ℂ) := by
  unfold kronSitesProd
  rw [reindex_apply, reindex_apply, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

lemma kronSitesProd_mul (X Y : Matrix (Fin k → a) (Fin k → a) ℂ) :
    kronSitesProd X (1 : Matrix (Fin k → b) (Fin k → b) ℂ) * kronSitesProd Y (1 : Matrix (Fin k → b) (Fin k → b) ℂ) =
      kronSitesProd (X * Y) (1 : Matrix (Fin k → b) (Fin k → b) ℂ) := by
  unfold kronSitesProd
  rw [reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]

lemma vecMulVec_mulVec_pair {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : ι → ℂ) :
    vecMulVec (A *ᵥ v) (star (B *ᵥ v)) = A * proj v * Bᴴ := by
  unfold proj
  rw [star_mulVec, ← vecMulVec_mul, ← mul_vecMulVec]

lemma marg_pair (φ : a × b → ℂ) (X₁ X₂ : Matrix (Fin k → a) (Fin k → a) ℂ) :
    ptraceSitesR (vecMulVec (kronSitesProd X₁ (1 : Matrix (Fin k → b) (Fin k → b) ℂ) *ᵥ vtpow k φ)
      (star (kronSitesProd X₂ (1 : Matrix (Fin k → b) (Fin k → b) ℂ) *ᵥ vtpow k φ))) =
      X₁ * tpow k (ptraceR (proj φ)) * X₂ᴴ := by
  rw [vecMulVec_mulVec_pair, kronSitesProd_conjTranspose, marg_kron, marg_proj_vtpow]

end Pair

lemma tpow_tau (d k : ℕ) [NeZero d] :
    tpow k (tau (Fin d)) = (((d : ℂ) ^ k)⁻¹) • (1 : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) := by
  ext i j
  simp only [tpow, tau, Matrix.of_apply, Matrix.smul_apply, one_apply, smul_eq_mul, Fintype.card_fin]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  congr 1
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨t, ht⟩ : ∃ t, i t ≠ j t := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

section Main

variable {dA : ℕ} [NeZero dA] {R : Type*} [Fintype R] [DecidableEq R] {k : ℕ}

lemma trace_ptraceR {a' b' : Type*} [Fintype a'] [Fintype b'] (N : Matrix (a' × b') (a' × b') ℂ) :
    (ptraceR N).trace = N.trace := by
  simp only [trace, diag, ptraceR, Matrix.of_apply, Fintype.sum_prod_type]

lemma single_site_trace (X : Matrix (Fin dA) (Fin dA) ℂ) (M : Matrix (Fin dA × R) (Fin dA × R) ℂ) :
    ((X ⊗ₖ (1 : Matrix R R ℂ)) * M).trace = (X * ptraceR M).trace := by
  have h := ptraceR_kron X 1 M
  rw [one_kronecker_one, Matrix.mul_one, Matrix.mul_one] at h
  rw [← h, trace_ptraceR]

lemma dot_eq_trace {ι : Type*} [Fintype ι] (Z : Matrix ι ι ℂ) (v : ι → ℂ) :
    star v ⬝ᵥ (Z *ᵥ v) = (Z * proj v).trace := by
  simp only [dotProduct, mulVec, trace, diag, mul_apply, proj, vecMulVec_apply, Pi.star_apply]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  ring

lemma proj_sandwich {ι : Type*} [Fintype ι] (Z : Matrix ι ι ℂ) (v : ι → ℂ) :
    proj v * Z * proj v = (star v ⬝ᵥ (Z *ᵥ v)) • proj v := by
  unfold proj
  rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, ← dotProduct_mulVec]
  ext i j
  simp only [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma W_dot_zero (φ : Fin dA × R → ℂ) (hφ : IsPurifTau φ) (β : Fin dA × Fin dA) (hβ : β ≠ 0) :
    star φ ⬝ᵥ (((W β)ᴴ ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ φ) = 0 := by
  rw [dot_eq_trace, single_site_trace, hφ.2]
  simp only [tau, Fintype.card_fin, mul_smul_comm, mul_one, trace_smul, trace_conjTranspose, trace_W,
    if_neg hβ, star_zero, smul_zero]

lemma F_conjTranspose_eq (α : Fin k → Fin dA × Fin dA) :
    (F α)ᴴ = prodOp (fun t => (W (α t))ᴴ) := by
  unfold F; rw [prodOp_conjTranspose]

/-- Weight of a string. -/
def wt (α : Fin k → Fin dA × Fin dA) : ℕ := (Finset.univ.filter (fun t => α t ≠ 0)).card

lemma weight_vanish (r : ℕ) (φ : Fin dA × R → ℂ) (hφ : IsPurifTau φ)
    (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ) (α : Fin k → Fin dA × Fin dA)
    (hα : 2 * r < wt α) :
    ((F α)ᴴ * ptraceSitesR (almostProj k r φ * ω * almostProj k r φ)).trace = 0 := by
  have hexp : almostProj k r φ * ω * almostProj k r φ =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ r),
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ r), Qp φ S * ω * Qp φ T := by
    rw [almostProj_eq, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro S _
    rw [Finset.mul_sum]
  rw [← trace_kron_mul, F_conjTranspose_eq, kronSitesProd_prodOp, hexp, Finset.mul_sum, trace_sum]
  apply Finset.sum_eq_zero
  intro S hS
  rw [Finset.mul_sum, trace_sum]
  apply Finset.sum_eq_zero
  intro T hT
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hT
  set K := prodOp (fun t => (W (α t))ᴴ ⊗ₖ (1 : Matrix R R ℂ)) with hK
  have hre : K * (Qp φ S * ω * Qp φ T) = (K * Qp φ S * ω) * Qp φ T := by simp only [Matrix.mul_assoc]
  rw [hre, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hzero : Qp φ T * K * Qp φ S = 0 := by
    obtain ⟨t, ht1, ht2⟩ : ∃ t ∈ Finset.univ.filter (fun t => α t ≠ 0), t ∉ S ∪ T := by
      apply Finset.exists_mem_notMem_of_card_lt_card
      calc (S ∪ T).card ≤ S.card + T.card := Finset.card_union_le _ _
        _ ≤ 2 * r := by omega
        _ < _ := hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1
    rw [Finset.mem_union, not_or] at ht2
    rw [hK]
    unfold Qp
    rw [prodOp_mul, prodOp_mul]
    apply prodOp_eq_zero _ t
    simp only [if_neg ht2.1, if_neg ht2.2]
    rw [proj_sandwich, W_dot_zero φ hφ _ ht1, zero_smul]
  rw [hzero, Matrix.zero_mul, trace_zero]

end Main

section Lin

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {k : ℕ}

lemma marg_add (M N : Matrix (Fin k → a × b) (Fin k → a × b) ℂ) :
    ptraceSitesR (M + N) = ptraceSitesR M + ptraceSitesR N := by
  ext i j; simp only [ptraceSitesR_apply, Matrix.add_apply, Finset.sum_add_distrib]

lemma marg_sub (M N : Matrix (Fin k → a × b) (Fin k → a × b) ℂ) :
    ptraceSitesR (M - N) = ptraceSitesR M - ptraceSitesR N := by
  ext i j; simp only [ptraceSitesR_apply, Matrix.sub_apply, Finset.sum_sub_distrib]

lemma marg_smul (c : ℂ) (M : Matrix (Fin k → a × b) (Fin k → a × b) ℂ) :
    ptraceSitesR (c • M) = c • ptraceSitesR M := by
  ext i j; simp only [ptraceSitesR_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

lemma marg_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin k → a × b) (Fin k → a × b) ℂ) :
    ptraceSitesR (∑ i ∈ s, M i) = ∑ i ∈ s, ptraceSitesR (M i) := by
  ext i j; simp only [ptraceSitesR_apply, Matrix.sum_apply]; exact Finset.sum_comm

lemma marg_conjTranspose (M : Matrix (Fin k → a × b) (Fin k → a × b) ℂ) :
    ptraceSitesR Mᴴ = (ptraceSitesR M)ᴴ := by
  ext i j; simp only [ptraceSitesR_apply, conjTranspose_apply, star_sum]

end Lin

lemma vecMulVec_comb {ι : Type*} [Fintype ι] (x y : ι → ℂ) (p q : ℂ) :
    vecMulVec (p • x - q • y) (star (p • x - q • y)) =
      (p * star p) • vecMulVec x (star x) - (p * star q) • vecMulVec x (star y) -
        (q * star p) • vecMulVec y (star x) + (q * star q) • vecMulVec y (star y) := by
  ext i j
  simp only [vecMulVec_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.sub_apply, Pi.smul_apply, Pi.star_apply, star_sub, star_mul']
  ring

section Zvec

variable {dA : ℕ} [NeZero dA] {R : Type*} [Fintype R] [DecidableEq R] {k : ℕ}

def supp (α : Fin k → Fin dA × Fin dA) : Finset (Fin k) := Finset.univ.filter (fun t => α t ≠ 0)

lemma wt_eq (α : Fin k → Fin dA × Fin dA) : wt α = (supp α).card := rfl

noncomputable def S₁ (r : ℕ) (α : Fin k → Fin dA × Fin dA) : Finset (Fin k) :=
  Classical.choose (Finset.exists_subset_card_eq (min_le_right r (supp α).card))

lemma S₁_sub (r : ℕ) (α : Fin k → Fin dA × Fin dA) : S₁ r α ⊆ supp α :=
  (Classical.choose_spec (Finset.exists_subset_card_eq (min_le_right r (supp α).card))).1

lemma S₁_card (r : ℕ) (α : Fin k → Fin dA × Fin dA) : (S₁ r α).card = min r (supp α).card :=
  (Classical.choose_spec (Finset.exists_subset_card_eq (min_le_right r (supp α).card))).2

noncomputable def Xs (r : ℕ) (α : Fin k → Fin dA × Fin dA) : Matrix (Fin k → Fin dA) (Fin k → Fin dA) ℂ :=
  prodOp (fun t => if t ∈ S₁ r α then W (α t) else 1)

noncomputable def Ys (r : ℕ) (α : Fin k → Fin dA × Fin dA) : Matrix (Fin k → Fin dA) (Fin k → Fin dA) ℂ :=
  prodOp (fun t => if t ∈ S₁ r α then 1 else W (α t))

lemma Xs_mul_Ys (r : ℕ) (α : Fin k → Fin dA × Fin dA) : Xs r α * Ys r α = F α := by
  unfold Xs Ys F
  rw [prodOp_mul]
  congr 1; funext t
  split_ifs <;> simp

lemma Xs_unitary (r : ℕ) (α : Fin k → Fin dA × Fin dA) : Xs r α * (Xs r α)ᴴ = 1 := by
  unfold Xs
  rw [prodOp_conjTranspose, prodOp_mul]
  have : (fun t => (if t ∈ S₁ r α then W (α t) else 1) * (if t ∈ S₁ r α then W (α t) else 1)ᴴ) =
      fun _ => (1 : Matrix (Fin dA) (Fin dA) ℂ) := by
    funext t; split_ifs
    · exact W_mul_conjTranspose _
    · simp
  rw [this, prodOp_one]

lemma Ys_unitary (r : ℕ) (α : Fin k → Fin dA × Fin dA) : (Ys r α)ᴴ * Ys r α = 1 := by
  unfold Ys
  rw [prodOp_conjTranspose, prodOp_mul]
  have : (fun t => (if t ∈ S₁ r α then 1 else W (α t))ᴴ * (if t ∈ S₁ r α then 1 else W (α t))) =
      fun _ => (1 : Matrix (Fin dA) (Fin dA) ℂ) := by
    funext t; split_ifs
    · simp
    · exact W_conjTranspose_mul _
  rw [this, prodOp_one]

lemma P_xv (r : ℕ) (φ : Fin dA × R → ℂ) (hφ : IsUnitVec φ) (α : Fin k → Fin dA × Fin dA) :
    almostProj k r φ *ᵥ (kronSitesProd (Xs r α) (1 : Matrix (Fin k → R) (Fin k → R) ℂ) *ᵥ vtpow k φ) =
      kronSitesProd (Xs r α) (1 : Matrix (Fin k → R) (Fin k → R) ℂ) *ᵥ vtpow k φ := by
  unfold Xs
  rw [kronSitesProd_prodOp, vtpow_eq_prodVec, prodOp_mulVec]
  apply almostProj_prodVec r φ hφ _ (S₁ r α)
  · rw [S₁_card]; exact min_le_left _ _
  · intro t ht
    simp only [if_neg ht, one_kronecker_one, one_mulVec]

lemma P_yv (r : ℕ) (φ : Fin dA × R → ℂ) (hφ : IsUnitVec φ) (α : Fin k → Fin dA × Fin dA)
    (hα : wt α ≤ 2 * r) :
    almostProj k r φ *ᵥ (kronSitesProd (Ys r α)ᴴ (1 : Matrix (Fin k → R) (Fin k → R) ℂ) *ᵥ vtpow k φ) =
      kronSitesProd (Ys r α)ᴴ (1 : Matrix (Fin k → R) (Fin k → R) ℂ) *ᵥ vtpow k φ := by
  unfold Ys
  rw [prodOp_conjTranspose, kronSitesProd_prodOp, vtpow_eq_prodVec, prodOp_mulVec]
  apply almostProj_prodVec r φ hφ _ (supp α \ S₁ r α)
  · rw [Finset.card_sdiff_of_subset (S₁_sub r α), S₁_card]
    rw [wt_eq] at hα
    omega
  · intro t ht
    rw [Finset.mem_sdiff, not_and, not_not] at ht
    by_cases h1 : t ∈ S₁ r α
    · simp only [if_pos h1, conjTranspose_one, one_kronecker_one, one_mulVec]
    · have h2 : t ∉ supp α := fun h => h1 (ht h)
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h2
      have : W (α t) = 1 := by rw [h2]; exact W_zero
      simp only [if_neg h1, this, conjTranspose_one, one_kronecker_one, one_mulVec]

end Zvec

section Zmarg

variable {dA : ℕ} [NeZero dA] {R : Type*} [Fintype R] [DecidableEq R] {k : ℕ}

noncomputable def xv (r : ℕ) (φ : Fin dA × R → ℂ) (α : Fin k → Fin dA × Fin dA) : (Fin k → Fin dA × R) → ℂ :=
  kronSitesProd (Xs r α) (1 : Matrix (Fin k → R) (Fin k → R) ℂ) *ᵥ vtpow k φ

noncomputable def yv (r : ℕ) (φ : Fin dA × R → ℂ) (α : Fin k → Fin dA × Fin dA) : (Fin k → Fin dA × R) → ℂ :=
  kronSitesProd (Ys r α)ᴴ (1 : Matrix (Fin k → R) (Fin k → R) ℂ) *ᵥ vtpow k φ

noncomputable def zv (r : ℕ) (φ : Fin dA × R → ℂ) (α : Fin k → Fin dA × Fin dA) (h : ℂ) :
    (Fin k → Fin dA × R) → ℂ :=
  if h = 0 then 0 else
    ((Real.sqrt (‖h‖ / 2) : ℝ) : ℂ) • xv r φ α - (star h / (2 * ((Real.sqrt (‖h‖ / 2) : ℝ) : ℂ))) • yv r φ α

lemma marg_zv (r : ℕ) (φ : Fin dA × R → ℂ) (hφ : IsPurifTau φ) (α : Fin k → Fin dA × Fin dA) (h : ℂ) :
    ptraceSitesR (vecMulVec (zv r φ α h) (star (zv r φ α h))) =
      ((‖h‖ : ℝ) : ℂ) • tpow k (tau (Fin dA)) -
        ((((dA : ℂ) ^ k)⁻¹) / 2) • (h • F α + star h • (F α)ᴴ) := by
  have htau : tpow k (ptraceR (proj φ)) = (((dA : ℂ) ^ k)⁻¹) • (1 : Matrix (Fin k → Fin dA) (Fin k → Fin dA) ℂ) := by
    rw [hφ.2, tpow_tau]
  unfold zv
  split_ifs with h0
  · subst h0
    ext i j
    simp [ptraceSitesR_apply, vecMulVec_apply]
  · set s : ℝ := Real.sqrt (‖h‖ / 2) with hs
    have hspos : 0 < s := Real.sqrt_pos.mpr (by have := norm_pos_iff.mpr h0; linarith)
    have hs2 : s ^ 2 = ‖h‖ / 2 := Real.sq_sqrt (by positivity)
    have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
    rw [vecMulVec_comb, marg_add, marg_sub, marg_sub, marg_smul, marg_smul, marg_smul, marg_smul]
    unfold xv yv
    rw [marg_pair, marg_pair, marg_pair, marg_pair, htau]
    simp only [conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [Xs_unitary, ← Matrix.conjTranspose_mul, Xs_mul_Ys, Ys_unitary, tpow_tau]
    have hc1 : (s : ℂ) * star (s : ℂ) = ((‖h‖ : ℝ) : ℂ) / 2 := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, hs2]; push_cast; ring
    have hsS : star (s : ℂ) = (s : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    have h2S : star (2 : ℂ) = 2 := by simp
    have hc2 : (s : ℂ) * star (star h / (2 * (s : ℂ))) = h / 2 := by
      rw [star_div₀, star_star, star_mul', hsS, h2S]
      field_simp
    have hc3 : (star h / (2 * (s : ℂ))) * star (s : ℂ) = star h / 2 := by
      rw [hsS]
      field_simp
    have hc4 : (star h / (2 * (s : ℂ))) * star (star h / (2 * (s : ℂ))) = ((‖h‖ : ℝ) : ℂ) / 2 := by
      rw [star_div₀, star_star, star_mul', hsS, h2S]
      have hhn : star h * h = ((‖h‖ : ℝ) : ℂ) ^ 2 := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; ring
      have hs2C : (s : ℂ) ^ 2 = ((‖h‖ : ℝ) : ℂ) / 2 := by
        rw [← Complex.ofReal_pow, hs2]; push_cast; ring
      have hnz : ((‖h‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr h0).ne'
      field_simp
      rw [hhn, hs2C]
      field_simp
    rw [hc1, hc2, hc3, hc4]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

end Zmarg

section Assembly

variable {dA : ℕ} [NeZero dA] {R : Type*} [Fintype R] [DecidableEq R] {k : ℕ}

lemma P_zv (r : ℕ) (φ : Fin dA × R → ℂ) (hφ : IsUnitVec φ) (α : Fin k → Fin dA × Fin dA)
    (hα : wt α ≤ 2 * r) (h : ℂ) :
    almostProj k r φ *ᵥ zv r φ α h = zv r φ α h := by
  unfold zv
  split_ifs
  · simp
  · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    unfold xv yv
    rw [P_xv r φ hφ α, P_yv r φ hφ α hα]

/-- The deviation `D = Tr_{BE}(PωP) - τ^{⊗k}`. -/
noncomputable def Dev (r : ℕ) (φ : Fin dA × R → ℂ) (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ) :
    Matrix (Fin k → Fin dA) (Fin k → Fin dA) ℂ :=
  ptraceSitesR (almostProj k r φ * ω * almostProj k r φ) - tpow k (tau (Fin dA))

noncomputable def hc (r : ℕ) (φ : Fin dA × R → ℂ) (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ)
    (α : Fin k → Fin dA × Fin dA) : ℂ :=
  ((dA : ℂ) ^ k)⁻¹ * ((F α)ᴴ * Dev r φ ω).trace

lemma trace_F (α : Fin k → Fin dA × Fin dA) (hα : α ≠ 0) : (F α).trace = 0 := by
  unfold F
  rw [trace_prodOp]
  obtain ⟨t, ht⟩ : ∃ t, α t ≠ 0 := by
    by_contra hc; push Not at hc; exact hα (funext hc)
  exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [trace_W, if_neg ht])

lemma hc_vanish (r : ℕ) (φ : Fin dA × R → ℂ) (hφ : IsPurifTau φ)
    (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ) (α : Fin k → Fin dA × Fin dA)
    (hα : 2 * r < wt α) : hc r φ ω α = 0 := by
  unfold hc Dev
  rw [Matrix.mul_sub, trace_sub, weight_vanish r φ hφ ω α hα, tpow_tau, Matrix.mul_smul, Matrix.mul_one,
    trace_smul, trace_conjTranspose]
  have hne : α ≠ 0 := by
    intro h; subst h
    simp [wt] at hα
  rw [trace_F α hne, star_zero, smul_zero, sub_zero, mul_zero]

/-- The set of strings of weight at most `2r`. -/
def Tset (r : ℕ) : Finset (Fin k → Fin dA × Fin dA) := Finset.univ.filter (fun α => wt α ≤ 2 * r)

lemma Dev_expand (r : ℕ) (φ : Fin dA × R → ℂ) (hφ : IsPurifTau φ)
    (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ) :
    Dev r φ ω = ∑ α ∈ Tset r, hc r φ ω α • F α := by
  conv_lhs => rw [F_expand (Dev r φ ω)]
  rw [← Finset.sum_subset (Finset.subset_univ (Tset r))]
  · rfl
  · intro α _ hα
    simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hα
    have := hc_vanish r φ hφ ω α hα
    unfold hc at this
    rw [this, zero_smul]

lemma Dev_herm (r : ℕ) (φ : Fin dA × R → ℂ) (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ)
    (hω : ωᴴ = ω) : (Dev r φ ω)ᴴ = Dev r φ ω := by
  unfold Dev
  rw [conjTranspose_sub, ← marg_conjTranspose, conjTranspose_mul, conjTranspose_mul, almostProj_herm, hω,
    Matrix.mul_assoc]
  congr 1
  rw [tpow_tau, conjTranspose_smul, conjTranspose_one, star_inv₀, star_pow, star_natCast]

end Assembly

section Assembly2

variable {dA : ℕ} [NeZero dA] {R : Type*} [Fintype R] [DecidableEq R] {k : ℕ}

noncomputable def Δ₀ (r : ℕ) (φ : Fin dA × R → ℂ) (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ) :
    Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ :=
  ∑ α ∈ Tset r, ((dA : ℂ) ^ k) • vecMulVec (zv r φ α (hc r φ ω α)) (star (zv r φ α (hc r φ ω α)))

noncomputable def lam (r : ℕ) (φ : Fin dA × R → ℂ) (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ) : ℝ :=
  (dA : ℝ) ^ k * ∑ α ∈ (Tset r : Finset (Fin k → Fin dA × Fin dA)), ‖hc r φ ω α‖

lemma marg_Δ₀ (r : ℕ) (φ : Fin dA × R → ℂ) (hφ : IsPurifTau φ)
    (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ) (hω : ωᴴ = ω) :
    ptraceSitesR (Δ₀ r φ ω) = ((lam r φ ω : ℝ) : ℂ) • tpow k (tau (Fin dA)) - Dev r φ ω := by
  unfold Δ₀ lam
  rw [marg_sum]
  simp_rw [marg_smul, marg_zv r φ hφ]
  have hD := Dev_expand r φ hφ ω
  have hDh := Dev_herm r φ ω hω
  have hd : ((dA : ℂ) ^ k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne dA))
  have h1 : ∑ α ∈ (Tset r : Finset (Fin k → Fin dA × Fin dA)), star (hc r φ ω α) • (F α)ᴴ = Dev r φ ω := by
    conv_rhs => rw [← hDh, hD]
    rw [conjTranspose_sum]
    simp_rw [conjTranspose_smul]
  simp only [smul_sub, smul_add, smul_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.sum_smul]
  have e2 : ∀ α : Fin k → Fin dA × Fin dA, ((dA : ℂ) ^ k * (((dA : ℂ) ^ k)⁻¹ / 2 * hc r φ ω α)) • F α =
      (1 / 2 : ℂ) • (hc r φ ω α • F α) := by
    intro α; rw [smul_smul]; congr 1; field_simp
  have e3 : ∀ α : Fin k → Fin dA × Fin dA, ((dA : ℂ) ^ k * (((dA : ℂ) ^ k)⁻¹ / 2 * star (hc r φ ω α))) • (F α)ᴴ =
      (1 / 2 : ℂ) • (star (hc r φ ω α) • (F α)ᴴ) := by
    intro α; rw [smul_smul]; congr 1; field_simp
  simp_rw [e2, e3]
  rw [← Finset.smul_sum, ← Finset.smul_sum, h1, ← hD]
  push_cast
  rw [Finset.mul_sum]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  rw [Finset.sum_mul]
  have : ∀ x ∈ (Tset r : Finset (Fin k → Fin dA × Fin dA)),
      (dA : ℂ) ^ k * ((‖hc r φ ω x‖ : ℝ) : ℂ) * tpow k (tau (Fin dA)) i j =
      (dA : ℂ) ^ k * tpow k (tau (Fin dA)) i j * ((‖hc r φ ω x‖ : ℝ) : ℂ) := fun x _ => by ring
  rw [Finset.sum_congr rfl this]
  ring

lemma permMat_mul' (σ π : Equiv.Perm (Fin k)) :
    (permMat (σ * π) : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ) = permMat σ * permMat π := by
  ext i j
  simp only [permMat, Matrix.of_apply, mul_apply]
  rw [Finset.sum_eq_single (j ∘ π.symm)]
  · rw [if_pos rfl, mul_one]
    have : j ∘ ⇑(σ * π).symm = (j ∘ ⇑π.symm) ∘ ⇑σ.symm := by
      funext t; simp only [Function.comp, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
    rw [this]
  · intro l _ hl
    rw [if_neg (fun h => hl h), mul_zero]
  · simp

end Assembly2

section Assembly3

variable {dA : ℕ} [NeZero dA] {R : Type*} [Fintype R] [DecidableEq R] {k : ℕ}

noncomputable def Δs (r : ℕ) (φ : Fin dA × R → ℂ) (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ) :
    Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ :=
  ((k.factorial : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin k), permMat π * Δ₀ r φ ω * (permMat π)ᴴ

lemma P_comm_perm (r : ℕ) (φ : Fin dA × R → ℂ) (π : Equiv.Perm (Fin k)) :
    almostProj k r φ * permMat π = permMat π * almostProj k r φ := by
  have h := almostProj_perm r φ π
  calc almostProj k r φ * permMat π = (permMat π * almostProj k r φ * (permMat π)ᴴ) * permMat π := by rw [h]
    _ = permMat π * almostProj k r φ * ((permMat π)ᴴ * permMat π) := by simp only [Matrix.mul_assoc]
    _ = permMat π * almostProj k r φ := by rw [permMat_conjTranspose_mul, Matrix.mul_one]

lemma PωP_perm (r : ℕ) (φ : Fin dA × R → ℂ) (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ)
    (hperm : IsPermInvariant ω) (π : Equiv.Perm (Fin k)) :
    permMat π * (almostProj k r φ * ω * almostProj k r φ) * (permMat π)ᴴ =
      almostProj k r φ * ω * almostProj k r φ := by
  have e : permMat π * (almostProj k r φ * ω * almostProj k r φ) * (permMat π)ᴴ =
      (permMat π * almostProj k r φ * (permMat π)ᴴ) * (permMat π * ω * (permMat π)ᴴ) *
        (permMat π * almostProj k r φ * (permMat π)ᴴ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (permMat π)ᴴ (permMat π), permMat_conjTranspose_mul, Matrix.one_mul,
      ← Matrix.mul_assoc (permMat π)ᴴ (permMat π), permMat_conjTranspose_mul, Matrix.one_mul]
  rw [e, almostProj_perm, hperm π]

lemma Dev_perm (r : ℕ) (φ : Fin dA × R → ℂ) (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ)
    (hperm : IsPermInvariant ω) (π : Equiv.Perm (Fin k)) :
    permMat π * Dev r φ ω * (permMat π)ᴴ = Dev r φ ω := by
  unfold Dev
  rw [Matrix.mul_sub, Matrix.sub_mul, ← marg_perm, PωP_perm r φ ω hperm, tpow_perm]

lemma marg_Δs (r : ℕ) (φ : Fin dA × R → ℂ) (hφ : IsPurifTau φ)
    (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ) (hω : ωᴴ = ω) (hperm : IsPermInvariant ω) :
    ptraceSitesR (Δs r φ ω) = ((lam r φ ω : ℝ) : ℂ) • tpow k (tau (Fin dA)) - Dev r φ ω := by
  unfold Δs
  rw [marg_smul, marg_sum]
  have : ∀ π : Equiv.Perm (Fin k), ptraceSitesR (permMat π * Δ₀ r φ ω * (permMat π)ᴴ) =
      ((lam r φ ω : ℝ) : ℂ) • tpow k (tau (Fin dA)) - Dev r φ ω := by
    intro π
    rw [marg_perm, marg_Δ₀ r φ hφ ω hω, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      tpow_perm, Dev_perm r φ ω hperm]
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul]

lemma Δs_perm (r : ℕ) (φ : Fin dA × R → ℂ) (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ)
    (σ : Equiv.Perm (Fin k)) :
    permMat σ * Δs r φ ω * (permMat σ)ᴴ = Δs r φ ω := by
  unfold Δs
  rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  refine congrArg (fun M => ((k.factorial : ℂ)⁻¹) • M) ?_
  apply Fintype.sum_equiv (Equiv.mulLeft σ)
  intro π
  simp only [Equiv.coe_mulLeft]
  rw [permMat_mul', conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma P_Δs (r : ℕ) (φ : Fin dA × R → ℂ) (hφ : IsUnitVec φ)
    (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ) :
    almostProj k r φ * Δs r φ ω = Δs r φ ω := by
  unfold Δs
  rw [Matrix.mul_smul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, P_comm_perm, Matrix.mul_assoc (permMat π)]
  congr 2
  unfold Δ₀
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α hα
  simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hα
  rw [Matrix.mul_smul, Matrix.mul_vecMulVec, P_zv r φ hφ α hα]

lemma Δs_psd (r : ℕ) (φ : Fin dA × R → ℂ) (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ) :
    (Δs r φ ω).PosSemidef := by
  unfold Δs
  apply Matrix.PosSemidef.smul
  · apply Matrix.posSemidef_sum
    intro π _
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    unfold Δ₀
    apply Matrix.posSemidef_sum
    intro α _
    apply Matrix.PosSemidef.smul (Matrix.posSemidef_vecMulVec_self_star _)
    exact_mod_cast (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne dA))) k).le
  · have e : ((k.factorial : ℂ))⁻¹ = ((((k.factorial : ℝ))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [e]
    exact Complex.zero_le_real.mpr (by positivity)

end Assembly3

section Vec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma psd_factor (ω : Matrix ι ι ℂ) (hω : ω.PosSemidef) : ∃ B : Matrix ι ι ℂ, ω = Bᴴ * B := by
  have hA := hω.1
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  refine ⟨diagonal (fun i => ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ)) * star U, ?_⟩
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  conv_lhs => rw [hspec]
  rw [conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose, diagonal_conjTranspose]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal]
  congr 2
  congr 1
  funext i
  simp only [Function.comp, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hω.eigenvalues_nonneg i)]
  rfl

/-- Vectorization `X ↦ X Bᴴ` as a Euclidean vector. -/
noncomputable def vecB (B X : Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 (fun p => (X * Bᴴ) p.1 p.2)

lemma inner_vecB (B X Y : Matrix ι ι ℂ) :
    inner ℂ (vecB B X) (vecB B Y) = (Xᴴ * Y * (Bᴴ * B)).trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [vecB, dotProduct, Pi.star_apply, Fintype.sum_prod_type, WithLp.ofLp_toLp]
  have : (Xᴴ * Y * (Bᴴ * B)).trace = ((X * Bᴴ)ᴴ * (Y * Bᴴ)).trace := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc (Xᴴ * Y), Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [this]
  simp only [trace, diag, mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

end Vec

section LamBound

variable {dA : ℕ} [NeZero dA] {R : Type*} [Fintype R] [DecidableEq R] {k : ℕ}

lemma trace_kron_tau (X : Matrix (Fin k → Fin dA) (Fin k → Fin dA) ℂ)
    (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ) (hmarg : ptraceSitesR ω = tpow k (tau (Fin dA))) :
    (kronSitesProd X (1 : Matrix (Fin k → R) (Fin k → R) ℂ) * ω).trace = ((dA : ℂ) ^ k)⁻¹ * X.trace := by
  rw [trace_kron_mul, hmarg, tpow_tau, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]

lemma orth1 (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ)
    (hmarg : ptraceSitesR ω = tpow k (tau (Fin dA))) (α β : Fin k → Fin dA × Fin dA) :
    ((kronSitesProd (F α) (1 : Matrix (Fin k → R) (Fin k → R) ℂ))ᴴ *
      kronSitesProd (F β) (1 : Matrix (Fin k → R) (Fin k → R) ℂ) * ω).trace = if α = β then 1 else 0 := by
  rw [kronSitesProd_conjTranspose, kronSitesProd_mul, trace_kron_tau _ ω hmarg, F_orth]
  have hd : ((dA : ℂ) ^ k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne dA))
  split_ifs
  · field_simp
  · simp

lemma orth2 (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ)
    (hmarg : ptraceSitesR ω = tpow k (tau (Fin dA))) (α β : Fin k → Fin dA × Fin dA) :
    ((kronSitesProd (F α)ᴴ (1 : Matrix (Fin k → R) (Fin k → R) ℂ))ᴴ *
      kronSitesProd (F β)ᴴ (1 : Matrix (Fin k → R) (Fin k → R) ℂ) * ω).trace = if α = β then 1 else 0 := by
  rw [kronSitesProd_conjTranspose, conjTranspose_conjTranspose, kronSitesProd_mul, trace_kron_tau _ ω hmarg,
    trace_mul_comm, F_orth]
  have hd : ((dA : ℂ) ^ k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne dA))
  by_cases h : α = β
  · subst h; simp only [if_true]; field_simp
  · rw [if_neg (fun h' => h h'.symm), if_neg h, mul_zero]

end LamBound

section LamBound2

variable {dA : ℕ} [NeZero dA] {R : Type*} [Fintype R] [DecidableEq R] {k : ℕ}

lemma sum_le_sqrt {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (δ : ℝ)
    (h : ∑ i ∈ s, f i ^ 2 ≤ δ) : ∑ i ∈ s, f i ≤ Real.sqrt (s.card * δ) := by
  apply Real.le_sqrt_of_sq_le
  calc (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ s.card * δ := by gcongr

lemma lam_le (r : ℕ) (φ : Fin dA × R → ℂ) (hφ : IsPurifTau φ)
    (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ) (hω : IsState ω)
    (hmarg : ptraceSitesR ω = tpow k (tau (Fin dA))) :
    lam r φ ω ≤ 2 * Real.sqrt ((Tset r : Finset (Fin k → Fin dA × Fin dA)).card * deltaMass k r φ ω) +
      (Tset r : Finset (Fin k → Fin dA × Fin dA)).card * deltaMass k r φ ω := by
  obtain ⟨B, hB⟩ := psd_factor ω hω.1
  set P := almostProj k r φ with hP
  set Q : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ := 1 - P with hQ
  have hPP : P * P = P := almostProj_sq r φ hφ.1
  have hPh : Pᴴ = P := almostProj_herm r φ
  have hQQ : Q * Q = Q := by
    rw [hQ, sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]
  have hQh : Qᴴ = Q := by rw [hQ, conjTranspose_sub, conjTranspose_one, hPh]
  set δ := deltaMass k r φ ω with hδ
  set v := vecB B with hv
  set T : Finset (Fin k → Fin dA × Fin dA) := Tset r with hT
  set K : Matrix (Fin k → Fin dA) (Fin k → Fin dA) ℂ → Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ :=
    fun X => kronSitesProd X (1 : Matrix (Fin k → R) (Fin k → R) ℂ) with hK
  have hinner : ∀ X Y, inner ℂ (v X) (v Y) = (Xᴴ * Y * ω).trace := by
    intro X Y; rw [hv, inner_vecB, ← hB]
  have hnormQ : ‖v Q‖ ^ 2 = δ := by
    rw [@norm_sq_eq_re_inner ℂ, hinner, hQh, hQQ]
    rfl
  -- orthonormal families
  have hon1 : Orthonormal ℂ (fun α : Fin k → Fin dA × Fin dA => v (K (F α))) := by
    rw [orthonormal_iff_ite]
    intro α β
    rw [hinner]
    exact orth1 ω hmarg α β
  have hon2 : Orthonormal ℂ (fun α : Fin k → Fin dA × Fin dA => v (K (F α)ᴴ)) := by
    rw [orthonormal_iff_ite]
    intro α β
    rw [hinner]
    exact orth2 ω hmarg α β
  have bessel1 := hon1.sum_inner_products_le (x := v Q) (s := T)
  have bessel2 := hon2.sum_inner_products_le (x := v Q) (s := T)
  -- per-α decomposition
  have hd : (0 : ℝ) < (dA : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne dA))) k
  have key : ∀ α : Fin k → Fin dA × Fin dA, (dA : ℝ) ^ k * ‖hc r φ ω α‖ ≤
      ‖inner ℂ (v (K (F α))) (v Q)‖ + ‖inner ℂ (v (K (F α)ᴴ)) (v Q)‖ + δ := by
    intro α
    have e1 : (dA : ℝ) ^ k * ‖hc r φ ω α‖ = ‖((F α)ᴴ * Dev r φ ω).trace‖ := by
      unfold hc
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
    have e2 : ((F α)ᴴ * Dev r φ ω).trace = (K (F α)ᴴ * (P * ω * P - ω)).trace := by
      unfold Dev
      rw [← hmarg, ← marg_sub, hK]
      simp only
      rw [trace_kron_mul]
    have e3 : P * ω * P - ω = -(Q * ω) - ω * Q + Q * ω * Q := by
      rw [hQ]; noncomm_ring
    have hG : (K (F α)ᴴ)ᴴ * K (F α)ᴴ = 1 := by
      rw [hK]; simp only
      rw [kronSitesProd_conjTranspose, conjTranspose_conjTranspose, kronSitesProd_mul, F_mul_conjTranspose,
        kronSitesProd_one_one]
    have ea : (K (F α)ᴴ * (Q * ω)).trace = inner ℂ (v (K (F α))) (v Q) := by
      rw [hinner, hK]; simp only
      rw [kronSitesProd_conjTranspose, Matrix.mul_assoc]
    have eb : (K (F α)ᴴ * (ω * Q)).trace = inner ℂ (v Q) (v (K (F α)ᴴ)) := by
      rw [hinner, hQh, ← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    have ec : (K (F α)ᴴ * (Q * ω * Q)).trace = inner ℂ (v Q) (v (K (F α)ᴴ * Q)) := by
      rw [hinner, hQh]
      rw [show K (F α)ᴴ * (Q * ω * Q) = (K (F α)ᴴ * Q * ω) * Q by simp only [Matrix.mul_assoc],
        trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have hc_bound : ‖inner ℂ (v Q) (v (K (F α)ᴴ * Q))‖ ≤ δ := by
      have h1 := norm_inner_le_norm (𝕜 := ℂ) (v Q) (v (K (F α)ᴴ * Q))
      have h2 : ‖v (K (F α)ᴴ * Q)‖ ^ 2 = δ := by
        rw [@norm_sq_eq_re_inner ℂ, hinner, conjTranspose_mul,
          show Qᴴ * (K (F α)ᴴ)ᴴ * (K (F α)ᴴ * Q) * ω = Qᴴ * ((K (F α)ᴴ)ᴴ * K (F α)ᴴ) * Q * ω by
            simp only [Matrix.mul_assoc], hG, Matrix.mul_one, hQh, hQQ]
        rfl
      have hδnn : 0 ≤ δ := by rw [← hnormQ]; positivity
      have hn1 : ‖v Q‖ = Real.sqrt δ := by rw [← hnormQ, Real.sqrt_sq (norm_nonneg _)]
      have hn2 : ‖v (K (F α)ᴴ * Q)‖ = Real.sqrt δ := by rw [← h2, Real.sqrt_sq (norm_nonneg _)]
      rw [hn1, hn2, Real.mul_self_sqrt hδnn] at h1
      exact h1
    rw [e1, e2, e3, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, trace_add, trace_sub, trace_neg, ea, eb, ec]
    calc ‖-inner ℂ (v (K (F α))) (v Q) - inner ℂ (v Q) (v (K (F α)ᴴ)) + inner ℂ (v Q) (v (K (F α)ᴴ * Q))‖
        ≤ ‖inner ℂ (v (K (F α))) (v Q)‖ + ‖inner ℂ (v Q) (v (K (F α)ᴴ))‖ +
          ‖inner ℂ (v Q) (v (K (F α)ᴴ * Q))‖ := by
          calc _ ≤ ‖-inner ℂ (v (K (F α))) (v Q) - inner ℂ (v Q) (v (K (F α)ᴴ))‖ +
                ‖inner ℂ (v Q) (v (K (F α)ᴴ * Q))‖ := norm_add_le _ _
            _ ≤ _ := by
              gcongr
              calc _ ≤ ‖-inner ℂ (v (K (F α))) (v Q)‖ + ‖inner ℂ (v Q) (v (K (F α)ᴴ))‖ := norm_sub_le _ _
                _ = _ := by rw [norm_neg]
      _ ≤ _ := by
          rw [norm_inner_symm (v Q) (v (K (F α)ᴴ))]
          gcongr
  -- sum up
  unfold lam
  rw [Finset.mul_sum]
  calc ∑ α ∈ T, (dA : ℝ) ^ k * ‖hc r φ ω α‖
      ≤ ∑ α ∈ T, (‖inner ℂ (v (K (F α))) (v Q)‖ + ‖inner ℂ (v (K (F α)ᴴ)) (v Q)‖ + δ) :=
        Finset.sum_le_sum (fun α _ => key α)
    _ = ∑ α ∈ T, ‖inner ℂ (v (K (F α))) (v Q)‖ + ∑ α ∈ T, ‖inner ℂ (v (K (F α)ᴴ)) (v Q)‖ + T.card * δ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt (T.card * δ) + Real.sqrt (T.card * δ) + T.card * δ := by
        gcongr
        · exact sum_le_sqrt T _ (fun _ => norm_nonneg _) δ (by rw [← hnormQ]; exact bessel1)
        · exact sum_le_sqrt T _ (fun _ => norm_nonneg _) δ (by rw [← hnormQ]; exact bessel2)
    _ = _ := by ring

end LamBound2

section Count

variable {dA : ℕ} [NeZero dA] {k : ℕ}

lemma card_supp_eq (S : Finset (Fin k)) :
    ((Finset.univ : Finset (Fin k → Fin dA × Fin dA)).filter (fun α => supp α = S)).card =
      (dA ^ 2 - 1) ^ S.card := by
  have hβ : Fintype.card {b : Fin dA × Fin dA // b ≠ 0} = dA ^ 2 - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_unique]; ring_nf
  rw [← hβ, ← Fintype.card_coe S, ← Fintype.card_fun]
  rw [← Fintype.card_coe]
  apply Fintype.card_congr
  refine
    { toFun := fun α t => ⟨α.1 t.1, ?_⟩
      invFun := fun g => ⟨fun t => if h : t ∈ S then (g ⟨t, h⟩).1 else 0, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hα := α.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
    have : t.1 ∈ supp α.1 := by rw [hα]; exact t.2
    simpa [supp] using this
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext t
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; by_contra ht; exact h (dif_neg ht)
    · intro ht; rw [dif_pos ht]; exact (g ⟨t, ht⟩).2
  · intro α
    apply Subtype.ext
    funext t
    simp only
    split_ifs with h
    · rfl
    · have hα := α.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
      have : t ∉ supp α.1 := by rw [hα]; exact h
      exact (by simpa [supp] using this : α.1 t = 0).symm
  · intro g
    funext t
    apply Subtype.ext
    simp only [dif_pos t.2]

lemma card_Tset (r : ℕ) :
    ((Tset r : Finset (Fin k → Fin dA × Fin dA)).card : ℝ) ≤ (NCoef dA k r : ℝ) := by
  have h1 : (Tset r : Finset (Fin k → Fin dA × Fin dA)).card =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ 2 * r),
        ((Finset.univ : Finset (Fin k → Fin dA × Fin dA)).filter (fun α => supp α = S)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := supp)]
    · apply Finset.sum_congr rfl
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      congr 1
      ext α
      simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; refine ⟨?_, h⟩; rw [wt_eq, h]; exact hS
    · intro α hα
      simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter, Set.mem_setOf_eq] at hα ⊢
      rw [← wt_eq]; exact hα
  have h2 : ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ 2 * r),
      (dA ^ 2 - 1) ^ S.card = NCoef dA k r := by
    unfold NCoef
    have hset : (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ 2 * r) =
        (Finset.range (min (2 * r) k + 1)).biUnion (fun j => Finset.powersetCard j Finset.univ) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro h
        have := Finset.card_le_univ S
        rw [Fintype.card_fin] at this
        exact ⟨S.card, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [hset, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]), Finset.sum_const,
        Finset.card_powersetCard, Finset.card_fin, smul_eq_mul]
    · intro j _ j' _ hjj'
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_powersetCard] at h1 h2
      omega
  rw [h1]
  simp_rw [card_supp_eq]
  rw [h2]

end Count

section Final

variable {dA : ℕ} [NeZero dA] {R : Type*} [Fintype R] [DecidableEq R] {k : ℕ}

lemma trace_tpow_tau : (tpow k (tau (Fin dA))).trace = 1 := by
  rw [tpow_eq_prodOp, trace_prodOp]
  have : (tau (Fin dA)).trace = 1 := by
    simp only [tau, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne dA))
  simp [this]

lemma deltaMass_nonneg (r : ℕ) (φ : Fin dA × R → ℂ) (hφ : IsUnitVec φ)
    (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ) (hω : ω.PosSemidef) :
    0 ≤ deltaMass k r φ ω := by
  unfold deltaMass
  set P := almostProj k r φ
  set Q : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ := 1 - P with hQ
  have hPP : P * P = P := almostProj_sq r φ hφ
  have hQQ : Q * Q = Q := by rw [hQ, sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]
  have hQh : Qᴴ = Q := by rw [hQ, conjTranspose_sub, conjTranspose_one, almostProj_herm]
  have h1 : (Q * ω).trace = (Q * ω * Qᴴ).trace := by
    rw [hQh]; symm
    rw [Matrix.trace_mul_comm (Q * ω) Q, ← Matrix.mul_assoc, hQQ]
  rw [h1]
  have := (hω.mul_mul_conjTranspose_same Q).trace_nonneg
  exact (Complex.nonneg_iff.mp this).1

lemma real_nonneg_C (x : ℝ) (hx : 0 ≤ x) : (0 : ℂ) ≤ ((x : ℝ) : ℂ) := Complex.zero_le_real.mpr hx

theorem construction (r : ℕ) (φ : Fin dA × R → ℂ) (hφ : IsPurifTau φ)
    (ω : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ)
    (hω : IsState ω) (hperm : IsPermInvariant ω) (hmarg : ptraceSitesR ω = tpow k (tau (Fin dA))) :
    ∃ ωhat : Matrix (Fin k → Fin dA × R) (Fin k → Fin dA × R) ℂ,
      IsState ωhat ∧ IsPermInvariant ωhat ∧ almostProj k r φ * ωhat = ωhat ∧
      ptraceSitesR ωhat = tpow k (tau (Fin dA)) ∧
      ((((1 + Real.sqrt (deltaMass k r φ ω * (NCoef dA k r : ℝ))) ^ 2 : ℝ) : ℂ) • ωhat -
        almostProj k r φ * ω * almostProj k r φ).PosSemidef := by
  set P := almostProj k r φ with hP
  set L := lam r φ ω with hL
  have hωh : ωᴴ = ω := hω.1.1
  have hLnn : 0 ≤ L := by
    rw [hL]; unfold lam
    apply mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hL1 : (0 : ℝ) < 1 + L := by linarith
  set c : ℂ := (((1 + L : ℝ)) : ℂ)⁻¹ with hc
  have hcR : c = (((1 + L)⁻¹ : ℝ) : ℂ) := by rw [hc]; push_cast; rfl
  set M := P * ω * P + Δs r φ ω with hM
  have hmargM : ptraceSitesR M = (((1 + L : ℝ)) : ℂ) • tpow k (tau (Fin dA)) := by
    rw [hM, marg_add, marg_Δs r φ hφ ω hωh hperm]
    unfold Dev
    rw [← hP, ← hL]
    push_cast
    rw [add_smul, one_smul]
    abel
  refine ⟨c • M, ?_, ?_, ?_, ?_, ?_⟩
  · -- state
    have hMpsd : M.PosSemidef := by
      apply Matrix.PosSemidef.add
      · have := hω.1.mul_mul_conjTranspose_same P
        rwa [almostProj_herm] at this
      · exact Δs_psd r φ ω
    refine ⟨hMpsd.smul (by rw [hcR]; exact real_nonneg_C _ (inv_nonneg.mpr hL1.le)), ?_⟩
    rw [trace_smul, ← trace_ptraceSitesR, hmargM]
    rw [trace_smul, trace_tpow_tau, smul_eq_mul, smul_eq_mul, mul_one, hc]
    exact inv_mul_cancel₀ (by exact_mod_cast hL1.ne')
  · -- perm invariance
    intro π
    rw [Matrix.mul_smul, Matrix.smul_mul, hM, Matrix.mul_add, Matrix.add_mul, PωP_perm r φ ω hperm,
      Δs_perm]
  · -- support
    rw [Matrix.mul_smul, hM, Matrix.mul_add, P_Δs r φ hφ.1 ω]
    congr 2
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, almostProj_sq r φ hφ.1]
  · -- marginal
    rw [marg_smul, hmargM]
    rw [smul_smul, hc, inv_mul_cancel₀ (by exact_mod_cast hL1.ne'), one_smul]
  · -- domination
    set δ := deltaMass k r φ ω with hδ
    have hδnn : 0 ≤ δ := deltaMass_nonneg r φ hφ.1 ω hω.1
    set N := (NCoef dA k r : ℝ) with hN
    have hlam := lam_le r φ hφ ω hω hmarg
    have hT := card_Tset (dA := dA) (k := k) r
    have hLb : 1 + L ≤ (1 + Real.sqrt (δ * N)) ^ 2 := by
      have h1 : Real.sqrt ((Tset r : Finset (Fin k → Fin dA × Fin dA)).card * δ) ≤ Real.sqrt (δ * N) := by
        apply Real.sqrt_le_sqrt
        rw [mul_comm δ]
        exact mul_le_mul_of_nonneg_right hT hδnn
      have h2 : ((Tset r : Finset (Fin k → Fin dA × Fin dA)).card : ℝ) * δ ≤ δ * N := by
        rw [mul_comm δ]; exact mul_le_mul_of_nonneg_right hT hδnn
      have h3 : Real.sqrt (δ * N) ^ 2 = δ * N := Real.sq_sqrt (mul_nonneg hδnn (Nat.cast_nonneg _))
      nlinarith
    set C : ℝ := (1 + Real.sqrt (δ * N)) ^ 2 with hC
    have hdecomp : ((C : ℝ) : ℂ) • (c • M) - P * ω * P =
        (((C / (1 + L) - 1 : ℝ)) : ℂ) • (P * ω * P) + (((C / (1 + L) : ℝ)) : ℂ) • Δs r φ ω := by
      rw [hM, smul_smul, smul_add, hcR]
      push_cast
      rw [sub_smul, one_smul, div_eq_mul_inv]
      abel
    rw [hdecomp]
    apply Matrix.PosSemidef.add
    · apply Matrix.PosSemidef.smul
      · have := hω.1.mul_mul_conjTranspose_same P
        rwa [almostProj_herm] at this
      · apply real_nonneg_C
        rw [sub_nonneg, le_div_iff₀ hL1, one_mul]
        exact hLb
    · exact (Δs_psd r φ ω).smul (real_nonneg_C _ (div_nonneg (by positivity) hL1.le))

end Final

section AlmostSet

variable {β : Type*} [Fintype β] [DecidableEq β] {k : ℕ}

lemma siteSplit_fst (m : ℕ) (hm : m ≤ k) (q : Fin k → β) :
    (siteSplit β m k hm q).1 = fun s => q ((finCongr (by omega : k = m + (k - m))).symm (finSumFinEquiv (Sum.inl s))) := rfl

lemma siteSplit_snd (m : ℕ) (hm : m ≤ k) (q : Fin k → β) :
    (siteSplit β m k hm q).2 = fun s => q ((finCongr (by omega : k = m + (k - m))).symm (finSumFinEquiv (Sum.inr s))) := rfl

lemma permMat_mulVec_apply (π : Equiv.Perm (Fin k)) (f : (Fin k → β) → ℂ) (i : Fin k → β) :
    (permMat π *ᵥ f) i = f (i ∘ π) := by
  simp only [mulVec, dotProduct, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (i ∘ π)]
  · rw [if_pos (by ext t; simp)]
  · intro j _ hj
    rw [if_neg]
    intro h; apply hj; rw [h]; ext t; simp
  · simp

lemma prodVec_mem_almostSet (r : ℕ) (hrk : r ≤ k) (φ : β → ℂ) (S : Finset (Fin k)) (hS : S.card ≤ r)
    (u : Fin k → β → ℂ) (hu : ∀ t, t ∉ S → u t = φ) :
    (fun p : Fin k → β × Fin 1 => prodVec u (fun t => (p t).1)) ∈ almostSet k r (fun x : β × Fin 1 => φ x.1) := by
  -- enlarge S to size r
  obtain ⟨S', hSS', hS'card⟩ := Finset.exists_superset_card_eq hS (by rw [Fintype.card_fin]; exact hrk)
  have hu' : ∀ t, t ∉ S' → u t = φ := fun t ht => hu t (fun h => ht (hSS' h))
  set m := k - r with hm
  have hmk : m ≤ k := Nat.sub_le k r
  have hk : k = m + (k - m) := by omega
  set ε : Fin k ≃ Fin m ⊕ Fin (k - m) := (finCongr hk).trans finSumFinEquiv.symm with hε
  have hc1 : Fintype.card {t : Fin k // t ∉ S'} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS'card]
  have hc2 : Fintype.card {t : Fin k // ¬ t ∉ S'} = k - m := by
    simp only [not_not]
    rw [Fintype.card_coe, hS'card]; omega
  set e₁ : {t : Fin k // t ∉ S'} ≃ Fin m := Fintype.equivFinOfCardEq hc1
  set e₂ : {t : Fin k // ¬ t ∉ S'} ≃ Fin (k - m) := Fintype.equivFinOfCardEq hc2
  set π : Equiv.Perm (Fin k) := ε.trans ((Equiv.sumCongr e₁ e₂).symm.trans (Equiv.sumCompl (fun t => t ∉ S'))) with hπ
  have hπ1 : ∀ s : Fin m, π (ε.symm (Sum.inl s)) ∉ S' := by
    intro s
    simp only [hπ, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact (e₁.symm s).2
  refine ⟨π, fun y => ∏ s' : Fin (k - m), u (π (ε.symm (Sum.inr s'))) (y s').1, ?_⟩
  funext p
  rw [permMat_mulVec_apply]
  simp only [phiTensorOmega, vkronSites, vtpow, siteSplit_fst, siteSplit_snd, prodVec]
  rw [← Equiv.prod_comp π]
  rw [← Equiv.prod_comp ε.symm, Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro s _
    rw [hu' _ (hπ1 s)]
    rfl

end AlmostSet

section RangeP

variable {β : Type*} [Fintype β] [DecidableEq β] {k : ℕ}

lemma prodVec_smul (c : Fin k → ℂ) (v : Fin k → β → ℂ) :
    prodVec (fun t => c t • v t) = (∏ t, c t) • prodVec v := by
  funext i
  simp only [prodVec, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma single_eq_prodVec (i : Fin k → β) :
    (Pi.single i 1 : (Fin k → β) → ℂ) = prodVec (fun t => (Pi.single (i t) 1 : β → ℂ)) := by
  funext j
  simp only [prodVec, Pi.single_apply]
  by_cases h : j = i
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨t, ht⟩ : ∃ t, j t ≠ i t := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact (Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)).symm

lemma proj_mulVec_single (φ : β → ℂ) (a : β) :
    proj φ *ᵥ (Pi.single a 1 : β → ℂ) = star (φ a) • φ := by
  funext x
  simp only [proj, mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul]
  ring

lemma range_P_subset (r : ℕ) (hrk : r ≤ k) (φ : β → ℂ) (u : (Fin k → β) → ℂ)
    (hu : almostProj k r φ *ᵥ u = u) :
    (fun p : Fin k → β × Fin 1 => u (fun t => (p t).1)) ∈
      Submodule.span ℂ (almostSet k r (fun x : β × Fin 1 => φ x.1)) := by
  set Tr : ((Fin k → β) → ℂ) → ((Fin k → β × Fin 1) → ℂ) := fun u p => u (fun t => (p t).1) with hTr
  have hTr_add : ∀ u v, Tr (u + v) = Tr u + Tr v := fun u v => rfl
  have hTr_smul : ∀ (c : ℂ) u, Tr (c • u) = c • Tr u := fun c u => rfl
  have hTr_sum : ∀ (s : Finset (Finset (Fin k))) (f : Finset (Fin k) → (Fin k → β) → ℂ),
      Tr (∑ i ∈ s, f i) = ∑ i ∈ s, Tr (f i) := by
    intro s f
    funext p
    simp only [hTr, Finset.sum_apply]
  have hTr_sum' : ∀ (s : Finset (Fin k → β)) (f : (Fin k → β) → (Fin k → β) → ℂ),
      Tr (∑ i ∈ s, f i) = ∑ i ∈ s, Tr (f i) := by
    intro s f
    funext p
    simp only [hTr, Finset.sum_apply]
  -- each column of each Q_S lies in the span
  have hcol : ∀ S : Finset (Fin k), S.card ≤ r → ∀ i : Fin k → β,
      Tr (Qp φ S *ᵥ Pi.single i 1) ∈ Submodule.span ℂ (almostSet k r (fun x : β × Fin 1 => φ x.1)) := by
    intro S hS i
    unfold Qp
    rw [single_eq_prodVec, prodOp_mulVec]
    have e : (fun t => (if t ∈ S then 1 - proj φ else proj φ) *ᵥ (Pi.single (i t) 1 : β → ℂ)) =
        fun t => (if t ∈ S then (1 : ℂ) else star (φ (i t))) •
          (if t ∈ S then (1 - proj φ) *ᵥ (Pi.single (i t) 1 : β → ℂ) else φ) := by
      funext t
      split_ifs
      · rw [one_smul]
      · rw [proj_mulVec_single]
    rw [e, prodVec_smul, hTr_smul]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact prodVec_mem_almostSet r hrk φ S hS _ (fun t ht => if_neg ht)
  have hdecomp : u = ∑ i : Fin k → β, u i • (Pi.single i 1 : (Fin k → β) → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have : Tr u = Tr (almostProj k r φ *ᵥ u) := by rw [hu]
  show Tr u ∈ _
  rw [this, almostProj_eq, Matrix.sum_mulVec, hTr_sum]
  apply Submodule.sum_mem
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  rw [hdecomp, Matrix.mulVec_sum, hTr_sum']
  apply Submodule.sum_mem
  intro i _
  rw [Matrix.mulVec_smul, hTr_smul]
  exact Submodule.smul_mem _ _ (hcol S hS i)

end RangeP

section AlmostIID

variable {β : Type*} [Fintype β] [DecidableEq β] {k : ℕ}

theorem isAlmostIID_of (r : ℕ) (hrk : r ≤ k) (φ : β → ℂ) (hφ : IsUnitVec φ)
    (ωh : Matrix (Fin k → β) (Fin k → β) ℂ) (hst : IsState ωh) (hperm : IsPermInvariant ωh)
    (hsupp : almostProj k r φ * ωh = ωh) : IsAlmostIID k r (proj φ) ωh := by
  set E : (Fin k → β × Fin 1) ≃ (Fin k → β) := Equiv.arrowCongr (Equiv.refl _) (Equiv.prodUnique β (Fin 1)) with hE
  have hEapp : ∀ p, E p = fun t => (p t).1 := fun p => rfl
  set ρext : Matrix (Fin k → β × Fin 1) (Fin k → β × Fin 1) ℂ :=
    Matrix.of fun p q => ωh (fun t => (p t).1) (fun t => (q t).1) with hρ
  refine ⟨1, fun x => φ x.1, ρext, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- unit vector
    unfold IsUnitVec at hφ ⊢
    rw [Fintype.sum_prod_type]
    simpa using hφ
  · -- purification
    ext i j
    simp [ptraceR, proj, vecMulVec_apply]
  · -- state
    refine ⟨?_, ?_⟩
    · have := hst.1.submatrix (fun p : Fin k → β × Fin 1 => fun t => (p t).1)
      exact this
    · rw [← hst.2]
      simp only [trace, diag, hρ, Matrix.of_apply]
      exact Equiv.sum_comp E (fun q => ωh q q)
  · -- marginal
    ext i j
    rw [ptraceSitesR_apply]
    simp only [hρ, Matrix.of_apply, regroup_symm_apply]
    rw [Fintype.sum_unique]
  · -- permutation invariance
    intro π
    ext p q
    rw [permMat_conj_apply]
    simp only [hρ, Matrix.of_apply]
    have := congrFun (congrFun (hperm π) (fun t => (p t).1)) (fun t => (q t).1)
    rw [permMat_conj_apply] at this
    exact this
  · -- support
    intro v hv
    obtain ⟨w, rfl⟩ := hv
    set w' : (Fin k → β) → ℂ := fun q => w (E.symm q)
    have hv' : Matrix.toLin' ρext w = fun p : Fin k → β × Fin 1 => (ωh *ᵥ w') (fun t => (p t).1) := by
      funext p
      rw [Matrix.toLin'_apply]
      simp only [mulVec, dotProduct, hρ, Matrix.of_apply]
      rw [← Equiv.sum_comp E.symm]
      apply Finset.sum_congr rfl
      intro q _
      congr 2
    rw [hv']
    apply range_P_subset r hrk φ
    rw [Matrix.mulVec_mulVec, hsupp]

end AlmostIID

end P2Aux

theorem solution (dA dB k r : ℕ) (hdA : 1 ≤ dA) (hdB : 1 ≤ dB) (hrk : r ≤ k)
    (φ : Fin dA × (Fin dB × (Fin dA × Fin dB)) → ℂ) (hφ : IsPurifTau φ)
    (ω : Matrix (Fin k → Fin dA × (Fin dB × (Fin dA × Fin dB)))
      (Fin k → Fin dA × (Fin dB × (Fin dA × Fin dB))) ℂ)
    (hω : IsState ω) (hperm : IsPermInvariant ω) (hmarg : ptraceSitesR ω = tpow k (tau (Fin dA))) :
    ∃ ωhat : Matrix (Fin k → Fin dA × (Fin dB × (Fin dA × Fin dB)))
        (Fin k → Fin dA × (Fin dB × (Fin dA × Fin dB))) ℂ,
      IsAlmostIID k r (proj φ) ωhat ∧ ptraceSitesR ωhat = tpow k (tau (Fin dA)) ∧
      ((((1 + Real.sqrt (deltaMass k r φ ω * (NCoef dA k r : ℝ))) ^ 2 : ℝ) : ℂ) • ωhat -
        almostProj k r φ * ω * almostProj k r φ).PosSemidef := by
  haveI : NeZero dA := ⟨by omega⟩
  obtain ⟨ωhat, hst, hpi, hsupp, hmargh, hdom⟩ := P2Aux.construction r φ hφ ω hω hperm hmarg
  exact ⟨ωhat, P2Aux.isAlmostIID_of r hrk φ hφ.1 ωhat hst hpi hsupp, hmargh, hdom⟩
