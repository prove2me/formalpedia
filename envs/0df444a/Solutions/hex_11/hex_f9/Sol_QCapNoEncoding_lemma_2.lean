-- Prove2me | solution 1 for QCapNoEncoding.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-09T17:37:25.676689+00:00
-- url     : https://prove2.me/submissions/cddd5a23-2316-4fe7-9567-678e51aad47e

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic
import Theorems.hex_22.hex_a8.Thm_QCapNoEncoding_lemma_1

open Matrix
open scoped ComplexOrder

open BNSNoisyChannel QCapNoEncoding

namespace Lemma2Proof

private lemma proj_isHermitian {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (proj v).IsHermitian := by
  ext i j
  simp [proj, Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]

private lemma proj_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (proj v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨proj_isHermitian v, fun x => ?_⟩
  have h : star x ⬝ᵥ (proj v *ᵥ x) = star (star v ⬝ᵥ x) * (star v ⬝ᵥ x) := by
    simp only [proj, mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul,
      star_sum, star_mul', Pi.star_apply, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  exact star_mul_self_nonneg _

private lemma posSemidef_sum {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (f : κ → Matrix ι ι ℂ) (hf : ∀ k ∈ s, (f k).PosSemidef) :
    (∑ k ∈ s, f k).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma real_smul_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • M).PosSemidef := by
  have h : (c : ℂ) • M = c • M := by ext i j; simp [Complex.real_smul]
  rw [h]
  exact hM.smul hc

private lemma proj_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (v w : ι → ℂ) :
    proj v *ᵥ w = (star v ⬝ᵥ w) • v := by
  ext i
  simp only [proj, mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma proj_mul_proj {ι : Type} [Fintype ι] [DecidableEq ι] (v w : ι → ℂ) :
    proj v * proj w = (star v ⬝ᵥ w) • vecMulVec v (star w) := by
  ext i j
  simp only [proj, Matrix.mul_apply, dotProduct, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma trace_proj {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (proj v).trace = star v ⬝ᵥ v := by
  simp [Matrix.trace, Matrix.diag, proj, vecMulVec_apply, dotProduct, mul_comm]

private lemma spectral_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    M = ∑ k : ι, (hM.eigenvalues k : ℂ) • proj (hM.eigenvectorBasis k).ofLp := by
  have hspec := hM.spectral_theorem
  ext i j
  have hij := congr_fun (congr_fun hspec i) j
  rw [hij]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply, smul_eq_mul,
    Matrix.star_apply, Pi.star_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Matrix.IsHermitian.eigenvectorUnitary_apply, RCLike.ofReal_eq_complex_ofReal,
    Function.comp_apply]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma cfc_spectral_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    cfc f M = ∑ k : ι, (f (hM.eigenvalues k) : ℂ) • proj (hM.eigenvectorBasis k).ofLp := by
  have hcfc : cfc f M =
      (hM.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ f ∘ hM.eigenvalues) *
        (star hM.eigenvectorUnitary : Matrix ι ι ℂ) := by
    rw [hM.cfc_eq]; rfl
  ext i j
  have hij := congr_fun (congr_fun hcfc i) j
  rw [hij]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, proj,
    vecMulVec_apply, smul_eq_mul, Matrix.star_apply, Pi.star_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.IsHermitian.eigenvectorUnitary_apply,
    RCLike.ofReal_eq_complex_ofReal, Function.comp_apply]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma eigenvector_orthonormal {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (k l : ι) :
    star (hM.eigenvectorBasis k).ofLp ⬝ᵥ (hM.eigenvectorBasis l).ofLp = if k = l then 1 else 0 := by
  have h := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal k l
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h

private lemma trace_cfc_eq_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    (cfc f M).trace = ∑ k : ι, (f (hM.eigenvalues k) : ℂ) := by
  rw [cfc_spectral_sum hM f, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.trace_smul, trace_proj, eigenvector_orthonormal hM k k]
  simp

private lemma entropy_eq_sum_eigenvalues {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    entropy M = (∑ k : ι, Real.negMulLog (hM.eigenvalues k)) / Real.log 2 := by
  unfold entropy
  rw [trace_cfc_eq_sum hM Real.negMulLog, ← Complex.ofReal_sum, Complex.ofReal_re]

private lemma sum_eigenvalues_eq_trace_re {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    ∑ k : ι, hM.eigenvalues k = M.trace.re := by
  rw [hM.trace_eq_sum_eigenvalues]; simp

private lemma cfc_of_orthonormal_expansion {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (s : Finset κ) (c : κ → ℝ) (u : κ → ι → ℂ)
    (hu : ∀ k ∈ s, ∀ l ∈ s, star (u k) ⬝ᵥ u l = if k = l then 1 else 0)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    cfc f (∑ k ∈ s, (c k : ℂ) • proj (u k)) = ∑ k ∈ s, (f (c k) : ℂ) • proj (u k) := by
  set M : Matrix ι ι ℂ := ∑ k ∈ s, (c k : ℂ) • proj (u k)
  set N : Matrix ι ι ℂ := ∑ k ∈ s, (f (c k) : ℂ) • proj (u k)
  have hMH : M.IsHermitian := by
    change Mᴴ = M
    simp only [M, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (proj_isHermitian (u k)).eq]
  have hPkM : ∀ k ∈ s, proj (u k) * M = (c k : ℂ) • proj (u k) := by
    intro k hk
    simp only [M, Finset.mul_sum]
    rw [Finset.sum_eq_single k]
    · rw [Matrix.mul_smul, proj_mul_proj, hu k hk k hk]; simp [proj]
    · intro l hl hlk
      rw [Matrix.mul_smul, proj_mul_proj, hu k hk l hl]; simp [Ne.symm hlk]
    · intro h; exact absurd hk h
  have hPrestM : (1 - ∑ k ∈ s, proj (u k)) * M = 0 := by
    rw [sub_mul, one_mul, Finset.sum_mul]
    have hsum : ∑ k ∈ s, proj (u k) * M = M := Finset.sum_congr rfl fun k hk => hPkM k hk
    rw [hsum, sub_self]
  let U : Matrix ι ι ℂ := hMH.eigenvectorUnitary
  have hU_mul_star : U * (star hMH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_mul_star_self hMH.eigenvectorUnitary
  have heig : ∀ j : ι,
      cfc f M *ᵥ (hMH.eigenvectorBasis j).ofLp = N *ᵥ (hMH.eigenvectorBasis j).ofLp := by
    intro j
    set v : ι → ℂ := (hMH.eigenvectorBasis j).ofLp
    set lam : ℝ := hMH.eigenvalues j
    have hv_eig : M *ᵥ v = (lam : ℂ) • v := by
      simpa [v, lam, Complex.real_smul] using hMH.mulVec_eigenvectorBasis j
    have hcfc_v : cfc f M *ᵥ v = (f lam : ℂ) • v := by
      rw [cfc_spectral_sum hMH f, Matrix.sum_mulVec, Finset.sum_eq_single j]
      · rw [Matrix.smul_mulVec, proj_mulVec, eigenvector_orthonormal hMH j j]; simp [v, lam]
      · intro l _ hlj
        rw [Matrix.smul_mulVec, proj_mulVec, eigenvector_orthonormal hMH l j]; simp [hlj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hcfc_v]
    have hfk : ∀ k ∈ s, (f lam : ℂ) • (proj (u k) *ᵥ v) = (f (c k) : ℂ) • (proj (u k) *ᵥ v) := by
      intro k hk
      by_cases hPv : proj (u k) *ᵥ v = 0
      · simp [hPv]
      · have hcl : (c k : ℂ) • (proj (u k) *ᵥ v) = (lam : ℂ) • (proj (u k) *ᵥ v) := by
          calc (c k : ℂ) • (proj (u k) *ᵥ v)
              = ((c k : ℂ) • proj (u k)) *ᵥ v := by rw [Matrix.smul_mulVec]
            _ = (proj (u k) * M) *ᵥ v := by rw [hPkM k hk]
            _ = proj (u k) *ᵥ (M *ᵥ v) := by rw [Matrix.mulVec_mulVec]
            _ = proj (u k) *ᵥ ((lam : ℂ) • v) := by rw [hv_eig]
            _ = (lam : ℂ) • (proj (u k) *ᵥ v) := by rw [Matrix.mulVec_smul]
        have hsub : ((c k : ℂ) - (lam : ℂ)) • (proj (u k) *ᵥ v) = 0 := by
          rw [sub_smul, hcl, sub_self]
        rcases smul_eq_zero.mp hsub with h | h
        · rw [Complex.ofReal_injective (sub_eq_zero.mp h)]
        · exact absurd h hPv
    have hfrest : (f lam : ℂ) • ((1 - ∑ k ∈ s, proj (u k)) *ᵥ v) = 0 := by
      by_cases hPv : (1 - ∑ k ∈ s, proj (u k)) *ᵥ v = 0
      · simp [hPv]
      · have h0 : (lam : ℂ) • ((1 - ∑ k ∈ s, proj (u k)) *ᵥ v) = 0 := by
          calc (lam : ℂ) • ((1 - ∑ k ∈ s, proj (u k)) *ᵥ v)
              = (1 - ∑ k ∈ s, proj (u k)) *ᵥ ((lam : ℂ) • v) := by rw [Matrix.mulVec_smul]
            _ = (1 - ∑ k ∈ s, proj (u k)) *ᵥ (M *ᵥ v) := by rw [hv_eig]
            _ = ((1 - ∑ k ∈ s, proj (u k)) * M) *ᵥ v := by rw [← Matrix.mulVec_mulVec]
            _ = 0 *ᵥ v := by rw [hPrestM]
            _ = 0 := Matrix.zero_mulVec v
        rcases smul_eq_zero.mp h0 with h | h
        · simp [Complex.ofReal_eq_zero.mp h, hf0]
        · exact absurd h hPv
    have hv_decomp : v = (∑ k ∈ s, proj (u k) *ᵥ v) + (1 - ∑ k ∈ s, proj (u k)) *ᵥ v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, add_sub_cancel]
    calc (f lam : ℂ) • v
        = (f lam : ℂ) • ((∑ k ∈ s, proj (u k) *ᵥ v) + (1 - ∑ k ∈ s, proj (u k)) *ᵥ v) := by
            rw [← hv_decomp]
      _ = (∑ k ∈ s, (f lam : ℂ) • (proj (u k) *ᵥ v)) +
            (f lam : ℂ) • ((1 - ∑ k ∈ s, proj (u k)) *ᵥ v) := by
            rw [smul_add, Finset.smul_sum]
      _ = (∑ k ∈ s, (f (c k) : ℂ) • (proj (u k) *ᵥ v)) + 0 := by
            rw [hfrest, Finset.sum_congr rfl hfk]
      _ = N *ᵥ v := by
            rw [add_zero, Matrix.sum_mulVec]
            refine Finset.sum_congr rfl fun k _ => by rw [Matrix.smul_mulVec]
  have hmul : cfc f M * U = N * U := by
    ext i j
    have hj := congr_fun (heig j) i
    simpa [U, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.IsHermitian.eigenvectorUnitary_apply] using hj
  calc cfc f M = cfc f M * (U * (star hMH.eigenvectorUnitary : Matrix ι ι ℂ)) := by
        rw [hU_mul_star, Matrix.mul_one]
    _ = (cfc f M * U) * (star hMH.eigenvectorUnitary : Matrix ι ι ℂ) := by rw [Matrix.mul_assoc]
    _ = (N * U) * (star hMH.eigenvectorUnitary : Matrix ι ι ℂ) := by rw [hmul]
    _ = N * (U * (star hMH.eigenvectorUnitary : Matrix ι ι ℂ)) := by rw [Matrix.mul_assoc]
    _ = N := by rw [hU_mul_star, Matrix.mul_one]

private lemma entropy_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensity ρ) : 0 ≤ entropy ρ := by
  have hH := hρ.1.isHermitian
  rw [entropy_eq_sum_eigenvalues hH]
  refine div_nonneg (Finset.sum_nonneg fun k _ => ?_) (le_of_lt (Real.log_pos one_lt_two))
  have hsum : ∑ i : ι, hH.eigenvalues i = 1 := by
    rw [sum_eigenvalues_eq_trace_re hH, hρ.2]; simp
  have hle1 : hH.eigenvalues k ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ => hρ.1.eigenvalues_nonneg i) (Finset.mem_univ k)
  exact Real.negMulLog_nonneg (hρ.1.eigenvalues_nonneg k) hle1

private lemma entropy_le_logb_card {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensity ρ) :
    entropy ρ ≤ Real.logb 2 (Fintype.card ι) := by
  have hH := hρ.1.isHermitian
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have htr : ρ.trace = 0 := by simp [Matrix.trace]
    rw [hρ.2] at htr; exact one_ne_zero htr
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ k : ι, hH.eigenvalues k = 1 := by
    rw [sum_eigenvalues_eq_trace_re hH, hρ.2]; simp
  have hjensen := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
    (p := fun k : ι => hH.eigenvalues k)
    (fun _ _ => inv_nonneg.mpr (le_of_lt hd_pos))
    (by simp [ne_of_gt hd_pos])
    (fun k _ => hρ.1.eigenvalues_nonneg k)
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum, mul_one] at hjensen
  have hmul : ∑ k : ι, Real.negMulLog (hH.eigenvalues k) ≤ Real.log (Fintype.card ι) := by
    have h1 := mul_le_mul_of_nonneg_left hjensen (le_of_lt hd_pos)
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hd_pos), one_mul] at h1
    have hrhs : (Fintype.card ι : ℝ) * Real.negMulLog (Fintype.card ι : ℝ)⁻¹ =
        Real.log (Fintype.card ι) := by
      simp only [Real.negMulLog, Real.log_inv]
      field_simp [ne_of_gt hd_pos]
    rwa [hrhs] at h1
  rw [entropy_eq_sum_eigenvalues hH, Real.logb]
  exact div_le_div_of_nonneg_right hmul (le_of_lt (Real.log_pos one_lt_two))

private lemma entropy_conj_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) :
    entropy (U * ρ * Uᴴ) = entropy ρ := by
  let v : ι → ι → ℂ := fun k => U *ᵥ (hρ.eigenvectorBasis k).ofLp
  have hv_ortho : ∀ k ∈ Finset.univ, ∀ l ∈ Finset.univ,
      star (v k) ⬝ᵥ v l = if k = l then 1 else 0 := by
    intro k _ l _
    have hdot : star (v k) ⬝ᵥ v l =
        star (hρ.eigenvectorBasis k).ofLp ⬝ᵥ ((Uᴴ * U) *ᵥ (hρ.eigenvectorBasis l).ofLp) := by
      simp only [v, dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      trans ∑ x : ι, ∑ y : ι, ∑ z : ι,
          star ((hρ.eigenvectorBasis k).ofLp y) * star (U x y) * (U x z * (hρ.eigenvectorBasis l).ofLp z)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hdot, hU, Matrix.one_mulVec, eigenvector_orthonormal hρ k l]
  have hdecomp : U * ρ * Uᴴ = ∑ k ∈ Finset.univ, (hρ.eigenvalues k : ℂ) • proj (v k) := by
    conv_lhs => rw [spectral_sum hρ]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext i j
    simp only [Matrix.mul_apply, proj, vecMulVec_apply, Matrix.conjTranspose_apply, v, mulVec,
      dotProduct, Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  unfold entropy
  rw [hdecomp, cfc_of_orthonormal_expansion Finset.univ hρ.eigenvalues v hv_ortho
    Real.negMulLog Real.negMulLog_zero, Matrix.trace_sum]
  have htr : (∑ k : ι, ((Real.negMulLog (hρ.eigenvalues k) : ℂ) • proj (v k)).trace) =
      ∑ k : ι, (Real.negMulLog (hρ.eigenvalues k) : ℂ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_smul, trace_proj, hv_ortho k (Finset.mem_univ k) k (Finset.mem_univ k)]; simp
  rw [htr, ← Complex.ofReal_sum, Complex.ofReal_re, ← entropy_eq_sum_eigenvalues hρ]; rfl

private lemma trace_eq_sum_eigenbasis {ι : Type} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (A : Matrix ι ι ℂ) :
    ∑ j : ι, star (hB.eigenvectorBasis j).ofLp ⬝ᵥ (A *ᵥ (hB.eigenvectorBasis j).ofLp) = A.trace := by
  let U : Matrix ι ι ℂ := hB.eigenvectorUnitary
  have hUU : U * (star hB.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hsum : ∑ j : ι, star (hB.eigenvectorBasis j).ofLp ⬝ᵥ (A *ᵥ (hB.eigenvectorBasis j).ofLp) =
      ((star hB.eigenvectorUnitary : Matrix ι ι ℂ) * A * U).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, mulVec, Pi.star_apply,
      U, Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hsum, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]

private lemma jensen_negMulLog_matrix {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {v : ι → ℂ} (hv : IsUnitVec v) :
    (star v ⬝ᵥ (cfc Real.negMulLog A *ᵥ v)).re ≤
      Real.negMulLog (star v ⬝ᵥ (A *ᵥ v)).re := by
  have hH := hA.isHermitian
  let w : ι → ℝ := fun k => Complex.normSq (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ v)
  have hw_nn : ∀ k, 0 ≤ w k := fun k => Complex.normSq_nonneg _
  have hw_sum : ∑ k : ι, w k = 1 := by
    have h1 : ∑ k : ι, (w k : ℂ) = star v ⬝ᵥ v := by
      have hU : ∑ k : ι, proj (hH.eigenvectorBasis k).ofLp = 1 := by
        ext i j
        have := congr_fun (congr_fun (Unitary.coe_mul_star_self hH.eigenvectorUnitary) i) j
        simpa [Matrix.sum_apply, proj, vecMulVec_apply, Matrix.mul_apply, Matrix.star_apply,
          Matrix.IsHermitian.eigenvectorUnitary_apply] using this
      have h2 : star v ⬝ᵥ ((∑ k : ι, proj (hH.eigenvectorBasis k).ofLp) *ᵥ v) =
          ∑ k : ι, (w k : ℂ) := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [proj_mulVec, dotProduct_smul, smul_eq_mul]
        have hconj : star v ⬝ᵥ (hH.eigenvectorBasis k).ofLp =
            star (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ v) := by
          simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hns : (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ v) *
            (starRingEnd ℂ) (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ v) = (w k : ℂ) :=
          Complex.mul_conj (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ v)
        rw [hconj, Complex.star_def, ← hns]
      rw [← h2, hU, Matrix.one_mulVec]
    have hre := congr_arg Complex.re h1
    rw [hv, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  have hquad : ∀ f : ℝ → ℝ,
      (star v ⬝ᵥ ((∑ k : ι, (f (hH.eigenvalues k) : ℂ) • proj (hH.eigenvectorBasis k).ofLp) *ᵥ v)).re =
      ∑ k : ι, w k * f (hH.eigenvalues k) := by
    intro f
    have h1 : star v ⬝ᵥ ((∑ k : ι, (f (hH.eigenvalues k) : ℂ) •
          proj (hH.eigenvectorBasis k).ofLp) *ᵥ v) =
        ∑ k : ι, ((w k * f (hH.eigenvalues k) : ℝ) : ℂ) := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_mulVec, proj_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]
      have hconj : star v ⬝ᵥ (hH.eigenvectorBasis k).ofLp =
          star (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ v) := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hconj]
      have hns : (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ v) *
          star (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ v) = (w k : ℂ) := by
        simpa [w, Complex.star_def] using Complex.mul_conj (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ v)
      rw [Complex.ofReal_mul, ← hns]; ring
    rw [h1, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hA_eq : (star v ⬝ᵥ (A *ᵥ v)).re = ∑ k : ι, w k * hH.eigenvalues k := by
    conv_lhs => rw [spectral_sum hH]
    exact hquad id
  have hcfc_eq : (star v ⬝ᵥ (cfc Real.negMulLog A *ᵥ v)).re =
      ∑ k : ι, w k * Real.negMulLog (hH.eigenvalues k) := by
    rw [cfc_spectral_sum hH Real.negMulLog]
    exact hquad Real.negMulLog
  rw [hcfc_eq, hA_eq]
  simpa [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := w) (p := hH.eigenvalues)
    (fun k _ => hw_nn k) hw_sum (fun k _ => hA.eigenvalues_nonneg k)

private lemma entropy_concave {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ₁ ρ₂ : Matrix ι ι ℂ} (h₁ : ρ₁.PosSemidef) (h₂ : ρ₂.PosSemidef)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * entropy ρ₁ + (1 - p) * entropy ρ₂ ≤
      entropy ((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂) := by
  set σ : Matrix ι ι ℂ := (p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂
  have hσ_psd : σ.PosSemidef :=
    (real_smul_posSemidef h₁ hp0).add (real_smul_posSemidef h₂ (sub_nonneg.mpr hp1))
  have hσH : σ.IsHermitian := hσ_psd.isHermitian
  have hstep : ∀ j : ι,
      p * (star (hσH.eigenvectorBasis j).ofLp ⬝ᵥ (cfc Real.negMulLog ρ₁ *ᵥ (hσH.eigenvectorBasis j).ofLp)).re +
      (1 - p) * (star (hσH.eigenvectorBasis j).ofLp ⬝ᵥ (cfc Real.negMulLog ρ₂ *ᵥ (hσH.eigenvectorBasis j).ofLp)).re ≤
      Real.negMulLog (hσH.eigenvalues j) := by
    intro j
    set v : ι → ℂ := (hσH.eigenvectorBasis j).ofLp
    have hv : IsUnitVec v := by
      unfold IsUnitVec; simpa [v] using eigenvector_orthonormal hσH j j
    have hv_eig : σ *ᵥ v = (hσH.eigenvalues j : ℂ) • v := by
      simpa [v, Complex.real_smul] using hσH.mulVec_eigenvectorBasis j
    have hlam : hσH.eigenvalues j =
        p * (star v ⬝ᵥ (ρ₁ *ᵥ v)).re + (1 - p) * (star v ⬝ᵥ (ρ₂ *ᵥ v)).re := by
      have h1 : star v ⬝ᵥ (σ *ᵥ v) = (hσH.eigenvalues j : ℂ) := by
        rw [hv_eig, dotProduct_smul, hv, smul_eq_mul, mul_one]
      have h2 : star v ⬝ᵥ (σ *ᵥ v) =
          (p : ℂ) * (star v ⬝ᵥ (ρ₁ *ᵥ v)) + ((1 - p : ℝ) : ℂ) * (star v ⬝ᵥ (ρ₂ *ᵥ v)) := by
        simp [σ, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
      simpa using congr_arg Complex.re (h1.symm.trans h2)
    have hnn1 : 0 ≤ (star v ⬝ᵥ (ρ₁ *ᵥ v)).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h₁).2 v)).1
    have hnn2 : 0 ≤ (star v ⬝ᵥ (ρ₂ *ᵥ v)).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h₂).2 v)).1
    have hconc := Real.concaveOn_negMulLog.2 hnn1 hnn2 hp0 (sub_nonneg.mpr hp1) (by ring)
    simp only [smul_eq_mul] at hconc
    rw [hlam]
    calc p * (star v ⬝ᵥ (cfc Real.negMulLog ρ₁ *ᵥ v)).re +
          (1 - p) * (star v ⬝ᵥ (cfc Real.negMulLog ρ₂ *ᵥ v)).re
        ≤ p * Real.negMulLog (star v ⬝ᵥ (ρ₁ *ᵥ v)).re +
          (1 - p) * Real.negMulLog (star v ⬝ᵥ (ρ₂ *ᵥ v)).re :=
            add_le_add
              (mul_le_mul_of_nonneg_left (jensen_negMulLog_matrix h₁ hv) hp0)
              (mul_le_mul_of_nonneg_left (jensen_negMulLog_matrix h₂ hv) (sub_nonneg.mpr hp1))
      _ ≤ Real.negMulLog (p * (star v ⬝ᵥ (ρ₁ *ᵥ v)).re + (1 - p) * (star v ⬝ᵥ (ρ₂ *ᵥ v)).re) :=
            hconc
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hstep j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have htr1 : ∑ j : ι, (star (hσH.eigenvectorBasis j).ofLp ⬝ᵥ
      (cfc Real.negMulLog ρ₁ *ᵥ (hσH.eigenvectorBasis j).ofLp)).re =
      (cfc Real.negMulLog ρ₁).trace.re := by
    rw [← Complex.re_sum, trace_eq_sum_eigenbasis hσH]
  have htr2 : ∑ j : ι, (star (hσH.eigenvectorBasis j).ofLp ⬝ᵥ
      (cfc Real.negMulLog ρ₂ *ᵥ (hσH.eigenvectorBasis j).ofLp)).re =
      (cfc Real.negMulLog ρ₂).trace.re := by
    rw [← Complex.re_sum, trace_eq_sum_eigenbasis hσH]
  rw [htr1, htr2] at hsum
  rw [entropy_eq_sum_eigenvalues hσH]
  unfold entropy
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hsum (le_of_lt (Real.log_pos one_lt_two))

private lemma entropy_le_pinch {α : Type} [Fintype α] [DecidableEq α]
    {M : Matrix (Fin 2 × α) (Fin 2 × α) ℂ} (hM : M.PosSemidef) :
    entropy M ≤ entropy (fun p q => if p.1 = q.1 then M p q else 0) := by
  let U : Matrix (Fin 2 × α) (Fin 2 × α) ℂ :=
    Matrix.diagonal (fun p => if p.1 = 0 then (1 : ℂ) else -1)
  have hU_herm : Uᴴ = U := by
    ext p q
    by_cases hpq : p = q
    · subst hpq; by_cases h0 : p.1 = 0 <;> simp [U, h0]
    · simp [U, Matrix.conjTranspose_apply, hpq, Ne.symm hpq]
  have hU_unit : Uᴴ * U = 1 := by
    rw [hU_herm]
    ext p q
    by_cases hpq : p = q
    · subst hpq; by_cases h0 : p.1 = 0 <;> simp [U, h0]
    · simp [U, Matrix.mul_apply, Matrix.diagonal_apply, hpq]
  have hUMU_psd : (U * M * Uᴴ).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using hM.conjTranspose_mul_mul_same Uᴴ
  have hpinch : (fun p q : Fin 2 × α => if p.1 = q.1 then M p q else 0) =
      ((1 / 2 : ℝ) : ℂ) • M + ((1 - 1 / 2 : ℝ) : ℂ) • (U * M * Uᴴ) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have hmul : (U * M * Uᴴ) (i, a) (j, b) =
        (if i = 0 then (1 : ℂ) else -1) * M (i, a) (j, b) * (if j = 0 then (1 : ℂ) else -1) := by
      rw [hU_herm]; simp [U, Matrix.mul_apply, Matrix.diagonal_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hmul]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hpinch]
  have hconc := entropy_concave hM hUMU_psd (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [entropy_conj_unitary hM.isHermitian hU_unit] at hconc
  linarith

private lemma negMulLog_mul_of_nonneg {a b : ℝ} :
    Real.negMulLog (a * b) = a * Real.negMulLog b + b * Real.negMulLog a := by
  by_cases ha0 : a = 0
  · simp [ha0]
  · by_cases hb0 : b = 0
    · simp [hb0]
    · simp only [Real.negMulLog]; rw [Real.log_mul ha0 hb0]; ring

private lemma entropy_block_diag {α : Type} [Fintype α] [DecidableEq α]
    {ρ₁ ρ₂ : Matrix α α ℂ} (h₁ : IsDensity ρ₁) (h₂ : IsDensity ρ₂)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    entropy (fun x y : Fin 2 × α =>
      if x.1 = y.1 then
        if x.1 = 0 then (p : ℂ) * ρ₁ x.2 y.2 else ((1 - p : ℝ) : ℂ) * ρ₂ x.2 y.2
      else 0) =
    p * entropy ρ₁ + (1 - p) * entropy ρ₂ + binEntropy2 p := by
  set hH₁ := h₁.1.isHermitian
  set hH₂ := h₂.1.isHermitian
  let c : Fin 2 × α → ℝ := fun k =>
    if k.1 = 0 then p * hH₁.eigenvalues k.2 else (1 - p) * hH₂.eigenvalues k.2
  let u : Fin 2 × α → (Fin 2 × α → ℂ) := fun k x =>
    if x.1 = k.1 then
      if k.1 = 0 then (hH₁.eigenvectorBasis k.2).ofLp x.2
      else (hH₂.eigenvectorBasis k.2).ofLp x.2
    else 0
  have hu_ortho : ∀ k ∈ Finset.univ, ∀ l ∈ Finset.univ,
      star (u k) ⬝ᵥ u l = if k = l then 1 else 0 := by
    intro k _ l _
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, u]
    by_cases hkl1 : k.1 = l.1
    · rw [Finset.sum_eq_single k.1]
      · simp only [↓reduceIte, hkl1]
        by_cases h0 : l.1 = 0
        · simp only [h0, ↓reduceIte]
          have h := eigenvector_orthonormal hH₁ k.2 l.2
          have heq : (k = l) ↔ (k.2 = l.2) :=
            ⟨fun h' => congr_arg Prod.snd h', fun h' => Prod.ext hkl1 h'⟩
          simpa [heq, dotProduct] using h
        · simp only [h0, ↓reduceIte]
          have h := eigenvector_orthonormal hH₂ k.2 l.2
          have heq : (k = l) ↔ (k.2 = l.2) :=
            ⟨fun h' => congr_arg Prod.snd h', fun h' => Prod.ext hkl1 h'⟩
          simpa [heq, dotProduct] using h
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ k.1) h
    · have hkl : k ≠ l := fun h => hkl1 (congr_arg Prod.fst h)
      rw [if_neg hkl]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => ?_
      by_cases hi : i = k.1
      · simp [hi, hkl1]
      · simp [hi]
  have hB_eq : (fun x y : Fin 2 × α =>
      if x.1 = y.1 then
        if x.1 = 0 then (p : ℂ) * ρ₁ x.2 y.2 else ((1 - p : ℝ) : ℂ) * ρ₂ x.2 y.2
      else 0) = ∑ k ∈ Finset.univ, (c k : ℂ) • proj (u k) := by
    ext ⟨xi, xa⟩ ⟨yi, ya⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two, c, u]
    have h0 : ∑ a : α, (p * hH₁.eigenvalues a : ℝ) *
        ((if xi = 0 then (hH₁.eigenvectorBasis a).ofLp xa else 0) *
         star (if yi = 0 then (hH₁.eigenvectorBasis a).ofLp ya else 0)) =
        if xi = 0 ∧ yi = 0 then (p : ℂ) * ρ₁ xa ya else 0 := by
      by_cases hx : xi = 0 <;> by_cases hy : yi = 0
      · simp only [hx, hy, and_self, ↓reduceIte]
        have hspec := congr_fun (congr_fun (spectral_sum hH₁) xa) ya
        rw [hspec]
        simp only [Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply, Pi.star_apply,
          smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by push_cast; ring
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
    have h1 : ∑ a : α, ((1 - p) * hH₂.eigenvalues a : ℝ) *
        ((if xi = 1 then (hH₂.eigenvectorBasis a).ofLp xa else 0) *
         star (if yi = 1 then (hH₂.eigenvectorBasis a).ofLp ya else 0)) =
        if xi = 1 ∧ yi = 1 then ((1 - p : ℝ) : ℂ) * ρ₂ xa ya else 0 := by
      by_cases hx : xi = 1 <;> by_cases hy : yi = 1
      · simp only [hx, hy, and_self, ↓reduceIte]
        have hspec := congr_fun (congr_fun (spectral_sum hH₂) xa) ya
        rw [hspec]
        simp only [Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply, Pi.star_apply,
          smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by push_cast; ring
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [show (∑ a : α, ↑(p * hH₁.eigenvalues a) *
          ((if xi = 0 then (hH₁.eigenvectorBasis a).ofLp xa else 0) *
           star (if yi = 0 then (hH₁.eigenvectorBasis a).ofLp ya else 0))) =
          if xi = 0 ∧ yi = 0 then (p : ℂ) * ρ₁ xa ya else 0 from by simpa using h0,
        show (∑ a : α, ↑((1 - p) * hH₂.eigenvalues a) *
          ((if xi = 1 then (hH₂.eigenvectorBasis a).ofLp xa else 0) *
           star (if yi = 1 then (hH₂.eigenvectorBasis a).ofLp ya else 0))) =
          if xi = 1 ∧ yi = 1 then ((1 - p : ℝ) : ℂ) * ρ₂ xa ya else 0 from by simpa using h1]
    fin_cases xi <;> fin_cases yi <;> simp
  unfold entropy
  rw [hB_eq, cfc_of_orthonormal_expansion Finset.univ c u hu_ortho Real.negMulLog Real.negMulLog_zero,
    Matrix.trace_sum]
  have htr : (∑ k : Fin 2 × α, ((Real.negMulLog (c k) : ℂ) • proj (u k)).trace) =
      ((∑ k : Fin 2 × α, Real.negMulLog (c k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_smul, trace_proj, hu_ortho k (Finset.mem_univ k) k (Finset.mem_univ k)]; simp
  rw [htr, Complex.ofReal_re]
  have hsum1 : ∑ a : α, hH₁.eigenvalues a = 1 := by
    rw [sum_eigenvalues_eq_trace_re hH₁, h₁.2]; simp
  have hsum2 : ∑ a : α, hH₂.eigenvalues a = 1 := by
    rw [sum_eigenvalues_eq_trace_re hH₂, h₂.2]; simp
  have hcsum : ∑ k : Fin 2 × α, Real.negMulLog (c k) =
      p * (∑ a : α, Real.negMulLog (hH₁.eigenvalues a)) +
      (1 - p) * (∑ a : α, Real.negMulLog (hH₂.eigenvalues a)) +
      Real.binEntropy p := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [c, Fin.isValue, ↓reduceIte, one_ne_zero]
    have ha : ∑ a : α, Real.negMulLog (p * hH₁.eigenvalues a) =
        p * (∑ a : α, Real.negMulLog (hH₁.eigenvalues a)) + Real.negMulLog p := by
      have h := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) =>
        negMulLog_mul_of_nonneg (a := p) (b := hH₁.eigenvalues a)
      rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum1, one_mul]
    have hb : ∑ a : α, Real.negMulLog ((1 - p) * hH₂.eigenvalues a) =
        (1 - p) * (∑ a : α, Real.negMulLog (hH₂.eigenvalues a)) + Real.negMulLog (1 - p) := by
      have h := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) =>
        negMulLog_mul_of_nonneg (a := 1 - p) (b := hH₂.eigenvalues a)
      rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum2, one_mul]
    rw [ha, hb]
    unfold Real.binEntropy
    simp only [Real.negMulLog, Real.log_inv]
    ring
  rw [hcsum, trace_cfc_eq_sum hH₁ Real.negMulLog, trace_cfc_eq_sum hH₂ Real.negMulLog,
    ← Complex.ofReal_sum, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.ofReal_re]
  unfold binEntropy2
  ring

private lemma entropy_transpose_herm {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    entropy Mᵀ = entropy M := by
  let u : ι → ι → ℂ := fun k => star (hM.eigenvectorBasis k).ofLp
  have hu : ∀ k ∈ Finset.univ, ∀ l ∈ Finset.univ,
      star (u k) ⬝ᵥ u l = if k = l then 1 else 0 := by
    intro k _ l _
    have h := congr_arg star (eigenvector_orthonormal hM k l)
    have hdot : star (u k) ⬝ᵥ u l =
        star (star (hM.eigenvectorBasis k).ofLp ⬝ᵥ (hM.eigenvectorBasis l).ofLp) := by
      simp only [u, dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    rw [hdot, h]
    by_cases hkl : k = l <;> simp [hkl]
  have hMT : Mᵀ = ∑ k ∈ Finset.univ, (hM.eigenvalues k : ℂ) • proj (u k) := by
    ext i j
    have hij := congr_fun (congr_fun (spectral_sum hM) j) i
    simpa [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply,
      u, Pi.star_apply, star_star, mul_comm] using hij
  unfold entropy
  rw [hMT, cfc_of_orthonormal_expansion Finset.univ hM.eigenvalues u hu Real.negMulLog
    Real.negMulLog_zero, Matrix.trace_sum]
  have htr : ∑ k : ι, ((Real.negMulLog (hM.eigenvalues k) : ℂ) • proj (u k)).trace =
      ((∑ k : ι, Real.negMulLog (hM.eigenvalues k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_smul, trace_proj, hu k (Finset.mem_univ k) k (Finset.mem_univ k)]; simp
  rw [htr, Complex.ofReal_re, ← entropy_eq_sum_eigenvalues hM]; rfl

private lemma entropy_ptraceLeft_eq_ptraceRight_proj {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ψ : α × β → ℂ) :
    entropy (ptraceLeft (proj ψ)) = entropy (ptraceRight (proj ψ)) := by
  let A : Matrix α β ℂ := fun a b => ψ (a, b)
  have hR : ptraceRight (proj ψ) = A * Aᴴ := by
    ext a₁ a₂; rfl
  have hL : (ptraceLeft (proj ψ))ᵀ = Aᴴ * A := by
    ext b₁ b₂
    simp only [ptraceLeft, proj, vecMulVec_apply, Pi.star_apply, Matrix.transpose_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, A]
    refine Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hL_herm : (ptraceLeft (proj ψ)).IsHermitian := by
    ext b₁ b₂
    simp [ptraceLeft, proj, vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]
  rw [← entropy_transpose_herm hL_herm, hL, hR]
  have hAA_psd : (A * Aᴴ).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self Aᴴ
  have hH := hAA_psd.isHermitian
  let s : Finset α := Finset.univ.filter (fun k => 0 < hH.eigenvalues k)
  let w : α → (β → ℂ) := fun k =>
    ((Real.sqrt (hH.eigenvalues k))⁻¹ : ℂ) • (Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp)
  have hAu_zero : ∀ k : α, hH.eigenvalues k = 0 → Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp = 0 := by
    intro k hk
    have hnorm : star (Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) ⬝ᵥ
        (Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) = 0 := by
      have h1 : star (Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) ⬝ᵥ
          (Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) =
          star (hH.eigenvectorBasis k).ofLp ⬝ᵥ ((A * Aᴴ) *ᵥ (hH.eigenvectorBasis k).ofLp) := by
        simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
        trans ∑ b : β, ∑ a₁ : α, ∑ a₂ : α,
            star ((hH.eigenvectorBasis k).ofLp a₁) * A a₁ b *
              (star (A a₂ b) * (hH.eigenvectorBasis k).ofLp a₂)
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h1]
      have heig : (A * Aᴴ) *ᵥ (hH.eigenvectorBasis k).ofLp =
          (hH.eigenvalues k : ℂ) • (hH.eigenvectorBasis k).ofLp := by
        simpa [Complex.real_smul] using hH.mulVec_eigenvectorBasis k
      rw [heig, hk]; simp
    ext b
    have hre := congr_arg Complex.re hnorm
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
    have hterm : ∀ x : β, 0 ≤ (star ((Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) x) *
        (Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) x).re := fun x => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]; exact Complex.normSq_nonneg _
    have hb0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hterm x)).mp hre b (Finset.mem_univ b)
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at hb0
    exact Complex.normSq_eq_zero.mp hb0
  have hw_ortho : ∀ k ∈ s, ∀ l ∈ s, star (w k) ⬝ᵥ w l = if k = l then 1 else 0 := by
    intro k hk l hl
    have hk_pos : 0 < hH.eigenvalues k := (Finset.mem_filter.mp hk).2
    have hdot : star (Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) ⬝ᵥ
        (Aᴴ *ᵥ (hH.eigenvectorBasis l).ofLp) =
        (hH.eigenvalues l : ℂ) * (if k = l then 1 else 0) := by
      have h1 : star (Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) ⬝ᵥ
          (Aᴴ *ᵥ (hH.eigenvectorBasis l).ofLp) =
          star (hH.eigenvectorBasis k).ofLp ⬝ᵥ ((A * Aᴴ) *ᵥ (hH.eigenvectorBasis l).ofLp) := by
        simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
        trans ∑ b : β, ∑ a₁ : α, ∑ a₂ : α,
            star ((hH.eigenvectorBasis k).ofLp a₁) * A a₁ b *
              (star (A a₂ b) * (hH.eigenvectorBasis l).ofLp a₂)
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h1]
      have heig : (A * Aᴴ) *ᵥ (hH.eigenvectorBasis l).ofLp =
          (hH.eigenvalues l : ℂ) • (hH.eigenvectorBasis l).ofLp := by
        simpa [Complex.real_smul] using hH.mulVec_eigenvectorBasis l
      rw [heig, dotProduct_smul, eigenvector_orthonormal hH k l, smul_eq_mul]
    simp only [w, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hdot]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, mul_one, Complex.star_def, map_inv₀, Complex.conj_ofReal]
      have hsq : (Real.sqrt (hH.eigenvalues k) : ℂ) * (Real.sqrt (hH.eigenvalues k) : ℂ) =
          (hH.eigenvalues k : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hk_pos)]
      have hne : (Real.sqrt (hH.eigenvalues k) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hk_pos))
      rw [← hsq]; field_simp [hne]
    · simp [hkl]
  have hAHA : Aᴴ * A = ∑ k ∈ s, (hH.eigenvalues k : ℂ) • proj (w k) := by
    have hU : ∑ k : α, proj (hH.eigenvectorBasis k).ofLp = 1 := by
      ext i j
      have := congr_fun (congr_fun (Unitary.coe_mul_star_self hH.eigenvectorUnitary) i) j
      simpa [Matrix.sum_apply, proj, vecMulVec_apply, Matrix.mul_apply, Matrix.star_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply] using this
    calc Aᴴ * A = Aᴴ * (∑ k : α, proj (hH.eigenvectorBasis k).ofLp) * A := by
          rw [hU, Matrix.mul_one]
      _ = ∑ k : α, Aᴴ * proj (hH.eigenvectorBasis k).ofLp * A := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = ∑ k ∈ s, Aᴴ * proj (hH.eigenvectorBasis k).ofLp * A := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hks => ?_
          have hle : hH.eigenvalues k ≤ 0 :=
            not_lt.mp (fun h => hks (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
          have h0 : hH.eigenvalues k = 0 := le_antisymm hle (hAA_psd.eigenvalues_nonneg k)
          have hv0 := hAu_zero k h0
          ext b₁ b₂
          have h1 : (Aᴴ * proj (hH.eigenvectorBasis k).ofLp * A) b₁ b₂ =
              (Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) b₁ *
                star ((Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) b₂) := by
            simp only [Matrix.mul_apply, proj, vecMulVec_apply, mulVec, dotProduct,
              Matrix.conjTranspose_apply, Pi.star_apply, star_sum, star_mul', star_star,
              Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => by ring
          rw [h1, hv0]; simp
      _ = ∑ k ∈ s, (hH.eigenvalues k : ℂ) • proj (w k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk_pos : 0 < hH.eigenvalues k := (Finset.mem_filter.mp hk).2
          ext b₁ b₂
          have h1 : (Aᴴ * proj (hH.eigenvectorBasis k).ofLp * A) b₁ b₂ =
              (Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) b₁ *
                star ((Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) b₂) := by
            simp only [Matrix.mul_apply, proj, vecMulVec_apply, mulVec, dotProduct,
              Matrix.conjTranspose_apply, Pi.star_apply, star_sum, star_mul', star_star,
              Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => by ring
          rw [h1]
          simp only [Matrix.smul_apply, proj, vecMulVec_apply, w, Pi.smul_apply, Pi.star_apply,
            smul_eq_mul, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]
          have hsq : (Real.sqrt (hH.eigenvalues k) : ℂ) * (Real.sqrt (hH.eigenvalues k) : ℂ) =
              (hH.eigenvalues k : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hk_pos)]
          have hne : (Real.sqrt (hH.eigenvalues k) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hk_pos))
          rw [← hsq]; field_simp [hne]
  unfold entropy
  rw [hAHA, cfc_of_orthonormal_expansion s hH.eigenvalues w hw_ortho Real.negMulLog
    Real.negMulLog_zero, Matrix.trace_sum]
  have htr : ∑ k ∈ s, ((Real.negMulLog (hH.eigenvalues k) : ℂ) • proj (w k)).trace =
      ((∑ k ∈ s, Real.negMulLog (hH.eigenvalues k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Matrix.trace_smul, trace_proj, hw_ortho k hk k hk]; simp
  rw [htr, Complex.ofReal_re]
  have hsum_eq : ∑ k ∈ s, Real.negMulLog (hH.eigenvalues k) =
      ∑ k : α, Real.negMulLog (hH.eigenvalues k) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hks => ?_
    have hle : hH.eigenvalues k ≤ 0 :=
      not_lt.mp (fun h => hks (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
    have h0 : hH.eigenvalues k = 0 := le_antisymm hle (hAA_psd.eigenvalues_nonneg k)
    simp [h0]
  rw [hsum_eq, ← entropy_eq_sum_eigenvalues hH]; rfl

private lemma ptraceLeft_purificationProj {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) :
    ptraceLeft (proj (purification ρ)) = ρ := by
  have hH := hρ.isHermitian
  have hS_herm : (cfc Real.sqrt ρ).IsHermitian := by
    rw [cfc_spectral_sum hH Real.sqrt]
    change (∑ k : α, (Real.sqrt (hH.eigenvalues k) : ℂ) • proj (hH.eigenvectorBasis k).ofLp)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (proj_isHermitian _).eq]
  have hSS : cfc Real.sqrt ρ * cfc Real.sqrt ρ = ρ := by
    rw [cfc_spectral_sum hH Real.sqrt]
    conv_rhs => rw [spectral_sum hH]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, proj_mul_proj,
        eigenvector_orthonormal hH k k]
      simp only [↓reduceIte, one_smul]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hρ.eigenvalues_nonneg k)]; rfl
    · intro l _ hlk
      rw [Matrix.smul_mul, Matrix.mul_smul, proj_mul_proj, eigenvector_orthonormal hH k l]
      simp [Ne.symm hlk]
    · intro h; exact absurd (Finset.mem_univ k) h
  ext q₁ q₂
  simp only [ptraceLeft, proj, vecMulVec_apply, purification, Pi.star_apply]
  have h1 : ∑ r : α, cfc Real.sqrt ρ q₁ r * star (cfc Real.sqrt ρ q₂ r) =
      (cfc Real.sqrt ρ * cfc Real.sqrt ρ) q₁ q₂ := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    have := congr_fun (congr_fun hS_herm.eq r) q₂
    simp only [Matrix.conjTranspose_apply] at this; rw [this]
  rw [h1, hSS]

private lemma ptraceRight_purificationProj {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) :
    ptraceRight (proj (purification ρ)) = ρᵀ := by
  have hH := hρ.isHermitian
  have hS_herm : (cfc Real.sqrt ρ).IsHermitian := by
    rw [cfc_spectral_sum hH Real.sqrt]
    change (∑ k : α, (Real.sqrt (hH.eigenvalues k) : ℂ) • proj (hH.eigenvectorBasis k).ofLp)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (proj_isHermitian _).eq]
  have hSS : cfc Real.sqrt ρ * cfc Real.sqrt ρ = ρ := by
    rw [cfc_spectral_sum hH Real.sqrt]
    conv_rhs => rw [spectral_sum hH]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, proj_mul_proj,
        eigenvector_orthonormal hH k k]
      simp only [↓reduceIte, one_smul]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hρ.eigenvalues_nonneg k)]; rfl
    · intro l _ hlk
      rw [Matrix.smul_mul, Matrix.mul_smul, proj_mul_proj, eigenvector_orthonormal hH k l]
      simp [Ne.symm hlk]
    · intro h; exact absurd (Finset.mem_univ k) h
  ext r₁ r₂
  simp only [ptraceRight, proj, vecMulVec_apply, purification, Pi.star_apply,
    Matrix.transpose_apply]
  have h1 : ∑ q : α, cfc Real.sqrt ρ q r₁ * star (cfc Real.sqrt ρ q r₂) =
      (cfc Real.sqrt ρ * cfc Real.sqrt ρ) r₂ r₁ := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    have := congr_fun (congr_fun hS_herm.eq r₂) q
    simp only [Matrix.conjTranspose_apply] at this; rw [this, mul_comm]
  rw [h1, hSS]

private lemma ptraceRight_proj_posSemidef {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ψ : α × β → ℂ) :
    (ptraceRight (proj ψ)).PosSemidef := by
  let A : Matrix α β ℂ := fun a b => ψ (a, b)
  have hR : ptraceRight (proj ψ) = A * Aᴴ := by ext a₁ a₂; rfl
  rw [hR]
  simpa using Matrix.posSemidef_conjTranspose_mul_self Aᴴ

private lemma entropy_convex_upper {α : Type} [Fintype α] [DecidableEq α]
    {ρ₁ ρ₂ : Matrix α α ℂ} (h₁ : IsDensity ρ₁) (h₂ : IsDensity ρ₂)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    entropy ((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂) ≤
      p * entropy ρ₁ + (1 - p) * entropy ρ₂ + binEntropy2 p := by
  let ψ₁ : α × α → ℂ := purification ρ₁
  let ψ₂ : α × α → ℂ := purification ρ₂
  let Ψ : (Fin 2 × α) × α → ℂ := fun x =>
    if x.1.1 = 0 then (Real.sqrt p : ℂ) * ψ₁ (x.1.2, x.2)
    else (Real.sqrt (1 - p) : ℂ) * ψ₂ (x.1.2, x.2)
  have hsq1 : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  have hsq2 : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hp1)]
  have hleft : ptraceLeft (proj Ψ) = (p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂ := by
    ext q₁ q₂
    simp only [ptraceLeft, proj, vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Ψ, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    have ht1 : ∑ r : α, ((Real.sqrt p : ℂ) * ψ₁ (r, q₁)) * star ((Real.sqrt p : ℂ) * ψ₁ (r, q₂)) =
        (p : ℂ) * ρ₁ q₁ q₂ := by
      have hpur := congr_fun (congr_fun (ptraceLeft_purificationProj h₁.1) q₁) q₂
      simp only [ptraceLeft, proj, vecMulVec_apply, Pi.star_apply] at hpur
      rw [← hpur, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; rw [← hsq1]; ring
    have ht2 : ∑ r : α, ((Real.sqrt (1 - p) : ℂ) * ψ₂ (r, q₁)) *
          star ((Real.sqrt (1 - p) : ℂ) * ψ₂ (r, q₂)) =
        ((1 - p : ℝ) : ℂ) * ρ₂ q₁ q₂ := by
      have hpur := congr_fun (congr_fun (ptraceLeft_purificationProj h₂.1) q₁) q₂
      simp only [ptraceLeft, proj, vecMulVec_apply, Pi.star_apply] at hpur
      rw [← hpur, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; rw [← hsq2]; ring
    rw [ht1, ht2]
  have hpinch_eq : (fun x y : Fin 2 × α => if x.1 = y.1 then ptraceRight (proj Ψ) x y else 0) =
      (fun x y : Fin 2 × α =>
        if x.1 = y.1 then
          if x.1 = 0 then (p : ℂ) * ρ₁ᵀ x.2 y.2 else ((1 - p : ℝ) : ℂ) * ρ₂ᵀ x.2 y.2
        else 0) := by
    ext x y
    by_cases hxy : x.1 = y.1
    · simp only [hxy, ↓reduceIte]
      by_cases hy0 : y.1 = 0
      · have hx0 : x.1 = 0 := hxy.trans hy0
        simp only [hy0, ↓reduceIte, ptraceRight, proj, vecMulVec_apply, Pi.star_apply, Ψ, hx0]
        have hpur := congr_fun (congr_fun (ptraceRight_purificationProj h₁.1) x.2) y.2
        simp only [ptraceRight, proj, vecMulVec_apply, Pi.star_apply] at hpur
        rw [← hpur, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; rw [← hsq1]; ring
      · have hx0 : x.1 ≠ 0 := by rwa [hxy]
        simp only [hy0, ↓reduceIte, ptraceRight, proj, vecMulVec_apply, Pi.star_apply, Ψ, hx0]
        have hpur := congr_fun (congr_fun (ptraceRight_purificationProj h₂.1) x.2) y.2
        simp only [ptraceRight, proj, vecMulVec_apply, Pi.star_apply] at hpur
        rw [← hpur, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; rw [← hsq2]; ring
    · simp [hxy]
  have hR_psd : (ptraceRight (proj Ψ)).PosSemidef := ptraceRight_proj_posSemidef Ψ
  have h₁T : IsDensity ρ₁ᵀ := by
    refine ⟨?_, by simp [Matrix.trace_transpose, h₁.2]⟩
    rw [← ptraceRight_purificationProj h₁.1]
    exact ptraceRight_proj_posSemidef ψ₁
  have h₂T : IsDensity ρ₂ᵀ := by
    refine ⟨?_, by simp [Matrix.trace_transpose, h₂.2]⟩
    rw [← ptraceRight_purificationProj h₂.1]
    exact ptraceRight_proj_posSemidef ψ₂
  let M_pinch : Matrix (Fin 2 × α) (Fin 2 × α) ℂ :=
    fun x y => if x.1 = y.1 then ptraceRight (proj Ψ) x y else 0
  let M_block : Matrix (Fin 2 × α) (Fin 2 × α) ℂ :=
    fun x y => if x.1 = y.1 then
      if x.1 = 0 then (p : ℂ) * ρ₁ᵀ x.2 y.2 else ((1 - p : ℝ) : ℂ) * ρ₂ᵀ x.2 y.2
    else 0
  have hpinch_eq' : M_pinch = M_block := hpinch_eq
  calc entropy ((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂)
      = entropy (ptraceLeft (proj Ψ)) := by rw [hleft]
    _ = entropy (ptraceRight (proj Ψ)) := entropy_ptraceLeft_eq_ptraceRight_proj Ψ
    _ ≤ entropy M_pinch := entropy_le_pinch hR_psd
    _ = entropy M_block := by rw [hpinch_eq']
    _ = p * entropy ρ₁ᵀ + (1 - p) * entropy ρ₂ᵀ + binEntropy2 p :=
          entropy_block_diag h₁T h₂T hp0 hp1
    _ = p * entropy ρ₁ + (1 - p) * entropy ρ₂ + binEntropy2 p := by
          rw [entropy_transpose_herm h₁.1.isHermitian, entropy_transpose_herm h₂.1.isHermitian]

private lemma ptraceLeft_posSemidef {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : Matrix (α × β) (α × β) ℂ} (hR : R.PosSemidef) :
    (ptraceLeft R).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, ptraceLeft, star_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := congr_fun (congr_fun hR.1.eq (a, i)) (a, j)
    simpa [Matrix.conjTranspose_apply] using this
  · have hsum : star x ⬝ᵥ (ptraceLeft R *ᵥ x) =
        ∑ a : α, star (fun p : α × β => if p.1 = a then x p.2 else 0) ⬝ᵥ
          (R *ᵥ (fun p : α × β => if p.1 = a then x p.2 else 0)) := by
      simp only [dotProduct, mulVec, ptraceLeft, Finset.mul_sum, Finset.sum_mul,
        Pi.star_apply, Fintype.sum_prod_type]
      trans ∑ a : α, ∑ b₁ : β, ∑ b₂ : β, star (x b₁) * R (a, b₁) (a, b₂) * x b₂
      · calc ∑ b₁ : β, ∑ b₂ : β, ∑ a : α, star (x b₁) * (R (a, b₁) (a, b₂) * x b₂)
            = ∑ b₁ : β, ∑ a : α, ∑ b₂ : β, star (x b₁) * (R (a, b₁) (a, b₂) * x b₂) :=
                Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
          _ = ∑ a : α, ∑ b₁ : β, ∑ b₂ : β, star (x b₁) * (R (a, b₁) (a, b₂) * x b₂) :=
                Finset.sum_comm
          _ = ∑ a : α, ∑ b₁ : β, ∑ b₂ : β, star (x b₁) * R (a, b₁) (a, b₂) * x b₂ :=
                Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b₁ _ =>
                  Finset.sum_congr rfl fun b₂ _ => by ring
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_eq_single a]
          · simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun b₂ _ => by ring
          · intro a₂ _ ha₂; simp [ha₂]
          · intro h; exact absurd (Finset.mem_univ a) h
        · intro a₁ _ ha₁; simp [ha₁]
        · intro h; exact absurd (Finset.mem_univ a) h
    rw [hsum]
    refine Finset.sum_nonneg fun a _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hR).2 _

private lemma trace_ptraceLeft {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (R : Matrix (α × β) (α × β) ℂ) :
    (ptraceLeft R).trace = R.trace := by
  simp only [Matrix.trace, Matrix.diag, ptraceLeft, Fintype.sum_prod_type]
  exact Finset.sum_comm

private lemma binEntropy2_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binEntropy2 p ≤ 1 := by
  have hconc := Real.concaveOn_negMulLog.2 hp0 (sub_nonneg.mpr hp1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hhalf : (1 / 2 : ℝ) * p + (1 / 2 : ℝ) * (1 - p) = 1 / 2 := by ring
  rw [hhalf] at hconc
  have hnml : Real.negMulLog (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
    simp only [Real.negMulLog, one_div, Real.log_inv]; ring
  rw [hnml] at hconc
  have hbin : Real.binEntropy p ≤ Real.log 2 := by
    unfold Real.binEntropy
    simp only [Real.negMulLog, Real.log_inv] at hconc ⊢
    linarith
  unfold binEntropy2
  exact (div_le_one (Real.log_pos one_lt_two)).mpr hbin

private lemma bound_left {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (φ : α × β → ℂ) (hφ : IsUnitVec φ) (ρ : Matrix (α × β) (α × β) ℂ) (hρ : IsDensity ρ)
    (ε : ℝ) (hfid : 1 - ε ≤ expect φ ρ) (hε : ε < 1 / 72) :
    |entropy (ptraceLeft (proj φ)) - entropy (ptraceLeft ρ)| ≤
      2 * Real.sqrt (2 * ε) * Real.logb 2 (Fintype.card β) + 2 := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  have hne : Nonempty (α × β) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have htr : ρ.trace = 0 := by simp [Matrix.trace]
    rw [hρ.2] at htr; exact one_ne_zero htr
  have hneβ : Nonempty β := ⟨(Classical.arbitrary (α × β)).2⟩
  have hlogd_nn : 0 ≤ Real.logb 2 (Fintype.card β) := by
    unfold Real.logb
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := β)))
      (le_of_lt (Real.log_pos one_lt_two))
  -- Spectral weights w k = |⟨v_k | φ⟩|^2
  let w : α × β → ℝ := fun k => Complex.normSq (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ φ)
  have hw_nn : ∀ k, 0 ≤ w k := fun k => Complex.normSq_nonneg _
  have hw_sum : ∑ k : α × β, w k = 1 := by
    have h1 : ∑ k : α × β, (w k : ℂ) = star φ ⬝ᵥ φ := by
      have hU : ∑ k : α × β, proj (hH.eigenvectorBasis k).ofLp = 1 := by
        ext i j
        have := congr_fun (congr_fun (Unitary.coe_mul_star_self hH.eigenvectorUnitary) i) j
        simpa [Matrix.sum_apply, proj, vecMulVec_apply, Matrix.mul_apply, Matrix.star_apply,
          Matrix.IsHermitian.eigenvectorUnitary_apply] using this
      have h2 : star φ ⬝ᵥ ((∑ k : α × β, proj (hH.eigenvectorBasis k).ofLp) *ᵥ φ) =
          ∑ k : α × β, (w k : ℂ) := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [proj_mulVec, dotProduct_smul, smul_eq_mul]
        have hconj : star φ ⬝ᵥ (hH.eigenvectorBasis k).ofLp =
            star (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ φ) := by
          simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hns : (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ φ) *
            (starRingEnd ℂ) (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ φ) = (w k : ℂ) :=
          Complex.mul_conj (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ φ)
        rw [hconj, Complex.star_def, ← hns]
      rw [← h2, hU, Matrix.one_mulVec]
    have hre := congr_arg Complex.re h1
    rw [hφ, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  have hexpect_eq : expect φ ρ = ∑ k : α × β, hH.eigenvalues k * w k := by
    unfold expect
    conv_lhs => rw [spectral_sum hH]
    have h1 : star φ ⬝ᵥ ((∑ k : α × β, (hH.eigenvalues k : ℂ) •
          proj (hH.eigenvectorBasis k).ofLp) *ᵥ φ) =
        ∑ k : α × β, ((hH.eigenvalues k * w k : ℝ) : ℂ) := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_mulVec, proj_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]
      have hconj : star φ ⬝ᵥ (hH.eigenvectorBasis k).ofLp =
          star (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ φ) := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hconj]
      have hns : (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ φ) *
          star (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ φ) = (w k : ℂ) := by
        simpa [w, Complex.star_def] using Complex.mul_conj (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ φ)
      rw [Complex.ofReal_mul, ← hns]
    rw [h1, ← Complex.ofReal_sum, Complex.ofReal_re]
  -- Pick maximal eigenvalue index k₀
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  set lam : ℝ := hH.eigenvalues k₀
  set φmax : α × β → ℂ := (hH.eigenvectorBasis k₀).ofLp
  have hφmax_unit : IsUnitVec φmax := by
    unfold IsUnitVec; simpa [φmax] using eigenvector_orthonormal hH k₀ k₀
  have hlam_sum : ∑ k : α × β, hH.eigenvalues k = 1 := by
    rw [sum_eigenvalues_eq_trace_re hH, hρ.2]; simp
  have hlam_le1 : lam ≤ 1 := by
    rw [← hlam_sum]
    exact Finset.single_le_sum (fun k _ => hρ.1.eigenvalues_nonneg k) (Finset.mem_univ k₀)
  have hexpect_le_lam : expect φ ρ ≤ lam := by
    rw [hexpect_eq]
    calc ∑ k : α × β, hH.eigenvalues k * w k
        ≤ ∑ k : α × β, lam * w k :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hk₀ k (Finset.mem_univ k)) (hw_nn k)
      _ = lam * ∑ k : α × β, w k := by rw [← Finset.mul_sum]
      _ = lam := by rw [hw_sum, mul_one]
  set ε' : ℝ := 1 - lam
  have hε'_nn : 0 ≤ ε' := sub_nonneg.mpr hlam_le1
  have hε'_le : ε' ≤ ε := by linarith
  have hε_nn : 0 ≤ ε := le_trans hε'_nn hε'_le
  -- Tight overlap bound: 1 - ε ≤ overlapSq φ φmax
  have hov_eq : overlapSq φ φmax = w k₀ := by
    unfold overlapSq
    have hconj : star φ ⬝ᵥ φmax = star (star φmax ⬝ᵥ φ) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hconj, Complex.star_def, Complex.normSq_conj]
  have hov_ge : 1 - ε ≤ overlapSq φ φmax := by
    have hrem : ∑ k ∈ Finset.univ.erase k₀, hH.eigenvalues k * w k ≤
        ε' * (1 - w k₀) := by
      have hlam_rem : ∑ k ∈ Finset.univ.erase k₀, hH.eigenvalues k = ε' := by
        have := Finset.add_sum_erase Finset.univ hH.eigenvalues (Finset.mem_univ k₀)
        linarith
      have hw_rem : ∑ k ∈ Finset.univ.erase k₀, w k = 1 - w k₀ := by
        have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ k₀)
        linarith
      have hle_sum : ∀ k ∈ Finset.univ.erase k₀, hH.eigenvalues k ≤ ε' := fun k hk => by
        rw [← hlam_rem]
        exact Finset.single_le_sum (fun j _ => hρ.1.eigenvalues_nonneg j) hk
      calc ∑ k ∈ Finset.univ.erase k₀, hH.eigenvalues k * w k
          ≤ ∑ k ∈ Finset.univ.erase k₀, ε' * w k :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hle_sum k hk) (hw_nn k)
        _ = ε' * ∑ k ∈ Finset.univ.erase k₀, w k := by rw [← Finset.mul_sum]
        _ = ε' * (1 - w k₀) := by rw [hw_rem]
    have hexp_bound : expect φ ρ ≤ (1 - ε') * w k₀ + ε' * (1 - w k₀) := by
      rw [hexpect_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      have : lam = 1 - ε' := by simp [ε']
      linarith
    rw [hov_eq]
    nlinarith
  -- Apply Lemma 1 to φ and φmax with parameter ε < 1/72 < 1/36
  have hL1 := QCapNoEncoding.lemma_1 φ φmax hφ hφmax_unit ε hov_ge (by linarith)
  -- Bound |entropy (ptraceLeft ρ) - entropy (ptraceLeft (proj φmax))| ≤ ε * log₂ d + 1
  have hdiff_max : |entropy (ptraceLeft (proj φmax)) - entropy (ptraceLeft ρ)| ≤
      ε * Real.logb 2 (Fintype.card β) + 1 := by
    set R : Matrix (α × β) (α × β) ℂ :=
      ∑ k ∈ Finset.univ.erase k₀, (hH.eigenvalues k : ℂ) • proj (hH.eigenvectorBasis k).ofLp
    have hρ_decomp : ρ = ((1 - ε' : ℝ) : ℂ) • proj φmax + R := by
      have : 1 - ε' = lam := by simp [ε']
      rw [this, spectral_sum hH, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    by_cases hε'0 : ε' = 0
    · have hR0 : R = 0 := by
        have hlam_rem : ∑ k ∈ Finset.univ.erase k₀, hH.eigenvalues k = 0 := by
          have := Finset.add_sum_erase Finset.univ hH.eigenvalues (Finset.mem_univ k₀)
          linarith
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk0 : hH.eigenvalues k = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hρ.1.eigenvalues_nonneg j)).mp hlam_rem k hk
        simp [hk0]
      have hρ_eq : ρ = proj φmax := by rw [hρ_decomp, hε'0, hR0]; simp
      rw [hρ_eq, sub_self, abs_zero]
      have : 0 ≤ ε * Real.logb 2 (Fintype.card β) := mul_nonneg hε_nn hlogd_nn
      linarith
    · have hε'_pos : 0 < ε' := lt_of_le_of_ne hε'_nn (Ne.symm hε'0)
      have hε'_le1 : ε' ≤ 1 := by linarith
      have hR_psd : R.PosSemidef :=
        posSemidef_sum _ _ fun k _ => real_smul_posSemidef (proj_posSemidef _) (hρ.1.eigenvalues_nonneg k)
      have hR_tr : R.trace = (ε' : ℂ) := by
        have h1 := congr_arg Matrix.trace hρ_decomp
        rw [hρ.2, Matrix.trace_add, Matrix.trace_smul, trace_proj, hφmax_unit] at h1
        simp only [smul_eq_mul, mul_one, Complex.ofReal_sub, Complex.ofReal_one] at h1
        linear_combination -h1
      set ρ' : Matrix (α × β) (α × β) ℂ := ((ε'⁻¹ : ℝ) : ℂ) • R
      have hρ'_dens : IsDensity ρ' := by
        refine ⟨real_smul_posSemidef hR_psd (inv_nonneg.mpr hε'_nn), ?_⟩
        rw [Matrix.trace_smul, hR_tr, smul_eq_mul, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (ne_of_gt hε'_pos), Complex.ofReal_one]
      have hL_decomp : ptraceLeft ρ =
          (ε' : ℂ) • ptraceLeft ρ' + ((1 - ε' : ℝ) : ℂ) • ptraceLeft (proj φmax) := by
        ext b₁ b₂
        have h1 : ∀ a : α, ρ (a, b₁) (a, b₂) =
            (ε' : ℂ) * ρ' (a, b₁) (a, b₂) + ((1 - ε' : ℝ) : ℂ) * proj φmax (a, b₁) (a, b₂) := by
          intro a
          have h2 := congr_fun (congr_fun hρ_decomp (a, b₁)) (a, b₂)
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ρ'] at h2 ⊢
          have hinv : (ε' : ℂ) * (((ε'⁻¹ : ℝ) : ℂ) * R (a, b₁) (a, b₂)) = R (a, b₁) (a, b₂) := by
            rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hε'_pos),
              Complex.ofReal_one, one_mul]
          rw [hinv, h2, add_comm]
        simp only [ptraceLeft, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h1,
          Finset.sum_add_distrib, Finset.mul_sum]
      have hL1_dens : IsDensity (ptraceLeft ρ') :=
        ⟨ptraceLeft_posSemidef hρ'_dens.1, by rw [trace_ptraceLeft, hρ'_dens.2]⟩
      have hL2_dens : IsDensity (ptraceLeft (proj φmax)) :=
        ⟨ptraceLeft_posSemidef (proj_posSemidef φmax), by rw [trace_ptraceLeft, trace_proj, hφmax_unit]⟩
      have hlow := entropy_concave hL1_dens.1 hL2_dens.1 hε'_nn hε'_le1
      have hhigh := entropy_convex_upper hL1_dens hL2_dens hε'_nn hε'_le1
      rw [← hL_decomp] at hlow hhigh
      have hS1_nn := entropy_nonneg hL1_dens
      have hS1_le := entropy_le_logb_card hL1_dens
      have hS2_nn := entropy_nonneg hL2_dens
      have hS2_le := entropy_le_logb_card hL2_dens
      have hH2 := binEntropy2_le_one hε'_nn hε'_le1
      have hε'log : ε' * Real.logb 2 (Fintype.card β) ≤ ε * Real.logb 2 (Fintype.card β) :=
        mul_le_mul_of_nonneg_right hε'_le hlogd_nn
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  -- Combine: 2 √ε + ε ≤ 2 √(2ε) for 0 ≤ ε < 1/72
  have hcoef : 2 * Real.sqrt ε + ε ≤ 2 * Real.sqrt (2 * ε) := by
    have hsqrt_le : Real.sqrt ε ≤ 1 / 6 := by
      rw [show (1 / 6 : ℝ) = Real.sqrt (1 / 36) by
        rw [show (1 / 36 : ℝ) = (1 / 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hε_le : ε ≤ (1 / 6 : ℝ) * Real.sqrt ε := by
      have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_nn
      nlinarith [Real.sqrt_nonneg ε]
    have h13 : (13 / 6 : ℝ) ≤ 2 * Real.sqrt 2 := by
      have hsq : ((13 / 6 : ℝ)) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hprod : Real.sqrt (2 * ε) = Real.sqrt 2 * Real.sqrt ε :=
      Real.sqrt_mul (by norm_num) ε
    rw [hprod]
    nlinarith [Real.sqrt_nonneg ε]
  have htri : |entropy (ptraceLeft (proj φ)) - entropy (ptraceLeft ρ)| ≤
      |entropy (ptraceLeft (proj φ)) - entropy (ptraceLeft (proj φmax))| +
      |entropy (ptraceLeft (proj φmax)) - entropy (ptraceLeft ρ)| := by
    have := abs_add_le
      (entropy (ptraceLeft (proj φ)) - entropy (ptraceLeft (proj φmax)))
      (entropy (ptraceLeft (proj φmax)) - entropy (ptraceLeft ρ))
    simpa [sub_add_sub_cancel] using this
  have hmul : (2 * Real.sqrt ε + ε) * Real.logb 2 (Fintype.card β) ≤
      2 * Real.sqrt (2 * ε) * Real.logb 2 (Fintype.card β) :=
    mul_le_mul_of_nonneg_right hcoef hlogd_nn
  linarith

end Lemma2Proof

open Lemma2Proof in
theorem solution {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (φ : α × β → ℂ) (hφ : IsUnitVec φ) (ρ : Matrix (α × β) (α × β) ℂ) (hρ : IsDensity ρ)
    (ε : ℝ) (hfid : 1 - ε ≤ expect φ ρ) (hε : ε < 1 / 72) :
    |entropy (ptraceLeft (proj φ)) - entropy (ptraceLeft ρ)| ≤
        2 * Real.sqrt (2 * ε) * Real.logb 2 (Fintype.card β) + 2 ∧
      |entropy (ptraceRight (proj φ)) - entropy (ptraceRight ρ)| ≤
        2 * Real.sqrt (2 * ε) * Real.logb 2 (Fintype.card α) + 2 ∧
      |entropy (ptraceLeft ρ) - entropy (ptraceRight ρ)| ≤
        4 * Real.sqrt (2 * ε) * Real.logb 2 (max (Fintype.card α) (Fintype.card β)) + 4 := by
  have h1 := bound_left φ hφ ρ hρ ε hfid hε
  -- Swap α and β to derive bound for ptraceRight
  let φ' : β × α → ℂ := fun p => φ (p.2, p.1)
  let ρ' : Matrix (β × α) (β × α) ℂ :=
    Matrix.reindex (Equiv.prodComm α β) (Equiv.prodComm α β) ρ
  have hφ' : IsUnitVec φ' := by
    unfold IsUnitVec
    simp only [φ', dotProduct, Pi.star_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simpa [IsUnitVec, dotProduct, Fintype.sum_prod_type] using hφ
  have hρ' : IsDensity ρ' := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
        have := congr_fun (congr_fun hρ.1.isHermitian.eq (a₁, b₁)) (a₂, b₂)
        simpa [ρ', Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using this
      · have hq : star x ⬝ᵥ (ρ' *ᵥ x) =
            star (fun p : α × β => x (p.2, p.1)) ⬝ᵥ (ρ *ᵥ (fun p : α × β => x (p.2, p.1))) := by
          simp only [dotProduct, mulVec, ρ', Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Pi.star_apply,
            Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
          congr 1; exact Finset.sum_comm
        rw [hq]
        exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ.1).2 _
    · simp only [Matrix.trace, Matrix.diag, ρ', Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      simpa [Matrix.trace, Matrix.diag, Fintype.sum_prod_type] using hρ.2
  have hfid' : 1 - ε ≤ expect φ' ρ' := by
    have heq : expect φ' ρ' = expect φ ρ := by
      unfold expect
      congr 1
      simp only [dotProduct, mulVec, φ', ρ', Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Pi.star_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
      congr 1; exact Finset.sum_comm
    rwa [heq]
  have h2_raw := bound_left φ' hφ' ρ' hρ' ε hfid' hε
  have hLφ' : ptraceLeft (proj φ') = ptraceRight (proj φ) := by
    ext a₁ a₂; simp [ptraceLeft, ptraceRight, proj, vecMulVec_apply, φ']
  have hLρ' : ptraceLeft ρ' = ptraceRight ρ := by
    ext a₁ a₂; simp [ptraceLeft, ptraceRight, ρ', Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hLφ', hLρ'] at h2_raw
  refine ⟨h1, h2_raw, ?_⟩
  -- Part 3: triangle inequality with S(ptraceLeft (proj φ)) = S(ptraceRight (proj φ))
  have hpure := entropy_ptraceLeft_eq_ptraceRight_proj φ
  have hne : Nonempty (α × β) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have htr : ρ.trace = 0 := by simp [Matrix.trace]
    rw [hρ.2] at htr; exact one_ne_zero htr
  have hneα : Nonempty α := ⟨(Classical.arbitrary (α × β)).1⟩
  have hneβ : Nonempty β := ⟨(Classical.arbitrary (α × β)).2⟩
  have hlogα : Real.logb 2 (Fintype.card α) ≤
      Real.logb 2 (max (Fintype.card α) (Fintype.card β) : ℕ) := by
    unfold Real.logb
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (Real.log_pos one_lt_two))
    exact Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (by exact_mod_cast le_max_left _ _)
  have hlogβ : Real.logb 2 (Fintype.card β) ≤
      Real.logb 2 (max (Fintype.card α) (Fintype.card β) : ℕ) := by
    unfold Real.logb
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (Real.log_pos one_lt_two))
    exact Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (by exact_mod_cast le_max_right _ _)
  have htri : |entropy (ptraceLeft ρ) - entropy (ptraceRight ρ)| ≤
      |entropy (ptraceLeft (proj φ)) - entropy (ptraceLeft ρ)| +
      |entropy (ptraceRight (proj φ)) - entropy (ptraceRight ρ)| := by
    have hsub : entropy (ptraceLeft ρ) - entropy (ptraceRight ρ) =
        -(entropy (ptraceLeft (proj φ)) - entropy (ptraceLeft ρ)) +
        (entropy (ptraceRight (proj φ)) - entropy (ptraceRight ρ)) := by linarith
    rw [hsub]
    calc |-(entropy (ptraceLeft (proj φ)) - entropy (ptraceLeft ρ)) +
          (entropy (ptraceRight (proj φ)) - entropy (ptraceRight ρ))|
        ≤ |-(entropy (ptraceLeft (proj φ)) - entropy (ptraceLeft ρ))| +
          |entropy (ptraceRight (proj φ)) - entropy (ptraceRight ρ)| := abs_add_le _ _
      _ = |entropy (ptraceLeft (proj φ)) - entropy (ptraceLeft ρ)| +
          |entropy (ptraceRight (proj φ)) - entropy (ptraceRight ρ)| := by rw [abs_neg]
  have hcoef_nn : 0 ≤ 2 * Real.sqrt (2 * ε) := by positivity
  have hm1 : 2 * Real.sqrt (2 * ε) * Real.logb 2 (Fintype.card β) ≤
      2 * Real.sqrt (2 * ε) * Real.logb 2 (max (Fintype.card α) (Fintype.card β) : ℕ) :=
    mul_le_mul_of_nonneg_left hlogβ hcoef_nn
  have hm2 : 2 * Real.sqrt (2 * ε) * Real.logb 2 (Fintype.card α) ≤
      2 * Real.sqrt (2 * ε) * Real.logb 2 (max (Fintype.card α) (Fintype.card β) : ℕ) :=
    mul_le_mul_of_nonneg_left hlogα hcoef_nn
  have hcast : ((max (Fintype.card α) (Fintype.card β) : ℕ) : ℝ) =
      max (Fintype.card α : ℝ) (Fintype.card β : ℝ) := by push_cast; rfl
  rw [hcast] at hm1 hm2
  linarith
