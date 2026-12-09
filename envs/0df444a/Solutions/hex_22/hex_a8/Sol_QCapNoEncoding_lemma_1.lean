-- Prove2me | solution 1 for QCapNoEncoding.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-09T17:37:19.623931+00:00
-- url     : https://prove2.me/submissions/96c91e76-7e7b-4330-9a02-1bcb0979706b

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic

open Matrix
open scoped ComplexOrder

open BNSNoisyChannel QCapNoEncoding

namespace Lemma1Proof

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
    rw [hM.cfc_eq]
    rfl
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
    · rw [Matrix.mul_smul, proj_mul_proj, hu k hk k hk]
      simp [proj]
    · intro l hl hlk
      rw [Matrix.mul_smul, proj_mul_proj, hu k hk l hl]
      simp [Ne.symm hlk]
    · intro h; exact absurd hk h
  have hPrestM : (1 - ∑ k ∈ s, proj (u k)) * M = 0 := by
    rw [sub_mul, one_mul, Finset.sum_mul]
    have hsum : ∑ k ∈ s, proj (u k) * M = M :=
      Finset.sum_congr rfl fun k hk => hPkM k hk
    rw [hsum, sub_self]
  let U : Matrix ι ι ℂ := hMH.eigenvectorUnitary
  have hU_mul_star : U * (star hMH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_mul_star_self hMH.eigenvectorUnitary
  have hU_star_mul : (star hMH.eigenvectorUnitary : Matrix ι ι ℂ) * U = 1 :=
    Unitary.coe_star_mul_self hMH.eigenvectorUnitary
  have heig : ∀ j : ι,
      cfc f M *ᵥ (hMH.eigenvectorBasis j).ofLp = N *ᵥ (hMH.eigenvectorBasis j).ofLp := by
    intro j
    set v : ι → ℂ := (hMH.eigenvectorBasis j).ofLp
    set lam : ℝ := hMH.eigenvalues j
    have hv_eig : M *ᵥ v = (lam : ℂ) • v := by
      simpa [v, lam, Complex.real_smul] using hMH.mulVec_eigenvectorBasis j
    have hcfc_v : cfc f M *ᵥ v = (f lam : ℂ) • v := by
      rw [cfc_spectral_sum hMH f, Matrix.sum_mulVec]
      rw [Finset.sum_eq_single j]
      · rw [Matrix.smul_mulVec, proj_mulVec, eigenvector_orthonormal hMH j j]
        simp [v, lam]
      · intro l _ hlj
        rw [Matrix.smul_mulVec, proj_mulVec, eigenvector_orthonormal hMH l j]
        simp [hlj]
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
  have hnn : 0 ≤ hH.eigenvalues k := hρ.1.eigenvalues_nonneg k
  have hsum : ∑ i : ι, hH.eigenvalues i = 1 := by
    rw [sum_eigenvalues_eq_trace_re hH, hρ.2]; simp
  have hle1 : hH.eigenvalues k ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ => hρ.1.eigenvalues_nonneg i) (Finset.mem_univ k)
  exact Real.negMulLog_nonneg hnn hle1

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
  -- Jensen's inequality for concave Real.negMulLog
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
        refine Finset.sum_congr rfl fun y _ => ?_
        refine Finset.sum_congr rfl fun z _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        refine Finset.sum_congr rfl fun x _ => by ring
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
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun y _ => by ring
  unfold entropy
  rw [hdecomp, cfc_of_orthonormal_expansion Finset.univ hρ.eigenvalues v hv_ortho
    Real.negMulLog Real.negMulLog_zero, Matrix.trace_sum]
  have htr : (∑ k : ι, ((Real.negMulLog (hρ.eigenvalues k) : ℂ) • proj (v k)).trace) =
      ∑ k : ι, (Real.negMulLog (hρ.eigenvalues k) : ℂ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_smul, trace_proj, hv_ortho k (Finset.mem_univ k) k (Finset.mem_univ k)]
    simp
  rw [htr, ← Complex.ofReal_sum, Complex.ofReal_re, ← entropy_eq_sum_eigenvalues hρ]
  rfl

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
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun y _ => by ring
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
      rw [Complex.ofReal_mul, ← hns]
      ring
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
      have hre := congr_arg Complex.re (h1.symm.trans h2)
      simpa using hre
    have hnn1 : 0 ≤ (star v ⬝ᵥ (ρ₁ *ᵥ v)).re := by
      have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h₁).2 v
      exact (Complex.nonneg_iff.mp h0).1
    have hnn2 : 0 ≤ (star v ⬝ᵥ (ρ₂ *ᵥ v)).re := by
      have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h₂).2 v
      exact (Complex.nonneg_iff.mp h0).1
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
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hsum (le_of_lt hlog2)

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
    have h := hM.conjTranspose_mul_mul_same Uᴴ
    simpa [Matrix.conjTranspose_conjTranspose] using h
  have hpinch : (fun p q : Fin 2 × α => if p.1 = q.1 then M p q else 0) =
      ((1 / 2 : ℝ) : ℂ) • M + ((1 - 1 / 2 : ℝ) : ℂ) • (U * M * Uᴴ) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have hmul : (U * M * Uᴴ) (i, a) (j, b) =
        (if i = 0 then (1 : ℂ) else -1) * M (i, a) (j, b) * (if j = 0 then (1 : ℂ) else -1) := by
      rw [hU_herm]
      simp [U, Matrix.mul_apply, Matrix.diagonal_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hmul]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hpinch]
  have hconc := entropy_concave hM hUMU_psd (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [entropy_conj_unitary hM.isHermitian hU_unit] at hconc
  linarith

private lemma negMulLog_mul_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a * b) = a * Real.negMulLog b + b * Real.negMulLog a := by
  by_cases ha0 : a = 0
  · simp [ha0]
  · by_cases hb0 : b = 0
    · simp [hb0]
    · simp only [Real.negMulLog]
      rw [Real.log_mul ha0 hb0]
      ring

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
          have heq : (k = l) ↔ (k.2 = l.2) := by
            constructor
            · intro h'; exact congr_arg Prod.snd h'
            · intro h'; exact Prod.ext hkl1 h'
          simpa [heq, dotProduct] using h
        · simp only [h0, ↓reduceIte]
          have h := eigenvector_orthonormal hH₂ k.2 l.2
          have heq : (k = l) ↔ (k.2 = l.2) := by
            constructor
            · intro h'; exact congr_arg Prod.snd h'
            · intro h'; exact Prod.ext hkl1 h'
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
          if xi = 0 ∧ yi = 0 then (p : ℂ) * ρ₁ xa ya else 0 from by
            simpa using h0,
        show (∑ a : α, ↑((1 - p) * hH₂.eigenvalues a) *
          ((if xi = 1 then (hH₂.eigenvectorBasis a).ofLp xa else 0) *
           star (if yi = 1 then (hH₂.eigenvectorBasis a).ofLp ya else 0))) =
          if xi = 1 ∧ yi = 1 then ((1 - p : ℝ) : ℂ) * ρ₂ xa ya else 0 from by
            simpa using h1]
    fin_cases xi <;> fin_cases yi <;> simp
  unfold entropy
  rw [hB_eq, cfc_of_orthonormal_expansion Finset.univ c u hu_ortho Real.negMulLog Real.negMulLog_zero,
    Matrix.trace_sum]
  have htr : (∑ k : Fin 2 × α, ((Real.negMulLog (c k) : ℂ) • proj (u k)).trace) =
      ((∑ k : Fin 2 × α, Real.negMulLog (c k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_smul, trace_proj, hu_ortho k (Finset.mem_univ k) k (Finset.mem_univ k)]
    simp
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
        negMulLog_mul_of_nonneg hp0 (h₁.1.eigenvalues_nonneg a)
      rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum1, one_mul]
    have hb : ∑ a : α, Real.negMulLog ((1 - p) * hH₂.eigenvalues a) =
        (1 - p) * (∑ a : α, Real.negMulLog (hH₂.eigenvalues a)) + Real.negMulLog (1 - p) := by
      have h := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) =>
        negMulLog_mul_of_nonneg (sub_nonneg.mpr hp1) (h₂.1.eigenvalues_nonneg a)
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
    rw [Matrix.trace_smul, trace_proj, hu k (Finset.mem_univ k) k (Finset.mem_univ k)]
    simp
  rw [htr, Complex.ofReal_re, ← entropy_eq_sum_eigenvalues hM]
  rfl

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
      rw [heig, hk]
      simp
    ext b
    have hre := congr_arg Complex.re hnorm
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
    have hterm : ∀ x : β, 0 ≤ (star ((Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) x) *
        (Aᴴ *ᵥ (hH.eigenvectorBasis k).ofLp) x).re := fun x => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
      exact Complex.normSq_nonneg _
    have hb0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hterm x)).mp hre b (Finset.mem_univ b)
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at hb0
    exact Complex.normSq_eq_zero.mp hb0
  have hw_ortho : ∀ k ∈ s, ∀ l ∈ s, star (w k) ⬝ᵥ w l = if k = l then 1 else 0 := by
    intro k hk l hl
    have hk_pos : 0 < hH.eigenvalues k := (Finset.mem_filter.mp hk).2
    have hl_pos : 0 < hH.eigenvalues l := (Finset.mem_filter.mp hl).2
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
      have hne : (Real.sqrt (hH.eigenvalues k) : ℂ) ≠ 0 := by
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hk_pos))
      rw [← hsq]
      field_simp [hne]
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
          have hle : hH.eigenvalues k ≤ 0 := not_lt.mp (fun h => hks (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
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
          rw [h1, hv0]
          simp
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
          rw [← hsq]
          field_simp [hne]
  unfold entropy
  rw [hAHA, cfc_of_orthonormal_expansion s hH.eigenvalues w hw_ortho Real.negMulLog
    Real.negMulLog_zero, Matrix.trace_sum]
  have htr : ∑ k ∈ s, ((Real.negMulLog (hH.eigenvalues k) : ℂ) • proj (w k)).trace =
      ((∑ k ∈ s, Real.negMulLog (hH.eigenvalues k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Matrix.trace_smul, trace_proj, hw_ortho k hk k hk]
    simp
  rw [htr, Complex.ofReal_re]
  have hsum_eq : ∑ k ∈ s, Real.negMulLog (hH.eigenvalues k) =
      ∑ k : α, Real.negMulLog (hH.eigenvalues k) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hks => ?_
    have hle : hH.eigenvalues k ≤ 0 :=
      not_lt.mp (fun h => hks (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
    have h0 : hH.eigenvalues k = 0 := le_antisymm hle (hAA_psd.eigenvalues_nonneg k)
    simp [h0]
  rw [hsum_eq, ← entropy_eq_sum_eigenvalues hH]
  rfl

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
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hρ.eigenvalues_nonneg k)]
      rfl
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
    simp only [Matrix.conjTranspose_apply] at this
    rw [this]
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
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hρ.eigenvalues_nonneg k)]
      rfl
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
    simp only [Matrix.conjTranspose_apply] at this
    rw [this, mul_comm]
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
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [← hsq1]; ring
    have ht2 : ∑ r : α, ((Real.sqrt (1 - p) : ℂ) * ψ₂ (r, q₁)) *
          star ((Real.sqrt (1 - p) : ℂ) * ψ₂ (r, q₂)) =
        ((1 - p : ℝ) : ℂ) * ρ₂ q₁ q₂ := by
      have hpur := congr_fun (congr_fun (ptraceLeft_purificationProj h₂.1) q₁) q₂
      simp only [ptraceLeft, proj, vecMulVec_apply, Pi.star_apply] at hpur
      rw [← hpur, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [← hsq2]; ring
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
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
        rw [← hsq1]; ring
      · have hx0 : x.1 ≠ 0 := by rwa [hxy]
        simp only [hy0, ↓reduceIte, ptraceRight, proj, vecMulVec_apply, Pi.star_apply, Ψ, hx0]
        have hpur := congr_fun (congr_fun (ptraceRight_purificationProj h₂.1) x.2) y.2
        simp only [ptraceRight, proj, vecMulVec_apply, Pi.star_apply] at hpur
        rw [← hpur, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
        rw [← hsq2]; ring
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

private lemma traceAbs_eq_sum_abs_eigenvalues {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    traceAbs M = ∑ k : ι, |hM.eigenvalues k| := by
  have hM2 : Mᴴ * M = ∑ k ∈ Finset.univ, (hM.eigenvalues k ^ 2 : ℂ) •
      proj (hM.eigenvectorBasis k).ofLp := by
    rw [hM.eq]
    conv_lhs => rw [spectral_sum hM]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, proj_mul_proj,
        eigenvector_orthonormal hM k k]
      simp only [↓reduceIte, one_smul]
      rw [sq]; rfl
    · intro l _ hlk
      rw [Matrix.smul_mul, Matrix.mul_smul, proj_mul_proj, eigenvector_orthonormal hM k l]
      simp [Ne.symm hlk]
    · intro h; exact absurd (Finset.mem_univ k) h
  unfold traceAbs
  have hc_cast : ∀ k : ι, (hM.eigenvalues k ^ 2 : ℂ) = ((hM.eigenvalues k ^ 2 : ℝ) : ℂ) :=
    fun k => by push_cast; rfl
  simp_rw [hc_cast] at hM2
  rw [hM2, cfc_of_orthonormal_expansion Finset.univ (fun k => hM.eigenvalues k ^ 2)
    (fun k => (hM.eigenvectorBasis k).ofLp)
    (fun k _ l _ => eigenvector_orthonormal hM k l) Real.sqrt Real.sqrt_zero, Matrix.trace_sum]
  have htr : ∑ k : ι, ((Real.sqrt (hM.eigenvalues k ^ 2) : ℂ) •
        proj (hM.eigenvectorBasis k).ofLp).trace =
      ((∑ k : ι, |hM.eigenvalues k| : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_smul, trace_proj, eigenvector_orthonormal hM k k, Real.sqrt_sq_eq_abs]
    simp
  rw [htr, Complex.ofReal_re]

private lemma afw_continuity {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ₁ ρ₂ : Matrix ι ι ℂ} (h₁ : IsDensity ρ₁) (h₂ : IsDensity ρ₂) :
    let T := traceAbs (ρ₁ - ρ₂) / 2
    |entropy ρ₁ - entropy ρ₂| ≤
      T * Real.logb 2 (Fintype.card ι) + (1 + T) * binEntropy2 (T / (1 + T)) := by
  intro T
  set Δ : Matrix ι ι ℂ := ρ₁ - ρ₂
  have hΔH : Δ.IsHermitian := h₁.1.isHermitian.sub h₂.1.isHermitian
  have hT_eq : T = (∑ k : ι, |hΔH.eigenvalues k|) / 2 := by
    change traceAbs Δ / 2 = _
    rw [traceAbs_eq_sum_abs_eigenvalues hΔH]
  have hT_nn : 0 ≤ T := by
    rw [hT_eq]
    exact div_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _) (by norm_num)
  by_cases hT0 : T = 0
  · have hall0 : ∀ k : ι, hΔH.eigenvalues k = 0 := by
      rw [hT_eq] at hT0
      have hsum0 : ∑ k : ι, |hΔH.eigenvalues k| = 0 := by linarith
      intro k
      exact abs_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg _)).mp hsum0 k (Finset.mem_univ k))
    have hΔ0 : Δ = 0 := by
      rw [spectral_sum hΔH]
      exact Finset.sum_eq_zero fun k _ => by simp [hall0 k]
    have hEq : ρ₁ = ρ₂ := sub_eq_zero.mp hΔ0
    simp [hEq, hT0, binEntropy2, Real.binEntropy]
  · have hT_pos : 0 < T := lt_of_le_of_ne hT_nn (Ne.symm hT0)
    set Δpos : Matrix ι ι ℂ := ∑ k : ι, ((max (hΔH.eigenvalues k) 0 : ℝ) : ℂ) •
      proj (hΔH.eigenvectorBasis k).ofLp
    set Δneg : Matrix ι ι ℂ := ∑ k : ι, ((max (-hΔH.eigenvalues k) 0 : ℝ) : ℂ) •
      proj (hΔH.eigenvectorBasis k).ofLp
    have hΔ_split : Δ = Δpos - Δneg := by
      rw [spectral_sum hΔH]
      simp only [Δpos, Δneg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← sub_smul, ← Complex.ofReal_sub]
      congr 2
      exact (max_zero_sub_max_neg_zero_eq_self (hΔH.eigenvalues k)).symm
    have hΔpos_psd : Δpos.PosSemidef :=
      posSemidef_sum _ _ fun k _ => real_smul_posSemidef (proj_posSemidef _) (le_max_right _ _)
    have hΔneg_psd : Δneg.PosSemidef :=
      posSemidef_sum _ _ fun k _ => real_smul_posSemidef (proj_posSemidef _) (le_max_right _ _)
    have htr_pos : Δpos.trace = ((∑ k : ι, max (hΔH.eigenvalues k) 0 : ℝ) : ℂ) := by
      rw [Matrix.trace_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.trace_smul, trace_proj, eigenvector_orthonormal hΔH k k]; simp
    have htr_neg : Δneg.trace = ((∑ k : ι, max (-hΔH.eigenvalues k) 0 : ℝ) : ℂ) := by
      rw [Matrix.trace_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.trace_smul, trace_proj, eigenvector_orthonormal hΔH k k]; simp
    have hsum_diff : ∑ k : ι, max (hΔH.eigenvalues k) 0 - ∑ k : ι, max (-hΔH.eigenvalues k) 0 = 0 := by
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ k : ι, max (hΔH.eigenvalues k) 0 - max (-hΔH.eigenvalues k) 0 = hΔH.eigenvalues k :=
        fun k => max_zero_sub_max_neg_zero_eq_self _
      simp_rw [h1]
      rw [sum_eigenvalues_eq_trace_re hΔH]
      simp [Δ, Matrix.trace_sub, h₁.2, h₂.2]
    have hsum_add : ∑ k : ι, max (hΔH.eigenvalues k) 0 + ∑ k : ι, max (-hΔH.eigenvalues k) 0 = 2 * T := by
      rw [← Finset.sum_add_distrib, hT_eq]
      have h1 : ∀ k : ι, max (hΔH.eigenvalues k) 0 + max (-hΔH.eigenvalues k) 0 = |hΔH.eigenvalues k| := by
        intro k
        rcases le_total (hΔH.eigenvalues k) 0 with hk | hk
        · rw [max_eq_right hk, max_eq_left (neg_nonneg.mpr hk), abs_of_nonpos hk, zero_add]
        · rw [max_eq_left hk, max_eq_right (neg_nonpos.mpr hk), abs_of_nonneg hk, add_zero]
      simp_rw [h1]; ring
    have hpos_T : ∑ k : ι, max (hΔH.eigenvalues k) 0 = T := by linarith
    have hneg_T : ∑ k : ι, max (-hΔH.eigenvalues k) 0 = T := by linarith
    set σpos : Matrix ι ι ℂ := ((T⁻¹ : ℝ) : ℂ) • Δpos
    set σneg : Matrix ι ι ℂ := ((T⁻¹ : ℝ) : ℂ) • Δneg
    have hσpos : IsDensity σpos := by
      refine ⟨real_smul_posSemidef hΔpos_psd (inv_nonneg.mpr hT_nn), ?_⟩
      rw [Matrix.trace_smul, htr_pos, hpos_T, smul_eq_mul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (ne_of_gt hT_pos), Complex.ofReal_one]
    have hσneg : IsDensity σneg := by
      refine ⟨real_smul_posSemidef hΔneg_psd (inv_nonneg.mpr hT_nn), ?_⟩
      rw [Matrix.trace_smul, htr_neg, hneg_T, smul_eq_mul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (ne_of_gt hT_pos), Complex.ofReal_one]
    set q : ℝ := T / (1 + T)
    have h1T_pos : 0 < 1 + T := by linarith
    have hq0 : 0 ≤ q := div_nonneg hT_nn (le_of_lt h1T_pos)
    have hq1 : q ≤ 1 := (div_le_one h1T_pos).mpr (by linarith)
    have h1mq : 1 - q = 1 / (1 + T) := by
      simp only [q]; field_simp [ne_of_gt h1T_pos]; ring
    have hmix : ((1 - q : ℝ) : ℂ) • ρ₁ + (q : ℂ) • σneg =
        ((1 - q : ℝ) : ℂ) • ρ₂ + (q : ℂ) • σpos := by
      have hqT : (q : ℂ) * ((T⁻¹ : ℝ) : ℂ) = ((1 - q : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        rw [h1mq]; simp only [q]; field_simp [ne_of_gt hT_pos, ne_of_gt h1T_pos]
      have hdiff : ρ₁ - ρ₂ = Δpos - Δneg := hΔ_split
      have h1 : ρ₁ + Δneg = ρ₂ + Δpos := by
        calc ρ₁ + Δneg = (ρ₁ - ρ₂) + ρ₂ + Δneg := by abel
          _ = (Δpos - Δneg) + ρ₂ + Δneg := by rw [hdiff]
          _ = ρ₂ + Δpos := by abel
      calc ((1 - q : ℝ) : ℂ) • ρ₁ + (q : ℂ) • σneg
          = ((1 - q : ℝ) : ℂ) • ρ₁ + ((q : ℂ) * ((T⁻¹ : ℝ) : ℂ)) • Δneg := by rw [smul_smul]
        _ = ((1 - q : ℝ) : ℂ) • (ρ₁ + Δneg) := by rw [hqT, smul_add]
        _ = ((1 - q : ℝ) : ℂ) • (ρ₂ + Δpos) := by rw [h1]
        _ = ((1 - q : ℝ) : ℂ) • ρ₂ + ((q : ℂ) * ((T⁻¹ : ℝ) : ℂ)) • Δpos := by rw [smul_add, hqT]
        _ = ((1 - q : ℝ) : ℂ) • ρ₂ + (q : ℂ) • σpos := by rw [smul_smul]
    have hbound1 : entropy ρ₁ - entropy ρ₂ ≤
        T * Real.logb 2 (Fintype.card ι) + (1 + T) * binEntropy2 q := by
      have hlow := entropy_concave hσneg.1 h₁.1 hq0 hq1
      have hhigh := entropy_convex_upper hσpos h₂ hq0 hq1
      rw [add_comm ((q : ℂ) • σneg), hmix, add_comm (((1 - q : ℝ) : ℂ) • ρ₂)] at hlow
      have hcomb : (1 - q) * entropy ρ₁ + q * entropy σneg ≤
          (1 - q) * entropy ρ₂ + q * entropy σpos + binEntropy2 q := by linarith
      have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt h1T_pos)
      have h1mq' : (1 + T) * (1 - q) = 1 := by
        rw [h1mq]; field_simp [ne_of_gt h1T_pos]
      have hq' : (1 + T) * q = T := by
        simp only [q]; field_simp [ne_of_gt h1T_pos]
      have hL : (1 + T) * ((1 - q) * entropy ρ₁ + q * entropy σneg) =
          entropy ρ₁ + T * entropy σneg := by
        calc _ = ((1 + T) * (1 - q)) * entropy ρ₁ + ((1 + T) * q) * entropy σneg := by ring
          _ = entropy ρ₁ + T * entropy σneg := by rw [h1mq', hq', one_mul]
      have hR : (1 + T) * ((1 - q) * entropy ρ₂ + q * entropy σpos + binEntropy2 q) =
          entropy ρ₂ + T * entropy σpos + (1 + T) * binEntropy2 q := by
        calc _ = ((1 + T) * (1 - q)) * entropy ρ₂ + ((1 + T) * q) * entropy σpos +
              (1 + T) * binEntropy2 q := by ring
          _ = entropy ρ₂ + T * entropy σpos + (1 + T) * binEntropy2 q := by rw [h1mq', hq', one_mul]
      rw [hL, hR] at hmul
      have hσpos_le := entropy_le_logb_card hσpos
      have hσneg_nn := entropy_nonneg hσneg
      nlinarith
    have hbound2 : entropy ρ₂ - entropy ρ₁ ≤
        T * Real.logb 2 (Fintype.card ι) + (1 + T) * binEntropy2 q := by
      have hlow := entropy_concave hσpos.1 h₂.1 hq0 hq1
      have hhigh := entropy_convex_upper hσneg h₁ hq0 hq1
      rw [add_comm ((q : ℂ) • σpos), ← hmix, add_comm (((1 - q : ℝ) : ℂ) • ρ₁)] at hlow
      have hcomb : (1 - q) * entropy ρ₂ + q * entropy σpos ≤
          (1 - q) * entropy ρ₁ + q * entropy σneg + binEntropy2 q := by linarith
      have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt h1T_pos)
      have h1mq' : (1 + T) * (1 - q) = 1 := by
        rw [h1mq]; field_simp [ne_of_gt h1T_pos]
      have hq' : (1 + T) * q = T := by
        simp only [q]; field_simp [ne_of_gt h1T_pos]
      have hL : (1 + T) * ((1 - q) * entropy ρ₂ + q * entropy σpos) =
          entropy ρ₂ + T * entropy σpos := by
        calc _ = ((1 + T) * (1 - q)) * entropy ρ₂ + ((1 + T) * q) * entropy σpos := by ring
          _ = entropy ρ₂ + T * entropy σpos := by rw [h1mq', hq', one_mul]
      have hR : (1 + T) * ((1 - q) * entropy ρ₁ + q * entropy σneg + binEntropy2 q) =
          entropy ρ₁ + T * entropy σneg + (1 + T) * binEntropy2 q := by
        calc _ = ((1 + T) * (1 - q)) * entropy ρ₁ + ((1 + T) * q) * entropy σneg +
              (1 + T) * binEntropy2 q := by ring
          _ = entropy ρ₁ + T * entropy σneg + (1 + T) * binEntropy2 q := by rw [h1mq', hq', one_mul]
      rw [hL, hR] at hmul
      have hσneg_le := entropy_le_logb_card hσneg
      have hσpos_nn := entropy_nonneg hσpos
      nlinarith
    exact abs_le.mpr ⟨by linarith, hbound1⟩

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

private lemma traceAbs_sub_le_trace_add {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    traceAbs (A - B) ≤ A.trace.re + B.trace.re := by
  have hH : (A - B).IsHermitian := hA.isHermitian.sub hB.isHermitian
  rw [traceAbs_eq_sum_abs_eigenvalues hH]
  have hstep : ∀ k : ι, |hH.eigenvalues k| ≤
      (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ (A *ᵥ (hH.eigenvectorBasis k).ofLp)).re +
      (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ (B *ᵥ (hH.eigenvectorBasis k).ofLp)).re := by
    intro k
    set v : ι → ℂ := (hH.eigenvectorBasis k).ofLp
    have hv : star v ⬝ᵥ v = 1 := by simpa [v] using eigenvector_orthonormal hH k k
    have heig : (A - B) *ᵥ v = (hH.eigenvalues k : ℂ) • v := by
      simpa [v, Complex.real_smul] using hH.mulVec_eigenvectorBasis k
    have hdiff : hH.eigenvalues k = (star v ⬝ᵥ (A *ᵥ v)).re - (star v ⬝ᵥ (B *ᵥ v)).re := by
      have h1 : star v ⬝ᵥ ((A - B) *ᵥ v) = (hH.eigenvalues k : ℂ) := by
        rw [heig, dotProduct_smul, hv, smul_eq_mul, mul_one]
      have h2 : star v ⬝ᵥ ((A - B) *ᵥ v) = star v ⬝ᵥ (A *ᵥ v) - star v ⬝ᵥ (B *ᵥ v) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]
      have hre := congr_arg Complex.re (h1.symm.trans h2)
      simpa using hre
    have ha : 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 v)).1
    have hb : 0 ≤ (star v ⬝ᵥ (B *ᵥ v)).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 v)).1
    rw [hdiff]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc ∑ k : ι, |hH.eigenvalues k|
      ≤ ∑ k : ι, ((star (hH.eigenvectorBasis k).ofLp ⬝ᵥ (A *ᵥ (hH.eigenvectorBasis k).ofLp)).re +
          (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ (B *ᵥ (hH.eigenvectorBasis k).ofLp)).re) :=
        Finset.sum_le_sum fun k _ => hstep k
    _ = A.trace.re + B.trace.re := by
        rw [Finset.sum_add_distrib, ← Complex.re_sum, ← Complex.re_sum,
          trace_eq_sum_eigenbasis hH A, trace_eq_sum_eigenbasis hH B]

private lemma traceAbs_ptraceLeft_le {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {X : Matrix (α × β) (α × β) ℂ} (hX : X.IsHermitian) :
    traceAbs (ptraceLeft X) ≤ traceAbs X := by
  set Xpos : Matrix (α × β) (α × β) ℂ := ∑ k : α × β, ((max (hX.eigenvalues k) 0 : ℝ) : ℂ) •
    proj (hX.eigenvectorBasis k).ofLp
  set Xneg : Matrix (α × β) (α × β) ℂ := ∑ k : α × β, ((max (-hX.eigenvalues k) 0 : ℝ) : ℂ) •
    proj (hX.eigenvectorBasis k).ofLp
  have hX_split : X = Xpos - Xneg := by
    rw [spectral_sum hX]
    simp only [Xpos, Xneg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_smul, ← Complex.ofReal_sub]
    congr 2
    exact (max_zero_sub_max_neg_zero_eq_self (hX.eigenvalues k)).symm
  have hXp : Xpos.PosSemidef :=
    posSemidef_sum _ _ fun k _ => real_smul_posSemidef (proj_posSemidef _) (le_max_right _ _)
  have hXn : Xneg.PosSemidef :=
    posSemidef_sum _ _ fun k _ => real_smul_posSemidef (proj_posSemidef _) (le_max_right _ _)
  have hLsub : ptraceLeft X = ptraceLeft Xpos - ptraceLeft Xneg := by
    ext i j; simp [hX_split, ptraceLeft, Finset.sum_sub_distrib]
  rw [hLsub]
  calc traceAbs (ptraceLeft Xpos - ptraceLeft Xneg)
      ≤ (ptraceLeft Xpos).trace.re + (ptraceLeft Xneg).trace.re :=
        traceAbs_sub_le_trace_add (ptraceLeft_posSemidef hXp) (ptraceLeft_posSemidef hXn)
    _ = Xpos.trace.re + Xneg.trace.re := by rw [trace_ptraceLeft, trace_ptraceLeft]
    _ = traceAbs X := by
        rw [traceAbs_eq_sum_abs_eigenvalues hX]
        have htrp : Xpos.trace.re = ∑ k : α × β, max (hX.eigenvalues k) 0 := by
          rw [Matrix.trace_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.trace_smul, trace_proj, eigenvector_orthonormal hX k k]; simp
        have htrn : Xneg.trace.re = ∑ k : α × β, max (-hX.eigenvalues k) 0 := by
          rw [Matrix.trace_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.trace_smul, trace_proj, eigenvector_orthonormal hX k k]; simp
        rw [htrp, htrn, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rcases le_total (hX.eigenvalues k) 0 with hk | hk
        · rw [max_eq_right hk, max_eq_left (neg_nonneg.mpr hk), abs_of_nonpos hk, zero_add]
        · rw [max_eq_left hk, max_eq_right (neg_nonpos.mpr hk), abs_of_nonneg hk, add_zero]

private lemma traceAbs_proj_sub_proj {ι : Type} [Fintype ι] [DecidableEq ι]
    {ψ φ : ι → ℂ} (hψ : IsUnitVec ψ) (hφ : IsUnitVec φ) :
    traceAbs (proj ψ - proj φ) = 2 * Real.sqrt (1 - overlapSq ψ φ) := by
  have hψ1 : star ψ ⬝ᵥ ψ = 1 := hψ
  have hφ1 : star φ ⬝ᵥ φ = 1 := hφ
  set c : ℂ := star ψ ⬝ᵥ φ
  have hc_conj : star φ ⬝ᵥ ψ = star c := by
    simp only [c, dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  set w : ι → ℂ := φ - c • ψ
  have hψw : star ψ ⬝ᵥ w = 0 := by
    simp [w, dotProduct_sub, dotProduct_smul, hψ1, c]
  have hwψ : star w ⬝ᵥ ψ = 0 := by
    have h := congr_arg star hψw
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero] at h ⊢
    exact Eq.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _) h
  have hww : star w ⬝ᵥ w = ((1 - overlapSq ψ φ : ℝ) : ℂ) := by
    have h1 : star w ⬝ᵥ w = star φ ⬝ᵥ φ - star c * c := by
      simp only [w, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, hψ1, mul_one, hc_conj]
      have hcp : star ψ ⬝ᵥ φ = c := rfl
      rw [hcp]; ring
    rw [h1, hφ1]
    have hns : star c * c = (overlapSq ψ φ : ℂ) := by
      unfold overlapSq
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    rw [hns]
    push_cast; ring
  have h1m_nn : 0 ≤ 1 - overlapSq ψ φ := by
    have hnn : 0 ≤ (star w ⬝ᵥ w).re := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    rw [hww, Complex.ofReal_re] at hnn
    exact hnn
  by_cases h0 : 1 - overlapSq ψ φ = 0
  · have hw0 : w = 0 := by
      rw [h0, Complex.ofReal_zero] at hww
      ext i
      have hre := congr_arg Complex.re hww
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
      have hterm : ∀ x : ι, 0 ≤ (star (w x) * w x).re := fun x => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        exact Complex.normSq_nonneg _
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hterm x)).mp hre i (Finset.mem_univ i)
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at hi0
      exact Complex.normSq_eq_zero.mp hi0
    have hφ_eq : φ = c • ψ := sub_eq_zero.mp hw0
    have hproj_eq : proj φ = proj ψ := by
      ext i j
      simp only [proj, vecMulVec_apply, hφ_eq, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
        star_mul']
      have hcc : c * star c = 1 := by
        have : Complex.normSq c = 1 := by unfold overlapSq at h0; linarith
        rw [Complex.star_def, Complex.mul_conj, this, Complex.ofReal_one]
      calc (c * ψ i) * (star c * star (ψ j)) = (c * star c) * (ψ i * star (ψ j)) := by ring
        _ = ψ i * star (ψ j) := by rw [hcc, one_mul]
    rw [hproj_eq, sub_self, h0, Real.sqrt_zero, mul_zero]
    unfold traceAbs
    simp
  · have h1m_pos : 0 < 1 - overlapSq ψ φ := lt_of_le_of_ne h1m_nn (Ne.symm h0)
    set s : ℝ := Real.sqrt (1 - overlapSq ψ φ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h1m_pos
    have hs_sq : (s : ℂ) * (s : ℂ) = ((1 - overlapSq ψ φ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1m_nn]
    let e : Fin 2 → ι → ℂ := fun k => if k = 0 then ψ else ((s⁻¹ : ℝ) : ℂ) • w
    have he_ortho : ∀ k ∈ (Finset.univ : Finset (Fin 2)), ∀ l ∈ (Finset.univ : Finset (Fin 2)),
        star (e k) ⬝ᵥ e l = if k = l then 1 else 0 := by
      intro k _ l _
      fin_cases k <;> fin_cases l
      · simp [e, hψ1]
      · simp [e, dotProduct_smul, hψw]
      · simp [e, star_smul, smul_dotProduct, hwψ]
      · have h10 : ((1 : Fin 2) ≠ (0 : Fin 2)) := by decide
        change star (e 1) ⬝ᵥ e 1 = 1
        simp only [e, if_neg h10, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          hww, Complex.star_def, Complex.conj_ofReal]
        rw [← hs_sq]
        have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
        push_cast; field_simp [hsne]
    set Δ : Matrix ι ι ℂ := proj ψ - proj φ
    have hΔH : Δ.IsHermitian := (proj_isHermitian ψ).sub (proj_isHermitian φ)
    have hΔsq : Δᴴ * Δ = ∑ k ∈ (Finset.univ : Finset (Fin 2)),
        ((1 - overlapSq ψ φ : ℝ) : ℂ) • proj (e k) := by
      rw [hΔH.eq, Fin.sum_univ_two]
      simp only [Δ, e, Fin.isValue, ↓reduceIte, one_ne_zero]
      have hmul : (proj ψ - proj φ) * (proj ψ - proj φ) =
          proj ψ - c • vecMulVec ψ (star φ) - star c • vecMulVec φ (star ψ) + proj φ := by
        rw [sub_mul, mul_sub, mul_sub, proj_mul_proj ψ ψ, proj_mul_proj ψ φ,
          proj_mul_proj φ ψ, proj_mul_proj φ φ, hψ1, hφ1, hc_conj]
        simp only [one_smul]
        change proj ψ - c • vecMulVec ψ (star φ) - (star c • vecMulVec φ (star ψ) - proj φ) = _
        abel
      rw [hmul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, proj, vecMulVec_apply,
        Pi.star_apply, Pi.smul_apply, smul_eq_mul, w, Pi.sub_apply, star_sub, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      have hcc : c * (starRingEnd ℂ) c = (overlapSq ψ φ : ℂ) := by
        unfold overlapSq; exact Complex.mul_conj c
      have hinv : ((s⁻¹ : ℝ) : ℂ) * ((s⁻¹ : ℝ) : ℂ) * ((1 - overlapSq ψ φ : ℝ) : ℂ) = 1 := by
        rw [← hs_sq]
        have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
        push_cast; field_simp [hsne]
      have hrhs : ((1 - overlapSq ψ φ : ℝ) : ℂ) *
            (((s⁻¹ : ℝ) : ℂ) * (φ i - c * ψ i) *
              (((s⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) (φ j) - (starRingEnd ℂ) c * (starRingEnd ℂ) (ψ j)))) =
          (φ i - c * ψ i) * ((starRingEnd ℂ) (φ j) - (starRingEnd ℂ) c * (starRingEnd ℂ) (ψ j)) := by
        calc _ = (((s⁻¹ : ℝ) : ℂ) * ((s⁻¹ : ℝ) : ℂ) * ((1 - overlapSq ψ φ : ℝ) : ℂ)) *
              ((φ i - c * ψ i) * ((starRingEnd ℂ) (φ j) - (starRingEnd ℂ) c * (starRingEnd ℂ) (ψ j))) := by ring
          _ = _ := by rw [hinv, one_mul]
      rw [hrhs]
      have h1m : ((1 - overlapSq ψ φ : ℝ) : ℂ) = 1 - c * (starRingEnd ℂ) c := by
        rw [hcc]; push_cast; ring
      rw [h1m]
      ring
    unfold traceAbs
    rw [hΔsq, cfc_of_orthonormal_expansion Finset.univ (fun _ => 1 - overlapSq ψ φ) e he_ortho
      Real.sqrt Real.sqrt_zero, Matrix.trace_sum, Fin.sum_univ_two]
    have ht0 : (((Real.sqrt (1 - overlapSq ψ φ) : ℂ) • proj (e 0)).trace) = (s : ℂ) := by
      rw [Matrix.trace_smul, trace_proj, he_ortho 0 (Finset.mem_univ 0) 0 (Finset.mem_univ 0)]
      simp [s]
    have ht1 : (((Real.sqrt (1 - overlapSq ψ φ) : ℂ) • proj (e 1)).trace) = (s : ℂ) := by
      rw [Matrix.trace_smul, trace_proj, he_ortho 1 (Finset.mem_univ 1) 1 (Finset.mem_univ 1)]
      simp [s]
    rw [ht0, ht1]
    simp [s, two_mul]

private lemma afw_extra_le_one {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1 / 6) :
    (1 + T) * binEntropy2 (T / (1 + T)) ≤ 1 := by
  set q : ℝ := T / (1 + T)
  have h1T_pos : 0 < 1 + T := by linarith
  have hq0 : 0 ≤ q := div_nonneg hT0 (le_of_lt h1T_pos)
  have hq1 : q < 1 := (div_lt_one h1T_pos).mpr (by linarith)
  by_cases hTzero : T = 0
  · simp [q, hTzero, binEntropy2, Real.binEntropy]
  · have hTpos : 0 < T := lt_of_le_of_ne hT0 (Ne.symm hTzero)
    have hqpos : 0 < q := div_pos hTpos h1T_pos
    have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    -- Elementary bound: binEntropy q ≤ 3 * q * log 2 + 1 / 8
    have hterm1 : q * Real.log q⁻¹ ≤ 3 * q * Real.log 2 + 1 / 8 - q := by
      have h8q : 0 < (8 * q)⁻¹ := inv_pos.mpr (by positivity)
      have hlog : Real.log q⁻¹ = Real.log 8 + Real.log (8 * q)⁻¹ := by
        rw [← Real.log_mul (by norm_num) (ne_of_gt h8q)]
        congr 1; field_simp [ne_of_gt hqpos]
      have hlog8 : Real.log 8 = 3 * Real.log 2 := by
        have h8 : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
        rw [h8, Real.log_pow]; norm_num
      have hle := Real.log_le_sub_one_of_pos h8q
      rw [hlog, hlog8]
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hqpos)
      have hq8 : q * ((8 * q)⁻¹ - 1) = 1 / 8 - q := by field_simp [ne_of_gt hqpos]
      linarith
    have hterm2 : (1 - q) * Real.log (1 - q)⁻¹ ≤ q := by
      have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mq_pos)
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt h1mq_pos)
      have hsimp : (1 - q) * ((1 - q)⁻¹ - 1) = q := by
        field_simp [ne_of_gt h1mq_pos]; ring
      linarith
    have hbin : Real.binEntropy q ≤ 3 * q * Real.log 2 + 1 / 8 := by
      unfold Real.binEntropy
      linarith
    have h12_log2 : (1 : ℝ) / 2 < Real.log 2 := by
      have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hlog4 : 1 < Real.log 4 := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) hexp
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]; norm_num
      linarith
    have hmul : (1 + T) * Real.binEntropy q ≤ Real.log 2 := by
      have h1 := mul_le_mul_of_nonneg_left hbin (le_of_lt h1T_pos)
      have hqT : (1 + T) * q = T := by
        simp only [q]; field_simp [ne_of_gt h1T_pos]
      have h2 : (1 + T) * (3 * q * Real.log 2 + 1 / 8) = 3 * T * Real.log 2 + (1 + T) / 8 := by
        nlinarith [hqT]
      nlinarith
    unfold binEntropy2
    rw [← mul_div_assoc]
    exact (div_le_one hlog2_pos).mpr hmul

end Lemma1Proof

open Lemma1Proof in
theorem solution {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ψ φ : α × β → ℂ) (hψ : IsUnitVec ψ) (hφ : IsUnitVec φ) (ε : ℝ)
    (hov : 1 - ε ≤ overlapSq ψ φ) (hε : ε < 1 / 36) :
    |entropy (ptraceLeft (proj ψ)) - entropy (ptraceLeft (proj φ))| ≤
      2 * Real.sqrt ε * Real.logb 2 (Fintype.card β) + 1 := by
  have hρ₁ : IsDensity (ptraceLeft (proj ψ)) := by
    refine ⟨ptraceLeft_posSemidef (proj_posSemidef ψ), ?_⟩
    rw [trace_ptraceLeft, trace_proj, hψ]
  have hρ₂ : IsDensity (ptraceLeft (proj φ)) := by
    refine ⟨ptraceLeft_posSemidef (proj_posSemidef φ), ?_⟩
    rw [trace_ptraceLeft, trace_proj, hφ]
  have hneβ : Nonempty β := by
    by_contra h
    rw [not_nonempty_iff] at h
    have htr : (ptraceLeft (proj ψ)).trace = 0 := by simp [Matrix.trace]
    rw [hρ₁.2] at htr; exact one_ne_zero htr
  have hlogd_nn : 0 ≤ Real.logb 2 (Fintype.card β) := by
    unfold Real.logb
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := β)))
      (le_of_lt (Real.log_pos one_lt_two))
  set T : ℝ := traceAbs (ptraceLeft (proj ψ) - ptraceLeft (proj φ)) / 2
  have hT_nn : 0 ≤ T := by
    simp only [T]
    have hH := hρ₁.1.isHermitian.sub hρ₂.1.isHermitian
    rw [traceAbs_eq_sum_abs_eigenvalues hH]
    exact div_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _) (by norm_num)
  have hT_le_sqrt : T ≤ Real.sqrt ε := by
    have hLsub : ptraceLeft (proj ψ) - ptraceLeft (proj φ) = ptraceLeft (proj ψ - proj φ) := by
      ext i j; simp [ptraceLeft, Finset.sum_sub_distrib]
    have hcon := traceAbs_ptraceLeft_le ((proj_isHermitian ψ).sub (proj_isHermitian φ))
    rw [← hLsub, traceAbs_proj_sub_proj hψ hφ] at hcon
    have hT_le : T ≤ Real.sqrt (1 - overlapSq ψ φ) := by
      simp only [T]; linarith
    exact le_trans hT_le (Real.sqrt_le_sqrt (by linarith))
  have hsqrt_le : Real.sqrt ε ≤ 1 / 6 := by
    have h1 : Real.sqrt (1 / 36 : ℝ) = 1 / 6 := by
      rw [show (1 / 36 : ℝ) = (1 / 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h1]
    exact Real.sqrt_le_sqrt (le_of_lt hε)
  have hT_le_sixth : T ≤ 1 / 6 := le_trans hT_le_sqrt hsqrt_le
  have hafw := afw_continuity hρ₁ hρ₂
  dsimp only at hafw
  have hextra := afw_extra_le_one hT_nn hT_le_sixth
  have hT_le_2sqrt : T ≤ 2 * Real.sqrt ε := by
    have := Real.sqrt_nonneg ε
    linarith
  have hlog_mul : T * Real.logb 2 (Fintype.card β) ≤
      2 * Real.sqrt ε * Real.logb 2 (Fintype.card β) :=
    mul_le_mul_of_nonneg_right hT_le_2sqrt hlogd_nn
  change |entropy (ptraceLeft (proj ψ)) - entropy (ptraceLeft (proj φ))| ≤
      T * Real.logb 2 (Fintype.card β) + (1 + T) * binEntropy2 (T / (1 + T)) at hafw
  linarith
