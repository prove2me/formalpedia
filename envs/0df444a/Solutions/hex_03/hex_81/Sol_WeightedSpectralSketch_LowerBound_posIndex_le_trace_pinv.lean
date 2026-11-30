-- Prove2me | solution 1 for WeightedSpectralSketch.LowerBound.posIndex_le_trace_pinv
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:13:23.899283+00:00
-- url     : https://prove2.me/submissions/7f61bb64-7122-4ee7-877c-beeac9672b4e

import Mathlib
import Definitions.hex_d0.hex_58.Def_WeightedSpectralSketch_LowerBound_Leverage
import Theorems.hex_de.hex_da.Thm_RHLinalg_finrank_le_posIndex_of_posDefOn
import Theorems.hex_d1.hex_c2.Thm_RHLinalg_posDefOn_range_hermPosPart
import Theorems.hex_72.hex_36.Thm_RHLinalg_rank_specMap

open Matrix

namespace WeightedSpectralSketch.LowerBound.INRAux

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma hermForm_real (A : Matrix n n ℝ) (x : n → ℝ) : RHLinalg.hermForm A x = x ⬝ᵥ (A *ᵥ x) := by
  simp [RHLinalg.hermForm]

lemma posIndex_eq_finrank {D : Matrix n n ℝ} (hD : D.IsHermitian) :
    RHLinalg.posIndex hD =
      Module.finrank ℝ (LinearMap.range (RHLinalg.hermPosPart hD).mulVecLin) := by
  change _ = (RHLinalg.hermPosPart hD).rank
  unfold RHLinalg.hermPosPart
  rw [RHLinalg.rank_specMap]
  unfold RHLinalg.posIndex
  congr 1
  ext i
  simp [posPart_eq_zero, not_le]

lemma psd_mulVec_eq_zero {M : Matrix n n ℝ} (hM : M.PosSemidef) {v : n → ℝ}
    (hv : v ⬝ᵥ (M *ᵥ v) = 0) : M *ᵥ v = 0 := by
  have hsym : Mᵀ = M := by
    have := hM.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hnn : ∀ y : n → ℝ, 0 ≤ y ⬝ᵥ (M *ᵥ y) := fun y => by
    simpa using hM.dotProduct_mulVec_nonneg y
  set y := M *ᵥ v
  set a := y ⬝ᵥ (M *ᵥ v)
  set c := y ⬝ᵥ (M *ᵥ y)
  have hc : 0 ≤ c := hnn y
  have hsymdot : v ⬝ᵥ (M *ᵥ y) = a := by
    simp only [a]
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
  have key : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * c := by
    intro t
    have := hnn (v + t • y)
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hv, hsymdot] at this
    nlinarith [this]
  have h1 := key (-a / (c + 1))
  have ha : a = 0 := by
    have hc1 : 0 < c + 1 := by linarith
    have : 0 ≤ (2 * (-a / (c + 1)) * a + (-a / (c + 1)) ^ 2 * c) * (c + 1) ^ 2 :=
      mul_nonneg h1 (by positivity)
    have e : (2 * (-a / (c + 1)) * a + (-a / (c + 1)) ^ 2 * c) * (c + 1) ^ 2 =
        -(a ^ 2) * (c + 2) := by
      field_simp; ring
    rw [e] at this
    nlinarith [sq_nonneg a]
  -- a = |Mv|^2
  have : y ⬝ᵥ y = 0 := by simpa [a, y] using ha
  exact dotProduct_self_eq_zero.mp this


lemma quad_conj (F A : Matrix n n ℝ) (x : n → ℝ) :
    (F *ᵥ x) ⬝ᵥ (A *ᵥ (F *ᵥ x)) = x ⬝ᵥ ((Fᵀ * A * F) *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]

lemma star_eq_tr (A : Matrix n n ℝ) : star A = Aᵀ := by
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

theorem main66 (M N : Matrix n n ℝ) (hM : M.PosSemidef) (hN : N.PosSemidef) :
    (RHLinalg.posIndex (hM.isHermitian.sub hN.isHermitian) : ℝ) ≤
      2 * (hermPinv (hM.isHermitian.add hN.isHermitian) * M).trace := by
  set hS := hM.isHermitian.add hN.isHermitian with hS_def
  set hD := hM.isHermitian.sub hN.isHermitian with hD_def
  set U : Matrix n n ℝ := (hS.eigenvectorUnitary : Matrix n n ℝ) with hU
  set μ := hS.eigenvalues with hμ_def
  have hUU : U * Uᵀ = 1 := by rw [← star_eq_tr]; exact Unitary.coe_mul_star_self _
  have hUU' : Uᵀ * U = 1 := by rw [← star_eq_tr]; exact Unitary.coe_star_mul_self _
  have hspec : M + N = U * diagonal μ * Uᵀ := by
    conv_lhs => rw [hS.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_tr]
    congr 2
  have hpinv : hermPinv hS = U * diagonal (fun i => (μ i)⁻¹) * Uᵀ := by
    unfold hermPinv; rw [star_eq_tr]
  have hμ : ∀ i, 0 ≤ μ i := (hM.add hN).eigenvalues_nonneg
  have hMt : Mᵀ = M := by
    have := hM.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  set s : n → ℝ := fun i => (Real.sqrt (μ i))⁻¹ with hs
  set r : n → ℝ := fun i => Real.sqrt (μ i) with hr
  set R : Matrix n n ℝ := diagonal s * Uᵀ with hR
  set F : Matrix n n ℝ := diagonal r * Uᵀ with hF
  set W : Matrix n n ℝ := R * M * Rᵀ with hW_def
  have hW : W.PosSemidef := by
    have := hM.mul_mul_conjTranspose_same R
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hRtR : Rᵀ * R = hermPinv hS := by
    rw [hpinv, hR, transpose_mul, transpose_transpose, diagonal_transpose]
    have : U * diagonal s * (diagonal s * Uᵀ) = U * (diagonal s * diagonal s) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, diagonal_mul_diagonal]
    congr 3
    ext i
    simp only [s]
    rw [← mul_inv, Real.mul_self_sqrt (hμ i)]
  have htrW : W.trace = (hermPinv hS * M).trace := by
    rw [hW_def, trace_mul_cycle, ← hRtR]
  have hRtF : Rᵀ * F = U * diagonal (fun i => s i * r i) * Uᵀ := by
    rw [hR, hF, transpose_mul, transpose_transpose, diagonal_transpose, ← diagonal_mul_diagonal]
    simp only [Matrix.mul_assoc]
  have hFtF : Fᵀ * F = M + N := by
    rw [hspec, hF, transpose_mul, transpose_transpose, diagonal_transpose]
    have : U * diagonal r * (diagonal r * Uᵀ) = U * (diagonal r * diagonal r) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, diagonal_mul_diagonal]
    congr 3
    ext i
    exact Real.mul_self_sqrt (hμ i)
  have hSP : (M + N) * (Rᵀ * F) = M + N := by
    rw [hRtF, hspec]
    have : U * diagonal μ * Uᵀ * (U * diagonal (fun i => s i * r i) * Uᵀ) =
        U * (diagonal μ * (Uᵀ * U) * diagonal (fun i => s i * r i)) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, hUU', Matrix.mul_one, diagonal_mul_diagonal]
    congr 3
    ext i
    simp only [s, r]
    rcases (hμ i).lt_or_eq with h | h
    · have : Real.sqrt (μ i) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
      field_simp
    · rw [← h]; simp
  clear_value W R F
  -- the quadratic identities
  have hquadW : ∀ x : n → ℝ, (F *ᵥ x) ⬝ᵥ (W *ᵥ (F *ᵥ x)) = x ⬝ᵥ (M *ᵥ x) := by
    intro x
    have h1 : (F *ᵥ x) ⬝ᵥ (W *ᵥ (F *ᵥ x)) = ((Rᵀ * F) *ᵥ x) ⬝ᵥ (M *ᵥ ((Rᵀ * F) *ᵥ x)) := by
      rw [quad_conj, quad_conj, hW_def, transpose_mul Rᵀ F, transpose_transpose]
      congr 2
      simp only [Matrix.mul_assoc]
    rw [h1]
    set P := Rᵀ * F
    set v := x - P *ᵥ x
    have hSv : (M + N) *ᵥ v = 0 := by
      simp only [v, mulVec_sub, mulVec_mulVec, hSP, sub_self]
    have hvMv : v ⬝ᵥ (M *ᵥ v) = 0 := by
      have h0 : v ⬝ᵥ (M *ᵥ v) + v ⬝ᵥ (N *ᵥ v) = 0 := by
        rw [← dotProduct_add, ← add_mulVec, hSv, dotProduct_zero]
      have a1 : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by simpa using hM.dotProduct_mulVec_nonneg v
      have a2 : 0 ≤ v ⬝ᵥ (N *ᵥ v) := by simpa using hN.dotProduct_mulVec_nonneg v
      linarith
    have hMv := psd_mulVec_eq_zero hM hvMv
    have hPx : P *ᵥ x = x - v := by simp [v]
    have hvx : v ⬝ᵥ (M *ᵥ x) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hMt, hMv, zero_dotProduct]
    rw [hPx, mulVec_sub, hMv, sub_zero, sub_dotProduct, hvx, sub_zero]
  have hquadF : ∀ x : n → ℝ, (F *ᵥ x) ⬝ᵥ (F *ᵥ x) = x ⬝ᵥ ((M + N) *ᵥ x) := by
    intro x
    have := quad_conj F 1 x
    simp only [Matrix.mul_one, one_mulVec, hFtF] at this; exact this
  -- subspaces
  set V := LinearMap.range (RHLinalg.hermPosPart hD).mulVecLin with hV
  have hVpos : RHLinalg.PosDefOn (M - N) V := RHLinalg.posDefOn_range_hermPosPart hD
  have hk : RHLinalg.posIndex hD = Module.finrank ℝ V := posIndex_eq_finrank hD
  set φ := F.mulVecLin
  have hinj : ∀ x ∈ V, F *ᵥ x = 0 → x = 0 := by
    intro x hx h0
    by_contra hne
    have h1 := hVpos x hx hne
    rw [hermForm_real, sub_mulVec, dotProduct_sub] at h1
    have h2 := hquadF x
    rw [h0, zero_dotProduct, add_mulVec, dotProduct_add] at h2
    have a2 : 0 ≤ x ⬝ᵥ (N *ᵥ x) := by simpa using hN.dotProduct_mulVec_nonneg x
    linarith
  set W' : Matrix n n ℝ := W - (1 / 2 : ℝ) • (1 : Matrix n n ℝ) with hW'_def
  have hhalf : ((1 / 2 : ℝ) • (1 : Matrix n n ℝ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]
  have hW'h : W'.IsHermitian := hW.isHermitian.sub hhalf
  have hpos' : RHLinalg.PosDefOn W' (V.map φ) := by
    intro z hz hz0
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    have hx0 : x ≠ 0 := by rintro rfl; exact hz0 (by simp [φ])
    have h1 := hVpos x hx hx0
    rw [hermForm_real, sub_mulVec, dotProduct_sub] at h1
    rw [hermForm_real]
    change 0 < (F *ᵥ x) ⬝ᵥ (W' *ᵥ (F *ᵥ x))
    rw [hW'_def, sub_mulVec, dotProduct_sub, hquadW, smul_mulVec, one_mulVec, dotProduct_smul,
      hquadF, add_mulVec, dotProduct_add, smul_eq_mul]
    linarith
  have hfin : Module.finrank ℝ (V.map φ) = Module.finrank ℝ V := by
    have hdi : Function.Injective (φ.domRestrict V) := by
      intro a b hab
      have : F *ᵥ ((a : n → ℝ) - b) = 0 := by
        have := hab
        simp only [LinearMap.domRestrict_apply, φ, mulVecLin_apply] at this
        rw [mulVec_sub, this, sub_self]
      have := hinj _ (V.sub_mem a.2 b.2) this
      exact Subtype.ext (sub_eq_zero.mp this)
    rw [← LinearMap.finrank_range_of_inj hdi, LinearMap.range_domRestrict]
  have hk2 : RHLinalg.posIndex hD ≤ RHLinalg.posIndex hW'h := by
    rw [hk, ← hfin]; exact RHLinalg.finrank_le_posIndex_of_posDefOn hW'h hpos'
  -- eigenvalue count
  set ν := hW'h.eigenvalues
  have hν : ∀ j, -(1 / 2 : ℝ) ≤ ν j := by
    intro j
    have e := hW'h.eigenvalues_eq j
    set v : n → ℝ := ⇑(hW'h.eigenvectorBasis j)
    have hvv : v ⬝ᵥ v = 1 := by
      have h1 := hW'h.eigenvectorBasis.orthonormal.1 j
      have h2 : inner ℝ (hW'h.eigenvectorBasis j) (hW'h.eigenvectorBasis j) = (1 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, h1]; norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
      simpa [v, dotProduct_comm] using h2
    have hWv : 0 ≤ v ⬝ᵥ (W *ᵥ v) := by simpa using hW.dotProduct_mulVec_nonneg v
    have : ν j = v ⬝ᵥ (W *ᵥ v) - 1 / 2 := by
      rw [show ν j = hW'h.eigenvalues j from rfl, e]
      simp only [star_trivial, RCLike.re_to_real, hW'_def, sub_mulVec, dotProduct_sub,
        smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, hvv]
      ring
    linarith
  have htr' : W.trace = ∑ j, (ν j + 1 / 2) := by
    have h := hW'h.trace_eq_sum_eigenvalues
    have : W'.trace = W.trace - (1 / 2) * Fintype.card n := by
      simp [hW'_def, trace_sub, trace_smul, trace_one]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
    simp only [RCLike.ofReal_real_eq_id, id] at h
    rw [this] at h
    simp only [nsmul_eq_mul]
    linarith
  have hcount : (RHLinalg.posIndex hW'h : ℝ) ≤ 2 * W.trace := by
    rw [htr']
    unfold RHLinalg.posIndex
    rw [Finset.mul_sum]
    calc ((Finset.univ.filter fun i => 0 < hW'h.eigenvalues i).card : ℝ)
        = ∑ j, (if 0 < ν j then (1 : ℝ) else 0) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_one]
      _ ≤ ∑ j, 2 * (ν j + 1 / 2) := by
          apply Finset.sum_le_sum
          intro j _
          split_ifs with h
          · linarith
          · linarith [hν j]
  calc (RHLinalg.posIndex hD : ℝ) ≤ RHLinalg.posIndex hW'h := by exact_mod_cast hk2
    _ ≤ 2 * W.trace := hcount
    _ = 2 * (hermPinv hS * M).trace := by rw [htrW]

end WeightedSpectralSketch.LowerBound.INRAux

open WeightedSpectralSketch.LowerBound in
theorem solution {n : Type*} [Fintype n] [DecidableEq n] (M N : Matrix n n ℝ)
    (hM : M.PosSemidef) (hN : N.PosSemidef) :
    (RHLinalg.posIndex (hM.isHermitian.sub hN.isHermitian) : ℝ) ≤
      2 * (hermPinv (hM.isHermitian.add hN.isHermitian) * M).trace :=
  WeightedSpectralSketch.LowerBound.INRAux.main66 M N hM hN
