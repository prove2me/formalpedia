-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm.detMono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:29:40.663084+00:00
-- url     : https://prove2.me/submissions/aff342a0-503c-45dd-b2e0-650ae39e33e6

import Mathlib
import Definitions.hex_cd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hadam
import Definitions.hex_0a.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_DiagForm
import Theorems.hex_2c.hex_2f.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_LipschitzAlgebraNorm_exT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm
theorem _root_.solution {N : ℕ} (h k : Matrix (Fin N) (Fin N) ℂ) (hh : h.PosDef) (hk : k.PosSemidef) (c : ℝ)
    (hc : 0 < c) (hle : ∀ x : Fin N → ℂ, (star x ⬝ᵥ (k *ᵥ x)).re ≤ c * (star x ⬝ᵥ (h *ᵥ x)).re) :
    k.det.re ≤ c ^ N * h.det.re := by
  obtain ⟨T, hT⟩ := exT h hh
  have quad : ∀ (B M : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ),
      star v ⬝ᵥ (Bᴴ * M * B) *ᵥ v = star (B *ᵥ v) ⬝ᵥ M *ᵥ (B *ᵥ v) := by
    intro B M v
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hk' : (Tᴴ * k * T).PosSemidef := hk.conjTranspose_mul_mul_same T
  have hev : ∀ i, hk'.1.eigenvalues i ≤ c := by
    intro i
    rw [hk'.1.eigenvalues_eq]
    have hv := hle (T *ᵥ (hk'.1.eigenvectorBasis i).ofLp)
    rw [← quad T k, ← quad T h, hT, one_mulVec] at hv
    have hn : star (hk'.1.eigenvectorBasis i).ofLp ⬝ᵥ (hk'.1.eigenvectorBasis i).ofLp = 1 := by
      have := (hk'.1.eigenvectorBasis).orthonormal.1 i
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, this]
      simp
    rw [hn] at hv
    simpa using hv
  have hprod : (Tᴴ * k * T).det.re ≤ c ^ N := by
    rw [hk'.1.det_eq_prod_eigenvalues]
    erw [← Complex.ofReal_prod, Complex.ofReal_re]
    calc ∏ i, hk'.1.eigenvalues i ≤ ∏ _i : Fin N, c :=
          Finset.prod_le_prod (fun i _ => hk'.eigenvalues_nonneg i) (fun i _ => hev i)
      _ = c ^ N := by simp
  have e : ∀ X : ℂ, star T.det * X * T.det = (Complex.normSq T.det : ℂ) * X := by
    intro X
    rw [← Complex.mul_conj, Complex.star_def]
    ring
  have hd1 := congrArg Matrix.det hT
  rw [det_mul, det_mul, det_conjTranspose, det_one, e] at hd1
  rw [det_mul, det_mul, det_conjTranspose, e, Complex.re_ofReal_mul] at hprod
  have hre := congrArg Complex.re hd1
  rw [Complex.re_ofReal_mul, Complex.one_re] at hre
  have hnd : 0 < Complex.normSq T.det := by
    refine lt_of_le_of_ne (Complex.normSq_nonneg _) fun h0 => ?_
    rw [← h0, zero_mul] at hre
    exact zero_ne_one hre
  refine le_of_mul_le_mul_left ?_ hnd
  calc Complex.normSq T.det * k.det.re ≤ c ^ N := hprod
    _ = Complex.normSq T.det * (c ^ N * h.det.re) := by
      rw [mul_left_comm, hre, mul_one]
end PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm
