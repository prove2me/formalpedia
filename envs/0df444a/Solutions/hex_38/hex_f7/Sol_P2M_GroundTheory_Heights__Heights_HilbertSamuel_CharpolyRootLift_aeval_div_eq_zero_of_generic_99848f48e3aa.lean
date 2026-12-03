-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_aeval_div_eq_zero_of_generic_99848f48e3aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T00:31:44.195384+00:00
-- url     : https://prove2.me/submissions/58911155-1911-41f1-b4bf-38709d68c23e

import Mathlib
import Definitions.hex_34.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCharpolyRootLift
import Definitions.hex_77.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsRingHomExtendOfIsIntegral
import Definitions.hex_2d.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PCharpolyRootLift
import Theorems.hex_29.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_homogenization_153e89439d13
import Theorems.hex_8e.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_ne_zero_of_generic_d6509c5a161b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift
theorem _root_.solution {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {l : Fin (D + 1) → Ω}
    (hgen : ∀ (d : ℕ) (F : MvPolynomial (Fin (D + 1)) ℚ), F.IsHomogeneous d → aeval l F = 0 → F = 0)
    (a : Fin (D + 1)) {G : MvPolynomial (Fin (D + 1)) ℚ} (hG : aeval (fun k => l k / l a) G = 0)
    (K : Type) [Field K] [CharZero K] (y : Fin (D + 1) → K) (hy : y a ≠ 0) :
    aeval (fun k => y k / y a) G = 0 := by
  obtain ⟨d, F, hF, hFy⟩ := exists_homogenization a G
  have h0 : F = 0 := hgen d F hF (by rw [hFy Ω l (ne_zero_of_generic hgen a), hG, mul_zero])
  have h1 := hFy K y hy
  rw [h0, map_zero] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ hy)
end GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift
