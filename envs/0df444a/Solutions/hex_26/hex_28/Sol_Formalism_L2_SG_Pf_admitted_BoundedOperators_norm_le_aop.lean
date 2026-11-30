-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.BoundedOperators.norm_le_aop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:03:34.831809+00:00
-- url     : https://prove2.me/submissions/d831c293-f6fd-4df8-ae6a-3e007d29da47

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_bd.hex_79.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_ImInnerSelf
import Theorems.hex_20.hex_f4.Thm_Formalism_L2_SG_Pf_admitted_BoundedOperators_im_inner_self
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ComplexConjugate
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted Formalism.L2.SG.Pf.admitted.BoundedOperators
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.L2.SG.Pf.admitted.BoundedOperators
theorem _root_.solution (T : H → H) (u : H) (h : ⟪T u, u⟫_ℂ = ⟪u, T u⟫_ℂ) : ‖u‖ ≤ ‖T u + Complex.I • u‖ := by
  have h1 : ‖T u + Complex.I • u‖ ^ 2 = ‖T u‖ ^ 2 + ‖u‖ ^ 2 := by
    rw [@norm_add_sq ℂ, inner_smul_right, norm_smul, Complex.norm_I, one_mul]
    have h2 : RCLike.re (Complex.I * ⟪T u, u⟫_ℂ) = 0 := by
      show (Complex.I * ⟪T u, u⟫_ℂ).re = 0
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, im_inner_self T u h]
      ring
    rw [h2]
    ring
  have h3 : ‖u‖ ^ 2 ≤ ‖T u + Complex.I • u‖ ^ 2 := by
    rw [h1]
    nlinarith [sq_nonneg ‖T u‖]
  nlinarith [norm_nonneg u, norm_nonneg (T u + Complex.I • u)]
end Formalism.L2.SG.Pf.admitted.BoundedOperators
