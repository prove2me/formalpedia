-- Prove2me | solution 1 for GlobalTheory.RealGal.QCM.even_finrank_maximalRealSubfield
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:52:14.588417+00:00
-- url     : https://prove2.me/submissions/472b747e-2bff-491f-9101-689f428259a1

import Mathlib
import Definitions.hex_40.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_Imports
import Definitions.hex_b6.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankMaximalRealEven
import Theorems.hex_16.hex_d1.Thm_GlobalTheory_QNorm_IsQuad_finrank_eq_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.RealGal
namespace GlobalTheory.RealGal
namespace QCM
theorem _root_.solution (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω]
    (Q : GlobalTheory.RealGal.QCM E Ω) : Even (Module.finrank ℚ (maximalRealSubfield Q.K)) := by
  have h1 := Module.finrank_mul_finrank ℚ (maximalRealSubfield Q.K) Q.K
  have h2 := Module.finrank_mul_finrank ℚ E Q.K
  have h3 := Module.finrank_mul_finrank ℚ (maximalRealSubfield E) E
  rw [Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield Q.K) Q.K] at h1
  rw [Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield E) E] at h3
  rw [Q.two] at h2
  exact ⟨Module.finrank ℚ (maximalRealSubfield E), by omega⟩
end QCM
end GlobalTheory.RealGal
