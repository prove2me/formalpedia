-- Prove2me | solution 1 for P2M_GroundTheory_Global_Quadratic_sqrtDiscr_sq__1f3ae2067fd3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:30:11.728563+00:00
-- url     : https://prove2.me/submissions/547ca9a8-9bcf-4af9-bd7c-257f31cd1936

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Theorems.hex_eb.hex_e9.Thm_GroundTheory_Global_Quadratic_sqrtDiscr_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
open RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution : sqrtDiscr K ^ 2 = (discr K : 𝓞 K) :=
  RingOfIntegers.coe_injective (by push_cast; exact sqrtDiscr_sq K)
end GroundTheory.Global.Quadratic
