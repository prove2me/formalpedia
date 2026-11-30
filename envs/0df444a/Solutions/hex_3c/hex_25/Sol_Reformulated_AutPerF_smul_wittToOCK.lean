-- Prove2me | solution 1 for Reformulated.AutPerF.smul_wittToOCK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:30:13.496829+00:00
-- url     : https://prove2.me/submissions/f47a387a-7e5f-4be2-9578-71ba44cfc4ab

import Mathlib
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f0.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Residue
import Definitions.hex_b8.hex_8b.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Coefficients
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Theorems.hex_e8.hex_53.Thm_Reformulated_AutPerF_OCK_smul_ofInteger


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u
variable (p : ℕ) [Fact p.Prime]
variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K] [Fact (‖(p : K)‖ < 1)]
  [IsDiscreteValuationRing (unitBall K)] [CharP (ResK K) p] [PerfectRing (ResK K) p]
namespace Reformulated.AutPerF
theorem _root_.solution (g : GalK K) (a : WittVector p (ResK K)) :
    g • wittToOCK p K a = wittToOCK p K a := OCK.smul_ofInteger K g _
end Reformulated.AutPerF
