-- Prove2me | solution 1 for GlobalTheory.GLm.DerTail.tl_tl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:46:55.380056+00:00
-- url     : https://prove2.me/submissions/235e8135-1cdd-40cf-afc3-fc067a83ae76

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_58.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BernsteinZelevinskyDerivativeGLnEqTwistedSumStatement
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_d8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerTail
import Theorems.hex_8a.hex_45.Thm_GlobalTheory_GLm_DerTail_entN_tl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.DerTail
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.DerTail
theorem _root_.solution {i m n : ℕ} (him : i ≤ m) (M : Mt g n) : tl i (tl m M) = tl i M := by
  funext a b
  have := a.2
  have := b.2
  exact entN_tl m M (by omega) (by omega)
end GlobalTheory.GLm.DerTail
