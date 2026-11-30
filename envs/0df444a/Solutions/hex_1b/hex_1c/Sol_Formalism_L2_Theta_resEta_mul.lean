-- Prove2me | solution 1 for Formalism.L2.Theta.resEta_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:13:23.079279+00:00
-- url     : https://prove2.me/submissions/f4e9fe3a-fe06-4fae-8424-38f9fd207d6c

import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {χ χ' : (AE D)ˣ →* Circle} {n m : ℕ}
namespace Formalism.L2.Theta
theorem _root_.solution (h : ResEta D χ n) (h' : ResEta D χ' m) : ResEta D (χ * χ') (n + m) := by
  refine ⟨h.1, fun η hη b => ?_⟩
  rw [MonoidHom.mul_apply, h.2 η hη b, h'.2 η hη b, pow_add]
end Formalism.L2.Theta
