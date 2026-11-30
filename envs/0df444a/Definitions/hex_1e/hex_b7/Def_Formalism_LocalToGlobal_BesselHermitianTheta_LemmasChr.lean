-- Prove2me | Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
-- name    : Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:03:39.478048+00:00
-- url     : https://prove2.me/theorems/1eb7d0e1-7aad-5af9-8858-37837ede244b
-- title:
--   Lemmas Chr
-- statement:
--   Definitions and structural lemmas for Lemmas Chr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasChr.lean

import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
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
namespace Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {χ χ' : (AE D)ˣ →* Circle} {n m : ℕ}
variable {X : ThetaX D}
end Formalism.L2.Theta
end


