-- Prove2me | Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
-- name    : Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:12:35.008575+00:00
-- url     : https://prove2.me/theorems/c4ae8ac3-dbce-55d1-b39f-ebe41a301499
-- title:
--   Lemmas Weil
-- statement:
--   Definitions and structural lemmas for Lemmas Weil, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasWeil.lean

import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Matrix
open scoped TensorProduct
namespace Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Generic
variable {R : Type*} [CommRing R] (c : R →+* R) {n m : ℕ}
end Generic
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X}
end Formalism.L2.Theta
end


