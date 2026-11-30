-- Prove2me | Definitions.hex_c1.hex_5a.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_YVMapRowAct
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_YVMapRowAct
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:48:13.03822+00:00
-- url     : https://prove2.me/theorems/c15a4812-4813-56ed-805d-a7942a447547
-- title:
--   YVMap Row Act
-- statement:
--   Definitions and structural lemmas for YVMap Row Act, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/YVMapRowAct.lean

import Definitions.hex_19.hex_46.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FinalTheorems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
section Gen
variable {A A' : Type*} [CommRing A] [CommRing A']
end Gen
section Row
variable {K : Type} [CommRing K] {n : ℕ}
end Row
end Formalism.L2.PairingIndexBounds.Ent


