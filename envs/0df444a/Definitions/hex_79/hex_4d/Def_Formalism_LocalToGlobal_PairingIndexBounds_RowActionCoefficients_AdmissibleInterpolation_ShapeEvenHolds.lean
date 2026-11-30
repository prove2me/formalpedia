-- Prove2me | Definitions.hex_79.hex_4d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ShapeEvenHolds
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ShapeEvenHolds
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:27:22.088814+00:00
-- url     : https://prove2.me/theorems/794d7475-74eb-48ea-8b89-23bdab743857
-- title:
--   Shape Even Holds
-- statement:
--   Definitions and structural lemmas for Shape Even Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ShapeEvenHolds.lean

import Definitions.hex_26.hex_74.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_CoefProd
import Mathlib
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
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS
namespace ConjugatePartitionShape
section Heights
variable {n : ℕ} {ν : Fin n → ℕ}
end Heights
end ConjugatePartitionShape
open ConjugatePartitionShape
end Formalism.L2.PairingIndexBounds.Ent


