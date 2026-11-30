-- Prove2me | Definitions.hex_a7.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AbsCoord
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AbsCoord
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:43:01.939798+00:00
-- url     : https://prove2.me/theorems/a7e8e2f1-f01a-5a00-8ab8-8d434d396a50
-- title:
--   Abs Coord
-- statement:
--   Definitions and structural lemmas for Abs Coord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/AbsCoord.lean

import Definitions.hex_3c.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AbsDefs
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LengthLeCotLenOfInjectiveTangentMap
import Definitions.hex_a7.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsWeightedEquationsPresentingKer
import Definitions.hex_cf.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsCoverWithDistinctOrbitRepresentatives
import Definitions.hex_40.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_SmoothPtWeightedGradedAlgebraBasePoint
import Definitions.hex_46.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_SpansCotOfLinearTermsNondegenerate
import Definitions.hex_f7.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_IsWRing
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
namespace UpperTheory.V.UnitaryThreeInertia.Abs
section Transfer
variable {O R K : Type} [CommRing O] [CommRing R] [Algebra O R] (W : WPres O ℤ R) [Field K] [Algebra O K]
end Transfer
end UpperTheory.V.UnitaryThreeInertia.Abs


