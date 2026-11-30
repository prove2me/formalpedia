-- Prove2me | Definitions.hex_3b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSmallnessOfDegrees
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSmallnessOfDegrees
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:01:55.107757+00:00
-- url     : https://prove2.me/theorems/3bb250e9-190b-5605-ad55-8e52a055f82d
-- title:
--   Wall Smallness Of Degrees
-- statement:
--   Definitions and structural lemmas for Wall Smallness Of Degrees, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallSmallnessOfDegrees.lean

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_27.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqDiscriminantMultipleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
namespace GlobalTheory.Mean4.NearWall
variable {D : D7} (Y : ShimX D.what₂.Tau)
end GlobalTheory.Mean4.NearWall


