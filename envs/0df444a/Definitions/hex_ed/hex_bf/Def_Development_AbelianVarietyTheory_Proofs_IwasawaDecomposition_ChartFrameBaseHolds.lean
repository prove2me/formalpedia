-- Prove2me | Definitions.hex_ed.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFrameBaseHolds
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFrameBaseHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T12:02:15.067636+00:00
-- url     : https://prove2.me/theorems/edbf2392-f6ff-549e-8a72-e6944b17eea1
-- title:
--   Chart Frame Base Holds
-- statement:
--   Definitions and structural lemmas for Chart Frame Base Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartFrameBaseHolds.lean

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_c4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsTangentModuleUniversalGroup
import Definitions.hex_a0.hex_32.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueCmEmbeddingEigenvectorSum
import Definitions.hex_89.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EigenBasisIffTangentBasis
import Definitions.hex_d6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LieBasisIffTangentBasisPullbackUniversal
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped CategoryTheory.Obj
namespace GlobalTheory.LocM.FrameBase
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
end GlobalTheory.LocM.FrameBase


