-- Prove2me | Definitions.hex_ae.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcFamilyPointWithFramesOfLaws
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcFamilyPointWithFramesOfLaws
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T08:53:03.969489+00:00
-- url     : https://prove2.me/theorems/ae3f39a8-da99-54d3-9fbd-a07a88033123
-- title:
--   Exists Arc Family Point With Frames Of Laws
-- statement:
--   Definitions and structural lemmas for Exists Arc Family Point With Frames Of Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsArcFamilyPointWithFramesOfLaws.lean

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_05.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsExtendValuation
import Definitions.hex_46.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdmissibleBaseOfCompleteDvr
import Definitions.hex_9b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsValuationSubring
import Definitions.hex_d1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSinglePolarisationGeneratorAllTraitsStatement
import Definitions.hex_db.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemRangeIffOfFinite
import Definitions.hex_e1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFramePull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
namespace GlobalTheory.Ex
end GlobalTheory.Ex


