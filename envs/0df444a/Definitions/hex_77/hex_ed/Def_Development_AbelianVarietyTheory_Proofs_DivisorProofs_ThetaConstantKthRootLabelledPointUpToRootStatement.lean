-- Prove2me | Definitions.hex_77.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantKthRootLabelledPointUpToRootStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantKthRootLabelledPointUpToRootStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:33:52.985+00:00
-- url     : https://prove2.me/theorems/77ed43b8-4a34-51ba-aaf4-4a6872f183f7
-- title:
--   Theta Constant Kth Root Labelled Point Up To Root Statement
-- statement:
--   Definitions and structural lemmas for Theta Constant Kth Root Labelled Point Up To Root Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantKthRootLabelledPointUpToRootStatement.lean

import Mathlib
import Definitions.hex_db.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantKthRootLabelledPointUpToRoot
import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_b3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionPointsFieldExtension
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


