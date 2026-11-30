-- Prove2me | Definitions.hex_0a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueDescentAutomorphismInvariantMorphismStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueDescentAutomorphismInvariantMorphismStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:47:44.294686+00:00
-- url     : https://prove2.me/theorems/0a68a8c8-2d44-5dba-b4d5-9467f71beb8c
-- title:
--   Exists Unique Descent Automorphism Invariant Morphism Statement
-- statement:
--   Definitions and structural lemmas for Exists Unique Descent Automorphism Invariant Morphism Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniqueDescentAutomorphismInvariantMorphismStatement.lean

import Mathlib
import Definitions.hex_b8.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueDescentAutomorphismInvariantMorphism
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_b1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsFib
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


