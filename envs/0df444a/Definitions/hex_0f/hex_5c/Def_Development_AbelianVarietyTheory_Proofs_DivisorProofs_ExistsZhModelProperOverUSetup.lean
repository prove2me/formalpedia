-- Prove2me | Definitions.hex_0f.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZhModelProperOverUSetup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZhModelProperOverUSetup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T15:57:12.591936+00:00
-- url     : https://prove2.me/theorems/0f5c6e6e-9e14-5a0c-83ad-3fb9919301b0
-- title:
--   Exists Zh Model Proper Over USetup
-- statement:
--   Definitions and structural lemmas for Exists Zh Model Proper Over USetup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZhModelProperOverUSetup.lean

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyUWit
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_c8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ZarhinNormalProjectiveModelExistsProof
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveLatticeTwistGenerated
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_0e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibrePreconnected
import Definitions.hex_d5.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClosureThetaRatiosOfIsCl
import Definitions.hex_9d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsIsoMorphismRestrictOfIsProjOver
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftOfIsProperOfIsHomId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


