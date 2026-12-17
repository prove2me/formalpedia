-- Prove2me | Definitions.hex_ca.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiabelianModelProperOverThetaSetup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiabelianModelProperOverThetaSetup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T15:52:29.374652+00:00
-- url     : https://prove2.me/theorems/ca981a96-95ac-5430-8b46-8c077159c707
-- title:
--   Exists Semiabelian Model Proper Over Theta Setup
-- statement:
--   Definitions and structural lemmas for Exists Semiabelian Model Proper Over Theta Setup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemiabelianModelProperOverThetaSetup.lean

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_c8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ZarhinNormalProjectiveModelExistsProof
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveLatticeTwistGenerated
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_0e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibrePreconnected
import Definitions.hex_99.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClosureThetaRatiosOfIsClStatement
import Definitions.hex_81.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsIsoMorphismRestrictOfIsProjOverStatement
import Definitions.hex_e9.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftOfIsProperOfIsHomIdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open Classical
attribute [local instance] Over.cartesianMonoidalCategory


