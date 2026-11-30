-- Prove2me | Definitions.hex_30.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemistableOfPotentialSemiAbelianModelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemistableOfPotentialSemiAbelianModelStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T17:18:41.474971+00:00
-- url     : https://prove2.me/theorems/300f24e0-4154-5453-9095-1f8342efde56
-- title:
--   Semistable Of Potential Semi Abelian Model Statement
-- statement:
--   Definitions and structural lemmas for Semistable Of Potential Semi Abelian Model Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SemistableOfPotentialSemiAbelianModelStatement.lean

import Mathlib
import Definitions.hex_72.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemistableOfPotentialSemiAbelianModel
import Definitions.hex_fd.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_GenericFiberGluing_SemistableCompleteSplit
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS


