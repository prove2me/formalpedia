-- Prove2me | Definitions.hex_72.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemistableOfPotentialSemiAbelianModel
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemistableOfPotentialSemiAbelianModel
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T13:51:30.521782+00:00
-- url     : https://prove2.me/theorems/7285f66c-1dcc-5be7-a9a9-27ddd55375ff
-- title:
--   Semistable Of Potential Semi Abelian Model
-- statement:
--   Definitions and structural lemmas for Semistable Of Potential Semi Abelian Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SemistableOfPotentialSemiAbelianModel.lean

import Mathlib
import Definitions.hex_86.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyTorusExtOfSplit
import Definitions.hex_1f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSemiAbelianTorusExtensionOfPotentialModelStatement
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
namespace GlobalTheory.SS
end GlobalTheory.SS


