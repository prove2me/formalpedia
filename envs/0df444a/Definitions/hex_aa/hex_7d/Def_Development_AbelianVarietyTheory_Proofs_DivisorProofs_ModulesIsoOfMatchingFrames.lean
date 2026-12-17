-- Prove2me | Definitions.hex_aa.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulesIsoOfMatchingFrames
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulesIsoOfMatchingFrames
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:39:55.383449+00:00
-- url     : https://prove2.me/theorems/aa7d8c1c-fb74-51c5-8742-0e6e29080fa9
-- title:
--   Modules Iso Of Matching Frames
-- statement:
--   Definitions and structural lemmas for Modules Iso Of Matching Frames, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModulesIsoOfMatchingFrames.lean

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColSec
import Definitions.hex_e8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColSecOn
import Theorems.hex_7c.hex_f3.Thm_GlobalTheory_AbLaw_CechOne_le_iSup_inf
import Theorems.hex_ba.hex_e8.Thm_GlobalTheory_SecAff_le_iSup_inf
import Theorems.hex_5b.hex_37.Thm_GlobalTheory_SectionsProduct_exists_sec_of_cover
import Theorems.hex_09.hex_09.Thm_GlobalTheory_TwistLoc_exists_sec_of_cover
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_6c.hex_db.Thm_GlobalTheory_Twist_isIso_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.VB GlobalTheory.FlagZ GlobalTheory
open GlobalTheory.LB (homOfLinear homOfLinear_app le_iSup_inf)
open GlobalTheory.Twist (resM resM_resM app_resM sec_ext_of_cover exists_sec_of_cover isIso_of_cover)
namespace GlobalTheory.VB
end GlobalTheory.VB


