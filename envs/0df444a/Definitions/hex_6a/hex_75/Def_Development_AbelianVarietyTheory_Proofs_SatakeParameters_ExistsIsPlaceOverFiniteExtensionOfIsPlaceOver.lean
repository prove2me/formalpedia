-- Prove2me | Definitions.hex_6a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIsPlaceOverFiniteExtensionOfIsPlaceOver
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIsPlaceOverFiniteExtensionOfIsPlaceOver
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:26:57.691937+00:00
-- url     : https://prove2.me/theorems/6a75747b-4807-5394-bbf7-b7b1a94f470d
-- title:
--   Exists Is Place Over Finite Extension Of Is Place Over
-- statement:
--   Definitions and structural lemmas for Exists Is Place Over Finite Extension Of Is Place Over, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIsPlaceOverFiniteExtensionOfIsPlaceOver.lean

import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_03.hex_cb.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_ArthurClozel
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.AboveL
namespace GlobalTheory.AboveL
end GlobalTheory.AboveL


