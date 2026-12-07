-- Prove2me | Definitions.hex_bf.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapNormEqOfMapPowEq
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapNormEqOfMapPowEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:26:38.814903+00:00
-- url     : https://prove2.me/theorems/bff23848-6485-55ee-a8e5-a320c8969390
-- title:
--   Map Norm Eq Of Map Pow Eq
-- statement:
--   Definitions and structural lemmas for Map Norm Eq Of Map Pow Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MapNormEqOfMapPowEq.lean

import Mathlib
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_03.hex_cb.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_ArthurClozel
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_ee.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RestrictsLpDimMono0CharPol
import Definitions.hex_25.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootsCharpolyPowEqMapPow
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MonodromyZeroIffRestricts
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
namespace GlobalTheory.AboveL
open Pointwise
end GlobalTheory.AboveL


