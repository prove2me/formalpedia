-- Prove2me | Definitions.hex_2b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecFibreProductLocalArtinianGlueExistsUniqueStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecFibreProductLocalArtinianGlueExistsUniqueStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T06:22:05.254659+00:00
-- url     : https://prove2.me/theorems/2bcbc1b4-b98e-5839-8917-1780bae2f6d6
-- title:
--   Spec Fibre Product Local Artinian Glue Exists Unique Statement
-- statement:
--   Definitions and structural lemmas for Spec Fibre Product Local Artinian Glue Exists Unique Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecFibreProductLocalArtinianGlueExistsUniqueStatement.lean

import Mathlib
import Definitions.hex_c5.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecFibreProductLocalArtinianGlueExistsUnique
import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqOfMulEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.SmallGlue
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


