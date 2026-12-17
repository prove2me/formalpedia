-- Prove2me | Definitions.hex_f8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoFamilyIffLocallyTrivialTranslatiStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoFamilyIffLocallyTrivialTranslatiStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:00:10.059933+00:00
-- url     : https://prove2.me/theorems/f81eece4-d7aa-5823-bf5c-0816d0480de5
-- title:
--   Mumford Bundle Iso Family Iff Locally Trivial Translati Statement
-- statement:
--   Definitions and structural lemmas for Mumford Bundle Iso Family Iff Locally Trivial Translati Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordBundleIsoFamilyIffLocallyTrivialTranslatiStatement.lean

import Mathlib
import Definitions.hex_37.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoFamilyIffLocallyTrivialTranslati
import Mathlib
import Definitions.hex_26.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcR
import Definitions.hex_5b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjRestrictSnd
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamPoincareDualityOfCubeDual
import Definitions.hex_32.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TheoremOfCubeAbelianSchemeOverArbitraryBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


