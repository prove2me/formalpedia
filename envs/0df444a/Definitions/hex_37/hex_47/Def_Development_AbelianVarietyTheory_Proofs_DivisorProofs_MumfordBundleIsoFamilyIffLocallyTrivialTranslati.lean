-- Prove2me | Definitions.hex_37.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoFamilyIffLocallyTrivialTranslati
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoFamilyIffLocallyTrivialTranslati
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:25:47.414589+00:00
-- url     : https://prove2.me/theorems/37473422-07ce-5146-9af1-c93a41b923da
-- title:
--   Mumford Bundle Iso Family Iff Locally Trivial Translati
-- statement:
--   Definitions and structural lemmas for Mumford Bundle Iso Family Iff Locally Trivial Translati, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordBundleIsoFamilyIffLocallyTrivialTranslati.lean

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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TwistFlat
end GlobalTheory.TwistFlat


