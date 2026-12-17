-- Prove2me | Definitions.hex_cb.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleCubicalLineBundle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleCubicalLineBundle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:21:39.692738+00:00
-- url     : https://prove2.me/theorems/cb7bf8cd-902b-5294-87ff-7acb76d9a631
-- title:
--   Ample Cubical Line Bundle
-- statement:
--   Definitions and structural lemmas for Ample Cubical Line Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleCubicalLineBundle.lean

import Mathlib
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAmpleCubSpFibre
import Definitions.hex_32.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TheoremOfCubeAbelianSchemeOverArbitraryBase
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
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.SS.AbAmple
open GlobalTheory.CechPic GlobalTheory.TripleExt
end GlobalTheory.SS.AbAmple
namespace GlobalTheory.SS
open GlobalTheory.CechPic AbAmple
end GlobalTheory.SS


