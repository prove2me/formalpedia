-- Prove2me | Definitions.hex_25.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoCrossPowersOfPullbackPowers
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoCrossPowersOfPullbackPowers
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T09:55:57.586154+00:00
-- url     : https://prove2.me/theorems/25ea03af-ecd3-521d-8f30-43e282a53c70
-- title:
--   Exists Iso Cross Powers Of Pullback Powers
-- statement:
--   Definitions and structural lemmas for Exists Iso Cross Powers Of Pullback Powers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsoCrossPowersOfPullbackPowers.lean

import Mathlib
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.FormalAlg GlobalTheory.Degen.FormalEmb
noncomputable section
namespace GlobalTheory.FormalAlg.CrossIso
variable {X Y Z : Scheme.{0}}
end GlobalTheory.FormalAlg.CrossIso
namespace GlobalTheory.FormalAlg
open CrossIso
end GlobalTheory.FormalAlg


