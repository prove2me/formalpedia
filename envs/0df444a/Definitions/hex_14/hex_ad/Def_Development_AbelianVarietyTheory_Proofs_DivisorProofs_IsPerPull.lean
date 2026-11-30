-- Prove2me | Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPerPull
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPerPull
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T16:18:07.674966+00:00
-- url     : https://prove2.me/theorems/14adf72f-1cbd-505d-a737-e2c00d4d703e
-- title:
--   Is Per Pull
-- statement:
--   Definitions and structural lemmas for Is Per Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPerPull.lean

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_a1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPreimageValueRulesStatement
import Definitions.hex_bd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedOneFormEvaluationRulesStatement
import Definitions.hex_a7.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedOneFormEvaluationLinearPullbackStatement
import Definitions.hex_3f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCechDeRhamPeriodsOfAffineBasisStatement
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CechPer.Nat
end GlobalTheory.CechPer.Nat


