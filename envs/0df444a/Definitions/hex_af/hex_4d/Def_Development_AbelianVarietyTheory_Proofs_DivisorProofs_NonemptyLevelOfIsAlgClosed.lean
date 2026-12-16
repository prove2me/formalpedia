-- Prove2me | Definitions.hex_af.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLevelOfIsAlgClosed
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLevelOfIsAlgClosed
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:11:51.545189+00:00
-- url     : https://prove2.me/theorems/af4d32d8-6899-5d44-a9f3-6fd129ee04cf
-- title:
--   Nonempty Level Of Is Alg Closed
-- statement:
--   Definitions and structural lemmas for Nonempty Level Of Is Alg Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyLevelOfIsAlgClosed.lean

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_d7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLevelOfTorsionBasis
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeRankTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RealMult
end GlobalTheory.RealMult


