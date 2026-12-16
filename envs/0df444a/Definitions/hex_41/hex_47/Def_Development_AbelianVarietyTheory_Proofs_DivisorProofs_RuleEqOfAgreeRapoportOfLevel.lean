-- Prove2me | Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RuleEqOfAgreeRapoportOfLevel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RuleEqOfAgreeRapoportOfLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:39:29.612506+00:00
-- url     : https://prove2.me/theorems/4147574c-ff54-5047-9956-fb6abf938a97
-- title:
--   Rule Eq Of Agree Rapoport Of Level
-- statement:
--   Definitions and structural lemmas for Rule Eq Of Agree Rapoport Of Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RuleEqOfAgreeRapoportOfLevel.lean

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_e6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RTensorEqZeroOfRestrictAffineInf
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefSpecMap
import Definitions.hex_43.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSectionOfCoefficientSpecStatement
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantGeneratorLocallyExistsStatement
import Definitions.hex_b9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientSpecRestrictionCompatibleStatement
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
namespace GlobalTheory.RealMult.QUniq
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F}
end GlobalTheory.RealMult.QUniq
namespace GlobalTheory.RealMult.QUniq
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F} {R₀ : Type} [CommRing R₀] {k : ℕ}
end GlobalTheory.RealMult.QUniq
namespace GlobalTheory.RealMult.QUniq
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {𝔠 : FracId F} {R₀ : Type} [CommRing R₀] {k : ℕ}
end GlobalTheory.RealMult.QUniq


