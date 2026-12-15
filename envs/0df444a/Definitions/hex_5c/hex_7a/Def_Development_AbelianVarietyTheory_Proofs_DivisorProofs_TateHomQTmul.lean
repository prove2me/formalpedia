-- Prove2me | Definitions.hex_5c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateHomQTmul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateHomQTmul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-15T22:40:13.42487+00:00
-- url     : https://prove2.me/theorems/5c7abd4c-dc02-5a0c-b913-ad9a30068d29
-- title:
--   Tate Hom QTmul
-- statement:
--   Definitions and structural lemmas for Tate Hom QTmul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateHomQTmul.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TwoByTwo
variable {K : Type} [Field K] (l : ℕ) [Fact l.Prime]
def inl (A : AbVar K) : A ⟶ prod A A := prodLift (𝟙 A) 0
def inr (A : AbVar K) : A ⟶ prod A A := prodLift 0 (𝟙 A)
end GlobalTheory.TwoByTwo
namespace GlobalTheory.TwoByTwo
end GlobalTheory.TwoByTwo


