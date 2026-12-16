-- Prove2me | solution 1 for GlobalTheory.T.pow_eq_one_of_isGrpPullback_of_injective_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:33:33.339429+00:00
-- url     : https://prove2.me/submissions/7a1747a0-a193-4579-9e16-28a2eb0d582a

import Mathlib
import Definitions.hex_c6.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqOneOfIsGrpPullbackOfInjectiveDomain
import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqOneOfIsGrpPullbackOfInjectiveDomainStatement
import Theorems.hex_dc.hex_5d.Thm_GlobalTheory_Mum_pow_eq_one_of_isGrpPullback_of_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω T : Type) [Field Ω] [CommRing T] [IsDomain T] (jT : T →+* Ω), Function.Injective jT → ∀ (A : PolAV (Sp Ω)) (P : PolAV (Sp T)) (φ : A.A.left ⟶ P.A.left), IsGrpPullback A.A P.A (spMap jT) φ → ∀ (x : baseOver (Sp Ω) ⟶ A.A) (y : baseOver (Sp T) ⟶ P.A) (k : ℕ), x.left ≫ φ = spMap jT ≫ y.left → x ^ k = 1 → y ^ k = 1 := by
  first | exact @GlobalTheory.Mum.pow_eq_one_of_isGrpPullback_of_injective | exact GlobalTheory.Mum.pow_eq_one_of_isGrpPullback_of_injective | (intros; apply GlobalTheory.Mum.pow_eq_one_of_isGrpPullback_of_injective <;> assumption)
end _root_.GlobalTheory.T
