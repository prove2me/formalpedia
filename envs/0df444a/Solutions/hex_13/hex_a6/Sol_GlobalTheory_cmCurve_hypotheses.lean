-- Prove2me | solution 1 for GlobalTheory.cmCurve_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:51:54.656544+00:00
-- url     : https://prove2.me/submissions/3ff5ac9a-7124-47d7-808a-f75025cc0edd

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_62.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ModularJExpansionAndPolynomialAndIsIntegral
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_DedekindZetaEqSumRealEisenstein
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Theorems.hex_44.hex_18.Thm_GlobalTheory_exists_quadraticField_sq_eq_neg
import Theorems.hex_c1.hex_90.Thm_GlobalTheory_discr_eq_neg_of_sq_eq
import Theorems.hex_83.hex_c1.Thm_GlobalTheory_exists_isIdealClassPoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped UpperHalfPlane
open GlobalTheory
variable {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory
theorem _root_.solution :
    (7 ≤ 7 ∧ Squarefree 7 ∧ 7 % 4 = 3) ∧ (7 ≤ 23 ∧ Squarefree 23 ∧ 23 % 4 = 3) ∧
    ∀ d : ℕ, 7 ≤ d → Squarefree d → d % 4 = 3 → ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ (∃ r : K, r ^ 2 = -(d : K)) ∧ discr K = -d ∧ Nonempty (K →+* ℂ) ∧
      ∀ σ : K →+* ℂ, ∃ τ : ClassGroup (𝓞 K) → ℍ, ∀ C, IsIdealClassPoint σ C (τ C) := by
  refine ⟨⟨le_rfl, (by norm_num : Nat.Prime 7).squarefree, rfl⟩,
    ⟨by norm_num, (by norm_num : Nat.Prime 23).squarefree, rfl⟩, fun d h7 hs h4 => ?_⟩
  obtain ⟨K, _, h2, r, hr⟩ := exists_quadraticField_sq_eq_neg (d := d) (by omega)
  have hD := discr_eq_neg_of_sq_eq h2 hs h4 hr
  refine ⟨K, inferInstance, inferInstance, h2, ⟨r, hr⟩, hD, ⟨algebraMap K ℂ⟩, fun σ => ?_⟩
  choose τ hτ using exists_isIdealClassPoint h2 hD σ
  exact ⟨τ, hτ⟩
end GlobalTheory
