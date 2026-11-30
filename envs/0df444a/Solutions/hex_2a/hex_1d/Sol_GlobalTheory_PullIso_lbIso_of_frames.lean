-- Prove2me | solution 1 for GlobalTheory.PullIso.lbIso_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:08:10.957094+00:00
-- url     : https://prove2.me/submissions/02822927-ec42-4f36-8aa6-372cc7912dfe

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_1d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemicharacterSqEqOneOfSymmetric
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_26.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoPowOfHermFormPullEq
import Theorems.hex_95.hex_88.Thm_GlobalTheory_PullIso_val_unit_inv
import Theorems.hex_ff.hex_8c.Thm_GlobalTheory_CubeValues_le_preimage_inf
import Theorems.hex_1c.hex_c7.Thm_GlobalTheory_CubeValues_val_res
import Theorems.hex_8a.hex_99.Thm_GlobalTheory_CubeValues_val_unit_mul
import Theorems.hex_68.hex_5c.Thm_GlobalTheory_CubeValues_val_unit_ne_zero
import Theorems.hex_09.hex_49.Thm_GlobalTheory_SymmetricSemicharacter_valueRules
import Theorems.hex_ad.hex_8c.Thm_P2M_GlobalTheory_ComplexPoints_eq_of_valAt__eq_437ab7d0d2f0
import Theorems.hex_24.hex_cc.Thm_P2M_GlobalTheory_ComplexPoints_isUnit_of_valAt__ne_zero_23aaec802820
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory
open GlobalTheory.PullIso
open CubeValues SymmetricSemicharacter ComplexPoints
variable {X : Scheme.{0}}
namespace GlobalTheory.PullIso
theorem _root_.solution (p : X ⟶ Sp ℂ) [LocallyOfFiniteType p] [IsReduced X]
    {E : Type} (e : E → (Sp ℂ ⟶ X)) (he : ∀ x : Sp ℂ ⟶ X, x ≫ p = 𝟙 _ → ∃ z, e z = x)
    (M N : LB X) (α : M.ι → E → ℂ) (β : N.ι → E → ℂ)
    (hα : ∀ i z, ⊤ ≤ e z ⁻¹ᵁ M.U i → α i z ≠ 0) (hβ : ∀ i z, ⊤ ≤ e z ⁻¹ᵁ N.U i → β i z ≠ 0)
    (hα' : ∀ i j z, ⊤ ≤ e z ⁻¹ᵁ M.U i → ⊤ ≤ e z ⁻¹ᵁ M.U j →
      α i z = valAt' (e z) (M.U i ⊓ M.U j) (M.g i j).val * α j z)
    (hβ' : ∀ i j z, ⊤ ≤ e z ⁻¹ᵁ N.U i → ⊤ ≤ e z ⁻¹ᵁ N.U j →
      β i z = valAt' (e z) (N.U i ⊓ N.U j) (N.g i j).val * β j z)
    (h : ∀ i j, ∃ c : Γ(X, M.U i ⊓ N.U j), ∀ z, ⊤ ≤ e z ⁻¹ᵁ (M.U i ⊓ N.U j) →
      valAt' (e z) _ c = α i z / β j z) : LBIso N M := by
  choose c hc using h
  have hu : ∀ i j, IsUnit (c i j) := fun i j => isUnit_of_valAt'_ne_zero p _ _ fun x hx hij => by
    obtain ⟨z, rfl⟩ := he x hx
    obtain ⟨hi, hj⟩ := (le_preimage_inf _ _ _).1 hij
    rw [hc i j z hij]
    exact div_ne_zero (hα i z hi) (hβ j z hj)
  refine ⟨⟨fun q => (hu q.1 q.2).unit⟩, fun q r => Units.ext ?_⟩
  refine eq_of_valAt'_eq p (M.U q.1 ⊓ N.U q.2 ⊓ (M.U r.1 ⊓ N.U r.2)) _ _ fun x hx hqr => ?_
  obtain ⟨z, rfl⟩ := he x hx
  obtain ⟨hq, hr⟩ := (le_preimage_inf _ _ _).1 hqr
  obtain ⟨hq1, hq2⟩ := (le_preimage_inf _ _ _).1 hq
  obtain ⟨hr1, hr2⟩ := (le_preimage_inf _ _ _).1 hr
  refine ((val_res _ valueRules inf_le_left hqr _).trans (hc q.1 q.2 z hq)).trans (Eq.symm ?_)
  refine (val_unit_mul _ valueRules hqr _ _).trans ?_
  refine (congrArg₂ (· * ·) ((val_unit_mul _ valueRules hqr _ _).trans
    (congrArg₂ (· * ·) (val_res _ valueRules _ hqr (M.g q.1 r.1))
      ((val_unit_inv _ hqr _).trans (congrArg (·⁻¹) (val_res _ valueRules _ hqr (N.g q.2 r.2))))))
    ((val_res _ valueRules inf_le_right hqr _).trans (hc r.1 r.2 z hr))).trans ?_
  have n1 := val_unit_ne_zero _ valueRules ((le_preimage_inf _ _ _).2 ⟨hq2, hr2⟩) (N.g q.2 r.2)
  have n2 := hβ _ z hr2
  rw [hα' q.1 r.1 z hq1 hr1, hβ' q.2 r.2 z hq2 hr2]
  field_simp
end GlobalTheory.PullIso
