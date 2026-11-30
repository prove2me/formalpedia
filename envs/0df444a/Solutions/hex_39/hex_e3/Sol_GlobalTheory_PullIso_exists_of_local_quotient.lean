-- Prove2me | solution 1 for GlobalTheory.PullIso.exists_of_local_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:37:30.273032+00:00
-- url     : https://prove2.me/submissions/0fd8920c-8f66-4ab7-9657-bdbc0a5a37ab

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_1d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemicharacterSqEqOneOfSymmetric
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_26.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoPowOfHermFormPullEq
import Theorems.hex_7a.hex_a4.Thm_GlobalTheory_PullIso_val_resG
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_95.hex_88.Thm_GlobalTheory_PullIso_val_unit_inv
import Theorems.hex_1b.hex_12.Thm_GlobalTheory_ComplexPoints_opens_le_of_complexPoints
import Theorems.hex_ff.hex_8c.Thm_GlobalTheory_CubeValues_le_preimage_inf
import Theorems.hex_09.hex_49.Thm_GlobalTheory_SymmetricSemicharacter_valueRules
import Theorems.hex_ad.hex_8c.Thm_P2M_GlobalTheory_ComplexPoints_eq_of_valAt__eq_437ab7d0d2f0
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
    {E I : Type} (e : E → (Sp ℂ ⟶ X)) (he : ∀ x : Sp ℂ ⟶ X, x ≫ p = 𝟙 _ → ∃ z, e z = x)
    (W : X.Opens) (φ : E → ℂ) (a b : I → Γ(X, W))
    (hb : ∀ z, ⊤ ≤ e z ⁻¹ᵁ W → ∃ i, valAt' (e z) W (b i) ≠ 0)
    (hab : ∀ i z, ⊤ ≤ e z ⁻¹ᵁ W → valAt' (e z) W (a i) = φ z * valAt' (e z) W (b i)) :
    ∃ c : Γ(X, W), ∀ z, ⊤ ≤ e z ⁻¹ᵁ W → valAt' (e z) W c = φ z := by
  have hu : ∀ i, IsUnit (resG X (X.basicOpen_le (b i)) (b i)) := fun i =>
    X.toRingedSpace.isUnit_res_basicOpen (b i)
  let q : ∀ i, Γ(X, X.basicOpen (b i)) := fun i =>
    resG X (X.basicOpen_le (b i)) (a i) * ((hu i).unit⁻¹).val
  have hq : ∀ i z, ⊤ ≤ e z ⁻¹ᵁ X.basicOpen (b i) → valAt' (e z) _ (q i) = φ z := fun i z hz => by
    have hW : ⊤ ≤ e z ⁻¹ᵁ W := fun y hy => X.basicOpen_le (b i) (hz hy)
    have hne := ((valueRules X (e z)).2.2.2.2.1 W (b i)).1 hz
    simp only [q]
    rw [val_mul _ hz, val_unit_inv _ hz, IsUnit.unit_spec, val_resG _ _ hz, val_resG _ _ hz,
      hab i z hW, mul_inv_cancel_right₀ hne]
  have hc : W ≤ ⨆ i, X.basicOpen (b i) := opens_le_of_complexPoints p _ _ fun x hx hW => by
    obtain ⟨z, rfl⟩ := he x hx
    obtain ⟨i, hi⟩ := hb z hW
    exact fun y hy => le_iSup (fun i => X.basicOpen (b i)) i
      (((valueRules X (e z)).2.2.2.2.1 W (b i)).2 hi hy)
  obtain ⟨c, hc', -⟩ := X.sheaf.existsUnique_gluing' (fun i => X.basicOpen (b i)) W
    (fun i => homOfLE (X.basicOpen_le (b i))) hc q (fun i j => by
      refine eq_of_valAt'_eq p (X.basicOpen (b i) ⊓ X.basicOpen (b j)) _ _ fun x hx hij => ?_
      obtain ⟨z, rfl⟩ := he x hx
      obtain ⟨hi, hj⟩ := (le_preimage_inf _ _ _).1 hij
      exact ((val_resG _ inf_le_left hij (q i)).trans (hq i z hi)).trans
        ((val_resG _ inf_le_right hij (q j)).trans (hq j z hj)).symm)
  refine ⟨c, fun z hW => ?_⟩
  obtain ⟨i, hi⟩ := hb z hW
  have hz := ((valueRules X (e z)).2.2.2.2.1 W (b i)).2 hi
  rw [← hq i z hz, ← val_resG _ (X.basicOpen_le (b i)) hz c]
  exact congrArg _ (hc' i)
end GlobalTheory.PullIso
