-- Prove2me | solution 1 for GlobalTheory.PresCharts.exists_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:29:31.554164+00:00
-- url     : https://prove2.me/submissions/6b90671d-f2a9-4222-ba7b-dc7029cd9548

import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_71.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartsSquareZeroPresentedScheme
import Theorems.hex_1c.hex_3a.Thm_GlobalTheory_PresCharts_res_chartSec
import Theorems.hex_0c.hex_fe.Thm_GlobalTheory_PresCharts_injective_of_isPullback
import Theorems.hex_b7.hex_01.Thm_GlobalTheory_PresCharts_le_preimage_chartOpen
import Theorems.hex_72.hex_b3.Thm_GlobalTheory_PresCharts_preimage_chartOpen_eq
import Theorems.hex_a8.hex_ac.Thm_GlobalTheory_PresCharts_appLE_chartSec
import Theorems.hex_6b.hex_53.Thm_GlobalTheory_PresCharts_chartSec_chartInv
import Theorems.hex_c1.hex_8c.Thm_GlobalTheory_PresCharts_chartInv_eq_iff
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory.PresCharts
namespace GlobalTheory.PresCharts
theorem _root_.solution : ∀ (R R₀ : Type) [CommRing R] [CommRing R₀] (I : Ideal R) (hI : I ^ 2 = 0) (π : R →+* R₀) (hπ : Function.Surjective π) (hk : RingHom.ker π = I) (X₀ : Scheme.{0}) (s₀ : X₀ ⟶ Sp R₀) (S : Sys I π s₀) (X : Scheme.{0}) (s : X ⟶ Sp R) (i : X₀ ⟶ X) (P : S.Presents s i), IsPullback i s₀ s (spMap π) → ∃ (V : AffOp X₀ → X.Opens) (hV : ∀ ⦃T T' : AffOp X₀⦄, (T ⟶ T') → V T' ≤ V T) (hi : ∀ T, T.unop.1 ≤ i ⁻¹ᵁ V T) (e : ∀ T, S.F.obj T →+* Γ(X, V T)), (∀ T, i ⁻¹ᵁ V T = T.unop.1) ∧ (∀ (T T' : AffOp X₀) (a : T ⟶ T') (b : S.F.obj T), e T' (mp S.F a b) = resG X (hV a) (e T b)) ∧ ∀ T b, (i.appLE (V T) T.unop.1 (hi T)).hom (e T b) = S.p T b := by
  intro R R₀ _ _ I hI π hπ hk X₀ s₀ S X s i P h
  have hinj := injective_of_isPullback hπ h
  refine ⟨chartOpen P, chartOpen_le P, le_preimage_chartOpen P, chartInv P,
    preimage_chartOpen_eq hI hinj P, fun T T' a b ↦ ?_, fun T b ↦ ?_⟩
  · rw [chartInv_eq_iff]
    have := congrArg (fun f ↦ f.hom (chartInv P T b)) (res_chartSec P a)
    refine this.trans ?_
    change (mp S.F a) ((chartSec P T).hom (chartInv P T b)) = _
    rw [chartSec_chartInv]
  · have := congrArg (fun f ↦ f.hom (chartInv P T b)) (appLE_chartSec P T (le_preimage_chartOpen P T))
    refine this.trans ?_
    change S.p T ((chartSec P T).hom (chartInv P T b)) = _
    rw [chartSec_chartInv]
end GlobalTheory.PresCharts
