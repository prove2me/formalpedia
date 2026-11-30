-- Prove2me | solution 1 for GlobalTheory.TorsionFixedAut.exists_twist_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:32:48.926075+00:00
-- url     : https://prove2.me/submissions/ccede09c-2fc1-442e-b36a-590e530d648d

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_b6.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_EqIdOfFixesTorsion
import Theorems.hex_33.hex_d8.Thm_GlobalTheory_TorsionFixedAut_twistGen_isGen
import Theorems.hex_3a.hex_99.Thm_GlobalTheory_TorsionFixedAut_val_twistGen
import Theorems.hex_a3.hex_f4.Thm_GlobalTheory_TorsionFixedAut_formEq_twist
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TorsionFixedAut
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {X Y Y' : Scheme.{0}} {L : LB X} {K : Type} [Fintype K]
variable {σ : X ⟶ X} (c : LB.Gen (LB.LinComb L (K := Fin 2) ![σ, 𝟙 X] ![1, -1]))
namespace GlobalTheory.TorsionFixedAut
theorem _root_.solution (hL : L.IsLB) (hc : c.IsGen) {φ' : K → (Y' ⟶ X)} (φ : K → (Y ⟶ X)) {ε : K → ℤ}
    (h : Y ⟶ Y') (hh : ∀ k, h ≫ φ' k = φ k ≫ σ) (t : LB.Gen (LB.LinComb L φ' ε)) (ht : t.IsGen) :
    ∃ t' : LB.Gen (LB.LinComb L φ ε), t'.IsGen ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J), Good L z J →
      val t' r z J = val t (r ≫ h) z J * (∏ k, val c (r ≫ φ k) z J ^ ε k)⁻¹ := by
  obtain ⟨t', ht', hv⟩ := exists_gen hL (formEq_twist φ' φ ε h hh)
    (LB.mulGen L _ _ _ _ (LB.pullGen L _ _ t h) (twistGen c φ ε))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.pullGen_isGen _ _ _ _ ht h) (twistGen_isGen c hc φ ε))
  refine ⟨t', ht', fun Z r z J hJ => ?_⟩
  rw [hv Z r z J hJ, val_mul hJ, val_pull hJ, val_twistGen c φ ε r z hJ]
end GlobalTheory.TorsionFixedAut
