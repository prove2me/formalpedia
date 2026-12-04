-- Prove2me | solution 1 for GlobalTheory.UT.PullDescent.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:14:55.051312+00:00
-- url     : https://prove2.me/submissions/950b0ff0-6d29-45a1-841f-343e1c497802

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqTopOfThick
import Definitions.hex_76.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DescentPowerIsoEndomorphismAbelianPartUniformiza
import Theorems.hex_b4.hex_b2.Thm_GlobalTheory_UT_PullDescent_exists_descent
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.PullDescent
namespace GlobalTheory.UT.PullDescent
theorem _root_.solution : LL → AllU fun {R} _ _ {I} {D} {A} {G} _ _ U => ∀ (E : EndU U.toUnifPre) (k' k : ℕ) (β : LB.Gen (LB.LinComb U.LG.L (K := Fin 3) ![𝟙 _, E.aG.left, (1 : G ⟶ G).left] ![(k' : ℤ), -(k : ℤ), (k : ℤ) - k'])), β.IsGen → LB.Gen.Corr U.LG.L _ _ _ _ (LB.pullGen U.LG.L _ _ β (eSec G)) (LB.oneGen U.LG.L) → ∃ κ : LB.Gen (kapLB D.toPre E.aB k' k), Normd κ ∧ ∀ (e : ℕ) (Z : Scheme.{0}) (x o : Z ⟶ (thickObj R I e G).left) (z : Z) (JG) (J), Good U.LG.L z JG → Good D.toPre.P.L z J → o = x ≫ (1 : thickObj R I e G ⟶ thickObj R I e G).left → ∀ W : (Z ⟶ (thickObj R I e G).left) → (Z.presheaf.stalk z)ˣ, (∀ y, W y = gw (U.w e) y z (J (y ≫ (U.gt e).pG.left)) (fun _ => JG (y ≫ (fstG I e G).left))) → val κ (x ≫ (U.gt e).pG.left) z J = val β (x ≫ (fstG I e G).left) z JG * W x ^ (k' : ℤ) * W (x ≫ ((Over.pullback (thick R I e)).map E.aG).left) ^ (-(k : ℤ)) * W o ^ ((k : ℤ) - k') := by
  intro hL R _ _ _ I hI D A G _ _ hS U E k' k β hβ hn
  have := hI.2.2.2
  have := E.homG
  have := E.homB
  have : ∀ i, IsMonHom ((![𝟙 G, E.aG, 1] : Fin 3 → (G ⟶ G)) i) := fun i => by
    fin_cases i
    exacts [inferInstanceAs (IsMonHom (𝟙 G)), E.homG, inferInstanceAs (IsMonHom (toUnit G ≫ η[G]))]
  have : ∀ i, IsMonHom ((![𝟙 _, E.aB, 1] : Fin 3 → (D.toPre.P.A ⟶ D.toPre.P.A)) i) := fun i => by
    fin_cases i
    exacts [inferInstanceAs (IsMonHom (𝟙 _)), E.homB, inferInstanceAs (IsMonHom (toUnit _ ≫ η[D.toPre.P.A]))]
  obtain ⟨κ, hκ, hv⟩ := exists_descent U.toUnifPre hL.1.globalFns hS (fun V _ c => by
      rw [Fin.prod_univ_three]
      show c ^ (k' : ℤ) * c ^ (-(k : ℤ)) * c ^ ((k : ℤ) - k') = 1
      rw [← zpow_add, ← zpow_add, show (k' : ℤ) + -(k : ℤ) + ((k : ℤ) - k') = 0 by ring, zpow_zero])
    ![𝟙 G, E.aG, 1] ![𝟙 _, E.aB, 1] (fun e i => by
      have := (U.gt e).q_hom
      fin_cases i
      · show (Over.pullback (thick R I e)).map (𝟙 G) ≫ _ = _ ≫ (Over.pullback (thick R I e)).map (𝟙 _)
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      · exact E.q_lin e
      · show (Over.pullback (thick R I e)).map (1 : G ⟶ G) ≫ _ =
          _ ≫ (Over.pullback (thick R I e)).map (1 : D.toPre.P.A ⟶ D.toPre.P.A)
        rw [CategoryTheory.Functor.map_one, CategoryTheory.Functor.map_one, MonObj.one_comp, MonObj.comp_one])
    (fun i => by fin_cases i <;> rfl)
    (ψ := ![𝟙 _, E.aB.left, (1 : D.toPre.P.A ⟶ D.toPre.P.A).left]) (fun i => by fin_cases i <;> rfl) β hβ hn
  refine ⟨κ, hκ, fun e Z x o z JG J hG hJ ho W hW => ?_⟩
  obtain rfl : W = TorusInvariance.wVal U.toUnifPre e z J JG := funext hW
  rw [hv e Z x z JG J hG hJ, Fin.prod_univ_three, ← _root_.mul_assoc, ← _root_.mul_assoc, ho]
  have e₀ : x ≫ ((Over.pullback (thick R I e)).map (𝟙 G)).left = x := by
    rw [CategoryTheory.Functor.map_id]; exact Category.comp_id _
  have e₂ : ((Over.pullback (thick R I e)).map (1 : G ⟶ G)) = (1 : thickObj R I e G ⟶ thickObj R I e G) :=
    CategoryTheory.Functor.map_one _
  rw [← e₂]
  exact congrArg (fun q => _ * TorusInvariance.wVal U.toUnifPre e z J JG q ^ (k' : ℤ) * _ * _) e₀
end GlobalTheory.UT.PullDescent
