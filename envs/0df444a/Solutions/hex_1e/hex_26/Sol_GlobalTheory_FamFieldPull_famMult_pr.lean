-- Prove2me | solution 1 for GlobalTheory.FamFieldPull.famMult_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:00:36.72515+00:00
-- url     : https://prove2.me/submissions/4a02e7b5-3baf-408c-be5e-2c7bd997be33

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_d6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamFieldPull
import Theorems.hex_a6.hex_d9.Thm_GlobalTheory_FamFieldPull_pmaps_val
import Theorems.hex_07.hex_05.Thm_GlobalTheory_FamFieldPull_cPoint_left_pr
import Theorems.hex_ab.hex_21.Thm_GlobalTheory_BoxFamily_famMult_val
import Theorems.hex_8d.hex_27.Thm_GlobalTheory_BoxFamily_prod_delta_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_9e.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pmaps_psi
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FamFieldPull
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') (F : Type) [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
variable (hT : (TF (R := R') F).hom ≫ specOf φ = (TF (R := R) F).hom)
  {Θ : (DegPre.BF D' F).left ⟶ (DegPre.BF D F).left}
  (h₁ : Θ ≫ (fst (TF (R := R) F) D.P.A).left = (fst (TF (R := R') F) D'.P.A).left)
  (h₂ : Θ ≫ (DegPre.prB D F).left = (DegPre.prB D' F).left ≫ prA hD)
include hT h₁ h₂
omit h₁ h₂
namespace GlobalTheory.FamFieldPull
theorem _root_.solution (k : ℕ) (α mu : D'.X) (y : Sp F) {J J'} (hJ : Good D.P.L y J) (hJ' : Good D'.P.L y J') :
    val (Z := Sp F) (DegPre.famMult D F k (hD.xe mu) (hD.xe α)) (𝟙 _) y J =
      (∏ a, wGerm hD.w y J J' ((DegPre.zF D' F).left ≫ DegPre.deltaφ D' F k α mu a) ^ DegPre.deltaε k a) *
        val (Z := Sp F) (DegPre.famMult D' F k mu α) (𝟙 _) y J' := by
  have hj : jFK (R := R') F ≫ jK R' ≫ spMap φ = jFK (R := R) F ≫ jK R := (Category.assoc _ _ _).symm.trans hT
  have hh : (𝟙 (Sp F) : (TF (R := R') F).left ⟶ (TF (R := R) F).left) ≫ (TF (R := R) F).hom =
    (TF (R := R') F).hom ≫ specOf φ := (Category.id_comp _).trans hT.symm
  have vψ : ∀ χ, vK (D.psi (hD.xe χ)) y J =
      (wGerm hD.w y J J' (cP D' (TF (R := R') F) χ).left)⁻¹ * vK (D'.psi χ) y J' := fun χ => by
    have a₁ : 𝟙 _ ≫ jFK (R := R') F ≫ D'.xK χ = (cP D' (TF (R := R') F) χ).left :=
      (Category.id_comp _).trans (Category.assoc _ _ _).symm
    have e := pmaps_val (pmaps_psi hD F hj χ) (fun _ => by
      have := cPoint_left_pr hD (T' := TF (R := R') F) (T := TF (R := R) F) (𝟙 (Sp F)) hh χ
      exact (congrArg (· ≫ prA hD) (Category.assoc _ _ _).symm).trans
        (this.trans (congrArg (𝟙 (Sp F) ≫ ·) (Category.assoc _ _ _)))) (𝟙 _) y hJ hJ'
    rw [Fintype.prod_unique, zpow_neg_one, a₁, val_pull hJ, val_pull hJ', Category.comp_id] at e
    exact e
  have vρ : vK D.rigK y J = wGerm hD.w y J J' (1 : TF (R := R') F ⟶ D'.P.A).left * vK D'.rigK y J' := by
    have pm := (maps_iff hD.w _ (fun _ => eSec D.P.A) _ D'.rig D.rig (specOf φ) _
      (rigPull_le (prA hD) (specOf φ) hD.he D.P.L) (fun _ => rfl)).1 hD.w_rig
    have e := pmaps_val pm (fun _ => hD.he) (TF (R := R') F).hom y hJ hJ'
    rw [Fintype.prod_unique, zpow_one, hT] at e
    have b₁ : (𝟙 _ ≫ jFK (R := R) F) ≫ (toUnit (TK R)).left = (TF (R := R) F).hom := by rw [Category.id_comp]; rfl
    have b₂ : (𝟙 _ ≫ jFK (R := R') F) ≫ (toUnit (TK R')).left = (TF (R := R') F).hom := by rw [Category.id_comp]; rfl
    refine (val_pull hJ _ _ _).trans (Eq.trans ?_ (congrArg₂ (· * ·) rfl (val_pull hJ' _ _ _).symm))
    rw [b₁, b₂]
    exact e
  have m : val (Z := Sp F) (DegPre.famMult D F k (hD.xe mu) (hD.xe α)) (𝟙 _) y J = vK (D.psi (hD.xe mu)) y J ^ k *
      (vK (D.psi (hD.xe mu + hD.xe α)) y J * (vK (D.psi (hD.xe mu)) y J)⁻¹ * (vK (D.psi (hD.xe α)) y J)⁻¹ *
        (vK D.rigK y J)⁻¹) * vK D.rigK y J ^ k := BoxFamily.famMult_val F hJ k _ _ _
  have m' : val (Z := Sp F) (DegPre.famMult D' F k mu α) (𝟙 _) y J' = vK (D'.psi mu) y J' ^ k *
      (vK (D'.psi (mu + α)) y J' * (vK (D'.psi mu) y J')⁻¹ * (vK (D'.psi α) y J')⁻¹ *
        (vK D'.rigK y J')⁻¹) * vK D'.rigK y J' ^ k := BoxFamily.famMult_val F hJ' k _ _ _
  have p := BoxFamily.prod_delta_zero F D' k α mu (wGerm (Z := Sp F) hD.w y J J')
  refine m.trans (Eq.trans ?_ (congrArg₂ (· * ·) p m').symm)
  rw [← map_add, vψ, vψ, vψ, vρ]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_pow]
  module
end GlobalTheory.FamFieldPull
