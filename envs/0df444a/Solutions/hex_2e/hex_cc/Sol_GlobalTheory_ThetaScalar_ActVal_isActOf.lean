-- Prove2me | solution 1 for GlobalTheory.ThetaScalar.ActVal.isActOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:03:40.676548+00:00
-- url     : https://prove2.me/submissions/f35e5ea7-8ba6-467b-9f25-e1280ab76e46

import Mathlib
import Definitions.hex_bd.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SquareUnits
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Theorems.hex_6b.hex_df.Thm_GlobalTheory_ThetaScalar_translT_snd_left
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaScalar
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
  ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic ReciprocityTheory.ChartRestriction.G.H1.SquareUnits
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ} {T : Over S}
namespace GlobalTheory.ThetaScalar
namespace ActVal
theorem _root_.solution (hL : L.IsLB) {θ : ThetaGrp A L k T} {s s' : LB.Sec (LPow A L k T)} (h : ActVal θ s s') :
    IsActOf A L k θ s s' := by
  intro j
  refine fn_ext fun y hy => ?_
  choose I hI using fun χ : (T ⊗ A).left ⟶ A.left => exists_chart hL (χ y)
  have hI' : Good L y I := hI
  have e := h _ (𝟙 _) y I hI'
  have h0 := chart_le_zero A L (translPt A θ.pt) j hy
  have h1 := chart_le_pull A L (translT A θ.pt) (translPt A θ.pt) (lift_snd _ _) j hy
  refine (gs_res (𝟙 _) y _ hy _).trans (Eq.trans ?_ ((gs_mul (𝟙 _) y _ hy _ _).trans (congrArg₂ (· * ·)
    (gs_unit (𝟙 _) y _ hy _) ((gs_res (𝟙 _) y _ hy _).trans (gs_pull (𝟙 _) _ y _ h1 _)))).symm)
  have a := sec_trans (K := Fin 1) (φ := fun _ => (snd T A).left) (ε := fun _ => k) s' (𝟙 _) y h0 (hI'.mem _ _)
  have b := sec_trans (K := Fin 1) (φ := fun _ => (snd T A).left) (ε := fun _ => k) s
    (𝟙 _ ≫ (translT A θ.pt).left) y h1 (hI'.mem _ _)
  have c := gen_trans (K := Fin 2) (φ := ![(snd T A).left, (translPt A θ.pt).left]) (ε := ![k, -k]) θ.isGen (𝟙 _) y
    hy (hI'.mem _ _)
  refine a.trans (Eq.trans ?_ (congrArg₂ (· * ·) (congrArg Units.val c) b).symm)
  refine (congrArg _ e).trans ?_
  have d : trF (L := L) ![(snd T A).left, (translPt A θ.pt).left] ![k, -k] (𝟙 _) y j
        (fun i => I (𝟙 _ ≫ ![(snd T A).left, (translPt A θ.pt).left] i)) *
      trF (L := L) (fun _ : Fin 1 => (snd T A).left) (fun _ => k) (𝟙 _ ≫ (translT A θ.pt).left) y (fun _ => j 1)
        (fun _ => I ((𝟙 _ ≫ (translT A θ.pt).left) ≫ (snd T A).left)) =
      trF (L := L) (fun _ : Fin 1 => (snd T A).left) (fun _ => k) (𝟙 _) y (fun _ => j 0)
        (fun _ => I (𝟙 _ ≫ (snd T A).left)) := by
    have e₁ : (𝟙 _ ≫ (translT A θ.pt).left) ≫ (snd T A).left = 𝟙 _ ≫ (translPt A θ.pt).left := by
      rw [Category.assoc, translT_snd_left]
    unfold trF
    rw [Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one, e₁]
    show _ ^ k * _ ^ (-k) * _ ^ k = _ ^ k
    rw [zpow_neg]
    exact inv_mul_cancel_right _ _
  rw [← d, Units.val_mul, Units.val_mul, _root_.mul_mul_mul_comm]
  simp only [_root_.mul_assoc]
  rfl
end ActVal
end GlobalTheory.ThetaScalar
