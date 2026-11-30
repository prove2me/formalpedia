-- Prove2me | solution 1 for GlobalTheory.UT.ExactTerm.exists_good_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T07:39:41.057843+00:00
-- url     : https://prove2.me/submissions/e6e3a5a2-1bd3-4ea8-85d8-916b2b04b1e1

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGeneratorNeZero
import Theorems.hex_18.hex_95.Thm_P2M_GlobalTheory_UT_ExactTerm_gs_zero__468200f368b6
import Theorems.hex_5a.hex_03.Thm_GlobalTheory_UT_ExactTerm_isUnit_top_of_ne_zero
import Theorems.hex_e4.hex_bb.Thm_GlobalTheory_ThetaAct_sv_ext
import Theorems.hex_f4.hex_29.Thm_GlobalTheory_ThetaPtMove_exists_secRel
import Theorems.hex_e1.hex_f4.Thm_GlobalTheory_ThetaPtMove_over_mul
import Theorems.hex_42.hex_57.Thm_GlobalTheory_ThetaPtMove_over_one
import Theorems.hex_8f.hex_c1.Thm_GlobalTheory_ThetaPtMove_over_pow
import Theorems.hex_05.hex_75.Thm_GlobalTheory_ThetaPtMove_psi_ptSec
import Theorems.hex_bd.hex_b8.Thm_GlobalTheory_ThetaPtMove_sv_of_isValueAt
import Theorems.hex_57.hex_ee.Thm_GlobalTheory_WeilPull_exists_psi_inv
import Theorems.hex_55.hex_05.Thm_P2M_GlobalTheory_FieldBaseChange_gs_zero__47fb152d3439
import Theorems.hex_23.hex_11.Thm_P2M_GlobalTheory_UT_CoefBasic_exists_good__0c0484e460d1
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.ExactTerm
open GlobalTheory.ThetaPtMove
namespace GlobalTheory.UT.ExactTerm
theorem _root_.solution (hG : GoodPtSt) (hB : PolBaseChangeSt) {S : Scheme.{0}} (P : PolAV S) {K : Type} [Field K]
    [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ S) {n : ℕ} (hn : 2 ≤ n) (hK : (n : K) ≠ 0)
    (th₀ : LB.Sec (LPow P.A P.L 1 (Over.mk t))) (h₀ : SecM.ofSec P.A th₀ ≠ 0) (a : Over.mk t ⟶ P.A) :
    ∃ x : Over.mk t ⟶ P.A, x ^ n = 1 ∧ ∀ z J, Good P.L z J →
      IsUnit (VVRank.sv P.A th₀ (ptSecT P.A (a * x)).left z J) := by
  obtain ⟨Q, g, hg, -, hm, t', ht'⟩ := hB S _ t P
  have hp : IsGrpPullback Q.A P.A t g := ⟨hg, fun T x y x₀ y₀ hx hy => by
    have ex : x₀ = Out.toBase hg.w x := Over.OverMorphism.ext hx
    have ey : y₀ = Out.toBase hg.w y := Over.OverMorphism.ext hy
    rw [ex, ey, ← hm]; rfl⟩
  obtain ⟨w, hw⟩ := LBIso.symm (⟨t', ht'⟩ : LBIso _ _)
  let τ : (baseOver (Spec (CommRingCat.of K))).left ⟶ (Over.mk t).left := 𝟙 _
  have : IsIso τ := inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of K))))
  have hτ : τ ≫ (Over.mk t).hom = (baseOver (Spec (CommRingCat.of K))).hom ≫ t := rfl
  obtain ⟨th, hth⟩ := exists_secRel hp τ hτ hw P.isLB Q.isLB th₀
  have hne : SecM.ofSec Q.A th ≠ 0 := fun e => h₀ (ThetaAct.sv_ext P.isLB fun y J hJ => by
    obtain ⟨χ, -, h₂⟩ := WeilPull.exists_psi_inv hp τ hτ
    have h₂' : χ ≫ psi hp τ hτ = 𝟙 _ := h₂
    obtain ⟨J', hJ'⟩ := CoefBasic.exists_good' Q.isLB y
    have q := hth _ χ y J J' hJ hJ'
    have q₀ : VVRank.sv Q.A th χ y J' = 0 :=
      (congrArg (fun u => ThetaAct.sv u χ y J') e).trans
        (gs_zero' χ y _ (hJ'.mem (fun _ : Fin 1 => (snd _ Q.A).left) χ))
    rw [h₂', q₀, MulZeroClass.mul_zero] at q
    exact q.trans (gs_zero' _ y _ (hJ.mem (fun _ : Fin 1 => (snd _ P.A).left) (𝟙 _))).symm)
  let a' : baseOver (Spec (CommRingCat.of K)) ⟶ Q.A :=
    Over.homMk (hg.lift a.left (𝟙 _) ((Over.w a).trans (Category.id_comp t).symm)) (hg.lift_snd _ _ _)
  have ha : τ ≫ a.left = a'.left ≫ g := (Category.id_comp _).trans (hg.lift_fst _ _ _).symm
  obtain ⟨x', hx', ρ, v, -, hv, hv₀⟩ := hG K Q n hn hK th hne a'
  let x : Over.mk t ⟶ P.A := Over.homMk (x'.left ≫ g) (by
    rw [Category.assoc, hg.w, ← Category.assoc, Over.w x']; exact Category.id_comp _)
  have hx : τ ≫ x.left = x'.left ≫ g := Category.id_comp _
  refine ⟨x, ?_, fun z J hJ => ?_⟩
  · have e₁ := over_pow hp τ hτ hx n
    rw [hx', ← over_one hp τ hτ] at e₁
    exact Over.OverMorphism.ext ((cancel_epi τ).1 e₁)
  · obtain ⟨J', hJ'⟩ := CoefBasic.exists_good' Q.isLB z
    have q := hth _ (𝟙 _ ≫ (ptSecT Q.A (a' * x')).left) z J J' hJ hJ'
    rw [sv_of_isValueAt hv (𝟙 _) z hJ', Category.assoc, psi_ptSec hp τ hτ (over_mul hp τ hτ ha hx)] at q
    have e : 𝟙 _ ≫ τ ≫ (ptSecT P.A (a * x)).left = (ptSecT P.A (a * x)).left :=
      (Category.id_comp _).trans (Category.id_comp _)
    rw [e] at q
    rw [q, gs_eq _ z ⊤ trivial]
    exact (Units.isUnit _).mul ((((isUnit_top_of_ne_zero hv₀).map _).map _).mul (Units.isUnit _))
end GlobalTheory.UT.ExactTerm
