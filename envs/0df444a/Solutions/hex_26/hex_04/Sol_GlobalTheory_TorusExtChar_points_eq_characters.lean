-- Prove2me | solution 1 for GlobalTheory.TorusExtChar.points_eq_characters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:59:19.278724+00:00
-- url     : https://prove2.me/submissions/f8f8a673-c190-4ea7-b935-643604e50969

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtensionComplexPointsEqCharacters
import Theorems.hex_e9.hex_26.Thm_GlobalTheory_TorusExtChar_corr_of_genVal
import Theorems.hex_22.hex_34.Thm_GlobalTheory_TorusExtChar_eq_of_genVal
import Theorems.hex_c1.hex_17.Thm_GlobalTheory_TorusExtChar_exists_genVal
import Theorems.hex_f8.hex_2e.Thm_GlobalTheory_TorusExtChar_exists_log
import Theorems.hex_c9.hex_52.Thm_GlobalTheory_TorusExtChar_toUnit_left
import Theorems.hex_eb.hex_81.Thm_GlobalTheory_TorusExtChar_isLift_gt
import Theorems.hex_68.hex_62.Thm_GlobalTheory_TorusExtChar_mult_iff
import Theorems.hex_d7.hex_e4.Thm_GlobalTheory_TorusExtChar_eq_pt
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_79.hex_74.Thm_GlobalTheory_FrameValue_genVal_ne_zero
import Theorems.hex_46.hex_39.Thm_GlobalTheory_FrameValue_genVal_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.TorusExtChar
open CubeValues SymmetricSemicharacter FrameValue
namespace GlobalTheory.TorusExtChar
theorem _root_.solution : ∀ [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (D : Out.DegPre ℂ) (g : ℕ) (u : HolUnif D.P.A D.P.L g) (Hm : Matrix (Fin g) (Fin g) ℂ) (χ : u.Λ → ℂ) (ct : D.X →+ (Fin g → ℂ)), u.IsAH Hm χ → u.IsRig D.rig → (∀ x, u.ex (ct x) = D.c x) → ∀ z : Fin g → ℂ, (∀ lam : D.X →+ ℂ, ∃! p : Out.GtPtF D ℂ, (show Sp ℂ ⟶ _ from p.b.left) = (u.ex z).left ∧ ∀ x, FrameValue.genVal u D.P.isLB (p.s x) (show Sp ℂ ⟶ _ from 𝟙 (Sp ℂ)) ![ct x + z, ct x, z, 0] = eTwoPi (lam x)) ∧ ∀ p : Out.GtPtF D ℂ, (show Sp ℂ ⟶ _ from p.b.left) = (u.ex z).left → ∃ lam : D.X →+ ℂ, ∀ x, FrameValue.genVal u D.P.isLB (p.s x) (show Sp ℂ ⟶ _ from 𝟙 (Sp ℂ)) ![ct x + z, ct x, z, 0] = eTwoPi (lam x) := by
  intro _ _ D g u Hm χ ct h _ hc z
  refine ⟨fun lam => ?_, ?_⟩
  · choose s hs hv using fun x => exists_genVal D.P.isLB Out.DegPre.gtε (isLift_gt hc z x)
      (c := eTwoPi (lam x)) (Complex.exp_ne_zero _)
    refine ⟨⟨pt u z, s, hs, ?_, fun x x' => ?_⟩, ⟨toUnit_left _, hv⟩, ?_⟩
    · refine corr_of_genVal D.P.isLB (hs 0) (fun i j => (map_one _).trans ?_) (isLift_gt hc z 0) (z' := PEmpty.elim)
        (fun k => k.elim) (fun f => ?_) ((hv 0).trans (Eq.trans ?_ (genVal_one D.P.isLB _ _).symm))
      · exact ((congrArg₂ (· * ·) (Fintype.prod_empty _) (map_one _)).trans (_root_.mul_one _)).symm
      · simp [Fin.prod_univ_four, Out.DegPre.gtε]
      · simp [eTwoPi]
    · refine (mult_iff h hc z s hs x x').2 ((hv _).trans (Eq.trans ?_ (congrArg₂ (· * ·) (hv x) (hv x')).symm))
      simp [eTwoPi, mul_add, Complex.exp_add]
    · rintro ⟨b, s', hs', h₀, hm⟩ ⟨hb, hv'⟩
      obtain rfl : b = pt u z := eq_pt hb
      obtain rfl : s' = s := funext fun x => eq_of_genVal D.P.isLB (hs' x) (hs x) (isLift_gt hc z x)
        ((hv' x).trans (hv x).symm)
      rfl
  · rintro ⟨b, s, hs, h₀, hm⟩ hb
    obtain rfl : b = pt u z := eq_pt hb
    exact exists_log _ (fun x => genVal_ne_zero D.P.isLB _ (isLift_gt hc z x))
      fun x x' => (mult_iff h hc z s hs x x').1 (hm x x')
end GlobalTheory.TorusExtChar
