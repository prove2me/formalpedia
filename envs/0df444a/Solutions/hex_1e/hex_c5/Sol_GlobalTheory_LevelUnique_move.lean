-- Prove2me | solution 1 for GlobalTheory.LevelUnique.move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:18:52.889393+00:00
-- url     : https://prove2.me/submissions/ca7a98b4-c83e-4b0f-9882-c67f5c9828de

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_ff.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOfSameRatios
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_5c.hex_cb.Thm_GlobalTheory_ConstFam_exists_sec_up
import Theorems.hex_60.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_pullSec
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_ad.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_pullSec
import Theorems.hex_52.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_formEq_of_add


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
open GlobalTheory GlobalTheory.LevelUnique
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
  ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic ReciprocityTheory.ChartRestriction.G.H1.SquareUnits GlobalTheory.ThetaScalar
namespace GlobalTheory.LevelUnique
theorem _root_.solution {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {g : X' ⟶ X} (hL : L.IsLB) (hL' : L'.IsLB)
    (w : LB.Iso L' (L.pull g)) (hw : w.IsGen) (π : Y' ⟶ X') (q : Y ⟶ X) (h : Y' ⟶ Y) (h' : Y ⟶ Y')
    (hψ : π ≫ g = h ≫ q) (hh : h ≫ h' = 𝟙 _) (hh' : h' ≫ h = 𝟙 _) (m : ℤ) :
    (∀ t : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => q) (fun _ => m)),
      ∃ a : LB.Sec (LB.LinComb L' (K := Fin 1) (fun _ => π) (fun _ => m)),
        ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) J J', Good L z J → Good L' z J' →
          sval t (r ≫ h) z J = (ConstFam.wVal w z J J' (r ≫ π) ^ m).val * sval a r z J') ∧
    (∀ a : LB.Sec (LB.LinComb L' (K := Fin 1) (fun _ => π) (fun _ => m)),
      ∃ t : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => q) (fun _ => m)),
        ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) J J', Good L z J → Good L' z J' →
          sval t (r ≫ h) z J = (ConstFam.wVal w z J J' (r ≫ π) ^ m).val * sval a r z J') := by
  refine ⟨fun t => ?_, fun a => ?_⟩
  · obtain ⟨a, ha⟩ := ConstFam.exists_secThrough (φ' := fun _ : Fin 1 => π) hw hL hL' (fun _ => hψ) t
    refine ⟨a, fun Z r z J J' hJ hJ' => (ha.sval (fun _ => hψ) r hJ hJ').trans ?_⟩
    rw [Fin.prod_univ_one]
  · obtain ⟨t₀, ht₀⟩ := ConstFam.exists_sec_up ((isGen_iff w).1 hw) hL hL' a
    have H : ConstFam.SecThrough w (fun _ : Fin 1 => π) (fun _ => π ≫ g) (fun _ => m) a t₀ (𝟙 _) :=
      fun Z r z p q hp hq => by
        rw [Category.comp_id]
        exact ht₀ Z r z p q (Set.mem_iInter.2 hp) (Set.mem_iInter.2 hq)
    have hq : h' ≫ π ≫ g = q := by rw [hψ, ← Category.assoc, hh', Category.id_comp]
    obtain ⟨t, ht⟩ := exists_sec hL (K' := Fin 1) (φ' := fun _ => q) (ε' := fun _ => m)
      (formEq_of_add fun U _ h => by rw [Fin.sum_univ_one, Fin.sum_univ_one, hq]) (pullSec t₀ h')
    refine ⟨t, fun Z r z J J' hJ hJ' => (ht Z _ z J hJ).trans ((sval_pullSec _ _ _ z hJ).trans ?_)⟩
    rw [Category.assoc, hh]
    refine (H.sval (fun _ => (Category.id_comp _).symm) r hJ hJ').trans ?_
    rw [Fin.prod_univ_one]
end GlobalTheory.LevelUnique
