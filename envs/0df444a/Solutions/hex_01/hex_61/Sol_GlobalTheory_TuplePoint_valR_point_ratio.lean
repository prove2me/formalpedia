-- Prove2me | solution 1 for GlobalTheory.TuplePoint.valR_point_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:57:40.125803+00:00
-- url     : https://prove2.me/submissions/54026d06-9006-472a-84a0-1d45a5a4eb79

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Theorems.hex_bc.hex_ec.Thm_GlobalTheory_TuplePoint_point_str
import Theorems.hex_b1.hex_8b.Thm_GlobalTheory_ProjFrac_awayToSection_mk
import Theorems.hex_64.hex_cf.Thm_GlobalTheory_ProjPoint_awayLift_mk_mul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_d5.hex_79.Thm_P2M_GlobalTheory_ProjPoint_ofHom_eq_away__d7d4db5ef24f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply


attribute [reassoc] GlobalTheory.TuplePoint.point_str

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG valR lbPow LBIso)
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open GlobalTheory.QCoh.Qcqs GlobalTheory.ProjSpace GlobalTheory.Points
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.TuplePoint
variable {L : Type} [Field L] {X Y : Scheme.{0}}
variable {o : Type} [CommRing o] [Algebra o L]
variable {r M : ℕ}
variable {t : Fin (r + 1) → L} {ht : t ≠ 0}
namespace GlobalTheory.TuplePoint
theorem _root_.solution {i : Fin (r + 1)} (hi : t i ≠ 0) (j : Fin (r + 1)) :
    valR (point o t ht) (chart o r i) (ratio o r i j) = t j / t i := by
  have hu : IsUnit ((aeval t).toRingHom (X i : MvPolynomial (Fin (r + 1)) o)) := by simpa using hi
  have hpre : ⊤ ≤ Proj.awayι (grading o r) (X i) (X_mem o r i) Nat.one_pos ⁻¹ᵁ chart o r i := by
    have e1 := Scheme.Hom.preimage_opensRange
      (Proj.awayι (grading o r) (X i) (X_mem o r i) Nat.one_pos)
    rw [Proj.opensRange_awayι] at e1
    exact e1.ge
  have hmem : (X j : MvPolynomial (Fin (r + 1)) o) ∈ grading o r (1 • 1) := by
    simpa using X_mem o r j
  have hA : ratio o r i j = (Proj.awayToSection (grading o r) (X i)).hom
      (HomogeneousLocalization.Away.mk (grading o r) (X_mem o r i) 1 (X j) hmem) := by
    rw [ProjFrac.awayToSection_mk]
    exact ProjFrac.frac_eq (by ring)
  have key : Proj.awayToSection (grading o r) (X i) ≫
      (Proj.awayι (grading o r) (X i) (X_mem o r i) Nat.one_pos).appLE (chart o r i) ⊤ hpre =
      (Scheme.ΓSpecIso _).inv := by
    set A := Proj.awayι (grading o r) (X i) (X_mem o r i) Nat.one_pos
    set e := Proj.basicOpenIsoSpec (grading o r) (X i) (X_mem o r i) Nat.one_pos
    have : IsIso (Proj.awayToSection (grading o r) (X i)) :=
      (Proj.basicOpenIsoAway (grading o r) (X i) (X_mem o r i) Nat.one_pos).isIso_hom
    have hι : e.hom ≫ A = (chart o r i).ι := by
      exact Iso.hom_inv_id_assoc e _
    have gen : ∀ (g : (chart o r i).toScheme ⟶ Proj (grading o r)) (_ : e.hom ≫ A = g)
        (hle : ⊤ ≤ g ⁻¹ᵁ chart o r i),
        g.appLE (chart o r i) ⊤ hle = A.appLE (chart o r i) ⊤ hpre ≫ e.hom.appLE ⊤ ⊤ le_rfl := by
      rintro g rfl hle
      exact (Scheme.Hom.appLE_comp_appLE e.hom A (chart o r i) ⊤ ⊤ hpre _).symm
    have h1 := gen _ hι (chart o r i).ι_preimage_self.ge
    have F1 : e.hom.appLE ⊤ ⊤ le_rfl = (Scheme.ΓSpecIso _).hom ≫
        Proj.awayToSection (grading o r) (X i) ≫ (chart o r i).topIso.inv := by
      rw [← Proj.basicOpenToSpec_app_top]
      rfl
    have F2 : (chart o r i).ι.appLE (chart o r i) ⊤ (chart o r i).ι_preimage_self.ge =
        (chart o r i).topIso.inv := by
      rw [Scheme.Opens.ι_appLE]
      rfl
    rw [F2, F1] at h1
    have h3 : A.appLE (chart o r i) ⊤ hpre ≫ (Scheme.ΓSpecIso _).hom ≫
        Proj.awayToSection (grading o r) (X i) = 𝟙 _ := by
      rw [← cancel_mono (chart o r i).topIso.inv, Category.id_comp, Category.assoc, Category.assoc]
      exact h1.symm
    rw [← cancel_mono ((Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection (grading o r) (X i)),
      Category.assoc, h3, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [point, ProjPoint.ofHom_eq_awayι _ _ _ Nat.one_pos (X_mem o r i) hu,
    ← valR_appLE _ _ hpre (le_preimage_top _), hA, ← CommRingCat.comp_apply, key, valR_specMap]
  apply eq_div_of_mul_eq hi
  simpa using ProjPoint.awayLift_mk_mul (grading o r) ((aeval t).toRingHom) hu (X_mem o r i) 1 (X j) hmem
end GlobalTheory.TuplePoint
