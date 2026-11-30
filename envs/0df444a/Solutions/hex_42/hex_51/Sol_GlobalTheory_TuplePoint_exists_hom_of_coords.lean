-- Prove2me | solution 1 for GlobalTheory.TuplePoint.exists_hom_of_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:49:22.487996+00:00
-- url     : https://prove2.me/submissions/dbaba953-1acf-417d-a1fa-d728bb92dfbf

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Theorems.hex_e9.hex_3b.Thm_GlobalTheory_TuplePoint_ext_of_dense
import Theorems.hex_bc.hex_ec.Thm_GlobalTheory_TuplePoint_point_str
import Theorems.hex_a9.hex_2f.Thm_GlobalTheory_TuplePoint_eq_point
import Theorems.hex_4b.hex_22.Thm_GlobalTheory_Points_exists_le_preimage_of_iSup_eq_top
import Theorems.hex_e6.hex_66.Thm_GlobalTheory_Points_valR_one
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_ee.hex_48.Thm_GlobalTheory_ProjSpace_pullRatio_of_eq
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1b.hex_40.Thm_ReciprocityTheory_AnForm_R_WData_compat
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
theorem _root_.solution [IsReduced X] (η : Sp L ⟶ X) [IsDominant η] (f : X ⟶ Sp o)
    (hf : η ≫ f = spMap (algebraMap o L)) {ι : Type} (U : ι → X.Opens) (hU : ⨆ a, U a = ⊤)
    (hη : ∀ a, ⊤ ≤ η ⁻¹ᵁ U a) {z : Fin (M + 1) → L} (hz : z ≠ 0) (c : ι → Fin (M + 1))
    (hc : ∀ a, z (c a) ≠ 0) (u : ∀ a, Fin (M + 1) → Γ(X, U a))
    (hu : ∀ a k, valR η (U a) (u a k) = z k / z (c a)) :
    ∃ φ : X ⟶ PSpace o M, η ≫ φ = point o z hz ∧ φ ≫ PSpace.str o M = f ∧
      ∀ a, U a ≤ φ ⁻¹ᵁ chart o M (c a) := by
  have hone : ∀ a, u a (c a) = 1 := fun a =>
    ext_of_dense η fun h => by rw [hu a, div_self (hc a), valR_one η _ h]
  have hrel : ∀ a b k, resG X (inf_le_left : U a ⊓ U b ≤ U a) (u a k) =
      resG X (inf_le_left : U a ⊓ U b ≤ U a) (u a (c b)) *
        resG X (inf_le_right : U a ⊓ U b ≤ U b) (u b k) := by
    intro a b k
    apply ext_of_dense η
    intro h
    rw [valR_mul η _ h, valR_res η inf_le_left h, valR_res η inf_le_left h, valR_res η inf_le_right h,
      hu, hu, hu]
    field_simp [hc a, hc b]
  have compat : ∀ (a b : ι) {Z : Scheme.{0}} (p : Z ⟶ (U a).toScheme) (q : Z ⟶ (U b).toScheme),
      p ≫ (U a).ι = q ≫ (U b).ι →
        p ≫ ofCoords f (U a) (c a) (u a) = q ≫ ofCoords f (U b) (c b) (u b) := by
    intro a b Z p q hpq
    have hA : ⊤ ≤ (p ≫ (U a).ι) ⁻¹ᵁ U a := fun x _ => (p.base x).2
    have hB : ⊤ ≤ (q ≫ (U b).ι) ⁻¹ᵁ U b := fun x _ => (q.base x).2
    have hB' : ⊤ ≤ (p ≫ (U a).ι) ⁻¹ᵁ U b := by rw [hpq]; exact hB
    have hAB : ⊤ ≤ (p ≫ (U a).ι) ⁻¹ᵁ (U a ⊓ U b) := le_inf hA hB'
    have pb : ∀ k, ((p ≫ (U a).ι).appLE (U a ⊓ U b) ⊤ hAB).hom (resG X inf_le_right (u b k)) =
        ((q ≫ (U b).ι).appLE (U b) ⊤ hB).hom (u b k) := fun k => by
      rw [appLE_resG, appLE_of_eq hpq (U b) ⊤ _ hB]
    have rel : ∀ k, ((p ≫ (U a).ι).appLE (U a) ⊤ hA).hom (u a k) =
        ((p ≫ (U a).ι).appLE (U a) ⊤ hA).hom (u a (c b)) *
          ((q ≫ (U b).ι).appLE (U b) ⊤ hB).hom (u b k) := fun k => by
      have e := congrArg ((p ≫ (U a).ι).appLE (U a ⊓ U b) ⊤ hAB).hom (hrel a b k)
      rw [map_mul, pb, appLE_resG, appLE_resG] at e
      exact e
    have inv1 : ((p ≫ (U a).ι).appLE (U a) ⊤ hA).hom (u a (c b)) *
        ((q ≫ (U b).ι).appLE (U b) ⊤ hB).hom (u b (c a)) = 1 := by
      rw [← rel, hone a, map_one]
    have hpa := ofCoords_preimage f (U a) (c a) (u a) p
    have hqb := ofCoords_preimage f (U b) (c b) (u b) q
    have ra : ∀ k, pullRatio (p ≫ ofCoords f (U a) (c a) (u a)) ⊤ (c a) hpa k =
        ((p ≫ (U a).ι).appLE (U a) ⊤ hA).hom (u a k) :=
      fun k => pullRatio_comp_ofCoords f (U a) (c a) (hone a) p ⊤ hpa hA k
    have rb : ∀ k, pullRatio (q ≫ ofCoords f (U b) (c b) (u b)) ⊤ (c b) hqb k =
        ((q ≫ (U b).ι).appLE (U b) ⊤ hB).hom (u b k) :=
      fun k => pullRatio_comp_ofCoords f (U b) (c b) (hone b) q ⊤ hqb hB k
    have h2 : ⊤ ≤ (q ≫ ofCoords f (U b) (c b) (u b)) ⁻¹ᵁ chart o M (c a) := by
      have hu' : IsUnit (pullRatio (q ≫ ofCoords f (U b) (c b) (u b)) ⊤ (c b) hqb (c a)) := by
        rw [rb]
        exact ⟨⟨_, _, (mul_comm _ _).trans inv1, inv1⟩, rfl⟩
      have e := basicOpen_pullRatio (φ := q ≫ ofCoords f (U b) (c b) (u b)) (W := ⊤) (i := c b)
        (hi := hqb) (j := c a)
      rw [Scheme.basicOpen_of_isUnit _ hu', top_inf_eq] at e
      exact e.le
    refine ProjSpace.hom_ext ?_ fun _ => ⟨⊤, by simp, c a, hpa, h2, fun j => ?_⟩
    · rw [Category.assoc, Category.assoc, ofCoords_str, ofCoords_str, ← Category.assoc, hpq,
        Category.assoc]
    · have m1 := pullRatio_mul_pullRatio (φ := q ≫ ofCoords f (U b) (c b) (u b)) (W := ⊤)
        (i := c a) (j := c b) (k := j) (hi := h2) (hj := hqb)
      have m2 := pullRatio_mul_pullRatio (φ := q ≫ ofCoords f (U b) (c b) (u b)) (W := ⊤)
        (i := c b) (j := c a) (k := c b) (hi := hqb) (hj := h2)
      rw [pullRatio_self, rb] at m2
      rw [rb] at m1
      have hx : pullRatio (q ≫ ofCoords f (U b) (c b) (u b)) ⊤ (c a) h2 (c b) =
          ((p ≫ (U a).ι).appLE (U a) ⊤ hA).hom (u a (c b)) := by
        rw [← mul_one (pullRatio _ _ _ h2 (c b)), ← inv1, mul_comm, mul_assoc, m2, mul_one]
      rw [ra, rel j, ← m1, hx]
  let g : X ⟶ PSpace o M := (X.openCoverOfIsOpenCover U hU).glueMorphisms
    (fun a => ofCoords f (U a) (c a) (u a)) fun a b => compat a b _ _ pullback.condition
  have hg : ∀ a, (U a).ι ≫ g = ofCoords f (U a) (c a) (u a) := fun a =>
    (X.openCoverOfIsOpenCover U hU).ι_glueMorphisms _ _ a
  have hpre : ∀ a, U a ≤ g ⁻¹ᵁ chart o M (c a) := fun a x hx => by
    have h := ofCoords_preimage_top f (U a) (c a) (u a)
      (show (⟨x, hx⟩ : (U a).toScheme) ∈ (⊤ : (U a).toScheme.Opens) from trivial)
    rw [← hg a] at h
    exact h
  have hratio : ∀ a j, pullRatio g (U a) (c a) (hpre a) j = u a j := by
    intro a j
    apply (ConcreteCategory.bijective_of_isIso ((U a).ι.appLE (U a) ⊤ (U a).ι_preimage_self.ge)).1
    rw [appLE_pullRatio, pullRatio_of_eq ((hg a).trans (Category.id_comp _).symm) _
      (ofCoords_preimage f (U a) (c a) (u a) (𝟙 _)),
      pullRatio_comp_ofCoords f (U a) (c a) (hone a) (𝟙 _) ⊤ _ (by simp), appLE_of_eq (Category.id_comp _)]
  have hstr : g ≫ PSpace.str o M = f :=
    (X.openCoverOfIsOpenCover U hU).hom_ext _ _ fun a => by
      rw [← Category.assoc]
      exact (congrArg (· ≫ PSpace.str o M) (hg a)).trans (ofCoords_str f (U a) (c a) (u a))
  obtain ⟨a0, ha0⟩ := exists_le_preimage_of_iSup_eq_top η hU
  refine ⟨g, ?_, hstr, hpre⟩
  refine eq_point (by rw [Category.assoc, hstr, hf]) (hc a0) (le_preimage_comp η g (hpre a0) ha0)
    fun j => ?_
  rw [← valR_appLE η g (hpre a0) ha0]
  exact (congrArg (valR η (U a0)) (hratio a0 j)).trans (hu a0 j)
end GlobalTheory.TuplePoint
