-- Prove2me | Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
-- name    : Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T09:55:26.241382+00:00
-- url     : https://prove2.me/theorems/d9aa0282-406f-5814-ad1f-1ef88517062c
-- title:
--   Exists Is Closed Embedding Of Affine
-- statement:
--   Definitions and structural lemmas for Exists Is Closed Embedding Of Affine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsIsClosedEmbeddingOfAffine.lean

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_4a.hex_a4.Thm_GlobalTheory_Points_PtsOver_continuous_iff_of_generators
import Theorems.hex_2f.hex_53.Thm_GlobalTheory_Points_continuous_iff_of_generators
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_c7.hex_d2.Thm_GlobalTheory_ProjSpace_aeval_ratio_surjective
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_73.hex_6f.Thm_GlobalTheory_ProjSpace_span_range_eq_top_iff_ne_zero
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
section General
variable {C : Type} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsLocalRing C] [IsOpenUnits C]
  {X S : Scheme.{0}}
omit [TopologicalSpace C] [IsTopologicalRing C] [IsLocalRing C] [IsOpenUnits C] in

def PtsOver.baseChangeEquiv {P : Scheme.{0}} {g : P ⟶ X} {q : P ⟶ Sp C} {p : X ⟶ S} {s : Sp C ⟶ S}
    (hP : IsPullback g q p s) : Pts q ≃ PtsOver p s where
  toFun z := ⟨z.1 ≫ g, by rw [Category.assoc, hP.w, ← Category.assoc, z.2, Category.id_comp]⟩
  invFun x := ⟨hP.lift x.1 (𝟙 (Sp C)) (x.2.trans (Category.id_comp s).symm), hP.lift_snd _ _ _⟩
  left_inv z := Subtype.ext (hP.hom_ext (hP.lift_fst _ _ _) ((hP.lift_snd _ _ _).trans z.2.symm))
  right_inv x := Subtype.ext (hP.lift_fst _ _ _)
def PtsOver.baseChangeHomeomorph {P : Scheme.{0}} {g : P ⟶ X} {q : P ⟶ Sp C} {p : X ⟶ S} {s : Sp C ⟶ S}
    (hP : IsPullback g q p s) : Pts q ≃ₜ PtsOver p s where
  toEquiv := PtsOver.baseChangeEquiv hP
  continuous_toFun := ((continuous_comp g).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine continuous_induced_rng.2 ((isEmbedding_of_isPullback (C := C) hP).continuous_iff.2 ?_)
    have h : Continuous fun x : PtsOver p s => (x.1, 𝟙 (Sp C)) := continuous_subtype_val.prodMk continuous_const
    refine h.congr fun x => Prod.ext ?_ ?_
    · exact (congrArg Subtype.val ((PtsOver.baseChangeEquiv hP).apply_symm_apply x)).symm
    · exact ((PtsOver.baseChangeEquiv hP).symm x).2.symm
@[simp] theorem PtsOver.baseChangeHomeomorph_val {P : Scheme.{0}} {g : P ⟶ X} {q : P ⟶ Sp C} {p : X ⟶ S}
    {s : Sp C ⟶ S} (hP : IsPullback g q p s) (z : Pts q) :
    (PtsOver.baseChangeHomeomorph hP z).1 = z.1 ≫ g := rfl
variable {R : Type} [CommRing R] {N : ℕ}
omit [TopologicalSpace C] [IsTopologicalRing C] [IsLocalRing C] [IsOpenUnits C] in

theorem le_pt_preimage_chart_iff (c : R →+* C) (v : Fin (N + 1) → C) (hv : Ideal.span (Set.range v) = ⊤)
    (i : Fin (N + 1)) : ⊤ ≤ pt c v hv ⁻¹ᵁ chart R N i ↔ IsUnit (v i) := by
  rw [pt_preimage_chart, top_le_iff]
  rw [← Ideal.span_singleton_eq_top, ← Set.range_const (ι := Unit), ← iSup_spOpen_eq_top_iff, iSup_const]
omit [TopologicalSpace C] [IsTopologicalRing C] [IsLocalRing C] [IsOpenUnits C] in

theorem valR_pt_ratio (c : R →+* C) (v : Fin (N + 1) → C) (hv : Ideal.span (Set.range v) = ⊤)
    {i : Fin (N + 1)} (hi : IsUnit (v i)) (j : Fin (N + 1)) :
    valR (pt c v hv) (chart R N i) (ratio R N i j) = v j * Ring.inverse (v i) := by
  have h := (le_pt_preimage_chart_iff c v hv i).2 hi
  have e : ∀ a : C, (Scheme.ΓSpecIso (CommRingCat.of C)).hom.hom (fnOn ⊤ a) = a := fun a =>
    (congrArg _ (GlobalTheory.Cartier.resG_self (X := Sp C) le_top _)).trans (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of C)) a)
  have h1 := congrArg (Scheme.ΓSpecIso (CommRingCat.of C)).hom.hom (pullRatio_pt_top_mul c v hv i j hi h)
  rw [map_mul, e, e] at h1
  rw [valR_eq _ _ h, ← h1, mul_assoc, Ring.mul_inverse_cancel _ hi, mul_one]
  rfl
def projPt (c : R →+* C) (v : Unimodular C N) : PtsOver (PSpace.str R N) (spMap c) :=
  ⟨pt c v.1 v.2, pt_str c v.1 v.2⟩
omit [TopologicalSpace C] [IsTopologicalRing C] [IsOpenUnits C] in

theorem projPt_surjective (c : R →+* C) : Function.Surjective (projPt (N := N) c) := fun x =>
  (exists_eq_pt c x.1 x.2).elim fun v h => h.elim fun hv e => ⟨⟨v, hv⟩, Subtype.ext e.symm⟩
omit [TopologicalSpace C] [IsTopologicalRing C] [IsLocalRing C] [IsOpenUnits C] in

theorem projPt_eq_iff (c : R →+* C) (v w : Unimodular C N) :
    projPt c v = projPt c w ↔ ∃ u : Cˣ, w.1 = u • v.1 :=
  Subtype.ext_iff.trans (pt_eq_pt_iff c v.2 w.2)
theorem continuous_projPt (c : R →+* C) : Continuous (projPt (N := N) c) := by
  have hs : ∀ i, Subring.closure (Set.range (constFn (PSpace.str R N) (chart R N i)) ∪
      Set.range (ratio R N i)) = ⊤ := fun i => by
    have := (Algebra.adjoin_range_eq_range_aeval R (ratio R N i)).trans
      ((AlgHom.range_eq_top _).2 (aeval_ratio_surjective R N i))
    have h2 := congrArg Subalgebra.toSubring this
    rw [Algebra.adjoin_eq_ring_closure] at h2
    exact h2
  refine (PtsOver.continuous_iff_of_generators (isAffineOpen_chart R N) (iSup_chart R N) hs).2 fun i => ?_
  have hset : {b : Unimodular C N | ⊤ ≤ (projPt c b).1 ⁻¹ᵁ chart R N i} = {b | IsUnit (b.1 i)} :=
    Set.ext fun b => le_pt_preimage_chart_iff c b.1 b.2 i
  have hcont : ∀ j, Continuous fun b : Unimodular C N => b.1 j := fun j =>
    (continuous_apply j).comp continuous_subtype_val
  rw [hset]
  refine ⟨(IsOpenUnits.isOpenEmbedding_unitsVal (M := C)).isOpen_range.preimage (hcont i), ?_⟩
  rintro _ ⟨j, rfl⟩
  refine ContinuousOn.congr (fun b hb => ?_) fun b hb => valR_pt_ratio c b.1 b.2 hb j
  exact ((hcont j).continuousAt.mul
    (ContinuousAt.comp (f := fun b : Unimodular C N => b.1 i) (continuousAt_inverse_of_isUnit hb)
      (hcont i).continuousAt)).continuousWithinAt
end General
section Normed
variable {F : Type} [NormedField F] {R : Type} [CommRing R] {N : ℕ} {X : Scheme.{0}}
def supSpherePt (c : R →+* F) (N : ℕ) (v : Metric.sphere (0 : Fin (N + 1) → F) 1) :
    PtsOver (PSpace.str R N) (spMap c) :=
  projPt c ⟨v.1, span_range_eq_top_iff_ne_zero.2 (ne_zero_of_mem_unit_sphere v)⟩
theorem continuous_supSpherePt (c : R →+* F) : Continuous (supSpherePt c N) :=
  (continuous_projPt c).comp (continuous_subtype_val.subtype_mk _)
theorem supSpherePt_surjective (c : R →+* F) : Function.Surjective (supSpherePt c N) := by
  intro x
  obtain ⟨⟨v, hv⟩, rfl⟩ := projPt_surjective c x
  have h0 : v ≠ 0 := span_range_eq_top_iff_ne_zero.1 hv
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => ‖v j‖
  have hn : ‖v‖ = ‖v i‖ := le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi) (norm_le_pi_norm v i)
  have hvi : v i ≠ 0 := fun h => h0 (by rwa [h, norm_zero, norm_eq_zero] at hn)
  refine ⟨⟨(v i)⁻¹ • v, ?_⟩, Subtype.ext (pt_units_smul c hv (Units.mk0 _ hvi)⁻¹)⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, hn, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 hvi)]
theorem compactSpace_pSpace [ProperSpace F] (c : R →+* F) (N : ℕ) :
    CompactSpace (PtsOver (PSpace.str R N) (spMap c)) :=
  (supSpherePt_surjective c).compactSpace (continuous_supSpherePt c)
end Normed
section Sphere
variable {𝕜 : Type} [RCLike 𝕜] {R : Type} [CommRing R] {N : ℕ}
theorem span_range_sphere (v : Metric.sphere (0 : EuclideanSpace 𝕜 (Fin (N + 1))) 1) :
    Ideal.span (Set.range v.1.ofLp) = ⊤ :=
  span_range_eq_top_iff_ne_zero.2 fun h => ne_zero_of_mem_unit_sphere v ((WithLp.ofLp_eq_zero 2).1 h)
def spherePt (c : R →+* 𝕜) (N : ℕ) (v : Metric.sphere (0 : EuclideanSpace 𝕜 (Fin (N + 1))) 1) :
    PtsOver (PSpace.str R N) (spMap c) :=
  projPt c ⟨v.1.ofLp, span_range_sphere v⟩
end Sphere
example : let P := PtsOver (PSpace.str ℂ 1) (spMap (RingHom.id ℂ))
    CompactSpace P ∧ Nontrivial P := by
  refine ⟨compactSpace_pSpace _ 1, projPt _ ⟨![1, 0], span_range_eq_top_iff_ne_zero.2 (by simp)⟩,
    projPt _ ⟨![0, 1], span_range_eq_top_iff_ne_zero.2 (by simp)⟩, fun h => ?_⟩
  obtain ⟨u, hu⟩ := (projPt_eq_iff _ _ _).1 h
  simpa using congrFun hu 1
end GlobalTheory.Points


