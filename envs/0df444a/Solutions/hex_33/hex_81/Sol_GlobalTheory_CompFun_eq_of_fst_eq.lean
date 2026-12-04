-- Prove2me | solution 1 for GlobalTheory.CompFun.eq_of_fst_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:42:14.329049+00:00
-- url     : https://prove2.me/submissions/a3c2953b-b1ba-4648-a1f5-3aeb0f6d3ec7

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_7a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentSectionFamily
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsWeightZeroSectionOfPeriodSpaceFunction
import Theorems.hex_66.hex_37.Thm_GlobalTheory_CompFun_isField_tensor
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompFun
open GlobalTheory.CompIdem
namespace GlobalTheory.CompFun
theorem _root_.solution {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [FiniteDimensional K F]
    {Y : Scheme.{0}} (s : Y ⟶ Sp K) (pt : Y)
    (h : ∀ x : Y.residueField pt, (Spec.preimage (Y.fromSpecResidueField pt ≫ s)).hom.IsIntegralElem x →
      x ∈ (Spec.preimage (Y.fromSpecResidueField pt ≫ s)).hom.range)
    (a b : ↥(pullback s (spMap (algebraMap K F)))) (ha : pullback.fst s _ a = pt) (hb : pullback.fst s _ b = pt) :
    a = b := by
  letI : Algebra K (Y.residueField pt) := (Spec.preimage (Y.fromSpecResidueField pt ≫ s)).hom.toAlgebra
  have hf := isField_tensor (F := F) (κ := Y.residueField pt) h
  have H := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct K (Y.residueField pt) F)
  have e : Spec.map (CommRingCat.ofHom (algebraMap K (Y.residueField pt))) = Y.fromSpecResidueField pt ≫ s :=
    Spec.map_preimage _
  rw [e] at H
  have H' := IsPullback.of_right' H.flip (IsPullback.of_hasPullback s (spMap (algebraMap K F))).flip
  have hs : Subsingleton (PrimeSpectrum (Y.residueField pt ⊗[K] F)) := by
    letI := hf.toField
    infer_instance
  obtain ⟨x, hx, -⟩ := Scheme.exists_preimage_of_isPullback H' a (IsLocalRing.closedPoint _)
    (ha.trans (Scheme.fromSpecResidueField_apply pt _).symm)
  obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback H' b (IsLocalRing.closedPoint _)
    (hb.trans (Scheme.fromSpecResidueField_apply pt _).symm)
  rw [← hx, ← hy, hs.elim x y]
end GlobalTheory.CompFun
