-- Prove2me | solution 1 for GlobalTheory.FormalTorsion.fhSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:50:22.075475+00:00
-- url     : https://prove2.me/submissions/d07aa23a-ff77-4a96-abff-f73db042a9af

import Mathlib
import Definitions.hex_ef.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartFH
import Definitions.hex_c5.hex_86.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_TwoChartSt
import Definitions.hex_af.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_NonemptyTensorQuotientEquiv
import Definitions.hex_24.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsAdicCompleteOfFgOfNatCastMem
import Definitions.hex_51.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_AlgHomDualNumberExt
import Definitions.hex_23.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MapMaximalIdealEqKerMapResidue
import Definitions.hex_dc.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_DetJacobianFormalMulNEqPowMulUnitStatement
import Definitions.hex_6c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesMemMapCOfCoeffMem
import Definitions.hex_a6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MulFConstAndMap
import Definitions.hex_dd.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsReducedGenericFibreOfIsReduced
import Definitions.hex_e2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalGroupLawChartFiniteHeightSpecialFibreStatement
import Definitions.hex_65.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FinEtaleFormallyUnramified
import Definitions.hex_4a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MapPderiv
import Theorems.hex_59.hex_9c.Thm_GlobalTheory_FormalTorsion_map_pderiv
import Theorems.hex_ad.hex_82.Thm_GlobalTheory_FormalTorsion_map_bound
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_39.hex_5c.Thm_GlobalTheory_FiniteColength_free_finite_quotient
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_ae.hex_7b.Thm_GlobalTheory_FormalMul_mulF_const_and_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_9d.hex_ae.Thm_GlobalTheory_NatFun_familyEquiv_apply
import Theorems.hex_54.hex_4b.Thm_GlobalTheory_NoTangent_algHom_dualNumber_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_3b.hex_49.Thm_GlobalTheory_QuotientBaseChange_nonempty_tensor_quotient_equiv
import Theorems.hex_27.hex_a4.Thm_GlobalTheory_T_det_jacobian_formalMulN_eq_pow_mul_unit
import Theorems.hex_11.hex_5c.Thm_GlobalTheory_T_formalGroupLaw_chart_finiteHeight_specialFibre
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_7b.hex_9e.Thm_GlobalTheory_finEtale_main
import Theorems.hex_e6.hex_cd.Thm_GlobalTheory_isAdicComplete_of_fg_of_natCast_mem
import Theorems.hex_cf.hex_89.Thm_GlobalTheory_isReduced_genericFibre_of_isReduced
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_74.hex_f6.Thm_GlobalTheory_span_X_pow_le_sup_of_residue
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.NatFun.familyEquiv_apply
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalTorsion
namespace GlobalTheory.FormalTorsion
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime], FHSt p := by
  intro p _
  unfold FHSt
  intro T _ _ _ _ _ _ hp G _ _ D A hU d F x hx C _ _ _ v O _ _ hv _ _ iota hiota m
  unfold QF
  have hp0 : p ≠ 0 := Nat.Prime.ne_zero Fact.out
  have hN1 : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Nat.Prime.pos Fact.out)
  have hNd : (p ^ m) ^ d ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp0)

  let e : Fin d ≃ Fin 1 × Fin d :=
    { toFun := fun j => (0, j), invFun := fun q => q.2, left_inv := fun _ => rfl,
      right_inv := fun q => Prod.ext (Subsingleton.elim _ _) rfl }
  let _ : Algebra T O := iota.toAlgebra
  have : IsDomain O := hv.hom_inj.isDomain
  have : ValuationRing O := ValuationRing.of_integers v hv
  have : IsFractionRing O C := hv.isFractionRing

  have hc : ∀ j, MvPowerSeries.constantCoeff (mulF F.F (p ^ m) j) = 0 := fun j =>
    (GlobalTheory.FormalMul.mulF_const_and_map T O iota d F (p ^ m) j).1
  have hmap : ∀ j, mulF (F.mapF iota) (p ^ m) j = MvPowerSeries.map iota (mulF F.F (p ^ m) j) :=
    fun j => (GlobalTheory.FormalMul.mulF_const_and_map T O iota d F (p ^ m) j).2

  obtain ⟨M, hM⟩ := GlobalTheory.T.formalGroupLaw_chart_finiteHeight_specialFibre T G D A hU d F x hx (p ^ m) hN1
  obtain ⟨hFree, hFin⟩ := GlobalTheory.FiniteColength.free_finite_quotient T inferInstance (Fin 1 × Fin d) d e
    (mulF F.F (p ^ m)) hc ⟨M, hM⟩
  have hMT := GlobalTheory.span_X_pow_le_sup_of_residue T (Fin 1 × Fin d) (Fin d) (mulF F.F (p ^ m)) M hM

  have hFGT : (maximalIdeal T).FG := IsNoetherian.noetherian _
  have hJfg : ((maximalIdeal T).map iota).FG := hFGT.map iota
  have hJle : (maximalIdeal T).map iota ≤ maximalIdeal O :=
    Ideal.map_le_iff_le_comap.2 fun a ha => map_nonunit iota a ha
  have hJne : (maximalIdeal T).map iota ≠ ⊤ := fun h =>
    (IsLocalRing.maximalIdeal.isMaximal O).ne_top (top_le_iff.1 (h ▸ hJle))
  have hpT : (p : T) ∈ maximalIdeal T := (IsLocalRing.mem_maximalIdeal _).2 hp
  have hpJ : (p : O) ∈ (maximalIdeal T).map iota := by
    simpa using Ideal.mem_map_of_mem iota hpT
  have hJc : IsAdicComplete ((maximalIdeal T).map iota) O :=
    GlobalTheory.isAdicComplete_of_fg_of_natCast_mem C v O hv p hp0 inferInstance _ hJfg hJne hpJ

  obtain ⟨eqv⟩ := GlobalTheory.QuotientBaseChange.nonempty_tensor_quotient_equiv T O (maximalIdeal T) hFGT hJc
    (Fin 1 × Fin d) (Fin d) (mulF F.F (p ^ m)) M hMT hFree hFin
  have hspan : (Set.range fun j => MvPowerSeries.map (algebraMap T O) (mulF F.F (p ^ m) j)) =
      Set.range (mulF (F.mapF iota) (p ^ m)) := by
    congr 1
    funext j
    exact (hmap j).symm
  rw [hspan] at eqv
  have hFO : Module.Free O (MvPowerSeries (Fin 1 × Fin d) O ⧸
      Ideal.span (Set.range (mulF (F.mapF iota) (p ^ m)))) :=
    Module.Free.of_equiv eqv.toLinearEquiv
  have hFinO : Module.Finite O (MvPowerSeries (Fin 1 × Fin d) O ⧸
      Ideal.span (Set.range (mulF (F.mapF iota) (p ^ m)))) :=
    Module.Finite.equiv eqv.toLinearEquiv

  have hMO := map_bound iota (mulF F.F (p ^ m)) (maximalIdeal T) M hMT
  have hfun : (fun j => MvPowerSeries.map iota (mulF F.F (p ^ m) j)) = mulF (F.mapF iota) (p ^ m) :=
    funext fun j => (hmap j).symm
  rw [hfun] at hMO
  obtain ⟨U, hU8⟩ := GlobalTheory.T.det_jacobian_formalMulN_eq_pow_mul_unit T d F (p ^ m)
  have h2 : Matrix.of (fun i j : Fin d => MvPowerSeries.pderiv O (e j) (mulF (F.mapF iota) (p ^ m) i)) =
      (MvPowerSeries.map iota).mapMatrix
        (Matrix.of fun i j : Fin d => MvPowerSeries.pderiv T ((0 : Fin 1), j) (mulF F.F (p ^ m) i)) := by
    ext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [map_pderiv, hmap]
    rfl
  have hdet : Matrix.det (Matrix.of fun i j : Fin d =>
      MvPowerSeries.pderiv O (e j) (mulF (F.mapF iota) (p ^ m) i)) =
      (((p ^ m) ^ d : ℕ) : MvPowerSeries (Fin 1 × Fin d) O) *
        (Units.map (MvPowerSeries.map iota).toMonoidHom U : (MvPowerSeries (Fin 1 × Fin d) O)ˣ) := by
    rw [h2, ← RingHom.map_det, hU8, map_mul, map_pow, map_natCast]
    simp only [Nat.cast_pow]
    rfl
  have hdn := GlobalTheory.NoTangent.algHom_dualNumber_ext C v O hv p hp0 inferInstance _ hJfg hJne hpJ
    (Fin 1 × Fin d) d e (mulF (F.mapF iota) (p ^ m)) M ((p ^ m) ^ d) _ hNd hMO hdet

  obtain ⟨-, hsep, -⟩ := GlobalTheory.finEtale_main C O (MvPowerSeries (Fin 1 × Fin d) O ⧸
      Ideal.span (Set.range (mulF (F.mapF iota) (p ^ m)))) v hv hdn
  have hred : IsReduced (MvPowerSeries (Fin 1 × Fin d) O ⧸
      Ideal.span (Set.range (mulF (F.mapF iota) (p ^ m)))) :=
    ⟨fun q hq => hsep q fun φ => (hq.map φ).eq_zero⟩
  exact ⟨hFO, hFinO, GlobalTheory.isReduced_genericFibre_of_isReduced O C _ hred, hsep⟩
end GlobalTheory.FormalTorsion
