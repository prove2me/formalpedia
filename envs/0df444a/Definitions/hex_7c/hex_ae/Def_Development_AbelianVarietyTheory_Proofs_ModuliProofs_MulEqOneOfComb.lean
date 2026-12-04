-- Prove2me | Definitions.hex_7c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MulEqOneOfComb
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_MulEqOneOfComb
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T12:44:02.031592+00:00
-- url     : https://prove2.me/theorems/7caebaf5-acfd-5e03-9dfb-21f0aba9329c
-- title:
--   Mul Eq One Of Comb
-- statement:
--   Definitions and structural lemmas for Mul Eq One Of Comb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/MulEqOneOfComb.lean

import Mathlib
import Definitions.hex_40.hex_98.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeisLinear
import Definitions.hex_86.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMonomialMatricesProjectiveRep
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearIndependentThetaBasisGeometricFibre
import Definitions.hex_06.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedModelTorsionLabelsExist
import Definitions.hex_bf.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestFieldFiniteOverPadic
import Definitions.hex_f1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedModelLabelledTorsionPoints
import Definitions.hex_13.hex_35.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfUniformisationOverDvr
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UTorsClosed
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CoordOfHasWeight
import Definitions.hex_2e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaSectionGeneratorPower
import Definitions.hex_56.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HypSEisensteinCurve
import Definitions.hex_38.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaValueTorsionFrame
import Definitions.hex_ee.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNormalisedMulPullIsoOrigin
import Definitions.hex_3d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PadicIntermediateFieldIntRingCompleteDvrStatement
import Definitions.hex_f6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionPointsOfGeometric
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_02.Thm_GlobalTheory_RealCompare_Change_sum_mul
import Theorems.hex_2e.hex_85.Thm_GlobalTheory_RealCompare_comb_comb
import Theorems.hex_fb.hex_f4.Thm_GlobalTheory_RealCompare_cstSpan_le
import Theorems.hex_36.hex_f9.Thm_GlobalTheory_RealCompare_exists_heis_linear
import Theorems.hex_72.hex_c8.Thm_GlobalTheory_RealCompare_isValueAt_sum
import Theorems.hex_5a.hex_1d.Thm_GlobalTheory_RealCompare_mem_cstSpan_range
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_1d.hex_a1.Thm_GlobalTheory_SegreCoord_ev_eq
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_2f.hex_e2.Thm_GlobalTheory_WeierstrassCurve_ellPolAV_g
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_8d.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_CubeCoordinateSums_th_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ellPolAV_g
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul
attribute [local simp] GlobalTheory.restrictPoints_val


set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.RealCompare
open GlobalTheory.IndefiniteRowSideFullHecke.UniformityLowerBounds hiding fn PsiNorm
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
instance noeth [ArithBase o Ω] (S : ThetaSys o Ω) : IsNoetherianRing S.R := by
  have := ArithBase.ded (o := o) (Ω := Ω)
  exact isNoetherianRing_of_fg S.fg
theorem unit_rN (S : ThetaSys o Ω) : IsUnit ((S.r * S.N : ℕ) : Γ(Sp S.R, ⊤)) := by
  have := S.unit.map (cst S)
  rwa [map_natCast] at this
theorem unit_N (S : ThetaSys o Ω) : IsUnit ((S.N : ℕ) : Γ(Sp S.R, ⊤)) := by
  have := unit_rN S
  rw [Nat.cast_mul] at this
  exact isUnit_of_mul_isUnit_right this
theorem odd_N {S : ThetaSys o Ω} (Z : Realisation S) : Odd S.N := Z.N_eq ▸ Z.odd.pow.pow
def newBasis {S : ThetaSys o Ω} (Z : Realisation S) (c : Change S) (j : c.J) : SecM Z.P.A Z.P.L S.N (Base S) :=
  ∑ i, cst S (c.M i j) • SecM.ofSec Z.P.A (Z.b i)
theorem comb_single (S : ThetaSys o Ω) {M : Type} [AddCommGroup M] [Module Γ((Base S).left, ⊤) M] {I : Type}
    [Fintype I] (b : I → M) (i : I) (d : o) : ∑ l, cst S (if l = i then d else 0) • b l = cst S d • b i := by
  rw [Finset.sum_eq_single i (fun l _ hl => by rw [if_neg hl, map_zero, zero_smul])
    (fun h => (h (Finset.mem_univ i)).elim), if_pos rfl]
theorem map_comb (S : ThetaSys o Ω) {M : Type} [AddCommGroup M] [Module Γ((Base S).left, ⊤) M] {I J : Type}
    [Fintype I] [Fintype J] (u : M →ₗ[Γ((Base S).left, ⊤)] M) (b : I → M) (b' : J → M) (A : Matrix J I o)
    (h : ∀ i, u (b i) = ∑ j, cst S (A j i) • b' j) (c : I → o) :
    u (∑ i, cst S (c i) • b i) = ∑ j, cst S (∑ i, A j i * c i) • b' j := by
  simp only [map_sum u, map_smul, h]
  exact comb_comb S b' A c
theorem old_eq {S : ThetaSys o Ω} (Z : Realisation S) (c : Change S) (i : S.J) :
    SecM.ofSec Z.P.A (Z.b i) = ∑ j, cst S (c.M' j i) • newBasis Z c j := by
  refine Eq.trans ?_ (comb_comb S _ c.M fun j => c.M' j i).symm
  refine Eq.trans ?_ (Finset.sum_congr rfl fun l _ => congrArg (fun q => cst S q • _) (c.sum_mul l i)).symm
  refine Eq.symm ((comb_single S (fun i => SecM.ofSec Z.P.A (Z.b i)) i 1).trans ?_)
  rw [(cst S).map_one, one_smul]
theorem newBasis_indep {S : ThetaSys o Ω} (Z : Realisation S) (c : Change S) (d : c.J → o)
    (h : ∑ j, cst S (d j) • newBasis Z c j = 0) : d = 0 := by
  simp only [newBasis] at h
  rw [comb_comb] at h
  have e : c.M.mulVec d = 0 := Z.b_indep _ h
  rw [← Matrix.one_mulVec d, ← c.inv_mul, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_zero]
theorem newBasis_span {S : ThetaSys o Ω} (Z : Realisation S) (c : Change S) :
    cstSpan S (Set.range (newBasis Z c)) = cstSpan S (Set.range fun i => SecM.ofSec Z.P.A (Z.b i)) :=
  le_antisymm (cstSpan_le S fun _ ⟨j, e⟩ => (mem_cstSpan_range S _ _).2 ⟨fun i => c.M i j, e.symm⟩)
    (cstSpan_le S fun _ ⟨i, e⟩ => (mem_cstSpan_range S _ _).2 ⟨fun j => c.M' j i, e.symm.trans (old_eq Z c i)⟩)
theorem newBasis_act [ArithBase o Ω] {S : ThetaSys o Ω} (Z : Realisation S) (c : Change S) (a : S.Gam) (j : c.J) :
    ∃ s, IsHeis Z.P S.N (Z.tor a ^ S.r) (SecM.toSec Z.P.A (newBasis Z c j)) s ∧
      SecM.ofSec Z.P.A s = ∑ l, cst S ((c.M' * S.ρ a * c.M) l j) • newBasis Z c l := by
  obtain ⟨_, ⟨hx, -⟩, -⟩ := Z.ρ_eq a (Classical.arbitrary _)
  obtain ⟨u, hu⟩ := exists_heis_linear abelianSchemeLaws_all.1 Z.P (odd_N Z) (unit_N S) hx
  have hb : ∀ i, u (SecM.ofSec Z.P.A (Z.b i)) = ∑ i', cst S (S.ρ a i' i) • SecM.ofSec Z.P.A (Z.b i') := fun i => by
    obtain ⟨s, h₁, h₂⟩ := Z.ρ_eq a i
    exact ((hu _ _).1 h₁).trans h₂
  refine ⟨SecM.toSec Z.P.A (u (newBasis Z c j)), (hu _ _).2 rfl, ?_⟩
  refine (map_comb S u _ _ (S.ρ a) hb fun i => c.M i j).trans
    (Eq.trans ?_ (comb_comb S _ c.M fun l => (c.M' * S.ρ a * c.M) l j).symm)
  have e : c.M * (c.M' * S.ρ a * c.M) = S.ρ a * c.M := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, c.mul_inv, Matrix.one_mul]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun q => cst S q • _) (congrFun (congrFun e i) j).symm
theorem fn_ev (S : ThetaSys o Ω) (c : Change S) (a : S.Gam) (j : c.J) :
    IndefiniteRowSideFullHecke.UniformityLowerBounds.fn S ⟨(change S c).ev a j, (change S c).ev_mem a j⟩ =
      ∑ i, cst S (c.M i j) * IndefiniteRowSideFullHecke.UniformityLowerBounds.fn S ⟨S.ev a i, S.ev_mem a i⟩ := by
  have : (⟨(change S c).ev a j, (change S c).ev_mem a j⟩ : S.R) =
      ∑ i, algebraMap o S.R (c.M i j) * ⟨S.ev a i, S.ev_mem a i⟩ := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finset_sum]; rfl)
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_mul _ _ _
theorem fn_th (S : ThetaSys o Ω) (c : Change S) (a : S.Gam) :
    IndefiniteRowSideFullHecke.UniformityLowerBounds.fn S ⟨(change S c).th a, (change S c).th_mem a⟩ =
      cst S S.ζ ^ c.e a * IndefiniteRowSideFullHecke.UniformityLowerBounds.fn S ⟨S.th a, S.th_mem a⟩ := by
  rw [← map_pow]
  exact map_mul (IndefiniteRowSideFullHecke.UniformityLowerBounds.fn S) (algebraMap o S.R (S.ζ ^ c.e a)) ⟨S.th a, S.th_mem a⟩
def changeReal [ArithBase o Ω] {S : ThetaSys o Ω} (Z : Realisation S) (c : Change S) : Realisation (change S c) where
  n := Z.n
  k := Z.k
  j := Z.j
  prime := Z.prime
  odd := Z.odd
  two_le := Z.two_le
  N_eq := Z.N_eq
  r_eq := Z.r_eq
  bounds := Z.bounds
  P := Z.P
  dim := Z.dim
  rig := Z.rig
  rig_gen := Z.rig_gen
  w := Z.w
  w_hom := Z.w_hom
  selfPaired := Z.selfPaired
  lev := Z.lev
  θ := Z.θ
  θ_gen := Z.θ_gen
  th_eq := fun a => by
    obtain ⟨x', v, e, h₁, h₂, h₃⟩ := Z.th_eq a
    refine ⟨x', v, c.e a + e, h₁, h₂, (fn_th S c a).trans ?_⟩
    rw [h₃, ← _root_.mul_assoc, ← pow_add]
    rfl
  s₁ := Z.s₁
  s₁_eq := Z.s₁_eq
  b := fun j => SecM.toSec Z.P.A (newBasis Z c j)
  b_indep := newBasis_indep Z c
  b_span := (newBasis_span Z c).trans Z.b_span
  ρ_eq := newBasis_act Z c
  ev_eq := fun a => (Z.ev_eq a).imp fun e he => ⟨he.1, fun j =>
    (congrArg (IsValueAt _ _ _ _ _ _) (fn_ev S c a j)).mpr
      (isValueAt_sum Z.P.isLB (fun i => cst S (c.M i j)) _ Z.b he.2 rfl)⟩
structure Agree {S : ThetaSys o Ω} (ρ : S.Real) (Z : Realisation S) : Prop where
  P : ρ.P = Z.P
  n : ρ.n = Z.n
  k : ρ.k = Z.k
  pt : ∀ a, HEq (ρ.pt a) (Z.tor a)
  rig : HEq ρ.rig Z.rig
  θ : HEq ρ.th₁ Z.θ
  s₁ : HEq (ρ.s ρ.i₀) Z.s₁
  b : ∀ i, HEq (ρ.s i) (Z.b i)
def Refines {S : ThetaSys o Ω} (ρ : S.Real) (lev : Out.Level ρ.P ((S.r * S.N) ^ 2) (zetaUnit S)) : Prop :=
  ∀ a, torPt S ρ.g_eq lev a = ρ.pt a
end GlobalTheory.RealCompare
end


