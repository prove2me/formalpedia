-- Prove2me | Definitions.hex_40.hex_98.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeisLinear
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeisLinear
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T20:59:29.174617+00:00
-- url     : https://prove2.me/theorems/4098ab09-cbe4-5039-81f4-a02bb09c609f
-- title:
--   Exists Heis Linear
-- statement:
--   Definitions and structural lemmas for Exists Heis Linear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsHeisLinear.lean

import Mathlib
import Definitions.hex_fc.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_UniformityLowerBounds
import Definitions.hex_ee.hex_fd.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DeltaIsGreatest
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_bc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOperators
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_09.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPointsOfSquareLevel
import Definitions.hex_58.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymLiftGlobal
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_9c.hex_37.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ThetaPtSupportMeetsEveryCoset
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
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
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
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
section General
variable {B : Scheme.{0}}
end General
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
structure Change (S : ThetaSys o Ω) where
  J : Type
  [fin : Fintype J]
  [ne : Nonempty J]
  M : Matrix S.J J o
  M' : Matrix J S.J o
  mul_inv : M * M' = 1
  inv_mul : M' * M = 1
  e : S.Gam → ℕ
attribute [instance] Change.fin Change.ne
def Change.scalar (S : ThetaSys o Ω) (u : oˣ) (e : S.Gam → ℕ) : Change S where
  J := S.J
  M := (u : o) • 1
  M' := (↑u⁻¹ : o) • 1
  mul_inv := by simp [smul_smul]
  inv_mul := by simp [smul_smul]
  e := e
theorem zeta_ne_zero (S : ThetaSys o Ω) (e : ℕ) : algebraMap o Ω (S.ζ ^ e) ≠ 0 :=
  (((S.prim.isUnit (level_ne_zero S)).pow e).map _).ne_zero
def change (S : ThetaSys o Ω) (c : Change S) : ThetaSys o Ω :=
  { S with
    J := c.J
    fin := c.fin
    ne := c.ne
    ρ := fun a => c.M' * S.ρ a * c.M
    ρ_one := fun a h => by rw [S.ρ_one a h, Matrix.mul_one, c.inv_mul]
    ρ_mul := fun a b => (S.ρ_mul a b).imp fun k hk => by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hk]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc c.M, c.mul_inv, Matrix.one_mul]
    ρ_add := fun a b h => by
      rw [← S.ρ_add a b h]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc c.M, c.mul_inv, Matrix.one_mul]
    th := fun a => algebraMap o Ω (S.ζ ^ c.e a) * S.th a
    ev := fun a j => ∑ i, algebraMap o Ω (c.M i j) * S.ev a i
    th_mem := fun a => mul_mem (S.R.algebraMap_mem _) (S.th_mem a)
    ev_mem := fun a j => sum_mem fun i _ => mul_mem (S.R.algebraMap_mem _) (S.ev_mem a i)
    supp := by
      rw [← S.supp]
      congr 1
      ext a
      simp only [Set.mem_setOf_eq, ne_eq, mul_eq_zero, zeta_ne_zero S, false_or]
    th_ne := S.th_ne.imp fun a h => mul_ne_zero (zeta_ne_zero S _) h }
def Change.inv {S : ThetaSys o Ω} (c : Change S) : Change (change S c) where
  J := S.J
  M := c.M'
  M' := c.M
  mul_inv := c.inv_mul
  inv_mul := c.mul_inv
  e := fun a => ((S.r * S.N) ^ 2 - 1) * c.e a
end GlobalTheory.RealCompare
end


