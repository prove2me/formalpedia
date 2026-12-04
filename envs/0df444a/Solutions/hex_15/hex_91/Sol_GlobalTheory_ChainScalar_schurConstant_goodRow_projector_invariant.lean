-- Prove2me | solution 1 for GlobalTheory.ChainScalar.schurConstant_goodRow_projector_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:51:03.957079+00:00
-- url     : https://prove2.me/submissions/54679e61-adac-4f0f-b0ed-ba0dd93799ca

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_01.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicityInnerProductUnitTwistedRightTranslat
import Definitions.hex_66.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultValueLeftContLevel
import Definitions.hex_1a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLevChiFlagLEqOne
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_49.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarMapMulRightOfMemCompactSubgroup
import Definitions.hex_28.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockDetSingleBlockSecondEqOneOfLe
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_78.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeInnerProductModel
import Definitions.hex_7d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionOnAdelicFunctionsEqZeroOfNoLift
import Theorems.hex_23.hex_76.Thm_GlobalTheory_ChainScalar_ip_unique
import Theorems.hex_09.hex_71.Thm_GlobalTheory_ChainScalar_ip_sum
import Theorems.hex_d5.hex_3b.Thm_GlobalTheory_ChainScalar_sum_adjoint_eq
import Theorems.hex_8c.hex_fa.Thm_GlobalTheory_ChainScalar_e_mem_EE
import Theorems.hex_dc.hex_bf.Thm_GlobalTheory_ChainScalar_goodRowsProjector_apply_eq_sum
import Theorems.hex_4d.hex_5e.Thm_GlobalTheory_ChainScalar_e_gE
import Theorems.hex_58.hex_76.Thm_GlobalTheory_ChainScalar_sum_gE
import Theorems.hex_44.hex_59.Thm_GlobalTheory_ChainScalar_gE_gE_inv
import Theorems.hex_1d.hex_aa.Thm_GlobalTheory_ChainScalar_ip_act
import Theorems.hex_ad.hex_9d.Thm_GlobalTheory_ChainScalar_norm_gE
import Theorems.hex_5c.hex_f9.Thm_Formalism_IndefR_Mult_postOn_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainScalar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
namespace GlobalTheory.ChainScalar
theorem _root_.solution (hM : R.IsModels) (hS : GlobalTheory.Hk3.SchurAll R) {x : R.HE.H} (hx : x ≠ 0) {U : MMap (R.MY 0)} (hU : U ∈ Mult0 R) {a : ℂ}
    (ha : IsMultIP (R.MY 0) R.ν0 R.fd0 (R.HE.e x) U a) :
    IsMultIP (R.MY 0) R.ν0 R.fd0 (R.HE.e x) (postOn (R.MY 0) R.e0 U) a := by
  have hmem : ∀ y, R.HE.e y ∈ Mult0 R := fun y => (e_mem_EE hM.HE y).1
  choose b hb using fun g => hS.2.1 hM.inf hM.ν0.1.1 hM.ν0.2 _ (hmem (R.gE g⁻¹ x)) _ hU
  have hb' : ∀ g, IsMultIP (R.MY 0) R.ν0 R.fd0 (R.HE.e x)
      (postOn (R.MY 0) (actL (Yc D 0) (R.βY 0) (R.dat0 R.triv) (R.eG g)) U) (b g) := fun g =>
    ip_act hM hx g (hmem (R.gE g⁻¹ x)) hU (fun v => by rw [← e_gE hM.gE, gE_gE_inv]) (fun _ => rfl) (hb g)
  have h1 : IsMultIP (R.MY 0) R.ν0 R.fd0 (R.HE.e x) U (∑ g, RealDat.eC (A := A) D.what₂.embLL g * b g) := by
    refine ip_sum _ _ _ hb fun v v' h => ?_
    conv_lhs => rw [← sum_adjoint_eq R.gE (norm_gE hM) _ (sum_gE hM.HE hM.gE) x]
    rw [map_sum, MultilinearMap.sum_apply, Finset.sum_apply, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, MultilinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, star_mul', star_star, mul_assoc]
  rw [ip_unique _ ha h1]
  refine ip_sum _ _ _ hb' fun v v' h => ?_
  rw [postOn_apply, goodRowsProjector_apply_eq_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rfl
end GlobalTheory.ChainScalar
