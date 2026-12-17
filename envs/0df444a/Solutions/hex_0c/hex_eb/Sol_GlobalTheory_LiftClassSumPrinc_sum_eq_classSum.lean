-- Prove2me | solution 1 for GlobalTheory.LiftClassSumPrinc.sum_eq_classSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:18:10.831233+00:00
-- url     : https://prove2.me/submissions/d30d1168-f9bf-4921-a041-b11ee158aff2

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThFEqIntegral
import Definitions.hex_c5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLiftIsLiftPrincipalLevelDatumRealisation
import Definitions.hex_47.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftEqClassSumThetaKernelsLowestKType
import Definitions.hex_6c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatVectorEqUnitMulCentralTranslateLiftVectorStatement
import Definitions.hex_c5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatVecExistsUnique
import Definitions.hex_f7.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsClassSystem
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_9e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVectorTorusAction
import Definitions.hex_87.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftEqMultiplePrincipalLevelClassSum
import Theorems.hex_ea.hex_07.Thm_GlobalTheory_LiftClassSumPrinc_stab_mul_central
import Theorems.hex_c6.hex_f4.Thm_GlobalTheory_LiftClassSumPrinc_ser_transl
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_3e.hex_76.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_MW
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d4.hex_fd.Thm_Formalism_FourierDecayAlt_P_WittOrthonormalBasis_onb
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_2c.hex_f6.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_sg0
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_9e.hex_cd.Thm_Formalism_MainNotions_OrbitPlaces_classSum
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_51.hex_4d.Thm_GlobalTheory_ConjTwist_BaseOf_series_eq_ser
import Theorems.hex_6f.hex_19.Thm_GlobalTheory_DefLift_AllPlus_cart
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_90.hex_f8.Thm_GlobalTheory_ExportSeries_Base_classSum_apply
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_1c.hex_1d.Thm_GlobalTheory_HeckeParts_LocRep_fin
import Theorems.hex_df.hex_15.Thm_GlobalTheory_KS_InvHom_inv_one
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_39.hex_d7.Thm_PI_Residue_classSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.LiftClassSumPrinc
open GlobalTheory.ConjTwist GlobalTheory.FlatVecSum
namespace GlobalTheory.LiftClassSumPrinc
theorem _root_.solution {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
    {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (j : Fin D.R.m) (t : T0)
    {B : Base (Vc D j) (Wc D j)} (hB : BaseOf R j B) (ψ : Twist D Circle) {c0 : ℂ} (hc0 : c0 ≠ 0) {z' : GA D (Vc D j)}
    (hz' : z' ∈ GfC (Vc D j)) (hzc : Formalism.IndefR.FWT.fin (Vc D j) z' ∈ Subgroup.center (Bridge.Gf (Vc D j)))
    (hflat : c0 • R.ωP j t (z', 1) (R.vP j t) = (princ B).vecFlat ψ)
    {χS χT : (AE D)ˣ →* Circle} (hom : IsWeilDatumO R.ψ (Vc D j) (Wc D j) χS χT (R.ωP j t)) (hθ : IsInfFam R.θ)
    (hv : IsThetaFunO R.ψ (Vc D j) (Wc D j) (R.vP j t)) {m : ℕ} (h₀ : Fin m → GA D (Vc D j))
    (J : Subgroup (Bridge.Gf (Vc D j))) (hrel : ((princ B).levJ ψ).relIndex J = 1) (Ef : Bridge.Gf (Vc D j) → (R.cV j).W)
    (u : ∀ ρ, lowT (R.MW j (sg0 D A)) ρ) (g : GA D (Wc D j)) :
    ∑ k, ((((princ B).levJ ψ).relIndex J : ℕ) : ℂ)⁻¹ *
        ((Nat.card (Bridge.stab (Bridge.ratF (Vc D j)) ((princ B).levJ ψ) (Formalism.IndefR.FWT.fin (Vc D j) (h₀ k * z'))) : ℕ) : ℂ)⁻¹ *
        thetaKO (R.ωP j t) (h₀ k * z') g
          ((pureTensorO R.ψ R.θ (Vc D j) (Wc D j) (fun _ => 1) (cart (R.MW j (sg0 D A))) (R.BV j) (onb (R.MW j (sg0 D A)))
            (R.vP j t) ∘ₗ R.ioP j (PiTensorProduct.tprod ℂ u)) (Ef (Formalism.IndefR.FWT.fin (Vc D j) (h₀ k * z')))) =
      (c0⁻¹ • (princ B).classSum (R.ωP j t) ψ h₀
        (fun h => R.ioP j (PiTensorProduct.tprod ℂ u) (Ef (h * Formalism.IndefR.FWT.fin (Vc D j) z')))) g := by
  rw [Pi.smul_apply, Base.classSum_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfin1 : Formalism.IndefR.FWT.fin (Vc D j) (h₀ k * z') = finPt (Vc D j) (h₀ k) * Formalism.IndefR.FWT.fin (Vc D j) z' :=
    map_mul _ _ _
  rw [Pi.smul_apply, smul_eq_mul, hrel, Nat.cast_one, inv_one, one_mul, hfin1, stab_mul_central _ _ _ hzc,
    show (princ B).F = B.F from rfl, hB.series_eq_ser, ← hflat, ser_transl R j t hom hθ hv hz', mul_left_comm _ c0,
    ← mul_assoc c0⁻¹ c0, inv_mul_cancel₀ hc0, one_mul]
  rfl
end GlobalTheory.LiftClassSumPrinc
