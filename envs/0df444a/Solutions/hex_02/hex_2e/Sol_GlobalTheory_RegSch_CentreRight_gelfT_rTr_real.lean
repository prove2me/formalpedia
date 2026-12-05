-- Prove2me | solution 1 for GlobalTheory.RegSch.CentreRight.gelfT_rTr_real
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:55:33.883829+00:00
-- url     : https://prove2.me/submissions/4a6b4c38-d57e-46b7-8b5d-d594ae80d7f5

import Mathlib
import Definitions.hex_aa.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MeanPair
import Definitions.hex_6b.hex_97.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__RegularisingElement_c4d0484ca0a42e44
import Definitions.hex_bb.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinResidue_55541319c20c5c51
import Definitions.hex_a1.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__FirstTermIdentitySchrodinger_d294fa2642a8bb3e
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_c2.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinPolesStd_3ec38415b2a08096
import Definitions.hex_18.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinSimplePoleOfDoublingMethod_eea702fa33a2d0b6
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_b5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAutomorphicFormRightTranslateFiniteAdelic
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_TopMult
import Definitions.hex_5b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RightTranslateCommutesCenterAction
import Theorems.hex_4f.hex_d4.Thm_GlobalTheory_Dec_GelfAd_trace_pow_comm
import Theorems.hex_3d.hex_c2.Thm_GlobalTheory_Mem_AutSpace_infMat_mul_inv
import Theorems.hex_f1.hex_ca.Thm_GlobalTheory_Mem_RealTranslate_RderC_rTr
import Theorems.hex_da.hex_aa.Thm_GlobalTheory_Mem_RealTranslate_rTr_mem
import Theorems.hex_9f.hex_c3.Thm_GlobalTheory_RegSch_CentreRight_gelfT_eq
import Theorems.hex_ac.hex_52.Thm_GlobalTheory_SmoothForms_gelfA_eq_sum_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec)
open GlobalTheory.Core.Rk.SW (sch)
open GlobalTheory.Mem.AutSpace (SmFun)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.CentreRight
open GlobalTheory.Mem.AutSpace GlobalTheory.Mem.RealTranslate GlobalTheory.PointAtPlaceHom
open Formalism.MainNotions.StandardLattice (infMat)
variable {D : D7} {θ : InfFam D} {V : HSp D}
theorem solution (hθ : IsInfFam θ) {h : GA D V} (hh : IsRealPt θ h) (τ : D.what₂.Tau) (k : ℕ) {φ : GA D V → ℂ}
    (hφ : φ ∈ SmFun θ V) : gelfT θ V τ k (rTr V h φ) = rTr V h (gelfT θ V τ k φ) := by
  let T : Module.End ℂ (SmFun θ V) := (rTrLin h).restrict fun _ hx => rTr_mem hθ hh hx
  have h1 := infMat_mul_inv θ V τ h
  have h2 := mul_eq_one_comm.1 h1
  have hQP : (infMat D.sp.cm.sig V.gram (θ τ) h⁻¹)ᵀ * (infMat D.sp.cm.sig V.gram (θ τ) h)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  have key := GlobalTheory.Dec.GelfAd.trace_pow_comm
    (fun a b => MulOpposite.op (derEnd (V := V) hθ τ (Matrix.single a b 1))) (MulOpposite.op T) _ _ hQP
    (fun a b => by
      simp only [← MulOpposite.op_smul, ← Finset.op_sum, ← MulOpposite.op_mul, ← map_smul, ← map_sum]
      have e : ∑ c, ∑ d, ((infMat D.sp.cm.sig V.gram (θ τ) h)ᵀ a c * (infMat D.sp.cm.sig V.gram (θ τ) h⁻¹)ᵀ d b) •
          (Matrix.single c d 1 : Matrix (Fin V.rank) (Fin V.rank) ℂ) =
          infMat D.sp.cm.sig V.gram (θ τ) h * Matrix.single a b 1 * infMat D.sp.cm.sig V.gram (θ τ) h⁻¹ := by
        rw [Matrix.matrix_eq_sum_single (_ * Matrix.single a b 1 * _)]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
        congr 1
        simp [Matrix.mul_apply, Matrix.single, ite_and]
      rw [e]
      congr 1
      refine LinearMap.ext fun ψ => Subtype.ext ?_
      have := RderC_rTr hθ hh τ
        (infMat D.sp.cm.sig V.gram (θ τ) h * Matrix.single a b 1 * infMat D.sp.cm.sig V.gram (θ τ) h⁻¹) ψ.1
      rw [adAt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul,
        Matrix.mul_assoc (Matrix.single a b 1), h2,
        Matrix.mul_one] at this
      exact this.symm) (k + 1)
  rw [← GlobalTheory.SmoothForms.gelfA_eq_sum_pow] at key
  have := congrArg (fun S : (Module.End ℂ (SmFun θ V))ᵐᵒᵖ => (S.unop ⟨φ, hφ⟩).1) key
  rw [gelfT_eq hθ τ k ⟨φ, hφ⟩, gelfT_eq hθ τ k ⟨_, rTr_mem hθ hh hφ⟩]
  exact congrArg (fun F => (-1 : ℂ) ^ (k + 1) • F) this.symm
