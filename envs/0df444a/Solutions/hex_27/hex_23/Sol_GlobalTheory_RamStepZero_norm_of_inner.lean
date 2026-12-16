-- Prove2me | solution 1 for GlobalTheory.RamStepZero.norm_of_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:19:42.991124+00:00
-- url     : https://prove2.me/submissions/31267857-d7d0-4f81-bb10-2f8d5c92b21c

import Mathlib
import Definitions.hex_ad.hex_57.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TailRd
import Definitions.hex_97.hex_73.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PairForm
import Definitions.hex_72.hex_50.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnitRatio
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_35.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeterssonStepZeroScalarFormsEqPosMulInnerStatement
import Definitions.hex_9c.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelPrimeOperatorsStepZeroScaleNorms
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_06.hex_4b.Thm_GlobalTheory_SplitOffPlaces_sqrt_sq
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl GlobalTheory.SeeSaw ValuativeRel IsLocalRing
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RamStepZero
namespace GlobalTheory.RamStepZero
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f : E → E) (Q : ℝ) (hQ : 0 ≤ Q)
    (h : ∀ x y, inner ℂ (f x) (f y) = (Q : ℂ) * inner ℂ x y) (x : E) : ‖f x‖ = Real.sqrt Q * ‖x‖ := by
  have h1 := h x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖f x‖ ^ 2 = Q * ‖x‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    exact h1
  rw [← Real.sqrt_sq (norm_nonneg (f x)), h2, Real.sqrt_mul hQ, Real.sqrt_sq (norm_nonneg x)]
end GlobalTheory.RamStepZero
