-- Prove2me | solution 1 for GlobalTheory.BranchFamily.fnOf_ten_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T21:00:27.954473+00:00
-- url     : https://prove2.me/submissions/ed9bd854-dbdf-4d03-8f99-f64f4adc6dbb

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
import Definitions.hex_2e.hex_36.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BrEqv
import Definitions.hex_f7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqSmulOfUnitaryEquivariant
import Definitions.hex_2c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSpanTprodOfCommuteAtEachPlace
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPiTensorMvPolynomialEquivBlocks
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BranchingMultiplicityOneUnitaryFamilies
import Theorems.hex_c7.hex_cb.Thm_GlobalTheory_BranchFamily_fnOf_ten
import Theorems.hex_b6.hex_3c.Thm_GlobalTheory_BranchFamily_eval_rowAct
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_97.hex_1f.Thm_GlobalTheory_ValueSpaceCoordinates_eval_rowAct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.BranchFamily
open MvPolynomial
variable {ι : Type} [Fintype ι]
namespace GlobalTheory.BranchFamily
theorem _root_.solution {n : ℕ} (G : ι → Matrix (Fin n) (Fin n) ℂ) (s : ι → ℤ)
    (f : ι → MvPolynomial (Fin n × Fin n) ℂ) (τ : ι) (g : Matrix (Fin n) (Fin n) ℂ) (z z' : Frames G)
    (hz : IsTr (Function.update (1 : ι → Matrix (Fin n) (Fin n) ℂ) τ g) z z') :
    fnOf G s 1 (ten (Function.update f τ (g.det ^ s τ • Formalism.GradedWeylDivisibility.rowAct ℂ g (f τ)))) z = fnOf G s 1 (ten f) z' := by
  rw [fnOf_ten, fnOf_ten]
  refine Finset.prod_congr rfl fun σ _ => ?_
  have h := hz σ
  by_cases hσ : σ = τ
  · subst hσ
    rw [Function.update_self] at h ⊢
    rw [h, smul_eval, eval_rowAct, Matrix.det_mul, mul_zpow]
    ring
  · rw [Function.update_of_ne hσ] at h ⊢
    rw [h, Pi.one_apply, Matrix.one_mul]
end GlobalTheory.BranchFamily
