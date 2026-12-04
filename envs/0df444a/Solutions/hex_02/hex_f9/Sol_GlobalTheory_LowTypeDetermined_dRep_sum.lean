-- Prove2me | solution 1 for GlobalTheory.LowTypeDetermined.dRep_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:48:43.24601+00:00
-- url     : https://prove2.me/submissions/74b700f7-90a9-4326-bb63-6c96bf521153

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_97.hex_25.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SobolevContinuityLowGeneration
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Theorems.hex_f9.hex_63.Thm_GlobalTheory_LowTypeDetermined_smoothAll_le
import Theorems.hex_d5.hex_23.Thm_GlobalTheory_LowTypeDetermined_inner_dRep
import Theorems.hex_1a.hex_49.Thm_GlobalTheory_LowTypeDetermined_dRep_sum_all
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology InnerProductSpace
open GlobalTheory GlobalTheory.LowTypeDetermined
open Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GardingVec GlobalTheory.LowTypeRestriction
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Matrix (Fin n) (Fin n) ℂ} {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.LowTypeDetermined
theorem _root_.solution (hG : IsUnit G) (hρ : IsURepOn (Formalism.QuantumDeterminants.UH G) ρ) (hd : Dense (smoothAll G ρ : Set H)) {k : ℕ}
    {B : Fin k → Matrix (Fin n) (Fin n) ℂ} (hB : ∀ i, B i ∈ lie G) {w : H} (hw : w ∈ smooth G ρ) (c : Fin k → ℝ) :
    dRep ρ (∑ i, c i • B i) w = ∑ i, (c i : ℂ) • dRep ρ (B i) w := by
  refine hd.eq_of_inner_right (𝕜 := ℂ) fun y hy => ?_
  have hy' := smoothAll_le hG hy
  rw [inner_dRep hG hρ hy' hw ((lie G).sum_mem fun i _ => (lie G).smul_mem (c i) (hB i)), dRep_sum_all hG hB hy,
    inner_sum, sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, inner_dRep hG hρ hy' hw (hB i), ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal,
    mul_neg]
end GlobalTheory.LowTypeDetermined
