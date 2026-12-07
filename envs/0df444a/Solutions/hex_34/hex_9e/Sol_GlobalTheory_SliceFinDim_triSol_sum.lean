-- Prove2me | solution 1 for GlobalTheory.SliceFinDim.triSol_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:37:26.290482+00:00
-- url     : https://prove2.me/submissions/6a6361dc-325a-4f14-8688-a6a04dc37c7f

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_dc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyFiniteDimSpan
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SliceFinDim
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.SliceFinDim
theorem _root_.solution (c : ℕ → ℕ → ℂ) (hc : ∀ n, c n n = 1) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), triSol c m * c n m = n := by
  rw [Finset.sum_range_succ, hc, mul_one]
  conv_lhs => rw [triSol]
  rw [Fin.sum_univ_eq_sum_range (fun m => triSol c m * c n m) n]
  ring
end GlobalTheory.SliceFinDim
