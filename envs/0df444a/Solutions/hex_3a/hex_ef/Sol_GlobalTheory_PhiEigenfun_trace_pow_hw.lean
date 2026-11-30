-- Prove2me | solution 1 for GlobalTheory.PhiEigenfun.trace_pow_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:48:31.495918+00:00
-- url     : https://prove2.me/submissions/70cdb698-5470-443f-8530-7e6ba9d1ce46

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_b3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdPartialZpow
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_78.hex_2d.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_HWDiag
import Definitions.hex_b2.hex_85.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_TrPowSumFilterZero
import Definitions.hex_9e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeries
import Theorems.hex_5e.hex_76.Thm_GlobalTheory_PhiEigenfun_epow_eq
import Theorems.hex_34.hex_86.Thm_GlobalTheory_PhiEigenfun_trPow_eq
import Theorems.hex_32.hex_f5.Thm_Formalism_REAL_TrPow_diag
import Theorems.hex_17.hex_79.Thm_Formalism_REAL_generatorPowDiagRecursion_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
noncomputable section
open GlobalTheory GlobalTheory.PhiEigenfun
variable {n : ℕ}
namespace GlobalTheory.PhiEigenfun
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] (E : Fin n → Fin n → Module.End ℂ V)
    (ν : Fin n → ℂ) (v : V) (hE : GlRel E) (hv : IsHW E ν v) (k : ℕ) :
    (∑ c, (Matrix.of E ^ k) c c) v = (∑ a, ∑ b, (Amat (lsh ν) ^ k) a b) • v := by
  rw [LinearMap.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← epow_eq, TrPow_diag generatorPowDiagRecursion_holds E ν v hE hv k c, trPow_eq]
end GlobalTheory.PhiEigenfun
