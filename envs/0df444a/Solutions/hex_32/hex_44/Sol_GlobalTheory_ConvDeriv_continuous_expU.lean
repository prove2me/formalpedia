-- Prove2me | solution 1 for GlobalTheory.ConvDeriv.continuous_expU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:09:44.849885+00:00
-- url     : https://prove2.me/submissions/1a3493b6-07bd-4f64-90c2-fe57c71155af

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_60.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrthonormalPlaceBasis
import Definitions.hex_b0.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopologyStatement
import Definitions.hex_3d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariantStatement
import Definitions.hex_c4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuousStatement
import Definitions.hex_ce.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvariantExtensionIntegrableOnCompact
import Definitions.hex_f1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDerivAtConvolutionArchimedeanUnitaryLieAlgebr
import Theorems.hex_7f.hex_60.Thm_GlobalTheory_ConvDeriv_expU_inv
import Theorems.hex_04.hex_cd.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OrthonormalPlaceBasis_uMat_expU
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.uMat_expU



set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.ConvDeriv
namespace GlobalTheory.ConvDeriv
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} (X : gLie ε) : Continuous fun t : ℝ => expU (t • X) := by
  have hexp : ∀ Y : gLie ε, Continuous fun t : ℝ =>
      ((expU (t • Y) : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
    intro Y
    have h : (fun t : ℝ => ((expU (t • Y) : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) =
        fun t => NormedSpace.exp (t • (Y : Matrix (Fin n) (Fin n) ℂ)) := by
      funext t
      rw [← Submodule.coe_smul, ← uMat_expU]
    rw [h]
    open Matrix.Norms.Operator in
    · exact continuous_iff_continuousAt.2 fun t =>
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) (Y : Matrix (Fin n) (Fin n) ℂ) t).continuousAt
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨hexp X, ?_⟩)
  convert hexp (-X) using 1
  funext t
  rw [← expU_inv]
  rfl
end GlobalTheory.ConvDeriv
