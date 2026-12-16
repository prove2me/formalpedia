-- Prove2me | solution 2 for GlobalTheory.GradedLogDeriv.nonneg_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T21:12:40.867762+00:00
-- url     : https://prove2.me/submissions/49c2bf0f-3cd9-4163-8ee3-6f0c9d678d00

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_34.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugateStatement
import Definitions.hex_56.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDerivWirtingerDecompositionStatement
import Definitions.hex_05.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveDefiniteLeadingMinorInverseBoundStatement
import Definitions.hex_e8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBoundedFormMulVecBoundStatement
import Definitions.hex_03.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceProductSubmatrixNormBoundStatement
import Definitions.hex_55.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMetricDerivativeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MatDeriv GlobalTheory.GradedNorm Matrix ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexOrder Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GradedLogDeriv
theorem _root_.solution {m : ℕ} (hm : 0 < m) (X : Matrix (Fin m) (Fin m) ℂ) (a : ℝ)
    (h : ∀ x, ‖X *ᵥ x‖ ≤ a * ‖x‖) : 0 ≤ a := by
  have h1 := h (Pi.single ⟨0, hm⟩ 1)
  have h2 : ‖(Pi.single ⟨0, hm⟩ (1:ℂ) : Fin m → ℂ)‖ = 1 := by
    rw [Pi.norm_single, norm_one]
  rw [h2, mul_one] at h1
  exact (norm_nonneg _).trans h1
