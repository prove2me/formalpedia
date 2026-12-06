-- Prove2me | solution 2 for GlobalTheory.UnfoldSumBd.val_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:31:18.835647+00:00
-- url     : https://prove2.me/submissions/4283cb06-6717-4b2a-8f2a-2159ffe6a021

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_e8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralEqFiniteSumOverNumberField
import Definitions.hex_5b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralPeriodicCompactSupportEqFiniteSum
import Definitions.hex_c9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralPositionOneEqFiniteSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData
noncomputable section
open GlobalTheory GlobalTheory.UnfoldSumBd
open GlobalTheory.SymChain GlobalTheory.SymBridge GlobalTheory.UnfoldSum
namespace GlobalTheory.UnfoldSumBd
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] (ϖ : kˣ) (hv : valuation k (ϖ : k) < 1)
    {N B : ℕ} (h : N ≤ B) : valuation k ((ϖ : k) ^ B) ≤ valuation k ((ϖ : k) ^ N) := by
  rw [show B = N + (B - N) by omega, pow_add, map_mul]
  exact mul_le_of_le_one_right zero_le' (by rw [map_pow]; exact pow_le_one' hv.le _)
end GlobalTheory.UnfoldSumBd
