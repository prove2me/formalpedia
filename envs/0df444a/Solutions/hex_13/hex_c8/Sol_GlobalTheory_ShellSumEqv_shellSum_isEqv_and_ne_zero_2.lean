-- Prove2me | solution 2 for GlobalTheory.ShellSumEqv.shellSum_isEqv_and_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:34.09271+00:00
-- url     : https://prove2.me/submissions/7a11273f-5123-42a5-a49b-036be3fa1277

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIntegralShellsVanishBeyondPeriodRamifiedStatement
import Definitions.hex_2d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIntegralEquivariantNonzeroStatement
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanAntitone
import Definitions.hex_e7.hex_ea.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Cartan
import Definitions.hex_8e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableZetaIntegrand
import Definitions.hex_71.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulLeftInvariantVolGL
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShellSumEquivariantNonzero
import Theorems.hex_07.hex_cf.Thm_GlobalTheory_ShellSumEqv_shellSum_add
import Theorems.hex_1a.hex_2b.Thm_GlobalTheory_ShellSumEqv_shellSum_eqv
import Theorems.hex_53.hex_85.Thm_GlobalTheory_ShellSumEqv_exists_ne_zero
import Theorems.hex_8b.hex_ac.Thm_GlobalTheory_Published_SvN_exists_ne_zero
import Theorems.hex_c5.hex_62.Thm_GlobalTheory_SplitFlip_shellSum_smul
import Theorems.hex_bb.hex_2e.Thm_GlobalTheory_VacuumO_exists_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
noncomputable section
open GlobalTheory GlobalTheory.ShellSumEqv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]
variable {ϖ : kˣ} {ν : kˣ →* ℂˣ} {e : ℕ}
namespace GlobalTheory.ShellSumEqv
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (ϖ : kˣ) (n e : ℕ) (ν : kˣ →* ℂˣ) (z : ℂ),
    IsUnif ϖ → IsSmU ν → ¬ IsUnram ν → CondLE ϖ e ν →
    IsEqv ν z (shellSum (haarVol (KO k (Fin n))) ϖ ν z) ∧
    ∃ φ ∈ SB (Matrix (Fin n) (Fin n) k), shellSum (haarVol (KO k (Fin n))) ϖ ν z φ ≠ 0 := by
  intro k _ _ _ _ _ _ ϖ n e ν z hϖ hν hram hcond
  refine ⟨⟨fun φ hφ φ' hφ' => shellSum_add hϖ hram hcond hφ hφ' z, fun c φ _ => ?_,
    fun g₁ g₂ φ hφ => shellSum_eqv hϖ hν hram hcond g₁ g₂ hφ z⟩, exists_ne_zero hϖ hcond z⟩
  exact shellSum_smul _ ϖ ν z c φ
end GlobalTheory.ShellSumEqv
