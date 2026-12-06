-- Prove2me | solution 1 for GlobalTheory.ShellSumEqv.shellSum_eqv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:11:47.602368+00:00
-- url     : https://prove2.me/submissions/c061b172-0814-4978-b3e2-99fa7926535e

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
import Theorems.hex_8c.hex_ae.Thm_GlobalTheory_ShellSumEqv_differentiable_apow
import Theorems.hex_6c.hex_ed.Thm_GlobalTheory_ShellSumEqv_differentiable_shellSum
import Theorems.hex_b0.hex_8a.Thm_GlobalTheory_ShellSumEqv_exists_integrable
import Theorems.hex_ae.hex_e0.Thm_GlobalTheory_ShellSumEqv_integral_eq_shellSum
import Theorems.hex_d6.hex_0f.Thm_GlobalTheory_SplitFlip_comp_mul_mem_SB
import Theorems.hex_24.hex_1e.Thm_GlobalTheory_T_zeta_integral_equivariant_nonzero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
theorem solution (hϖ : IsUnif ϖ) (hν : IsSmU ν) (hram : ¬ IsUnram ν) (hcond : CondLE ϖ e ν) {a : ℕ}
    (g₁ g₂ : GL (Fin a) k) {φ : Matrix (Fin a) (Fin a) k → ℂ} (hφ : φ ∈ SB (Matrix (Fin a) (Fin a) k)) (z : ℂ) :
    (ν (gdet g₁ * gdet g₂) : ℂ) * apow (gdet g₁ * gdet g₂) z *
      shellSum (haarVol (KO k (Fin a))) ϖ ν z (fun X => φ (g₁.val * X * g₂.val)) =
      shellSum (haarVol (KO k (Fin a))) ϖ ν z φ := by
  have hφ' := comp_mul_mem_SB g₁ g₂ hφ
  obtain ⟨B₁, h₁⟩ := exists_integrable hν hφ
  obtain ⟨B₂, h₂⟩ := exists_integrable hν hφ'
  set B := max (max B₁ B₂) ((a : ℝ) - 1) with hB
  have hL : Differentiable ℂ fun w => (ν (gdet g₁ * gdet g₂) : ℂ) * apow (gdet g₁ * gdet g₂) w *
      shellSum (haarVol (KO k (Fin a))) ϖ ν w (fun X => φ (g₁.val * X * g₂.val)) :=
    ((differentiable_apow _).const_mul _).mul (differentiable_shellSum hϖ hram hcond hφ')
  have hR := differentiable_shellSum hϖ hram hcond hφ
  have ho : IsOpen {w : ℂ | B < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hE := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun w _ => hL.analyticAt w)
    (fun w _ => hR.analyticAt w) isPreconnected_univ (Set.mem_univ (((B + 1 : ℝ)) : ℂ)) (by
      filter_upwards [ho.mem_nhds (show B < (((B + 1 : ℝ)) : ℂ).re by simp)] with w hw
      have hw : B < w.re := hw
      have hB1 : B₁ < w.re := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hw
      have hB2 : B₂ < w.re := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hw
      have hB3 : (a : ℝ) - 1 < w.re := lt_of_le_of_lt (le_max_right _ _) hw
      rw [← integral_eq_shellSum hϖ hram hcond hφ (h₁ w hB1),
        ← integral_eq_shellSum hϖ hram hcond hφ' (h₂ w hB2)]
      exact (GlobalTheory.T.zeta_integral_equivariant_nonzero k a ν w hν hB3).1.2.2 g₁ g₂ φ hφ)
  exact hE (Set.mem_univ z)
