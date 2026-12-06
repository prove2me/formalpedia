-- Prove2me | solution 1 for GlobalTheory.T.shell_sum_equivariant_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:21:20.894559+00:00
-- url     : https://prove2.me/submissions/177a659d-326a-4b09-a82c-c9637988002c

import Mathlib
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShellSumEquivariantNonzero
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_d1.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShellSumEquivariantNonzeroStatement
import Theorems.hex_8c.hex_ae.Thm_GlobalTheory_ShellSumEqv_differentiable_apow
import Theorems.hex_b0.hex_8a.Thm_GlobalTheory_ShellSumEqv_exists_integrable
import Theorems.hex_53.hex_85.Thm_GlobalTheory_ShellSumEqv_exists_ne_zero
import Theorems.hex_da.hex_58.Thm_GlobalTheory_ShellSumEqv_exists_unique_shell
import Theorems.hex_5c.hex_ac.Thm_GlobalTheory_ShellSumEqv_isOpen_shellSet
import Theorems.hex_51.hex_03.Thm_GlobalTheory_ShellSumEqv_shell_eq_mul
import Theorems.hex_d6.hex_0f.Thm_GlobalTheory_SplitFlip_comp_mul_mem_SB
import Theorems.hex_c5.hex_62.Thm_GlobalTheory_SplitFlip_shellSum_smul
import Theorems.hex_aa.hex_9a.Thm_GlobalTheory_T_zetaIntegralShells_vanish_beyondPeriod_ramified
import Theorems.hex_24.hex_1e.Thm_GlobalTheory_T_zeta_integral_equivariant_nonzero
import Theorems.hex_60.hex_be.Thm_P2M_GlobalTheory_SplitWeil_nabs_pos__162ed63212bf
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
noncomputable section
namespace GlobalTheory.ShellSumEqv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]
section Shells
variable {ϖ : kˣ} {ν : kˣ →* ℂˣ} {e : ℕ}
theorem integrableOn_shell (hϖ : IsUnif ϖ) (hram : ¬ IsUnram ν) (hcond : CondLE ϖ e ν) {a : ℕ}
    {φ : Matrix (Fin a) (Fin a) k → ℂ} (hφ : φ ∈ SB (Matrix (Fin a) (Fin a) k)) (m : Fin a → ℤ) (w : ℂ) :
    IntegrableOn (fun g : GL (Fin a) k => φ g.val * (ν (gdet g) : ℂ) * apow (gdet g) w) (shellSet ϖ m)
      (haarVol (KO k (Fin a))) :=
  (GlobalTheory.T.zetaIntegralShells_vanish_beyondPeriod_ramified k ϖ hϖ ν e hram hcond a (haarVol (KO k (Fin a))) φ hφ).1 m w
end Shells
end GlobalTheory.ShellSumEqv
end
end
section
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
noncomputable section
namespace GlobalTheory.ShellSumEqv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]
section Shells
variable {ϖ : kˣ} {ν : kˣ →* ℂˣ} {e : ℕ}
theorem finite_shells (hϖ : IsUnif ϖ) (hram : ¬ IsUnram ν) (hcond : CondLE ϖ e ν) {a : ℕ}
    {φ : Matrix (Fin a) (Fin a) k → ℂ} (hφ : φ ∈ SB (Matrix (Fin a) (Fin a) k)) :
    {m : {m : Fin a → ℤ // Antitone m} | ∃ z : ℂ, shell (haarVol (KO k (Fin a))) ϖ ν z φ m.1 ≠ 0}.Finite :=
  (GlobalTheory.T.zetaIntegralShells_vanish_beyondPeriod_ramified k ϖ hϖ ν e hram hcond a (haarVol (KO k (Fin a))) φ hφ).2.2.2
end Shells
end GlobalTheory.ShellSumEqv
end
end
section
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
noncomputable section
namespace GlobalTheory.ShellSumEqv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]
section Shells
variable {ϖ : kˣ} {ν : kˣ →* ℂˣ} {e : ℕ}
theorem support_finite (hϖ : IsUnif ϖ) (hram : ¬ IsUnram ν) (hcond : CondLE ϖ e ν) {a : ℕ}
    {φ : Matrix (Fin a) (Fin a) k → ℂ} (hφ : φ ∈ SB (Matrix (Fin a) (Fin a) k)) (w : ℂ) :
    (Function.support fun m : {m : Fin a → ℤ // Antitone m} =>
      shell (haarVol (KO k (Fin a))) ϖ ν w φ m.1).Finite :=
  (finite_shells hϖ hram hcond hφ).subset fun m hm => ⟨w, hm⟩
end Shells
end GlobalTheory.ShellSumEqv
end
end
section
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
noncomputable section
namespace GlobalTheory.ShellSumEqv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]
section Main
variable {ϖ : kˣ} {ν : kˣ →* ℂˣ} {e : ℕ}
theorem shellSum_add (hϖ : IsUnif ϖ) (hram : ¬ IsUnram ν) (hcond : CondLE ϖ e ν) {a : ℕ}
    {φ φ' : Matrix (Fin a) (Fin a) k → ℂ} (hφ : φ ∈ SB (Matrix (Fin a) (Fin a) k))
    (hφ' : φ' ∈ SB (Matrix (Fin a) (Fin a) k)) (w : ℂ) :
    shellSum (haarVol (KO k (Fin a))) ϖ ν w (φ + φ') =
      shellSum (haarVol (KO k (Fin a))) ϖ ν w φ + shellSum (haarVol (KO k (Fin a))) ϖ ν w φ' := by
  unfold shellSum
  rw [← finsum_add_distrib (support_finite hϖ hram hcond hφ w) (support_finite hϖ hram hcond hφ' w)]
  refine finsum_congr fun m => ?_
  unfold shell
  rw [← integral_add (integrableOn_shell hϖ hram hcond hφ m.1 w) (integrableOn_shell hϖ hram hcond hφ' m.1 w)]
  congr 1
  funext g
  simp only [Pi.add_apply]
  ring
end Main
end GlobalTheory.ShellSumEqv
end
end
section
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
noncomputable section
namespace GlobalTheory.ShellSumEqv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]
section Shells
variable {ϖ : kˣ} {ν : kˣ →* ℂˣ} {e : ℕ}
theorem differentiable_shellSum (hϖ : IsUnif ϖ) (hram : ¬ IsUnram ν) (hcond : CondLE ϖ e ν) {a : ℕ}
    {φ : Matrix (Fin a) (Fin a) k → ℂ} (hφ : φ ∈ SB (Matrix (Fin a) (Fin a) k)) :
    Differentiable ℂ fun w => shellSum (haarVol (KO k (Fin a))) ϖ ν w φ := by
  set F := (finite_shells hϖ hram hcond hφ).toFinset
  have h : (fun w => shellSum (haarVol (KO k (Fin a))) ϖ ν w φ) =
      fun w => ∑ m ∈ F, shell (haarVol (KO k (Fin a))) ϖ ν w φ m.1 := by
    funext w
    refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
    simpa [F] using (⟨w, hm⟩ : ∃ z : ℂ, shell (haarVol (KO k (Fin a))) ϖ ν z φ m.1 ≠ 0)
  rw [h]
  refine Differentiable.fun_sum fun m _ => ?_
  show Differentiable ℂ fun w => shell (haarVol (KO k (Fin a))) ϖ ν w φ m.1
  rw [funext fun w => shell_eq_mul (ϖ := ϖ) (ν := ν) (haarVol (KO k (Fin a))) φ m.1 w]
  refine Differentiable.const_mul ?_ _
  have hp := nabs_pos' (gdet (diagGL fun i => ϖ ^ m.1 i))
  exact differentiable_id.const_cpow (Or.inl (by exact_mod_cast hp.ne'))
end Shells
end GlobalTheory.ShellSumEqv
end
end
section
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
noncomputable section
namespace GlobalTheory.ShellSumEqv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]
section Shells
variable {ϖ : kˣ} {ν : kˣ →* ℂˣ} {e : ℕ}
theorem integral_eq_shellSum (hϖ : IsUnif ϖ) (hram : ¬ IsUnram ν) (hcond : CondLE ϖ e ν) {a : ℕ}
    {φ : Matrix (Fin a) (Fin a) k → ℂ} (hφ : φ ∈ SB (Matrix (Fin a) (Fin a) k)) {w : ℂ}
    (hint : Integrable (fun g : GL (Fin a) k => φ g.val * (ν (gdet g) : ℂ) * apow (gdet g) w)
      (haarVol (KO k (Fin a)))) :
    ∫ g, φ g.val * (ν (gdet g) : ℂ) * apow (gdet g) w ∂(haarVol (KO k (Fin a))) =
      shellSum (haarVol (KO k (Fin a))) ϖ ν w φ := by
  set S : {m : Fin a → ℤ // Antitone m} → Set (GL (Fin a) k) := fun m => shellSet ϖ m.1 with hS
  have hU : ⋃ m, S m = Set.univ :=
    Set.eq_univ_of_forall fun g => Set.mem_iUnion.2 (exists_unique_shell hϖ g).exists
  have hd : Pairwise (Function.onFun Disjoint S) := fun m m' hne =>
    Set.disjoint_left.2 fun g h1 h2 => hne ((exists_unique_shell hϖ g).unique h1 h2)
  haveI : BorelSpace (GL (Fin a) k) := borel_GL
  have hm : ∀ m, MeasurableSet (S m) := fun m => (isOpen_shellSet ϖ m.1).measurableSet
  calc _ = ∫ g in ⋃ m, S m, φ g.val * (ν (gdet g) : ℂ) * apow (gdet g) w ∂(haarVol (KO k (Fin a))) := by
        rw [hU, Measure.restrict_univ]
    _ = ∑' m, ∫ g in S m, φ g.val * (ν (gdet g) : ℂ) * apow (gdet g) w ∂(haarVol (KO k (Fin a))) :=
        integral_iUnion hm hd hint.integrableOn
    _ = ∑ᶠ m, ∫ g in S m, φ g.val * (ν (gdet g) : ℂ) * apow (gdet g) w ∂(haarVol (KO k (Fin a))) :=
        tsum_eq_finsum (support_finite hϖ hram hcond hφ w)
    _ = _ := rfl
end Shells
end GlobalTheory.ShellSumEqv
end
end
section
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
noncomputable section
namespace GlobalTheory.ShellSumEqv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]
section Main
variable {ϖ : kˣ} {ν : kˣ →* ℂˣ} {e : ℕ}
theorem shellSum_eqv (hϖ : IsUnif ϖ) (hν : IsSmU ν) (hram : ¬ IsUnram ν) (hcond : CondLE ϖ e ν) {a : ℕ}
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
end Main
end GlobalTheory.ShellSumEqv
end
end
section
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
noncomputable section
namespace GlobalTheory.ShellSumEqv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]
section Main
variable {ϖ : kˣ} {ν : kˣ →* ℂˣ} {e : ℕ}
theorem shellSum_isEqv_and_ne_zero : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (ϖ : kˣ) (n e : ℕ) (ν : kˣ →* ℂˣ) (z : ℂ),
    IsUnif ϖ → IsSmU ν → ¬ IsUnram ν → CondLE ϖ e ν →
    IsEqv ν z (shellSum (haarVol (KO k (Fin n))) ϖ ν z) ∧
    ∃ φ ∈ SB (Matrix (Fin n) (Fin n) k), shellSum (haarVol (KO k (Fin n))) ϖ ν z φ ≠ 0 := by
  intro k _ _ _ _ _ _ ϖ n e ν z hϖ hν hram hcond
  refine ⟨⟨fun φ hφ φ' hφ' => shellSum_add hϖ hram hcond hφ hφ' z, fun c φ _ => ?_,
    fun g₁ g₂ φ hφ => shellSum_eqv hϖ hν hram hcond g₁ g₂ hφ z⟩, exists_ne_zero hϖ hcond z⟩
  exact shellSum_smul _ ϖ ν z c φ
end Main
end GlobalTheory.ShellSumEqv
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
set_option maxHeartbeats 1000000
theorem solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (ϖ : kˣ) (n e : ℕ) (ν : kˣ →* ℂˣ) (z : ℂ), IsUnif ϖ → IsSmU ν → ¬ IsUnram ν → CondLE ϖ e ν →
    IsEqv ν z (shellSum (haarVol (KO k (Fin n))) ϖ ν z) ∧
    ∃ φ ∈ SB (Matrix (Fin n) (Fin n) k), shellSum (haarVol (KO k (Fin n))) ϖ ν z φ ≠ 0 := by
  first | exact @GlobalTheory.ShellSumEqv.shellSum_isEqv_and_ne_zero | exact GlobalTheory.ShellSumEqv.shellSum_isEqv_and_ne_zero | (intros; apply GlobalTheory.ShellSumEqv.shellSum_isEqv_and_ne_zero <;> assumption)
