-- Prove2me | solution 1 for ChoiceCDLP.Asymptotic.cdlpValue_scaled
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:26:20.053+00:00
-- url     : https://prove2.me/submissions/de7615aa-dd7f-4de4-a539-b6d933ad5b95

import Definitions.hex_e1.hex_f4.Def_ChoiceCDLP_Asymptotic_ChoiceNetwork
import Definitions.hex_a2.hex_b7.Def_ChoiceCDLP_Asymptotic_cdlpValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Basic
set_option autoImplicit false
noncomputable section
namespace Round2CDLPScaling
open ChoiceCDLP.Asymptotic

private lemma zero_feasible {m n : ℕ} (N : ChoiceNetwork m n) (c : Fin m → ℕ) (T : ℕ) :
    cdlpFeasible N c T (fun _ => 0) := by
  simp [cdlpFeasible]

private lemma image_nonempty {m n : ℕ} (N : ChoiceNetwork m n) (c : Fin m → ℕ) (T : ℕ) :
    (cdlpObjective N '' {t | cdlpFeasible N c T t}).Nonempty := by
  exact ⟨_, ⟨_, zero_feasible N c T, rfl⟩⟩

private lemma coordinate_le {m n : ℕ} (N : ChoiceNetwork m n) (c : Fin m → ℕ) (T : ℕ)
    (t : Finset (Fin n) → ℝ) (ht : cdlpFeasible N c T t) (S : Finset (Fin n)) :
    t S ≤ (T : ℝ) := by
  have h : t S ≤ ∑ B, t B := Finset.single_le_sum (fun B _ => ht.1 B) (Finset.mem_univ S)
  exact h.trans ht.2.2

private lemma image_bdd {m n : ℕ} (N : ChoiceNetwork m n) (c : Fin m → ℕ) (T : ℕ) :
    BddAbove (cdlpObjective N '' {t | cdlpFeasible N c T t}) := by
  refine ⟨∑ S : Finset (Fin n), |N.lam * N.R S| * (T : ℝ), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  apply Finset.sum_le_sum
  intro S _
  calc
    N.lam * N.R S * t S ≤ |N.lam * N.R S| * t S :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (ht.1 S)
    _ ≤ |N.lam * N.R S| * (T : ℝ) :=
      mul_le_mul_of_nonneg_left (coordinate_le N c T t ht S) (abs_nonneg _)

private lemma feasible_mul {m n : ℕ} (N : ChoiceNetwork m n) (c : Fin m → ℕ) (T θ : ℕ)
    (t : Finset (Fin n) → ℝ) (ht : cdlpFeasible N c T t) :
    cdlpFeasible N (θ • c) (θ * T) (fun S => (θ : ℝ) * t S) := by
  refine ⟨fun S => mul_nonneg (Nat.cast_nonneg θ) (ht.1 S), ?_, ?_⟩
  · intro i
    calc
      (∑ S : Finset (Fin n), N.lam * N.Q S i * ((θ : ℝ) * t S)) =
          (θ : ℝ) * (∑ S : Finset (Fin n), N.lam * N.Q S i * t S) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun S _ => by ring)
      _ ≤ (θ : ℝ) * (c i : ℝ) := mul_le_mul_of_nonneg_left (ht.2.1 i) (Nat.cast_nonneg θ)
      _ = ((θ • c) i : ℝ) := by simp [nsmul_eq_mul]
  · calc
      (∑ S : Finset (Fin n), (θ : ℝ) * t S) = (θ : ℝ) * ∑ S : Finset (Fin n), t S :=
        (Finset.mul_sum ..).symm
      _ ≤ (θ : ℝ) * (T : ℝ) := mul_le_mul_of_nonneg_left ht.2.2 (Nat.cast_nonneg θ)
      _ = ((θ * T : ℕ) : ℝ) := (Nat.cast_mul θ T).symm

private lemma feasible_div {m n : ℕ} (N : ChoiceNetwork m n) (c : Fin m → ℕ) (T θ : ℕ)
    (hθ : 0 < (θ : ℝ)) (t : Finset (Fin n) → ℝ)
    (ht : cdlpFeasible N (θ • c) (θ * T) t) :
    cdlpFeasible N c T (fun S => t S / (θ : ℝ)) := by
  refine ⟨fun S => div_nonneg (ht.1 S) hθ.le, ?_, ?_⟩
  · intro i
    calc
      (∑ S : Finset (Fin n), N.lam * N.Q S i * (t S / (θ : ℝ))) =
          (∑ S : Finset (Fin n), N.lam * N.Q S i * t S) / (θ : ℝ) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun S _ => by ring)
      _ ≤ (c i : ℝ) := (div_le_iff₀ hθ).mpr (by simpa [nsmul_eq_mul, mul_comm] using ht.2.1 i)
  · rw [← Finset.sum_div]
    apply (div_le_iff₀ hθ).mpr
    simpa [Nat.cast_mul, mul_comm] using ht.2.2

private lemma objective_mul {m n : ℕ} (N : ChoiceNetwork m n) (a : ℝ)
    (t : Finset (Fin n) → ℝ) :
    cdlpObjective N (fun S => a * t S) = a * cdlpObjective N t := by
  unfold cdlpObjective
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun S _ => by ring)

private lemma objective_div {m n : ℕ} (N : ChoiceNetwork m n) (a : ℝ)
    (t : Finset (Fin n) → ℝ) :
    cdlpObjective N (fun S => t S / a) = cdlpObjective N t / a := by
  unfold cdlpObjective
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun S _ => by ring)

private lemma value_zero_horizon {m n : ℕ} (N : ChoiceNetwork m n) (c : Fin m → ℕ) :
    cdlpValue N c 0 = 0 := by
  have hG : IsGreatest (cdlpObjective N '' {t | cdlpFeasible N c 0 t}) 0 := by
    constructor
    · exact ⟨_, zero_feasible N c 0, by simp [cdlpObjective]⟩
    · rintro _ ⟨t, ht, rfl⟩
      have ht0 : t = fun _ => 0 := by
        funext S
        exact le_antisymm (by simpa using coordinate_le N c 0 t ht S) (ht.1 S)
      simp [ht0, cdlpObjective]
  exact hG.csSup_eq

end Round2CDLPScaling

open Round2CDLPScaling
open ChoiceCDLP.Asymptotic in
theorem solution {m n : ℕ} (N : ChoiceNetwork m n) (c : Fin m → ℕ) (T θ : ℕ) :
    cdlpValue N (θ • c) (θ * T) = (θ : ℝ) * cdlpValue N c T := by
  by_cases hθ0 : θ = 0
  · subst θ
    simp only [zero_smul, zero_mul, Nat.cast_zero]
    exact value_zero_horizon N 0
  have hθ : 0 < (θ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hθ0)
  apply le_antisymm
  · apply csSup_le (image_nonempty N (θ • c) (θ * T))
    rintro _ ⟨t, ht, rfl⟩
    have hsmall : cdlpObjective N (fun S => t S / (θ : ℝ)) ≤ cdlpValue N c T :=
      le_csSup (image_bdd N c T) ⟨_, feasible_div N c T θ hθ t ht, rfl⟩
    rw [objective_div] at hsmall
    simpa only [mul_comm] using (div_le_iff₀ hθ).mp hsmall
  · have hsmall : cdlpValue N c T ≤ cdlpValue N (θ • c) (θ * T) / (θ : ℝ) := by
      apply csSup_le (image_nonempty N c T)
      rintro _ ⟨t, ht, rfl⟩
      have hlarge : cdlpObjective N (fun S => (θ : ℝ) * t S) ≤
          cdlpValue N (θ • c) (θ * T) :=
        le_csSup (image_bdd N (θ • c) (θ * T)) ⟨_, feasible_mul N c T θ t ht, rfl⟩
      apply (le_div_iff₀ hθ).mpr
      rw [objective_mul] at hlarge
      simpa only [mul_comm] using hlarge
    simpa only [mul_comm] using (le_div_iff₀ hθ).mp hsmall

