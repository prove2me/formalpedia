-- Prove2me | solution 1 for MinimaxATE.Learnability.lemma_1_9
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:33:12.143255+00:00
-- url     : https://prove2.me/submissions/bbe59641-758f-4817-b9cc-27e58303d3bb

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Definitions.hex_ac.hex_3b.Def_MinimaxATE_Learnability_FatDims
open MinimaxATE.Learnability BartlettNN.Margin
theorem solution : ¬ (∃ CA : ℝ, 1 ≤ CA ∧
    ∀ (c : ℝ), 0 < c → c < 1 / 2 →
    ∀ (κ γ : ℝ), 0 < κ → κ ≤ 1 / 2 - c → 0 < γ → γ ≤ 1 / 2 →
    ∀ (εP εM : ℝ), 0 < εP → 0 < εM →
    ∀ (X : Type) (P M : Set (X → ℝ)),
      (∀ p ∈ P, ∀ x, p x ∈ Set.Icc c (1 - c)) → (∀ m ∈ M, ∀ x, m x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (N : ℕ) (x : Fin N → X), Function.Injective x → MutShatters P M κ γ x →
      ∃ I : Finset (Fin N),
        ApproxSymShatters P M κ γ εP εM (fun i : I => x i) ∧
        (⌈(N : ℝ) / (CA * Real.log ((1 - c) / (εP * εM)) ^ 2)⌉ : ℝ) ≤ I.card) := by
  rintro ⟨CA, hCA, h⟩
  have hCApos : 0 < CA := by linarith
  have hCAplus : 0 < CA + 1 := by linarith
  let δ : ℝ := 1 / (CA + 1)
  let ε : ℝ := (3 / 4) / Real.exp δ
  have hε : 0 < ε := div_pos (by norm_num) (Real.exp_pos δ)
  have hδ : 0 < δ := one_div_pos.mpr hCAplus
  have hlog : Real.log ((1 - (1 / 4 : ℝ)) / (1 * ε)) = δ := by
    have hr : (1 - (1 / 4 : ℝ)) / (1 * ε) = Real.exp δ := by
      dsimp [ε]
      field_simp
      <;> ring
    rw [hr, Real.log_exp]
  let P : Set (ULift.{0} (Fin 1) → ℝ) := {p | ∀ z, p z ∈ Set.Icc (1 / 4 : ℝ) (1 - 1 / 4)}
  let M : Set (ULift.{0} (Fin 1) → ℝ) := {m | ∀ z, m z ∈ Set.Icc (0 : ℝ) 1}
  have hP : ∀ p ∈ P, ∀ z, p z ∈ Set.Icc (1 / 4 : ℝ) (1 - 1 / 4) := by
    intro p hp
    exact hp
  have hM : ∀ m ∈ M, ∀ z, m z ∈ Set.Icc (0 : ℝ) 1 := by
    intro m hm
    exact hm
  have hs : MutShatters P M (1 / 4) (1 / 2) (fun i : Fin 1 => (ULift.up i : ULift.{0} (Fin 1))) := by
    refine ⟨fun _ => 1 / 2, fun _ => 1 / 2, ?_⟩
    intro b
    refine ⟨(fun z => if b z.down then 3 / 4 else 1 / 4), ?_,
      (fun z => if b z.down then 1 else 0), ?_, ?_⟩
    · intro z
      cases hbi : b z.down <;> norm_num [hbi]
    · intro z
      cases hbi : b z.down <;> norm_num [hbi]
    · intro i
      cases hbi : b i <;> norm_num [pm, hbi]
  rcases h (1 / 4) (by norm_num) (by norm_num) (1 / 4) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      1 ε (by norm_num) hε (ULift.{0} (Fin 1)) P M hP hM 1
      (fun i => ULift.up i) (fun a b e => congrArg ULift.down e) hs with ⟨I, _, hbound⟩
  have hcardNat : I.card ≤ 1 := by simpa using Finset.card_le_univ I
  have hcard : (I.card : ℝ) ≤ 1 := by exact_mod_cast hcardNat
  have hdenpos : 0 < CA * δ ^ 2 := mul_pos hCApos (sq_pos_of_pos hδ)
  have hdenlt : CA * δ ^ 2 < 1 := by
    dsimp [δ]
    rw [one_div_pow, mul_one_div]
    apply (div_lt_one (sq_pos_of_pos hCAplus)).2
    nlinarith
  have hbig : (1 : ℝ) < 1 / (CA * δ ^ 2) := by
    apply (lt_div_iff₀ hdenpos).2
    simpa using hdenlt
  have hceil : 1 / (CA * δ ^ 2) ≤ (⌈1 / (CA * δ ^ 2)⌉ : ℝ) := Int.le_ceil _
  have hbound' : (⌈1 / (CA * δ ^ 2)⌉ : ℝ) ≤ I.card := by
    simpa only [Nat.cast_one, hlog] using hbound
  linarith
