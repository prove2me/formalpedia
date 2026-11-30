-- Prove2me | solution 1 for RSGPaper.cor_5_4_chart_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T06:44:42.792102+00:00
-- url     : https://prove2.me/submissions/48b4fede-2d80-42e7-ab0e-022dcf866dd9

import Theorems.hex_b4.hex_25.Thm_RSGPaper_thm_5_3_chart_recognition
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.Analysis.SpecialFunctions.Log.Base

section

set_option autoImplicit false

namespace RSGPaper.ChartTime

open RSGRecognition

theorem chart_card {n : ℕ} (ch : BinaryChart (Fin n)) : n = 2 ^ (ch.d + ch.r) := by
  have card := Fintype.card_congr ch.coord
  simpa [Fintype.card_prod, Fintype.card_fun, pow_add] using card

theorem chart_log {n : ℕ} (ch : BinaryChart (Fin n)) : Real.logb 2 n = (ch.d + ch.r : ℕ) := by
  have ncast : (n : ℝ) = (2 : ℝ) ^ (ch.d + ch.r) := by
    exact_mod_cast chart_card ch
  rw [ncast, ← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]

theorem monotone {β : Type} {out : β → Word} {M : Turing.TM2ComputableAux Bool Bool}
    {f : Word → β} {w : Word} {T U : ℝ} (h : RunsWithin out M f w T) (le : T ≤ U) :
    RunsWithin out M f w U := by
  obtain ⟨m, bound, finish⟩ := h
  exact ⟨m, bound.trans le, finish⟩

private theorem bound_natural {n : ℕ} (ch : BinaryChart (Fin n)) (enough : 2 ≤ n) (C : ℕ) :
    2 ^ (C * ((ch.d + 1) ^ 2 * ch.r ^ 2)) * (n + 1) ^ C ≤ 2 ^ ((6 * C) * (ch.d + ch.r) ^ 4) := by
  let L := ch.d + ch.r
  have positive : 1 ≤ L := by
    by_contra! h
    have hz : L = 0 := Nat.eq_zero_of_le_zero (by omega)
    rw [chart_card ch, show ch.d + ch.r = L from rfl, hz] at enough
    simp at enough
  have d : ch.d + 1 ≤ 2 * L := by dsimp [L] at positive ⊢; omega
  have r : ch.r ≤ L := Nat.le_add_left _ _
  have dimensional : (ch.d + 1) ^ 2 * ch.r ^ 2 ≤ 4 * L ^ 4 := by
    calc
      _ ≤ (2 * L) ^ 2 * L ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left d 2) (Nat.pow_le_pow_left r 2)
      _ = _ := by ring
  have input : n + 1 ≤ 2 ^ (2 * L) := by
    rw [chart_card ch, show ch.d + ch.r = L from rfl]
    calc
      _ ≤ 2 ^ L + 2 ^ L := Nat.add_le_add_left (Nat.two_pow_pos L) _
      _ = 2 ^ (L + 1) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have l4 : L ≤ L ^ 4 := by
    calc L = L ^ 1 := (pow_one _).symm
      _ ≤ L ^ 4 := Nat.pow_le_pow_right positive (by decide)
  calc
    _ ≤ 2 ^ (C * (4 * L ^ 4)) * (2 ^ (2 * L)) ^ C :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ dimensional))
        (Nat.pow_le_pow_left input _)
    _ = 2 ^ (C * (4 * L ^ 4) + 2 * L * C) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      calc
        _ ≤ C * (4 * L ^ 4) + 2 * L ^ 4 * C := Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ l4)) _
        _ = _ := by ring

theorem chart_bound {n : ℕ} (ch : BinaryChart (Fin n)) (enough : 2 ≤ n) (C : ℕ) :
    (2 : ℝ) ^ (C * ((ch.d + 1) ^ 2 * ch.r ^ 2)) * ((n : ℝ) + 1) ^ C ≤
      (2 : ℝ) ^ (((6 * C : ℕ) : ℝ) * (Real.logb 2 n) ^ 4) := by
  rw [chart_log ch, ← Nat.cast_pow, ← Nat.cast_mul, Real.rpow_natCast]
  exact_mod_cast bound_natural ch enough C

theorem unrestrict {V : Type} (G : SimpleGraph V) (ch : BinaryChart V)
    (all : ∀ g ∈ GraphAut G, InChart ch g) :
    (∃ σ : IdxType G IndexKind.full → GraphAut G, IsSystem G IndexKind.full σ ∧ ∀ a, InChart ch (σ a).val)
      ↔ IsRSG G := by
  constructor
  · rintro ⟨σ, valid, _⟩
    exact ⟨σ, valid⟩
  · rintro ⟨σ, valid⟩
    exact ⟨σ, valid, fun a => all _ (σ a).property⟩

theorem upper_from_recognition
    (chart : ∃ (C : ℕ) (M : Turing.TM2ComputableAux Bool Bool) (dec : Word → Bool),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)),
        G.Connected → 2 ≤ n →
          (dec (chartInstanceWord G adj ch) = true ↔
            ∃ σ : IdxType G IndexKind.full → GraphAut G, IsSystem G IndexKind.full σ ∧ ∀ a, InChart ch (σ a).val) ∧
          RunsWithin Computability.encodeBool M dec (chartInstanceWord G adj ch)
            ((2 : ℝ) ^ (C * ((ch.d + 1) ^ 2 * ch.r ^ 2)) * ((n : ℝ) + 1) ^ C)) :
    ∃ (C : ℕ) (M : Turing.TM2ComputableAux Bool Bool) (dec : Word → Bool),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)),
        G.Connected → 2 ≤ n → (∀ g ∈ GraphAut G, InChart ch g) →
          (dec (chartInstanceWord G adj ch) = true ↔ IsRSG G) ∧
          RunsWithin Computability.encodeBool M dec (chartInstanceWord G adj ch)
            ((2 : ℝ) ^ ((C : ℝ) * Real.logb 2 n ^ 4)) := by
  obtain ⟨C, M, dec, spec⟩ := chart
  refine ⟨6 * C, M, dec, ?_⟩
  intro n G adj ch connected enough containment
  obtain ⟨recognizes, within⟩ := spec n G adj ch connected enough
  exact ⟨recognizes.trans (unrestrict G ch containment), monotone within (chart_bound ch enough C)⟩

end RSGPaper.ChartTime

end

open RSGRecognition RSGPaper in
theorem solution :
    ∃ (C : ℕ) (M : Turing.TM2ComputableAux Bool Bool) (dec : Word → Bool),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)),
        G.Connected → 2 ≤ n → (∀ g ∈ GraphAut G, InChart ch g) →
          (dec (chartInstanceWord G adj ch) = true ↔ IsRSG G) ∧
          RunsWithin Computability.encodeBool M dec (chartInstanceWord G adj ch)
            ((2 : ℝ) ^ ((C : ℝ) * Real.logb 2 n ^ 4)) := by
  exact ChartTime.upper_from_recognition (thm_5_3_chart_recognition IndexKind.full (by decide))
