-- Prove2me | solution 1 for UnitalMIP.lemma_3_5
-- status  : ACCEPTED   (disprove)
-- author  : @marwahaha
-- created : 2026-12-09T18:01:07.224183+00:00
-- url     : https://prove2.me/submissions/bb556ff6-1951-4089-95d0-d1fb8c0d9e8c

import Mathlib
import Definitions.hex_28.hex_d6.Def_UnitalMIP_HasMaxMixedMarginals
import Definitions.hex_48.hex_e5.Def_UnitalMIP_rhoMax
import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open scoped Matrix ComplexOrder

/-- A POVM with no outcomes cannot exist on a nontrivial Hilbert space. -/
lemma no_povm_empty (d : Type) [Fintype d] [DecidableEq d] [Nonempty d] :
    IsEmpty (MIPRE.POVM Empty d) := by
  constructor
  intro S
  have h := S.normalized
  have h' := congrArg (fun M : selfAdjoint (Matrix d d ℂ) =>
    ((M : Matrix d d ℂ) (Classical.choice inferInstance) (Classical.choice inferInstance))) h
  simpa using h'

namespace UnitalMIP

/-- The standard four-dimensional maximally mixed state. -/
noncomputable def maxMixed4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (4 : ℂ)⁻¹ • 1

lemma maxMixed4_density : QAlgorithms.IsDensityMatrix maxMixed4 := by
  constructor
  · exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (by positivity)
  · simp [maxMixed4, Matrix.trace_smul, Matrix.trace_one]

lemma maxMixed4_marginals : HasMaxMixedMarginals maxMixed4 := by
  constructor <;> ext i j <;> by_cases h : i = j <;>
    simp [maxMixed4, traceRight, QAlgorithms.traceLeft, Matrix.one_apply, h] <;> norm_num

end UnitalMIP

namespace UnitalMIP

/-- One question on each side, no Alice answer, and one Bob answer. -/
def badGame : MIPRE.Game Unit Unit Empty Unit where
  μ _ _ := 1
  μ_nonneg _ _ := zero_le_one
  μ_sum_one := by simp
  D _ _ a _ := a.elim

def badQ : Unit → Empty → Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ :=
  fun _ a => a.elim

def badR : Unit → Unit → Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ :=
  fun _ _ => 1

lemma badQ_defect :
    ∑ x, pX badGame x * nnorm2 (∑ a, (badQ x a)ᴴ * badQ x a - 1) ^ 2 ≤ (1 : ℝ) ^ 4 := by
  simp [badGame, badQ, pX, nnorm2, ntr, Matrix.trace_one]

lemma badR_defect :
    ∑ y, pY badGame y * nnorm2 (∑ b, (badR y b)ᴴ * badR y b - 1) ^ 2 ≤ (1 : ℝ) ^ 4 := by
  simp [badGame, badR, pY, nnorm2, ntr]


end UnitalMIP

open UnitalMIP in
/-- The negation of `UnitalMIP.lemma_3_5`: the statement as stored on the platform quantifies over
arbitrary finite answer types, including the empty type, for which no POVM exists. -/
theorem solution :
    ¬ (∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
      (G : MIPRE.Game X Y A B) (n : ℕ) (hn : 1 ≤ n)
      (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      QAlgorithms.IsDensityMatrix ψ → HasMaxMixedMarginals ψ →
      ∀ (Q : X → A → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
      (R : Y → B → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
      (ν : ℝ), 0 ≤ ν → ν ≤ 1 →
      (∑ x, pX G x * nnorm2 (∑ a, (Q x a)ᴴ * Q x a - 1) ^ 2 ≤ ν ^ 4) →
      (∑ y, pY G y * nnorm2 (∑ b, (R y b)ᴴ * R y b - 1) ^ 2 ≤ ν ^ 4) →
      ∃ (SA : X → MIPRE.POVM A (Fin n → Fin 2)) (SB : Y → MIPRE.POVM B (Fin n → Fin 2)),
        |val G (tensorPow ψ n) (fun x a => (Q x a)ᴴ * Q x a) (fun y b => (R y b)ᴴ * R y b) -
            val G (tensorPow ψ n) (povmMats SA) (povmMats SB)| ≤ 15 * ν) := by
  intro h
  obtain ⟨SA, SB, _⟩ := h UnitalMIP.badGame 1 (by simp) UnitalMIP.maxMixed4 UnitalMIP.maxMixed4_density UnitalMIP.maxMixed4_marginals
    UnitalMIP.badQ UnitalMIP.badR 1 zero_le_one le_rfl UnitalMIP.badQ_defect UnitalMIP.badR_defect
  exact (no_povm_empty (Fin 1 → Fin 2)).false (SA ())
