-- Prove2me | solution 1 for GlobalTheory.FlagFormDeg.pderiv_rootForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:03:19.002486+00:00
-- url     : https://prove2.me/submissions/40ae866f-ed8f-4e09-ba73-dd8f52085ee7

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagFormDeg
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
omit [Fintype ι]
namespace GlobalTheory.FlagFormDeg
theorem _root_.solution (e : ι × Fin N × Fin N) (x : ι × Fin N) : pderiv e (rootForm x) = C (inc e x) := by
  obtain ⟨τ, a, b⟩ := e
  obtain ⟨s, i⟩ := x
  have h1 : ∑ a' : Fin N, pderiv (τ, a, b) (if a' < i then (X (s, a', i) : FormPol ι N) else 0) =
      if a < b then (if (s, i) = (τ, b) then 1 else 0) else 0 := by
    rw [Finset.sum_eq_single a]
    · by_cases h : (s, i) = (τ, b)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        by_cases h' : a < i <;> simp [h']
      · have : (s, a, i) ≠ (τ, a, b) := fun h' => h (by simp_all)
        by_cases h' : a < i <;> simp [h', h, pderiv_X_of_ne this]
    · intro a' _ ha
      have : (s, a', i) ≠ (τ, a, b) := fun h' => ha (by simp_all)
      by_cases h' : a' < i <;> simp [h', pderiv_X_of_ne this]
    · simp
  have h2 : ∑ b' : Fin N, pderiv (τ, a, b) (if i < b' then (X (s, i, b') : FormPol ι N) else 0) =
      if a < b then (if (s, i) = (τ, a) then 1 else 0) else 0 := by
    rw [Finset.sum_eq_single b]
    · by_cases h : (s, i) = (τ, a)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        by_cases h' : i < b <;> simp [h']
      · have : (s, i, b) ≠ (τ, a, b) := fun h' => h (by simp_all)
        by_cases h' : i < b <;> simp [h', h, pderiv_X_of_ne this]
    · intro b' _ hb
      have : (s, i, b') ≠ (τ, a, b) := fun h' => hb (by simp_all)
      by_cases h' : i < b' <;> simp [h', pderiv_X_of_ne this]
    · simp
  simp only [rootForm, map_sub, map_sum, inc]
  rw [h1, h2]
  split_ifs <;> simp
end GlobalTheory.FlagFormDeg
