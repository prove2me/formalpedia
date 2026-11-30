-- Prove2me | solution 1 for LearnThenTest.fixed_sequence_fwer_first_null
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T16:37:17.688321+00:00
-- url     : https://prove2.me/submissions/5de149f3-fda8-42e7-bf2b-610b77037963

import Mathlib
import Definitions.hex_5a.hex_15.Def_LearnThenTest_Basic

open MeasureTheory ProbabilityTheory Filter

namespace LearnThenTest

theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} (δ : ℝ) (hδ : 0 < δ ∧ δ < 1) (p : Fin N → Ω → ℝ)
    (hp : ∀ j, Measurable (p j)) (j0 : Fin N) (J0 : Finset (Fin N)) (jstar : Fin N)
    (hjstar : jstar ∈ J0) (hj0 : j0 ≤ jstar) (hfirst : ∀ k ∈ J0, j0 ≤ k → jstar ≤ k) :
    fwer P (fixedSeq N δ {j0}) p J0 = P {ω | jstar ∈ fixedSeq N δ {j0} (fun i => p i ω)} ∧
    fwer P (fixedSeq N δ {j0}) p J0 ≤ P {ω | p jstar ω ≤ δ} ∧
    (jstar = j0 → fwer P (fixedSeq N δ {j0}) p J0 = P {ω | p jstar ω ≤ δ}) := by
  classical
  have mem (ω : Ω) (j : Fin N) :
      j ∈ fixedSeq N δ {j0} (fun i => p i ω) ↔
        j0 ≤ j ∧ ∀ k, j0 ≤ k → k ≤ j → p k ω ≤ δ := by
    simp [fixedSeq, fixedSeqChain]
  have eqevent : {ω | ∃ j ∈ fixedSeq N δ {j0} (fun i => p i ω), j ∈ J0} =
      {ω | jstar ∈ fixedSeq N δ {j0} (fun i => p i ω)} := by
    ext ω
    constructor
    · rintro ⟨j, hj, hnull⟩
      obtain ⟨hstart, hpass⟩ := (mem ω j).mp hj
      exact (mem ω jstar).mpr ⟨hj0, fun k hk hk' =>
        hpass k hk (hk'.trans (hfirst j hnull hstart))⟩
    · exact fun h => ⟨jstar, h, hjstar⟩
  unfold fwer
  rw [eqevent]
  refine ⟨rfl, measure_mono (fun ω h => ((mem ω jstar).mp h).2 _ hj0 le_rfl), ?_⟩
  intro heq
  subst jstar
  apply congrArg P
  ext ω
  change (j0 ∈ fixedSeq N δ {j0} (fun i => p i ω)) ↔ p j0 ω ≤ δ
  rw [mem]
  constructor
  · intro h
    exact h.2 j0 le_rfl le_rfl
  · intro h
    refine ⟨le_rfl, fun k hk hk' => ?_⟩
    simpa [le_antisymm hk' hk] using h

end LearnThenTest
