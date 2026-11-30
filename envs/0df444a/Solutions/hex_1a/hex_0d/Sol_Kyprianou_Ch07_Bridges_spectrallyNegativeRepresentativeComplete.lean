-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.spectrallyNegativeRepresentativeComplete
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:10:09.30321+00:00
-- url     : https://prove2.me/submissions/4e90d9f7-fd2a-4837-a3b9-334c2ef8a107

import Theorems.hex_d9.hex_d7.Thm_Kyprianou_Ch06_Bridges_spectrallyNegativeSourceToAvram
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hT : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hNeg : Pi (Ioi 0) = 0) :
    ∃ F : Filtration NNReal (inferInstance : MeasurableSpace Omega),
      ∃ L : AvramDividend.Classical.SpectrallyNegativeLevy P F,
        (∀ᵐ w ∂P, ∀ t, L.X t w = X t w) ∧
        L.c = b ∧ L.σ ^ 2 = (sigma2 : Real) ∧ L.ν = Pi ∧
        (∀ a : Real, (∀ᵐ w ∂P, Monotone (fun t : NNReal => a * L.X t w)) ↔
          (∀ᵐ w ∂P, Monotone (fun t : NNReal => a * X t w))) := by
  have hu : Ici (0 : Real) = {0} ∪ Ioi 0 := by
    ext x
    simp only [mem_Ici, mem_union, mem_singleton_iff, mem_Ioi]
    constructor
    · intro hx
      rcases lt_or_eq_of_le hx with h | h
      · exact Or.inr h
      · exact Or.inl h.symm
    · rintro (rfl | h)
      · exact le_rfl
      · exact h.le
  have hz : Pi (Ici 0) = 0 := by
    rw [hu]
    have hle : Pi ({0} ∪ Ioi 0) ≤ Pi {0} + Pi (Ioi 0) :=
      measure_union_le _ _
    rw [hT.1, hNeg, add_zero] at hle
    exact le_antisymm hle bot_le
  obtain ⟨F, L, hEq, hb, hv, hn⟩ :=
    Kyprianou.Ch06.Bridges.spectrallyNegativeSourceToAvram P X b sigma2 Pi hX hT hz
  refine ⟨F, L, hEq, hb, hv, hn, ?_⟩
  intro a
  constructor
  · intro h
    filter_upwards [hEq, h] with w hw hmon
    intro s t hst
    simpa only [hw] using hmon hst
  · intro h
    filter_upwards [hEq, h] with w hw hmon
    intro s t hst
    simpa only [hw] using hmon hst
