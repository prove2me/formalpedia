-- Prove2me | solution 1 for GMFGLearn.theorem_1_ne_iff_fixed
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:12:52.552175+00:00
-- url     : https://prove2.me/submissions/920dbee8-af0f-478c-9b2d-a750f9274387

import Definitions.hex_b8.hex_39.Def_GMFGLearn_GMFG

open MeasureTheory ProbabilityTheory GMFGLearn
set_option autoImplicit false

private theorem stateMarginal_jointLaw {S A : Type*}
    [MeasurableSpace S] [MeasurableSpace A]
    (μ : ProbabilityMeasure S) (π : Policy S A) :
    stateMarginal (jointLaw μ π) = μ := by
  apply Subtype.ext
  change Measure.map Prod.fst ((Kernel.id ×ₖ π.kernel) ∘ₘ (μ : Measure S)) = (μ : Measure S)
  rw [← Measure.compProd_eq_comp_prod]
  exact Measure.fst_compProd (μ : Measure S) π.kernel

theorem solution {S A : Type*}
    [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S] [Nonempty S]
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    (M : GMFG S A) (Γ₁ : ProbabilityMeasure (S × A) → Policy S A)
    (hΓ₁ : IsOptimalSelection M Γ₁) (π : Policy S A) (L : ProbabilityMeasure (S × A)) :
    (IsStationaryNE M π L ∧ π = Γ₁ L) ↔
      (L = M.Gamma2 (Γ₁ L) L ∧ π = Γ₁ L) := by
  constructor
  · rintro ⟨hne, hπ⟩
    refine ⟨?_, hπ⟩
    rw [← hπ]
    exact (hne.2 1).symm
  · rintro ⟨hfix, hπ⟩
    subst π
    have hs1 : M.stateLaw (Γ₁ L) L (stateMarginal L) 1 = stateMarginal L := by
      have hm := congrArg stateMarginal hfix
      simpa only [GMFG.Gamma2, stateMarginal_jointLaw] using hm.symm
    have hs : ∀ t, M.stateLaw (Γ₁ L) L (stateMarginal L) t = stateMarginal L := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
          simpa only [GMFG.stateLaw, ih] using hs1
    have hj : jointLaw (stateMarginal L) (Γ₁ L) = L := by
      simpa only [GMFG.Gamma2, hs1] using hfix.symm
    refine ⟨⟨hΓ₁ L, ?_⟩, rfl⟩
    intro t
    simpa only [hs t] using hj
