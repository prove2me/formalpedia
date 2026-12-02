-- Prove2me | solution 2 for Kyprianou.Ch01.reverseLampertiNonexplosiveHasBranchingProperty
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T10:49:20.03479+00:00
-- url     : https://prove2.me/submissions/9decfc6e-492f-488f-8ea4-c8f0d191fddb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4a.hex_16.Def_Kyprianou_Ch01_BranchingClocks
import Definitions.hex_f3.hex_36.Def_Kyprianou_Ch01_LampertiInverse
import Definitions.hex_c8.hex_3e.Def_Kyprianou_Ch01_BranchingGenerator
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
import Theorems.hex_c0.hex_80.Thm_Kyprianou_Ch01_reverseLampertiIndependentAncestorPositiveTimeLaw
import Theorems.hex_5b.hex_1c.Thm_Kyprianou_Ch01_reverseLampertiProductAncestorConvolutionPMF
import Theorems.hex_66.hex_00.Thm_Kyprianou_Ch01_reverseLampertiNonexplosiveInitialAtoms
import Theorems.hex_b2.hex_75.Thm_Kyprianou_Ch01_purePMFConvolution

open MeasureTheory ProbabilityTheory Kyprianou.Ch01 Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (rate : ℝ≥0) (hrate : 0 < rate)
    (offspring : PMF ℕ) (hNoZeroJumps : offspring 1 = 0)
    (arrival marks : ℕ → Ω → ℝ)
    (jumpLaw : Measure ℝ) [IsProbabilityMeasure jumpLaw]
    (hdriver : IsCompoundPoissonDriver arrival marks rate jumpLaw Q)
    (hSupport : jumpLaw
      {x : ℝ | ∃ k : ℕ, x = (k : ℝ) - 1} = 1)
    (hJumpMass : ∀ k : ℕ,
      jumpLaw ({((k : ℝ) - 1)} : Set ℝ) = offspring k)
    (hNoExplosion : ∀ y : ℕ, ∀ᵐ ω ∂Q,
      ∀ t : ℝ≥0, ∃ s : ℝ≥0,
        (t : ℝ≥0∞) <
          reciprocalOccupation (integerCompoundPoisson y arrival marks) s ω)
    (K : PopulationLaws)
    (hRealisation : ∀ (y : ℕ) (t : ℝ≥0) (k : ℕ),
      K y t k =
        Q {ω | (compoundPoissonToBranching
          (integerCompoundPoisson y arrival marks) t ω).toNat = k}) :
    HasBranchingProperty K := by
  intro a b t
  ext k
  by_cases ht : t = 0
  · subst ht
    have hInit : ∀ y, K y 0 = PMF.pure y := by
      intro y
      ext m
      rw [hRealisation]
      exact Kyprianou.Ch01.reverseLampertiNonexplosiveInitialAtoms
        Q rate hrate offspring hNoZeroJumps arrival marks jumpLaw
        hdriver hSupport hJumpMass hNoExplosion y m
    rw [hInit (a + b), hInit a, hInit b]
    exact Kyprianou.Ch01.purePMFConvolution a b k
  · have htpos : 0 < t := by
      exact pos_of_ne_zero ht
    rw [hRealisation]
    have hIndep :=
      Kyprianou.Ch01.reverseLampertiIndependentAncestorPositiveTimeLaw
        Q rate hrate offspring hNoZeroJumps arrival marks jumpLaw
        hdriver hSupport hJumpMass hNoExplosion K hRealisation a b t htpos k
    rw [hIndep]
    exact Kyprianou.Ch01.reverseLampertiProductAncestorConvolutionPMF
      Q rate hrate offspring hNoZeroJumps arrival marks jumpLaw
      hdriver hSupport hJumpMass hNoExplosion K hRealisation a b t k
