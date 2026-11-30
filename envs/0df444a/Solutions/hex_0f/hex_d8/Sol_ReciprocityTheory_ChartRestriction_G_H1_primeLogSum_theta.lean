-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:03:43.195797+00:00
-- url     : https://prove2.me/submissions/00be7f2e-ba06-411a-98fd-8899a767584f

import Definitions.hex_13.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ReducedBasisStatement
import Definitions.hex_25.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PrimeLogSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1
namespace ReciprocityTheory.ChartRestriction.G.H1
theorem _root_.solution (N : ℕ) :
    ∑ p ∈ (Finset.Iic N).filter Nat.Prime, Real.log p ≤ Real.log 4 * N := by
  have hA : (Finset.Iic N).filter Nat.Prime = (Finset.range (N + 1)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
  have hprod : ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, p ≤ 4 ^ N := by
    first
    | exact primorial_le_4_pow N
    | exact Nat.primorial_le_4_pow N
  have hne : ∀ p ∈ (Finset.range (N + 1)).filter Nat.Prime, ((p : ℕ) : ℝ) ≠ 0 :=
    fun p hp => Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
  have hpos : (0:ℝ) < ((∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, p : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  rw [hA]
  calc ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log p
      = Real.log (∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, ((p : ℕ) : ℝ)) :=
        by
          first
          | exact (Real.log_prod hne).symm
          | exact (Real.log_prod _ _ hne).symm
    _ = Real.log ((∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, p : ℕ) : ℝ) := by
        rw [Nat.cast_prod]
    _ ≤ Real.log ((4 ^ N : ℕ) : ℝ) := by
        first
        | exact Real.log_le_log hpos (by exact_mod_cast hprod)
        | exact Real.log_le_log_of_le hpos (by exact_mod_cast hprod)
    _ = Real.log 4 * N := by
        push_cast
        rw [Real.log_pow]
        ring
end ReciprocityTheory.ChartRestriction.G.H1
