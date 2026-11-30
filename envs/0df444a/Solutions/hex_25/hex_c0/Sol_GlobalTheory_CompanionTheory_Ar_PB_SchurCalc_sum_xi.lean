-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.SchurCalc.sum_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:01:00.268171+00:00
-- url     : https://prove2.me/submissions/1a9ea2bf-af4f-42f1-849d-e1cef128baf6

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_f9.hex_45.Def_ReciprocityTheory_SemistableReduction_SemiContractA
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJEqSubmatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
theorem _root_.solution (T : Fin N → ℝ) (a b : Fin N) (hb : (b : ℕ) = a + 1) (T0 : ℝ)
    (h0 : ∀ i : Fin N, (i : ℕ) + 1 = a → T i = T0) (hz : (a : ℕ) = 0 → T0 = 0) :
    ∑ i : Fin N, (xiCoef () a ((), i) : ℝ) * T i = T0 + T b - 2 * T a := by
  have e : ∀ i : Fin N, (xiCoef () a ((), i) : ℝ) * T i =
      (if (i : ℕ) + 1 = a then T0 else 0) + (if i = b then T b else 0) - (if i = a then 2 * T a else 0) := by
    intro i
    have e1 : ((i : ℕ) = a + 1) ↔ i = b := by rw [Fin.ext_iff, hb]
    have hcoef : (xiCoef () a ((), i) : ℝ) =
        (if (i : ℕ) + 1 = a then 1 else 0) + (if i = b then 1 else 0) - (if i = a then 2 else 0) := by
      simp only [xiCoef, if_true, e1]
      push_cast
      rfl
    rw [hcoef]
    by_cases c1 : (i : ℕ) + 1 = a
    · have n2 : i ≠ b := fun e => by
        have := congrArg Fin.val e
        omega
      have n3 : i ≠ a := fun e => by
        have := congrArg Fin.val e
        omega
      simp [c1, n2, n3, h0 i c1]
    · by_cases c2 : i = b
      · have n3 : i ≠ a := fun e => by
          have := congrArg Fin.val e
          have := congrArg Fin.val c2
          omega
        simp only [if_neg c1, if_pos c2, if_neg n3]
        rw [c2]
        ring
      · by_cases c3 : i = a
        · simp only [if_neg c1, if_neg c2, if_pos c3]
          rw [c3]
          ring
        · simp only [if_neg c1, if_neg c2, if_neg c3]
          ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 2
  by_cases ha : (a : ℕ) = 0
  · rw [hz ha]
    simp
  · rw [Finset.sum_eq_single (⟨(a : ℕ) - 1, by have := a.2; omega⟩ : Fin N)]
    · rw [if_pos (by simp; omega)]
    · intro i _ hi
      rw [if_neg]
      intro h
      exact hi (Fin.ext (by simp; omega))
    · simp
end GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
