-- Prove2me | Definitions.hex_c6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAddValuationIntegerRingNormalizedIff
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAddValuationIntegerRingNormalizedIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:28:20.71141+00:00
-- url     : https://prove2.me/theorems/c6800d9f-3cdd-41b1-ac91-cbb3f408a2b3
-- title:
--   Mem Add Valuation Integer Ring Normalized Iff
-- statement:
--   Definitions and structural lemmas for Mem Add Valuation Integer Ring Normalized Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemAddValuationIntegerRingNormalizedIff.lean

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity Classical
noncomputable section
namespace GlobalTheory.HerbrandBridge
variable {C : Type} [Field C]
def toAddVal (w : Valuation C ℝ≥0) (ℓ : C) (h0 : 0 < w ℓ) (h1 : w ℓ < 1) :
    AddValuation C (WithTop ℝ) :=
  AddValuation.of
    (fun x => if x = 0 then ⊤ else ((Real.log (w x : ℝ) / Real.log (w ℓ : ℝ) : ℝ) : WithTop ℝ))
    (by simp) (by simp)
    (by
      have hL : Real.log (w ℓ : ℝ) < 0 :=
        Real.log_neg (by exact_mod_cast h0) (by exact_mod_cast h1)
      have key : ∀ x z : C, z ≠ 0 → w z ≤ w x →
          Real.log (w x : ℝ) / Real.log (w ℓ : ℝ) ≤ Real.log (w z : ℝ) / Real.log (w ℓ : ℝ) := by
        intro x z hz hle
        apply div_le_div_of_nonpos_of_le hL.le
        apply Real.log_le_log
        · have := (Valuation.ne_zero_iff w).2 hz
          exact_mod_cast pos_iff_ne_zero.2 this
        · exact_mod_cast hle
      intro x y
      by_cases hxy : x + y = 0
      · simp [hxy]
      by_cases hx : x = 0
      · subst hx; simp
      by_cases hy : y = 0
      · subst hy; simp
      simp only [hx, hy, hxy, if_false]
      rcases le_max_iff.1 (w.map_add x y) with h | h
      · exact min_le_of_left_le (WithTop.coe_le_coe.2 (key x _ hxy h))
      · exact min_le_of_right_le (WithTop.coe_le_coe.2 (key y _ hxy h)))
    (by
      intro x y
      by_cases hx : x = 0
      · subst hx; simp
      by_cases hy : y = 0
      · subst hy; simp
      have hx' : (0 : ℝ) < w x := by
        have := (Valuation.ne_zero_iff w).2 hx; exact_mod_cast pos_iff_ne_zero.2 this
      have hy' : (0 : ℝ) < w y := by
        have := (Valuation.ne_zero_iff w).2 hy; exact_mod_cast pos_iff_ne_zero.2 this
      simp only [mul_eq_zero, hx, hy, or_self, if_false, map_mul, NNReal.coe_mul]
      rw [Real.log_mul hx'.ne' hy'.ne', add_div]
      rfl)
variable {S : Type} [Fintype S] [DecidableEq S]
def liftA {w : Valuation C ℝ≥0} {v : AddValuation C (WithTop ℝ)}
    (hv : ∀ x, x ∈ Int0 v ↔ x ∈ w.valuationSubring) (a : S → w.valuationSubring) : S → Int0 v :=
  fun s => ⟨a s, (hv _).2 (a s).2⟩
def evalVec {v : AddValuation C (WithTop ℝ)} (a : S → Int0 v) (N : ℕ) (x : Fin N → RS a) :
    S → Fin N → C :=
  fun s i => ((ev a s (x i) : Int0 v) : C)
def filPre {w : Valuation C ℝ≥0} {v : AddValuation C (WithTop ℝ)} (a : S → Int0 v) {N : ℕ}
    (F : Submodule w.valuationSubring (S → Fin N → C)) : Submodule (RS a) (Fin N → RS a) :=
  Submodule.span (RS a) {x | evalVec a N x ∈ F}
end GlobalTheory.HerbrandBridge
namespace GlobalTheory.HerbrandBridge
open GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference (freeLattice unif IsFiltration filSpace eigenSub eigenQuot lie quotMap addVal
  DetRel IsLatticeBasis HasVal)
variable {C : Type} [Field C] {S : Type} [Fintype S] [DecidableEq S]
end GlobalTheory.HerbrandBridge


