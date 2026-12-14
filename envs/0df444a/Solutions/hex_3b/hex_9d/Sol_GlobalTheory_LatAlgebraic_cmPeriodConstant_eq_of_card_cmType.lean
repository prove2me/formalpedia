-- Prove2me | solution 1 for GlobalTheory.LatAlgebraic.cmPeriodConstant_eq_of_card_cmType
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:11:45.93215+00:00
-- url     : https://prove2.me/submissions/2109235a-228b-4f23-9097-27480fc246bc

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_db.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodConstantEqOfCardCmType
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.LatAlgebraic

theorem solution {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
    (hcard : Fintype.card I = Module.finrank ℚ (maximalRealSubfield E)) (d s : ℕ) (hs : 1 ≤ s) (κ : I → ℕ) :
    C0 E d (2 * s) κ = GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates.cWt E (2 * s) *
      (∏ i, ∏ j ∈ Finset.range (κ i), (((2 * s : ℕ) : ℝ) + j)) * (2 * Real.pi / Real.sqrt d) ^ (∑ i, κ i) := by
  have hpos : (0 : ℝ) < ((2 * s : ℕ) : ℝ) := by
    have h2 : 0 < 2 * s := by omega
    exact_mod_cast h2
  have hG : ∀ m : ℕ, Real.Gamma (((2 * s : ℕ) : ℝ) + (m : ℝ)) =
      ((2 * s - 1).factorial : ℝ) * ∏ j ∈ Finset.range m, (((2 * s : ℕ) : ℝ) + (j : ℝ)) := by
    intro m
    induction m with
    | zero =>
      have h1 : ((2 * s : ℕ) : ℝ) = ((2 * s - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        ring
      rw [Nat.cast_zero, add_zero, Finset.prod_range_zero, mul_one, h1, Real.Gamma_nat_eq_factorial]
    | succ m ih =>
      have hne : ((2 * s : ℕ) : ℝ) + (m : ℝ) ≠ 0 := by
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        exact ne_of_gt (by linarith)
      rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hne, ih, Finset.prod_range_succ]
      ring
  unfold GlobalTheory.CMVal.C0 Formalism.PairingDivisionLocalBalance.cmConst
    GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates.cWt
    Formalism.PairingDivisionLocalBalance.absK
  simp only [hG]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard]
  ring
