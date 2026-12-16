-- Prove2me | Definitions.hex_0a.hex_5b.Def_CVQC_StatePreparation_d566297e38
-- name    : CVQC_StatePreparation_d566297e38
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T20:03:27.533488+00:00
-- url     : https://prove2.me/theorems/0a5bedf7-d93e-5de9-a4db-6e9a5a7724ec
-- title:
--   Dyadic source marks, compiled instruments, and prefix conditioning
-- statement:
--   - **Source Mark Dyadic.** The original marked experiment draws its Boolean mark and family index independently. The empty family denotes its always-aborting choice.
--   - **Source Defect Ticket Compiler.** The paper's family law has exactly rational weights, with the residual empty-family mass zero before rounding.
--   - **Source Instrument Composition.** A finite subnormalized instrument on arbitrary input and output registers, with its incoherent branch records retained.
--   - **Source Conditioning.** A request distribution dominated by `c` times the uniform law increases the average failure probability by at most `c`, for any ensemble of quantum inputs and linear failure functionals. This is the basis-change estimate of Section 12.
--
--   The corresponding formal source files are [Lem_QSampVerif_SourceMarkDyadic](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourceMarkDyadic.lean), [Lem_QSampVerif_SourceDefectTicketCompiler](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourceDefectTicketCompiler.lean), [Lem_QSampVerif_SourceInstrumentComposition](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourceInstrumentComposition.lean), [Lem_QSampVerif_SourceConditioning](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourceConditioning.lean), [Lem_QSampVerif_SourcePrefixRepetition](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourcePrefixRepetition.lean), [Lem_QSampVerif_SourcePrefixIndependent](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourcePrefixIndependent.lean), [Lem_QSampVerif_SourceFourierBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourceFourierBudget.lean), [Lem_QSampVerif_NativeSourceJointTicketLaw](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceJointTicketLaw.lean), [Lem_QSampVerif_SourceFreshMarks](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourceFreshMarks.lean), [Lem_QSampVerif_NativeSourceTapeAcceptanceFlag](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeAcceptanceFlag.lean), [Lem_QSampVerif_SourceMinorityDecay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourceMinorityDecay.lean), [Lem_QSampVerif_SourcePhaseCharacters](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourcePhaseCharacters.lean), [Lem_QSampVerif_SourcePhysicalCoefficientBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourcePhysicalCoefficientBudget.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourceMarkDyadic.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_86.hex_b3.Def_CVQC_QuantumCircuits_d5ded99746
import Definitions.hex_1d.hex_91.Def_CVQC_StatePreparation_6a1ecef70f
import Definitions.hex_78.hex_eb.Def_CVQC_StatePreparation_3a8efd0cdb
import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
import Definitions.hex_8e.hex_06.Def_CVQC_QuantumCircuits_f14e465ba9
import Mathlib
import Mathlib.Data.Nat.Choose.Sum
import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SourceMarkDyadic


set_option autoImplicit false

namespace QSampVerif

open FiniteDyadicRounding
open scoped BigOperators

/-- The original marked experiment draws its Boolean mark and family index
independently. The empty family denotes its always-aborting choice. -/
noncomputable def sourceMarkCoin (r : ℝ) (b : Bool) : ℝ := if b then r else 1 - r

noncomputable def sourceFamilyCoin {families : ℕ} (coeff : Fin families → ℝ) (C : ℝ) : Option (Fin families) → ℝ
  | none => 1 - ∑ i, |coeff i| / C
  | some i => |coeff i| / C

theorem sourceMarkCoin_nonneg (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∀ b, 0 ≤ sourceMarkCoin r b := by
  intro b
  cases b <;> simp [sourceMarkCoin, h0, sub_nonneg.mpr h1]

theorem sourceMarkCoin_sum (r : ℝ) : ∑ b, sourceMarkCoin r b = 1 := by
  rw [Fintype.sum_bool]
  simp [sourceMarkCoin]

theorem sourceFamilyCoin_nonneg {families : ℕ} (coeff : Fin families → ℝ) (C : ℝ)
    (hC : 0 < C) (hCoeff : ∑ i, |coeff i| ≤ C) : ∀ f, 0 ≤ sourceFamilyCoin coeff C f := by
  intro f
  cases f with
  | none =>
    rw [sourceFamilyCoin, ← Finset.sum_div]
    exact sub_nonneg.mpr ((div_le_one hC).mpr hCoeff)
  | some f =>
    exact div_nonneg (abs_nonneg _) hC.le

theorem sourceFamilyCoin_sum {families : ℕ} (coeff : Fin families → ℝ) (C : ℝ) :
    ∑ f, sourceFamilyCoin coeff C f = 1 := by
  rw [Fintype.sum_option]
  simp only [sourceFamilyCoin]
  ring

/-- The marked tape uses two independent dyadic draws per retained position. -/
noncomputable def sourceMarkLaw {families : ℕ} (coeff : Fin families → ℝ) (C r : ℝ)
    (a : Bool × Option (Fin families)) : ℝ :=
  sourceMarkCoin r a.1 * sourceFamilyCoin coeff C a.2

noncomputable def sourceMarkRounded {families : ℕ} (coeff : Fin families → ℝ) (C r : ℝ) (bits : ℕ)
    (a : Bool × Option (Fin families)) : ℝ :=
  law (2 ^ bits) (sourceMarkCoin r) false a.1 * law (2 ^ bits) (sourceFamilyCoin coeff C) none a.2

theorem sourceMarkRounded_tv_le {families : ℕ} (coeff : Fin families → ℝ) (C r : ℝ)
    (hC : 0 < C) (hCoeff : ∑ i, |coeff i| ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (bits : ℕ) :
    finiteTvDist (sourceMarkLaw coeff C r) (sourceMarkRounded coeff C r bits) ≤
      ((families + 1 : ℕ) : ℝ) / (2 ^ bits : ℕ) := by
  have hM := sourceMarkCoin_nonneg r hr₀ hr₁
  have hF := sourceFamilyCoin_nonneg coeff C hC hCoeff
  have hMS := sourceMarkCoin_sum r
  have hFS := sourceFamilyCoin_sum coeff C
  have hPow : 0 < 2 ^ bits := by positivity
  have hRounding := finiteTvDist_product_le (sourceMarkCoin r) (law (2 ^ bits) (sourceMarkCoin r) false)
    (sourceFamilyCoin coeff C) (law (2 ^ bits) (sourceFamilyCoin coeff C) none)
    (law_nonneg _ _ _) hF (law_sum _ hPow _ _ hM hMS) hFS
  have hMark := finiteTvDist_law_le _ hPow (sourceMarkCoin r) false hM hMS
  have hFamily := finiteTvDist_law_le _ hPow (sourceFamilyCoin coeff C) none hF hFS
  have hMarkCount : ((Finset.univ : Finset Bool).erase false).card = 1 := by decide
  have hFamilyCount : ((Finset.univ : Finset (Option (Fin families))).erase none).card = families := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ none), Fintype.card_option]
  change finiteTvDist (sourceMarkLaw coeff C r) (sourceMarkRounded coeff C r bits) ≤ _ at hRounding ⊢
  refine hRounding.trans ?_
  rw [hMarkCount, Nat.cast_one] at hMark
  rw [hFamilyCount] at hFamily
  calc
    _ ≤ (1 : ℝ) / (2 ^ bits : ℕ) + (families : ℝ) / (2 ^ bits : ℕ) := add_le_add hMark hFamily
    _ = _ := by rw [Nat.cast_succ]; ring

theorem sourceMarkLaw_nonneg {families : ℕ} (coeff : Fin families → ℝ) (C r : ℝ)
    (hC : 0 < C) (hCoeff : ∑ i, |coeff i| ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    ∀ z, 0 ≤ sourceMarkLaw coeff C r z :=
  fun z => mul_nonneg (sourceMarkCoin_nonneg r hr₀ hr₁ z.1) (sourceFamilyCoin_nonneg coeff C hC hCoeff z.2)

theorem sourceMarkRounded_nonneg {families : ℕ} (coeff : Fin families → ℝ) (C r : ℝ) (bits : ℕ) :
    ∀ z, 0 ≤ sourceMarkRounded coeff C r bits z :=
  fun _ => mul_nonneg (law_nonneg _ _ _ _) (law_nonneg _ _ _ _)

theorem sourceMarkLaw_sum {families : ℕ} (coeff : Fin families → ℝ) (C r : ℝ) :
    ∑ z, sourceMarkLaw coeff C r z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [sourceMarkLaw, ← Finset.mul_sum, sourceMarkCoin_sum, sourceFamilyCoin_sum, mul_one]

theorem sourceMarkRounded_sum {families : ℕ} (coeff : Fin families → ℝ) (C r : ℝ)
    (hC : 0 < C) (hCoeff : ∑ i, |coeff i| ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (bits : ℕ) :
    ∑ z, sourceMarkRounded coeff C r bits z = 1 := by
  have hPos : 0 < 2 ^ bits := by positivity
  rw [Fintype.sum_prod_type]
  simp only [sourceMarkRounded, ← Finset.mul_sum,
    law_sum _ hPos _ _ (sourceMarkCoin_nonneg r hr₀ hr₁) (sourceMarkCoin_sum r),
    law_sum _ hPos _ _ (sourceFamilyCoin_nonneg coeff C hC hCoeff) (sourceFamilyCoin_sum coeff C), mul_one]

/-- The terminal TV price of implementing the mathematical marked tape
with fair bits, including every reachable counter and raw quantum report. -/
theorem sourceMarkRuntime_tv_le {output : Type*} [Fintype output]
    (nFamilies : ℕ) (coeff : Fin nFamilies → ℝ) (C r : ℝ)
    (hC : 0 < C) (hCoeff : ∑ i, |coeff i| ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (bits K : ℕ)
    (experiment : (Fin K → Bool × Option (Fin nFamilies)) → output → ℝ)
    (hExp : ∀ x y, 0 ≤ experiment x y) (hNorm : ∀ x, ∑ y, experiment x y = 1) :
    finiteTvDist
      (applyFiniteKernel (fun x : Fin K → Bool × Option (Fin nFamilies) => ∏ j, sourceMarkLaw coeff C r (x j)) experiment)
      (applyFiniteKernel (fun x : Fin K → Bool × Option (Fin nFamilies) => ∏ j, sourceMarkRounded coeff C r bits (x j)) experiment) ≤
      ((K * (nFamilies + 1) : ℕ) : ℝ) / (2 ^ bits : ℕ) := by
  let μ := sourceMarkLaw coeff C r
  let ν := sourceMarkRounded coeff C r bits
  have hμ := sourceMarkLaw_nonneg coeff C r hC hCoeff hr₀ hr₁
  have hν := sourceMarkRounded_nonneg coeff C r bits
  have hμN := sourceMarkLaw_sum coeff C r
  have hνN := sourceMarkRounded_sum coeff C r hC hCoeff hr₀ hr₁ bits
  apply (finiteTvDist_applyFiniteKernel_le _ _ _ hExp hNorm).trans
  apply (finiteTvDist_iid_le μ ν hμ hν hμN hνN K).trans
  rw [Nat.cast_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (sourceMarkRounded_tv_le coeff C r hC hCoeff hr₀ hr₁ bits) (by positivity)

/-- Enough bits to put the marked-tape simulation below a prescribed
strictly positive unconditional statistical error. -/
noncomputable def sourceMarkPrecision (K families : ℕ) (target : ℝ) : ℕ :=
  ⌈Real.log (max 1 (((K * (families + 1) : ℕ) : ℝ) / target)) / Real.log 2⌉₊

theorem sourceMarkPrecision_sufficient (K families : ℕ) (target : ℝ) (hTarget : 0 < target) :
    ((K * (families + 1) : ℕ) : ℝ) / (2 ^ sourceMarkPrecision K families target : ℕ) ≤ target := by
  let x := max 1 (((K * (families + 1) : ℕ) : ℝ) / target)
  let bits := sourceMarkPrecision K families target
  have hx₁ : 1 ≤ x := le_max_left ..
  have hx : 0 < x := by linarith
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBits : Real.log x / Real.log 2 ≤ (bits : ℝ) := Nat.le_ceil _
  have hExp := Real.exp_le_exp.mpr ((div_le_iff₀ hLog).mp hBits)
  rw [Real.exp_log hx, mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_natCast] at hExp
  push_cast
  have hNonneg : (0 : ℝ) < 2 ^ bits := by positivity
  apply (div_le_iff₀ hNonneg).mpr
  have hs : ((K * (families + 1) : ℕ) : ℝ) / target ≤ 2 ^ bits := (le_max_right ..).trans hExp
  simpa only [Nat.cast_mul, Nat.cast_succ, mul_comm] using (div_le_iff₀ hTarget).mp hs

/-- The required seed length grows logarithmically in the inverse simulation
error and the number of draws and families. -/
theorem sourceMarkPrecision_le (K families : ℕ) (target : ℝ) :
    (sourceMarkPrecision K families target : ℝ) ≤
      Real.log (max 1 (((K * (families + 1) : ℕ) : ℝ) / target)) / Real.log 2 + 1 := by
  have hLog : 0 ≤ Real.log (max 1 (((K * (families + 1) : ℕ) : ℝ) / target)) :=
    Real.log_nonneg (le_max_left ..)
  exact (Nat.ceil_lt_add_one (div_nonneg hLog (Real.log_pos (by norm_num)).le)).le

private theorem cvqcPrivate1_iidKernel_sum {A B : Type*} [Fintype A] [Fintype B] (K : ℕ)
    (law : A → ℝ) (experiment : (Fin K → A) → B → ℝ)
    (hLaw : ∑ a, law a = 1) (hNorm : ∀ x, ∑ b, experiment x b = 1) :
    ∑ b, applyFiniteKernel (fun w : Fin K → A => ∏ j, law (w j)) experiment b = 1 := by
  unfold applyFiniteKernel
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hNorm, mul_one]
  rw [← Fintype.prod_sum]
  simp [hLaw]

/-- If an original counter event has mass at least (gamma), the rounded
source simulation preserves its probability up to (gammazeta/4).
The normalized conditional effect loses at most (zeta/2), leaving the
other half of the error allowance for the first-success fallback. -/
theorem sourceMarkRuntime_conditional_le {B : Type*} [Fintype B] {families : ℕ}
    (coeff : Fin families → ℝ) (C r : ℝ)
    (hC : 0 < C) (hCoeff : ∑ i, |coeff i| ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (K : ℕ)
    (experiment : (Fin K → Bool × Option (Fin families)) → B → ℝ)
    (hExp : ∀ x y, 0 ≤ experiment x y) (hNorm : ∀ x, ∑ y, experiment x y = 1)
    (event : B → Bool) (f : B → ℝ) (hf₀ : ∀ y, 0 ≤ f y) (hf₁ : ∀ y, f y ≤ 1)
    (γ ζ : ℝ) (hγ : 0 < γ) (hζ : 0 < ζ) (hζ₁ : ζ ≤ 1)
    (hCommon : γ ≤ eventMass
      (applyFiniteKernel (fun w : Fin K → Bool × Option (Fin families) => ∏ j, sourceMarkLaw coeff C r (w j))
        experiment) event) :
    let μ := applyFiniteKernel (fun w : Fin K → Bool × Option (Fin families) => ∏ j, sourceMarkLaw coeff C r (w j))
      experiment
    let δ := γ * ζ / 4
    let bits := sourceMarkPrecision K families δ
    let ν := applyFiniteKernel (fun w : Fin K → Bool × Option (Fin families) =>
      ∏ j, sourceMarkRounded coeff C r bits (w j)) experiment
    γ - δ ≤ eventMass ν event ∧
      |eventEffect μ event f / eventMass μ event - eventEffect ν event f / eventMass ν event| ≤ ζ / 2 := by
  let δ := γ * ζ / 4
  let bits := sourceMarkPrecision K families δ
  let P := sourceMarkLaw coeff C r
  let Q := sourceMarkRounded coeff C r bits
  let μ := applyFiniteKernel (fun w : Fin K → Bool × Option (Fin families) => ∏ j, P (w j)) experiment
  let ν := applyFiniteKernel (fun w : Fin K → Bool × Option (Fin families) => ∏ j, Q (w j)) experiment
  have hδ₀ : 0 < δ := by dsimp only [δ]; positivity
  have hδSmall : δ < γ := by
    have h := mul_le_mul_of_nonneg_left hζ₁ hγ.le
    dsimp only [δ]
    linarith
  have hTV : finiteTvDist μ ν ≤ δ :=
    (sourceMarkRuntime_tv_le families coeff C r hC hCoeff hr₀ hr₁ bits K experiment hExp hNorm).trans
      (sourceMarkPrecision_sufficient K families δ hδ₀)
  have hMassμ := cvqcPrivate1_iidKernel_sum K P experiment (sourceMarkLaw_sum coeff C r) hNorm
  have hMassν := cvqcPrivate1_iidKernel_sum K Q experiment (sourceMarkRounded_sum coeff C r hC hCoeff hr₀ hr₁ bits) hNorm
  have hNonnegν (y : B) : 0 ≤ ν y := Finset.sum_nonneg fun w _ =>
    mul_nonneg (Finset.prod_nonneg fun j _ => sourceMarkRounded_nonneg coeff C r bits (w j)) (hExp _ _)
  have hCond := conditionalEffect_error_le μ ν f event γ δ hMassμ hMassν hNonnegν hf₀ hf₁ hγ hCommon hTV hδSmall
  change γ - δ ≤ eventMass ν event ∧
    |eventEffect μ event f / eventMass μ event - eventEffect ν event f / eventMass ν event| ≤ ζ / 2
  refine ⟨hCond.1, hCond.2.trans ?_⟩
  unfold δ
  apply le_of_eq
  field_simp [hγ.ne']
  norm_num

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SourceDefectTicketCompiler


set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open FiniteDyadicRounding

/-- The paper's family law has exactly rational weights, with the residual
empty-family mass zero before rounding. -/
noncomputable def sourceDefectFamilyLaw : Option SourceDefectFamily → ℝ
  | none => 0
  | some f => |sourceDefectCoefficient f| / 63

theorem sourceDefectFamilyLaw_nonneg : ∀ f, 0 ≤ sourceDefectFamilyLaw f := by
  intro f
  cases f
  · exact le_rfl
  · exact div_nonneg (abs_nonneg _) (by norm_num)

theorem sourceDefectFamilyLaw_sum : ∑ f, sourceDefectFamilyLaw f = 1 := by
  rw [Fintype.sum_option]
  simp only [sourceDefectFamilyLaw, ← Finset.sum_div, sourceDefectCoefficient_sum_abs, zero_add]
  norm_num

/-- The compiled family sampler can use only integer division by 63 and 126.
The empty-family outcome receives the leftover whole tickets. -/
def sourceDefectFamilyTicketCount (m : ℕ) : Option SourceDefectFamily → ℕ
  | none => m - ∑ f : SourceDefectFamily, m / (if f.1.1.isSome then 126 else 63)
  | some f => m / (if f.1.1.isSome then 126 else 63)

private theorem cvqcPrivate2_sourceDefectFamily_floor (m : ℕ) (f : SourceDefectFamily) :
    ⌊(m : ℝ) * sourceDefectFamilyLaw (some f)⌋₊ = m / (if f.1.1.isSome then 126 else 63) := by
  have hFloor (d : ℕ) : ⌊(m : ℝ) / (d : ℝ)⌋₊ = m / d := by
    rw [Nat.floor_div_natCast, Nat.floor_natCast]
  rcases f with ⟨⟨a, b⟩, tag⟩
  cases a <;> cases b
  all_goals
    simp only [sourceDefectFamilyLaw, sourceDefectCoefficient, Option.isSome_none, Option.isSome_some,
      if_true, if_false, Bool.false_eq_true, one_mul, neg_one_mul, abs_neg, abs_one]
  · simpa only [mul_one_div, Nat.cast_ofNat] using hFloor 63
  · simpa only [mul_one_div, Nat.cast_ofNat] using hFloor 63
  · have h : |(1 / 2 : ℝ)| / 63 = 1 / 126 := by norm_num
    rw [h]
    simpa only [mul_one_div, Nat.cast_ofNat] using hFloor 126
  · have h : |(1 / 2 : ℝ)| / 63 = 1 / 126 := by norm_num
    rw [h]
    simpa only [mul_one_div, Nat.cast_ofNat] using hFloor 126

theorem sourceDefectFamilyTicketCount_eq (m : ℕ) (f : Option SourceDefectFamily) :
    sourceDefectFamilyTicketCount m f = tickets m sourceDefectFamilyLaw none f := by
  have hTotal := tickets_sum m sourceDefectFamilyLaw none sourceDefectFamilyLaw_nonneg sourceDefectFamilyLaw_sum
  have hSome (a : SourceDefectFamily) :
      tickets m sourceDefectFamilyLaw none (some a) = m / (if a.1.1.isSome then 126 else 63) := by
    rw [tickets, if_neg (Option.some_ne_none _), cvqcPrivate2_sourceDefectFamily_floor]
  cases f with
  | some a => exact (hSome a).symm
  | none =>
    rw [Fintype.sum_option] at hTotal
    simp only [hSome] at hTotal
    change m - (∑ f : SourceDefectFamily, m / (if f.1.1.isSome then 126 else 63)) =
      tickets m sourceDefectFamilyLaw none none
    omega

theorem sourceDefectFamilyTicketCount_sum (m : ℕ) : ∑ f, sourceDefectFamilyTicketCount m f = m := by
  simp_rw [sourceDefectFamilyTicketCount_eq]
  exact tickets_sum m sourceDefectFamilyLaw none sourceDefectFamilyLaw_nonneg sourceDefectFamilyLaw_sum

/-- The runtime mark comparison uses the paper numerator and denominator
with the exact integer threshold from the dyadic rounding proof. -/
theorem sourceMarkTicketCount_true (m K d : ℕ) :
    tickets m (sourceMarkCoin ((d : ℝ) / (2 * K))) false true = m * d / (2 * K) := by
  simp only [tickets, Bool.true_eq_false, if_false, sourceMarkCoin, if_true]
  rw [← mul_div_assoc, ← Nat.cast_mul]
  have h : (2 : ℝ) * ↑K = ((2 * K : ℕ) : ℝ) := by norm_num
  rw [h, Nat.floor_div_natCast, Nat.floor_natCast]

/-- The sampled true mark probability is at most the paper's exact
probability because the rounding remainder belongs to the false mark. -/
theorem sourceMarkTicketMass_le (m : ℕ) (hm : 0 < m) (r : ℝ) (hr : 0 ≤ r) :
    ((tickets m (sourceMarkCoin r) false true : ℕ) : ℝ) / m ≤ r := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  change (↑(tickets m (sourceMarkCoin r) false true) : ℝ) / (m : ℝ) ≤ r
  apply (div_le_iff₀ hm').2
  simp only [tickets, Bool.true_eq_false, if_false, sourceMarkCoin, if_true]
  exact (Nat.floor_le (mul_nonneg hm'.le hr)).trans_eq (mul_comm ..)

/-- The physical mark law can be used in a certificate scaled by the
exact paper mark rate, by shrinking all active-setting weights uniformly. -/
theorem sourceMarkTicketMass_scale (m : ℕ) (hm : 0 < m) (r : ℝ) (hr : 0 ≤ r) :
    ∃ scale : ℝ, scale ∈ Set.Icc 0 1 ∧
      ((tickets m (sourceMarkCoin r) false true : ℕ) : ℝ) / m = r * scale := by
  let p := ((tickets m (sourceMarkCoin r) false true : ℕ) : ℝ) / m
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp' : p ≤ r := sourceMarkTicketMass_le m hm r hr
  by_cases h : r = 0
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by
      change p = r * 0
      rw [mul_zero]
      exact le_antisymm (hp'.trans_eq h) hp⟩
  · have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm h)
    exact ⟨p / r, ⟨div_nonneg hp hr, (div_le_iff₀ hr').mpr (by simpa using hp')⟩,
      by change p = r * (p / r); rw [mul_comm, div_mul_cancel₀ _ h]⟩


theorem sourceMarkSample_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (K d bits : ℕ) (_hK : 0 < K) (_hdK : d ≤ K) (coins : Qubits bits),
        f (encNat (2 * K) ++ (encNat d ++ List.ofFn coins)) =
          [decide (bitsToNat coins < tickets (2 ^ bits) (sourceMarkCoin ((d : ℝ) / (2 * K))) false true)] := by
  obtain ⟨f, hf, h⟩ := RationalCoinMachine.compare_polytime
  refine ⟨f, hf, ?_⟩
  intro K d bits hK hdK coins
  have hd : d < 2 * K := by omega
  rw [h _ _ _ hd, RationalCoinMachine.compare_ofFn, rationalCoinCompare_correct _ _ _ _ hd,
    sourceMarkTicketCount_true]


/-- Fixed, computable ordering of the 120 families and the empty outcome. -/
def sourceDefectFamilyIndex : Option SourceDefectFamily ≃ Fin 121 :=
  ((Equiv.prodCongr
    (((finSuccEquiv' (0 : Fin 20)).symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv)
    (Equiv.refl (Fin 3))).trans finProdFinEquiv).optionCongr.trans
      (finSuccEquiv' (0 : Fin 121)).symm

/-- The integer interval widths for the source defect selector. -/
def sourceDefectFamilyTicketWidths (m : ℕ) (i : Fin 121) : ℕ :=
  sourceDefectFamilyTicketCount m (sourceDefectFamilyIndex.symm i)

theorem sourceDefectFamilyTicketWidths_sum (m : ℕ) : ∑ i, sourceDefectFamilyTicketWidths m i = m := by
  unfold sourceDefectFamilyTicketWidths
  rw [Equiv.sum_comp, sourceDefectFamilyTicketCount_sum]

private theorem cvqcPrivate2_intervalEnd_le (n : ℕ) (weight : Fin n → ℕ) (i : Fin n) :
    intervalStart n weight i + weight i ≤ ∑ k, weight k := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    refine Fin.cases (motive := fun i => intervalStart (n + 1) weight i + weight i ≤
      weight 0 + ∑ k : Fin n, weight k.succ) ?_ ?_ i
    · change 0 + weight 0 ≤ _
      omega
    · intro j
      change (weight 0 + intervalStart n (fun k => weight k.succ) j) + weight j.succ ≤ _
      have h := ih (fun k => weight k.succ) j
      omega

/-- Exact integer selector, with a proof-relevant position in the selected bin. -/
def sourceDefectFamilyTicket (m : ℕ) :
    Fin m ≃ Σ i : Fin 121, Fin (sourceDefectFamilyTicketWidths m i) :=
  (finCongr (sourceDefectFamilyTicketWidths_sum m).symm).trans
    (intervalTicket 121 (sourceDefectFamilyTicketWidths m))

theorem sourceDefectFamilyTicket_select_iff (m : ℕ) (x : Fin m) (i : Fin 121) :
    (sourceDefectFamilyTicket m x).1 = i ↔
      intervalStart 121 (sourceDefectFamilyTicketWidths m) i ≤ x.val ∧
      x.val < intervalStart 121 (sourceDefectFamilyTicketWidths m) i + sourceDefectFamilyTicketWidths m i := by
  simp only [sourceDefectFamilyTicket, Equiv.trans_apply, intervalTicket_select_iff, finCongr_apply, Fin.val_cast]

theorem sourceDefectFamilyTicket_end_le (m : ℕ) (i : Fin 121) :
    intervalStart 121 (sourceDefectFamilyTicketWidths m) i + sourceDefectFamilyTicketWidths m i ≤ m :=
  (cvqcPrivate2_intervalEnd_le 121 (sourceDefectFamilyTicketWidths m) i).trans_eq
    (sourceDefectFamilyTicketWidths_sum m)

/-- Uniform tickets realize each rounded family weight exactly. -/
theorem sourceDefectFamilyTicket_mass (m : ℕ) (f : Option SourceDefectFamily) :
    (∑ x : Fin m, if sourceDefectFamilyIndex.symm (sourceDefectFamilyTicket m x).1 = f then
      (1 : ℝ) / m else 0) = (tickets m sourceDefectFamilyLaw none f : ℝ) / m := by
  classical
  let e := sourceDefectFamilyTicket m
  calc
    _ = ∑ q, if sourceDefectFamilyIndex.symm q.1 = f then (1 : ℝ) / m else 0 :=
      Equiv.sum_comp e _
    _ = ∑ i : Fin 121, ∑ _j : Fin (sourceDefectFamilyTicketWidths m i),
        if sourceDefectFamilyIndex.symm i = f then (1 : ℝ) / m else 0 := by
      rw [Fintype.sum_sigma]
    _ = (sourceDefectFamilyTicketCount m f : ℝ) / m := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hEq (i : Fin 121) : sourceDefectFamilyIndex.symm i = f ↔ i = sourceDefectFamilyIndex f := by
        constructor
        · intro h
          simpa only [Equiv.apply_symm_apply] using congrArg sourceDefectFamilyIndex h
        · rintro rfl
          exact Equiv.symm_apply_apply _ _
      simp only [hEq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        sourceDefectFamilyTicketWidths, Equiv.symm_apply_apply, mul_one_div]
    _ = _ := by rw [sourceDefectFamilyTicketCount_eq]

namespace SourceMarkNativeTicket

open QAlgorithms QAlgorithms.Complexity ReversibleBitGate

/-- The ticket supplies the low bits of a comparator with a clean high bit. -/
def readTicket {n : ℕ} (bits : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (x : Qubits n) : Fin (2 ^ bits) :=
  ticketOfBits bits (fun i => restrictBasis w x i)

def flagWire {n : ℕ} (bits : ℕ) (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) : Fin n :=
  w ⟨3 * (bits + 1) + 2, by omega⟩

/-- This circuit uses one comparison box to record the rounded mark. -/
def markCircuit {n : ℕ} (bits K d : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) : Layered n :=
  nativeTicketInterval bits 0 (2 ^ bits * d / (2 * K)) w zero spare

theorem markCircuit_basis {n : ℕ} (bits K d : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) (x : Qubits n)
    (hz : ∀ j, w j ≠ zero) (ha : ∀ j, w j ≠ spare) (hza : zero ≠ spare) (hZero : x zero = false)
    (hd : d ≤ K) (hHigh : restrictBasis w x bits = false)
    (hClean : ∀ j, bits + 1 ≤ j → j ≤ 3 * (bits + 1) + 2 → restrictBasis w x j = false) :
    ∃ y, runLayered (markCircuit bits K d w zero spare) (basisAmplitudes x) = basisAmplitudes y ∧
      y (flagWire bits w) =
        decide ((readTicket bits w x).val <
          FiniteDyadicRounding.tickets (2 ^ bits) (sourceMarkCoin ((d : ℝ) / (2 * K))) false true) ∧
      (∀ j : Fin (bits + 1), y (w ⟨j.val, by omega⟩) = x (w ⟨j.val, by omega⟩)) ∧
      (∀ j : Fin n, (∀ k, w k ≠ j) → y j = x j) := by
  have hUpper : 2 ^ bits * d / (2 * K) ≤ 2 ^ bits := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (2 * K)]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨y, hY, hFlag, hPres, hOther⟩ :=
    nativeTicketInterval_basis bits 0 (2 ^ bits * d / (2 * K)) w zero spare x hz ha hza hZero
      (Nat.zero_le _) hUpper hHigh hClean
  refine ⟨y, hY, ?_, hPres, hOther⟩
  rw [flagWire, hFlag, readTicket, ticketOfBits_restrict, sourceMarkTicketCount_true]
  simp

/-- Each family is selected by a single half-open interval, including the
empty family holding the rounding deficit. -/
def familyCircuit {n : ℕ} (bits : ℕ) (i : Fin 121)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) : Layered n :=
  let sizes := sourceDefectFamilyTicketWidths (2 ^ bits)
  let low := FiniteDyadicRounding.intervalStart 121 sizes i
  nativeTicketInterval bits low (low + sizes i) w zero spare

theorem familyCircuit_basis {n : ℕ} (bits : ℕ) (i : Fin 121)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) (x : Qubits n)
    (hz : ∀ j, w j ≠ zero) (ha : ∀ j, w j ≠ spare) (hza : zero ≠ spare) (hZero : x zero = false)
    (hHigh : restrictBasis w x bits = false)
    (hClean : ∀ j, bits + 1 ≤ j → j ≤ 3 * (bits + 1) + 2 → restrictBasis w x j = false) :
    ∃ y, runLayered (familyCircuit bits i w zero spare) (basisAmplitudes x) = basisAmplitudes y ∧
      y (flagWire bits w) = decide ((sourceDefectFamilyTicket (2 ^ bits) (readTicket bits w x)).1 = i) ∧
      (∀ j : Fin (bits + 1), y (w ⟨j.val, by omega⟩) = x (w ⟨j.val, by omega⟩)) ∧
      (∀ j : Fin n, (∀ k, w k ≠ j) → y j = x j) := by
  let sizes := sourceDefectFamilyTicketWidths (2 ^ bits)
  let lo := FiniteDyadicRounding.intervalStart 121 sizes i
  have hHi : lo + sizes i ≤ 2 ^ bits := sourceDefectFamilyTicket_end_le _ i
  have hLo : lo ≤ 2 ^ bits := (Nat.le_add_right lo (sizes i)).trans hHi
  obtain ⟨y, hY, hFlag, hPres, hOther⟩ :=
    nativeTicketInterval_basis bits lo (lo + sizes i) w zero spare x hz ha hza hZero hLo hHi hHigh hClean
  refine ⟨y, hY, ?_, hPres, hOther⟩
  rw [flagWire, hFlag]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have h := (sourceDefectFamilyTicket_select_iff (2 ^ bits) (readTicket bits w x) i).symm
  rw [readTicket, ticketOfBits_restrict] at h
  exact h

theorem familyCircuit_numInstr_le {n : ℕ} (bits : ℕ) (i : Fin 121)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) :
    numInstr (familyCircuit bits i w zero spare) ≤ 1050 * (8 * (bits + 1) + 3) :=
  nativeTicketInterval_numInstr_le _ _ _ _ _ _

theorem markCircuit_numInstr_le {n : ℕ} (bits K d : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) :
    numInstr (markCircuit bits K d w zero spare) ≤ 1050 * (8 * (bits + 1) + 3) :=
  nativeTicketInterval_numInstr_le _ _ _ _ _ _

theorem familyCircuit_valid {n : ℕ} (bits : ℕ) (i : Fin 121)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) :
    ∀ l ∈ familyCircuit bits i w zero spare, LayerOk l :=
  nativeTicketInterval_valid _ _ _ _ _ _

theorem markCircuit_valid {n : ℕ} (bits K d : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) :
    ∀ l ∈ markCircuit bits K d w zero spare, LayerOk l :=
  nativeTicketInterval_valid _ _ _ _ _ _

end SourceMarkNativeTicket

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SourceInstrumentComposition


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix MatrixOrder ComplexOrder Kronecker

/-- A finite subnormalized instrument on arbitrary input and output
registers, with its incoherent branch records retained. -/
structure SourceBranchInstrument (A B R : Type*) [Fintype B] [Fintype R] [DecidableEq A] where
  op : R → Matrix B A ℂ
  gram_le : (∑ r, (op r)ᴴ * op r) ≤ 1

namespace SourceBranchInstrument

variable {A B C R S : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype R] [Fintype S]
  [DecidableEq A] [DecidableEq B]

private theorem cvqcPrivate3_gram_nonneg (K : Matrix B A ℂ) : 0 ≤ Kᴴ * K :=
  (Matrix.posSemidef_conjTranspose_mul_self K).nonneg

/-- The unnormalized outcome of a complete instrument is subnormalized when
other answers are dropped. -/
def ofAnswerFamily {V : Type*} [Fintype V] (K : V → R → Matrix B A ℂ)
    (hK : IsKrausFamily (fun p : V × R => K p.1 p.2)) (v : V) : SourceBranchInstrument A B R where
  op := K v
  gram_le := by
    classical
    unfold IsKrausFamily at hK
    rw [Fintype.sum_prod_type] at hK
    rw [← hK]
    exact Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun r _ => cvqcPrivate3_gram_nonneg (K a r))
      (Finset.mem_univ v)

/-- A classical acceptance predicate discards records without rescaling any
retained branch. -/
def filter (K : SourceBranchInstrument A B R) (accept : R → Bool) : SourceBranchInstrument A B R where
  op r := if accept r then K.op r else 0
  gram_le := by
    refine le_trans (Finset.sum_le_sum ?_) K.gram_le
    intro r _
    cases h : accept r
    · simpa [h] using cvqcPrivate3_gram_nonneg (K.op r)
    · simp [h]

/-- A subsequent instrument may depend on the previous record. The full
operator is the chronological product, with both records retained. -/
def thenBranch (K : SourceBranchInstrument A B R) (L : R → SourceBranchInstrument B C S) :
    SourceBranchInstrument A C (R × S) where
  op p := (L p.1).op p.2 * K.op p.1
  gram_le := by
    rw [Fintype.sum_prod_type]
    refine le_trans (Finset.sum_le_sum (fun r _ => ?_)) K.gram_le
    let T := K.op r
    let D s := (L r).op s
    change (∑ s, (D s * T)ᴴ * (D s * T)) ≤ Tᴴ * T
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_sum]
    simp_rw [← Matrix.mul_assoc (D _)ᴴ (D _) T]
    rw [← Matrix.sum_mul]
    have hPos := (Matrix.le_iff.mp (L r).gram_le).conjTranspose_mul_mul_same T
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.le_iff, Matrix.mul_assoc, D] using hPos

/-- Summing the chronological products recovers the adaptive channel law
exactly, including all raw-record dependence and the original trace. -/
theorem thenBranch_apply (K : SourceBranchInstrument A B R) (L : R → SourceBranchInstrument B C S)
    (ρ : Matrix A A ℂ) :
    krausApply (thenBranch K L).op ρ = ∑ r, krausApply (L r).op (K.op r * ρ * (K.op r)ᴴ) := by
  simp only [krausApply, thenBranch, Fintype.sum_prod_type, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The same subnormalized operation on data acts on the whole common
register after adjoining an untouched spectator, including entangled inputs. -/
noncomputable def withSpectator {T : Type*} [Fintype T] [DecidableEq T]
    (K : SourceBranchInstrument A B R) : SourceBranchInstrument (T × A) (T × B) R where
  op r := (1 : Matrix T T ℂ) ⊗ₖ K.op r
  gram_le := by
    classical
    let I : Matrix T T ℂ := 1
    have hSum (X : R → Matrix A A ℂ) :
        (∑ r, I ⊗ₖ X r) = I ⊗ₖ (∑ r, X r) := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
    change (∑ r, (I ⊗ₖ K.op r)ᴴ * (I ⊗ₖ K.op r)) ≤ 1
    simp only [Matrix.conjTranspose_kronecker, show Iᴴ = I by simp [I], ← Matrix.mul_kronecker_mul,
      show I * I = I by simp [I], hSum]
    have h : (I ⊗ₖ (1 - ∑ r, (K.op r)ᴴ * K.op r)).PosSemidef :=
      Matrix.PosSemidef.one.kronecker (Matrix.le_iff.mp K.gram_le)
    have hID : (1 : Matrix (T × A) (T × A) ℂ) = I ⊗ₖ 1 := (Matrix.one_kronecker_one).symm
    have hd (M : Matrix A A ℂ) : (1 : Matrix (T × A) (T × A) ℂ) - I ⊗ₖ M = I ⊗ₖ (1 - M) := by
      rw [hID]
      ext x y
      simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, mul_sub]
    rw [Matrix.le_iff, hd]
    exact h

private theorem cvqcPrivate3_spectator_conjugation {T : Type*} [Fintype T] [DecidableEq T]
    (L : Matrix B A ℂ) (ρ : Matrix (T × A) (T × A) ℂ) (u v : T) (x y : B) :
    (((1 : Matrix T T ℂ) ⊗ₖ L) * ρ * ((1 : Matrix T T ℂ) ⊗ₖ L)ᴴ) (u, x) (v, y) =
      (L * Matrix.of (fun a b => ρ (u, a) (v, b)) * Lᴴ) x y := by
  have hLeft (t : T) (a : A) :
      (((1 : Matrix T T ℂ) ⊗ₖ L) * ρ) (u, x) (t, a) = ∑ z : A, L x z * ρ (u, z) (t, a) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single u]
    · simp [Matrix.kroneckerMap_apply]
    · intro w _ hw
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hw.symm]
    · simp
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single v]
  · simp only [hLeft, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.mul_apply, Matrix.of_apply]
  · intro w _ hw
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hw.symm]
  · simp

/-- The spectator extension is exactly the identity tensor the physical
source channel, with all off-diagonal reference blocks preserved. -/
theorem withSpectator_apply {T : Type*} [Fintype T] [DecidableEq T]
    (K : SourceBranchInstrument A B R) (ρ : Matrix (T × A) (T × A) ℂ) :
    krausApply (withSpectator (T := T) K).op ρ = idTensorSuperop (krausApply K.op) ρ := by
  ext ⟨u, x⟩ ⟨v, y⟩
  simp only [withSpectator, idTensorSuperop, Matrix.of_apply, krausApply, Matrix.sum_apply, cvqcPrivate3_spectator_conjugation]

/-- The reference mass of any normalized-input instrument remains at most
one through arbitrary record-dependent composition and classical acceptance. -/
theorem fourier_joint_budget {G : Type*} [AddCommGroup G] [Fintype G]
    (K : G → SourceBranchInstrument A B R) (Ω : Matrix A A ℂ)
    (hΩ : Ω.PosSemidef) (hTrace : Ω.trace.re = 1) :
    (∑ r, ∑ χ : AddChar G ℂ, refMass Ω (instrumentFourierCoeff (fun u => (K u).op r) χ)) ≤ 1 :=
  instrumentFourier_joint_budget Ω hΩ hTrace (fun r u => (K u).op r) (fun u => (K u).gram_le)

/-- Each retained answer map sends positive density matrices to positive
density matrices. The same statement applies after adjoining any reference. -/
theorem apply_positive (K : SourceBranchInstrument A B R) (ρ : Matrix A A ℂ)
    (hρ : ρ.PosSemidef) : (krausApply K.op ρ).PosSemidef := by
  exact Matrix.posSemidef_sum _ fun r _ => hρ.mul_mul_conjTranspose_same (K.op r)

/-- The weight of a retained branch is its actual, unnormalized output trace. -/
theorem apply_trace_le (K : SourceBranchInstrument A B R) (ρ : Matrix A A ℂ)
    (hρ : ρ.PosSemidef) : (krausApply K.op ρ).trace.re ≤ ρ.trace.re := by
  simpa only [krausApply, Matrix.trace_sum, Complex.re_sum, refMass] using
    referenceMass_family_le ρ hρ K.op K.gram_le

/-- Keeping all answer outputs of a complete Kraus family preserves trace. -/
theorem complete_sum_trace {V : Type*} [Fintype V] (K : V → R → Matrix B A ℂ)
    (hK : IsKrausFamily (fun p : V × R => K p.1 p.2)) (ρ : Matrix A A ℂ) :
    (∑ v, (krausApply (K v) ρ).trace) = ρ.trace := by
  unfold IsKrausFamily at hK
  rw [Fintype.sum_prod_type] at hK
  simp only [krausApply, Matrix.trace_sum]
  have hTerm (v : V) (r : R) : (K v r * ρ * (K v r)ᴴ).trace = (((K v r)ᴴ * K v r) * ρ).trace := by
    rw [Matrix.trace_mul_comm (K v r * ρ), ← Matrix.mul_assoc]
  simp only [hTerm, ← Matrix.trace_sum, ← Matrix.sum_mul]
  rw [hK, Matrix.one_mul]

end SourceBranchInstrument
end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SourceConditioning


set_option autoImplicit false

namespace QSampVerif

/-- A request distribution dominated by `c` times the uniform law increases the average
failure probability by at most `c`, for any ensemble of quantum inputs and linear failure
functionals. This is the basis-change estimate of Section 12. -/
theorem changing_preparation_bases {ι W E : Type*} [Fintype ι] [Fintype W]
    [AddCommMonoid E] [Module ℝ E] (p : ι → ℝ) (ξ : ι → E)
    (failure : W → E →ₗ[ℝ] ℝ) (ν : ι → W → ℝ) (c : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hFailure : ∀ i w, 0 ≤ failure w (ξ i))
    (hDominate : ∀ i w, ν i w ≤ c / (Fintype.card W : ℝ)) :
    (∑ i, ∑ w, p i * ν i w * failure w (ξ i)) ≤
      c * ((Fintype.card W : ℝ)⁻¹ * ∑ w, failure w (∑ i, p i • ξ i)) := by
  calc
    _ ≤ ∑ i, ∑ w, p i * (c / (Fintype.card W : ℝ)) * failure w (ξ i) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro w _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hDominate i w) (hp i)) (hFailure i w)
    _ = _ := by
      simp only [map_sum, map_smul, smul_eq_mul]
      rw [Finset.sum_comm]
      simp_rw [mul_right_comm (p _) (c / (Fintype.card W : ℝ)), mul_comm (_ * _) (c / _),
        ← Finset.mul_sum]
      rw [div_eq_mul_inv, mul_assoc]

/-- Convert the uniform self-test error bound to the affine drift bound used after the basis
change. For the protocol, use the domination factor `c = 5`. -/
theorem source_failure_drift (f fUniform c C C₀ w ω η ηHN : ℝ)
    (hc₀ : 0 ≤ c) (hC₀ : 0 ≤ C₀) (hC : c * C ≤ C₀) (hη : 0 ≤ η)
    (hDominate : f ≤ c * fUniform) (hScore : w ≤ ω + η)
    (hUniform : fUniform ≤ C * max (ω - w) 0 + η)
    (hSlack : (C₀ + c) * η ≤ ηHN) : f ≤ C₀ * (ω - w) + ηHN := by
  have hFailure := hDominate.trans (mul_le_mul_of_nonneg_left hUniform hc₀)
  by_cases hNonneg : 0 ≤ ω - w
  · rw [max_eq_left hNonneg] at hFailure
    have hSlope := mul_le_mul_of_nonneg_right hC hNonneg
    nlinarith [mul_nonneg hC₀ hη]
  · rw [max_eq_right (le_of_not_ge hNonneg), mul_zero, zero_add] at hFailure
    have hSlope := mul_le_mul_of_nonneg_left (show -η ≤ ω - w by linarith) hC₀
    nlinarith

/-- Repeating a prefix simulation `R` times produces a common counter event except with
probability at most `ζ`, once `R` is at least `log(1/ζ) / γ`. -/
theorem source_repetition_failure (p γ ζ : ℝ) (R : ℕ)
    (hγ : 0 < γ) (hp₁ : p ≤ 1) (hγp : γ ≤ p) (hζ : 0 < ζ)
    (hR : Real.log (1 / ζ) / γ ≤ R) : (1 - p) ^ R ≤ ζ := by
  have hp : 0 ≤ p := hγ.le.trans hγp
  calc
    _ ≤ Real.exp (-p) ^ R := pow_le_pow_left₀ (sub_nonneg.mpr hp₁) (by
      linarith [Real.add_one_le_exp (-p)]) _
    _ = Real.exp (-(p * R)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(Real.log (1 / ζ))) := by
      apply Real.exp_le_exp.mpr
      have hγR := (div_le_iff₀ hγ).mp hR
      have hPR := mul_le_mul_of_nonneg_right hγp (Nat.cast_nonneg (α := ℝ) R)
      linarith
    _ = ζ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SourcePrefixRepetition


set_option autoImplicit false

namespace QSampVerif

open scoped BigOperators

/-- Probability of the fixed prefix event in one independent simulation. -/
noncomputable def prefixEventMass {I : Type*} [Fintype I] (p : I → ℝ) (accept : I → Bool) : ℝ :=
  ∑ i, if accept i then p i else 0

private noncomputable def cvqcPrivate5_prefixEventTotal {I V : Type*} [Fintype I] [AddCommMonoid V]
    [Module ℝ V] (p : I → ℝ) (accept : I → Bool) (state : I → V) : V :=
  ∑ i, if accept i then p i • state i else 0

/-- Exact conditional output of one simulation, averaged over all records sharing the event. -/
noncomputable def prefixConditionalState {I V : Type*} [Fintype I] [AddCommMonoid V]
    [Module ℝ V] (p : I → ℝ) (accept : I → Bool) (state : I → V) : V :=
  (prefixEventMass p accept)⁻¹ • cvqcPrivate5_prefixEventTotal p accept state

/-- Run independent copies until the first accepted record, with a fixed fallback
if every copy is rejected. Only the selected output is retained. -/
noncomputable def prefixRetryState {I V : Type*} [Fintype I] [AddCommMonoid V]
    [Module ℝ V] (p : I → ℝ) (accept : I → Bool) (state : I → V) (fallback : V) : ℕ → V
  | 0 => fallback
  | r + 1 => cvqcPrivate5_prefixEventTotal p accept state +
      (∑ i, if accept i then 0 else p i) • prefixRetryState p accept state fallback r

/-- Bounded repetition gives the exact conditional state weighted by the probability
of at least one accepted prefix. This holds for mixed states and classical records. -/
theorem prefixRetryState_eq_mixture {I V : Type*} [Fintype I] [AddCommMonoid V]
    [Module ℝ V] (p : I → ℝ) (accept : I → Bool) (state : I → V) (fallback : V)
    (hNorm : ∑ i, p i = 1) (hEvent : prefixEventMass p accept ≠ 0) (r : ℕ) :
    let u := (1 - prefixEventMass p accept) ^ r
    prefixRetryState p accept state fallback r =
      (1 - u) • prefixConditionalState p accept state + u • fallback := by
  let s := prefixEventMass p accept
  let ξ := prefixConditionalState p accept state
  have hPart : prefixEventMass p accept + (∑ i, if accept i then 0 else p i) = 1 := by
    rw [prefixEventMass, ← Finset.sum_add_distrib, ← hNorm]
    exact Finset.sum_congr rfl (fun i _ => by cases accept i <;> simp)
  have hReject : (∑ i, if accept i then 0 else p i) = 1 - s := by dsimp only [s]; linarith
  have hKeep : cvqcPrivate5_prefixEventTotal p accept state = s • ξ := by
    exact (smul_inv_smul₀ hEvent _).symm
  change prefixRetryState p accept state fallback r =
    (1 - (1 - s) ^ r) • ξ + (1 - s) ^ r • fallback
  induction r with
  | zero => simp [prefixRetryState]
  | succ r ih =>
    simp only [prefixRetryState, hReject, hKeep, ih, smul_add, smul_smul, ← add_assoc, ← add_smul]
    have hHead : s + (1 - s) * (1 - (1 - s)^r) = 1 - (1 - s) ^ (r + 1) := by
      rw [pow_succ]
      ring
    have hTail : (1 - s) * (1 - s) ^ r = (1 - s) ^ (r + 1) := by
      rw [pow_succ, mul_comm]
    rw [hHead, hTail]

private theorem cvqcPrivate5_prefixConditionalState_effect {I V : Type*} [Fintype I] [AddCommMonoid V]
    [Module ℝ V] (p : I → ℝ) (accept : I → Bool) (state : I → V) (effect : V →ₗ[ℝ] ℝ)
    (hp : ∀ i, 0 ≤ p i) (hEvent : 0 < prefixEventMass p accept)
    (hEffect : ∀ i, 0 ≤ effect (state i) ∧ effect (state i) ≤ 1) :
    0 ≤ effect (prefixConditionalState p accept state) ∧ effect (prefixConditionalState p accept state) ≤ 1 := by
  have ht (i : I) : effect (if accept i then p i • state i else 0) =
      if accept i then p i * effect (state i) else 0 := by
    cases accept i <;> simp
  have hSum : 0 ≤ (∑ i, if accept i then p i * effect (state i) else 0) ∧
      (∑ i, if accept i then p i * effect (state i) else 0) ≤ prefixEventMass p accept := by
    constructor
    · apply Finset.sum_nonneg
      intro i _
      by_cases h : accept i
      · simp only [h, if_true]
        exact mul_nonneg (hp i) (hEffect i).1
      · simp [h]
    · unfold prefixEventMass
      apply Finset.sum_le_sum
      intro i _
      by_cases h : accept i
      · simp only [h, if_true]
        exact (mul_le_mul_of_nonneg_left (hEffect i).2 (hp i)).trans_eq (mul_one _)
      · simp [h]
  simp only [prefixConditionalState, cvqcPrivate5_prefixEventTotal, map_smul, map_sum, smul_eq_mul, ht]
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hEvent.le) hSum.1
  · simpa only [inv_mul_cancel₀ hEvent.ne'] using mul_le_mul_of_nonneg_left hSum.2 (inv_nonneg.mpr hEvent.le)

theorem prefixRetryState_effect_error {I V : Type*} [Fintype I] [AddCommMonoid V]
    [Module ℝ V] (p : I → ℝ) (accept : I → Bool) (state : I → V) (fallback : V)
    (effect : V →ₗ[ℝ] ℝ) (hp : ∀ i, 0 ≤ p i) (hNorm : ∑ i, p i = 1)
    (hEffect : ∀ i, 0 ≤ effect (state i) ∧ effect (state i) ≤ 1)
    (hFallback : 0 ≤ effect fallback ∧ effect fallback ≤ 1)
    (γ ζ : ℝ) (r : ℕ) (hγ : 0 < γ) (hγp : γ ≤ prefixEventMass p accept)
    (hζ : 0 < ζ) (hRepeats : Real.log (1 / ζ) / γ ≤ r) :
    |effect (prefixRetryState p accept state fallback r) -
      effect (prefixConditionalState p accept state)| ≤ ζ := by
  let s := prefixEventMass p accept
  let ξ := prefixConditionalState p accept state
  let u := (1 - s) ^ r
  have hs : 0 < s := hγ.trans_le hγp
  have hs₁ : s ≤ 1 := by
    rw [← hNorm]
    exact Finset.sum_le_sum (fun i _ => by split; exact le_rfl; exact hp i)
  have hu : 0 ≤ u := pow_nonneg (sub_nonneg.mpr hs₁) _
  have hSmall : u ≤ ζ := source_repetition_failure s γ ζ r hγ hs₁ hγp hζ hRepeats
  have hExact := cvqcPrivate5_prefixConditionalState_effect p accept state effect hp hs hEffect
  have hRange : |effect fallback - effect ξ| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [hFallback.1, hExact.2], by linarith [hFallback.2, hExact.1]⟩
  rw [prefixRetryState_eq_mixture p accept state fallback hNorm hs.ne']
  change |effect ((1 - u) • ξ + u • fallback) - effect ξ| ≤ ζ
  simp only [map_add, map_smul, smul_eq_mul]
  have hDiff : (1 - u) * effect ξ + u * effect fallback - effect ξ =
      u * (effect fallback - effect ξ) := by ring
  rw [hDiff, abs_mul, abs_of_nonneg hu]
  exact (mul_le_mul_of_nonneg_left hRange hu).trans_eq (mul_one _) |>.trans hSmall

/-- Carry the approximate score and bad-projection rates from a prepared state
back to the exact conditioned input, with an independent mark of probability `r`. -/
theorem source_conditional_rate_bounds
    (active : Bool) (w preparedW bad preparedBad ω C η ηHN ζ r : ℝ)
    (hC : 0 ≤ C) (hζ : 0 ≤ ζ) (hr : 0 ≤ r)
    (hSlack : max η (C * η) ≤ ηHN)
    (hScore : preparedW ≤ ω + η) (hFailure : preparedBad ≤ C * (ω - preparedW) + ηHN)
    (hW : |w - preparedW| ≤ ζ) (hBad : |bad - preparedBad| ≤ ζ) :
    let ε := ηHN + (1 + C) * ζ
    let pB := if active then r * bad else 0
    w ≤ ω + ε ∧ pB ≤ r * C * (ω - w) + r * ε := by
  have hηHN : η ≤ ηHN := (le_max_left _ _).trans hSlack
  have hCη : C * η ≤ ηHN := (le_max_right _ _).trans hSlack
  have hWUpper := (abs_le.mp hW).2
  let ε := ηHN + (1 + C) * ζ
  change w ≤ ω + ε ∧ (if active then r * bad else 0) ≤ r * C * (ω - w) + r * ε
  refine ⟨by dsimp only [ε]; nlinarith [mul_nonneg hC hζ], ?_⟩
  have hForm : r * C * (ω - w) + r * ε = r * (C * (ω - w) + ε) := by ring
  rw [hForm]
  cases active
  · simp only [Bool.false_eq_true, if_false]
    apply mul_nonneg hr
    have hGap := mul_le_mul_of_nonneg_left (show w - ω ≤ η + ζ by linarith) hC
    dsimp only [ε]
    nlinarith
  · simp only [if_true]
    apply mul_le_mul_of_nonneg_left _ hr
    have hGap := mul_le_mul_of_nonneg_left (show w - preparedW ≤ ζ by linarith) hC
    have hBadUpper := (abs_le.mp hBad).2
    dsimp only [ε]
    nlinarith

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SourcePrefixIndependent


set_option autoImplicit false

namespace QSampVerif

open scoped BigOperators

/-- Retain the first accepted state's payload in an ordered list of independently
drawn prefix records. A zero-length list retains the fallback. -/
def prefixFirstState {I V : Type*} (accept : I → Bool) (state : I → V) (fallback : V) :
    (r : ℕ) → (Fin r → I) → V
  | 0, _ => fallback
  | r + 1, word => if accept (word 0) then state (word 0)
      else prefixFirstState accept state fallback r (Fin.tail word)

theorem prefixFirstState_first {I V : Type*} (accept : I → Bool) (state : I → V) (fallback : V)
    (r : ℕ) (word : Fin r → I) (i : Fin r) (hAccept : accept (word i) = true)
    (hFirst : ∀ j : Fin r, j.val < i.val → accept (word j) = false) :
    prefixFirstState accept state fallback r word = state (word i) := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    refine Fin.cases (motive := fun i => accept (word i) = true →
      (∀ j : Fin (r + 1), j.val < i.val → accept (word j) = false) →
      prefixFirstState accept state fallback (r + 1) word = state (word i)) ?_ ?_ i hAccept hFirst
    · intro h _
      simp [prefixFirstState, h]
    · intro j h hPrev
      have hz := hPrev 0 (by change 0 < j.val + 1; omega)
      simp only [prefixFirstState, hz, Bool.false_eq_true, if_false]
      exact ih (Fin.tail word) j h (fun a ha => hPrev a.succ (by simpa using ha))

theorem prefixFirstState_fallback {I V : Type*} (accept : I → Bool) (state : I → V) (fallback : V)
    (r : ℕ) (word : Fin r → I) (hNone : ∀ j, accept (word j) = false) :
    prefixFirstState accept state fallback r word = fallback := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [prefixFirstState, hNone, Bool.false_eq_true, if_false]
    exact ih (Fin.tail word) (fun j => hNone j.succ)

/-- The composed finite experiment with independent prefix copies has exactly
the retained-state recurrence, on any linear state representation. -/
theorem prefixRetryState_eq_iid {I V : Type*} [Fintype I] [AddCommMonoid V] [Module ℝ V]
    (p : I → ℝ) (accept : I → Bool) (state : I → V) (fallback : V)
    (hNorm : ∑ i, p i = 1) (r : ℕ) :
    (∑ word : Fin r → I, (∏ j, p (word j)) • prefixFirstState accept state fallback r word) =
      prefixRetryState p accept state fallback r := by
  classical
  induction r with
  | zero =>
    simp [prefixFirstState, prefixRetryState]
  | succ r ih =>
    have hTotal : (∑ word : Fin r → I, ∏ j, p (word j)) = 1 := by
      rw [← Fintype.prod_sum]
      simp only [hNorm, Finset.prod_const_one]
    have hFactor :
        (∑ word : Fin (r + 1) → I, (∏ j, p (word j)) • prefixFirstState accept state fallback (r + 1) word) =
          ∑ i : I, ∑ tail : Fin r → I, (p i * ∏ j, p (tail j)) •
            (if accept i then state i else prefixFirstState accept state fallback r tail) := by
      let split : (Fin (r + 1) → I) ≃ I × (Fin r → I) :=
        ⟨fun w => (w 0, Fin.tail w), fun u => Fin.cons u.1 u.2,
          Fin.cons_self_tail, fun u => by simp⟩
      let f (pair : I × (Fin r → I)) : V := (p pair.1 * ∏ j, p (pair.2 j)) •
        (if accept pair.1 then state pair.1 else prefixFirstState accept state fallback r pair.2)
      calc
        _ = ∑ pair, f pair := Fintype.sum_equiv split _ _ (fun word => by
          rw [Fin.prod_univ_succ]
          rfl)
        _ = _ := Fintype.sum_prod_type f
    have hHead (i : I) :
        (∑ tail : Fin r → I, (p i * ∏ j, p (tail j)) •
          (if accept i then state i else prefixFirstState accept state fallback r tail)) =
          (if accept i then p i • state i else 0) +
            (if accept i then 0 else p i) • prefixRetryState p accept state fallback r := by
      simp only [mul_smul, ← Finset.smul_sum]
      by_cases h : accept i
      · simp only [h, if_true, zero_smul, add_zero]
        rw [← Finset.sum_smul, hTotal, one_smul]
      · simp only [h, Bool.false_eq_true, if_false, zero_add]
        rw [ih]
    rw [hFactor]
    simp only [hHead, Finset.sum_add_distrib, ← Finset.sum_smul]
    rfl


/-- Bounded repetition count for a common prefix event. -/
noncomputable def sourceRepeatCount (γ ζ : ℝ) : ℕ := ⌈Real.log (1 / ζ) / γ⌉₊

theorem sourceRepeatCount_sufficient (γ ζ : ℝ) : Real.log (1 / ζ) / γ ≤ sourceRepeatCount γ ζ :=
  Nat.le_ceil _

/-- Exponentially rare conditioning with exponentially small fallback uses
at most an exponential number of independent prefix copies on the same scale. -/
theorem sourceRepeatCount_le_exp (eventExponent lossExponent t : ℝ)
    (hEvent : 0 ≤ eventExponent) (hLoss : 0 ≤ lossExponent) (ht : 0 ≤ t) :
    (sourceRepeatCount (Real.exp (-(eventExponent * t))) (Real.exp (-(lossExponent * t))) : ℝ) ≤
      Real.exp ((eventExponent + lossExponent) * t) := by
  have hRatio : Real.log (1 / Real.exp (-(lossExponent * t))) / Real.exp (-(eventExponent * t)) =
      (lossExponent * t) * Real.exp (eventExponent * t) := by
    simp only [div_eq_mul_inv, ← Real.exp_neg, neg_neg, one_mul, Real.log_exp]
  have hNonneg : 0 ≤ (lossExponent * t) * Real.exp (eventExponent * t) := by positivity
  have hOne : 1 ≤ Real.exp (eventExponent * t) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  unfold sourceRepeatCount
  rw [hRatio]
  calc
    _ ≤ (lossExponent * t) * Real.exp (eventExponent * t) + 1 :=
      (Nat.ceil_lt_add_one hNonneg).le
    _ ≤ (lossExponent * t + 1) * Real.exp (eventExponent * t) := by linarith only [hOne]
    _ ≤ Real.exp (lossExponent * t) * Real.exp (eventExponent * t) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SourceFourierBudget


set_option autoImplicit false

namespace QSampVerif

open scoped Matrix MatrixOrder ComplexOrder

/-- The reference-mass normalization for Fourier coefficients controls the sum of
their square roots with a factor equal to the square root of the character count. -/
theorem instrumentFourier_sqrt_budget {G A B S : Type*} [AddCommGroup G] [Fintype G]
    [Fintype A] [Fintype B] [Fintype S] [DecidableEq A] [DecidableEq B]
    (Ω : Matrix A A ℂ) (hΩ : Ω.PosSemidef) (hTrace : Ω.trace.re = 1)
    (K : S → G → Matrix B A ℂ) (hK : ∀ x, (∑ s, (K s x)ᴴ * K s x) ≤ 1) :
    (∑ χ : AddChar G ℂ, Real.sqrt (∑ s, refMass Ω (instrumentFourierCoeff (K s) χ))) ≤
      Real.sqrt (Fintype.card G : ℝ) := by
  let mass (χ : AddChar G ℂ) := ∑ s, refMass Ω (instrumentFourierCoeff (K s) χ)
  have hNonneg : ∀ χ, 0 ≤ mass χ := by
    intro χ
    apply Finset.sum_nonneg
    intro s _
    simpa only [refMass, Matrix.one_mul] using
      physicalCrossTerm_self_nonneg (1 : Matrix B B ℂ) Ω Matrix.PosSemidef.one hΩ (instrumentFourierCoeff (K s) χ)
  have hMass : (∑ χ, mass χ) ≤ 1 := by
    unfold mass
    rw [Finset.sum_comm]
    exact instrumentFourier_joint_budget Ω hΩ hTrace K hK
  have hCauchy := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (AddChar G ℂ))
    hNonneg (fun _ => zero_le_one (α := ℝ))
  simp only [Real.sqrt_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, AddChar.card_eq] at hCauchy
  exact hCauchy.trans (by
    simpa only [Real.sqrt_one, one_mul] using
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hMass) (Real.sqrt_nonneg (Fintype.card G)))

private theorem cvqcPrivate7_sum_sq_pairs {I : Type*} [Fintype I] (x : I → ℝ) :
    (∑ i, x i) ^ 2 = ∑ i, ∑ j, x i * x j := by
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- Refining the expansion by the conjugation sign introduces no additional
coefficient loss. The estimate also holds for additional finite refinements. -/
theorem preparationRefinement_square_le {I S : Type*} [Fintype I] [Fintype S]
    (w : S → I → ℝ) (hW : ∀ s i, 0 ≤ w s i) :
    (∑ s, (∑ i, Real.sqrt (w s i)) ^ 2) ≤
      (∑ i, Real.sqrt (∑ s, w s i)) ^ 2 := by
  simp_rw [cvqcPrivate7_sum_sq_pairs]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := S))]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Real.sum_sqrt_mul_sqrt_le Finset.univ (fun s => hW s i) (fun s => hW s j)

private theorem cvqcPrivate7_sqrt_power (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    Real.sqrt (a ^ n) = Real.sqrt a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Real.sqrt_mul ha, ih, pow_succ']

/-- Section 13's complete sum over equatorial versus computational preparation
types. Each equatorial preparation introduces at most one two-term split. -/
theorem preparationTypeBudget_eq (j : ℕ) :
    (∑ e ∈ Finset.range (j + 1), (j.choose e : ℝ) * 2 ^ e * Real.sqrt ((8 : ℝ) ^ e * 2 ^ (j - e))) =
      (2 * Real.sqrt 8 + Real.sqrt 2) ^ j := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Real.sqrt_mul (by positivity), cvqcPrivate7_sqrt_power 8 (by norm_num), cvqcPrivate7_sqrt_power 2 (by norm_num), mul_pow]
  ring

theorem preparationTypeBudget_sq (j : ℕ) :
    (∑ e ∈ Finset.range (j + 1), (j.choose e : ℝ) * 2 ^ e * Real.sqrt ((8 : ℝ) ^ e * 2 ^ (j - e))) ^ 2 =
      (50 : ℝ) ^ j := by
  have hEight : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hConst : (2 * Real.sqrt 8 + Real.sqrt 2) ^ 2 = 50 := by
    rw [hEight, show 2 * (2 * Real.sqrt 2) + Real.sqrt 2 = 5 * Real.sqrt 2 by ring,
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [preparationTypeBudget_eq, ← pow_mul, mul_comm j 2, pow_mul, hConst]

/-- The actual prefactors of the low-defect expansion fit the conservative
coefficient budget used to choose the security parameters. -/
theorem preparationFullCoefficient_le (K d t : ℕ) :
    (2 : ℝ) ^ (t + 1) * (∑ j ∈ Finset.range d, (K.choose j : ℝ) * (2 ^ 9 * 2 * 50) ^ j) ≤
      (2 : ℝ) ^ (t + 1) * (∑ j ∈ Finset.range d, (K.choose j : ℝ) * 2 ^ (60 * j)) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) j

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceJointTicketLaw


set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.SourceMarkNativeTicket

open FiniteDyadicRounding
open scoped Classical

/-- The two separate physical comparators use independent fair tickets. -/
def nativeSourceTicketDraw (K d m : ℕ) (a : Fin m × Fin m) : Bool × Option SourceDefectFamily :=
  (decide (a.1.val < m*d/(2*K)),sourceDefectFamilyIndex.symm (sourceDefectFamilyTicket m a.2).1)

private theorem cvqcPrivate8_nativeMarkTicket_sum (m K d : ℕ) (hm : 0 < m) (hd : d ≤ K) (b : Bool) :
    (∑ x : Fin m, if decide (x.val < m*d/(2*K)) = b then (1 : ℝ)/m else 0) =
      law m (sourceMarkCoin ((d : ℝ)/(2*K))) false b := by
  let T := m*d/(2*K)
  have hT : T ≤ m := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (2*K)]
    exact Nat.mul_le_mul_left m (by omega)
  let chosen : Finset (Fin m) := Finset.univ.filter fun x => x.val < T
  have hCard : chosen.card = T := by
    change (Finset.univ.filter fun x : Fin m => x.val < T).card = T
    rw [← Fintype.card_subtype]
    let e : {x : Fin m // x.val < T} ≃ Fin T :=
      ⟨fun x => ⟨x.val.val,x.property⟩, fun x => ⟨⟨x.val,x.isLt.trans_le hT⟩,x.isLt⟩,
        fun x => Subtype.ext (Fin.ext rfl),fun x => Fin.ext rfl⟩
    rw [Fintype.card_congr e,Fintype.card_fin]
  have hTrue : (∑ x : Fin m, if x.val < T then (1 : ℝ)/m else 0) = (T : ℝ)/m := by
    rw [← Finset.sum_filter]
    change (∑ _ ∈ chosen, (1 : ℝ)/m) = _
    simp only [Finset.sum_const,hCard,nsmul_eq_mul,mul_one_div]
  have hSumTrue : (∑ x : Fin m, if decide (x.val < T) = true then (1 : ℝ)/m else 0) =
      law m (sourceMarkCoin ((d : ℝ)/(2*K))) false true := by
    simp only [decide_eq_true_eq,law,sourceMarkTicketCount_true]
    exact hTrue
  cases b with
  | true => exact hSumTrue
  | false =>
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hMass : (∑ x : Fin m, if decide (x.val < T) = false then (1 : ℝ)/m else 0) +
        (∑ x : Fin m, if decide (x.val < T) = true then (1 : ℝ)/m else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hAt (x : Fin m) :
          ((if decide (x.val < T) = false then (1 : ℝ)/m else 0) +
            if decide (x.val < T) = true then (1 : ℝ)/m else 0) = (1 : ℝ)/m := by
        cases decide (x.val < T) <;> simp
      simp only [hAt,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div,
        div_self hmR.ne']
    have hRate : (d : ℝ)/(2*K) ∈ Set.Icc 0 1 := by
      constructor
      · positivity
      by_cases hK : K = 0
      · simp [hK]
      · apply (div_le_one (by positivity : (0 : ℝ) < 2*(K : ℝ))).mpr
        have hdR : (d : ℝ) ≤ K := by exact_mod_cast hd
        linarith
    have hNorm := law_sum m hm (sourceMarkCoin ((d : ℝ)/(2*K))) false
      (sourceMarkCoin_nonneg _ hRate.1 hRate.2) (sourceMarkCoin_sum _)
    rw [Fintype.sum_bool] at hNorm
    rw [hSumTrue] at hMass
    linarith only [hMass,hNorm]

/-- Exact physical probability of both output banks at a retained slot. -/
theorem nativeSourceTicketDraw_mass (m K d : ℕ) (hm : 0 < m) (hd : d ≤ K)
    (pair : Bool × Option SourceDefectFamily) :
    (∑ a : Fin m × Fin m, if nativeSourceTicketDraw K d m a = pair then ((1 : ℝ)/m)^2 else 0) =
      law m (sourceMarkCoin ((d : ℝ)/(2*K))) false pair.1 * ((sourceDefectFamilyTicketCount m pair.2 : ℝ)/m) := by
  let mark (x : Fin m) := if decide (x.val < m*d/(2*K)) = pair.1 then (1 : ℝ)/m else 0
  let family (x : Fin m) := if sourceDefectFamilyIndex.symm (sourceDefectFamilyTicket m x).1 = pair.2 then
      (1 : ℝ)/m else 0
  have hAt (a : Fin m × Fin m) : (if nativeSourceTicketDraw K d m a = pair then ((1 : ℝ)/m)^2 else 0) =
      mark a.1 * family a.2 := by
    have hPair : nativeSourceTicketDraw K d m a = pair ↔
        decide (a.1.val < m*d/(2*K)) = pair.1 ∧
        sourceDefectFamilyIndex.symm (sourceDefectFamilyTicket m a.2).1 = pair.2 := by
      cases pair
      simp only [nativeSourceTicketDraw,Prod.mk.injEq]
    simp only [hPair,mark,family]
    by_cases hMark : decide (a.1.val < m*d/(2*K)) = pair.1 <;>
      by_cases hFamily : sourceDefectFamilyIndex.symm (sourceDefectFamilyTicket m a.2).1 = pair.2 <;>
      simp [hMark,hFamily,pow_two]
  simp only [hAt,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul]
  unfold mark family
  rw [cvqcPrivate8_nativeMarkTicket_sum _ _ _ hm hd,sourceDefectFamilyTicket_mass,← sourceDefectFamilyTicketCount_eq]

/-- The complete protected mark and family tape has the product law of
the original integer comparators. No normalization by an observed
outcome or by the source score is used here. -/
theorem nativeSourceTicketTape_mass (m K d : ℕ) (hm : 0 < m) (hd : d ≤ K)
    (tape : Fin K → Bool × Option SourceDefectFamily) :
    (∑ a : Fin K → Fin m × Fin m, if ∀ i, nativeSourceTicketDraw K d m (a i) = tape i then
      ((1 : ℝ)/m)^(2*K) else 0) =
      ∏ i, law m (sourceMarkCoin ((d : ℝ)/(2*K))) false (tape i).1 *
        ((sourceDefectFamilyTicketCount m (tape i).2 : ℝ)/m) := by
  let slot (i : Fin K) (a : Fin m × Fin m) :=
    if nativeSourceTicketDraw K d m a = tape i then ((1 : ℝ)/m)^2 else 0
  have hProduct (a : Fin K → Fin m × Fin m) : (∏ i, slot i (a i)) =
      if ∀ i, nativeSourceTicketDraw K d m (a i) = tape i then ((1 : ℝ)/m)^(2*K) else 0 := by
    simp only [slot,Fintype.prod_ite_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul]
  simp_rw [← hProduct]
  rw [← Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro i _
  exact nativeSourceTicketDraw_mass m K d hm hd (tape i)

end QSampVerif.SourceMarkNativeTicket

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SourceFreshMarks


set_option autoImplicit false

namespace QSampVerif

open scoped BigOperators

/-- A not-yet-used coordinate of an independent private tape factors out
of every weighted prefix experiment that is insensitive to that coordinate. -/
theorem independentTapeCoordinate_factor {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [Nonempty A] (j : I) (w g : A → ℝ) (f : (I → A) → ℝ)
    (hNorm : ∑ a, w a = 1)
    (hBlind : ∀ x y, (∀ i, i ≠ j → x i = y i) → f x = f y) :
    (∑ x : I → A, (∏ i, w (x i)) * f x * g (x j)) =
      (∑ a, w a * g a) * ∑ x : I → A, (∏ i, w (x i)) * f x := by
  classical
  let E := Equiv.piSplitAt j (fun _ : I => A)
  let a₀ := Classical.choice (inferInstance : Nonempty A)
  let rest := fun t : {i : I // i ≠ j} → A => (∏ i, w (t i)) * f (E.symm (a₀, t))
  have hValue (a : A) (t : {i : I // i ≠ j} → A) : E.symm (a, t) j = a :=
    congrArg Prod.fst (E.apply_symm_apply (a, t))
  have hOutside (a : A) (t : {i : I // i ≠ j} → A) (i : {i : I // i ≠ j}) :
      E.symm (a, t) i.val = t i :=
    congrFun (congrArg Prod.snd (E.apply_symm_apply (a, t))) i
  have hSplit (h : A → ℝ) :
      (∑ x : I → A, (∏ i, w (x i)) * f x * h (x j)) = (∑ a, w a * h a) * ∑ t, rest t := by
    let L (x : I → A) := (∏ i, w (x i)) * f x * h (x j)
    let R (p : A × ({i : I // i ≠ j} → A)) := (w p.1 * h p.1) * rest p.2
    have hReindex : (∑ x : I → A, L x) = ∑ p : A × ({i : I // i ≠ j} → A), R p := by
      symm
      refine Fintype.sum_equiv E.symm R L ?_
      rintro ⟨a, t⟩
      have hf : f (E.symm (a, t)) = f (E.symm (a₀, t)) := hBlind _ _ (fun i hi =>
        (hOutside a t ⟨i, hi⟩).trans (hOutside a₀ t ⟨i, hi⟩).symm)
      simp only [L, R, rest, Fintype.prod_eq_mul_prod_subtype_ne (fun i => w (E.symm (a, t) i)) j,
        hValue, hOutside, hf]
      ring
    change (∑ x, L x) = _
    rw [hReindex, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    change (∑ t, (w a * h a) * rest t) = _
    exact (Finset.mul_sum ..).symm
  rw [hSplit]
  have hBase := hSplit (fun _ => 1)
  simp only [mul_one, hNorm, one_mul] at hBase
  rw [hBase]

/-- Seeing the exact prefix counters cannot bias the next private mark,
provided the prefix never inspected that retained-position tape entry. -/
theorem sourceNextMark_factor {K nFamilies : ℕ}
    (coeff : Fin nFamilies → ℝ) (C r : ℝ) (j : Fin K)
    (prefixMass : (Fin K → Bool × Option (Fin nFamilies)) → ℝ)
    (hBlind : ∀ x y, (∀ i, i ≠ j → x i = y i) → prefixMass x = prefixMass y) :
    (∑ x : Fin K → Bool × Option (Fin nFamilies),
      (∏ i, sourceMarkLaw coeff C r (x i)) * prefixMass x * (if (x j).1 then 1 else 0)) =
        r * ∑ x : Fin K → Bool × Option (Fin nFamilies), (∏ i, sourceMarkLaw coeff C r (x i)) * prefixMass x := by
  have hMark : (∑ a : Bool × Option (Fin nFamilies), sourceMarkLaw coeff C r a * (if a.1 then 1 else 0)) = r := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [sourceMarkLaw, sourceMarkCoin, if_true, Bool.false_eq_true, if_false, mul_one, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [← Finset.mul_sum, sourceFamilyCoin_sum, mul_one]
  rw [independentTapeCoordinate_factor j (sourceMarkLaw coeff C r) (fun a => if a.1 then 1 else 0)
      prefixMass (sourceMarkLaw_sum coeff C r) hBlind, hMark]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapeAcceptanceFlag


set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

/-- The source phase guards, original Bell guard and original suffix
readout fit on one native acceptance flag with linear workspace. -/
def nativeSourceAcceptanceLayout {n : ℕ} (tests : List (Fin n × Bool)) :
    NativeLiteralMatch.Layout (n+(3+(tests.length+2))) where
  pattern := tests.map (fun t => (coreWire n (3+(tests.length+2)) t.1,t.2))
  target := packetWire n (3+(tests.length+2)) ⟨0,by omega⟩
  zero := packetWire n (3+(tests.length+2)) ⟨1,by omega⟩
  borrow := packetWire n (3+(tests.length+2)) ⟨2,by omega⟩
  flags := ⟨fun j => packetWire n (3+(tests.length+2)) ⟨3+j.val,by
      have h := j.isLt
      simp only [List.length_append,List.length_map,List.length_singleton] at h
      omega⟩,
    fun i j h => Fin.ext (by have hv := congrArg Fin.val ((packetWire n _).injective h); change 3+i.val = 3+j.val at hv; omega)⟩
  zero_ne_borrow := by intro h; have hv := congrArg Fin.val h; change n+1 = n+2 at hv; omega
  flags_ne_zero := by intro j h; have hv := congrArg Fin.val h; change n+(3+j.val) = n+1 at hv; omega
  flags_ne_borrow := by intro j h; have hv := congrArg Fin.val h; change n+(3+j.val) = n+2 at hv; omega
  data_ne_zero := by
    intro z hz h
    rcases List.mem_append.mp hz with hMain | hTarget
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hMain
      have hv := congrArg Fin.val h
      change t.1.val = n+1 at hv
      exact (Nat.not_le.mpr t.1.isLt) (by omega)
    · obtain rfl := List.mem_singleton.mp hTarget
      have hv := congrArg Fin.val h
      change n+0 = n+1 at hv
      omega
  data_ne_borrow := by
    intro z hz h
    rcases List.mem_append.mp hz with hMain | hTarget
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hMain
      have hv := congrArg Fin.val h
      change t.1.val = n+2 at hv
      exact (Nat.not_le.mpr t.1.isLt) (by omega)
    · obtain rfl := List.mem_singleton.mp hTarget
      have hv := congrArg Fin.val h
      change n+0 = n+2 at hv
      omega
  data_ne_flags := by
    intro z hz i h
    rcases List.mem_append.mp hz with hMain | hTarget
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hMain
      have hv := congrArg Fin.val h
      change t.1.val = n+(3+i.val) at hv
      exact (Nat.not_le.mpr t.1.isLt) (by omega)
    · obtain rfl := List.mem_singleton.mp hTarget
      have hv := congrArg Fin.val h
      change n+0 = n+(3+i.val) at hv
      omega
  pattern_ne_target := by
    intro z hz h
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
    have hv := congrArg Fin.val h
    change t.1.val = n+0 at hv
    exact (Nat.not_le.mpr t.1.isLt) (by omega)

theorem nativeSourceAcceptanceFlag_size {n : ℕ} (tests : List (Fin n × Bool)) :
    numInstr (NativeLiteralMatch.circuit (nativeSourceAcceptanceLayout tests)) ≤ 2+35*(126*(tests.length+1)+92) := by
  simpa only [nativeSourceAcceptanceLayout,List.length_map] using
    NativeLiteralMatch.circuit_numInstr_le (nativeSourceAcceptanceLayout tests)

/-- One final bit exactly measures the conjunction on an arbitrary
state, including entanglement with all previous response registers. -/
theorem nativeSourceAcceptanceFlag_event {n : ℕ} (tests : List (Fin n × Bool)) (ψ : QState n) :
    let work := 3+(tests.length+2)
    let L := nativeSourceAcceptanceLayout tests
    (∑ x : Qubits (n+work), if x L.target then
      ‖runLayered (NativeLiteralMatch.circuit L) (withPacket ψ (fun _ => false)) x‖^2 else 0) =
      ∑ x : Qubits n, if tests.all (fun t => x t.1 == t.2) then ‖ψ x‖^2 else 0 := by
  intro work L
  let e := coreWire n work
  let p := packetWire n work
  let t : Fin work := ⟨0,by omega⟩
  let one (j : Fin work) := decide (j = t)
  let check (x : Qubits n) := tests.all (fun t => x t.1 == t.2)
  have hPattern (x : Qubits (n+work)) : NativeLiteralMatch.patternMatches L x = check (x ∘ e) := by
    change ((tests.map (fun z => (e z.1,z.2))).all fun z => x z.1 == z.2) = _
    rw [List.all_map]
    rfl
  have hClean (x : Qubits (n+work)) (hx : NativeLiteralMatch.dirty L x) :
      withPacket ψ (fun _ : Fin work => false) x = 0 := by
    apply if_neg
    intro h
    rcases hx with hz | ⟨j,hj⟩
    · exact Bool.noConfusion (hz.symm.trans (congrFun h ⟨1,by omega⟩))
    · exact Bool.noConfusion (hj.symm.trans (congrFun h ⟨3+j.val,by
        have hj := j.isLt
        simp only [L,nativeSourceAcceptanceLayout,List.length_append,List.length_map,List.length_singleton] at hj
        omega⟩))
  calc
    _ = ∑ x : Qubits (n+work), if check (x ∘ e) then ‖withPacket ψ one x‖^2 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      have hRun := NativeLiteralMatch.run_circuit L (withPacket ψ (fun _ : Fin work => false)) hClean x
      rw [hRun,hPattern]
      change (if x (p t) then ‖withPacket ψ (fun _ : Fin work => false)
        (Function.update x (p t) (xor (x (p t)) (check (x ∘ e))))‖^2 else 0) = _
      by_cases hFire : check (x ∘ e) = true
      · rw [if_pos hFire,hFire]
        cases ht : x (p t) with
        | false =>
          simp only [Bool.false_eq_true,if_false]
          rw [show withPacket ψ one x = 0 from if_neg (fun h => by
            have hv := congrFun h t
            simp [p,ht,one] at hv),norm_zero,zero_pow (by decide : 2 ≠ 0)]
        | true =>
          simp only [Bool.true_xor,Bool.not_true,if_true]
          have hRead : Function.update x (p t) false ∘ e = x ∘ e := by
            funext j
            apply Function.update_of_ne
            intro he
            have hv := congrArg Fin.val he
            change j.val = n+t.val at hv
            exact (Nat.not_le.mpr j.isLt) (by omega)
          have hBank : Function.update x (p t) false ∘ p = (fun _ => false) ↔ x ∘ p = one := by
            constructor
            · intro h
              funext j
              by_cases hj : j = t
              · subst j
                simp only [Function.comp_apply,ht,one,decide_true]
              · have hv : Function.update x (p t) false (p j) = false := congrFun h j
                rw [Function.update_of_ne (fun he => hj (p.injective he))] at hv
                exact hv.trans (decide_eq_false hj).symm
            · intro h
              funext j
              by_cases hj : j = t
              · subst j
                exact Function.update_self _ _ _
              · exact (Function.update_of_ne (fun he => hj (p.injective he)) false x).trans
                  ((congrFun h j).trans (decide_eq_false hj))
          change ‖if Function.update x (p t) false ∘ p = (fun _ => false) then
            ψ (Function.update x (p t) false ∘ e) else 0‖^2 = ‖if x ∘ p = one then ψ (x ∘ e) else 0‖^2
          exact congrArg (fun z : ℂ => ‖z‖^2) (if_congr hBank (congrArg ψ hRead) rfl)
      · have hNo : check (x ∘ e) = false := Bool.eq_false_of_not_eq_true hFire
        simp only [hNo,Bool.xor_false,Function.update_eq_self,Bool.false_eq_true,if_false]
        split
        · next ht =>
          rw [show withPacket ψ (fun _ : Fin work => false) x = 0 from
            if_neg (fun h => Bool.noConfusion (ht.symm.trans (congrFun h t))),norm_zero,zero_pow (by decide : 2 ≠ 0)]
        · rfl
    _ = _ := withPacket_event ψ one check

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SourceMinorityDecay


set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif

private theorem cvqcPrivate11_log_mark_complement (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1/2) :
    -Real.log (1-r) ≤ 2*r*Real.log 2 := by
  have hConc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1/2 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show 0 ≤ 2*r by positivity) (show 0 ≤ 1-2*r by linarith)
    (show 2*r+(1-2*r) = 1 by ring)
  simp only [smul_eq_mul,Real.log_one,mul_zero,add_zero] at hConc
  rw [show 2*r*(1/2)+(1-2*r)*1 = 1-r by ring,
    show (1/2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,Real.log_inv] at hConc
  linarith only [hConc]

private theorem cvqcPrivate11_minority_log_exponent_lt :
    (101/100 : ℝ) + Real.log 2 + 256*((8-5*Real.sqrt 2)/2)*Real.log (24/25) < -(315/100) := by
  have hLogLower : (2/49 : ℝ) ≤ Real.log (25/24) := by
    have h := Real.le_log_one_add_of_nonneg (show 0 ≤ (1/24 : ℝ) by norm_num)
    norm_num at h ⊢
    exact h
  have hSqrt : Real.sqrt 2 ≤ (1.414214 : ℝ) := by
    have hs := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
    nlinarith only [hs,Real.sqrt_nonneg 2,
      sq_nonneg (Real.sqrt 2 - 1.414214),
      mul_nonneg (Real.sqrt_nonneg 2) (show 0 ≤ (1.414214 : ℝ) by norm_num)]
  have hAlpha : (8-5*(1.414214 : ℝ))/2 ≤ (8-5*Real.sqrt 2)/2 := by linarith
  have hProd := mul_le_mul hAlpha hLogLower (by norm_num : (0 : ℝ) ≤ 2/49)
    (hAlpha.trans' (by norm_num : (0 : ℝ) ≤ (8-5*1.414214)/2))
  rw [show (24/25 : ℝ) = ((25/24 : ℝ))⁻¹ by norm_num,Real.log_inv]
  linarith only [Real.log_two_lt_d9,hProd]

/-- The majority-alignment remainder has the paper's negative linear
exponent with the actual degree-eight graph expansion constant. -/
theorem sourceMinority_parameter_bound (K d : ℕ) (hd : 0 < d) (hdK : d ≤ K) (H : ℝ)
    (hH : H ≤ (101/100 : ℝ)*d) :
    let α := (8-5*Real.sqrt 2)/2
    let r : ℝ := d / (2*K)
    (24/25 : ℝ) ^ (α*(256*(d : ℝ))) * ((1-r)^K)⁻¹ * Real.exp H <
      Real.exp (-(315/100 : ℝ)*d) := by
  intro α r
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hK : (0 : ℝ) < K := by exact_mod_cast hd.trans_le hdK
  have hDK : (d : ℝ) ≤ K := by exact_mod_cast hdK
  have hr : 0 ≤ r := by unfold r; positivity
  have hrHalf : r ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < (2 : ℝ)*K)).mpr (by linarith)
  have hRound : (K : ℝ) * (2*r) = d := by unfold r; field_simp
  have hTail := mul_le_mul_of_nonneg_left (cvqcPrivate11_log_mark_complement r hr hrHalf) hK.le
  have hTail' : -(K : ℝ) * Real.log (1-r) ≤ d * Real.log 2 := by
    calc
      _ = (K : ℝ) * (-Real.log (1-r)) := by ring
      _ ≤ (K : ℝ) * (2*r*Real.log 2) := hTail
      _ = _ := by rw [← mul_assoc,hRound]
  have hPower : ((1-r)^K)⁻¹ = Real.exp (-(K : ℝ) * Real.log (1-r)) := by
    rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (sub_pos.mpr (by linarith : r < 1))]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 24/25),hPower,← Real.exp_add,← Real.exp_add]
  apply Real.exp_lt_exp.mpr
  have hBase := mul_lt_mul_of_pos_right cvqcPrivate11_minority_log_exponent_lt hD
  change ((101/100 : ℝ) + Real.log 2 + 256*α*Real.log (24/25)) * d < _ at hBase
  nlinarith only [hBase,hTail',hH]

/-- The extra factor for exempting edges adjacent to defective sites
is dominated by the mark budget, even before summing mark counts. -/
theorem sourceMinority_mark_ratio_le (r : ℝ) (hr : 0 ≤ r) :
    ((1-r)*(25/24 : ℝ)^8)/64 ≤ 1 := by
  have hBase : (25/24 : ℝ)^8 ≤ 64 := by norm_num
  apply (div_le_one (by norm_num : (0 : ℝ) < 64)).mpr
  exact (mul_le_of_le_one_left (by positivity) (by linarith : 1-r ≤ 1)).trans hBase

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SourcePhaseCharacters


set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif

open QAlgorithms
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate12_Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)

/-- Explicit characters for the actual equatorial phase coordinates and
computational X-key coordinates of the designated source sites. -/
def sourcePhaseCharacter {e z : ℕ} (ν : cvqcPrivate12_Labels e z) : AddChar (cvqcPrivate12_Labels e z) ℂ where
  toFun y := (∏ j, equatorCharacter (ν.1 j) (y.1 j)) * ∏ j, PauliBinary.sign (ν.2 j * y.2 j)
  map_zero_eq_one' := by simp [equatorCharacter]
  map_add_eq_mul' a b := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add, equatorCharacter_add,PauliBinary.sign_add,
      Finset.prod_mul_distrib]
    ring

private theorem cvqcPrivate12_eighthRoot_isPrimitive : IsPrimitiveRoot eighthRoot 8 := by
  unfold eighthRoot
  convert Complex.isPrimitiveRoot_exp 8 (by norm_num) using 1
  congr 1
  norm_num
  ring

private theorem cvqcPrivate12_equatorCharacter_atOne_injective : Function.Injective (fun a : ZMod 8 => equatorCharacter a 1) := by
  intro a b h
  simp only [equatorCharacter,mul_one] at h
  exact ZMod.val_injective 8 (cvqcPrivate12_eighthRoot_isPrimitive.pow_inj a.val_lt b.val_lt h)

private theorem cvqcPrivate12_sign_injective : Function.Injective PauliBinary.sign := by
  intro a b h
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl|rfl <;>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) b with rfl|rfl
  · rfl
  · have hNe : (1 : ℂ) = -1 := by simpa [PauliBinary.sign] using h
    norm_num at hNe
  · have hNe : (-1 : ℂ) = 1 := by simpa [PauliBinary.sign] using h
    norm_num at hNe
  · rfl

private theorem cvqcPrivate12_sourcePhaseCharacter_atEquator {e z : ℕ} (ν : cvqcPrivate12_Labels e z) (i : Fin e) :
    sourcePhaseCharacter ν (Pi.single i 1,0) = equatorCharacter (ν.1 i) 1 := by
  change ((∏ j, equatorCharacter (ν.1 j) ((Pi.single i 1 : Fin e → ZMod 8) j)) *
    ∏ j, PauliBinary.sign (ν.2 j * ((0 : Fin z → ZMod 2) j))) = _
  simp only [Pi.zero_apply,mul_zero,PauliBinary.sign_zero,Finset.prod_const_one,mul_one]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj,equatorCharacter]
  · simp

private theorem cvqcPrivate12_sourcePhaseCharacter_atBasis {e z : ℕ} (ν : cvqcPrivate12_Labels e z) (i : Fin z) :
    sourcePhaseCharacter ν (0,Pi.single i 1) = PauliBinary.sign (ν.2 i) := by
  change ((∏ j, equatorCharacter (ν.1 j) ((0 : Fin e → ZMod 8) j)) *
    ∏ j, PauliBinary.sign (ν.2 j * ((Pi.single i 1 : Fin z → ZMod 2) j))) = _
  simp only [Pi.zero_apply,equatorCharacter,mul_zero,ZMod.val_zero,pow_zero,Finset.prod_const_one,one_mul]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj,PauliBinary.sign]
  · simp

/-- Every character in the physical source Fourier inversion has one
frequency per designated local input. This is an exact parametrization
of all characters, including empty groups of either preparation type. -/
def sourcePhaseCharacterEquiv (e z : ℕ) : cvqcPrivate12_Labels e z ≃ AddChar (cvqcPrivate12_Labels e z) ℂ :=
  Equiv.ofBijective sourcePhaseCharacter <| (Fintype.bijective_iff_injective_and_card _).2 ⟨by
    intro a b h
    apply Prod.ext
    · funext i
      have hEval := congrArg (fun χ : AddChar (cvqcPrivate12_Labels e z) ℂ => χ (Pi.single i 1,0)) h
      simpa only [cvqcPrivate12_sourcePhaseCharacter_atEquator] using cvqcPrivate12_equatorCharacter_atOne_injective (by simpa only [cvqcPrivate12_sourcePhaseCharacter_atEquator] using hEval)
    · funext i
      have hEval := congrArg (fun χ : AddChar (cvqcPrivate12_Labels e z) ℂ => χ (0,Pi.single i 1)) h
      exact cvqcPrivate12_sign_injective (by simpa only [cvqcPrivate12_sourcePhaseCharacter_atBasis] using hEval),
    (AddChar.card_eq (α := cvqcPrivate12_Labels e z)).symm⟩

/-- The exact source Fourier inverse, now indexed by sitewise characters.
The consumed local phase can therefore be moved independently on each
of the designated equatorial and computational sites. -/
theorem sourcePhaseFourier_inversion {e z : ℕ} {A B : Type*}
    (K : cvqcPrivate12_Labels e z → Matrix B A ℂ) (y : cvqcPrivate12_Labels e z) :
    K y = ∑ ν : cvqcPrivate12_Labels e z, sourcePhaseCharacter ν y • instrumentFourierCoeff K (sourcePhaseCharacter ν) := by
  rw [instrumentFourier_inversion K y]
  exact ((sourcePhaseCharacterEquiv e z).sum_comp (fun χ => χ y • instrumentFourierCoeff K χ)).symm

theorem sourcePhaseCharacter_card (e z : ℕ) : Fintype.card (cvqcPrivate12_Labels e z) = 8^e * 2^z := by
  simp [cvqcPrivate12_Labels]

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SourcePhysicalCoefficientBudget


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Classical

noncomputable section

abbrev SourcePhysicalTypeLabels {j : ℕ} (equatorial : Finset (Fin j)) :=
  (Fin equatorial.card → ZMod 8) × (Fin (j - equatorial.card) → ZMod 2)

private theorem cvqcPrivate13_sum_eachSourceType (j : ℕ) :
    (∑ a : Finset (Fin j), (2 : ℝ)^a.card * Real.sqrt ((8 : ℝ)^a.card * (2 : ℝ)^(j-a.card))) =
      (2 * Real.sqrt 8 + Real.sqrt 2)^j := by
  let f (e : ℕ) : ℝ := (2 : ℝ)^e * Real.sqrt ((8 : ℝ)^e * (2 : ℝ)^(j-e))
  have hUniv : (Finset.univ : Finset (Finset (Fin j))) = (Finset.univ : Finset (Fin j)).powerset := by
    ext x
    simp
  change (∑ a : Finset (Fin j), f a.card) = _
  rw [hUniv,Finset.sum_powerset]
  simp only [Finset.sum_powersetCard,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simpa only [f,mul_assoc] using preparationTypeBudget_eq j

/-- The common row-history reference weights can vary with the selected
local Fourier component and the type of each defective preparation.
Only equatorial sites have a two-way split, giving the square-root
coefficient budget `50^j` from the actual component index sets. -/
theorem sourcePhysicalTypeCoefficientBudget {j : ℕ}
    (reference : (a : Finset (Fin j)) → (Fin a.card → Bool) → SourcePhysicalTypeLabels a → ℝ)
    (hNonneg : ∀ a v χ, 0 ≤ reference a v χ)
    (hBudget : ∀ a v, ∑ χ : SourcePhysicalTypeLabels a, reference a v χ ≤ 1) :
    (∑ a : Finset (Fin j), ∑ v : Fin a.card → Bool, ∑ χ : SourcePhysicalTypeLabels a, Real.sqrt (reference a v χ))^2 ≤
      (50 : ℝ)^j := by
  have hOne (a : Finset (Fin j)) (v : Fin a.card → Bool) :
      ∑ χ : SourcePhysicalTypeLabels a, Real.sqrt (reference a v χ) ≤
        Real.sqrt ((8 : ℝ)^a.card * (2 : ℝ)^(j-a.card)) := by
    have hCauchy := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (SourcePhysicalTypeLabels a))
      (hNonneg a v) (fun _ => zero_le_one (α := ℝ))
    simp only [Real.sqrt_one,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hCauchy
    have hCard : ((Fintype.card (SourcePhysicalTypeLabels a) : ℕ) : ℝ) = (8 : ℝ)^a.card * (2 : ℝ)^(j-a.card) := by
      rw [sourcePhaseCharacter_card]
      push_cast
      rfl
    rw [hCard] at hCauchy
    refine hCauchy.trans ?_
    simpa only [Real.sqrt_one,one_mul] using
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hBudget a v)) (Real.sqrt_nonneg _)
  have hTotal : (∑ a : Finset (Fin j), ∑ v : Fin a.card → Bool, ∑ χ : SourcePhysicalTypeLabels a, Real.sqrt (reference a v χ)) ≤
      (2 * Real.sqrt 8 + Real.sqrt 2)^j := by
    rw [← cvqcPrivate13_sum_eachSourceType]
    apply Finset.sum_le_sum
    intro a _
    calc
      _ ≤ ∑ _ : Fin a.card → Bool, Real.sqrt ((8 : ℝ)^a.card * (2 : ℝ)^(j-a.card)) :=
        Finset.sum_le_sum (fun v _ => hOne a v)
      _ = _ := by simp
  have hPos : 0 ≤ ∑ a : Finset (Fin j), ∑ v : Fin a.card → Bool,
      ∑ χ : SourcePhysicalTypeLabels a, Real.sqrt (reference a v χ) := by positivity
  apply (pow_le_pow_left₀ hPos hTotal 2).trans_eq
  rw [← preparationTypeBudget_eq,preparationTypeBudget_sq]

/-- The low expansion's coefficient budget uses the literal choices of
defective positions, real or ideal substitutions, nine-bit records,
majority groups and the padded minority-Pauli list. Combining the two
conjugation sign groups is covered by the supplied per-branch bound. -/
theorem sourcePhysicalLowCoefficientBudget (K d t : ℕ)
    (weight : (j : ℕ) → Finset (Fin K) → Bool → (Fin t → Fin 4) → (Fin j → Bool) → (Fin j → Qubits 9) → Bool → ℝ)
    (hWeight : ∀ j s b q truth answers, (∑ sign : Bool, weight j s b q truth answers sign) ≤ (50 : ℝ)^j) :
    (∑ j ∈ Finset.range d, ((2 : ℝ)^t / (4 : ℝ)^t) *
      ∑ s ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ b : Bool, ∑ q : Fin t → Fin 4,
        ∑ truth : Fin j → Bool, ∑ answers : Fin j → Qubits 9, ∑ sign : Bool, weight j s b q truth answers sign) ≤
      (2 : ℝ) ^ (t + 1) * ∑ j ∈ Finset.range d, (K.choose j : ℝ) * 2 ^ (60 * j) := by
  let scale := (2 : ℝ)^t / (4 : ℝ)^t
  have hScale : 0 ≤ scale := by dsimp [scale]; positivity
  calc
    _ ≤ ∑ j ∈ Finset.range d, scale *
       ∑ _ ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ _ : Bool, ∑ _ : Fin t → Fin 4,
         ∑ _ : Fin j → Bool, ∑ _ : Fin j → Qubits 9, (50 : ℝ)^j := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ hScale
      exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun q _ =>
        Finset.sum_le_sum fun truth _ => Finset.sum_le_sum fun answers _ => hWeight j s b q truth answers
    _ = (2 : ℝ)^(t+1) * ∑ j ∈ Finset.range d, (K.choose j : ℝ) * (2^9 * 2 * 50)^j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
        Finset.card_powersetCard,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      change scale * (↑(K.choose j) * (2 * (4^t * (2^j * ((2^9)^j * (50 : ℝ)^j))))) = _
      have hBase : ((2 : ℝ)^9 * 2 * 50)^j = ((2 : ℝ)^9)^j * 2^j * 50^j := by
        simp only [mul_pow]
      rw [hBase,pow_succ]
      dsimp only [scale]
      field_simp
      ring
    _ ≤ _ := preparationFullCoefficient_le K d t

/-- The canonical signed source families and fixed marked replies
can stay explicit through the physical Fourier expansion. Their
coefficients remain within the stated coarse output budget. -/
theorem sourcePhysicalCanonicalFamilyCoefficientBudget (K d t : ℕ)
    (weight : (j : ℕ) → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (Fin j → Bool) → (Fin j → Qubits 9) → Bool → ℝ)
    (hWeight : ∀ j, j < d → ∀ (T : Finset (Fin K)), T.card = j →
      ∀ f b q truth answers, (∑ sign : Bool, weight j T f b q truth answers sign) ≤ (100 : ℝ)^j) :
    (∑ j ∈ Finset.range d, ((2 : ℝ)^t / (4 : ℝ)^t) *
      ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ b : Bool, ∑ q : Fin t → Fin 4,
        ∑ truth : Fin j → Bool, ∑ answers : Fin j → Qubits 9, ∑ f : ↥T → SourceDefectFamily,
          |∏ i : ↥T, sourceDefectCoefficient (f i)| * ∑ sign : Bool, weight j T f b q truth answers sign) ≤
      (2 : ℝ)^(t+1) * ∑ j ∈ Finset.range d, (K.choose j : ℝ) * 2^(60*j) := by
  let scale := (2 : ℝ)^t / (4 : ℝ)^t
  have hScale : 0 ≤ scale := by unfold scale; positivity
  have hFamily (T : Finset (Fin K)) : (∑ f : ↥T → SourceDefectFamily,
      |∏ i : ↥T, sourceDefectCoefficient (f i)|) = 63^T.card := by
    simp_rw [Finset.abs_prod]
    rw [← Fintype.prod_sum (fun (_ : ↥T) f => |sourceDefectCoefficient f|)]
    simp only [sourceDefectCoefficient_sum_abs,Finset.prod_const,Finset.card_univ,Fintype.card_coe]
  calc
    _ ≤ ∑ j ∈ Finset.range d, scale *
        ∑ _ ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ _ : Bool, ∑ _ : Fin t → Fin 4,
          ∑ _ : Fin j → Bool, ∑ _ : Fin j → Qubits 9, (63 : ℝ)^j*(100 : ℝ)^j := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ hScale
      apply Finset.sum_le_sum
      intro T hT
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro q _
      apply Finset.sum_le_sum
      intro truth _
      apply Finset.sum_le_sum
      intro answers _
      have hCard := (Finset.mem_powersetCard.mp hT).2
      calc
        _ ≤ ∑ f : ↥T → SourceDefectFamily, |∏ i : ↥T, sourceDefectCoefficient (f i)| * (100 : ℝ)^j :=
          Finset.sum_le_sum fun f _ =>
            mul_le_mul_of_nonneg_left (hWeight j (Finset.mem_range.mp hj) T hCard f b q truth answers) (abs_nonneg _)
        _ = _ := by rw [← Finset.sum_mul,hFamily,hCard]
    _ = (2 : ℝ)^(t+1) * ∑ j ∈ Finset.range d, (K.choose j : ℝ) * (2^9*2*63*100)^j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
        Finset.card_powersetCard,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      have hBase : ((2 : ℝ)^9*2*63*100)^j = ((2 : ℝ)^9)^j * 2^j * 63^j * 100^j := by
        simp only [mul_pow]
      rw [hBase,pow_succ]
      dsimp only [scale]
      field_simp
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j _
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by norm_num) j) (by positivity)

end

end QSampVerif

end


