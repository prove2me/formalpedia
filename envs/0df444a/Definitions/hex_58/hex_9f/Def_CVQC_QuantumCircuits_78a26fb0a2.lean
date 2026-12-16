-- Prove2me | Definitions.hex_58.hex_9f.Def_CVQC_QuantumCircuits_78a26fb0a2
-- name    : CVQC_QuantumCircuits_78a26fb0a2
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T16:44:22.180181+00:00
-- url     : https://prove2.me/theorems/589fdced-e215-52e4-a9f1-0d90badaf050
-- title:
--   Compiled output distributions and finite signed-output bounds
-- statement:
--   The native output comparison accounts for both acceptance and rejection in a law on optional strings. This bundle proves transfer estimates for compiled honest and adversarial output, and develops finite chronological sums and common mass envelopes used to aggregate readout estimates.
--
--   Lean source files are [Lem_QSampVerif_CompiledOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CompiledOutput.lean), [Lem_QSampVerif_FinalBounds](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_FinalBounds.lean), [Lem_QSampVerif_NativeReportOnlyTail](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeReportOnlyTail.lean), [Lem_QSampVerif_NativeFourFiniteChronology](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourFiniteChronology.lean), [Lem_QSampVerif_FiniteCommonEnvelope](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_FiniteCommonEnvelope.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CompiledOutput.lean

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

import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_86.hex_b3.Def_CVQC_QuantumCircuits_d5ded99746
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Complex.BigOperators


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CompiledOutput


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity

/-- Add a rejection atom to a law on accepted strings. -/
def sampleOrRejectLaw (q : Str → ℝ) (reject : ℝ) : Option Str → ℝ
  | none => reject
  | some s => (1 - reject) * q s

theorem sampleOrRejectLaw_hasSum (q : Str → ℝ) (hq : HasSum q 1) (reject : ℝ) :
    HasSum (sampleOrRejectLaw q reject) 1 := by
  have h := hasSum_option_real (sampleOrRejectLaw q reject) (hq.mul_left (1 - reject))
  simpa only [sampleOrRejectLaw, mul_one, sub_add_cancel] using h

private theorem cvqcPrivate1_tvDist_sampleOrRejectLaw_change_reject (q : Str → ℝ) (hq : HasSum q 1)
    (hq₀ : ∀ s, 0 ≤ q s) (r t : ℝ) :
    tvDist (sampleOrRejectLaw q r) (sampleOrRejectLaw q t) = |r - t| := by
  let d (z : Option Str) := |sampleOrRejectLaw q r z - sampleOrRejectLaw q t z|
  have hPoint (s : Str) : d (some s) = |r - t| * q s := by
    simp only [d, sampleOrRejectLaw, ← sub_mul, show 1 - r - (1 - t) = -(r - t) by ring,
      abs_mul, abs_neg, abs_of_nonneg (hq₀ s)]
  have hSum : HasSum d (|r - t| + |r - t|) := by
    change HasSum d (|r - t| + d none)
    apply hasSum_option_real
    simpa only [hPoint, mul_one] using hq.mul_left |r - t|
  change (1 / 2 : ℝ) * (∑' z, d z) = _
  rw [hSum.tsum_eq]
  ring

private theorem cvqcPrivate1_tvDist_sampleOrRejectLaw_change_target (q p : Str → ℝ) (r : ℝ) :
    tvDist (sampleOrRejectLaw q r) (sampleOrRejectLaw p r) =
      |1 - r| * tvDist (sampleOrRejectLaw q 0) (sampleOrRejectLaw p 0) := by
  have hPoint (z : Option Str) : |sampleOrRejectLaw q r z - sampleOrRejectLaw p r z| =
      |1 - r| * |sampleOrRejectLaw q 0 z - sampleOrRejectLaw p 0 z| := by
    cases z <;> simp [sampleOrRejectLaw, ← mul_sub, abs_mul]
  unfold tvDist
  simp only [hPoint, tsum_mul_left]
  ring

private theorem cvqcPrivate1_tvDist_triangle_distributions {μ ν ξ : Option Str → ℝ}
    (hμ : Summable μ) (hν : Summable ν) (hξ : Summable ξ) :
    tvDist μ ξ ≤ tvDist μ ν + tvDist ν ξ := by
  have hLeft := (hμ.sub hν).abs
  have hRight := (hν.sub hξ).abs
  unfold tvDist
  rw [← mul_add, ← hLeft.tsum_add hRight]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (hμ.sub hξ).abs.tsum_le_tsum
    (fun z => abs_sub_le (μ z) (ν z) (ξ z)) (hLeft.add hRight)

/-- The native simulator may return a distribution supplied by a real circuit and
classical readout. This estimate transfers its soundness to the pinned target without
requiring a second circuit description for the compiled distribution. -/
theorem compiledOutput_soundness_le (D : QDistinguisher) (V : ClassicalVerifier) (P : Prover)
    (lam : ℕ) (C : TargetCircuit) (compiled : Str → ℝ) (hCompiled : HasSum compiled 1)
    (hCompiled₀ : ∀ s, 0 ≤ compiled s) (ν : Option Str → ℝ) (hν : HasSum ν 1) :
    advantage D (outDist V P lam C) (idealDist V P lam C) ≤
      advantage D ν (sampleOrRejectLaw compiled (ν none)) +
        2 * tvDist (outDist V P lam C) ν +
        tvDist (sampleOrRejectLaw compiled 0) C.pushSome := by
  let μ := outDist V P lam C
  let r := μ none
  let p := fun s => C.pushSome (some s)
  have hp : HasSum p 1 := C.pushSome_hasSum_some
  have hμ : HasSum μ 1 := outDist_hasSum V P lam C
  have hReject : r ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨outDist_nonneg V P lam C none, ?_⟩
    change outDist V P lam C none ≤ 1
    linarith [(acceptProb_bounds V P lam C).1, acceptProb_add_reject V P lam C]
  have hPure : sampleOrRejectLaw p 0 = C.pushSome := by
    funext z
    cases z <;> simp [sampleOrRejectLaw, TargetCircuit.pushSome, p]
  have hIdeal : sampleOrRejectLaw p r = idealDist V P lam C := by
    rw [idealDist_eq_resampledDist]
    rfl
  let distance (law : Option Str → ℝ) := ∑' z, law z * D.accept z
  have hReal : |distance μ - distance ν| ≤ tvDist μ ν := advantage_le_tvDist D hμ hν
  have hRes : |distance (sampleOrRejectLaw compiled (ν none)) - distance (sampleOrRejectLaw compiled r)| ≤
      tvDist μ ν := by
    refine (advantage_le_tvDist D (sampleOrRejectLaw_hasSum _ hCompiled _)
      (sampleOrRejectLaw_hasSum _ hCompiled _)).trans ?_
    rw [cvqcPrivate1_tvDist_sampleOrRejectLaw_change_reject compiled hCompiled hCompiled₀, abs_sub_comm]
    exact abs_reject_sub_le_tvDist hμ hν
  have hComp : |distance (sampleOrRejectLaw compiled r) - distance (sampleOrRejectLaw p r)| ≤
      tvDist (sampleOrRejectLaw compiled 0) C.pushSome := by
    refine (advantage_le_tvDist D (sampleOrRejectLaw_hasSum _ hCompiled _)
      (sampleOrRejectLaw_hasSum _ hp _)).trans ?_
    rw [cvqcPrivate1_tvDist_sampleOrRejectLaw_change_target, hPure, abs_of_nonneg (sub_nonneg.mpr hReject.2)]
    exact mul_le_of_le_one_left (by unfold tvDist; positivity) (by linarith [hReject.1])
  rw [← hIdeal]
  change |distance μ - distance (sampleOrRejectLaw p r)| ≤ _
  have hFirst := abs_sub_le (distance μ) (distance ν) (distance (sampleOrRejectLaw p r))
  have hMid := abs_sub_le (distance ν) (distance (sampleOrRejectLaw compiled (ν none)))
    (distance (sampleOrRejectLaw p r))
  have hEnd := abs_sub_le (distance (sampleOrRejectLaw compiled (ν none)))
    (distance (sampleOrRejectLaw compiled r)) (distance (sampleOrRejectLaw p r))
  change _ ≤ |distance ν - distance (sampleOrRejectLaw compiled (ν none))| + _ + _
  linarith

/-- Transfer honest rejection and output error from the native analysis to the implemented
protocol. The compiled sampling law is supplied independently of its encoding. -/
theorem compiledOutput_correctness_le (V : ClassicalVerifier) (P : Prover)
    (lam : ℕ) (C : TargetCircuit) (compiled : Str → ℝ) (hCompiled : HasSum compiled 1)
    (ν : Option Str → ℝ) (hν : HasSum ν 1) :
    let μ := outDist V P lam C
    μ none ≤ ν none + tvDist μ ν ∧
    tvDist μ C.pushSome ≤ tvDist μ ν + tvDist ν (sampleOrRejectLaw compiled 0) +
      tvDist (sampleOrRejectLaw compiled 0) C.pushSome := by
  dsimp only
  have hμ := outDist_hasSum V P lam C
  constructor
  · have h := abs_reject_sub_le_tvDist hμ hν
    linarith [le_abs_self (outDist V P lam C none - ν none)]
  · have hC := (sampleOrRejectLaw_hasSum compiled hCompiled 0).summable
    have hTarget := C.pushSome_hasSum.summable
    have h1 := cvqcPrivate1_tvDist_triangle_distributions hμ.summable hν.summable hTarget
    have h2 := cvqcPrivate1_tvDist_triangle_distributions hν.summable hC hTarget
    linarith

/-- Section 14's final error budget. A verified honest prover and verifier in the
published models can use any exact-coin comparison experiment and any compiled law
with the displayed error rates. The final exponent is common to correctness and to
all prover and distinguisher polynomials. -/
theorem finalProtocol_of_compiled_bounds
    (V : ClassicalVerifier) (Pstar : ℕ → TargetCircuit → Prover)
    (hV : V.IsPPT) (hP : IsQPTProver Pstar)
    (compiled : ℕ → TargetCircuit → Str → ℝ)
    (ν : Prover → ℕ → TargetCircuit → Option Str → ℝ)
    (hCompiled : ∀ lam C, C.Valid → HasSum (compiled lam C) 1 ∧ ∀ s, 0 ≤ compiled lam C s)
    (hNativeHonest : ∃ lam₀ : ℕ, ∀ lam C, lam₀ ≤ lam → C.Valid →
      let ε := Real.exp (-(protocolScale lam C.encode.length : ℝ))
      let experiment := ν (Pstar lam C) lam C
      HasSum experiment 1 ∧ experiment none ≤ ε ∧
        tvDist experiment (sampleOrRejectLaw (compiled lam C) 0) ≤ ε ∧
        tvDist (outDist V (Pstar lam C) lam C) experiment ≤ ε ∧
        tvDist (sampleOrRejectLaw (compiled lam C) 0) C.pushSome ≤ ε)
    (hNativeSound : ∀ q : Polynomial ℕ, ∃ lam₀ : ℕ, ∀ lam C, lam₀ ≤ lam → C.Valid →
      ∀ P : Prover, P.size ≤ q.eval (lam + C.encode.length) →
      ∀ D : QDistinguisher, D.size ≤ q.eval (lam + C.encode.length) →
        let ε := Real.exp (-(protocolScale lam C.encode.length : ℝ))
        let experiment := ν P lam C
        HasSum experiment 1 ∧
          advantage D experiment (sampleOrRejectLaw (compiled lam C) (experiment none)) ≤ ε ∧
          tvDist (outDist V P lam C) experiment ≤ ε ∧
          tvDist (sampleOrRejectLaw (compiled lam C) 0) C.pushSome ≤ ε) :
    ∃ (V' : ClassicalVerifier) (P' : ℕ → TargetCircuit → Prover) (c : ℝ),
      V'.IsPPT ∧ IsQPTProver P' ∧ 0 < c ∧
      (∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        outDist V' (P' lam C) lam C none ≤ Real.exp (-(c * lam)) ∧
        tvDist (outDist V' (P' lam C) lam C) C.pushSome ≤ Real.exp (-(c * lam))) ∧
      (∀ q : Polynomial ℕ, ∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        ∀ P : Prover, P.size ≤ q.eval (lam + C.encode.length) →
        ∀ D : QDistinguisher, D.size ≤ q.eval (lam + C.encode.length) →
          advantage D (outDist V' P lam C) (idealDist V' P lam C) ≤ Real.exp (-(c * lam))) := by
  have hRate (lam g : ℕ) (hLam : 8 ≤ lam) :
      4 * Real.exp (-(protocolScale lam g : ℝ)) ≤ Real.exp (-((1 / 2 : ℝ) * lam)) := by
    have h := sum_exp_protocolScale_le (I := Fin 4) (fun _ => Real.exp (-(protocolScale lam g : ℝ)))
      lam g (by simpa using hLam) (fun _ => le_rfl)
    simpa [Finset.sum_const] using h
  refine ⟨V, Pstar, 1 / 2, hV, hP, by norm_num, ?_, ?_⟩
  · obtain ⟨lam₀, hH⟩ := hNativeHonest
    refine ⟨max 8 lam₀, ?_⟩
    intro lam hLam C hC
    obtain ⟨hNorm, hR, hN, hI, hComp⟩ := hH lam C ((le_max_right 8 lam₀).trans hLam) hC
    have hTransfer := compiledOutput_correctness_le V (Pstar lam C) lam C (compiled lam C)
      (hCompiled lam C hC).1 (ν (Pstar lam C) lam C) hNorm
    have h := hRate lam C.encode.length ((le_max_left 8 lam₀).trans hLam)
    have hPos := Real.exp_pos (-(protocolScale lam C.encode.length : ℝ))
    exact ⟨by linarith [hTransfer.1], by linarith [hTransfer.2]⟩
  · intro q
    obtain ⟨lam₀, hS⟩ := hNativeSound q
    refine ⟨max 8 lam₀, ?_⟩
    intro lam hLam C hC P hSize D hSizeD
    obtain ⟨hNorm, hN, hI, hComp⟩ := hS lam C ((le_max_right 8 lam₀).trans hLam) hC P hSize D hSizeD
    have hTransfer := compiledOutput_soundness_le D V P lam C (compiled lam C) (hCompiled lam C hC).1
      (hCompiled lam C hC).2 (ν P lam C) hNorm
    have h := hRate lam C.encode.length ((le_max_left 8 lam₀).trans hLam)
    linarith

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_FinalBounds


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- The acceptance expectation of a distinguisher on a signed measure over accepted outputs. -/
noncomputable def acceptedExpectation (D : QDistinguisher) (f : Str → ℝ) : ℝ :=
  ∑' s, f s * D.accept (some s)

private lemma cvqcPrivate2_abs_weighted_le {a d : ℝ} (h₀ : 0 ≤ d) (h₁ : d ≤ 1) :
    |a * d| ≤ |a| := by
  rw [abs_mul, abs_of_nonneg h₀]
  exact mul_le_of_le_one_right (abs_nonneg _) h₁

private lemma cvqcPrivate2_summable_weighted (D : QDistinguisher) {f : Str → ℝ} (hf : Summable f) :
    Summable (fun s => f s * D.accept (some s)) := by
  apply summable_abs_iff.mp
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun s => cvqcPrivate2_abs_weighted_le (D.accept_bounds (some s)).1 (D.accept_bounds (some s)).2)
    hf.abs

theorem acceptedExpectation_sub (D : QDistinguisher) {f g : Str → ℝ}
    (hf : Summable f) (hg : Summable g) :
    acceptedExpectation D (fun s => f s - g s) =
      acceptedExpectation D f - acceptedExpectation D g := by
  simp only [acceptedExpectation, sub_mul]
  exact (cvqcPrivate2_summable_weighted D hf).tsum_sub (cvqcPrivate2_summable_weighted D hg)

private lemma cvqcPrivate2_acceptedExpectation_abs_le (D : QDistinguisher) {f : Str → ℝ} (hf : Summable f) :
    |acceptedExpectation D f| ≤ ∑' s, |f s| := by
  rw [acceptedExpectation, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded hf.abs.hasSum fun s => by
    rw [Real.norm_eq_abs]
    exact cvqcPrivate2_abs_weighted_le (D.accept_bounds (some s)).1 (D.accept_bounds (some s)).2

private lemma cvqcPrivate2_expectation_add_reject (D : QDistinguisher) {μ : Option Str → ℝ}
    (hμ : Summable μ) :
    ∑' z, μ z * D.accept z =
      acceptedExpectation D (fun s => μ (some s)) + μ none * D.accept none :=
  (hasSum_option_real (fun z => μ z * D.accept z)
    (cvqcPrivate2_summable_weighted D (hμ.comp_injective (Option.some_injective Str))).hasSum).tsum_eq

/-- A constant-size circuit that reads the option bit and tests only acceptance. -/
def acceptedFlagDistinguisher : QDistinguisher where
  n := 2
  inW := [0, 1]
  circ := []
  outWire := 1

theorem acceptedFlagDistinguisher_size : acceptedFlagDistinguisher.size = 5 := rfl

theorem acceptedFlagDistinguisher_valid : acceptedFlagDistinguisher.Valid := by
  refine ⟨by decide, ?_⟩
  intro l hl
  exact (List.not_mem_nil hl).elim

theorem acceptedFlagDistinguisher_accept (z : Option Str) :
    acceptedFlagDistinguisher.accept z = if z.isSome then 1 else 0 := by
  classical
  let w : List (Fin 2) := [0, 1]
  let m : Qubits 2 := xmask w (padEnc (encOpt z))
  have hx : ∀ x y : Bool, xor x y = false ↔ x = y := by decide
  have hMask (x : Qubits 2) : (fun i => xor (x i) (m i)) = (fun _ => false) ↔ x = m := by
    constructor
    · intro h
      exact funext fun i => (hx _ _).mp (congrFun h i)
    · intro h
      exact funext fun i => (hx _ _).mpr (congrFun h i)
  have hLoad : loadX w (padEnc (encOpt z)) (zeroState 2) =
      fun x => if x = m then (1 : ℂ) else 0 := by
    funext x
    change (if (fun i => xor (x i) (m i)) = (fun _ => false) then 1 else 0) = _
    by_cases h : x = m
    · rw [if_pos h, if_pos ((hMask x).mpr h)]
    · rw [if_neg h, if_neg (fun ht => h ((hMask x).mp ht))]
  have hFlag : m 1 = z.isSome := by
    cases z <;> rfl
  change (∑ x : Qubits 2, if x 1 then
    ‖loadX w (padEnc (encOpt z)) (zeroState 2) x‖ ^ 2 else 0) = _
  rw [hLoad, Finset.sum_eq_single m]
  · simp [hFlag]
  · intro x _ hn
    simp [hn]
  · simp

theorem acceptedExpectation_flag (f : Str → ℝ) :
    acceptedExpectation acceptedFlagDistinguisher f = ∑' s, f s := by
  simp [acceptedExpectation, acceptedFlagDistinguisher_accept]

/-- The signed-output argument for Section 14 with any verified compiled target law.
The second source comparison can use the constant-size acceptance test, since
resampling an accepted string depends only on that string's acceptance flag. -/
theorem advantage_le_compiled_of_signed_output
    (D : QDistinguisher) (μ : Option Str → ℝ) (hμ : HasSum μ 1)
    (target Y : Str → ℝ) (hTarget : HasSum target 1) (hTargetPos : ∀ y, 0 ≤ target y)
    (hY : Summable Y) (εsrc εnat : ℝ)
    (hDirect : |acceptedExpectation D (fun s => μ (some s) - Y s)| ≤ εsrc)
    (hFlag : |acceptedExpectation acceptedFlagDistinguisher (fun s => μ (some s) - Y s)| ≤ εsrc)
    (hNative : ∑' s, |Y s - (∑' t, Y t) * target s| ≤ εnat) :
    advantage D μ (sampleOrRejectLaw target (μ none)) ≤ 2 * εsrc + εnat := by
  let R (s : Str) := μ (some s)
  let p := 1 - μ none
  let y := ∑' t, Y t
  let E := acceptedExpectation D
  have hR : Summable R := hμ.summable.comp_injective (Option.some_injective Str)
  have hp : (∑' s, R s) = p := by
    have h := (hasSum_option_real μ hR.hasSum).unique hμ
    change (∑' s, R s) + μ none = 1 at h
    linarith
  have hMass : |p - y| ≤ εsrc := by
    change |acceptedExpectation acceptedFlagDistinguisher (fun s => R s - Y s)| ≤ εsrc at hFlag
    rw [acceptedExpectation_sub acceptedFlagDistinguisher hR hY, acceptedExpectation_flag,
      acceptedExpectation_flag, hp] at hFlag
    exact hFlag
  have hAdv : advantage D μ (sampleOrRejectLaw target (μ none)) =
      |E R - E (fun s => p * target s)| := by
    rw [advantage, cvqcPrivate2_expectation_add_reject D hμ.summable,
      cvqcPrivate2_expectation_add_reject D (sampleOrRejectLaw_hasSum target hTarget _).summable]
    change |E R + μ none * D.accept none - (E (fun s => p * target s) + μ none * D.accept none)| = _
    congr 1
    ring
  have hDifference : E R - E (fun s => p * target s) =
      E (fun s => R s - Y s) + E (fun s => Y s - y * target s) - E (fun s => (p - y) * target s) := by
    dsimp only [E]
    rw [show (fun s => (p - y) * target s) = fun s => p * target s - y * target s by
      funext s; rw [sub_mul]]
    rw [acceptedExpectation_sub D hR hY, acceptedExpectation_sub D hY (hTarget.summable.mul_left y),
      acceptedExpectation_sub D (hTarget.summable.mul_left p) (hTarget.summable.mul_left y)]
    ring
  have hMid := (cvqcPrivate2_acceptedExpectation_abs_le D (hY.sub (hTarget.summable.mul_left y))).trans hNative
  have hResample : |E (fun s => (p - y) * target s)| ≤ εsrc := by
    refine (cvqcPrivate2_acceptedExpectation_abs_le D (hTarget.summable.mul_left (p - y))).trans ?_
    simp only [abs_mul, abs_of_nonneg (hTargetPos _), tsum_mul_left, hTarget.tsum_eq, mul_one]
    exact hMass
  rw [hAdv, hDifference, sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith [(abs_add_le (E (fun s => R s - Y s)) (E (fun s => Y s - y * target s))).trans
    (add_le_add hDirect hMid)]

/-- The signed accepted-output telescope of Theorem 14.2. The source bounds control the
distinguisher applied directly and after resampling. The remaining error is bounded in L1. -/
theorem advantage_le_of_signed_output
    (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (D : QDistinguisher)
    (Y : Str → ℝ) (hY : Summable Y) (εsrc εnat : ℝ)
    (hDirect : |acceptedExpectation D (fun s => outDist V P lam C (some s) - Y s)| ≤ εsrc)
    (hResampled : |acceptedExpectation D
      (fun s => (acceptProb V P lam C - ∑' t, Y t) * C.pushSome (some s))| ≤ εsrc)
    (hNative : ∑' s, |Y s - (∑' t, Y t) * C.pushSome (some s)| ≤ εnat) :
    advantage D (outDist V P lam C) (idealDist V P lam C) ≤ 2 * εsrc + εnat := by
  let R : Str → ℝ := fun s => outDist V P lam C (some s)
  let Q : Str → ℝ := fun s => C.pushSome (some s)
  let p := acceptProb V P lam C
  let t := ∑' s, Y s
  let E := acceptedExpectation D
  have hOut := (outDist_hasSum V P lam C).summable
  have hIdeal := (idealDist_hasSum V P lam C).summable
  have hR : Summable R := hOut.comp_injective (Option.some_injective Str)
  have hQ : Summable Q := C.pushSome_hasSum_some.summable
  have hAdv : advantage D (outDist V P lam C) (idealDist V P lam C) =
      |E R - E (fun s => p * Q s)| := by
    rw [advantage, cvqcPrivate2_expectation_add_reject D hOut, cvqcPrivate2_expectation_add_reject D hIdeal, idealDist_none]
    change |E R + _ - (E (fun s => p * Q s) + _)| = _
    congr 1
    ring
  have hResampleEq :
      E (fun s => (p - t) * Q s) = E (fun s => p * Q s) - E (fun s => t * Q s) := by
    simpa only [sub_mul] using acceptedExpectation_sub D (hQ.mul_left p) (hQ.mul_left t)
  have hTel :
      E R - E (fun s => p * Q s) =
        E (fun s => R s - Y s) + E (fun s => Y s - t * Q s) -
          E (fun s => (p - t) * Q s) := by
    dsimp only [E] at hResampleEq ⊢
    rw [acceptedExpectation_sub D hR hY, acceptedExpectation_sub D hY (hQ.mul_left t),
      hResampleEq]
    ring
  have hMiddle : |E (fun s => Y s - t * Q s)| ≤ εnat :=
    (cvqcPrivate2_acceptedExpectation_abs_le D (hY.sub (hQ.mul_left t))).trans hNative
  rw [hAdv, hTel, sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  calc
    _ ≤ εsrc + εnat + εsrc :=
      add_le_add ((abs_add_le _ _).trans (add_le_add hDirect hMiddle)) hResampled
    _ = _ := by ring

/-- For an honest accepted output with the exact target law, all total variation error comes
from the rejection atom. -/
theorem tvDist_eq_reject_of_accepted_samples
    (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (hAccepted : ∀ s : Str, outDist V P lam C (some s) = idealDist V P lam C (some s)) :
    tvDist (outDist V P lam C) C.pushSome = outDist V P lam C none := by
  let μ := outDist V P lam C
  let p := acceptProb V P lam C
  have hp : 0 ≤ 1 - p := sub_nonneg.mpr (acceptProb_bounds V P lam C).2
  have hSome (s : Str) : |μ (some s) - C.pushSome (some s)| = (1 - p) * C.pushSome (some s) := by
    rw [show μ (some s) = p * C.pushSome (some s) from hAccepted s]
    have hNonneg := C.pushSome_nonneg (some s)
    rw [abs_of_nonpos (by nlinarith)]
    ring
  have hNone : |μ none - C.pushSome none| = μ none := by
    simpa [TargetCircuit.pushSome] using abs_of_nonneg (outDist_nonneg V P lam C none)
  have hSum : HasSum (fun z => |μ z - C.pushSome z|) ((1 - p) * 1 + |μ none - C.pushSome none|) :=
    hasSum_option_real _ (by simpa only [hSome] using C.pushSome_hasSum_some.mul_left (1 - p))
  rw [tvDist, hSum.tsum_eq, hNone]
  linarith [acceptProb_add_reject V P lam C]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeReportOnlyTail


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

/-- A private replay can suppress recorded outgoing messages while
retaining the original chronological lengths and raw replies. -/
def replayTail (omitOutgoing : Bool) (tr : Transcript) : Transcript :=
  if omitOutgoing then tr.map (fun row => ([],row.2)) else tr

@[simp] theorem replayTail_length (flag : Bool) (tr : Transcript) : (replayTail flag tr).length = tr.length := by
  cases flag <;> simp [replayTail]

@[simp] theorem replayTail_take (flag : Bool) (tr : Transcript) (i : ℕ) :
    (replayTail flag tr).take i = replayTail flag (tr.take i) := by
  cases flag <;> simp [replayTail,← List.map_take]

@[simp] theorem replayTail_append (flag : Bool) (left right : Transcript) :
    replayTail flag (left++right) = replayTail flag left++replayTail flag right := by
  cases flag <;> simp [replayTail]

@[simp] theorem replayTail_snd_getD (flag : Bool) (tr : Transcript) (i : ℕ) :
    ((replayTail flag tr).getD i ([],[])).2 = (tr.getD i ([],[])).2 := by
  cases flag
  · rfl
  · rw [show replayTail true tr = tr.map (fun (row : Str × Str) => ([],row.2)) from rfl]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases tr[i]? <;> rfl

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourFiniteChronology


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Classical

/-- Sum the accepted transitions of a finite chronological state machine. -/
noncomputable def fourChronologicalSum {A M : Type*} [Fintype A] [AddCommMonoid M]
    {S : ℕ → Type*} (next : ∀ k, S k → A → S (k+1))
    (accept : ℕ → A → Prop) (value : ∀ k, S k → M) : (k h : ℕ) → S k → M
  | k,0,F => value k F
  | k,h+1,F => ∑ a : A, if accept k a then fourChronologicalSum next accept value (k+1) h (next k F a) else 0

/-- Accumulate the actual states by adjoining the last record at each cut. -/
def fourChronologicalPath {A : Type*} {S : ℕ → Type*} (next : ∀ k, S k → A → S (k+1))
    (F : S 0) : (k : ℕ) → (Fin k → A) → S k
  | 0,_ => F
  | k+1,a => next k (fourChronologicalPath next F k (Fin.init a)) (a (Fin.last k))

private theorem cvqcPrivate4_fourChronologicalSum_last {A M : Type*} [Fintype A] [AddCommMonoid M]
    {S : ℕ → Type*} (next : ∀ k, S k → A → S (k+1)) (accept : ℕ → A → Prop)
    (value : ∀ k, S k → M) (k h : ℕ) (F : S k) :
    fourChronologicalSum next accept value k (h+1) F =
      fourChronologicalSum next accept
        (fun j G => ∑ a : A, if accept j a then value (j+1) (next j G a) else 0) k h F := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    conv_lhs => rw [fourChronologicalSum]
    conv_rhs => rw [fourChronologicalSum]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih]

private theorem cvqcPrivate4_fourChronologicalPath_snoc {A : Type*} {S : ℕ → Type*} (next : ∀ k, S k → A → S (k+1))
    (F : S 0) (h : ℕ) (t : Fin h → A) (a : A) :
    fourChronologicalPath next F (h+1) (Fin.snoc t a) =
      next h (fourChronologicalPath next F h t) a := by
  simp only [fourChronologicalPath,Fin.init_snoc,Fin.snoc_last]

private theorem cvqcPrivate4_fourChronologicalAccept_snoc {A : Type*} (accept : ℕ → A → Prop) {h : ℕ}
    (t : Fin h → A) (a : A) :
    (∀ j : Fin (h+1), accept j.val (Fin.snoc (α := fun _ => A) t a j)) ↔
      (∀ j : Fin h, accept j.val (t j)) ∧ accept h a := by
  constructor
  · intro hA
    exact ⟨fun j => by simpa only [Fin.snoc_castSucc,Fin.val_castSucc] using hA j.castSucc,
      by simpa only [Fin.snoc_last,Fin.val_last] using hA (Fin.last h)⟩
  · rintro ⟨hT,hA⟩ j
    exact Fin.lastCases (by simpa only [Fin.snoc_last,Fin.val_last] using hA)
      (fun i => by simpa only [Fin.snoc_castSucc,Fin.val_castSucc] using hT i) j

/-- The accepted chronological sum is the sum over full finite tapes
with the verifier's acceptance test on each literal position. -/
theorem fourChronologicalSum_eq_histories {A M : Type*} [Fintype A] [AddCommMonoid M]
    {S : ℕ → Type*} (next : ∀ k, S k → A → S (k+1)) (accept : ℕ → A → Prop)
    (value : ∀ k, S k → M) (h : ℕ) (F : S 0) :
    fourChronologicalSum next accept value 0 h F =
      ∑ t : Fin h → A, if ∀ j : Fin h, accept j.val (t j) then value h (fourChronologicalPath next F h t) else 0 := by
  induction h generalizing value with
  | zero =>
    simp [fourChronologicalSum,fourChronologicalPath,one_nsmul]
  | succ h ih =>
    rw [cvqcPrivate4_fourChronologicalSum_last,ih]
    let E := (Equiv.prodComm (Fin h → A) A).trans (Fin.snocEquiv (fun _ : Fin (h+1) => A))
    rw [← E.sum_comp,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    have hAccept (a : A) : (∀ j : Fin (h+1), accept j.val (E (t,a) j)) ↔
        (∀ j : Fin h, accept j.val (t j)) ∧ accept h a := cvqcPrivate4_fourChronologicalAccept_snoc accept t a
    have hPath (a : A) : fourChronologicalPath next F (h+1) (E (t,a)) =
        next h (fourChronologicalPath next F h t) a := cvqcPrivate4_fourChronologicalPath_snoc next F h t a
    simp only [hAccept,hPath]
    by_cases ht : ∀ j : Fin h, accept j.val (t j)
    · rw [if_pos ht]
      exact Finset.sum_congr rfl (fun a _ => if_congr (and_iff_right ht).symm rfl rfl)
    · have hNo (a : A) : ¬ ((∀ j : Fin h, accept j.val (t j)) ∧ accept h a) := fun h => ht h.1
      simp only [if_neg ht,if_neg (hNo _),Finset.sum_const_zero]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_FiniteCommonEnvelope


set_option autoImplicit false

namespace QSampVerif

open scoped BigOperators Classical

private theorem cvqcPrivate5_productMeasure_coordinate {I A R : Type*}
    [Fintype I] [Fintype A] [CommSemiring R] (p : I → A → R)
    (hp : ∀ i, ∑ a, p i a = 1) (i : I) (f : A → R) :
    (∑ x : I → A, (∏ j, p j (x j)) * f (x i)) = ∑ a, p i a * f a := by
  classical
  let q : I → A → R := Function.update p i (fun a => p i a * f a)
  have hProd (x : I → A) : (∏ j, q j (x j)) = (∏ j, p j (x j)) * f (x i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => q j (x j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => p j (x j)) (Finset.mem_univ i)]
    have hOff : (∏ j ∈ Finset.univ.erase i, q j (x j)) =
        ∏ j ∈ Finset.univ.erase i, p j (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      dsimp only [q]
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hOff]
    simp only [q,Function.update_self]
    ac_rfl
  have hSum : (∏ j ∈ Finset.univ.erase i, ∑ a, q j a) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    dsimp only [q]
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),hp]
  calc
    _ = ∑ x : I → A, ∏ j, q j (x j) := Finset.sum_congr rfl fun x _ => (hProd x).symm
    _ = ∏ j, ∑ a, q j a := (Fintype.prod_sum q).symm
    _ = _ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => ∑ a, q j a) (Finset.mem_univ i),
        hSum,mul_one]
      simp only [q,Function.update_self]

/-- A common mass budget for finitely many subdistributions can be refined into
the law of a table with one entry for each subdistribution. Looking up an
entry recovers its original mass, with `none` accounting for the unused budget. -/
theorem finiteCommonEnvelope_joint {I A : Type*} [Fintype I] [Fintype A]
    (budget : ℝ) (weight : I → A → ℝ) (hBudget : 0 ≤ budget)
    (hWeight : ∀ i a, 0 ≤ weight i a) (hSum : ∀ i, ∑ a, weight i a ≤ budget) :
    ∃ joint : (I → Option A) → ℝ, (∀ x, 0 ≤ joint x) ∧ (∑ x, joint x) = budget ∧
      ∀ i (f : A → ℂ),
        (∑ x, (joint x : ℂ) * ((x i).elim 0 f)) = ∑ a, (weight i a : ℂ) * f a := by
  classical
  rcases hBudget.eq_or_lt with hZero | hPos
  · have hEach (i : I) (a : A) : weight i a = 0 := by
      apply le_antisymm ?_ (hWeight i a)
      have hle := Finset.single_le_sum (f := weight i) (fun b _ => hWeight i b) (Finset.mem_univ a)
      exact hle.trans ((hSum i).trans_eq hZero.symm)
    exact ⟨fun _ => 0,fun _ => le_rfl,by simp [← hZero],fun i f => by simp [hEach]⟩
  · let p (i : I) (a : Option A) : ℝ := a.elim (1 - (∑ b, weight i b) / budget)
      (fun b => weight i b / budget)
    have hp (i : I) (a : Option A) : 0 ≤ p i a := by
      cases a with
      | none => exact sub_nonneg.mpr ((div_le_one hPos).2 (hSum i))
      | some a => exact div_nonneg (hWeight i a) hBudget
    have hpSum (i : I) : ∑ a, p i a = 1 := by
      simp only [Fintype.sum_option,p,Option.elim_none,Option.elim_some,← Finset.sum_div]
      ring
    let joint (x : I → Option A) := budget * ∏ j, p j (x j)
    refine ⟨joint,fun x => mul_nonneg hBudget (Finset.prod_nonneg fun j _ => hp j (x j)),?_,?_⟩
    · simp only [joint,← Finset.mul_sum,← Fintype.prod_sum p,hpSum,Finset.prod_const_one,mul_one]
    · intro i f
      let pc (j : I) (a : Option A) := (p j a : ℂ)
      have hpc (j : I) : ∑ a, pc j a = 1 := by
        rw [show (∑ a, pc j a) = ((∑ a, p j a : ℝ) : ℂ) by push_cast; rfl,hpSum,Complex.ofReal_one]
      change (∑ x : I → Option A, (joint x : ℂ) * (x i).elim 0 f) = _
      calc
        _ = (budget : ℂ) * (∑ x : I → Option A, (∏ j, pc j (x j)) * (x i).elim 0 f) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          simp only [joint,pc,Complex.ofReal_mul,Complex.ofReal_prod,mul_assoc]
        _ = (budget : ℂ) * (∑ a, pc i a * a.elim 0 f) :=
          congrArg ((budget : ℂ) * ·) (cvqcPrivate5_productMeasure_coordinate pc hpc i (fun a => a.elim 0 f))
        _ = _ := by
          simp only [Fintype.sum_option,Option.elim_none,Option.elim_some,mul_zero,zero_add,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          simp only [pc,p,Option.elim_some,Complex.ofReal_div,← mul_assoc,mul_div_cancel₀ _
            (Complex.ofReal_ne_zero.mpr hPos.ne')]

/-- Refine each common label by a table of actual rows. An observation at a
fixed table coordinate then has the original law of its rows and labels. -/
theorem finiteCommonEnvelope_refine {I A H : Type*} [Fintype I] [Fintype A] [Fintype H]
    (label : I → A → H) (budget : H → ℝ) (weight : I → A → ℝ) (hBudget : ∀ h, 0 ≤ budget h)
    (hWeight : ∀ i a, 0 ≤ weight i a)
    (hSum : ∀ i h, (∑ a, if label i a = h then weight i a else 0) ≤ budget h) :
    ∃ joint : H × (I → Option A) → ℝ, (∀ x, 0 ≤ joint x) ∧ (∑ x, joint x) = ∑ h, budget h ∧
      ∀ i (f : H → A → ℂ),
        (∑ x, (joint x : ℂ) * ((x.2 i).elim 0 (f x.1))) =
          ∑ a, (weight i a : ℂ) * f (label i a) a := by
  classical
  let w (h : H) (i : I) (a : A) := if label i a = h then weight i a else 0
  have hw (h : H) (i : I) (a : A) : 0 ≤ w h i a := by
    by_cases ha : label i a = h <;> simp [w,ha,hWeight]
  choose J hJPos hJSum hJRead using fun h =>
    finiteCommonEnvelope_joint (budget h) (w h) (hBudget h) (hw h) (fun i => hSum i h)
  refine ⟨fun x => J x.1 x.2,fun x => hJPos x.1 x.2,?_,?_⟩
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun h _ => hJSum h
  · intro i f
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ h, ∑ a, (w h i a : ℂ) * f h a := Finset.sum_congr rfl fun h _ => hJRead h i (f h)
      _ = ∑ a, ∑ h, (w h i a : ℂ) * f h a := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [w,apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,zero_mul,Finset.sum_ite_eq]
        simp

/-- A product table carries each admitted row's unweighted reader with a
common table weight. An unmatched label or a rejected row has no reader. -/
theorem finiteCommonEnvelope_optional {I A H : Type*} [Fintype I] [Fintype A] [Fintype H]
    {F : I → Type*} (row : ∀ i, A → Option (F i))
    (label : I → A → H) (budget : H → ℝ) (mass : I → A → ℝ) (weight : ∀ i, F i → ℝ)
    (hBudget : ∀ h, 0 ≤ budget h) (hMass : ∀ i a, 0 ≤ mass i a)
    (hWeight : ∀ i a f, row i a = some f → 0 ≤ weight i f ∧ weight i f ≤ mass i a)
    (hSum : ∀ i h, (∑ a, if label i a = h then mass i a else 0) ≤ budget h) :
    let chosen (i : I) (x : H × (I → Option A)) := (x.2 i).bind
      (fun a => if label i a = x.1 then row i a else none)
    ∃ joint : H × (I → Option A) → ℝ,
      (∀ x, 0 ≤ joint x) ∧ (∑ x, joint x) = ∑ h, budget h ∧
      ∀ i (read : F i → ℂ),
        (∑ x, (joint x : ℂ) * (chosen i x).elim 0 read) =
          ∑ a, (row i a).elim 0 (fun f => (weight i f : ℂ) * read f) := by
  classical
  intro chosen
  let w (i : I) (a : A) := (row i a).elim 0 (weight i)
  have hw (i : I) (a : A) : 0 ≤ w i a ∧ w i a ≤ mass i a := by
    unfold w
    cases hr : row i a with
    | none => exact ⟨le_rfl,hMass i a⟩
    | some f => exact hWeight i a f hr
  have hW (i : I) (h : H) : (∑ a, if label i a = h then w i a else 0) ≤ budget h := by
    refine (Finset.sum_le_sum fun a _ => ?_).trans (hSum i h)
    by_cases ha : label i a = h
    · simpa only [if_pos ha] using (hw i a).2
    · simp only [if_neg ha,le_rfl]
  obtain ⟨joint,hPos,hTotal,hMean⟩ := finiteCommonEnvelope_refine label budget w hBudget
    (fun i a => (hw i a).1) hW
  refine ⟨joint,hPos,hTotal,?_⟩
  intro i read
  let f (h : H) (a : A) := if label i a = h then (row i a).elim 0 read else 0
  calc
    _ = ∑ x, (joint x : ℂ) * (x.2 i).elim 0 (f x.1) := by
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      cases ha : x.2 i with
      | none => simp only [chosen,ha,Option.bind_none,Option.elim_none]
      | some a =>
        by_cases hb : label i a = x.1
        · simp only [chosen,ha,f,Option.bind_some,Option.elim_some,if_pos hb]
        · simp only [chosen,ha,f,Option.bind_some,Option.elim_some,Option.elim_none,if_neg hb]
    _ = ∑ a, (w i a : ℂ) * f (label i a) a := hMean i f
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      cases hr : row i a <;> simp only [f,w,hr,if_pos rfl,Option.elim_none,Option.elim_some,Complex.ofReal_zero,zero_mul]

end QSampVerif

end


