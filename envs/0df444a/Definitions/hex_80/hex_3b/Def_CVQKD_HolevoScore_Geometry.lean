-- Prove2me | Definitions.hex_80.hex_3b.Def_CVQKD_HolevoScore_Geometry
-- name    : CVQKD_HolevoScore_Geometry
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:49.148633+00:00
-- url     : https://prove2.me/theorems/803b01d3-9af1-5f3c-98c0-943f54e39d30
-- title:
--   CVQKD Gaussian definitions for HolevoScore / Geometry
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.HolevoScore.Geometry` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Exact scalar score geometry. No probability or Holevo-majorant hypothesis is hidden in these definitions. The old physical domain and uncentered Gram statistics are reused literally. Specifically, it provides `Score`, `acceptance`, `acceptance_energy`, `acceptance_invariant`, `continuous_value`, `isClosed_region`, `le_upper_of_mem_certifiedBox`, `measurableSet_acceptance`, `measurableSet_region`, `outside_region_lower_event`, and 6 further auxiliary declarations (16 declarations in total).
--
--   Mathematically, these definitions belong to the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.HolevoScore.Geometry` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/Geometry.lean#L13-L138

import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_c6.hex_70.Def_CVQKD_Parallel_Probability_ConfidenceCore
import Definitions.hex_4a.hex_2f.Def_CVQKD_Parallel_Reconciliation_Acceptance
import Definitions.hex_ef.hex_9a.Def_CVQKD_Parallel_Reconciliation_AcceptanceBox
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Exact scalar score geometry. No probability or Holevo-majorant hypothesis
is hidden in these definitions. The old physical domain and uncentered Gram
statistics are reused literally. -/
noncomputable section
open MeasureTheory
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Reconciliation CVQKD.Parallel.Probability
open CVQKD.VirtualSymmetry CVQKD.Invariant

/-- Coefficients of a Hermitian quadratic score. Positivity is supplied only
where required; qR and qI are twice the real and imaginary upper entries. -/
structure Score where
  mA : ℝ
  mB : ℝ
  qR : ℝ
  qI : ℝ

def Score.value (M : Score) (e : Fin 4 → ℝ) : ℝ :=
  M.mA * e 0 + M.mB * e 1 + M.qR * e 2 + M.qI * e 3

def Score.psd (M : Score) : Prop :=
  0 ≤ M.mA ∧ 0 ≤ M.mB ∧ M.qR ^ 2 + M.qI ^ 2 ≤ 4 * M.mA * M.mB

def Score.upper (M : Score) (a bUpper rCenter iCenter epsilon : ℝ) : ℝ :=
  M.mA * a + M.mB * bUpper + M.qR * rCenter + M.qI * iCenter +
    (|M.qR| + |M.qI|) * epsilon

def Score.region (M : Score) (n : ℕ) (u tau : ℝ) : Set (Fin 4 → ℝ) :=
  {g | g ∈ physicalParameters ∧ M.value g ≤ tau / kappaMinus n u}

def Score.acceptance (M : Score) (n : ℕ) (A B tau : ℝ) : Set (Outcome n × Outcome n) :=
  {p | let e := CVQKD.Parallel.Reconciliation.empiricalGram n p.1 p.2
    e 0 ≤ A ∧ e 1 ≤ B ∧ M.value e ≤ tau}

theorem physical_iff_two_determinants (g : Fin 4 → ℝ) :
    g ∈ physicalParameters ↔ 1 ≤ g 0 ∧ 1 ≤ g 1 ∧
      g 2 ^ 2 + g 3 ^ 2 ≤ (g 0 - 1) * g 1 ∧
      g 2 ^ 2 + g 3 ^ 2 ≤ g 0 * (g 1 - 1) := by
  constructor
  · rintro ⟨hA, hB, h⟩
    refine ⟨hA, hB, ?_, ?_⟩
    · nlinarith [neg_le_abs (2 * g 0 - 2 * g 1)]
    · nlinarith [le_abs_self (2 * g 0 - 2 * g 1)]
  · rintro ⟨hA, hB, h1, h2⟩
    refine ⟨hA, hB, ?_⟩
    rcases le_total (g 0) (g 1) with h | h
    · rw [abs_of_nonpos (by linarith : 2 * g 0 - 2 * g 1 ≤ 0)]
      nlinarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ 2 * g 0 - 2 * g 1)]
      nlinarith

theorem Score.continuous_value (M : Score) : Continuous M.value := by
  unfold Score.value
  fun_prop

theorem Score.isClosed_region (M : Score) (n : ℕ) (u tau : ℝ) :
    IsClosed (M.region n u tau) :=
  isClosed_physicalParameters.inter (isClosed_le M.continuous_value continuous_const)

theorem Score.measurableSet_region (M : Score) (n : ℕ) (u tau : ℝ) :
    MeasurableSet (M.region n u tau) := (M.isClosed_region n u tau).measurableSet

theorem Score.measurableSet_acceptance (M : Score) (n : ℕ) (A B tau : ℝ) :
    MeasurableSet (M.acceptance n A B tau) := by
  have he := continuous_empiricalGram n
  exact (measurableSet_le ((continuous_apply 0).comp he).measurable measurable_const).inter
    ((measurableSet_le ((continuous_apply 1).comp he).measurable measurable_const).inter
      (measurableSet_le (M.continuous_value.comp he).measurable measurable_const))

theorem Score.acceptance_invariant (M : Score) (n : ℕ) (A B tau : ℝ)
    (U : ModeUnitary n) (X Y : Outcome n) :
    (outcomeAction n U X, outcomeAction n U Y) ∈ M.acceptance n A B tau ↔
      (X,Y) ∈ M.acceptance n A B tau := by
  simp only [Score.acceptance, Set.mem_ofPred_eq, empiricalGram_unitary]

theorem Score.acceptance_energy (M : Score) {n : ℕ} (hn : 0 < n)
    (A B tau : ℝ) {p : Outcome n × Outcome n} (h : p ∈ M.acceptance n A B tau) :
    ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ (n : ℝ) * (A + B) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : ‖p.1‖ ^ 2 / n ≤ A := h.1
  have hb : ‖p.2‖ ^ 2 / n ≤ B := h.2.1
  have := (div_le_iff₀ hnR).mp ha
  have := (div_le_iff₀ hnR).mp hb
  nlinarith

theorem Score.outside_region_lower_event (M : Score) {n : ℕ} {u tau : ℝ}
    (hu : 0 < u) (hun : u < (n : ℝ) / 2) {g : Fin 4 → ℝ}
    (hg : g ∈ physicalParameters) (hout : g ∉ M.region n u tau)
    {e : Fin 4 → ℝ} (he : M.value e ≤ tau) :
    M.value e < M.value g * kappaMinus n u := by
  have hgt : tau / kappaMinus n u < M.value g := by
    by_contra! h
    exact hout ⟨hg, h⟩
  exact he.trans_lt ((div_lt_iff₀ (kappaMinus_pos n hu hun)).mp hgt)

/-- Abstract whole-box estimate with both correlation errors and their factor 2.
The second inequality is deliberately not replaced by a one-epsilon bound. -/
theorem Score.upper_gap (M : Score) (hB : 0 ≤ M.mB)
    (a b r i bUpper rCenter iCenter epsilon beta : ℝ)
    (hb0 : 0 ≤ bUpper - b) (hb1 : bUpper - b ≤ beta)
    (hr : |rCenter-r| ≤ epsilon) (hi : |iCenter-i| ≤ epsilon) :
    0 ≤ M.upper a bUpper rCenter iCenter epsilon - M.value ![a,b,r,i] ∧
    M.upper a bUpper rCenter iCenter epsilon - M.value ![a,b,r,i] ≤
      M.mB * beta + 2 * (|M.qR| + |M.qI|) * epsilon := by
  have hr' : |M.qR * (rCenter-r)| ≤ |M.qR| * epsilon := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)
  have hi' : |M.qI * (iCenter-i)| ≤ |M.qI| * epsilon := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
  have hb0' := mul_nonneg hB hb0
  have hb1' := mul_le_mul_of_nonneg_left hb1 hB
  have hr0 := (abs_le.mp hr').1
  have hr1 := (abs_le.mp hr').2
  have hi0 := (abs_le.mp hi').1
  have hi1 := (abs_le.mp hi').2
  dsimp [Score.upper, Score.value]
  constructor <;> nlinarith

theorem Score.le_upper_of_mem_certifiedBox (M : Score) (hB : 0 ≤ M.mB)
    (n : ℕ) (X Yhat : Outcome n) (bLo bHi D : ℝ) {e : Fin 4 → ℝ}
    (he : e ∈ certifiedBox n X Yhat bLo bHi D) :
    M.value e ≤ M.upper (‖X‖ ^ 2 / n) (bHi / n)
      ((inner ℂ X Yhat).re / n) ((inner ℂ X Yhat).im / n) (‖X‖ * D / n) := by
  rcases he with ⟨ha, _hb0, hb1, hr0, hr1, hi0, hi1⟩
  have hr : |(inner ℂ X Yhat).re / n - e 2| ≤ ‖X‖ * D / n :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hi : |(inner ℂ X Yhat).im / n - e 3| ≤ ‖X‖ * D / n :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have h := (M.upper_gap hB (‖X‖ ^ 2 / n) (e 1) (e 2) (e 3)
    (bHi / n) ((inner ℂ X Yhat).re / n) ((inner ℂ X Yhat).im / n)
    (‖X‖ * D / n) (bHi / n - e 1) (sub_nonneg.mpr hb1) le_rfl hr hi).1
  dsimp [Score.value] at h ⊢
  rw [ha]
  linarith

end CVQKD.HolevoScore


