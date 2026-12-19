-- Prove2me | Definitions.hex_08.hex_d5.Def_CVQKD_Parallel_Probability_ThermalClippingWeights
-- name    : CVQKD_Parallel_Probability_ThermalClippingWeights
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:41.253277+00:00
-- url     : https://prove2.me/theorems/08d59cdd-5196-5d0b-84fb-3c246a2c8528
-- title:
--   CVQKD Gaussian definitions for Parallel / Probability / ThermalClippingWeights
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Probability.ThermalClippingWeights` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Strict scalar small-weight and large-weight sums. Zero-weight occupations are included only in weighted sums and never logged as sampled outcomes. Specifically, it provides `sqrt_two_thermal_copies`, `thermalRawProductWeight`, `thermalRawProductWeight_hasSum`, `thermalRawProductWeight_nonneg`, `thermalRawProduct_event_summable`, `thermal_large_weight_event`, `thermal_large_weight_sum`, `thermal_small_weight_event`, `thermal_small_weight_sum`, `thermal_two_factor_small_weight_sum`, and 1 further auxiliary declarations (11 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Probability.ThermalClippingWeights` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Probability/ThermalClippingWeights.lean#L10-L129

import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_7f.hex_7f.Def_CVQKD_Parallel_Probability_ThermalEntropy
import Definitions.hex_4a.hex_b6.Def_CVQKD_Parallel_Probability_ThermalProduct

/-! Strict scalar small-weight and large-weight sums. Zero-weight occupations
are included only in weighted sums and never logged as sampled outcomes. -/
noncomputable section
open scoped BigOperators
namespace CVQKD.Parallel.Probability
open CVQKD.Components

/-- Literal product weights on all occupation indices, including zero weights. -/
def thermalRawProductWeight {ι : Type*} [Fintype ι] (r : ι → ℝ) (k : ι → ℕ) : ℝ :=
  ∏ i, thermalWeight (r i) (k i)

theorem thermalRawProductWeight_nonneg {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) (k : ι → ℕ) :
    0 ≤ thermalRawProductWeight r k :=
  Finset.prod_nonneg (fun i _hi => thermalWeight_nonneg (hr0 i) (hr1 i) (k i))

theorem thermalRawProductWeight_hasSum {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) :
    HasSum (thermalRawProductWeight r) 1 := by
  have h := hasSum_finite_product (fun _ : ι => ℕ)
    (fun i k => thermalWeight (r i) k) (fun _ => (1 : ℝ))
    (fun i => thermalWeight_hasSum (hr0 i) (hr1 i))
    (fun i k => thermalWeight_nonneg (hr0 i) (hr1 i) k)
  simpa only [thermalRawProductWeight, Finset.prod_const_one] using! h

/-- Every threshold/event sum is genuinely summable; no totalized divergent
`tsum` is used as a probability. -/
theorem thermalRawProduct_event_summable {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) (P : ℝ → Prop) [DecidablePred P] :
    Summable (fun k : ι → ℕ => if P (thermalRawProductWeight r k)
      then thermalRawProductWeight r k else 0) := by
  apply Summable.of_nonneg_of_le _ _ (thermalRawProductWeight_hasSum r hr0 hr1).summable
  · intro k
    split_ifs
    · exact thermalRawProductWeight_nonneg r hr0 hr1 k
    · exact le_rfl
  · intro k
    split_ifs
    · exact le_rfl
    · exact thermalRawProductWeight_nonneg r hr0 hr1 k

/-- Removing all zero-weight occupations preserves every weighted event sum. -/
theorem thermal_weighted_event_support_eq {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) (P : ℝ → Prop) [DecidablePred P] :
    (∑' k : ThermalProductSupport r, if P (thermalProductWeight r k)
      then thermalProductWeight r k else 0) =
    (∑' k : ι → ℕ, if P (thermalRawProductWeight r k)
      then thermalRawProductWeight r k else 0) := by
  classical
  let e : ThermalProductSupport r → (ι → ℕ) := fun k i => (k i).val
  have he : Function.Injective e := by
    intro a b hab
    funext i
    exact Subtype.ext (congrFun hab i)
  change (∑' k, if P (thermalRawProductWeight r (e k))
      then thermalRawProductWeight r (e k) else 0) = _
  apply he.tsum_eq (f := fun k : ι → ℕ =>
    if P (thermalRawProductWeight r k) then thermalRawProductWeight r k else 0)
  intro k hk
  have hw : thermalRawProductWeight r k ≠ 0 := by
    intro hz
    exact hk (by simp [hz])
  have hi (i : ι) : 0 < thermalWeight (r i) (k i) := by
    exact lt_of_le_of_ne (thermalWeight_nonneg (hr0 i) (hr1 i) (k i))
      (Ne.symm ((Finset.prod_ne_zero_iff.mp hw) i (Finset.mem_univ i)))
  exact ⟨fun i => ⟨k i, hi i⟩, rfl⟩

theorem thermal_small_weight_event {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (k : ThermalProductSupport r) (a : ℝ) :
    thermalProductWeight r k < Real.exp (-thermalProductEntropy r - a) ↔
      a < thermalProductCentered r k := by
  rw [← Real.log_lt_log_iff (thermalProductWeight_pos r k) (Real.exp_pos _), Real.log_exp]
  have h := thermalProductSurprisal_eq_neg_log r k
  dsimp [thermalProductCentered]
  constructor <;> intro hh <;> linarith

theorem thermal_large_weight_event {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (k : ThermalProductSupport r) (a : ℝ) :
    Real.exp (-thermalProductEntropy r + a) < thermalProductWeight r k ↔
      thermalProductCentered r k < -a := by
  rw [← Real.log_lt_log_iff (Real.exp_pos _) (thermalProductWeight_pos r k), Real.log_exp]
  have h := thermalProductSurprisal_eq_neg_log r k
  dsimp [thermalProductCentered]
  constructor <;> intro hh <;> linarith

/-- Strict small-weight sum for any nonempty finite thermal product. -/
theorem thermal_small_weight_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (r : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {t : ℝ} (ht : 0 < t) :
    (∑' k : ι → ℕ,
      if thermalRawProductWeight r k <
        Real.exp (-thermalProductEntropy r - (Real.sqrt (2 * (Fintype.card ι : ℝ) * t) + t))
      then thermalRawProductWeight r k else 0) ≤ Real.exp (-t) := by
  rw [← thermal_weighted_event_support_eq r hr0 hr1
    (fun w => w < Real.exp (-thermalProductEntropy r -
      (Real.sqrt (2 * (Fintype.card ι : ℝ) * t) + t)))]
  simpa only [thermal_small_weight_event] using thermalProduct_upper_tail r hr0 hr1 ht

/-- Strict large-weight sum for any nonempty finite thermal product. -/
theorem thermal_large_weight_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (r : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {t : ℝ} (ht : 0 < t) :
    (∑' k : ι → ℕ,
      if Real.exp (-thermalProductEntropy r + Real.sqrt (2 * (Fintype.card ι : ℝ) * t)) <
        thermalRawProductWeight r k
      then thermalRawProductWeight r k else 0) ≤ Real.exp (-t) := by
  rw [← thermal_weighted_event_support_eq r hr0 hr1
    (fun w => Real.exp (-thermalProductEntropy r + Real.sqrt (2 * (Fintype.card ι : ℝ) * t)) < w)]
  simpa only [thermal_large_weight_event] using thermalProduct_lower_tail r hr0 hr1 ht

theorem sqrt_two_thermal_copies (n : ℕ) (t : ℝ) :
    Real.sqrt (2 * (Fintype.card (Fin n × Fin 2) : ℝ) * t) = 2 * Real.sqrt (n * t) := by
  have h : 2 * (Fintype.card (Fin n × Fin 2) : ℝ) * t = 4 * (n * t) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [h, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

/-- The required d=2 strict small-weight bound at α=exp(-nS-2√(nt)-t). -/
theorem thermal_two_factor_small_weight_sum {n : ℕ} (hn : 0 < n)
    (r : Fin 2 → ℝ) (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j < 1) {t : ℝ} (ht : 0 < t) :
    (∑' k : Fin n × Fin 2 → ℕ,
      if thermalRawProductWeight (repeatedThermalRatios n r) k <
        Real.exp (-n * (∑ j, thermalEntropy (r j)) - 2 * Real.sqrt (n * t) - t)
      then thermalRawProductWeight (repeatedThermalRatios n r) k else 0) ≤ Real.exp (-t) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := thermal_small_weight_sum (repeatedThermalRatios n r) (fun i => hr0 i.2)
    (fun i => hr1 i.2) ht
  simpa only [repeatedThermal_entropy, sqrt_two_thermal_copies, neg_mul, sub_add_eq_sub_sub] using! h

end CVQKD.Parallel.Probability


