-- Prove2me | Definitions.hex_4a.hex_b6.Def_CVQKD_Parallel_Probability_ThermalProduct
-- name    : CVQKD_Parallel_Probability_ThermalProduct
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:04.977971+00:00
-- url     : https://prove2.me/theorems/4ab692e6-dfba-5eef-ad2d-6bfa3e055335
-- title:
--   CVQKD Gaussian definitions for Parallel / Probability / ThermalProduct
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Probability.ThermalProduct` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Specifically, it provides `ThermalProductSupport`, `hasSum_finite_product`, `repeatedThermalRatios`, `repeatedThermal_entropy`, `thermalProductCentered`, `thermalProductEntropy`, `thermalProductSurprisal`, `thermalProductSurprisal_eq_neg_log`, `thermalProductWeight`, `thermalProductWeight_pos`, and 5 further auxiliary declarations (15 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Probability.ThermalProduct` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Probability/ThermalProduct.lean#L31-L157

import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_f6.hex_36.Def_CVQKD_Parallel_Probability_Common
import Definitions.hex_7f.hex_7f.Def_CVQKD_Parallel_Probability_ThermalEntropy
import Definitions.hex_49.hex_32.Def_CVQKD_Parallel_Probability_ThermalMGF
import Theorems.hex_15.hex_47.Thm_CVQKD_Parallel_Probability_hasSum_fin_product
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

set_option maxHeartbeats 800000
noncomputable section
open scoped BigOperators
namespace CVQKD.Parallel.Probability
open CVQKD.Components

/-- Finite independent scalar products, established by convergent weighted sums. -/
theorem hasSum_finite_product {ι : Type*} [Fintype ι] (α : ι → Type*)
    (f : (i : ι) → α i → ℝ) (s : ι → ℝ)
    (hf : ∀ i, HasSum (f i) (s i)) (hn : ∀ i x, 0 ≤ f i x) :
    HasSum (fun x : (i : ι) → α i => ∏ i, f i (x i)) (∏ i, s i) := by
  classical
  let e := Fintype.equivFin ι
  let E := Equiv.piCongrLeft α e.symm
  have h := hasSum_fin_product (Fintype.card ι) (fun j => α (e.symm j))
    (fun j => f (e.symm j)) (fun j => s (e.symm j))
    (fun j => hf (e.symm j)) (fun j => hn (e.symm j))
  rw [← E.hasSum_iff]
  convert! h using 1
  · ext x
    exact (Fintype.prod_equiv e.symm _ _ (fun j => by simp [E])).symm
  · exact (e.symm.prod_comp s).symm

/-- Explicit independent product of occupied scalar thermal supports. -/
abbrev ThermalProductSupport {ι : Type*} (r : ι → ℝ) := (i : ι) → ThermalSupport (r i)

/-- Product weight, with one factor for every specified coordinate. -/
def thermalProductWeight {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (k : ThermalProductSupport r) : ℝ := ∏ i, thermalWeight (r i) (k i).val

def thermalProductSurprisal {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (k : ThermalProductSupport r) : ℝ := ∑ i, thermalSurprisal (r i) (k i)

def thermalProductEntropy {ι : Type*} [Fintype ι] (r : ι → ℝ) : ℝ :=
  ∑ i, thermalEntropy (r i)

def thermalProductCentered {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (k : ThermalProductSupport r) : ℝ :=
  thermalProductSurprisal r k - thermalProductEntropy r

theorem thermalProductWeight_pos {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (k : ThermalProductSupport r) : 0 < thermalProductWeight r k :=
  Finset.prod_pos (fun i _hi => (k i).property)

/-- Literal product surprisal; every logged factor and product is positive. -/
theorem thermalProductSurprisal_eq_neg_log {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (k : ThermalProductSupport r) :
    thermalProductSurprisal r k = -Real.log (thermalProductWeight r k) := by
  dsimp [thermalProductSurprisal, thermalProductWeight, thermalSurprisal]
  rw [Real.log_prod (fun i _hi => (k i).property.ne'), Finset.sum_neg_distrib]

/-- Exact finite-product centered exponential sum. Independence is supplied by
this explicit product distribution, not by an additional premise. -/
theorem thermalProduct_centered_exponential_hasSum {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {z : ℝ} (hz : z < 1) :
    HasSum (fun k : ThermalProductSupport r => thermalProductWeight r k *
      Real.exp (z * thermalProductCentered r k)) (Real.exp (∑ i, thermalCumulant (r i) z)) := by
  have h := hasSum_finite_product (fun i => ThermalSupport (r i))
    (fun i k => thermalWeight (r i) k.val *
      Real.exp (z * (thermalSurprisal (r i) k - thermalEntropy (r i))))
    (fun i => Real.exp (thermalCumulant (r i) z))
    (fun i => thermal_centered_exponential_hasSum (hr0 i) (hr1 i) hz)
    (fun i k => mul_nonneg k.property.le (Real.exp_pos _).le)
  convert! h using 1
  · ext k
    dsimp [thermalProductWeight, thermalProductCentered, thermalProductSurprisal,
      thermalProductEntropy]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
  · exact Real.exp_sum _ _

theorem thermalProduct_cumulant_upper {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (∑ i, thermalCumulant (r i) z) ≤ (Fintype.card ι : ℝ) * z ^ 2 / (2 * (1 - z)) := by
  calc
    _ ≤ ∑ _i : ι, z ^ 2 / (2 * (1 - z)) :=
      Finset.sum_le_sum (fun i _hi => thermalCumulant_upper (hr0 i) (hr1 i) hz0 hz1)
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem thermalProduct_cumulant_lower {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {z : ℝ} (hz : z ≤ 0) :
    (∑ i, thermalCumulant (r i) z) ≤ (Fintype.card ι : ℝ) * z ^ 2 / 2 := by
  calc
    _ ≤ ∑ _i : ι, z ^ 2 / 2 :=
      Finset.sum_le_sum (fun i _hi => thermalCumulant_lower (hr0 i) (hr1 i) hz)
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- Exact thermal-product upper tail, including arbitrarily many vacuum factors. -/
theorem thermalProduct_upper_tail {ι : Type*} [Fintype ι] [Nonempty ι]
    (r : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {t : ℝ} (ht : 0 < t) :
    (∑' k : ThermalProductSupport r,
      if Real.sqrt (2 * (Fintype.card ι : ℝ) * t) + t < thermalProductCentered r k
      then thermalProductWeight r k else 0) ≤ Real.exp (-t) := by
  apply weighted_subgamma_upper_tail (thermalProductWeight r) (thermalProductCentered r)
    (fun k => (thermalProductWeight_pos r k).le)
    (fun z => Real.exp (∑ i, thermalCumulant (r i) z))
    (by exact_mod_cast Fintype.card_pos) ht
  · intro z hz0 hz1
    exact thermalProduct_centered_exponential_hasSum r hr0 hr1 hz1
  · intro z hz0 hz1
    exact Real.exp_le_exp.mpr (thermalProduct_cumulant_upper r hr0 hr1 hz0 hz1)

/-- Exact thermal-product lower tail, with no linear t term. -/
theorem thermalProduct_lower_tail {ι : Type*} [Fintype ι] [Nonempty ι]
    (r : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {t : ℝ} (ht : 0 < t) :
    (∑' k : ThermalProductSupport r,
      if thermalProductCentered r k < -Real.sqrt (2 * (Fintype.card ι : ℝ) * t)
      then thermalProductWeight r k else 0) ≤ Real.exp (-t) := by
  apply weighted_subgaussian_lower_tail (thermalProductWeight r) (thermalProductCentered r)
    (fun k => (thermalProductWeight_pos r k).le)
    (fun z => Real.exp (∑ i, thermalCumulant (r i) z))
    (by exact_mod_cast Fintype.card_pos) ht
  · intro z hz
    exact thermalProduct_centered_exponential_hasSum r hr0 hr1 (by linarith)
  · intro z hz
    exact Real.exp_le_exp.mpr (thermalProduct_cumulant_lower r hr0 hr1 hz)

/-- n literal copies of d thermal factors, indexed by the copy/factor pair. -/
def repeatedThermalRatios (n : ℕ) {d : ℕ} (r : Fin d → ℝ) : Fin n × Fin d → ℝ :=
  fun i => r i.2

theorem repeatedThermal_entropy (n : ℕ) {d : ℕ} (r : Fin d → ℝ) :
    thermalProductEntropy (repeatedThermalRatios n r) = n * ∑ j, thermalEntropy (r j) := by
  simp [thermalProductEntropy, repeatedThermalRatios, Fintype.sum_prod_type, nsmul_eq_mul]

end CVQKD.Parallel.Probability


