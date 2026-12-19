-- Prove2me | Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
-- name    : CVQKD_Parallel_Extraction_Blocks
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:09.132862+00:00
-- url     : https://prove2.me/theorems/da9ac80b-c5be-5b36-afc2-5a0f8b83df13
-- title:
--   CVQKD definitions for Parallel / Extraction / Blocks
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Extraction.Blocks` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Finite classical blocks, with the unhalved sum of genuine block norms. The generic normed-space algebra will be instantiated with HermitianTC. Specifically, it provides `ProbabilityWeights`, `TwoUniversal`, `blockNorm`, `blockNorm_add_le`, `blockNorm_le_insert`, `blockNorm_nonneg`, `blockNorm_sub_le`, `centered`, `centered_blockNorm_le`, `centered_sub`, and 9 further auxiliary declarations (19 declarations in total).
--
--   Mathematically, these definitions belong to the parallel information reconciliation, verification tagging, and leftover-hashing privacy amplification layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Extraction.Blocks` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Extraction/Blocks.lean#L13-L125

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Finite classical blocks, with the unhalved sum of genuine block norms.
The generic normed-space algebra will be instantiated with HermitianTC. -/
noncomputable section
open scoped BigOperators
namespace CVQKD.Parallel.Extraction

variable {Z K F V : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Probability weights of an independent public seed. -/
def ProbabilityWeights (p : F → ℝ) : Prop := (∀ f, 0 ≤ p f) ∧ ∑ f, p f = 1

/-- Collision probability, with no charge for the seed alphabet. -/
def TwoUniversal (p : F → ℝ) (h : F → Z → K) : Prop :=
  ∀ z z', z ≠ z' → (∑ f, p f * if h f z = h f z' then 1 else 0) ≤
    (Fintype.card K : ℝ)⁻¹

/-- Unhalved integrated norm for finite classical blocks. -/
def blockNorm (x : Z → V) : ℝ := ∑ z, ‖x z‖

/-- Deterministic classical postprocessing, preserving the quantum block. -/
def pushforward (h : Z → K) (x : Z → V) (k : K) : V :=
  ∑ z, if h z = k then x z else 0

/-- Replace only the key by a uniform key, retaining its actual marginal. -/
def uniformKey (x : K → V) (_k : K) : V :=
  (Fintype.card K : ℝ)⁻¹ • ∑ k, x k

def centered (x : K → V) (k : K) : V := x k - uniformKey x k

/-- Half trace distance from uniform key times the actual retained marginal. -/
def keyDefect (x : K → V) : ℝ := (1 / 2 : ℝ) * blockNorm (centered x)

/-- Actual public-seed secrecy distance after hashing. -/
def secrecyDefect (p : F → ℝ) (h : F → Z → K) (x : Z → V) : ℝ :=
  ∑ f, p f * keyDefect (pushforward (h f) x)

omit [NormedSpace ℝ V] in
@[simp] theorem sum_pushforward (h : Z → K) (x : Z → V) :
    ∑ k, pushforward h x k = ∑ z, x z := by
  classical
  simp only [pushforward]
  rw [Finset.sum_comm]
  simp

omit [Fintype K] [NormedSpace ℝ V] in
@[simp] theorem pushforward_sub (h : Z → K) (x y : Z → V) :
    pushforward h (fun z => x z - y z) = fun k => pushforward h x k - pushforward h y k := by
  funext k
  simp only [pushforward, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs <;> simp

omit [DecidableEq K] in
@[simp] theorem uniformKey_sub (x y : K → V) :
    uniformKey (fun k => x k - y k) = fun k => uniformKey x k - uniformKey y k := by
  funext k
  simp only [uniformKey, Finset.sum_sub_distrib, smul_sub]

omit [DecidableEq K] in
@[simp] theorem centered_sub (x y : K → V) :
    centered (fun k => x k - y k) = fun k => centered x k - centered y k := by
  funext k
  simp only [centered, uniformKey_sub]
  abel

omit [NormedSpace ℝ V] in
theorem blockNorm_nonneg (x : Z → V) : 0 ≤ blockNorm x :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

omit [NormedSpace ℝ V] in
theorem blockNorm_add_le (x y : Z → V) :
    blockNorm (fun z => x z + y z) ≤ blockNorm x + blockNorm y := by
  simpa only [blockNorm, Finset.sum_add_distrib] using
    Finset.sum_le_sum (s := Finset.univ) (fun z _ => norm_add_le (x z) (y z))

omit [NormedSpace ℝ V] in
theorem blockNorm_sub_le (x y : Z → V) :
    blockNorm (fun z => x z - y z) ≤ blockNorm x + blockNorm y := by
  simpa only [blockNorm, Finset.sum_add_distrib] using
    Finset.sum_le_sum (s := Finset.univ) (fun z _ => norm_sub_le (x z) (y z))

omit [NormedSpace ℝ V] in
theorem blockNorm_le_insert (x y : Z → V) :
    blockNorm x ≤ blockNorm y + blockNorm (fun z => x z - y z) := by
  have h := blockNorm_add_le y (fun z => x z - y z)
  simpa only [add_sub_cancel] using h

omit [DecidableEq K] in
theorem uniformKey_blockNorm [Nonempty K] (x : K → V) :
    blockNorm (uniformKey x) = ‖∑ k, x k‖ := by
  have hc : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [blockNorm, uniformKey, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

omit [DecidableEq K] in
theorem uniformKey_blockNorm_le [Nonempty K] (x : K → V) :
    blockNorm (uniformKey x) ≤ blockNorm x := by
  rw [uniformKey_blockNorm]
  exact norm_sum_le _ _

omit [DecidableEq K] in
theorem centered_blockNorm_le [Nonempty K] (x : K → V) :
    blockNorm (centered x) ≤ 2 * blockNorm x := by
  have h := blockNorm_sub_le x (uniformKey x)
  have hu := uniformKey_blockNorm_le x
  change blockNorm (centered x) ≤ _ at h
  linarith

end CVQKD.Parallel.Extraction


