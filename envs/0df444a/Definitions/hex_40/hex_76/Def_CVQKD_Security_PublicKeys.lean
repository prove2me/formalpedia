-- Prove2me | Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
-- name    : CVQKD_Security_PublicKeys
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:11.662136+00:00
-- url     : https://prove2.me/theorems/40764cd6-549b-5b18-95f5-a2e0f3b312ed
-- title:
--   CVQKD definitions for Security / PublicKeys
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Security.PublicKeys` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Common public hashing of the actual pair of raw strings. Every finite public record may remain inside the arbitrary retained Hilbert block E. Specifically, it provides `mismatchMass_eq_weightedTrace`, `mismatchMass_pairHash`, `pairHash`, `publicJointBlocks`, `publicJointIdeal`, `publicJointIdealBlocks`, `publicJointState`, `publicMismatchMass`, `weighted_pushforward_trace` (9 declarations in total).
--
--   Mathematically, these definitions belong to the composable trace-distance security definitions and flagged real/ideal output states layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Security.PublicKeys` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Security/PublicKeys.lean#L15-L98

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks

/-! Common public hashing of the actual pair of raw strings. Every finite
public record may remain inside the arbitrary retained Hilbert block E. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
namespace CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction

variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq Z] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def pairHash (h : Z → K) (ρ : Z × Z → HermitianTC E) : K × K → HermitianTC E :=
  pushforward (fun zz => (h zz.1, h zz.2)) ρ

omit [DecidableEq Z] in
/-- Finite deterministic postprocessing transports actual weighted probabilities. -/
theorem weighted_pushforward_trace (h : Z → K) (ρ : Z → HermitianTC E) (c : K → ℝ) :
    (∑ k, c k * realTrace (pushforward h ρ k)) = ∑ z, c (h z) * realTrace (ρ z) := by
  simp only [pushforward, map_sum, Finset.mul_sum, apply_ite realTrace, map_zero,
    mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

theorem mismatchMass_eq_weightedTrace (ρ : K × K → HermitianTC E) :
    mismatchMass ρ = ∑ ab, (if ab.1 = ab.2 then 0 else 1) * realTrace (ρ ab) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [mismatchMass, ite_mul, zero_mul, one_mul]

omit [DecidableEq Z] in
/-- Exact final-mismatch probability, including collisions of unequal raw strings. -/
theorem mismatchMass_pairHash (h : Z → K) (ρ : Z × Z → HermitianTC E) :
    mismatchMass (pairHash h ρ) =
      ∑ z, ∑ a, if h a = h z then 0 else realTrace (ρ (a,z)) := by
  rw [mismatchMass_eq_weightedTrace, pairHash, weighted_pushforward_trace,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [ite_mul, zero_mul, one_mul]

/-- Actual independent public PA seed and the two separately computed keys. -/
def publicJointBlocks (p : F → ℝ) (h : F → Z → K) (ρ : Z × Z → HermitianTC E) :
    F × (K × K) → HermitianTC E :=
  fun fab => p fab.1 • pairHash (h fab.1) ρ fab.2

def publicJointIdealBlocks (p : F → ℝ) (h : F → Z → K) (ρ : Z × Z → HermitianTC E) :
    F × (K × K) → HermitianTC E :=
  fun fab => p fab.1 • correlatedIdeal (pairHash (h fab.1) ρ) fab.2

def publicJointState (p : F → ℝ) (h : F → Z → K) (ρ : Z × Z → HermitianTC E) :
    HermitianTC (Blocks (F × (K × K)) E) := diagonalAssembly (publicJointBlocks p h ρ)

def publicJointIdeal (p : F → ℝ) (h : F → Z → K) (ρ : Z × Z → HermitianTC E) :
    HermitianTC (Blocks (F × (K × K)) E) := diagonalAssembly (publicJointIdealBlocks p h ρ)

def publicMismatchMass (p : F → ℝ) (h : F → Z → K) (ρ : Z × Z → HermitianTC E) : ℝ :=
  ∑ f, p f * mismatchMass (pairHash (h f) ρ)

end CVQKD.Security


