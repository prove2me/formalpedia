-- Prove2me | Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
-- name    : CVQKD_TraceClass_TraceNormBlocks_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:24.427792+00:00
-- url     : https://prove2.me/theorems/73755030-ad43-5a2d-b202-ab3d87b68a0b
-- title:
--   CVQKD Gaussian definitions for TraceClass / TraceNormBlocks (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.TraceNormBlocks` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_TraceClass_TraceNormBlocks` with the additional declarations required specifically by the Gaussian-modulation proof. Actual trace norm of finite classical flag blocks, with arbitrary Hilbert entries. All sums are finite and no completeness in operator norm is asserted. Specifically, it provides `discardFlag`, `discardFlagCLM`, `discardFlag_diagonalAssembly`, `discardFlag_norm_le`, `discardFlag_positive`, `discardFlag_toTC`, `discardFlag_trace` (7 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.TraceNormBlocks` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/TraceClass/TraceNormBlocks.lean#L150-L181

import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_2c.hex_3e.Def_CVQKD_TraceClass_PartialTrace_GaussExt
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

/-! Actual trace norm of finite classical flag blocks, with arbitrary Hilbert
entries. All sums are finite and no completeness in operator norm is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical
namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {J E : Type*} [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Discard only the finite register, retaining the entire arbitrary Hilbert E. -/
def discardFlag : HermitianTC (Blocks J E) →ₗ[ℝ] HermitianTC E :=
  liftPositive traceFinite traceFinite_positive

@[simp] theorem discardFlag_toTC (T : HermitianTC (Blocks J E)) :
    toTC (discardFlag T) = traceFinite (toTC T) := rfl

theorem discardFlag_positive {T : HermitianTC (Blocks J E)} (hT : Positive T) :
    Positive (discardFlag T) := traceFinite_positive (toTC T) hT

@[simp] theorem discardFlag_trace (T : HermitianTC (Blocks J E)) :
    realTrace (discardFlag T) = realTrace T :=
  congrArg Complex.re (traceFinite_trace (toTC T))

theorem discardFlag_norm_le (T : HermitianTC (Blocks J E)) : ‖discardFlag T‖ ≤ ‖T‖ := by
  have h := positiveMap_norm_le discardFlag (fun _ h => discardFlag_positive h)
    (k := 1) zero_le_one (fun A _ => by rw [discardFlag_trace, one_mul]) T
  simpa only [one_mul] using h

def discardFlagCLM : HermitianTC (Blocks J E) →L[ℝ] HermitianTC E :=
  discardFlag.mkContinuous 1 (fun T => by simpa only [one_mul] using discardFlag_norm_le T)

@[simp] theorem discardFlag_diagonalAssembly (T : J → HermitianTC E) :
    discardFlag (diagonalAssembly T) = ∑ j, T j := by
  apply operator_injective
  change (traceFinite (toTC (diagonalAssembly T))).val = operator (∑ j, T j)
  have he : traceFinite (toTC (diagonalAssembly T)) = ∑ j, toTC (T j) := by
    simp only [traceFinite, LinearMap.sum_apply]
    change (∑ j, block (toTC (diagonalAssembly T)) j j) = _
    simp only [block_diagonalAssembly, ite_true]
  rw [he, map_sum, Submodule.coe_sum]
  rfl

end CVQKD.TraceClass.HermitianTC


