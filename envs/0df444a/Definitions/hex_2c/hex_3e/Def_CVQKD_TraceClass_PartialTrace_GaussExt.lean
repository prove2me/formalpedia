-- Prove2me | Definitions.hex_2c.hex_3e.Def_CVQKD_TraceClass_PartialTrace_GaussExt
-- name    : CVQKD_TraceClass_PartialTrace_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:01.594747+00:00
-- url     : https://prove2.me/theorems/2c3ef507-1030-5667-b3f4-e60a70690fa3
-- title:
--   CVQKD Gaussian definitions for TraceClass / PartialTrace (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.PartialTrace` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_TraceClass_PartialTrace` with the additional declarations required specifically by the Gaussian-modulation proof. Specifically, it provides `traceFinite`, `traceFinite_positive`, `traceFinite_trace` (3 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.PartialTrace` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/TraceClass/PartialTrace.lean#L42-L59

import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_64.hex_26.Def_CVQKD_TraceClass_PartialTrace
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder ComplexConjugate
namespace CVQKD.TraceClass
open CVQKD.Operator ContinuousLinearMap Matrix
variable {I L F : Type*} [Fintype I] [Fintype L]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Trace over the finite register is the finite sum of diagonal blocks. -/
def traceFinite : TC (Blocks I F) →ₗ[ℂ] TC F :=
  ∑ i : I, crossMap (coord (F := F) i) (coord (F := F) i)

theorem traceFinite_trace (T : TC (Blocks I F)) : trace (traceFinite T) = trace T := by
  change trace ((∑ i, crossMap (coord i) (coord i)) T) = _
  simp only [LinearMap.sum_apply, map_sum]
  exact (trace_eq_sum_block T).symm

theorem traceFinite_positive (T : TC (Blocks I F)) (hT : T.val.IsPositive) :
    (traceFinite T).val.IsPositive := by
  have hp := isPositive_sum (T := fun i : I => coord (F := F) i ∘L T.val ∘L (coord (F := F) i).adjoint)
    Finset.univ (fun i _ => hT.conj_adjoint (coord (F := F) i))
  have he : (traceFinite T).val = ∑ i, coord i ∘L T.val ∘L (coord i).adjoint := by
    simp only [traceFinite, LinearMap.sum_apply, Submodule.coe_sum, crossMap]
    rfl
  rw [he]
  exact hp

end CVQKD.TraceClass


