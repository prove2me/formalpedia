-- Prove2me | Definitions.hex_5c.hex_c9.Def_CVQKD_VirtualSymmetry_ControlledTransport
-- name    : CVQKD_VirtualSymmetry_ControlledTransport
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:30.890142+00:00
-- url     : https://prove2.me/theorems/5cc96604-1fc0-5a7e-a3c4-bb547d9a6bf7
-- title:
--   CVQKD Gaussian definitions for VirtualSymmetry / ControlledTransport
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.VirtualSymmetry.ControlledTransport` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. A finite-input positive trace-preserving map followed by the literal controlled honest-record change and flag discard. Every norm bound is derived from positivity and trace preservation in the actual trace norm. Specifically, it provides `controlledBranch`, `controlledBranch_apply`, `controlledBranch_positive`, `controlledImage`, `controlledImage_eq_sum`, `discardedMap`, `discardedMap_apply`, `discardedMap_positive`, `discardedMap_trace` (9 declarations in total).
--
--   Mathematically, these definitions belong to the virtual Gaussian symmetrization and canonical physical-transport comparisons layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.VirtualSymmetry.ControlledTransport` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/VirtualSymmetry/ControlledTransport.lean#L17-L60

import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_77.hex_2a.Def_CVQKD_VirtualSymmetry_FlagUndo
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! A finite-input positive trace-preserving map followed by the literal
controlled honest-record change and flag discard. Every norm bound is derived
from positivity and trace preservation in the actual trace norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure TopologicalSpace
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Invariant ContinuousLinearMap
variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def controlledBranch (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E)) (j : J) :
    FiniteReference (I := I) →L[ℝ] HermitianTC E := (diagonalBlock j).comp Φ

def discardedMap (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E)) :
    FiniteReference (I := I) →L[ℝ] HermitianTC E := discardFlagCLM.comp Φ

/-- The actual recovered and controlled full-record field with only J discarded. -/
def controlledImage (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (f : Outcome n × Outcome n → FiniteReference (I := I))
    (z : Outcome n × Outcome n) : HermitianTC E :=
  discardFlag (undoClassicalFlag n U (fun z => Φ (f z)) z)

@[simp] theorem controlledBranch_apply
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E)) (j : J)
    (T : FiniteReference (I := I)) : controlledBranch Φ j T = diagonalBlock j (Φ T) := rfl

@[simp] theorem discardedMap_apply
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (T : FiniteReference (I := I)) : discardedMap Φ T = discardFlag (Φ T) := rfl

@[simp] theorem controlledImage_eq_sum (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (f : Outcome n × Outcome n → FiniteReference (I := I)) (z : Outcome n × Outcome n) :
    controlledImage n U Φ f z = ∑ j, controlledBranch Φ j (f (recordAction n (U j) z)) := by
  exact discardFlag_diagonalAssembly _

theorem controlledBranch_positive
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T)) (j : J)
    {T : FiniteReference (I := I)} (hT : Positive T) : Positive (controlledBranch Φ j T) :=
  diagonalBlock_positive j (hΦ T hT)

theorem discardedMap_positive
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    {T : FiniteReference (I := I)} (hT : Positive T) : Positive (discardedMap Φ T) :=
  discardFlag_positive (hΦ T hT)

theorem discardedMap_trace
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (ht : ∀ T, Positive T → realTrace (Φ T) = realTrace T)
    {T : FiniteReference (I := I)} (hT : Positive T) : realTrace (discardedMap Φ T) = realTrace T := by
  rw [discardedMap_apply, discardFlag_trace, ht T hT]

end CVQKD.VirtualSymmetry


