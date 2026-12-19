-- Prove2me | Definitions.hex_ae.hex_b7.Def_CVQKD_V035Parallel_Classical_Extraction
-- name    : CVQKD_V035Parallel_Classical_Extraction
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:08.092696+00:00
-- url     : https://prove2.me/theorems/aeb77864-f29f-59d5-82b4-c7dcb336d6f4
-- title:
--   CVQKD Gaussian definitions for V035Parallel / Classical / Extraction
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.V035Parallel.Classical.Extraction` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The v0.35 good/bad joint-key argument. All norms are the existing Hermitian trace norms. The accepted state remains subnormalised, and the ideal always has its actual public/Eve marginal. No optical premise is used in these general classical processing theorems. Specifically, it provides `correlatedIdeal_sub`, `jointDefect`, `jointDefect_copyKey`, `jointDefect_eq_distance` (4 declarations in total).
--
--   Mathematically, these definitions belong to the v0.35/v0.36 parallel optical measurement and classical extraction interfaces layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.V035Parallel.Classical.Extraction` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/V035Parallel/Classical/Extraction.lean#L20-L76

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The v0.35 good/bad joint-key argument.  All norms are the existing
Hermitian trace norms. The accepted state remains subnormalised, and the
ideal always has its actual public/Eve marginal. No optical premise is used
in these general classical processing theorems. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open scoped BigOperators Classical ComplexOrder
namespace CVQKD.V035Parallel.Classical
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD.Parallel.Extraction CVQKD.Security

variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq Z] [DecidableEq K] [Nonempty K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def jointDefect (ρ : K × K → HermitianTC E) : ℝ :=
  (1 / 2 : ℝ) * blockNorm (fun ab => ρ ab - correlatedIdeal ρ ab)

theorem jointDefect_eq_distance (ρ : K × K → HermitianTC E) :
    jointDefect ρ = (1 / 2 : ℝ) *
      ‖diagonalAssembly ρ - diagonalAssembly (correlatedIdeal ρ)‖ := by
  simp only [jointDefect, ← diagonalAssembly_sub, diagonalAssembly_norm, blockNorm]

theorem correlatedIdeal_sub (ρ σ : K × K → HermitianTC E) :
    correlatedIdeal (fun ab => ρ ab - σ ab) =
      fun ab => correlatedIdeal ρ ab - correlatedIdeal σ ab := by
  funext ab
  rcases ab with ⟨a,b⟩
  simp only [correlatedIdeal_apply, Finset.sum_sub_distrib, smul_sub]
  split_ifs <;> simp

/-- A matching pair has exactly the single-key secrecy defect. -/
theorem jointDefect_copyKey (ω : K → HermitianTC E) :
    jointDefect (copyKey ω) = keyDefect ω := by
  have hm : bobMarginal (copyKey ω) = ω := by
    funext b
    simp [bobMarginal, copyKey]
  rw [jointDefect_eq_distance, correlatedIdeal, hm, copyKey_distance,
    ← keyDefect_eq_distance]

end CVQKD.V035Parallel.Classical


