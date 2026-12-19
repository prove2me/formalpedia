-- Prove2me | Definitions.hex_7a.hex_ff.Def_CVQKD_Channels_ConditionalSource
-- name    : CVQKD_Channels_ConditionalSource
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:47.894042+00:00
-- url     : https://prove2.me/theorems/7aff12af-5196-52f7-8ed7-6ab575431bb7
-- title:
--   CVQKD Gaussian definitions for Channels / ConditionalSource
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Channels.ConditionalSource` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Exact conditional mixed source identity. Limits of channel inputs use the genuine Hermitian trace norm and its proved continuous channel action. Specifically, it provides `conditionalCutoff`, `conditionalCutoff_tendsto` (2 declarations in total).
--
--   Mathematically, these definitions belong to the whole-block trace-class CPTP attack channels and prepare-and-measure density models layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Channels.ConditionalSource` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Channels/ConditionalSource.lean#L18-L43

import Definitions.hex_85.hex_ed.Def_CVQKD_Channels_SourceApproximation
import Definitions.hex_73.hex_32.Def_CVQKD_Channels_SourceState
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt

/-! Exact conditional mixed source identity. Limits of channel inputs use the
genuine Hermitian trace norm and its proved continuous channel action. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter
namespace CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def conditionalCutoff (n : ℕ) (p : Parameter) (L : ℕ) (x : Space (Fin n)) : Space (Fin n) :=
  eveBra x (evePhotonCutoff L (source n p))

theorem conditionalCutoff_tendsto (n : ℕ) (p : Parameter) (x : Space (Fin n)) :
    Tendsto (fun L => conditionalCutoff n p L x) atTop (nhds (eveBra x (source n p))) :=
  (eveBra x).continuous.tendsto _ |>.comp (evePhotonCutoff_tendsto (source n p))

end CVQKD.Channels


