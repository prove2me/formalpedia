-- Prove2me | Definitions.hex_3b.hex_fb.Def_CVQKD_SecondSimplification_SourceFinite
-- name    : CVQKD_SecondSimplification_SourceFinite
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:16:40.298418+00:00
-- url     : https://prove2.me/theorems/3bfbb80b-70c2-5b9a-9214-07de48a8a2a7
-- title:
--   CVQKD Gaussian definitions for SecondSimplification / SourceFinite
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.SecondSimplification.SourceFinite` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Finite-ancillary contraction for the literal source cutoffs. Every channel action here is the existing finite amplification; no infinite amplification, dilation or source-replacement conclusion is assumed. Specifically, it provides `cutoffMatrix`, `finiteAncillaryCLM`, `finiteAncillaryMap`, `finiteAncillaryMap_norm_le`, `finiteAncillaryMap_positive`, `finiteAncillaryMap_trace`, `finiteCutoffChannel` (7 declarations in total).
--
--   Mathematically, these definitions belong to the pre-postprocessing operator inequality, averaged trace pairings, and Gaussian reference reductions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.SecondSimplification.SourceFinite` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/SourceFinite.lean#L19-L95

import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_f1.hex_86.Def_CVQKD_Channels_SourceConvergence
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_44.hex_29.Def_CVQKD_SecondSimplification_TraceNormCompleteness
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

/-! Finite-ancillary contraction for the literal source cutoffs. Every channel
action here is the existing finite amplification; no infinite amplification,
dilation or source-replacement conclusion is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter TopologicalSpace
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Channels CVQKD.Fock CVQKD.Purification CVQKD.Parallel.SourceReplacement CVQKD.Energy CVQKD.VirtualSymmetry ContinuousLinearMap
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def finiteAncillaryMap (N : SchrodingerCPTP H G) (I : Type) [Fintype I] :
    HermitianTC (Blocks I H) →ₗ[ℝ] HermitianTC (Blocks I G) :=
  liftPositive (finiteAmplification N.map I) (N.completely_positive I)

theorem finiteAncillaryMap_positive (N : SchrodingerCPTP H G) (I : Type) [Fintype I]
    {T : HermitianTC (Blocks I H)} (hT : Positive T) :
    Positive (finiteAncillaryMap N I T) := N.completely_positive I (toTC T) hT

theorem finiteAncillaryMap_trace (N : SchrodingerCPTP H G) (I : Type) [Fintype I]
    (T : HermitianTC (Blocks I H)) : realTrace (finiteAncillaryMap N I T) = realTrace T :=
  congrArg Complex.re (N.finiteAmplification_trace I (toTC T))

theorem finiteAncillaryMap_norm_le (N : SchrodingerCPTP H G) (I : Type) [Fintype I]
    (T : HermitianTC (Blocks I H)) : ‖finiteAncillaryMap N I T‖ ≤ ‖T‖ := by
  simpa only [one_mul] using positiveMap_norm_le (finiteAncillaryMap N I)
    (fun _ h => finiteAncillaryMap_positive N I h) (show (0 : ℝ) ≤ 1 by norm_num)
    (fun T _ => by rw [finiteAncillaryMap_trace, one_mul]) T

def finiteAncillaryCLM (N : SchrodingerCPTP H G) (I : Type) [Fintype I] :
    HermitianTC (Blocks I H) →L[ℝ] HermitianTC (Blocks I G) :=
  (finiteAncillaryMap N I).mkContinuous 1 (fun T => by
    simpa only [one_mul] using finiteAncillaryMap_norm_le N I T)

def cutoffMatrix (n K L : ℕ) : Matrix (CutoffIndex (Fin n) K) (CutoffIndex (Fin n) L) ℂ :=
  fun a b => if a.val = b.val then 1 else 0

def finiteCutoffChannel (n L : ℕ) (N : SchrodingerCPTP H G) :
    HermitianTC (EveSpace (Occupation (Fin n)) H) →L[ℝ]
      HermitianTC (EveSpace (Occupation (Fin n)) G) :=
  (sandwichCLM (eveCutoffInclude L).toContinuousLinearMap).comp
    ((finiteAncillaryCLM N (CutoffIndex (Fin n) L)).comp (sandwichCLM (eveCutoffCoordinates L)))

end CVQKD.SecondSimplification


