-- Prove2me | Definitions.hex_2a.hex_da.Def_CVQKD_SecondSimplification_ProjectedRecovery
-- name    : CVQKD_SecondSimplification_ProjectedRecovery
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:23:00.974284+00:00
-- url     : https://prove2.me/theorems/2ada2a35-3042-5dc6-9a1b-55a5d747d14c
-- title:
--   CVQKD Gaussian definitions for SecondSimplification / ProjectedRecovery
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.SecondSimplification.ProjectedRecovery` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Full-copy auxiliary recovery by projection followed by the existing finite recovery. The full-copy vacuum fallback is absent. The finite recovery's internal support-complement fallback and input-first transpose convention remain. Specifically, it provides `copyProjectionCLM`, `copyProjectionCLM_norm_le`, `copyProjectionCLM_positive`, `copyProjectionCLM_trace_le`, `projectedCanonicalDensity`, `projectedCanonicalDensity_integrable` (6 declarations in total).
--
--   Mathematically, these definitions belong to the pre-postprocessing operator inequality, averaged trace pairings, and Gaussian reference reductions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.SecondSimplification.ProjectedRecovery` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/ProjectedRecovery.lean#L17-L96

import Definitions.hex_78.hex_08.Def_CVQKD_Amplitude_CanonicalLifting
import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_d2.hex_40.Def_CVQKD_Channels_Normal_GaussExt
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_a9.hex_32.Def_CVQKD_Purification_PhysicalFlagProperties
import Definitions.hex_77.hex_33.Def_CVQKD_Purification_PhysicalFlagProperties_GaussExt
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_4c.hex_3b.Def_CVQKD_TraceClass_MatrixInterface
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_b8.hex_95.Def_CVQKD_VirtualSymmetry_CanonicalComparison
import Definitions.hex_5c.hex_c9.Def_CVQKD_VirtualSymmetry_ControlledTransport
import Definitions.hex_fc.hex_ea.Def_CVQKD_VirtualSymmetry_ControlledTransportMarginal
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_77.hex_2a.Def_CVQKD_VirtualSymmetry_FlagUndo
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Definitions.hex_ec.hex_85.Def_CVQKD_VirtualSymmetry_MeasuredRecovery
import Definitions.hex_d5.hex_f4.Def_CVQKD_VirtualSymmetry_MeasuredRecovery_GaussExt

/-! Full-copy auxiliary recovery by projection followed by the existing finite
recovery. The full-copy vacuum fallback is absent. The finite recovery's
internal support-complement fallback and input-first transpose convention remain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical CVQKD.Resolution
open MeasureTheory
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Heterodyne CVQKD.Invariant CVQKD.Operator CVQKD.Amplitude CVQKD.VirtualSymmetry CVQKD.Channels ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The actual finite canonical-copy projection; no complementary state is added. -/
def copyProjectionCLM (n K : ℕ) : HermitianTC (CanonicalCopy n) →L[ℝ] HermitianTC (ABFinite n K) :=
  sandwichCLM (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint

theorem copyProjectionCLM_positive (n K : ℕ) {T : HermitianTC (CanonicalCopy n)}
    (hT : Positive T) : Positive (copyProjectionCLM n K T) := sandwichMap_positive _ hT

theorem copyProjectionCLM_trace_le (n K : ℕ) {T : HermitianTC (CanonicalCopy n)}
    (hT : Positive T) : realTrace (copyProjectionCLM n K T) ≤ realTrace T := by
  have hC : ‖(cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint‖ ≤ 1 := by
    simpa only [adjoint.norm_map] using isometry_norm_le (cutoffInclude (ABModes n) K)
  have hb := sandwichMap_trace_le (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint hT
  have hs : ‖(cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (cutoffInclude (ABModes n) K).toContinuousLinearMap.adjoint]
  exact hb.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs hT.trace_nonneg)

theorem copyProjectionCLM_norm_le (n K : ℕ) (T : HermitianTC (CanonicalCopy n)) :
    ‖copyProjectionCLM n K T‖ ≤ ‖T‖ :=
  sandwichMap_contraction _
    (by simpa only [adjoint.norm_map] using isometry_norm_le (cutoffInclude (ABModes n) K)) T

/-- Literal projected canonical density. -/
def projectedCanonicalDensity (n K : ℕ) (A : Set (Records n))
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Records n) : HermitianTC (ABFinite n K) :=
  copyProjectionCLM n K (acceptedDensity n A (canonicalInput n K ρ) z)

theorem projectedCanonicalDensity_integrable (n K : ℕ) {A : Set (Records n)}
    (hA : MeasurableSet A) (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) :
    Integrable (projectedCanonicalDensity n K A ρ) (recordMeasure n) :=
  (copyProjectionCLM n K).integrable_comp (integrable_acceptedDensity n hA _)

end CVQKD.SecondSimplification


