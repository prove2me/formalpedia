-- Prove2me | Definitions.hex_8f.hex_d0.Def_CVQKD_Channels_PM_GaussExt
-- name    : CVQKD_Channels_PM_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:16:48.108806+00:00
-- url     : https://prove2.me/theorems/8fd00e62-8976-57ba-8473-3e41734ca1d7
-- title:
--   CVQKD Gaussian definitions for Channels / PM (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Channels.PM` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_Channels_PM` with the additional declarations required specifically by the Gaussian-modulation proof. Direct mixed-state prepare-and-measure bridge for whole-block Schrödinger CPTP maps into Bob and arbitrary complete separable Eve. All states and record densities are the actual trace-class operators; no dilation is supplied. Specifically, it provides `mixedAttackedState`, `mixedAttackedState_positive`, `mixedAttackedState_trace`, `mixedModulationDensity`, `mixedPMDensity` (5 declarations in total).
--
--   Mathematically, these definitions belong to the whole-block trace-class CPTP attack channels and prepare-and-measure density models layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Channels.PM` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Channels/PM.lean#L24-L85

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_f1.hex_86.Def_CVQKD_Channels_SourceConvergence
import Definitions.hex_73.hex_32.Def_CVQKD_Channels_SourceState
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_d7.hex_bb.Def_CVQKD_Parallel_SourceReplacement_Coordinates
import Definitions.hex_42.hex_ba.Def_CVQKD_Parallel_SourceReplacement_Law
import Definitions.hex_27.hex_78.Def_CVQKD_Parallel_SourceReplacement_Law_GaussExt
import Definitions.hex_95.hex_0a.Def_CVQKD_Parallel_SourceReplacement_Regrouping
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Direct mixed-state prepare-and-measure bridge for whole-block Schrödinger
CPTP maps into Bob and arbitrary complete separable Eve. All states and record
densities are the actual trace-class operators; no dilation is supplied. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Actual source action regrouped into the established AB/Eve input space. -/
def mixedAttackedState (n : ℕ) (p : Parameter) (N : BlockChannel n E) :
    HermitianTC (EveSpace (Occupation (ABModes n)) E) :=
  sandwichMap (abEveSplit (E := E) n).symm.toLinearIsometry.toContinuousLinearMap (sourceState n p N)

theorem mixedAttackedState_positive (n : ℕ) (p : Parameter) (N : BlockChannel n E) :
    Positive (mixedAttackedState n p N) :=
  sandwichMap_positive _ (sourceState_positive n p N)

@[simp] theorem mixedAttackedState_trace (n : ℕ) (p : Parameter) (N : BlockChannel n E) :
    realTrace (mixedAttackedState n p N) = 1 := by
  have h := congrArg Complex.re (trace_isometry
    (abEveSplit (E := E) n).symm.toLinearIsometry (toTC (sourceState n p N)))
  change realTrace (mixedAttackedState n p N) = realTrace (sourceState n p N) at h
  exact h.trans (sourceState_trace n p N)

def mixedPMDensity (n : ℕ) (p : Parameter) (N : BlockChannel n E) (z : Records n) : HermitianTC E :=
  (aliceDensity n p z.1 * (Real.pi ^ n)⁻¹) • preparedDensity n N (preparation n p z.1) z.2

def mixedModulationDensity (n : ℕ) (p : Parameter) (N : BlockChannel n E)
    (z : Records n) : HermitianTC E :=
  (gaussianDensity n (modulationVariance p) z.1 * (Real.pi ^ n)⁻¹) • preparedDensity n N z.1 z.2

end CVQKD.Channels


