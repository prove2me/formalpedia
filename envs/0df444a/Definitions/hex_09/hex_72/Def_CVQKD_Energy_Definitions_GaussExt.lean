-- Prove2me | Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
-- name    : CVQKD_Energy_Definitions_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:45.919687+00:00
-- url     : https://prove2.me/theorems/0972639c-421b-5d05-b40b-566abe357b54
-- title:
--   CVQKD Gaussian definitions for Energy / Definitions (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Energy.Definitions` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_Energy_Definitions` with the additional declarations required specifically by the Gaussian-modulation proof. Literal definitions for the whole-block energy milestone. These definitions assert no spectral identity or output approximation. The old optical vectors, physical photon projectors, accepted density and component data are unchanged. Specifically, it provides `AcceptanceBallBound`, `amplitudeBall`, `ballEffect`, `photonBallTail`, `weightedDensity` (5 declarations in total).
--
--   Mathematically, these definitions belong to the energy-test moment and radial-ball tail estimates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Energy.Definitions` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Energy/Definitions.lean#L14-L52

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt

/-! Literal definitions for the whole-block energy milestone. These definitions
assert no spectral identity or output approximation. The old optical vectors,
physical photon projectors, accepted density and component data are unchanged. -/
noncomputable section
open scoped BigOperators ComplexOrder Classical CVQKD.Resolution
open MeasureTheory TopologicalSpace
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Heterodyne CVQKD.Purification CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry

/-- The actual observed squared-norm ball, with its boundary included. -/
def amplitudeBall (M : Type*) [Fintype M] (R : ℝ) : Set (Amplitudes M) :=
  {α | ‖α‖ ^ 2 ≤ R}

/-- The literal bounded-operator integral of ordinary optical coherent
projectors. Its integrability and effect properties are theorem obligations. -/
def ballEffect (M : Type*) [Fintype M] [DecidableEq M] (R : ℝ) :
    Space M →L[ℂ] Space M :=
  ∫ α in amplitudeBall M R,
    InnerProductSpace.rankOne ℂ (opticalCoherent α) (opticalCoherent α)
      ∂opticalMeasure M

/-- The pinned Gamma law uses shape `m+L` and rate one. In particular the
first degree discarded by the inclusive cutoff `K` is `K+1`. -/
def photonBallTail (m L : ℕ) (R : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gammaMeasure (m + L) 1) R

/-- The complete record density for an arbitrary measurable acceptance
weight, against ordinary real/imaginary Lebesgue volume. Its indicator case
will be identified with the existing recorded `acceptedDensity`. -/
def weightedDensity (M : Type*) [Fintype M] [DecidableEq M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (a : Amplitudes M → ℝ) (ρ : HermitianTC (EveSpace (Occupation M) E))
    (α : Amplitudes M) : HermitianTC E :=
  (a α * (Real.pi ^ Fintype.card M)⁻¹) •
    sandwichMap (eveBra (opticalCoherent α)) ρ

/-- Only a pointwise ball bound, with no invariance condition. -/
def AcceptanceBallBound (M : Type*) [Fintype M]
    (R : ℝ) (a : Amplitudes M → ℝ) : Prop :=
  ∀ α, 0 ≤ a α ∧ a α ≤ (amplitudeBall M R).indicator (fun _ => (1 : ℝ)) α

end CVQKD.Energy


