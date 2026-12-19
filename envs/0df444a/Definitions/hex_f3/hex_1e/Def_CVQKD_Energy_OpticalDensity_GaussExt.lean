-- Prove2me | Definitions.hex_f3.hex_1e.Def_CVQKD_Energy_OpticalDensity_GaussExt
-- name    : CVQKD_Energy_OpticalDensity_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:23.673567+00:00
-- url     : https://prove2.me/theorems/f31e1e60-6a75-5984-b33b-6b5ed6dd0d9a
-- title:
--   CVQKD Gaussian definitions for Energy / OpticalDensity (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Energy.OpticalDensity` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_Energy_OpticalDensity` with the additional declarations required specifically by the Gaussian-modulation proof. Generic finite-mode optical output fields, with arbitrary separable Eve. The actual optical bra and its full retained resolution are reused. Weighted fields use ordinary volume and the fixed coefficient from Energy.Definitions. Specifically, it provides `stronglyMeasurable_weightedDensity`, `weightedDensityMap`, `weightedDensityMap_apply`, `weightedDensity_positive`, `weightedDensity_sub` (5 declarations in total).
--
--   Mathematically, these definitions belong to the energy-test moment and radial-ball tail estimates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Energy.OpticalDensity` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Energy/OpticalDensity.lean#L107-L132

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_6f.hex_20.Def_CVQKD_Energy_OpticalDensity
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

/-! Generic finite-mode optical output fields, with arbitrary separable Eve.
The actual optical bra and its full retained resolution are reused. Weighted
fields use ordinary volume and the fixed coefficient from Energy.Definitions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable [SeparableSpace E]

omit [SeparableSpace E] in
def weightedDensityMap (a : Amplitudes M → ℝ) (α : Amplitudes M) :
    HermitianTC (EveSpace (Occupation M) E) →ₗ[ℝ] HermitianTC E :=
  (a α * (Real.pi ^ Fintype.card M)⁻¹) • sandwichMap (eveBra (opticalCoherent α))

omit [SeparableSpace E] in
@[simp] theorem weightedDensityMap_apply (a : Amplitudes M → ℝ) (α : Amplitudes M)
    (ρ : HermitianTC (EveSpace (Occupation M) E)) :
    weightedDensityMap a α ρ = weightedDensity M a ρ α := rfl

omit [SeparableSpace E] in
theorem weightedDensity_positive {a : Amplitudes M → ℝ} (ha : ∀ α, 0 ≤ a α)
    {ρ : HermitianTC (EveSpace (Occupation M) E)} (hρ : Positive ρ) (α : Amplitudes M) :
    Positive (weightedDensity M a ρ α) :=
  (sandwichMap_positive _ hρ).smul (mul_nonneg (ha α) (by positivity))

omit [SeparableSpace E] in
theorem weightedDensity_sub (a : Amplitudes M → ℝ)
    (ρ σ : HermitianTC (EveSpace (Occupation M) E)) (α : Amplitudes M) :
    weightedDensity M a (ρ - σ) α = weightedDensity M a ρ α - weightedDensity M a σ α :=
  (weightedDensityMap a α).map_sub ρ σ

omit [SeparableSpace E] in
theorem stronglyMeasurable_weightedDensity {a : Amplitudes M → ℝ} (ha : Measurable a)
    (ρ : HermitianTC (EveSpace (Occupation M) E)) : StronglyMeasurable (weightedDensity M a ρ) :=
  (ha.stronglyMeasurable.mul_const _).smul (continuous_opticalDensity ρ).stronglyMeasurable

end CVQKD.Energy


