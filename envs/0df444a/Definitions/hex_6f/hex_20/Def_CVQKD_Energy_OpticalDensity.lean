-- Prove2me | Definitions.hex_6f.hex_20.Def_CVQKD_Energy_OpticalDensity
-- name    : CVQKD_Energy_OpticalDensity
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:16.921049+00:00
-- url     : https://prove2.me/theorems/6f204ac1-8984-5af7-932d-6def01d128ba
-- title:
--   CVQKD definitions for Energy / OpticalDensity
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Energy.OpticalDensity` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Generic finite-mode optical output fields, with arbitrary separable Eve. The actual optical bra and its full retained resolution are reused. Weighted fields use ordinary volume and the fixed coefficient from Energy.Definitions. Specifically, it provides `continuous_opticalDensity`, `opticalDensity`, `opticalDensity_hasSum_trace`, `opticalDensity_positive`, `opticalDensity_sub` (5 declarations in total).
--
--   Mathematically, these definitions belong to the energy-test bounds and moment controls for continuous-variable optical signals layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Energy.OpticalDensity` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Energy/OpticalDensity.lean#L16-L39

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_57.hex_c3.Def_CVQKD_TraceClass_TraceNormSandwich
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity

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

/-- The literal optical sandwich, integrated against `opticalMeasure`. -/
def opticalDensity (ρ : HermitianTC (EveSpace (Occupation M) E))
    (α : Amplitudes M) : HermitianTC E :=
  sandwichMap (eveBra (opticalCoherent α)) ρ

theorem opticalDensity_positive {ρ : HermitianTC (EveSpace (Occupation M) E)}
    (hρ : Positive ρ) (α : Amplitudes M) : Positive (opticalDensity ρ α) :=
  sandwichMap_positive _ hρ

theorem continuous_opticalDensity (ρ : HermitianTC (EveSpace (Occupation M) E)) :
    Continuous (opticalDensity ρ) :=
  (continuous_sandwichMap ρ).comp continuous_opticalBra

theorem opticalDensity_sub (ρ σ : HermitianTC (EveSpace (Occupation M) E))
    (α : Amplitudes M) : opticalDensity (ρ - σ) α = opticalDensity ρ α - opticalDensity σ α :=
  (sandwichMap _).map_sub ρ σ

/-- Exact positive-column trace identity for the actual unweighted field. -/
theorem opticalDensity_hasSum_trace {ι : Type*}
    (b : HilbertBasis ι ℂ (EveSpace (Occupation M) E))
    {ρ : HermitianTC (EveSpace (Occupation M) E)} (hρ : Positive ρ) (α : Amplitudes M) :
    HasSum (fun i => ‖eveBra (opticalCoherent α) (CFC.sqrt (operator ρ) (b i))‖ ^ 2)
      (realTrace (opticalDensity ρ α)) :=
  positive_hasSum_sandwich_trace b hρ _

end CVQKD.Energy


