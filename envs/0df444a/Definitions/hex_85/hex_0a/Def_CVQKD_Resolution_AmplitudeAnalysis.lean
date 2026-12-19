-- Prove2me | Definitions.hex_85.hex_0a.Def_CVQKD_Resolution_AmplitudeAnalysis
-- name    : CVQKD_Resolution_AmplitudeAnalysis
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:02.973255+00:00
-- url     : https://prove2.me/theorems/850a734b-739d-5739-a972-5cbd059b18c5
-- title:
--   CVQKD definitions for Resolution / AmplitudeAnalysis
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Resolution.AmplitudeAnalysis` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `continuous_sectorAmplitude`, `differentiable_sectorAmplitude`, `measurable_sectorAmplitude` (3 declarations in total).
--
--   Mathematically, these definitions belong to the phase-space resolution of the identity and coherent-state integration formulas layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Resolution.AmplitudeAnalysis` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/AmplitudeAnalysis.lean#L11-L23

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_18.hex_74.Def_CVQKD_Resolution_SectorSpan
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
namespace CVQKD.Resolution
open CVQKD.Fock

/-- Finite-sector amplitudes are globally holomorphic coordinate polynomials. -/
@[fun_prop] theorem differentiable_sectorAmplitude (n k : ℕ) (u : PhysicalSpace n) :
    Differentiable ℂ (fun A : ParameterMatrix => inner ℂ u (coherentSector n k A)) := by
  simp_rw [coherentSector_finite_expansion, inner_smul_right, inner_sum, inner_smul_right]
  fun_prop

@[fun_prop] theorem continuous_sectorAmplitude (n k : ℕ) (u : PhysicalSpace n) :
    Continuous (fun A : ParameterMatrix => inner ℂ u (coherentSector n k A)) :=
  (differentiable_sectorAmplitude n k u).continuous

theorem measurable_sectorAmplitude (n k : ℕ) (u : PhysicalSpace n) :
    Measurable (fun A : ParameterMatrix => inner ℂ u (coherentSector n k A)) :=
  (continuous_sectorAmplitude n k u).measurable

end CVQKD.Resolution


