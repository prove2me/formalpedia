-- Prove2me | Definitions.hex_fe.hex_6b.Def_CVQKD_Discrete_Moment_Spectra
-- name    : CVQKD_Discrete_Moment_Spectra
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:20:02.493499+00:00
-- url     : https://prove2.me/theorems/fe6b8049-52b5-5ad4-9de7-ad609ff1f146
-- title:
--   CVQKD definitions for Discrete / Moment / Spectra
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Moment.Spectra` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `filterCost` (1 declaration in total).
--
--   Mathematically, these definitions belong to the moment-matrix rows, thermal majorants, spectral weights, and marginal moment formulas layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Moment.Spectra` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Moment/Spectra.lean#L15-L19

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def filterCost {n : ℕ} (hn : 0 < n) {Λ : ParameterMatrix}
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {R : ℝ} (hR : 0 < R)
    {K : Type*} (d : HilbertBasis K ℂ (Space (Fin n))) : ℝ≥0∞ :=
  ∫⁻ y : Outcome n, ENNReal.ofReal (gaussianDensity n (bobVariance Λ) y) *
    ∑' a, ENNReal.ofReal (‖(bobFilter hn hΛ hR y - bobAmplitude n Λ y) (d a)‖^2)

end CVQKD.Discrete


