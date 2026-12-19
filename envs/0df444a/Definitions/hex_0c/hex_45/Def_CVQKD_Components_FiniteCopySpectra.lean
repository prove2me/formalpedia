-- Prove2me | Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
-- name    : CVQKD_Components_FiniteCopySpectra
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:35:05.902251+00:00
-- url     : https://prove2.me/theorems/0c457172-6aec-5732-85bb-3c6c73ea7cc1
-- title:
--   CVQKD definitions for Components / FiniteCopySpectra
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.FiniteCopySpectra` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Both literal actual finite-copy spectral resolutions. The actual coefficient bridges precede the positive trace-norm column-series transport. Specifically, it provides `finiteConditionalColumn`, `finiteConditionalWeight`, `finiteConditionalWeight_nonneg`, `finiteUnconditionalColumn`, `finiteUnconditionalWeight`, `finiteUnconditionalWeight_nonneg` (6 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.FiniteCopySpectra` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/FiniteCopySpectra.lean#L15-L91

import Definitions.hex_ae.hex_33.Def_CVQKD_Components_FiniteColumnProducts
import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_da.hex_6f.Def_CVQKD_Components_FiniteCopyCoherent
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_1a.hex_30.Def_CVQKD_Components_OneCopyConditionalSpectrum
import Definitions.hex_c0.hex_48.Def_CVQKD_Components_OneCopyUnconditionalSpectrum
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_49.hex_bb.Def_CVQKD_Components_RetainedDensity
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Both literal actual finite-copy spectral resolutions. The actual
coefficient bridges precede the positive trace-norm column-series transport. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

def finiteUnconditionalWeight (n : ℕ) (Λ : ParameterMatrix) (k : Fin n → ℕ × ℕ) : ℝ :=
  ∏ i, unconditionalWeight Λ (k i)

def finiteUnconditionalColumn (n : ℕ) (Λ : ParameterMatrix) (k : Fin n → ℕ × ℕ) : CanonicalCopy n :=
  productEveColumn n (fun _ => unconditionalEveColumn Λ) k

theorem finiteUnconditionalWeight_nonneg (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (k : Fin n → ℕ × ℕ) :
    0 ≤ finiteUnconditionalWeight n Λ k :=
  Finset.prod_nonneg (fun i _ => unconditionalWeight_nonneg Λ hΛ (k i))

def finiteConditionalWeight (n : ℕ) (Λ : ParameterMatrix) (k : Fin n → ℕ) : ℝ :=
  ∏ i, thermalWeight (conditionalRatio Λ) (k i)

def finiteConditionalColumn (n : ℕ) (Λ : ParameterMatrix) (y : Outcome n) (k : Fin n → ℕ) :
    CanonicalCopy n := productEveColumn n (fun i => oneCopyEveColumn Λ (recordCopy n y i)) k

theorem finiteConditionalWeight_nonneg (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (k : Fin n → ℕ) :
    0 ≤ finiteConditionalWeight n Λ k :=
  Finset.prod_nonneg (fun i _ => thermalWeight_nonneg
    (conditionalRatio_nonneg Λ hΛ) (conditionalRatio_lt_one Λ hΛ) (k i))

end CVQKD.Components


