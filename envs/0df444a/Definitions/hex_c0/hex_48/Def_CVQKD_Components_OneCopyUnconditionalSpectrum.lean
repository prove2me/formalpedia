-- Prove2me | Definitions.hex_c0.hex_48.Def_CVQKD_Components_OneCopyUnconditionalSpectrum
-- name    : CVQKD_Components_OneCopyUnconditionalSpectrum
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:47.372779+00:00
-- url     : https://prove2.me/theorems/c0483f01-91e1-5da9-9c90-56888f901ed3
-- title:
--   CVQKD definitions for Components / OneCopyUnconditionalSpectrum
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.OneCopyUnconditionalSpectrum` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The actual unconditional one-copy Eve spectrum. The opposite marginal is identified by full optical resolution; strictly zero columns are removed before normalization, and no statement equates the two full kernel multiplicities. Specifically, it provides `unconditionalEveColumn`, `unconditionalWeight`, `unconditionalWeight_nonneg` (3 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.OneCopyUnconditionalSpectrum` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OneCopyUnconditionalSpectrum.lean#L15-L24

import Definitions.hex_e6.hex_ad.Def_CVQKD_Components_ActualABKernel
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_49.hex_bb.Def_CVQKD_Components_RetainedDensity
import Definitions.hex_e7.hex_b8.Def_CVQKD_Components_Squeezing
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_b1.hex_f2.Def_CVQKD_Components_TwoModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

/-! The actual unconditional one-copy Eve spectrum. The opposite marginal is
identified by full optical resolution; strictly zero columns are removed before
normalization, and no statement equates the two full kernel multiplicities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

def unconditionalWeight (Λ : ParameterMatrix) (k : ℕ × ℕ) : ℝ :=
  twoModeThermalWeight (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ) k

theorem unconditionalWeight_nonneg (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (k : ℕ × ℕ) : 0 ≤ unconditionalWeight Λ k :=
  twoModeThermalWeight_nonneg (unconditionalFirstRatio_nonneg Λ hΛ) (unconditionalFirstRatio_lt_one Λ hΛ)
    (unconditionalSecondRatio_nonneg Λ hΛ) (unconditionalSecondRatio_lt_one Λ hΛ) k

def unconditionalEveColumn (Λ : ParameterMatrix) (k : ℕ × ℕ) : CanonicalCopy 1 :=
  eveBra (squeezingMap (unconditionalSqueezing Λ) (twoModeBasis k)) (componentVector 1 Λ)

end CVQKD.Components


