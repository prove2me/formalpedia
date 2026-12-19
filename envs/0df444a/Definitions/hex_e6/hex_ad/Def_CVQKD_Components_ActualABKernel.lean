-- Prove2me | Definitions.hex_e6.hex_ad.Def_CVQKD_Components_ActualABKernel
-- name    : CVQKD_Components_ActualABKernel
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:57.841545+00:00
-- url     : https://prove2.me/theorems/e6ad44d6-c14d-5743-96dc-7231da263e15
-- title:
--   CVQKD definitions for Components / ActualABKernel
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.ActualABKernel` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The actual reduced one-copy AB operator and its full off-diagonal kernel. The operator is a marginal of the original normalized full component ket; no Gaussian spectrum or reduced-state ansatz enters its definition. Specifically, it provides `actualABKernel`, `actualABMarginal`, `componentBra`, `honestKernelExponent` (4 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.ActualABKernel` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/ActualABKernel.lean#L17-L116

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_49.hex_fb.Def_CVQKD_Components_OffDiagonalGaussianIntegral
import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_b1.hex_87.Def_CVQKD_Components_PrecisionAlgebra
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

/-! The actual reduced one-copy AB operator and its full off-diagonal kernel.
The operator is a marginal of the original normalized full component ket;
no Gaussian spectrum or reduced-state ansatz enters its definition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

def actualABMarginal (Λ : ParameterMatrix) : HermitianTC (Space (ABModes 1)) :=
  pureHonestMarginal (componentVector 1 Λ)

def componentBra (n : ℕ) (Λ : ParameterMatrix) (α : Amplitudes (ABModes n)) : CanonicalCopy n :=
  eveBra (opticalCoherent α) (componentVector n Λ)

 def honestKernelExponent (Λ : ParameterMatrix) (α β : Amplitudes (ABModes 1)) : ℂ :=
  -((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) / 2 +
    Λ 0 0 * conj (α (0,0)) * conj (α (0,1)) + conj (Λ 0 0) * β (0,0) * β (0,1)

def actualABKernel (Λ : ParameterMatrix) (α β : Amplitudes (ABModes 1)) : ℂ :=
  (precisionDeterminant Λ : ℂ) * Complex.exp (
    -((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) / 2 +
    ((1 - alicePrecision Λ : ℝ) : ℂ) * conj (α (0,0)) * β (0,0) +
    ((1 - bobPrecision Λ : ℝ) : ℂ) * conj (α (0,1)) * β (0,1) +
    precisionCorrelation Λ * conj (α (0,0)) * conj (α (0,1)) +
    conj (precisionCorrelation Λ) * β (0,0) * β (0,1))

end CVQKD.Components


