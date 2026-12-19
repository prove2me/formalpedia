-- Prove2me | Definitions.hex_21.hex_1d.Def_CVQKD_Discrete_Covariance_Slice
-- name    : CVQKD_Discrete_Covariance_Slice
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:32:59.25532+00:00
-- url     : https://prove2.me/theorems/211d0eb9-c4e6-5ff2-b90c-eb0cef0c409c
-- title:
--   CVQKD definitions for Discrete / Covariance / Slice
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Covariance.Slice` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `honestSlice`, `retained_twoMode`, `slice_conditional`, `squeezedColumn` (4 declarations in total).
--
--   Mathematically, these definitions belong to the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Covariance.Slice` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Slice.lean#L20-L39

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_1a.hex_30.Def_CVQKD_Components_OneCopyConditionalSpectrum
import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_20.hex_18.Def_CVQKD_Components_OneCopyTensor
import Definitions.hex_c0.hex_48.Def_CVQKD_Components_OneCopyUnconditionalSpectrum
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_e7.hex_b8.Def_CVQKD_Components_Squeezing
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_d4.hex_a2.Def_CVQKD_Discrete_Covariance_Geometric
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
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

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)

def honestSlice (Λ : ParameterMatrix) (y : Outcome 1) (k : ℕ × ℕ) :=
  eveCoordinate (unconditionalEveColumn Λ k) (normalizedOneCopyBobVector Λ y)

theorem slice_conditional (Λ : ParameterMatrix) (y : Outcome 1) (k : ℕ × ℕ) (j : ℕ) :
    ‖inner ℂ (oneCopyEveColumn Λ y j) (unconditionalEveColumn Λ k)‖^2 =
    ‖inner ℂ (displacement (conditionalDisplacement Λ y) (oneModeBasis j))
      (honestSlice Λ y k)‖^2 := by
  rw [norm_inner_symm,oneCopyEveColumn,inner_eveBra]
  rfl

theorem retained_twoMode (Λ : ParameterMatrix) (z : ℂ) (y : Outcome 1) :
    retainedVector 1 Λ (oneModeAmplitude z,y) =
      eveBra (twoModeCoherent (z,conj (y 0))) (componentVector 1 Λ) := by
  have hc : conjugateOneCopyOutcome y = oneModeAmplitude (conj (y 0)) := by
    exact (oneModeAmplitude_eq (conjugateOneCopyOutcome y)).symm
  rw [retainedVector,recordAmplitude_one_eq_pack,hc]
  rfl

def squeezedColumn (Λ : ParameterMatrix) (k : ℕ × ℕ) :=
  squeezingMap (unconditionalSqueezing Λ) (twoModeBasis k)

end CVQKD.Discrete


