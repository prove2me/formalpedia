-- Prove2me | Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
-- name    : CVQKD_Discrete_Assembly_Wave
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:21:28.387984+00:00
-- url     : https://prove2.me/theorems/a8a72844-34fa-51be-b701-6e8f6fa73506
-- title:
--   CVQKD definitions for Discrete / Assembly / Wave
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Assembly.Wave` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `Wave`, `bobFactor`, `bobFactor_norm`, `bobFactor_rot`, `filteredWave`, `originalWave` (6 declarations in total).
--
--   Mathematically, these definitions belong to the assembly of rotated/filtered waves, Jensen/mixture estimates, and combined record bounds layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Assembly.Wave` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Assembly/Wave.lean#L20-L44

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_ae.hex_4f.Def_CVQKD_Discrete_Assembly_Order
import Definitions.hex_fa.hex_c3.Def_CVQKD_Discrete_Assembly_Rotate
import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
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

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

abbrev Wave (n : ℕ) := Outcome n → Space (Fin n) →L[ℂ] CanonicalCopy n

def bobFactor (Λ : ParameterMatrix) (y : Outcome n) : ℂ :=
  (Real.sqrt (Real.pi^n * gaussianDensity n (bobVariance Λ) y) : ℂ)

def originalWave (n : ℕ) (Λ : ParameterMatrix) : Wave n :=
  fun y => bobFactor Λ y • bobAmplitude n Λ y

def filteredWave (n : ℕ) (R : ℝ) (Λ : ParameterMatrix) : Wave n :=
  fun y => bobFactor Λ y •
    if h : (R • operator (eveMarginal n Λ)).IsPositive then
      jointAmplitude h (bobAmplitude n Λ y) else 0

variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hn : 0 < n)
  {R : ℝ} (hR : 0 < R)

theorem bobFactor_rot (Λ : ParameterMatrix) (y : Outcome n) (U : ModeUnitary n) :
    bobFactor Λ (outcomeAction n U y) = bobFactor Λ y := by
  simp only [bobFactor,gaussianDensity,(outcomeAction n U).norm_map]

include hΛ in
theorem bobFactor_norm (y : Outcome n) :
    ‖bobFactor Λ y‖^2 = Real.pi^n * gaussianDensity n (bobVariance Λ) y := by
  rw [bobFactor,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (finiteCopyBobNormalization_pos n Λ hΛ y).le]

end CVQKD.Discrete


