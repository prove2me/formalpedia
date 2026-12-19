-- Prove2me | Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
-- name    : CVQKD_Discrete_Synthesis_Family
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:46:06.563485+00:00
-- url     : https://prove2.me/theorems/6ecea727-08e4-5741-8a92-999115d307a5
-- title:
--   CVQKD definitions for Discrete / Synthesis / Family
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Synthesis.Family` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `ArrayCoeff`, `RadialExpansion`, `energy`, `operator`, `copyPiece`, `radialAmplitude`, `radialAmplitude_sq`, `radialEnergy`, `radialOperator` (9 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Synthesis.Family` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Synthesis/Family.lean#L22-L59

import Definitions.hex_ad.hex_fe.Def_CVQKD_Discrete_Protocol_Transfer
import Definitions.hex_4a.hex_9d.Def_CVQKD_Discrete_Radial_Duplicates
import Definitions.hex_7a.hex_b2.Def_CVQKD_Discrete_Radial_Lift
import Definitions.hex_d0.hex_07.Def_CVQKD_Discrete_Radial_Matrix
import Definitions.hex_36.hex_8a.Def_CVQKD_Discrete_Radial_Shift
import Definitions.hex_ac.hex_86.Def_CVQKD_Discrete_Radial_Units
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_c6.hex_ce.Def_CVQKD_Discrete_Synthesis_Contraction
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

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

variable {K q : ℕ} {η : ℝ}

abbrev ArrayCoeff (K q : ℕ) := Fin (K+1) × Fin q → ParameterMatrix → ℂ

def radialEnergy (g : ArrayCoeff K q) (Λ : ParameterMatrix) := ∑ i, ‖g i Λ‖^2

def radialAmplitude (g : ArrayCoeff K q) (Λ : ParameterMatrix) : ℂ :=
  radialSize (fun i => g i Λ)

def radialOperator (n : ℕ) (g : ArrayCoeff K q) (Λ : ParameterMatrix) :=
  radialContraction (pairShift n) (fun i => g i Λ)

def copyPiece (n : ℕ) (η : ℝ) (g : ArrayCoeff K q) (S : Set ParameterMatrix) :=
  ∑ i, copyUnit n i.1 i.2 (physicalEveEquiv n (piece n η (g i) S))

theorem radialAmplitude_sq (g : ArrayCoeff K q) (Λ : ParameterMatrix) :
    ‖radialAmplitude g Λ‖^2 = radialEnergy g Λ := by
  rw [radialAmplitude,Complex.norm_real,Real.norm_eq_abs,sq_abs,radialSize_sq]
  rfl

structure RadialExpansion (n : ℕ) (η : ℝ) (g : ArrayCoeff K q) (ψ : Joint n (CanonicalCopy n)) : Prop where
  first : ∀ i, Integrable (g i) (truncatedMeasure n η)
  second : ∀ i, Integrable (fun Λ => ‖g i Λ‖^2) (truncatedMeasure n η)
  cost : (∫ Λ, radialEnergy g Λ ∂truncatedMeasure n η) ≤
    1 / (q * (1 - errorBound n (K+q-1) η))
  full : copyPiece n η g Set.univ = ψ

variable {g : ArrayCoeff K q} {ψ : Joint n (CanonicalCopy n)}

theorem RadialExpansion.operator (h : RadialExpansion n η g ψ) :
    AEStronglyMeasurable (radialOperator n g) (truncatedMeasure n η) :=
  radialContraction_measurable _ (fun Λ i => g i Λ) (fun i => (h.first i).aestronglyMeasurable)

theorem RadialExpansion.energy (h : RadialExpansion n η g ψ) :
    Integrable (radialEnergy g) (truncatedMeasure n η) :=
  integrable_finsetSum _ fun i _ => h.second i

end CVQKD.Discrete


