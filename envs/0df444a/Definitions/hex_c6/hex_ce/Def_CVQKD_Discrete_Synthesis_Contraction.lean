-- Prove2me | Definitions.hex_c6.hex_ce.Def_CVQKD_Discrete_Synthesis_Contraction
-- name    : CVQKD_Discrete_Synthesis_Contraction
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:44:56.37015+00:00
-- url     : https://prove2.me/theorems/c6ce62e7-0666-5a55-8e26-ec840f06243f
-- title:
--   CVQKD definitions for Discrete / Synthesis / Contraction
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Synthesis.Contraction` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `radialContraction`, `radialContraction_measurable` (2 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Synthesis.Contraction` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Synthesis/Contraction.lean#L21-L46

import Definitions.hex_d0.hex_07.Def_CVQKD_Discrete_Radial_Matrix
import Definitions.hex_ac.hex_86.Def_CVQKD_Discrete_Radial_Units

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

variable {K q : ℕ}

def radialContraction (S : H →L[ℂ] H) (g : Fin K × Fin q → ℂ) :=
  (radialSize g : ℂ)⁻¹ • radialMatrix S g

theorem radialContraction_measurable (S : H →L[ℂ] H) (g : X → Fin K × Fin q → ℂ)
    (hg : ∀ i, AEStronglyMeasurable (fun x => g x i) μ) :
    AEStronglyMeasurable (fun x => radialContraction S (g x)) μ := by
  have h : AEStronglyMeasurable (fun x => (radialSize (g x) : ℂ)) μ := by
    exact (Complex.continuous_ofReal.comp Real.continuous_sqrt).comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hg i).norm.pow 2)
  exact h.aemeasurable.inv.aestronglyMeasurable.smul (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (hg i).smul aestronglyMeasurable_const)

end CVQKD.Discrete


