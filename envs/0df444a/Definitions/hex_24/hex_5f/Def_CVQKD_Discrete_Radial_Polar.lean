-- Prove2me | Definitions.hex_24.hex_5f.Def_CVQKD_Discrete_Radial_Polar
-- name    : CVQKD_Discrete_Radial_Polar
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:41:20.096603+00:00
-- url     : https://prove2.me/theorems/245f2bfe-cf58-5836-ab75-4b72dad13162
-- title:
--   CVQKD definitions for Discrete / Radial / Polar
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Radial.Polar` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `columnRoot`, `columnRoot_adj`, `columnRoot_norm`, `columnRoot_sq`, `gram_positive`, `polarShift` (6 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Radial.Polar` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Radial/Polar.lean#L21-L54

import Definitions.hex_72.hex_18.Def_CVQKD_Discrete_Correction_Box
import Definitions.hex_fa.hex_85.Def_CVQKD_TraceClass_PositiveBasis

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

variable (A : H →L[ℂ] H)

def columnRoot := CFC.sqrt ((adjoint A) ∘L A)

theorem gram_positive : ((adjoint A) ∘L A).IsPositive := by
  exact (nonneg_iff_isPositive _).mp (star_mul_self_nonneg A)

theorem columnRoot_adj : adjoint (columnRoot A) = columnRoot A :=
  positive_sqrt_adjoint (gram_positive A)

theorem columnRoot_sq : (columnRoot A) ∘L (columnRoot A) = (adjoint A) ∘L A :=
  CFC.sqrt_mul_sqrt_self _ ((nonneg_iff_isPositive _).mpr (gram_positive A))

theorem columnRoot_norm (x : H) : ‖columnRoot A x‖ = ‖A x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    ← adjoint_inner_right,columnRoot_adj,← comp_apply,columnRoot_sq,
    comp_apply,adjoint_inner_right]

/-- Isometric polar factor of an injective pair-raising operator. -/
def polarShift : H →L[ℂ] H :=
  A.toLinearMap.extendOfNorm (columnRoot A).toLinearMap

end CVQKD.Discrete


