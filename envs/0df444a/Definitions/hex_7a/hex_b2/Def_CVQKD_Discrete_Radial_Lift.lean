-- Prove2me | Definitions.hex_7a.hex_b2.Def_CVQKD_Discrete_Radial_Lift
-- name    : CVQKD_Discrete_Radial_Lift
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:44:14.430594+00:00
-- url     : https://prove2.me/theorems/7ab27b40-1adf-5b5f-9b92-2253486175af
-- title:
--   CVQKD definitions for Discrete / Radial / Lift
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Radial.Lift` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `fiberMap`, `fiberMap_apply`, `fiber_adjoint`, `fiber_isometry`, `fiber_power`, `fiber_unit` (6 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Radial.Lift` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Radial/Lift.lean#L19-L59

import Definitions.hex_ac.hex_86.Def_CVQKD_Discrete_Radial_Units
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Fock CVQKD.Purification CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

/-- The same bounded operator on each coordinate of a Hilbert direct sum. -/
def fiberMap (I : Type*) (B : G →L[ℂ] H) : EveSpace I G →L[ℂ] EveSpace I H :=
  lp.mapCLM 2 (fun _ => B) (norm_nonneg B) (fun _ => le_rfl)

omit [CompleteSpace G] [CompleteSpace H] in
theorem fiberMap_apply (B : G →L[ℂ] H) (x : EveSpace I G) (i : I) :
    fiberMap I B x i = B (x i) := rfl

theorem fiber_adjoint (I : Type*) (B : G →L[ℂ] H) :
    adjoint (fiberMap I B) = fiberMap I (adjoint B) := by
  ext x : 1
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left, lp.inner_eq_tsum,lp.inner_eq_tsum]
  exact tsum_congr fun i => (adjoint_inner_left B _ _).symm

theorem fiber_isometry (I : Type*) (S : H →L[ℂ] H)
    (hs : adjoint S ∘L S = ContinuousLinearMap.id ℂ H) :
    adjoint (fiberMap I S) ∘L fiberMap I S = ContinuousLinearMap.id ℂ _ := by
  ext x : 1
  rw [fiber_adjoint]
  apply lp.ext
  funext i
  exact unraise S hs (x i)

omit [CompleteSpace H] in
theorem fiber_power (B : H →L[ℂ] H) (a : ℕ) (x : EveSpace I H) (i : I) :
    ((fiberMap I B)^a) x i = (B^a) (x i) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ',pow_succ' B,radial_product,radial_product,fiberMap_apply,ih]

theorem fiber_unit (S : H →L[ℂ] H) (a m : ℕ) :
    matrixUnit (fiberMap I S) a m = fiberMap I (matrixUnit S a m) := by
  ext x : 1
  apply lp.ext
  funext i
  rw [matrixUnit,comp_apply,fiber_power,peel_apply,lp.coeFn_sub,Pi.sub_apply,
    fiber_adjoint,fiber_power,fiberMap_apply,fiber_power,fiberMap_apply,
    matrixUnit,comp_apply,peel_apply]

end CVQKD.Discrete


