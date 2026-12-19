-- Prove2me | Definitions.hex_ac.hex_86.Def_CVQKD_Discrete_Radial_Units
-- name    : CVQKD_Discrete_Radial_Units
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:43:50.421662+00:00
-- url     : https://prove2.me/theorems/ac86a71f-cca3-53a1-b870-f580b388d964
-- title:
--   CVQKD definitions for Discrete / Radial / Units
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Radial.Units` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `matrixUnit`, `matrixUnit_back`, `matrixUnit_inner`, `matrixUnit_telescope`, `peel`, `peel_apply`, `peel_orthogonal`, `power_adjoint`, `radial_product`, `radial_sum`, and 3 further auxiliary declarations (13 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Radial.Units` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Radial/Units.lean#L19-L80

import Definitions.hex_36.hex_8a.Def_CVQKD_Discrete_Radial_Shift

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

/-- Multiplicity space of a unilateral isometry, projected on the whole
space. No choice of basis in its range is needed. -/
def startLevel (S : H →L[ℂ] H) := ContinuousLinearMap.id ℂ H - S ∘L adjoint S

def peel (S : H →L[ℂ] H) (a : ℕ) := startLevel S ∘L ((adjoint S)^a)

def matrixUnit (S : H →L[ℂ] H) (a m : ℕ) := (S^a) ∘L peel S m

variable (S : H →L[ℂ] H) (hs : adjoint S ∘L S = ContinuousLinearMap.id ℂ H)

omit [CompleteSpace H] in
theorem radial_product (T : H →L[ℂ] H) (x : H) : (S*T) x = S (T x) := rfl

theorem power_adjoint (a : ℕ) : adjoint (S^a) = (adjoint S)^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ,pow_succ' (adjoint S)]
    change adjoint ((S^a) ∘L S) = _
    rw [adjoint_comp,ih]
    rfl

theorem peel_apply (a : ℕ) (x : H) :
    peel S a x = ((adjoint S)^a) x - S (((adjoint S)^(a+1)) x) := by
  rw [peel,comp_apply,startLevel,sub_apply,id_apply,comp_apply,pow_succ',radial_product]

theorem matrixUnit_telescope (a : ℕ) (x : H) :
    matrixUnit S a a x = (S^a) (((adjoint S)^a) x) - (S^(a+1)) (((adjoint S)^(a+1)) x) := by
  rw [matrixUnit,comp_apply,peel_apply,map_sub,pow_succ S,radial_product]

theorem radial_sum (K : ℕ) (x : H) (hx : ((adjoint S)^K) x = 0) :
    (∑ a : Fin K, matrixUnit S a a x) = x := by
  rw [Fin.sum_univ_eq_sum_range (fun a => matrixUnit S a a x)]
  simp_rw [matrixUnit_telescope]
  rw [Finset.sum_range_sub' (fun a => (S^a) (((adjoint S)^a) x))]
  simp [hx]

include hs

theorem unraise (x : H) : adjoint S (S x) = x := DFunLike.congr_fun hs x

theorem unraise_power (a : ℕ) (x : H) : ((adjoint S)^a) ((S^a) x) = x := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ' S,pow_succ (adjoint S),radial_product,radial_product,unraise S hs,ih]

theorem peel_orthogonal (a : ℕ) (x y : H) : inner ℂ (S y) (peel S a x) = 0 := by
  rw [peel_apply,← adjoint_inner_right S,map_sub,unraise S hs,pow_succ' (adjoint S),
    radial_product,sub_self,inner_zero_right]

theorem matrixUnit_inner (a m : ℕ) (x y : H) :
    inner ℂ y (matrixUnit S a m x) = inner ℂ (peel S a y) (peel S m x) := by
  rw [matrixUnit,comp_apply,← adjoint_inner_left,power_adjoint,peel_apply S a,
    inner_sub_left,peel_orthogonal S hs,sub_zero]

theorem matrixUnit_back (a m : ℕ) (x : H) :
    matrixUnit S a m (matrixUnit S m a x) = matrixUnit S a a x := by
  simp only [matrixUnit,comp_apply]
  rw [peel,comp_apply,unraise_power S hs]
  have h : adjoint S (peel S a x) = 0 := by
    rw [peel_apply,map_sub,unraise S hs,pow_succ' (adjoint S),radial_product,sub_self]
  rw [startLevel,sub_apply,id_apply,comp_apply,h,map_zero,sub_zero]

end CVQKD.Discrete


