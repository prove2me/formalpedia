-- Prove2me | Definitions.hex_8a.hex_b3.Def_CVQKD_Discrete_Protocol_TiltMeasure
-- name    : CVQKD_Discrete_Protocol_TiltMeasure
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:44:19.908913+00:00
-- url     : https://prove2.me/theorems/8ab3edd5-01ac-5a6c-aaa2-cf3fc3424fd0
-- title:
--   CVQKD definitions for Discrete / Protocol / TiltMeasure
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Protocol.TiltMeasure` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Jacobian on the actual matrix space, including the fourth power in the invariant density. The image may leave the cutoff. Specifically, it provides `OpticalTilt`, `D`, `D_measurable`, `F`, `J`, `J_pos`, `J_relation`, `affine`, `continuous`, `derivative`, and 12 further auxiliary declarations (22 declarations in total).
--
--   Mathematically, these definitions belong to the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Protocol.TiltMeasure` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/TiltMeasure.lean#L18-L115

import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_06.hex_15.Def_CVQKD_Discrete_Protocol_TiltGeometry
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure

/-! Jacobian on the actual matrix space, including the fourth power in
the invariant density. The image may leave the cutoff. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
namespace CVQKD.Discrete

structure OpticalTilt where
  a : ℝ
  h : ℝ
  s : ℝ
  hh : a ^ 2 ≤ h
  hs : 0 ≤ s

variable (T : OpticalTilt)

def OpticalTilt.u := (Real.sqrt (1 + T.s*T.h))⁻¹
def OpticalTilt.v := (Real.sqrt (1 + T.s))⁻¹
def OpticalTilt.J := (1 + T.s*T.h) * (1 + T.s)
def OpticalTilt.F (X : ParameterMatrix) : ParameterMatrix :=
  shifted T.u T.v (↑T.s * ↑T.a) X
def OpticalTilt.D (X : ParameterMatrix) : ℝ :=
  T.J * normalizingDeterminant (T.F X) / normalizingDeterminant X
def OpticalTilt.j (X : ParameterMatrix) : ℝ≥0 := (T.J^2 / T.D X ^ 4).toNNReal
def OpticalTilt.weight (n : ℕ) (X : ParameterMatrix) : ℂ := ↑((Real.sqrt (T.D X))⁻¹ ^ n)

theorem OpticalTilt.left_pos : 0 < 1 + T.s*T.h := by
  have := T.hs
  have := (sq_nonneg _).trans T.hh
  positivity

theorem OpticalTilt.right_pos : 0 < 1 + T.s := by linarith [T.hs]

theorem OpticalTilt.hu : 0 < T.u := inv_pos.mpr (Real.sqrt_pos.mpr T.left_pos)
theorem OpticalTilt.hv : 0 < T.v := inv_pos.mpr (Real.sqrt_pos.mpr T.right_pos)

theorem OpticalTilt.hp : T.u^2 * (1 + T.s*T.h) = 1 := by
  rw [OpticalTilt.u, inv_pow, Real.sq_sqrt T.left_pos.le, inv_mul_cancel₀ T.left_pos.ne']

theorem OpticalTilt.hq : T.v^2 * (1 + T.s) = 1 := by
  rw [OpticalTilt.v, inv_pow, Real.sq_sqrt T.right_pos.le, inv_mul_cancel₀ T.right_pos.ne']

theorem OpticalTilt.J_pos : 0 < T.J := mul_pos T.left_pos T.right_pos

theorem OpticalTilt.J_relation : (T.u*T.v)^2 * T.J = 1 := by
  calc
    _ = (T.u^2*(1+T.s*T.h)) * (T.v^2*(1+T.s)) := by unfold OpticalTilt.J; ring
    _ = _ := by rw [T.hp,T.hq,one_mul]

def OpticalTilt.derivative : ParameterMatrix →L[ℝ] ParameterMatrix :=
  (matrixSandwichCLM (bank T.u) (bank T.v)).restrictScalars ℝ

theorem OpticalTilt.affine (X : ParameterMatrix) :
    T.F X = T.derivative X + T.derivative (corner (↑T.s * ↑T.a)) :=
  map_add T.derivative _ _

theorem OpticalTilt.continuous : Continuous T.F := by
  simp_rw [funext T.affine]
  exact T.derivative.continuous.add continuous_const

theorem OpticalTilt.D_measurable : Measurable T.D :=
  (measurable_const.mul (continuous_normalizingDeterminant.measurable.comp
    T.continuous.measurable)).div continuous_normalizingDeterminant.measurable

theorem OpticalTilt.j_measurable : Measurable T.j :=
  (measurable_const.div (T.D_measurable.pow_const 4)).real_toNNReal

def invariantDensity (n : ℕ) (X : ParameterMatrix) : ℝ≥0∞ :=
  ENNReal.ofReal (CVQKD.Gaussian.aN n / Real.pi ^ 4 * (normalizingDeterminant X)⁻¹ ^ 4)

end CVQKD.Discrete


