-- Prove2me | Definitions.hex_ce.hex_0b.Def_CVQKD_Operator_RadialCoordinates
-- name    : CVQKD_Operator_RadialCoordinates
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:56.881062+00:00
-- url     : https://prove2.me/theorems/ce0bc443-6580-5c8c-9e38-dd714e91eac0
-- title:
--   CVQKD definitions for Operator / RadialCoordinates
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Operator.RadialCoordinates` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Focused real eigenvalue coordinates for the complex two-column Gram integral. The input u is the squared norm of the nonzero first column. The ordered eigenvalues x>u>y>0 map to the two positive squared column coordinates. Specifically, it provides `det_radialColumnDerivative`, `hasFDerivAt_radialColumnMap`, `measurableSet_radialOrderedChamber`, `measurable_radialColumnDomain_indicator`, `radialColumnDerivative`, `radialColumnDomain`, `radialColumnMap`, `radialColumnMap_mapsTo`, `radialColumnMap_prod`, `radialColumnMap_sum`, and 1 further auxiliary declarations (11 declarations in total).
--
--   Mathematically, these definitions belong to the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Operator.RadialCoordinates` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/RadialCoordinates.lean#L15-L140

import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Focused real eigenvalue coordinates for the complex two-column Gram integral.
The input u is the squared norm of the nonzero first column. The ordered
eigenvalues x>u>y>0 map to the two positive squared column coordinates. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal
namespace CVQKD.Operator

def radialColumnMap (u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1-u)*(u-p.2)/u, p.1*p.2/u)

def radialColumnDomain (u : ℝ) : Set (ℝ × ℝ) := Ioi u ×ˢ Ioo 0 u

def radialColumnDerivative (u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![(u-p.2)/u, (u-p.1)/u; p.2/u, p.1/u]).toContinuousLinearMap

theorem hasFDerivAt_radialColumnMap (u : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (radialColumnMap u) (radialColumnDerivative u p) p := by
  unfold radialColumnDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! (((hasFDerivAt_fst.sub_const u).mul
    ((hasFDerivAt_const (𝕜 := ℝ) u p).sub hasFDerivAt_snd)).mul_const u⁻¹).prodMk
    ((hasFDerivAt_fst.mul hasFDerivAt_snd).mul_const u⁻¹) using 1
  ext <;> simp [sub_eq_add_neg, add_mul, mul_add, div_eq_mul_inv] <;> ring

theorem det_radialColumnDerivative {u : ℝ} (hu : u ≠ 0) (p : ℝ × ℝ) :
    (radialColumnDerivative u p).det = (p.1-p.2)/u := by
  simp only [radialColumnDerivative, LinearMap.det_toContinuousLinearMap,
    LinearMap.det_toLin, Matrix.det_fin_two_of]
  field_simp
  ring

theorem radialColumnMap_sum {u : ℝ} (hu : u ≠ 0) (p : ℝ × ℝ) :
    u+(radialColumnMap u p).1+(radialColumnMap u p).2 = p.1+p.2 := by
  dsimp [radialColumnMap]
  field_simp
  ring

theorem radialColumnMap_prod {u : ℝ} (hu : u ≠ 0) (p : ℝ × ℝ) :
    u*(radialColumnMap u p).2 = p.1*p.2 := by
  dsimp [radialColumnMap]
  field_simp

theorem radialColumnMap_mapsTo {u : ℝ} (hu : 0 < u) :
    MapsTo (radialColumnMap u) (radialColumnDomain u) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  constructor
  · exact div_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy.2)) hu
  · exact div_pos (mul_pos (hu.trans hx) hy.1) hu

def radialOrderedChamber : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1}

theorem measurableSet_radialOrderedChamber : MeasurableSet radialOrderedChamber := by
  exact (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst)

theorem measurable_radialColumnDomain_indicator
    (G : ℝ × ℝ → ℝ≥0∞) (hG : Measurable G) :
    Measurable (fun q : ℝ × (ℝ × ℝ) =>
      (radialColumnDomain q.1).indicator G q.2) := by
  have hset : MeasurableSet {q : ℝ × (ℝ × ℝ) |
      q.1 < q.2.1 ∧ 0 < q.2.2 ∧ q.2.2 < q.1} := by measurability
  exact (hG.comp measurable_snd).indicator hset

end CVQKD.Operator


