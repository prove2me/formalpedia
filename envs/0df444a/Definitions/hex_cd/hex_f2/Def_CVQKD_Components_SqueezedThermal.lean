-- Prove2me | Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
-- name    : CVQKD_Components_SqueezedThermal
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:38.170489+00:00
-- url     : https://prove2.me/theorems/cdf20688-30f5-5dbe-9b3d-7566d281f13c
-- title:
--   CVQKD definitions for Components / SqueezedThermal
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.SqueezedThermal` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The full off-diagonal kernel of the constructed squeezed thermal operator. The single Gaussian composition is an identity of actual bounded operators. Specifically, it provides `squeezedThermalCoeffA`, `squeezedThermalCoeffB`, `squeezedThermalCoeffC`, `squeezedThermalCoeffZ`, `squeezedThermalGap`, `squeezedThermalGap_pos`, `squeezedThermalKernel`, `squeezedThermalMixedKernel`, `squeezedThermalOperator`, `squeezedThermalOperator_apply`, and 1 further auxiliary declarations (11 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.SqueezedThermal` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/SqueezedThermal.lean#L14-L156

import Definitions.hex_ee.hex_82.Def_CVQKD_Components_SqueezedCoherent
import Definitions.hex_e7.hex_b8.Def_CVQKD_Components_Squeezing
import Definitions.hex_b1.hex_f2.Def_CVQKD_Components_TwoModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

/-! The full off-diagonal kernel of the constructed squeezed thermal operator.
The single Gaussian composition is an identity of actual bounded operators. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

def squeezedThermalOperator (r₁ r₂ : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    HermitianTC (Space (ABModes 1)) :=
  sandwichMap (squeezing z hz).toLinearIsometry.toContinuousLinearMap
    (twoModeThermalOperator r₁ r₂)

theorem squeezedThermalOperator_apply (r₁ r₂ : ℝ) (z : ℂ) (hz : ‖z‖ < 1)
    (x : Space (ABModes 1)) :
    operator (squeezedThermalOperator r₁ r₂ z hz) x =
      squeezingMap z (operator (twoModeThermalOperator r₁ r₂) ((squeezingMap z).adjoint x)) := by
  rw [squeezedThermalOperator, sandwichMap_operator, sandwich]
  rfl

def squeezedThermalMixedKernel (r₁ r₂ : ℝ) (z : ℂ) (u t : ℂ × ℂ) : ℂ :=
  (((1 - r₁) * (1 - r₂) : ℝ) : ℂ) * (squeezingScale z : ℂ) * Complex.exp
    (-((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 + ‖t.1‖ ^ 2 + ‖t.2‖ ^ 2 : ℝ) : ℂ) / 2 +
      z * conj u.1 * conj u.2 - conj z * (r₁ : ℂ) * r₂ * t.1 * t.2 +
      (squeezingScale z : ℂ) * ((r₁ : ℂ) * conj u.1 * t.1 + (r₂ : ℂ) * conj u.2 * t.2))

 def squeezedThermalConstant (z : ℂ) (u v : ℂ × ℂ) : ℂ :=
  -((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 + ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 : ℝ) : ℂ) / 2 +
    z * conj u.1 * conj u.2 + conj z * v.1 * v.2

def squeezedThermalGap (r₁ r₂ : ℝ) (z : ℂ) : ℝ := 1 - r₁ * r₂ * ‖z‖ ^ 2

theorem squeezedThermalGap_pos {r₁ r₂ : ℝ}
    (_h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1)
    {z : ℂ} (hz : ‖z‖ < 1) : 0 < squeezedThermalGap r₁ r₂ z := by
  have hq : r₁ * r₂ ≤ 1 := mul_le_one₀ h₁₁.le h₂₀ h₂₁.le
  have hk : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hqk := mul_le_mul_of_nonneg_right hq (sq_nonneg ‖z‖)
  unfold squeezedThermalGap
  nlinarith

def squeezedThermalCoeffC (r₁ r₂ : ℝ) (z : ℂ) : ℝ :=
  (1 - r₁) * (1 - r₂) * (1 - ‖z‖ ^ 2) / squeezedThermalGap r₁ r₂ z

def squeezedThermalCoeffA (r₁ r₂ : ℝ) (z : ℂ) : ℝ :=
  r₁ * (1 - ‖z‖ ^ 2) / squeezedThermalGap r₁ r₂ z

def squeezedThermalCoeffB (r₁ r₂ : ℝ) (z : ℂ) : ℝ :=
  r₂ * (1 - ‖z‖ ^ 2) / squeezedThermalGap r₁ r₂ z

def squeezedThermalCoeffZ (r₁ r₂ : ℝ) (z : ℂ) : ℂ :=
  z * ((1 - r₁ * r₂ : ℝ) : ℂ) / (squeezedThermalGap r₁ r₂ z : ℂ)

def squeezedThermalKernel (r₁ r₂ : ℝ) (z : ℂ) (u v : ℂ × ℂ) : ℂ :=
  (squeezedThermalCoeffC r₁ r₂ z : ℂ) * Complex.exp
    (-((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 + ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 : ℝ) : ℂ) / 2 +
      (squeezedThermalCoeffA r₁ r₂ z : ℂ) * conj u.1 * v.1 +
      (squeezedThermalCoeffB r₁ r₂ z : ℂ) * conj u.2 * v.2 +
      squeezedThermalCoeffZ r₁ r₂ z * conj u.1 * conj u.2 +
      conj (squeezedThermalCoeffZ r₁ r₂ z) * v.1 * v.2)

end CVQKD.Components


