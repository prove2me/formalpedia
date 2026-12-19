-- Prove2me | Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
-- name    : CVQKD_Discrete_TiltedEffect
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:52.663871+00:00
-- url     : https://prove2.me/theorems/c4de7220-c629-531f-85ee-677f07f7cc52
-- title:
--   CVQKD definitions for Discrete / TiltedEffect
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.TiltedEffect` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The continuous heterodyne integral and its action on the full one-mode space. The weight includes the heterodyne factor 1/π. Specifically, it provides `ValidTilt`, `pos`, `continuous_tiltKet`, `logTilt`, `norm_tiltKet_sq`, `tiltDensity`, `tiltDensity_pos`, `tiltEffect`, `tiltKet` (9 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.TiltedEffect` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/TiltedEffect.lean#L14-L72

import Definitions.hex_9f.hex_88.Def_CVQKD_Components_ComplexGaussianIntegral
import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture

/-! The continuous heterodyne integral and its action on the full one-mode space.
The weight includes the heterodyne factor 1/π. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
namespace CVQKD.Discrete

def logTilt (d : ℝ) (w : ℂ) (g : ℝ) (x : ℂ) : ℝ :=
  -(d - 1) * ‖x‖ ^ 2 + 2 * (conj x * w).re - g

def tiltDensity (d : ℝ) (w : ℂ) (g : ℝ) (x : ℂ) : ℝ :=
  Real.exp (logTilt d w g x) / Real.pi

theorem tiltDensity_pos (d : ℝ) (w : ℂ) (g : ℝ) (x : ℂ) : 0 < tiltDensity d w g x :=
  div_pos (Real.exp_pos _) Real.pi_pos

def tiltKet (d : ℝ) (w : ℂ) (g : ℝ) (x : ℂ) : Mode :=
  (Real.sqrt (tiltDensity d w g x) : ℂ) • oneModeCoherent x

theorem continuous_tiltKet (d : ℝ) (w : ℂ) (g : ℝ) : Continuous (tiltKet d w g) := by
  have ha : Continuous oneModeAmplitude :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun _ => continuous_id))
  have hk : Continuous oneModeCoherent := continuous_opticalCoherent.comp ha
  unfold tiltKet tiltDensity logTilt
  fun_prop

theorem norm_tiltKet_sq (d : ℝ) (w : ℂ) (g : ℝ) (x : ℂ) :
    ‖tiltKet d w g x‖ ^ 2 = tiltDensity d w g x := by
  rw [tiltKet, norm_smul, oneModeCoherent, opticalCoherent_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (tiltDensity_pos _ _ _ _).le]

/-- Include the constant weight by the weak resolution of the identity.
At the boundary d = 1, nonzero linear shifts are excluded. -/
def ValidTilt (d : ℝ) (w : ℂ) : Prop := 1 < d ∨ (d = 1 ∧ w = 0)

theorem ValidTilt.pos {d : ℝ} {w : ℂ} (hd : ValidTilt d w) : 0 < d := by
  rcases hd with h | ⟨rfl, _⟩
  · exact lt_trans zero_lt_one h
  · exact zero_lt_one

def tiltEffect (d : ℝ) (w : ℂ) (g : ℝ) : Mode →L[ℂ] Mode :=
  if d = 1 ∧ w = 0 then (Real.exp (-g) : ℂ) • ContinuousLinearMap.id ℂ Mode
  else ∫ x, rankOne ℂ (tiltKet d w g x) (tiltKet d w g x)

end CVQKD.Discrete


