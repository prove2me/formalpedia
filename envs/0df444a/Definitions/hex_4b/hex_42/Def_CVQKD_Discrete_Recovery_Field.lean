-- Prove2me | Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
-- name    : CVQKD_Discrete_Recovery_Field
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:38:13.373464+00:00
-- url     : https://prove2.me/theorems/4b42cd2a-1b8b-55c2-93b3-1c265b6c4498
-- title:
--   CVQKD definitions for Discrete / Recovery / Field
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Recovery.Field` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The continuous quadratic form and its normalization, including s = 0. Specifically, it provides `continuous_jointScore`, `jointScore`, `rotate_integral`, `tiltedMass`, `twoModeForm`, `upperDensity` (6 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Recovery.Field` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/Field.lean#L57-L150

import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! The continuous quadratic form and its normalization, including s = 0. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

variable {n m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

def jointScore (h a : ℝ) (z : Outcome n × Outcome n) : ℝ :=
  h * ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 - 2 * a * (inner ℂ z.1 z.2).re

def tiltedMass (s h a : ℝ) (ψ : Joint n H) (z : Outcome n × Outcome n) : ℝ :=
  Real.exp (-s * jointScore h a z) * ‖recordVector ψ z‖ ^ 2

/-- Weak quadratic form of the tensor product of the tilted two-mode
heterodyne effects, including both normalizing factors per mode pair. -/
def twoModeForm (s h a : ℝ) (ψ : Joint n H) : ℝ :=
  (Real.pi⁻¹) ^ (2 * n) * ∫ z, tiltedMass s h a ψ z ∂volume.prod volume

theorem continuous_jointScore (h a : ℝ) :
    Continuous (jointScore (n := n) h a) := by
  unfold jointScore
  fun_prop

def upperDensity (s h a : ℝ) (ψ : Joint n H) (R : H →L[ℂ] H)
    (z : Outcome n × Outcome n) : ℝ≥0∞ :=
  fieldPrice s h a (WithLp.ofLp z.2) (WithLp.ofLp z.1) * mass (R (recordVector ψ z))

theorem rotate_integral (U : ModeUnitary n) {f : Outcome n × Outcome n → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ y : Outcome n, ∫⁻ x : Outcome n, f (recordAction n U (x,y))) =
      ∫⁻ z, f z ∂volume.prod volume := by
  have hp := recordAction_measurePreserving n U
  exact (lintegral_prod_symm (μ := volume) (ν := volume) (fun z => f (recordAction n U z))
    (hf.comp hp.measurable).aemeasurable).symm.trans (hp.lintegral_comp hf)

end CVQKD.Discrete


