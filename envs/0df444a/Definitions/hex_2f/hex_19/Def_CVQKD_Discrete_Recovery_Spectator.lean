-- Prove2me | Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
-- name    : CVQKD_Discrete_Recovery_Spectator
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:45.26554+00:00
-- url     : https://prove2.me/theorems/2f191cf7-19b1-551b-85a4-1128ac80c3f7
-- title:
--   CVQKD definitions for Discrete / Recovery / Spectator
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Recovery.Spectator` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Spectator extension of the optical row inequality. Finite partial sums over an arbitrary Hilbert basis avoid a separability assumption on the spectator. Specifically, it provides `continuous_oneModeCoherent`, `mass`, `piWeight`, `sampleKet`, `sampleKet_inner`, `scoreWeight` (6 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Recovery.Spectator` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/Spectator.lean#L16-L35

import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution

/-! Spectator extension of the optical row inequality. Finite partial sums over
an arbitrary Hilbert basis avoid a separability assumption on the spectator. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

variable {m : ℕ}

def mass {E : Type*} [NormedAddCommGroup E] (z : E) : ℝ≥0∞ :=
  ENNReal.ofReal (‖z‖ ^ 2)

def scoreWeight (s h a : ℝ) (x y : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-s * opticalScore h a x y))

def piWeight : ℝ≥0∞ := ENNReal.ofReal (Real.pi)⁻¹

def sampleKet (L : Levels m →L[ℂ] Levels m) (i : Fin m) : Mode :=
  adjoint (L.comp (numberExtract m)) (unitLevel i)

theorem sampleKet_inner (L : Levels m →L[ℂ] Levels m) (i : Fin m) (v : Mode) :
    inner ℂ (sampleKet L i) v = L (numberExtract m v) i := by
  rw [sampleKet, adjoint_inner_left, comp_apply, unitLevel, EuclideanSpace.inner_single_left,
    map_one, one_mul]

theorem continuous_oneModeCoherent : Continuous oneModeCoherent := by
  have ha : Continuous oneModeAmplitude :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun _ => continuous_id))
  exact continuous_opticalCoherent.comp ha

end CVQKD.Discrete


