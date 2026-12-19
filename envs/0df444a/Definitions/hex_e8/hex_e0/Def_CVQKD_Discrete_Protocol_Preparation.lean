-- Prove2me | Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
-- name    : CVQKD_Discrete_Protocol_Preparation
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:42:12.006808+00:00
-- url     : https://prove2.me/theorems/e8e0a80b-0de9-53ce-bc32-be603b4016ad
-- title:
--   CVQKD definitions for Discrete / Protocol / Preparation
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Protocol.Preparation` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Exact finite source representation. Only Alice's virtual input is number-limited. Each signal vector lives in the full one-mode space. Specifically, it provides `Constellation`, `Mixing`, `combine`, `entry`, `physicalRow`, `physicalRow_norm`, `samplingMap`, `sourceZ`, `unscaledRow`, `virtualRow` (10 declarations in total).
--
--   Mathematically, these definitions belong to the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Protocol.Preparation` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Preparation.lean#L18-L87

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_4b.hex_8e.Def_CVQKD_Discrete_Recovery_Physical
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent

/-! Exact finite source representation. Only Alice's virtual input is
number-limited. Each signal vector lives in the full one-mode space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}

/-- A physical distribution, independent of the labels used in the test. -/
structure Constellation (m : ℕ) where
  p : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  α : Fin m → ℂ

abbrev Mixing (m : ℕ) := Levels m ≃L[ℂ] Levels m

def entry (K : Levels m →L[ℂ] Levels m) (i j : Fin m) : ℂ := K (unitLevel j) i

def combine (K : Levels m →L[ℂ] Levels m) (v : Fin m → Mode) (i : Fin m) : Mode :=
  ∑ j, entry K i j • v j

variable (C : Constellation m) (K : Mixing m)

def physicalRow (i : Fin m) : Mode :=
  (Real.sqrt (C.p i) : ℂ) • oneModeCoherent (C.α i)

theorem physicalRow_norm (i : Fin m) : ‖physicalRow C i‖ ^ 2 = C.p i := by
  rw [physicalRow, norm_smul, oneModeCoherent, opticalCoherent_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (C.nonneg i)]

def unscaledRow (i : Fin m) : Mode :=
  combine K.symm.toContinuousLinearMap (physicalRow C) i

def sourceZ : ℝ := ∑ i, ‖unscaledRow C K i‖ ^ 2

def virtualRow (i : Fin m) : Mode :=
  (Real.sqrt (sourceZ C K) : ℂ)⁻¹ • unscaledRow C K i

def samplingMap : Levels m →L[ℂ] Levels m :=
  (Real.sqrt (sourceZ C K) : ℂ) • K.toContinuousLinearMap

end CVQKD.Discrete


