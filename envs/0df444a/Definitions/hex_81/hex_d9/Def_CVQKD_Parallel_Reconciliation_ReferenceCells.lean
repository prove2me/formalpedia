-- Prove2me | Definitions.hex_81.hex_d9.Def_CVQKD_Parallel_Reconciliation_ReferenceCells
-- name    : CVQKD_Parallel_Reconciliation_ReferenceCells
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:01.541906+00:00
-- url     : https://prove2.me/theorems/81d941bc-d8b8-5a3f-91da-ccf6c8278215
-- title:
--   CVQKD definitions for Parallel / Reconciliation / ReferenceCells
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Reconciliation.ReferenceCells` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Gaussian finite announcement cells with their actual scalar integrals. This module proves a general isometry-transport interface. Its announcements are explicit input maps: the final protocol instantiation must supply the literal block map and its almost-everywhere intertwining identity. No independence under an arbitrary attack or after acceptance is asserted. Specifically, it provides `gaussianCellDensity`, `gaussianCellDensity_le`, `gaussianCellDensity_nonneg`, `gaussianCellMass`, `gaussianCellMass_le_one`, `gaussianCellMass_nonneg`, `gaussianDensity_realIsometry`, `integrable_gaussianCellDensity`, `measurable_gaussianCellDensity`, `measurable_gaussianCellMass`, and 1 further auxiliary declarations (11 declarations in total).
--
--   Mathematically, these definitions belong to the parallel information reconciliation, verification tagging, and leftover-hashing privacy amplification layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Reconciliation.ReferenceCells` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Reconciliation/ReferenceCells.lean#L18-L111

import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Gaussian finite announcement cells with their actual scalar integrals.
This module proves a general isometry-transport interface. Its announcements
are explicit input maps: the final protocol instantiation must supply the
literal block map and its almost-everywhere intertwining identity. No
independence under an arbitrary attack or after acceptance is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory CVQKD.VirtualSymmetry
namespace CVQKD.Parallel.Reconciliation

variable {C : Type*} [MeasurableSpace C] [MeasurableSingletonClass C]

/-- Literal Gaussian density retained in one deterministic announcement cell. -/
def gaussianCellDensity (n : ℕ) (announce : Outcome n → C) (s : ℝ) (c : C)
    (y : Outcome n) : ℝ :=
  if announce y = c then gaussianDensity n s y else 0

/-- The probability mass of the finite announcement cell, before any abort. -/
def gaussianCellMass (n : ℕ) (announce : Outcome n → C) (s : ℝ) (c : C) : ℝ :=
  ∫ y, gaussianCellDensity n announce s c y ∂volume

theorem measurable_gaussianCellDensity (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) (c : C) :
    Measurable (fun p : ℝ × Outcome n => gaussianCellDensity n announce p.1 c p.2) := by
  have hc : MeasurableSet {p : ℝ × Outcome n | announce p.2 = c} :=
    (measurableSet_singleton c).preimage (ha.comp measurable_snd)
  exact Measurable.ite hc (measurable_gaussianDensity n) measurable_const

theorem integrable_gaussianCellDensity (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : ℝ} (hs : 0 < s) (c : C) :
    Integrable (gaussianCellDensity n announce s c) volume := by
  have hc : MeasurableSet {y : Outcome n | announce y = c} :=
    (measurableSet_singleton c).preimage ha
  convert! (integrable_gaussianDensity n hs).indicator hc using 1

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/
set_option linter.unusedSectionVars false in
theorem gaussianCellDensity_nonneg (n : ℕ) (announce : Outcome n → C)
    {s : ℝ} (hs : 0 < s) (c : C) (y : Outcome n) :
    0 ≤ gaussianCellDensity n announce s c y := by
  unfold gaussianCellDensity
  split_ifs
  · exact gaussianDensity_nonneg n hs y
  · exact le_rfl

set_option linter.unusedSectionVars false in
theorem gaussianCellDensity_le (n : ℕ) (announce : Outcome n → C)
    {s : ℝ} (hs : 0 < s) (c : C) (y : Outcome n) :
    gaussianCellDensity n announce s c y ≤ gaussianDensity n s y := by
  unfold gaussianCellDensity
  split_ifs
  · exact le_rfl
  · exact gaussianDensity_nonneg n hs y

theorem gaussianCellMass_nonneg (n : ℕ) (announce : Outcome n → C)
    {s : ℝ} (hs : 0 < s) (c : C) : 0 ≤ gaussianCellMass n announce s c :=
  integral_nonneg (gaussianCellDensity_nonneg n announce hs c)

theorem gaussianCellMass_le_one (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : ℝ} (hs : 0 < s) (c : C) :
    gaussianCellMass n announce s c ≤ 1 := by
  calc
    _ ≤ ∫ y, gaussianDensity n s y ∂volume :=
      integral_mono (integrable_gaussianCellDensity n ha hs c)
        (integrable_gaussianDensity n hs) (gaussianCellDensity_le n announce hs c)
    _ = 1 := integral_gaussianDensity n hs

/-- Width measurability is global; normalization is separately proved for positive widths. -/
theorem measurable_gaussianCellMass (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) (c : C) :
    Measurable (fun s : ℝ => gaussianCellMass n announce s c) :=
  (measurable_gaussianCellDensity n ha c).stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_gaussianCellMass_comp {L : Type*} [MeasurableSpace L]
    (n : ℕ) {announce : Outcome n → C} (ha : Measurable announce)
    {width : L → ℝ} (hw : Measurable width) (c : C) :
    Measurable (fun l => gaussianCellMass n announce (width l) c) :=
  (measurable_gaussianCellMass n ha c).comp hw

/-- The existing literal Gaussian density is invariant under every REAL
orthogonal map, not merely complex-linear passive unitaries. -/
theorem gaussianDensity_realIsometry (n : ℕ)
    (e : Outcome n ≃ₗᵢ[ℝ] Outcome n) (s : ℝ) (y : Outcome n) :
    gaussianDensity n s (e y) = gaussianDensity n s y := by
  simp only [gaussianDensity, e.norm_map]

end CVQKD.Parallel.Reconciliation


