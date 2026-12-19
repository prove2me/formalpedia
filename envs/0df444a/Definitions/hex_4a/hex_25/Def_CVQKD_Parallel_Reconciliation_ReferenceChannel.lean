-- Prove2me | Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
-- name    : CVQKD_Parallel_Reconciliation_ReferenceChannel
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:51.9734+00:00
-- url     : https://prove2.me/theorems/4a251beb-7223-5cac-bae6-c4bd8187bb7d
-- title:
--   CVQKD definitions for Parallel / Reconciliation / ReferenceChannel
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Reconciliation.ReferenceChannel` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The literal total, finite-output eight-dimensional soft-announcement map. Only its Gaussian reference law is factored. The zero-radius default remains part of the actual map on every input, including records that later abort. Specifically, it provides `Announcement`, `BlockAnnouncement`, `CoefficientSymbol`, `RadialSymbol`, `announce`, `blockAlpha_eq_fixedTargetIsometry`, `blockAnnouncement`, `canonicalAnnounce`, `canonicalBlockAnnouncement`, `coefficientSymbol`, and 12 further auxiliary declarations (22 declarations in total).
--
--   Mathematically, these definitions belong to the parallel information reconciliation, verification tagging, and leftover-hashing privacy amplification layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Reconciliation.ReferenceChannel` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Reconciliation/ReferenceChannel.lean#L14-L231

import Definitions.hex_ac.hex_72.Def_CVQKD_Parallel_Reconciliation_Algebra
import Definitions.hex_6d.hex_50.Def_CVQKD_Parallel_Reconciliation_AlgebraGram
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_81.hex_d9.Def_CVQKD_Parallel_Reconciliation_ReferenceCells
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! The literal total, finite-output eight-dimensional soft-announcement map.
Only its Gaussian reference law is factored. The zero-radius default remains
part of the actual map on every input, including records that later abort. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory CVQKD.VirtualSymmetry
namespace CVQKD.Parallel.Reconciliation

/-- Inclusive finite radial indices, including the clipping endpoint. -/
abbrev RadialSymbol (q : Quantization) :=
  {k : ℤ // k ∈ Finset.Icc 0 (q.radialLevels : ℤ)}

/-- Inclusive signed floors: both endpoints `-J` and `J` are retained. -/
abbrev CoefficientSymbol (q : Quantization) :=
  {k : ℤ // k ∈ Finset.Icc (-(q.J : ℤ)) (q.J : ℤ)}

abbrev BlockAnnouncement (q : Quantization) :=
  RadialSymbol q × (Fin 8 → CoefficientSymbol q)

abbrev Announcement (n : ℕ) (q : Quantization) :=
  Fin (n / 4) → BlockAnnouncement q

/-- Exact finite radial data, constructed before any acceptance decision. -/
def radialSymbol (q : Quantization) (y : Block) : RadialSymbol q :=
  ⟨q.radialIndex ‖y‖, q.radialIndex_mem (norm_nonneg y)⟩

/-- Unit Euclidean coefficients satisfy the exact inclusive scalar range. -/
theorem unitBlock_coordinate_bounds (v : Block) (hv : ‖v‖ = 1) (i : Fin 8) :
    -1 ≤ v i ∧ v i ≤ 1 := by
  have h := PiLp.norm_apply_le v i
  rw [hv, Real.norm_eq_abs] at h
  exact abs_le.mp h

def coefficientSymbol (q : Quantization) (v : Block) (hv : ‖v‖ = 1)
    (i : Fin 8) : CoefficientSymbol q :=
  ⟨q.coefficientIndex (v i), q.coefficientIndex_mem (unitBlock_coordinate_bounds v hv i)⟩

/-- The actual clipped radial floor and eight signed coefficient floors. -/
def blockAnnouncement (q : Quantization) (z : TargetBits) (y : Block) :
    BlockAnnouncement q :=
  (radialSymbol q y, coefficientSymbol q (blockAlpha z y) (blockAlpha_norm z y))

/-- Canonical radius/direction cells used only to construct the reference law. -/
def canonicalBlockAnnouncement (q : Quantization) (y : Block) : BlockAnnouncement q :=
  (radialSymbol q y, coefficientSymbol q (direction y) (direction_norm y))

/-- The total protocol announcement on the original complex record. -/
def announce (n : ℕ) (hn : 4 ∣ n) (q : Quantization) (z : RawTargets n)
    (y : Outcome n) : Announcement n q :=
  fun b => blockAnnouncement q (z b) (blockCoordinates n hn y b)

/-- The canonical finite reference cells, before Bob's abort rule. -/
def canonicalAnnounce (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    (y : Outcome n) : Announcement n q :=
  fun b => canonicalBlockAnnouncement q (blockCoordinates n hn y b)

theorem measurable_direction : Measurable direction := by
  exact Measurable.ite (measurableSet_singleton (0 : Block)) measurable_const
    (measurable_norm.inv.smul measurable_id)

theorem measurable_blockAlpha (z : TargetBits) : Measurable (blockAlpha z) := by
  have he : blockAlpha z = fun y => act (fixedTargetMatrix (target z)) (direction y) := by
    funext y
    exact alpha_eq_fixedTarget _ _
  rw [he]
  exact (act (fixedTargetMatrix (target z))).continuous_of_finiteDimensional.measurable.comp
    measurable_direction

theorem measurable_radialSymbol (q : Quantization) : Measurable (radialSymbol q) :=
  (q.measurable_radialIndex.comp measurable_norm).subtype_mk

theorem measurable_coefficientSymbol {X : Type*} [MeasurableSpace X]
    (q : Quantization) {v : X → Block} (hv : Measurable v)
    (hu : ∀ x, ‖v x‖ = 1) (i : Fin 8) :
    Measurable (fun x => coefficientSymbol q (v x) (hu x) i) :=
  (q.measurable_coefficientIndex.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 8 => ℝ) i).measurable.comp hv)).subtype_mk

theorem measurable_blockAnnouncement (q : Quantization) (z : TargetBits) :
    Measurable (blockAnnouncement q z) := by
  exact (measurable_radialSymbol q).prodMk (measurable_pi_lambda _ fun i =>
    measurable_coefficientSymbol q (measurable_blockAlpha z) (blockAlpha_norm z) i)

theorem measurable_canonicalBlockAnnouncement (q : Quantization) :
    Measurable (canonicalBlockAnnouncement q) := by
  exact (measurable_radialSymbol q).prodMk (measurable_pi_lambda _ fun i =>
    measurable_coefficientSymbol q measurable_direction direction_norm i)

theorem measurable_announce (n : ℕ) (hn : 4 ∣ n) (q : Quantization) (z : RawTargets n) :
    Measurable (announce n hn q z) := by
  apply measurable_pi_lambda
  intro b
  exact (measurable_blockAnnouncement q (z b)).comp
    ((PiLp.continuous_apply 2 (fun _ : Fin (n / 4) => Block) b).comp (blockCoordinates n hn).continuous).measurable

theorem measurable_canonicalAnnounce (n : ℕ) (hn : 4 ∣ n) (q : Quantization) :
    Measurable (canonicalAnnounce n hn q) := by
  apply measurable_pi_lambda
  intro b
  exact (measurable_canonicalBlockAnnouncement q).comp
    ((PiLp.continuous_apply 2 (fun _ : Fin (n / 4) => Block) b).comp (blockCoordinates n hn).continuous).measurable

/-- The normalized reference announcement mass; it depends measurably on the
Gaussian width and has not been conditioned on acceptance. -/
def referenceMass (n : ℕ) (hn : 4 ∣ n) (q : Quantization) (s : ℝ)
    (c : Announcement n q) : ℝ :=
  gaussianCellMass n (canonicalAnnounce n hn q) s c

/-- Bob's actual coefficient vector is the fixed-target real isometry of
his prescribed unit direction. -/
theorem blockAlpha_eq_fixedTargetIsometry (z : TargetBits) (y : Block) :
    blockAlpha z y = fixedTargetIsometry z (direction y) := by
  rw [fixedTargetIsometry_apply]
  exact alpha_eq_fixedTarget _ _

/-- The actual fixed-target blockwise orthogonal map on the original record. -/
def reconciliationIsometry (n : ℕ) (hn : 4 ∣ n) (z : RawTargets n) :
    Outcome n ≃ₗᵢ[ℝ] Outcome n :=
  blockDiagonalIsometry n hn (fun b => fixedTargetIsometry (z b))

end CVQKD.Parallel.Reconciliation


