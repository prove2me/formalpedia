-- Prove2me | Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
-- name    : CVQKD_Parallel_Reconciliation_ReferenceGeometry
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:38.107556+00:00
-- url     : https://prove2.me/theorems/2a4ef3a9-eb70-54db-9ad4-77a5baa593b2
-- title:
--   CVQKD definitions for Parallel / Reconciliation / ReferenceGeometry
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Reconciliation.ReferenceGeometry` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Exact grouping of interleaved real and imaginary record coordinates into consecutive real blocks of dimension eight. The grouping and blockwise maps are real Hilbert isometries, so their Lebesgue and Gaussian transport uses no spherical distribution or separate independent-block premise. Specifically, it provides `BlockRecords`, `Blocks`, `RawTargets`, `blockCoordinates`, `blockDiagonalIsometry`, `blockDiagonalIsometry_block`, `blockIndexEquiv`, `blockProjection`, `blockProjection_apply`, `rawTargetEquiv`, and 3 further auxiliary declarations (13 declarations in total).
--
--   Mathematically, these definitions belong to the parallel information reconciliation, verification tagging, and leftover-hashing privacy amplification layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Reconciliation.ReferenceGeometry` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Reconciliation/ReferenceGeometry.lean#L14-L109

import Definitions.hex_ac.hex_72.Def_CVQKD_Parallel_Reconciliation_Algebra
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Exact grouping of interleaved real and imaginary record coordinates into
consecutive real blocks of dimension eight. The grouping and blockwise maps
are real Hilbert isometries, so their Lebesgue and Gaussian transport uses no
spherical distribution or separate independent-block premise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory CVQKD.VirtualSymmetry
namespace CVQKD.Parallel.Reconciliation

abbrev Blocks (n : ℕ) := PiLp 2 (fun _ : Fin (n / 4) => Block)
abbrev BlockRecords (n : ℕ) := Blocks n
abbrev RawTargets (n : ℕ) := Fin (n / 4) → TargetBits

/-- Flatten by `2*mode + realImag`, then regroup by blocks of eight. -/
def blockIndexEquiv (n : ℕ) (hn : 4 ∣ n) :
    (Fin n × Fin 2) ≃ (Fin (n / 4) × Fin 8) :=
  finProdFinEquiv.trans ((finCongr (by
    have h := Nat.mod_eq_zero_of_dvd hn
    omega)).trans finProdFinEquiv.symm)

/-- Literal consecutive eight-real-coordinate blocks of the complex record. -/
def blockCoordinates (n : ℕ) (hn : 4 ∣ n) :
    Outcome n ≃ₗᵢ[ℝ] BlockRecords n :=
  (realCoordinates (Fin n)).trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      ((blockIndexEquiv n hn).trans
        (Equiv.sigmaEquivProd (Fin (n / 4)) (Fin 8)).symm)).trans
      (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin (n / 4)) (_ : Fin 8) => ℝ)))

/-- The true block projection as a real linear map. -/
def blockProjection (n : ℕ) (hn : 4 ∣ n) (b : Fin (n / 4)) :
    Outcome n →ₗ[ℝ] Block :=
  (PiLp.projₗ (p := 2) (𝕜 := ℝ) (β := fun _ : Fin (n / 4) => Block) b).comp
    (blockCoordinates n hn).toLinearEquiv.toLinearMap

@[simp] theorem blockProjection_apply (n : ℕ) (hn : 4 ∣ n)
    (b : Fin (n / 4)) (y : Outcome n) :
    blockProjection n hn b y = blockCoordinates n hn y b := rfl

/-- Independent prescribed block isometries act on the original record,
with the exact complex-to-real grouping conjugated on both sides. -/
def blockDiagonalIsometry (n : ℕ) (hn : 4 ∣ n)
    (e : Fin (n / 4) → Block ≃ₗᵢ[ℝ] Block) :
    Outcome n ≃ₗᵢ[ℝ] Outcome n :=
  (blockCoordinates n hn).trans
    ((LinearIsometryEquiv.piLpCongrRight 2 e).trans (blockCoordinates n hn).symm)

@[simp] theorem blockDiagonalIsometry_block (n : ℕ) (hn : 4 ∣ n)
    (e : Fin (n / 4) → Block ≃ₗᵢ[ℝ] Block) (y : Outcome n) (b : Fin (n / 4)) :
    blockCoordinates n hn (blockDiagonalIsometry n hn e y) b =
      e b (blockCoordinates n hn y b) := by
  simp [blockDiagonalIsometry, LinearIsometryEquiv.piLpCongrRight_apply]

/-- Target bits are concatenated block by block in the manuscript's order. -/
def rawTargetIndexEquiv (n : ℕ) (hn : 4 ∣ n) :
    (Fin (n / 4) × Fin 8) ≃ Fin (2 * n) :=
  finProdFinEquiv.trans (finCongr (by
    have h := Nat.mod_eq_zero_of_dvd hn
    omega))

/-- The actual blockwise target as the exactly `2*n`-bit word consumed by
syndrome and verification functions. -/
def rawTargetEquiv (n : ℕ) (hn : 4 ∣ n) : RawTargets n ≃ (Fin (2 * n) → Bool) where
  toFun z i := z ((rawTargetIndexEquiv n hn).symm i).1
    ((rawTargetIndexEquiv n hn).symm i).2
  invFun w b i := w (rawTargetIndexEquiv n hn (b,i))
  left_inv z := by
    funext b i
    exact congrArg (fun p => z p.1 p.2) ((rawTargetIndexEquiv n hn).symm_apply_apply (b,i))
  right_inv w := by
    funext i
    exact congrArg w ((rawTargetIndexEquiv n hn).apply_symm_apply i)

@[simp] theorem rawTargetEquiv_apply_block (n : ℕ) (hn : 4 ∣ n)
    (z : RawTargets n) (b : Fin (n / 4)) (i : Fin 8) :
    rawTargetEquiv n hn z (rawTargetIndexEquiv n hn (b,i)) = z b i := by
  change z ((rawTargetIndexEquiv n hn).symm (rawTargetIndexEquiv n hn (b,i))).1
    ((rawTargetIndexEquiv n hn).symm (rawTargetIndexEquiv n hn (b,i))).2 = z b i
  rw [Equiv.symm_apply_apply]

/-- The target block encoding has the manuscript's exact cardinality. -/
theorem rawTargets_card (n : ℕ) (hn : 4 ∣ n) :
    Fintype.card (RawTargets n) = 2 ^ (2 * n) := by
  have hc : 8 * (n / 4) = 2 * n := by
    have h := Nat.mod_eq_zero_of_dvd hn
    omega
  simp only [RawTargets, TargetBits, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [← pow_mul, hc]

end CVQKD.Parallel.Reconciliation


