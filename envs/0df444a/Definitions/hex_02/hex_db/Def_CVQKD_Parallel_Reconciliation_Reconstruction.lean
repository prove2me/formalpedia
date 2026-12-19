-- Prove2me | Definitions.hex_02.hex_db.Def_CVQKD_Parallel_Reconciliation_Reconstruction
-- name    : CVQKD_Parallel_Reconciliation_Reconstruction
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:21:20.261469+00:00
-- url     : https://prove2.me/theorems/02db73ce-0daa-565c-9089-bafdcb4e5c96
-- title:
--   CVQKD Gaussian definitions for Parallel / Reconciliation / Reconstruction
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Reconciliation.Reconstruction` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Literal finite-announcement reconstruction and deterministic error bounds. The correct target is an explicit argument. Bob's energy test is used only to exclude radial clipping in the error estimate, never to define the channel. Specifically, it provides `announcedCoefficients`, `announcedCoefficients_blockAnnouncement`, `announcedRadius`, `announcedRadius_blockAnnouncement`, `bobLower`, `bobUpper`, `bob_norm_interval`, `coefficient_action_error`, `coefficient_reconstruction_error`, `decodeBlock`, and 8 further auxiliary declarations (18 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Reconciliation.Reconstruction` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Reconciliation/Reconstruction.lean#L12-L229

import Definitions.hex_4a.hex_2f.Def_CVQKD_Parallel_Reconciliation_Acceptance
import Definitions.hex_ac.hex_72.Def_CVQKD_Parallel_Reconciliation_Algebra
import Definitions.hex_6d.hex_50.Def_CVQKD_Parallel_Reconciliation_AlgebraGram
import Definitions.hex_d3.hex_51.Def_CVQKD_Parallel_Reconciliation_AlgebraGram_GaussExt
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_95.hex_a5.Def_CVQKD_Parallel_Reconciliation_Algebra_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_96.hex_02.Def_CVQKD_Parallel_Reconciliation_Quantization_GaussExt
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_e0.hex_24.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry_GaussExt
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Literal finite-announcement reconstruction and deterministic error bounds.
The correct target is an explicit argument. Bob's energy test is used only to
exclude radial clipping in the error estimate, never to define the channel. -/
noncomputable section
open scoped BigOperators Matrix
open MeasureTheory Matrix WithLp CVQKD.VirtualSymmetry
namespace CVQKD.Parallel.Reconciliation

/-- Decode the announced finite signed indices back to the exact fixed mesh. -/
def announcedCoefficients (q : Quantization) (c : BlockAnnouncement q) : Block :=
  toLp 2 (fun i => q.deltaAlpha * ((c.2 i).val : ℝ))

def announcedRadius (q : Quantization) (c : BlockAnnouncement q) : ℝ :=
  q.deltaR * (c.1.val : ℝ)

/-- Actual reconstruction from only the finite announcement and the target. -/
def decodeBlock (q : Quantization) (z : TargetBits) (c : BlockAnnouncement q) : Block :=
  announcedRadius q c • act (R (announcedCoefficients q c))ᵀ (target z)

/-- Componentwise signed-floor coefficients, with no hidden clipping. -/
def quantizedCoefficients (q : Quantization) (a : Block) : Block :=
  toLp 2 (fun i => q.coefficient (a i))

@[simp] theorem announcedRadius_blockAnnouncement (q : Quantization)
    (z : TargetBits) (y : Block) :
    announcedRadius q (blockAnnouncement q z y) = q.radial ‖y‖ := rfl

@[simp] theorem announcedCoefficients_blockAnnouncement (q : Quantization)
    (z : TargetBits) (y : Block) :
    announcedCoefficients q (blockAnnouncement q z y) =
      quantizedCoefficients q (blockAlpha z y) := rfl

/-- Eight actual signed floor errors, measured in the Euclidean norm. -/
theorem coefficient_reconstruction_error (q : Quantization) (a : Block) :
    ‖a - quantizedCoefficients q a‖ ≤ Real.sqrt 8 * q.deltaAlpha := by
  have hs : ∑ i : Fin 8, (a i - q.coefficient (a i)) ^ 2 ≤ 8 * q.deltaAlpha ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin 8, q.deltaAlpha ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have he := q.coefficient_error (a i)
        nlinarith [q.deltaAlpha_pos]
      _ = _ := by simp
  calc
    ‖a - quantizedCoefficients q a‖ =
        Real.sqrt (∑ i : Fin 8, (a i - q.coefficient (a i)) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp [quantizedCoefficients, Real.norm_eq_abs]
    _ ≤ Real.sqrt (8 * q.deltaAlpha ^ 2) := Real.sqrt_le_sqrt hs
    _ = Real.sqrt 8 * q.deltaAlpha := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_sq q.deltaAlpha_pos.le]

/-- The decoded perturbation is exactly the coefficient perturbation norm. -/
theorem coefficient_action_error (q : Quantization) (z : TargetBits) (a : Block) :
    ‖act (R a)ᵀ (target z) -
      act (R (quantizedCoefficients q a))ᵀ (target z)‖ ≤
        Real.sqrt 8 * q.deltaAlpha := by
  have he : act (R a)ᵀ (target z) -
      act (R (quantizedCoefficients q a))ᵀ (target z) =
      act (R (a - quantizedCoefficients q a))ᵀ (target z) := by
    rw [R_sub, Matrix.transpose_sub]
    simp [act, map_sub]
  rw [he, act_R_transpose_norm, target_norm, mul_one]
  exact coefficient_reconstruction_error q a

/-- The manuscript's exact one-block estimate, including zero blocks. -/
theorem decodeBlock_error (q : Quantization) (z : TargetBits) (y : Block)
    (hclip : ‖y‖ ≤ q.radiusMax) :
    ‖y - decodeBlock q z (blockAnnouncement q z y)‖ ≤
      q.deltaR + ‖y‖ * Real.sqrt 8 * q.deltaAlpha := by
  let a := blockAlpha z y
  let ah := quantizedCoefficients q a
  let r := ‖y‖
  let rh := q.radial r
  have hrh : 0 ≤ rh := q.radial_nonneg (norm_nonneg y)
  have herr := q.radial_error hclip
  have hnorm : ‖act (R a)ᵀ (target z)‖ = 1 := by
    rw [show a = blockAlpha z y from rfl, reconstruct_direction, direction_norm]
  have he : y - decodeBlock q z (blockAnnouncement q z y) =
      (r - rh) • act (R a)ᵀ (target z) +
        rh • (act (R a)ᵀ (target z) - act (R ah)ᵀ (target z)) := by
    change y - rh • act (R ah)ᵀ (target z) = _
    rw [← reconstruct_block z y]
    dsimp [r]
    module
  rw [he]
  calc
    _ ≤ ‖(r - rh) • act (R a)ᵀ (target z)‖ +
        ‖rh • (act (R a)ᵀ (target z) - act (R ah)ᵀ (target z))‖ := norm_add_le _ _
    _ = (r - rh) + rh * ‖act (R a)ᵀ (target z) - act (R ah)ᵀ (target z)‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg herr.1,
        Real.norm_of_nonneg hrh, hnorm, mul_one]
    _ ≤ q.deltaR + rh * (Real.sqrt 8 * q.deltaAlpha) :=
      add_le_add herr.2.le
        (mul_le_mul_of_nonneg_left (coefficient_action_error q z a) hrh)
    _ ≤ q.deltaR + r * Real.sqrt 8 * q.deltaAlpha := by
      have h := q.radial_le r
      have hc : 0 ≤ Real.sqrt 8 * q.deltaAlpha := mul_nonneg (Real.sqrt_nonneg _) q.deltaAlpha_pos.le
      nlinarith [mul_le_mul_of_nonneg_right h hc]

/-- Decode all announced blocks and undo the exact record-coordinate grouping. -/
def reconstruct (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    (z : RawTargets n) (c : Announcement n q) : Outcome n :=
  (blockCoordinates n hn).symm (toLp 2 (fun b => decodeBlock q (z b) (c b)))

def bobLower (n : ℕ) (q : Quantization) (c : Announcement n q) : ℝ :=
  ∑ b, (announcedRadius q (c b)) ^ 2

def bobUpper (n : ℕ) (q : Quantization) (c : Announcement n q) : ℝ :=
  ∑ b, (announcedRadius q (c b) + q.deltaR) ^ 2

/-- Fixed error radius from v0.5, with exactly n/4 eight-real-coordinate blocks. -/
def reconstructionBudget (n : ℕ) (q : Quantization) (Bplus : ℝ) : ℝ :=
  Real.sqrt (n / 4 : ℕ) * q.deltaR +
    Real.sqrt ((n : ℝ) * Bplus) * Real.sqrt 8 * q.deltaAlpha

/-- Bob's actual norm test excludes clipping in every block. -/
theorem no_block_clipping (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    (Bplus : ℝ) (hmax : Real.sqrt ((n : ℝ) * Bplus) ≤ q.radiusMax)
    (Y : Outcome n) (hBob : ‖Y‖ ^ 2 ≤ (n : ℝ) * Bplus) (b : Fin (n / 4)) :
    ‖blockCoordinates n hn Y b‖ ≤ q.radiusMax := by
  have hY : ‖Y‖ ≤ Real.sqrt ((n : ℝ) * Bplus) := by
    rw [Real.le_sqrt (norm_nonneg Y) (by nlinarith [sq_nonneg ‖Y‖])]
    exact hBob
  exact (PiLp.norm_apply_le (blockCoordinates n hn Y) b).trans
    (((blockCoordinates n hn).norm_map Y).le.trans (hY.trans hmax))

/-- Exact inclusive Bob interval, derived from the announcements and his norm test. -/
theorem bob_norm_interval (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    (Bplus : ℝ) (hmax : Real.sqrt ((n : ℝ) * Bplus) ≤ q.radiusMax)
    (z : RawTargets n) (Y : Outcome n) (hBob : ‖Y‖ ^ 2 ≤ (n : ℝ) * Bplus) :
    bobLower n q (announce n hn q z Y) ≤ ‖Y‖ ^ 2 ∧
      ‖Y‖ ^ 2 ≤ bobUpper n q (announce n hn q z Y) := by
  rw [← sum_block_norm_sq n hn Y]
  constructor
  · apply Finset.sum_le_sum
    intro b _
    exact (q.radial_sq_interval (norm_nonneg _)
      (no_block_clipping n hn q Bplus hmax Y hBob b)).1
  · apply Finset.sum_le_sum
    intro b _
    exact (q.radial_sq_interval (norm_nonneg _)
      (no_block_clipping n hn q Bplus hmax Y hBob b)).2

/-- L2 comparison by actual coordinate norms, not a change of norm convention. -/
theorem piL2_norm_le_of_bounds {I V : Type*} [Fintype I]
    [SeminormedAddCommGroup V] (x : PiLp 2 (fun _ : I => V))
    (b : EuclideanSpace ℝ I) (hb : ∀ i, 0 ≤ b i) (hxb : ∀ i, ‖x i‖ ≤ b i) :
    ‖x‖ ≤ ‖b‖ := by
  apply (sq_le_sq₀ (norm_nonneg x) (norm_nonneg b)).mp
  rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [norm_nonneg (x i), hb i, hxb i]

/-- The exact norm of a nonnegative constant real vector, including an empty index set. -/
theorem norm_constant_real {I : Type*} [Fintype I] (a : ℝ) (ha : 0 ≤ a) :
    ‖(toLp 2 (fun _ : I => a) : EuclideanSpace ℝ I)‖ =
      Real.sqrt (Fintype.card I) * a := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_of_nonneg ha, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq ha]

/-- The manuscript's full finite-precision bound from the actual announcements.
Its first term counts exactly n/4 blocks; no extra dimension factor is inserted. -/
theorem reconstruction_error (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    (Bplus : ℝ) (hmax : Real.sqrt ((n : ℝ) * Bplus) ≤ q.radiusMax)
    (z : RawTargets n) (Y : Outcome n) (hBob : ‖Y‖ ^ 2 ≤ (n : ℝ) * Bplus) :
    ‖Y - reconstruct n hn q z (announce n hn q z Y)‖ ≤
      reconstructionBudget n q Bplus := by
  let ys := blockCoordinates n hn Y
  let errors : Blocks n := toLp 2 (fun b =>
    ys b - decodeBlock q (z b) (blockAnnouncement q (z b) (ys b)))
  let radii : EuclideanSpace ℝ (Fin (n / 4)) := toLp 2 (fun b => ‖ys b‖)
  let radialMesh : EuclideanSpace ℝ (Fin (n / 4)) := toLp 2 (fun _ => q.deltaR)
  let c := Real.sqrt 8 * q.deltaAlpha
  have hc : 0 ≤ c := mul_nonneg (Real.sqrt_nonneg _) q.deltaAlpha_pos.le
  have herr : ‖errors‖ ≤ ‖radialMesh + c • radii‖ := by
    apply piL2_norm_le_of_bounds
    · intro b
      change 0 ≤ q.deltaR + c * ‖ys b‖
      exact add_nonneg q.deltaR_pos.le (mul_nonneg hc (norm_nonneg _))
    · intro b
      change ‖ys b - decodeBlock q (z b) (blockAnnouncement q (z b) (ys b))‖ ≤
        q.deltaR + c * ‖ys b‖
      have h := decodeBlock_error q (z b) (ys b)
        (no_block_clipping n hn q Bplus hmax Y hBob b)
      dsimp [c]
      nlinarith
  have hr : ‖radii‖ = ‖Y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    exact sum_block_norm_sq n hn Y
  have hconst : ‖radialMesh‖ = Real.sqrt (n / 4 : ℕ) * q.deltaR := by
    simpa [radialMesh] using norm_constant_real (I := Fin (n / 4)) q.deltaR q.deltaR_pos.le
  have hY : ‖Y‖ ≤ Real.sqrt ((n : ℝ) * Bplus) := by
    rw [Real.le_sqrt (norm_nonneg Y) (by nlinarith [sq_nonneg ‖Y‖])]
    exact hBob
  have he : blockCoordinates n hn
      (Y - reconstruct n hn q z (announce n hn q z Y)) = errors := by
    rw [map_sub]
    simp only [reconstruct, LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [← (blockCoordinates n hn).norm_map
    (Y - reconstruct n hn q z (announce n hn q z Y)), he]
  calc
    _ ≤ ‖radialMesh + c • radii‖ := herr
    _ ≤ ‖radialMesh‖ + ‖c • radii‖ := norm_add_le _ _
    _ = Real.sqrt (n / 4 : ℕ) * q.deltaR + c * ‖Y‖ := by
      rw [hconst, norm_smul, Real.norm_of_nonneg hc, hr]
    _ ≤ reconstructionBudget n q Bplus := by
      have h := mul_le_mul_of_nonneg_left hY hc
      dsimp [reconstructionBudget, c]
      nlinarith

end CVQKD.Parallel.Reconciliation


