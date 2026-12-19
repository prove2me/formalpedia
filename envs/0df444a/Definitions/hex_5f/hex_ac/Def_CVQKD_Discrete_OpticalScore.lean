-- Prove2me | Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
-- name    : CVQKD_Discrete_OpticalScore
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:12.94129+00:00
-- url     : https://prove2.me/theorems/5fac0354-f685-5d24-82de-0f54a658633c
-- title:
--   CVQKD definitions for Discrete / OpticalScore
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.OpticalScore` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The displaced single-mode inverse and the optimal comparison for a fixed complex record. All label maps act on the extracted coefficients only. Specifically, it provides `opticalScore`, `phasedMap`, `phasedMap_apply`, `scoreEffect`, `scoreFactor`, `scoreShift`, `scoreW`, `score_density`, `score_valid` (9 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.OpticalScore` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/OpticalScore.lean#L34-L132

import Definitions.hex_91.hex_72.Def_CVQKD_Discrete_CreationFactor
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_8c.hex_98.Def_CVQKD_Discrete_InverseRow
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

/-! The displaced single-mode inverse and the optimal comparison for a fixed
complex record. All label maps act on the extracted coefficients only. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
namespace CVQKD.Discrete

open ContinuousLinearMap

def opticalScore (h a : ℝ) (x y : ℂ) : ℝ :=
  h * ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * a * (conj x * y).re

def scoreShift (s a : ℝ) (y : ℂ) : ℂ := (s : ℂ) * a * y

theorem score_valid {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ) :
    ValidTilt (1 + s * h) (scoreShift s a y) := by
  rcases hs.eq_or_lt with he | hp
  · subst s
    exact Or.inr (by simp [scoreShift])
  · exact Or.inl (lt_add_of_pos_right _ (mul_pos hp hh))

theorem score_density (s h a : ℝ) (y x : ℂ) :
    tiltDensity (1 + s * h) (scoreShift s a y) (s * ‖y‖ ^ 2) x =
      Real.exp (-s * opticalScore h a x y) / Real.pi := by
  unfold tiltDensity logTilt scoreShift opticalScore
  congr 2
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

def scoreEffect (s h a : ℝ) (y : ℂ) : Mode →L[ℂ] Mode :=
  tiltEffect (1 + s * h) (scoreShift s a y) (s * ‖y‖ ^ 2)

def scoreFactor (m : ℕ) (s h a : ℝ) (y : ℂ) : Levels m →L[ℂ] Levels m :=
  inverseFactor m (1 + s * h) (scoreShift s a y)

/-- Analytic output factor. Its phase is retained in the finite matrix. -/
def scoreW (s h a : ℝ) (x y : ℂ) : ℂ :=
  Complex.exp ((s : ℂ) * ((a : ℂ) * (conj x * y) - (h : ℂ) * (‖x‖ : ℂ) ^ 2 / 2))

variable {m : ℕ}

def phasedMap (s h a : ℝ) (y : ℂ) (labels : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) :
    Levels m →L[ℂ] Levels m :=
  (levelMatrix (Matrix.diagonal (fun i => scoreW s h a (labels i) y))).comp L

theorem phasedMap_apply (s h a : ℝ) (y : ℂ) (labels : Fin m → ℂ)
    (L : Levels m →L[ℂ] Levels m) (x : Levels m) (i : Fin m) :
    phasedMap s h a y labels L x i = scoreW s h a (labels i) y * L x i := by
  simp [phasedMap, levelMatrix_apply, Matrix.diagonal_apply]

end CVQKD.Discrete


