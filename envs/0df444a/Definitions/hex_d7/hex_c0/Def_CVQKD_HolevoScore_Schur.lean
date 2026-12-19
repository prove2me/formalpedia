-- Prove2me | Definitions.hex_d7.hex_c0.Def_CVQKD_HolevoScore_Schur
-- name    : CVQKD_HolevoScore_Schur
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:19.831157+00:00
-- url     : https://prove2.me/theorems/d7c0419b-18f4-594d-ad18-a442fe67c6e0
-- title:
--   CVQKD Gaussian definitions for HolevoScore / Schur
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.HolevoScore.Schur` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Elementary global supporting inequality for the scalar Schur complement. This is one ingredient of the audited integral proof; it is not itself the global Holevo majorant or a security theorem. Specifically, it provides `schur`, `schurTangent`, `schur_le_tangent`, `schur_tangent_remainder` (4 declarations in total).
--
--   Mathematically, these definitions belong to the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.HolevoScore.Schur` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/Schur.lean#L9-L33

import Definitions.hex_80.hex_3b.Def_CVQKD_HolevoScore_Geometry

/-! Elementary global supporting inequality for the scalar Schur complement.
This is one ingredient of the audited integral proof; it is not itself the
global Holevo majorant or a security theorem. -/
noncomputable section
namespace CVQKD.HolevoScore

def schur (x y r i theta : ℝ) : ℝ := y - (r ^ 2 + i ^ 2) / (x - theta)

def schurTangent (xs ys rs is_ x y r i theta : ℝ) : ℝ :=
  schur xs ys rs is_ theta + (y - ys) +
    (rs ^ 2 + is_ ^ 2) * (x - xs) / (xs - theta) ^ 2 -
    2 * (rs * (r - rs) + is_ * (i - is_)) / (xs - theta)

theorem schur_tangent_remainder (xs ys rs is_ x y r i theta : ℝ)
    (hx : x - theta ≠ 0) (hs : xs - theta ≠ 0) :
    schur x y r i theta - schurTangent xs ys rs is_ x y r i theta =
      -((r - (x-theta)/(xs-theta)*rs)^2 +
        (i - (x-theta)/(xs-theta)*is_)^2)/(x-theta) := by
  unfold schurTangent schur
  field_simp
  ring

theorem schur_le_tangent (xs ys rs is_ x y r i theta : ℝ)
    (hx : theta < x) (hs : theta < xs) :
    schur x y r i theta ≤ schurTangent xs ys rs is_ x y r i theta := by
  apply sub_nonpos.mp
  rw [schur_tangent_remainder xs ys rs is_ x y r i theta
    (sub_pos.mpr hx).ne' (sub_pos.mpr hs).ne']
  apply div_nonpos_of_nonpos_of_nonneg
  · exact neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · exact (sub_pos.mpr hx).le

end CVQKD.HolevoScore


