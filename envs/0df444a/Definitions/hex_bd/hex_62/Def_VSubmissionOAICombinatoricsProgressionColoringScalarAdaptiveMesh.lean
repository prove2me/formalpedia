-- Prove2me | Definitions.hex_bd.hex_62.Def_VSubmissionOAICombinatoricsProgressionColoringScalarAdaptiveMesh
-- name    : VSubmissionOAICombinatoricsProgressionColoringScalarAdaptiveMesh
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T07:32:23.734549+00:00
-- url     : https://prove2.me/theorems/bd623192-8b0e-57f6-be40-4a5e8e6af913
-- title:
--   Van der Waerden module Submission.OAI.Combinatorics.ProgressionColoring.ScalarAdaptiveMesh
-- statement:
--   Module `Submission.OAI.Combinatorics.ProgressionColoring.ScalarAdaptiveMesh` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_7a.hex_dc.Def_VSubmissionOAICombinatoricsProgressionColoringScalarMesh
import Definitions.hex_aa.hex_9b.Def_VSubmissionOAICombinatoricsProgressionColoringAdaptiveMesh

namespace OAI

/-!
# The adaptive mesh with the selected scalar parameters

This adapter instantiates the proved adaptive-mesh construction with `H=k⁻²`
and `alpha=q^(-(D+1))`. Its interval count agrees with the scalar ceiling used
in the numerical size estimates.
-/

noncomputable section

namespace QuantitativeVanDerWaerden.Parameters

theorem selected_meshScale_le_eighth {k : ℕ} (hk : 3 ≤ k) :
    meshScale k ≤ (1 / 8 : ℝ) := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  unfold meshScale
  apply (div_le_iff₀ hp).mpr
  nlinarith

theorem selected_meshScale_le_one {k : ℕ} (hk : 3 ≤ k) :
    meshScale k ≤ 1 := (selected_meshScale_le_eighth hk).trans (by norm_num)

/-- The actual exponential mesh for the selected progression length and base. -/
def selectedAdaptiveMesh {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) : AdaptiveMesh where
  H := meshScale k
  alpha := scalarAlpha k q
  H_pos := meshScale_pos (by omega)
  H_le := selected_meshScale_le_eighth hk
  alpha_pos := scalarAlpha_pos hq
  alpha_le := scalarAlpha_le_quarter (by omega) hq

@[simp] theorem selectedAdaptiveMesh_H {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) :
    (selectedAdaptiveMesh hk hq).H = meshScale k := rfl

@[simp] theorem selectedAdaptiveMesh_alpha {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) :
    (selectedAdaptiveMesh hk hq).alpha = scalarAlpha k q := rfl

@[simp] theorem selectedAdaptiveMesh_R {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) :
    (selectedAdaptiveMesh hk hq).R = scalarRadius k q := rfl

@[simp] theorem selectedAdaptiveMesh_m {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) :
    (selectedAdaptiveMesh hk hq).m = scalarMeshSize k q := by
  unfold AdaptiveMesh.m scalarMeshSize
  congr 1
  change scalarRadius k q / meshScale k = (k : ℝ) ^ 2 * scalarRadius k q
  simp [meshScale, div_eq_mul_inv, mul_comm]

@[simp] theorem selectedAdaptiveMesh_card {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) :
    Fintype.card (selectedAdaptiveMesh hk hq).Label = 2 * scalarMeshSize k q := by
  rw [AdaptiveMesh.card_label, selectedAdaptiveMesh_m]

/-- Concrete polynomial bound on the adaptive coordinate-label count. -/
theorem selectedAdaptiveMesh_card_le {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q)
    (hlog : 1 ≤ Real.log k)
    (hqlog : (dimension k : ℝ) * Real.log q ≤
      c * k * Real.log k + dimension k * Real.log (2 * (k : ℝ) ^ 2)) :
    (Fintype.card (selectedAdaptiveMesh hk hq).Label : ℝ) ≤
      28 * (k : ℝ) ^ 3 * Real.log k := by
  rw [selectedAdaptiveMesh_card]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    scalarMeshSize_upper (by omega) hq hlog hqlog

end QuantitativeVanDerWaerden.Parameters

end

end OAI


