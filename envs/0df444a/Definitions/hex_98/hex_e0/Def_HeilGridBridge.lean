-- Prove2me | Definitions.hex_98.hex_e0.Def_HeilGridBridge
-- name    : HeilGridBridge
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T14:28:39.778041+00:00
-- url     : https://prove2.me/theorems/98e0f05a-fe24-5cf4-8fd4-7a5936a9f712
-- title:
--   Heilbronn Giraudin module GridBridge
-- statement:
--   Module `GridBridge` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GridBridge.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Definitions.hex_c9.hex_21.Def_HeilHomogeneousGeometry

namespace Heilbronn.Grid

open OAI.Problem355

noncomputable section

abbrev GridPoint := ℤ × ℤ
abbrev Column := Fin 3 → ℤ

def columns (u v w : Column) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![u 0, v 0, w 0; u 1, v 1, w 1; u 2, v 2, w 2]

def castColumn (u : Column) : Homogeneous.Column := fun i => u i

def project (u : Column) : Point := Homogeneous.project (castColumn u)

lemma det_cast (u v w : Column) :
    (Homogeneous.columns (castColumn u) (castColumn v) (castColumn w)).det =
      ((columns u v w).det : ℝ) := by
  simp [Homogeneous.columns, columns, castColumn, Matrix.det_fin_three]

/-- Projective grid scaling, with the determinant calculated before casting. -/
theorem project_area_lower {N τ : ℤ} (hN : 0 < N) (hτ : 0 ≤ τ)
    {u v w : Column}
    (hu : Homogeneous.InBox (N : ℝ) (castColumn u))
    (hv : Homogeneous.InBox (N : ℝ) (castColumn v))
    (hw : Homogeneous.InBox (N : ℝ) (castColumn w))
    (hd : τ ≤ |(columns u v w).det|) :
    (τ : ℝ) / (16 * (N : ℝ) ^ 3) ≤ triangleArea (project u) (project v) (project w) := by
  apply Homogeneous.project_area_lower_bound_of_box (by exact_mod_cast hN)
    (by exact_mod_cast hτ) hu hv hw
  rw [det_cast, ← Int.cast_abs]
  exact_mod_cast hd

/-- Unlike projective columns of varying height, an affine grid embeds injectively. -/
def scale (N : ℤ) (p : GridPoint) : Point := ((p.1 : ℝ) / N, (p.2 : ℝ) / N)

theorem scale_injective {N : ℤ} (hN : N ≠ 0) : Function.Injective (scale N) := by
  intro p q h
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change (p.1 : ℝ) / N = (q.1 : ℝ) / N at h1
  change (p.2 : ℝ) / N = (q.2 : ℝ) / N at h2
  rw [div_left_inj' hN'] at h1 h2
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

def lift (N : ℤ) (p : GridPoint) : Column := ![p.1, p.2, N]

def orientedDet (p q r : GridPoint) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

theorem det_lift (N : ℤ) (p q r : GridPoint) :
    (columns (lift N p) (lift N q) (lift N r)).det = N * orientedDet p q r := by
  simp [columns, lift, orientedDet, Matrix.det_fin_three]
  ring

theorem scale_area {N : ℤ} (hN : 0 < N) (p q r : GridPoint) :
    triangleArea (scale N p) (scale N q) (scale N r) =
      |(orientedDet p q r : ℝ)| / (2 * (N : ℝ) ^ 2) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have h := Homogeneous.project_area_eq (castColumn (lift N p)) (castColumn (lift N q))
    (castColumn (lift N r)) (by simpa [castColumn, lift] using hp)
    (by simpa [castColumn, lift] using hp) (by simpa [castColumn, lift] using hp)
  rw [det_cast, det_lift, Int.cast_mul, abs_mul, abs_of_pos hp] at h
  simp only [Homogeneous.project, castColumn, lift, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] at h
  calc
    _ = (N : ℝ) * |(orientedDet p q r : ℝ)| / (2 * (N : ℝ) * N * N) := h
    _ = _ := by field_simp

theorem scale_set {N τ : ℤ} (hN : 0 < N) (S : Finset GridPoint)
    (hbox : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 ≤ N ∧ 0 ≤ p.2 ∧ p.2 ≤ N)
    (hdet : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
      τ ≤ |orientedDet p q r|) :
    ∃ P : Finset Point, P.card = S.card ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P ((τ : ℝ) / (2 * (N : ℝ) ^ 2)) := by
  classical
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨S.image (scale N), Finset.card_image_of_injective _ (scale_injective hN.ne'), ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h0, h1, h2, h3⟩ := hbox p hpS
    exact ⟨div_nonneg (by exact_mod_cast h0) hp.le, (div_le_one hp).2 (by exact_mod_cast h1),
      div_nonneg (by exact_mod_cast h2) hp.le, (div_le_one hp).2 (by exact_mod_cast h3)⟩
  · intro x hx y hy z hz hxy hxz hyz
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r, hrS, rfl⟩ := Finset.mem_image.mp hz
    have hh := hdet p hpS q hqS r hrS (fun e => hxy (congrArg _ e))
      (fun e => hxz (congrArg _ e)) (fun e => hyz (congrArg _ e))
    rw [scale_area hN]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Int.cast_abs]
    exact_mod_cast hh

end

end Heilbronn.Grid

#print axioms Heilbronn.Grid.project_area_lower
#print axioms Heilbronn.Grid.scale_set


