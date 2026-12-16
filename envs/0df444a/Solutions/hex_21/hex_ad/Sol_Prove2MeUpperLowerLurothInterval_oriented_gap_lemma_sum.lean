-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.oriented_gap_lemma_sum
-- status  : ACCEPTED   (disprove)
-- author  : @ichxorya
-- created : 2026-12-16T21:51:59.413146+00:00
-- url     : https://prove2.me/submissions/75c60d0f-acd7-4841-89af-f3e7da759858

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Definitions.hex_fb.hex_f2.Def_Prove2MeUpperLowerLurothInterval_GapPresentation
import Mathlib

namespace OGLSol

open Prove2MeUpperLowerLurothInterval

/-- The two-point set `{0,1}` with its single gap `(0,1)`, zero bridges, and thickness
parameters `ℓ = r = -1` (the bridge lower bounds `-1 * length ≤ 0` are vacuous). -/
noncomputable def P : GapPresentation ({0, 1} : Set ℝ) (-1) (-1) where
  lo := 0
  hi := 1
  hull_le := zero_le_one
  subset_hull := by
    rintro x (rfl | rfl) <;> simp
  lo_mem := by simp
  hi_mem := by simp
  gaps := fun _ => (0, 1)
  gap_lt := fun _ => zero_lt_one
  gap_disjoint := fun _ => by
    rw [Set.disjoint_left]
    rintro x ⟨h0, h1⟩ (rfl | rfl)
    · exact lt_irrefl _ h0
    · exact lt_irrefl _ h1
  gap_endpoints := fun _ => by simp
  cover_compl := by
    intro x ⟨h0, h1⟩ hx
    refine ⟨0, ?_, ?_⟩
    · rcases h0.lt_or_eq with h | h
      · exact h
      · exact absurd (Or.inl h.symm) hx
    · rcases h1.lt_or_eq with h | h
      · exact h
      · exact absurd (Or.inr h) hx
  lBridge := fun _ => 0
  rBridge := fun _ => 0
  lBridge_ge := fun _ => by norm_num
  rBridge_ge := fun _ => by norm_num
  lBridge_in_hull := fun _ => by norm_num
  rBridge_in_hull := fun _ => by norm_num
  lBridge_avoid_earlier := fun _ _ _ => by
    rw [Set.disjoint_left]
    rintro x ⟨h0, -⟩ ⟨-, h1⟩
    simp only at h0 h1
    linarith
  rBridge_avoid_earlier := fun _ _ _ => by
    rw [Set.disjoint_left]
    rintro x ⟨-, h1⟩ ⟨h0, -⟩
    simp only at h0 h1
    linarith

end OGLSol

theorem solution : ¬ (∀ (C D : Set ℝ) (ℓC rC ℓD rD t : ℝ) (hC_comp : IsCompact C) (hD_comp : IsCompact D)
    (hC : Prove2MeUpperLowerLurothInterval.GapPresentation C ℓC rC)
    (hD : Prove2MeUpperLowerLurothInterval.GapPresentation D ℓD rD)
    (h_inter : max hC.lo (t - hD.hi) ≤ min hC.hi (t - hD.lo))
    (h_no_contain_C : ∀ n, ¬ (hC.hi ≤ t - (hD.gaps n).1 ∧ t - (hD.gaps n).2 ≤ hC.lo))
    (h_no_contain_D : ∀ n, ¬ (t - hD.lo ≤ (hC.gaps n).2 ∧ (hC.gaps n).1 ≤ t - hD.hi))
    (hℓ : 1 ≤ ℓC * ℓD) (hr : 1 ≤ rC * rD), t ∈ Prove2MeUpperLowerLurothInterval.setSum C D) := by
  intro H
  have hcomp : IsCompact ({0, 1} : Set ℝ) := (Set.toFinite _).isCompact
  have h := H {0, 1} {0, 1} (-1) (-1) (-1) (-1) (1 / 2) hcomp hcomp OGLSol.P OGLSol.P
    (by simp [OGLSol.P]; norm_num)
    (fun _ => by simp [OGLSol.P]; norm_num)
    (fun _ => by simp [OGLSol.P]; norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num at hxy
