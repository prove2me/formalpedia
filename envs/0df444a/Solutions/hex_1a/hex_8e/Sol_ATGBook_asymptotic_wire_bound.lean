-- Prove2me | solution 1 for ATGBook.asymptotic_wire_bound
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T01:39:03.701615+00:00
-- url     : https://prove2.me/submissions/ed96e012-dc3b-4736-b3d3-f4580bab006a

import Mathlib
import Definitions.hex_2a.hex_48.Def_ATGBook_Setup

set_option autoImplicit false
open ATGBook
open Filter Topology

private noncomputable def model : Setup where
  Tensor := ℝ
  w := id
  P := id
  diamS := 0
  DeltaS := 0
  entryCount := fun _ => 1
  norm := abs
  pow := fun y n => n * y
  twoError := fun _ _ _ _ _ _ _ => True
  wireLength := id

theorem solution : ¬ (∀ (S : Setup) (Y : S.Tensor)
    (Z G L : ℕ → S.Tensor) (b q : ℕ → ℕ) (ε : ℕ → ℝ) (c : ℕ → ℝ)
    (_hdecomp : ∀ n, S.twoError (S.pow Y n) (Z n) (G n) (L n) (b n) (q n) (ε n))
    (_hε : Tendsto ε atTop (𝓝 0))
    (_hbq : Tendsto (fun n => (b n : ℝ) / (q n : ℝ)) atTop (𝓝 0))
    (_hw : ∀ n, S.w (S.pow Y n) = (n : ℝ) * S.w Y)
    (_hc : ∀ n, c n = S.wireLength (Z n))
    (_hoverhead : Filter.limsup (fun n => (S.P (Z n) - c n) / (n : ℝ)) atTop ≤ 0)
    (_hbound : ∀ n, let α := log2 (1 + 3 * ε n); let β := (b n : ℝ) / ((b n : ℝ) + (q n : ℝ));
      α + β < 1 → (1 - α - β) * S.w (S.pow Y n) - S.P (Z n) ≤
        (α + β) * S.diamS * log2 (S.entryCount (S.pow Y n) : ℝ) + S.DeltaS * log2 3)
    (_hgrow : ∃ M : ℝ, ∀ n, log2 (S.entryCount (S.pow Y n) : ℝ) / (n : ℝ) ≤ M),
    Filter.liminf (fun n => c n / (n : ℝ)) atTop ≥ S.w Y) := by
  intro claim
  have h := claim model (1 : ℝ) (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ))
    (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => trivial)
    tendsto_const_nhds (by simp)
    (fun _ => rfl) (fun _ => rfl) (by simp [model]) (by intro n; simp [log2])
    ⟨0, by intro n; simp [model, log2]⟩
  simp [model] at h
  exact (not_le_of_gt (by norm_num : (0 : ℝ) < 1)) h
