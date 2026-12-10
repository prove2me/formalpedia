-- Prove2me | solution 1 for Lee2026.lemma31
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:29:15.826091+00:00
-- url     : https://prove2.me/submissions/4627294b-360f-4e17-a7b2-4559f4058d23

import Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
import Mathlib
open Lee2026

open RealInnerProductSpace

theorem solution {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : Set F} (hK : Convex ℝ K) {w u p : F}
    (hu : u ∈ K) (hp : IsNearest K w p) : ‖p - u‖ ^ 2 ≤ ‖w - u‖ ^ 2 - ‖w - p‖ ^ 2 := by
  have hne : Nonempty K := ⟨⟨p, hp.1⟩⟩
  have hinf : ‖w - p‖ = ⨅ q : K, ‖w - q‖ := by
    apply le_antisymm
    · exact le_ciInf (fun q => hp.2 q q.2)
    · have hb : BddBelow (Set.range fun q : K => ‖w - (q : F)‖) := ⟨0, by rintro _ ⟨q, rfl⟩; exact norm_nonneg _⟩
      exact ciInf_le hb (⟨p, hp.1⟩ : K)
  have hvi := (norm_eq_iInf_iff_real_inner_le_zero hK hp.1).1 hinf u hu
  have e : w - u = (w - p) - (u - p) := by abel
  rw [norm_sub_rev p u, e, norm_sub_sq_real (w - p) (u - p)]
  nlinarith [hvi]


