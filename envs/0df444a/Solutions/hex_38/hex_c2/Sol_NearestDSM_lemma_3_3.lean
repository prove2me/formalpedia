-- Prove2me | solution 1 for NearestDSM.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-13T02:13:48.049131+00:00
-- url     : https://prove2.me/submissions/5e95ff97-ade1-432f-a4f9-277811b1cd51

import Mathlib
import Definitions.hex_e0.hex_b9.Def_NearestDSM_equivClass
import Definitions.hex_f3.hex_8e.Def_NearestDSM_solSet
import Theorems.hex_26.hex_84.Thm_NearestDSM_theorem_1_1

open NearestDSM

theorem solution {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ∃ yt : Dual n, solSet Xh = equivClass Xh yt := by
  obtain ⟨⟨Xstar, hXstar_opt, hXstar_uniq⟩, hiff⟩ := NearestDSM.theorem_1_1 Xh
  obtain ⟨yt, hXstar_eq, hyt_zero⟩ := (hiff Xstar).mp hXstar_opt
  refine ⟨yt, Set.ext fun y => ?_⟩
  constructor
  · intro hy
    change Fres Xh y = 0 at hy
    have hX_opt :
        Xmat Xh y ∈ doublyStochastic ℝ (Fin (n + 1)) ∧
          ∀ Z ∈ doublyStochastic ℝ (Fin (n + 1)),
            ∑ a, ∑ b, (Xmat Xh y a b - Xh a b) ^ 2 ≤ ∑ a, ∑ b, (Z a b - Xh a b) ^ 2 :=
      (hiff (Xmat Xh y)).mpr ⟨y, rfl, hy⟩
    have hX_eq : Xmat Xh y = Xstar := hXstar_uniq (Xmat Xh y) hX_opt
    change Xmat Xh y = Xmat Xh yt
    exact hX_eq.trans hXstar_eq
  · intro hy
    change Xmat Xh y = Xmat Xh yt at hy
    change Fres Xh y = 0
    have hF_eq : Fres Xh y = Fres Xh yt := by
      simp only [Fres, hy]
    exact hF_eq.trans hyt_zero
