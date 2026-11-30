-- Prove2me | solution 1 for Eden.singularValueFunction_evolution_add_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:54:01.002807+00:00
-- url     : https://prove2.me/submissions/70e54035-001a-46cf-802d-f76fb566337f

import Definitions.hex_22.hex_18.Def_Eden_ExteriorSingularValues
import Definitions.hex_62.hex_d6.Def_Eden_Uniqueness
import Definitions.hex_ea.hex_b4.Def_Eden_ExteriorCocycle
import Theorems.hex_3f.hex_fd.Thm_Eden_singularValueFunction_integer_comp_le
import Theorems.hex_ef.hex_29.Thm_Eden_fderiv_evolution_add

set_option autoImplicit true
noncomputable section
open Eden
namespace Eden
theorem _root_.solution {k : ℕ} (hk : k ≤ 5) (c : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (p : PhaseSpace) :
    singularValueFunction (fderiv ℝ (evolution c (s + t)) p).toLinearMap k ≤
      singularValueFunction (fderiv ℝ (evolution c t) (evolution c s p)).toLinearMap k *
        singularValueFunction (fderiv ℝ (evolution c s) p).toLinearMap k := by
  rw [fderiv_evolution_add c hs ht p]
  exact singularValueFunction_integer_comp_le hk _ _
end Eden
