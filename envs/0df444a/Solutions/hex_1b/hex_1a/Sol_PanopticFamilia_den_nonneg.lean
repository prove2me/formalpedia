-- Prove2me | solution 1 for PanopticFamilia.den_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:11:33.432165+00:00
-- url     : https://prove2.me/submissions/5608dfc5-bdcf-439a-a6be-bac65b851e5b

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_3e.hex_d8.Def_PanopticFamilia

set_option autoImplicit true
open PanopticFamilia
namespace PanopticFamilia
theorem _root_.solution {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n fp fn : ℕ) :
    0 ≤ den a b n fp fn := by
  unfold den; positivity
end PanopticFamilia
