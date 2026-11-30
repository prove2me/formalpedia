-- Prove2me | solution 2 for ColomboGeneralK2.Odd.matrixMinor_pos_zero
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:33:14.166131+00:00
-- url     : https://prove2.me/submissions/4ef00917-6030-4dad-be0c-b3a480c8d137

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem solution {r c : Nat} (A : Matrix (Fin r) (Fin c) ℝ)
    (rows : Fin 0 ↪o Fin r) (cols : Fin 0 ↪o Fin c) :
    0 < matrixMinor A rows cols := by
  first
  | (intros; simp_all; done)
  | (intros; omega)
  | (intros; positivity)
  | (intros; linarith)
  | (intros; field_simp; ring)
  | (intros; norm_num; done)
  | (intros; simp; ring)
  | rfl
  | decide
  | (intros; ring)
