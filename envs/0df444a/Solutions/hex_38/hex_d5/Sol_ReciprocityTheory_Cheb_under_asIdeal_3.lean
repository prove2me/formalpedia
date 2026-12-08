-- Prove2me | solution 3 for ReciprocityTheory.Cheb.under_asIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:23:05.097151+00:00
-- url     : https://prove2.me/submissions/555676d2-a55b-4f3c-89d4-7672134aca6c

import Definitions.hex_ad.hex_26.Def_ReciprocityTheory_Chebotarev_NZIdeal
import Definitions.hex_e7.hex_44.Def_ReciprocityTheory_Chebotarev_SplitDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Filter Topology
open ReciprocityTheory ReciprocityTheory.Cheb
theorem solution {E E' : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] [Algebra E E']
    (P : Prm E') : (under (E := E) P).asIdeal = P.asIdeal.under (𝓞 E) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold asIdeal; try unfold P.asIdeal.under; first | rfl | ring | abel | norm_num | simp_all | grind)
