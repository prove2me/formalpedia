-- Prove2me | solution 1 for UpperTheory.V.ZK.conj_toInh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:08:01.117929+00:00
-- url     : https://prove2.me/submissions/1215ede2-e720-4d18-9464-9dcc1a65b8a1

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
import Theorems.hex_b9.hex_19.Thm_UpperTheory_V_ZK_cone_single
import Theorems.hex_02.hex_02.Thm_UpperTheory_V_ZK_hmap_single
import Theorems.hex_a5.hex_28.Thm_UpperTheory_V_ZK_ch_ext
import Theorems.hex_98.hex_89.Thm_UpperTheory_V_ZK_toInh_single
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.ZK.cone_single
attribute [local simp] UpperTheory.V.ZK.hmap_single
attribute [local simp] UpperTheory.V.ZK.toInh_single

set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.ZK
variable (A : Type) [CommRing A] {G : Type}
variable [Group G]
namespace UpperTheory.V.ZK
theorem _root_.solution (k : G) (n : ℕ) (y : Ch A G (n + 1)) :
    cm A (MulAut.conj k⁻¹).toMonoidHom n (toInh A G n y) = toInh A G n (hmap A (· * k) (n + 1) y) := by
  refine ch_ext A (f := (cm A (MulAut.conj k⁻¹).toMonoidHom n).comp (toInh A G n))
    (g := (toInh A G n).comp (hmap A (· * k) (n + 1))) (fun x => ?_) y
  simp [cm, mul_assoc]
end UpperTheory.V.ZK
