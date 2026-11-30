-- Prove2me | solution 1 for LateralTheory.KummerTheory.DeltaPf.conn_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:40:31.515812+00:00
-- url     : https://prove2.me/submissions/8840adce-53ea-4124-b6b0-c710c31b9910

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_91.hex_18.Def_Development_EtaleCohomology_KummerTheory_DeltaPf
import Theorems.hex_6b.hex_e0.Thm_LateralTheory_KummerTheory_DeltaPf_sec_res_map
import Theorems.hex_e1.hex_8b.Thm_LateralTheory_KummerTheory_DeltaPf_sec_map_comp
import Theorems.hex_5c.hex_9f.Thm_LateralTheory_KummerTheory_DeltaPf_res_sub
import Theorems.hex_95.hex_ef.Thm_LateralTheory_KummerTheory_DeltaPf_res_zero
import Theorems.hex_fb.hex_f8.Thm_LateralTheory_KummerTheory_DeltaPf_smap_sub
import Theorems.hex_cc.hex_e8.Thm_LateralTheory_KummerTheory_DeltaPf_smap_zero
import Theorems.hex_8d.hex_70.Thm_LateralTheory_KummerTheory_DeltaPf_dd
import Theorems.hex_50.hex_8b.Thm_LateralTheory_KummerTheory_DeltaPf_mono_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.DeltaPf
open LateralTheory.KummerTheory LateralTheory.KummerTheory.ContCut
variable {R : Type} [CommRing R]
variable {F : Shv R} {W U V X : Scheme.{0}} {a : W ⟶ U} {b : W ⟶ V} {f : U ⟶ X} {g : V ⟶ X} {n : ℤ}
namespace LateralTheory.KummerTheory.DeltaPf
theorem _root_.solution (hD : Dict) (hG : Glue) (hF : Flasque) (h : IsMV a b f g) {x}
    (hx : Conn F a f g n 0 x) : x = 0 := by
  haveI := mono_a h
  obtain ⟨s, z, hs, hz, e1, e2⟩ := hx
  obtain ⟨c, hc⟩ := ((hD R (res R F) W n).2.2.1 0 _ hs).2.mp rfl
  obtain ⟨s', rfl⟩ := hF R ((res R F).X (n - 1)) a c
  beta_reduce at hc
  obtain ⟨-, hglue⟩ := hG R ((res R F).X n) a b f g h
  obtain ⟨t, ht1, ht2⟩ := hglue (s - Sec.map ((res R F).d (n - 1) n) s') 0
    (by rw [res_sub, sec_res_map, hc, sub_self, res_zero])
  have hzt : Sec.map ((res R F).d n (n + 1)) t = z := by
    refine sub_eq_zero.1 ((hG R ((res R F).X (n + 1)) a b f g h).1 _ ?_ ?_)
    · rw [res_sub, sec_res_map, ht1, e1, smap_sub, dd, sub_zero, sub_self]
    · rw [res_sub, sec_res_map, ht2, e2, smap_zero, sub_self]
  refine ((hD R (res R F) X (n + 1)).2.2.1 x z hz).2.mpr
    ⟨Sec.map ((res R F).XIsoOfEq (by ring : n = n + 1 - 1)).hom t, ?_⟩
  rw [← sec_map_comp, HomologicalComplex.XIsoOfEq_hom_comp_d, hzt]
end LateralTheory.KummerTheory.DeltaPf
