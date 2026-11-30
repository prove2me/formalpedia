-- Prove2me | solution 1 for LateralTheory.KummerTheory.DeltaPf.conn_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:34:06.34967+00:00
-- url     : https://prove2.me/submissions/acd57830-d621-4752-8475-32a55ec7cf3d

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_91.hex_18.Def_Development_EtaleCohomology_KummerTheory_DeltaPf
import Theorems.hex_47.hex_49.Thm_LateralTheory_KummerTheory_DeltaPf_res_neg
import Theorems.hex_08.hex_d6.Thm_LateralTheory_KummerTheory_DeltaPf_smap_neg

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
theorem _root_.solution (hD : Dict) {w x} (h1 : Conn F a f g n w x) : Conn F a f g n (-w) (-x) := by
  obtain ⟨s, z, hs, hz, e1, e2⟩ := h1
  refine ⟨-s, -z, ?_, ((hD R _ X (n + 1)).2.2.2.1 _ _ _ _ hz hz).2, ?_, ?_⟩
  · rw [res_neg]; exact ((hD R _ W n).2.2.2.1 _ _ _ _ hs hs).2
  · rw [res_neg, smap_neg, e1]
  · rw [res_neg, e2, neg_zero]
end LateralTheory.KummerTheory.DeltaPf
