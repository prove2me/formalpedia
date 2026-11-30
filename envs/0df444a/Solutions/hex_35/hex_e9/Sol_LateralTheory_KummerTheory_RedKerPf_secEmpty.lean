-- Prove2me | solution 1 for LateralTheory.KummerTheory.RedKerPf.secEmpty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:40:10.300173+00:00
-- url     : https://prove2.me/submissions/1fd82e04-c876-4b02-8609-0f7bfbf89b96

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_ab.hex_f3.Def_Development_EtaleCohomology_KummerTheory_RedKerPf
import Theorems.hex_88.hex_00.Thm_LateralTheory_KummerTheory_RedKerPf_sepLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.RedKerPf
open LateralTheory.KummerTheory.BockCut
namespace LateralTheory.KummerTheory.RedKerPf
theorem _root_.solution {R : Type} [CommRing R] {F : Shv R} {V : Scheme.{0}} [IsEmpty V]
    (hL : LateralTheory.EtaleFoundations.EtaleLocalPropertyBasicClosure) (y : Sec F V) : y = 0 :=
  sepLoc y 0 (hL.2.2.2.2.2.2 V _)
end LateralTheory.KummerTheory.RedKerPf
