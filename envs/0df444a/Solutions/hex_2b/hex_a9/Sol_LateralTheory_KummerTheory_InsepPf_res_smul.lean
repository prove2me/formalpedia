-- Prove2me | solution 1 for LateralTheory.KummerTheory.InsepPf.res_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:22:17.72213+00:00
-- url     : https://prove2.me/submissions/7815b1b8-f5cd-4805-ac30-f22b6bcf953f

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_51.hex_d5.Def_Development_EtaleCohomology_KummerTheory_InsepPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.InsepPf
namespace LateralTheory.KummerTheory.InsepPf
theorem _root_.solution {R : Type} [CommRing R] (F : Shv R) {V U : Scheme.{0}} (g : V ⟶ U) (c : ULift.{1} R) (x : Sec F U) :
    Sec.res g (c • x) = c • Sec.res g x := map_smul (F.obj.map g.op).hom c x
end LateralTheory.KummerTheory.InsepPf
