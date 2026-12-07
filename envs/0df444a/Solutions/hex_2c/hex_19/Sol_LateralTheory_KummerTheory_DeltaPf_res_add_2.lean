-- Prove2me | solution 2 for LateralTheory.KummerTheory.DeltaPf.res_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:32:11.254792+00:00
-- url     : https://prove2.me/submissions/3d66eee4-7ac0-4e6a-acaa-1115e089d2a9

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_91.hex_18.Def_Development_EtaleCohomology_KummerTheory_DeltaPf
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
theorem solution {F : Shv R} {V U : Scheme.{0}} (a : V ⟶ U) (x y : Sec F U) :
    Sec.res a (x + y) = Sec.res a x + Sec.res a y := by 
  first | rfl | exact map_add _ _ _ | (ext; rfl) | (ext _ _; rfl)
