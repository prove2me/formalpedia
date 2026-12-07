-- Prove2me | solution 2 for LateralTheory.E.LeafActSheafPf.res_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:03:50.0237+00:00
-- url     : https://prove2.me/submissions/1911e2db-8e1b-40e7-b0cf-4f0d2d5c5152

import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug
import Definitions.hex_5c.hex_92.Def_Development_EtaleCohomology_EtaleSheaves_LeafActSheafPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafActSheafPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafUnitActPfAug LateralTheory.E.LeafUnitPairPf LateralTheory.E.LeafUnitActPf
variable {R : Type} [CommRing R]
theorem solution (F : Shv R) {V U : Scheme.{0}} (g : V ⟶ U) (y z : Sec F U) :
    Sec.res g (y + z) = Sec.res g y + Sec.res g z := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
