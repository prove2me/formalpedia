-- Prove2me | solution 2 for LateralTheory.E.LeafHalf1Pf.unimodularBlock_comp_val_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:03:46.502482+00:00
-- url     : https://prove2.me/submissions/e05358cb-f78b-4389-8628-eeeab126e14d

import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
import Definitions.hex_26.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafHalf1Pf
theorem solution {a b : ℕ} {A : Type} [CommRing A] {u v w : U1 a b A} (f : u ⟶ v) (g : v ⟶ w) : (f ≫ g).1 = g.1 * f.1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
