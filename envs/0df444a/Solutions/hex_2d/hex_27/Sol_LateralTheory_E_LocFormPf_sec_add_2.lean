-- Prove2me | solution 2 for LateralTheory.E.LocFormPf.sec_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:52:31.807485+00:00
-- url     : https://prove2.me/submissions/3c6c954f-39af-4436-9e0d-cc12c5a99b5e

import Definitions.hex_1c.hex_97.Def_Development_EtaleCohomology_EtaleSheaves_LCSurjPf
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Definitions.hex_0d.hex_19.Def_Development_EtaleCohomology_EtaleSheaves_LocFormPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.LocFormPf
theorem solution (q : ℕ) (i : ℤ) (V : Scheme.{0}) (x y : (twF q i).obj Γ(V, ⊤)) :
    ofRings.sec (twF q i) V (x + y) = ofRings.sec (twF q i) V x + ofRings.sec (twF q i) V y := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
