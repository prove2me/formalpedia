-- Prove2me | solution 2 for GlobalTheory.AddLaw.diagXYZ_X
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:33.965079+00:00
-- url     : https://prove2.me/submissions/82f41447-196b-4173-883e-ded6e55e7254

import Mathlib
import Definitions.hex_ff.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_DiagZEqNegAddY
import Definitions.hex_cf.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_SubMulOriginD
import Definitions.hex_76.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddXYZOrChordXYZOrOriginXYZNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WeierstrassCurve WeierstrassCurve.Projective
open GlobalTheory GlobalTheory.AddLaw
variable {R S : Type*} [CommRing R] [CommRing S]
variable {W : Projective R}
theorem solution (P Q : Fin 3 → R) : diagXYZ W P Q 0 = diagX W P Q := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
