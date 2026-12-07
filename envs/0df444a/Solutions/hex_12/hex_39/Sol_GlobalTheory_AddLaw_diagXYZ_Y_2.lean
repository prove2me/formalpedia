-- Prove2me | solution 2 for GlobalTheory.AddLaw.diagXYZ_Y
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:33.950792+00:00
-- url     : https://prove2.me/submissions/723f6e2a-ab61-4119-b6c0-447fc1321028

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
theorem solution (P Q : Fin 3 → R) : diagXYZ W P Q 1 = diagY W P Q := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
