-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.PrimLocKumPf.kpol_natDegree
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:22:42.463484+00:00
-- url     : https://prove2.me/submissions/248ffcc6-4286-4091-ada8-52bbb15398ea

import Definitions.hex_f6.hex_79.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib
import Definitions.hex_9b.hex_bf.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.PrimLocKumPf
theorem solution {A : Type} [CommRing A] [Nontrivial A] (q : ℕ) [NeZero q] (u : A) :
    (kpol q u).natDegree = q := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
