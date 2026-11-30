-- Prove2me | solution 1 for LateralTheory.KummerTheory.DegreeZeroClassRestriction.res_neg_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:30:21.355401+00:00
-- url     : https://prove2.me/submissions/2a24577b-0209-4bca-bef5-2b0e89535fbd

import Definitions.hex_7e.hex_bd.Def_Development_EtaleCohomology_KummerTheory_EtaleKummerDegreeZeroCohomologyOfTwistSectionCla
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_a1.hex_46.Def_Development_EtaleCohomology_KummerTheory_ResNegZero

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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.DegreeZeroClassRestriction
namespace LateralTheory.KummerTheory.DegreeZeroClassRestriction
theorem _root_.solution (R : Type) [CommRing R] (F : Shv R) (s : ℤ) (hs : s < 0) : IsZero ((res R F).X s) := by
  apply HomologicalComplex.isZero_extend_X
  intro i hi
  have h' : ((i : ℕ) : ℤ) = s := hi
  omega
end LateralTheory.KummerTheory.DegreeZeroClassRestriction
