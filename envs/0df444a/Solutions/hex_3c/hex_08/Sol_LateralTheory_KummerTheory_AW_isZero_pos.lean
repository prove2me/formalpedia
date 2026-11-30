-- Prove2me | solution 1 for LateralTheory.KummerTheory.AW.isZero_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:16:21.976479+00:00
-- url     : https://prove2.me/submissions/2c989458-8ad3-48d2-99c5-28073ae6df77

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv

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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AW
variable {R : Type} [CommRing R]
variable {E : Spc} {I : Cx R} {n : ℤ}
namespace LateralTheory.KummerTheory.AW
theorem _root_.solution (E : Spc) (i : ℤ) (hi : 0 < i) : IsZero (((chains R).obj E).X i) :=
  HomologicalComplex.isZero_extend_X _ _ _ (fun j hj => by
    change -(j : ℤ) = i at hj
    omega)
end LateralTheory.KummerTheory.AW
