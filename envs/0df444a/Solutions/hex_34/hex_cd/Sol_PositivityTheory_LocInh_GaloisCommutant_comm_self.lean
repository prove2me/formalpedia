-- Prove2me | solution 1 for PositivityTheory.LocInh.GaloisCommutant.comm_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:53:14.800484+00:00
-- url     : https://prove2.me/submissions/5b262461-b078-46a5-911e-f5633739ab62

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Theorems.hex_03.hex_ce.Thm_Formalism_Per6_Loc2_hom_ext
import Theorems.hex_01.hex_fe.Thm_PositivityTheory_LocInh_IsFrac_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open PositivityTheory.LocInh.GaloisCommutant
variable {A B E : Type} [CommRing A] [CommRing B] [CommRing E] {a t : A} {f : A →+* B}
namespace PositivityTheory.LocInh.GaloisCommutant
theorem _root_.solution (hf : IsFrac f a t) (u s : B →+* B)
    (e : ∀ x, u (s (f x)) = s (u (f x))) (b : B) : u (s b) = s (u b) :=
  RingHom.congr_fun (hf.hom_ext (g := u.comp s) (h := s.comp u) e) b
end PositivityTheory.LocInh.GaloisCommutant
