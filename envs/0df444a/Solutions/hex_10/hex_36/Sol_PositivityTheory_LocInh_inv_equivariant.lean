-- Prove2me | solution 1 for PositivityTheory.LocInh.inv_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:53:18.380138+00:00
-- url     : https://prove2.me/submissions/726b3c20-7234-404b-97ff-ca5f2ffb43d5

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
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
namespace PositivityTheory.LocInh
theorem _root_.solution {A B E : Type} [CommRing A] [CommRing B] [Field E] {F : B →+* E}
    {f : A →+* B} {g : A →+* E} (h : Fac F f g) {a t : A} (hf : IsFrac f a t) {s : B →+* B}
    {s₀ : A →+* A} (hs : s.comp f = f.comp s₀) (τ : E ≃+* E) (hτ : ∀ x, g (s₀ x) = τ (g x))
    (b : B) : F (s b) = τ (F b) := by
  have e : F.comp s = (τ : E →+* E).comp F := by
    refine hf.hom_ext fun x => ?_
    have h1 : s (f x) = f (s₀ x) := RingHom.congr_fun hs x
    rw [RingHom.comp_apply, RingHom.comp_apply, h1, h, h, hτ, RingHom.coe_coe]
  exact RingHom.congr_fun e b
end PositivityTheory.LocInh
