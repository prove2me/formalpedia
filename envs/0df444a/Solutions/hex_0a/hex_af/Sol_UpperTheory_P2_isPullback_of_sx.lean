-- Prove2me | solution 1 for UpperTheory.P2.isPullback_of_sx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:45:27.477441+00:00
-- url     : https://prove2.me/submissions/ef5afe41-5279-4bd4-b1e2-ac1d35a97e18

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2
namespace UpperTheory.P2
theorem _root_.solution {P A B C : Spc} {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C} (w : a ≫ f = b ≫ g)
    (hinj : ∀ (p : ℕ) (T : Scheme.{0}) (x y : Sx P p T), x.map a = y.map a → x.map b = y.map b → x = y)
    (hex : ∀ (p : ℕ) (T : Scheme.{0}) (s : Sx A p T) (t : Sx B p T), s.map f = t.map g →
      ∃ x : Sx P p T, x.map a = s ∧ x.map b = t) : IsPullback a b f g := by
  refine IsPullback.of_forall_isPullback_app fun n => IsPullback.of_forall_isPullback_app fun T => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact NatTrans.congr_app (NatTrans.congr_app w n) T
  · rintro x y ⟨h1, h2⟩
    exact hinj n.unop.len T.unop x y h1 h2
  · intro s t h
    exact hex n.unop.len T.unop s t h
end UpperTheory.P2
