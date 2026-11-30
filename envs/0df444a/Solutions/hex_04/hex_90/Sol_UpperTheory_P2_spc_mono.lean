-- Prove2me | solution 1 for UpperTheory.P2.spc_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:46:58.250788+00:00
-- url     : https://prove2.me/submissions/4b34e663-7d2f-4203-8505-4cd174d6c194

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
theorem _root_.solution {A B : Spc} (f : A ⟶ B)
    (h : ∀ (p : ℕ) (T : Scheme.{0}) (x y : Sx A p T), x.map f = y.map f → x = y) : Mono f := by
  have : ∀ n, Mono (f.app n) := fun n => by
    have : ∀ T, Mono ((f.app n).app T) := fun T => by
      rw [mono_iff_injective]
      intro x y e
      exact h n.unop.len T.unop x y e
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _
end UpperTheory.P2
