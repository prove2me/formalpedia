-- Prove2me | solution 1 for PositivityTheory.HtPt.Twpdiv.Ord.ev_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:43:37.264809+00:00
-- url     : https://prove2.me/submissions/faf367a7-7f56-48cd-9a02-049a1878d8d2

import Mathlib
import Definitions.hex_5e.hex_1f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PairingExtends
import Definitions.hex_0a.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpdivHopf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpdiv
open TensorProduct GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.PDiv Coalgebra Bialgebra WithConv
variable {R : Type} [CommRing R] {T : Type} [CommGroup T] {A : Subalgebra R (T → R)}
open PositivityTheory.HtPt.Twpdiv.Ord
variable (h : IsHopfOrder A)
variable [Finite T]
namespace PositivityTheory.HtPt.Twpdiv.Ord
theorem _root_.solution {T' : Type} [CommGroup T'] [Finite T'] {A' : Subalgebra R (T' → R)} (h' : IsHopfOrder A')
    (ι : T →* T') (H : ∀ f ∈ A', (fun t => f (ι t)) ∈ A) (t : T) (f : Ord h') :
    ev h t (comap h h' ι H f) = ev h' (ι t) f :=
  DFunLike.congr_fun (ev_liftTo (ev h) (sep h) (fun t => ev h' (ι t)) (fun f =>
    ⟨(equiv h).symm ⟨_, H _ (equiv h' f).2⟩, fun _ => rfl⟩) t) f
end PositivityTheory.HtPt.Twpdiv.Ord
