-- Prove2me | Definitions.hex_f8.hex_57.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_DerivSub
-- name    : Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_DerivSub
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T07:10:35.63756+00:00
-- url     : https://prove2.me/theorems/f8578134-0c58-515c-a2ca-79ffcb29c524
-- title:
--   Deriv Sub
-- statement:
--   Definitions and structural lemmas for Deriv Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/SegmentDerivatives/DerivSub.lean

import Definitions.hex_5d.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_DerivJac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
namespace GlobalTheory.BZSeg
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def DerivSub : Prop :=
  ∀ (ψ : AddChar k Circle) (n j : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin (n + 1 + j + 1)) k) V), IsSmooth π → HasFiniteLength π →
    Nontrivial (TwJacquet (GlobalTheory.BZMir.iterPhi k ψ j (GlobalTheory.BZMir.resM k π)).ρ (GlobalTheory.BZMir.MirUin k (n + 1)) 1) →
    ∃ (S : IrrRep (GL (Fin (n + 1)) k)) (f : S.ρ.IntertwiningMap (GlobalTheory.BZMir.deriv k ψ j π)), Function.Injective f
end GlobalTheory.BZSeg
end


