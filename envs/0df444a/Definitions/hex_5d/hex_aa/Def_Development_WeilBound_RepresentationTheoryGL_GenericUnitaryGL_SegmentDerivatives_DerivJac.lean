-- Prove2me | Definitions.hex_5d.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_DerivJac
-- name    : Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_DerivJac
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T06:59:04.677135+00:00
-- url     : https://prove2.me/theorems/5daab1ec-04c5-5d19-a7da-9b2cc865251c
-- title:
--   Deriv Jac
-- statement:
--   Definitions and structural lemmas for Deriv Jac, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/SegmentDerivatives/DerivJac.lean

import Definitions.hex_64.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_CuspPairSubGeneric
import Definitions.hex_48.hex_f7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_GKLocal
import Definitions.hex_16.hex_e6.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_ColMatMulGlEmbMat
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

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
def DerivJac : Prop :=
  ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (n j : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin (n + 1 + j + 1)) k) V), IsSmooth π → HasFiniteLength π →
    ∀ S : IrrRep (GL (Fin (n + 1)) k), IsSubquotient S.ρ (GlobalTheory.BZMir.deriv k ψ j π) →
      ∃ (β : IrrGL k) (hd : ∑ a, (![(IrrGL.of S.ρ S.smooth S.irr).nu (-(((j : ℂ) + 1) / 2)), β] a).1 = n + 1 + j + 1),
        β.1 = j + 1 ∧ 1 ≤ Zc.jm ![(IrrGL.of S.ρ S.smooth S.irr).nu (-(((j : ℂ) + 1) / 2)), β] hd π
def JmTheta : Prop :=
  ∀ (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π →
    HasFiniteLength π → ∀ (a b : IrrGL k) (hd : ∑ i, (![a, b] i).1 = N)
      (hd' : ∑ i, (![Zc.dualCl b, Zc.dualCl a] i).1 = N),
      Zc.jm ![a, b] hd (π.comp (Zc.Cos.thetaW k N)) = Zc.jm ![Zc.dualCl b, Zc.dualCl a] hd' π
end GlobalTheory.BZSeg
end


