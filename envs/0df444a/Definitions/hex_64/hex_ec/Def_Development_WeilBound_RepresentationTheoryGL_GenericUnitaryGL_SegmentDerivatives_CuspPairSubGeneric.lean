-- Prove2me | Definitions.hex_64.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_CuspPairSubGeneric
-- name    : Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_CuspPairSubGeneric
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T06:48:48.980482+00:00
-- url     : https://prove2.me/theorems/64ecdddf-1b35-5fce-9e3a-40de88292412
-- title:
--   Cusp Pair Sub Generic
-- statement:
--   Definitions and structural lemmas for Cusp Pair Sub Generic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/SegmentDerivatives/CuspPairSubGeneric.lean

import Definitions.hex_68.hex_a8.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_CuspStdSubGeneric
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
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
def NuPair : Prop :=
  ∀ (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (ω : Representation ℂ (GL (Fin N) k) V), IsSmooth ω →
    ω.IsIrreducible → ¬ IsGeneric ω → ∃ (α β β' : IrrGL k) (hd : ∑ a, (![α, β] a).1 = N)
      (hd' : ∑ a, (![β', α.nu 1] a).1 = N), 0 < α.1 ∧ 0 < β.1 ∧ β'.1 = β.1 ∧ 1 ≤ Zc.jm ![α, β] hd ω ∧
        1 ≤ Zc.jm ![β', α.nu 1] hd' ω
def CuspPairSubGeneric : Prop :=
  ∀ (x y : IrrGL k) (N : ℕ) (hd : ∑ a, (![x, y] a).1 = N), x.IsCusp → y.IsCusp → y ≠ x.nu 1 →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GL (Fin N) k) W)
      (f : σ.IntertwiningMap (prodIrr ![x, y] hd)), Function.Injective f → Nontrivial W → IsGeneric σ
end GlobalTheory.BZSeg
end


