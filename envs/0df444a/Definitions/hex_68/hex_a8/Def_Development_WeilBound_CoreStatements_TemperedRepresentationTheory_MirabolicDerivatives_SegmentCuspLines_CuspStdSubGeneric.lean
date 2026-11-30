-- Prove2me | Definitions.hex_68.hex_a8.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_CuspStdSubGeneric
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_CuspStdSubGeneric
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T06:38:07.570271+00:00
-- url     : https://prove2.me/theorems/68a8875d-4f58-5d32-883d-8addf158d2ff
-- title:
--   Cusp Std Sub Generic
-- statement:
--   Definitions and structural lemmas for Cusp Std Sub Generic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/SegmentCuspLines/CuspStdSubGeneric.lean

import Mathlib
import Definitions.hex_be.hex_1c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_CuspLinesIrr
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
def StdSubGeneric : Prop :=
  ∀ (h N : ℕ) (Δ : Fin h → Segment k) (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N), (∀ i, IsLSeg (Δ i) (x i).rep) →
    (∀ i j, i < j → ¬ (Δ i).Precedes (Δ j)) → ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ (GL (Fin N) k) W) (f : σ.IntertwiningMap (prodIrr x hd)), Function.Injective f → Nontrivial W →
    IsGeneric σ
def StdQuotGeneric : Prop :=
  ∀ (h N : ℕ) (Δ : Fin h → Segment k) (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N), (∀ i, IsLSeg (Δ i) (x i).rep) →
    (∀ i j, i < j → ¬ (Δ j).Precedes (Δ i)) → ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GL (Fin N) k) W) (f : (prodIrr x hd).IntertwiningMap τ), Function.Surjective f → Nontrivial W →
    IsGeneric τ
def CuspStdSubGeneric : Prop :=
  ∀ (r N : ℕ) (x : Fin r → IrrGL k) (hd : ∑ a, (x a).1 = N), (∀ i, (x i).IsCusp) → (∀ i j, i < j → x j ≠ (x i).nu 1) →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GL (Fin N) k) W)
      (f : σ.IntertwiningMap (prodIrr x hd)), Function.Injective f → Nontrivial W → IsGeneric σ
def WhitRankStd : Prop :=
  ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (h N : ℕ) (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N),
    Module.rank ℂ (TwJacquet (prodIrr x hd) (unipB k (Fin N)) (whitChar ψ N)) ≤ 1
def TwoSegReducible : Prop :=
  ∀ (Δ Δ' : Segment k) (x y : IrrGL k) (N : ℕ) (hd : ∑ a, (![x, y] a).1 = N), Δ.Linked Δ' → IsLSeg Δ x.rep →
    IsLSeg Δ' y.rep → ¬ (prodIrr ![x, y] hd).IsIrreducible
end GlobalTheory.BZSeg
end


