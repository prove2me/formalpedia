-- Prove2me | Definitions.hex_33.hex_df.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyExhaustion_PeelDefs
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyExhaustion_PeelDefs
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T05:10:41.262984+00:00
-- url     : https://prove2.me/theorems/33df8fcb-e36e-52ff-b079-bcea24d49bd1
-- title:
--   Peel Defs
-- statement:
--   Definitions and structural lemmas for Peel Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/ZelevinskyJacquet/ZelevinskyExhaustion/PeelDefs.lean

import Mathlib
import Definitions.hex_8d.hex_67.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyExhaustion_PropsExh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
namespace Zc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def Peel (Δ : Segment k) (x : IrrGL k) : Prop :=
  ∃ (y : Fin 2 → IrrGL k) (hd : ∑ a, (y a).1 = x.1), IsLSeg Δ (y 0).rep ∧
    ∃ f : x.rep.IntertwiningMap (prodIrr y hd), Function.Injective f
def BeginsBelow (Γ Δ : Segment k) : Prop := ∃ j : ℕ, 0 < j ∧ Δ.first = Γ.first.nu j
def Far (Δ Γ : Segment k) : Prop :=
  ∀ (a : Fin Δ.len) (b : Fin Γ.len) (j : ℤ), |j| ≤ 1 → Δ.term a ≠ (Γ.term b).nu (j : ℂ)
variable (k) in

def PeelMinP : Prop :=
  ∀ x : IrrGL k, 0 < x.1 → ∃ Δ : Segment k, Peel Δ x ∧ ∀ Δ' : Segment k, Peel Δ' x → ¬ BeginsBelow Δ' Δ
variable (k) in

def PeelDescendP : Prop :=
  ∀ (x : IrrGL k) (y : Fin 2 → IrrGL k) (hd : ∑ a, (y a).1 = x.1) (Δ : Segment k) (𝔫 : Multiset (Segment k)),
    IsLSeg Δ (y 0).rep → IsL 𝔫 (y 1).rep → (∃ f : x.rep.IntertwiningMap (prodIrr y hd), Function.Injective f) →
    (∃ Δ' ∈ 𝔫, Δ'.Precedes Δ) → ∃ Γ : Segment k, Peel Γ x ∧ BeginsBelow Γ Δ
variable (k) in

def PeelGoodP : Prop :=
  ∀ (x : IrrGL k) (y : Fin 2 → IrrGL k) (hd : ∑ a, (y a).1 = x.1) (Δ : Segment k) (𝔫 : Multiset (Segment k)),
    IsLSeg Δ (y 0).rep → IsL 𝔫 (y 1).rep → (∃ f : x.rep.IntertwiningMap (prodIrr y hd), Function.Injective f) →
    (∀ Δ' ∈ 𝔫, ¬ Δ'.Precedes Δ) → IsL (𝔫 + {Δ}) x.rep
end Zc
end


