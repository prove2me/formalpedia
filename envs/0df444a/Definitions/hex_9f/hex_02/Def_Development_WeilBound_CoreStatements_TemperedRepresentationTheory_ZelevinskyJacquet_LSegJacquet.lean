-- Prove2me | Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T04:46:35.350819+00:00
-- url     : https://prove2.me/theorems/9f0297fa-c5d7-50b8-a1a6-26d4b4518b8f
-- title:
--   LSeg Jacquet
-- statement:
--   Definitions and structural lemmas for LSeg Jacquet, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/ZelevinskyJacquet/LSegJacquet.lean

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Theorems.hex_45.hex_fd.Thm_GlobalTheory_SmGL_isSmooth_smoothRep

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
def jm {h N : ℕ} (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) : ℕ∞ :=
  jhMult (piTensor fun a => (x a).rep) (jac (stdBlocks (fun a => (x a).1) hd) π)
def below {s : ℕ} (Γ : Fin s → Segment k) (a : Fin s) : ℕ :=
  ∑ b ∈ Finset.univ.filter (fun b => a < b), (Γ b).len
def IsTopCut (Δ : Segment k) {s : ℕ} (Γ : Fin s → Segment k) : Prop :=
  (∑ a, (Γ a).len = Δ.len) ∧ ∀ a, (Γ a).first = Δ.first.nu ((below Γ a : ℕ) : ℂ)
def IsBotCut (Δ : Segment k) {s : ℕ} (Γ : Fin s → Segment k) : Prop :=
  IsTopCut Δ (Γ ∘ Fin.rev)
def segLow (Δ : Segment k) (a : ℕ) (ha : 0 < a) : Segment k :=
  Segment.ofFirst Δ.first Δ.isCusp_first a ha
def segHigh (Δ : Segment k) (a : ℕ) (ha : a < Δ.len) : Segment k :=
  Segment.ofFirst (Δ.first.nu ((a : ℕ) : ℂ)) (Δ.isCusp_first.nu _) (Δ.len - a) (Nat.sub_pos_of_lt ha)
def LSegExists (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : Prop :=
  ∀ Δ : Segment k, ∃ π : IrrRep (GL (Fin Δ.deg) k), IsLSeg Δ π.ρ
def LSegJacquet (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : Prop :=
  ∀ (Δ : Segment k) {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V),
    IsLSeg Δ π → ∀ (s : ℕ) (y : Fin s → IrrGL k) (hd : ∑ a, (y a).1 = N), (∀ a, 0 < (y a).1) →
      ((∃ Γ : Fin s → Segment k, IsTopCut Δ Γ ∧ ∀ a, IsLSeg (Γ a) (y a).rep) → jm y hd π = 1) ∧
      ((¬ ∃ Γ : Fin s → Segment k, IsTopCut Δ Γ ∧ ∀ a, IsLSeg (Γ a) (y a).rep) → jm y hd π = 0)
open Classical in

def dualCl (x : IrrGL k) : IrrGL k :=
  if h : (contra x.rep).IsIrreducible then IrrGL.of (contra x.rep) (isSmooth_smoothRep _) h else x
open Classical in

def segDual (Δ : Segment k) : Segment k :=
  if hc : (dualCl Δ.first).IsCusp then
    Segment.ofFirst ((dualCl Δ.first).nu (1 - (Δ.len : ℂ))) (hc.nu _) Δ.len Δ.len_pos
  else Δ
def LSegDual (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : Prop :=
  ∀ (Δ : Segment k) {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V),
    IsLSeg Δ π → IsLSeg (segDual Δ) (contra π)
end Zc
end


