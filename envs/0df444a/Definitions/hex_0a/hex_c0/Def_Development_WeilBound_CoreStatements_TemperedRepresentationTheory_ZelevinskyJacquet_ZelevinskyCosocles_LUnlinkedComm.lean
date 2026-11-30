-- Prove2me | Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T04:56:05.153703+00:00
-- url     : https://prove2.me/theorems/0ac085d6-fbf3-573c-90f1-efc0727febe9
-- title:
--   LUnlinked Comm
-- statement:
--   Definitions and structural lemmas for LUnlinked Comm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/ZelevinskyJacquet/ZelevinskyCosocles/LUnlinkedComm.lean

import Mathlib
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
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
namespace Zc.Cos
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def decWord (Γ : Segment k) : List (IrrGL k) := (List.ofFn Γ.term).reverse
open Classical in

def jmL (W : List (IrrGL k)) {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) : ℕ∞ :=
  if h : ∑ a, (W.get a).1 = N then jm W.get h π else 0
def sub {α : Type*} {h : ℕ} (W : List α) (c : Fin W.length → Fin h) (i : Fin h) : List α :=
  ((List.finRange W.length).filter (fun p => c p = i)).map W.get
open Classical in

def shuffleCount {α : Type*} {h : ℕ} (W : List α) (D : Fin h → List α) : ℕ :=
  (Finset.univ.filter fun c : Fin W.length → Fin h => ∀ i, sub W c i = D i).card
def IsRevOrdered {h : ℕ} (Γ : Fin h → Segment k) : Prop :=
  ∀ i j, i < j → ¬ (Γ j).Precedes (Γ i)
def IsCanon {h : ℕ} (Γ : Fin h → Segment k) : Prop :=
  (∀ i j, i < j → (¬ ∃ n : ℕ, 0 < n ∧ (Γ i).first = (Γ j).first.nu (n : ℂ)) ∧
    ((Γ i).first = (Γ j).first → (Γ i).len ≤ (Γ j).len)) ∧
  ∀ i j l, i < j → j < l → Γ i = Γ l → Γ j = Γ i
def LUnlinkedIrr (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : Prop :=
  ∀ (h N : ℕ) (Δ : Fin h → Segment k) (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N),
    (∀ i j, ¬ (Δ i).Linked (Δ j)) → (∀ i, IsLSeg (Δ i) (x i).rep) → (prodIrr x hd).IsIrreducible
def LUnlinkedComm (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : Prop :=
  ∀ (Δ Δ' : Segment k) (x y : IrrGL k) (N : ℕ) (hd : ∑ a, (![x, y] a).1 = N) (hd' : ∑ a, (![y, x] a).1 = N),
    ¬ Δ.Linked Δ' → IsLSeg Δ x.rep → IsLSeg Δ' y.rep → Nonempty ((prodIrr ![x, y] hd).Equiv (prodIrr ![y, x] hd'))
end Zc.Cos
end


