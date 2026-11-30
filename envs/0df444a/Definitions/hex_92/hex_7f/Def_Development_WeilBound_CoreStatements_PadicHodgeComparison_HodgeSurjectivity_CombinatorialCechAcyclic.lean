-- Prove2me | Definitions.hex_92.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CombinatorialCechAcyclic
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CombinatorialCechAcyclic
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:59:34.812613+00:00
-- url     : https://prove2.me/theorems/927f0331-6264-5e23-9cfe-0ad5e0f7cc73
-- title:
--   Combinatorial Cech Acyclic
-- statement:
--   Definitions and structural lemmas for Combinatorial Cech Acyclic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CombinatorialCechAcyclic.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace CechCochains.H4
variable {d : ℕ} (M : Type) [AddCommGroup M]
def sgn (I : Finset (Fin d)) (i : Fin d) : ℤ := (-1) ^ (I.filter (· < i)).card
def Coch (T : Finset (Fin d)) (p : ℕ) : Type := {I : Finset (Fin d) // T ⊆ I ∧ I.card = p + 1} → M
instance (T : Finset (Fin d)) (p : ℕ) : AddCommGroup (Coch M T p) := inferInstanceAs (AddCommGroup (_ → M))
def delta (T : Finset (Fin d)) (p : ℕ) (c : Coch M T p) : Coch M T (p + 1) := fun I =>
  ∑ i ∈ I.1, if h : T ⊆ I.1.erase i ∧ (I.1.erase i).card = p + 1 then sgn I.1 i • c ⟨I.1.erase i, h⟩ else 0
def CombinatorialCechAcyclic : Prop :=
  ∀ (d : ℕ) (M : Type) [AddCommGroup M] (T : Finset (Fin d)), T.Nonempty → T ≠ Finset.univ →
    (∀ c : Coch M T 0, delta M T 0 c = 0 → c = 0) ∧
    ∀ (p : ℕ) (c : Coch M T (p + 1)), delta M T (p + 1) c = 0 → ∃ b : Coch M T p, delta M T p b = c
def CombEmpty : Prop :=
  ∀ (d : ℕ) (M : Type) [AddCommGroup M], 0 < d →
    (∀ c : Coch M (∅ : Finset (Fin d)) 0, delta M (∅ : Finset (Fin d)) 0 c = 0 → ∃ m : M, ∀ I, c I = m) ∧
    ∀ (p : ℕ) (c : Coch M (∅ : Finset (Fin d)) (p + 1)), delta M (∅ : Finset (Fin d)) (p + 1) c = 0 → ∃ b : Coch M (∅ : Finset (Fin d)) p, delta M (∅ : Finset (Fin d)) p b = c
end CechCochains.H4


