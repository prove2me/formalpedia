-- Prove2me | Definitions.hex_f0.hex_55.Def_MarkovScatteringCharged_InteractionSymmetryTrace
-- name    : MarkovScatteringCharged_InteractionSymmetryTrace
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:49:52.563879+00:00
-- url     : https://prove2.me/theorems/f055ed8a-e68f-55ec-a41f-3bccf5407c1e
-- title:
--   Shared-site coefficient context · InteractionSymmetryTrace
-- statement:
--   Source context from the finite shared-site cubic model and its supporting definitions and checked lemmas.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/InteractionSymmetryTrace.lean

import Definitions.hex_83.hex_b8.Def_MarkovScatteringCharged_TraceKernel

namespace MarkovScattering.InteractionSymmetry

open FiniteReturn
open scoped BigOperators

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

private def refresh (π : X → ℝ) (x y : Bool × X) : ℝ :=
  if x.1 = y.1 then 0 else π y.2

/-- A second, hidden copy implements a genuine two-step readout. -/
def refreshChain (π : X → ℝ) (hπ : ∀ x, 0 < π x) (hs : ∑ x, π x = 1)
    (x₀ : X) : RootedChain (Bool × X) where
  P := refresh π
  mass x := π x.2
  root := (false, x₀)
  nonneg x y := by
    unfold refresh
    split
    · exact le_rfl
    · exact (hπ y.2).le
  rowSum x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    cases x with | mk b x => cases b <;> simp [refresh, hs]
  positive x := hπ x.2
  stationary y := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    cases y with | mk b y => cases b <;> simp [refresh, ← Finset.sum_mul, hs]
  toRoot x := by
    rcases x with ⟨b,x⟩
    cases b
    · refine (Relation.ReflTransGen.single (b := (true,x)) ?_).tail ?_
      · simpa [refresh] using hπ x
      · simpa [refresh] using hπ x₀
    · exact Relation.ReflTransGen.single (by simpa [refresh] using hπ x₀)

omit [DecidableEq X] in
theorem refreshChain_P (π : X → ℝ) (hπ : ∀ x, 0 < π x) (hs : ∑ x, π x = 1) (x₀ : X)
    (x y : Bool × X) : (refreshChain π hπ hs x₀).P x y = refresh π x y := rfl

def visible (X : Type*) [Fintype X] [DecidableEq X] : Finset (Bool × X) :=
  Finset.univ.filter (fun x => x.1 = false)

def observed (x : X) : visible X := ⟨(false,x), by simp [visible]⟩

@[simp] theorem observed_val (x : X) : (observed x).val = (false,x) := rfl

private theorem hidden_hitting (π : X → ℝ) (hπ : ∀ x, 0 < π x) (hs : ∑ x, π x = 1)
    (x₀ x y : X) :
    (refreshChain π hπ hs x₀).hitting (visible X) (true,x) (observed y) = π y := by
  rw [RootedChain.hitting_hidden _ _ _ (by simp [visible]), Fintype.sum_prod_type, Fintype.sum_bool]
  have h (z : X) : (refreshChain π hπ hs x₀).hitting (visible X) (false,z) (observed y) =
      if z = y then 1 else 0 := by
    rw [RootedChain.hitting_visible _ _ _ (by simp [visible])]
    simp [observed]
  simp [refreshChain_P, refresh, h]

/-- The true first positive-time trace of the chain observes exactly the normalized
rates, regardless of the initial visible channel. -/
theorem trace_refresh (π : X → ℝ) (hπ : ∀ x, 0 < π x) (hs : ∑ x, π x = 1) (x₀ x y : X) :
    (refreshChain π hπ hs x₀).traceKernel (visible X) (observed x) (observed y) = π y := by
  unfold RootedChain.traceKernel
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [observed_val, refreshChain_P, refresh, Bool.false_eq_true, if_false, if_true,
    zero_mul, Finset.sum_const_zero, add_zero]
  simp_rw [hidden_hitting π hπ hs x₀ _ y]
  rw [← Finset.sum_mul, hs, one_mul]

end
end MarkovScattering.InteractionSymmetry


