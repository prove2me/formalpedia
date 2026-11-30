-- Prove2me | Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
-- name    : NUSLean_CommonCut
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T22:18:34.060832+00:00
-- url     : https://prove2.me/theorems/d272b16f-2f16-5bb8-922f-2c5453edca08
-- title:
--   Common Cut
-- statement:
--   Definitions and structural lemmas for Common Cut, from Xinjie He (xinjiegit/ben_27_formalization; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Near-quadratic lower bound for sets in F_p with no unique sum development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean

import Mathlib
set_option autoImplicit false
namespace NUS
universe u
structure Configuration (V : Type*) where
  /-- the distinguished element -/
  j : V
  /-- the two-element multiset -/
  τ : Sym2 V
  /-- the distinguished element does not lie in the support of `τ` -/
  not_mem : j ∉ τ
def Hits {V : Type*} (T : Finset V) (c : Configuration V) : Prop :=
  c.j ∈ T ∧ ∃ v ∈ T, v ∈ c.τ
namespace Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
def optionOutcome {i : Type*} (b : Bool) (a : i → Bool) : Option i → Bool
  | none => b
  | some t => a t
def reindexOutcome {a b : Type*} (e : a ≃ b) (w : b → Bool) : a → Bool :=
  fun t => w (e t)
noncomputable def wt (θ : ℝ) (ω : ι → Bool) : ℝ :=
  ∏ t, if ω t then θ else 1 - θ
noncomputable def expect (θ : ℝ) (F : (ι → Bool) → ℝ) : ℝ :=
  ∑ ω, wt θ ω * F ω
noncomputable def var (θ : ℝ) (F : (ι → Bool) → ℝ) : ℝ :=
  expect θ fun ω => (F ω - expect θ F) ^ 2
def merge (p : ι → Prop) [DecidablePred p] (a : {i // p i} → Bool) (b : {i // ¬ p i} → Bool) :
    ι → Bool := fun i => if h : p i then a ⟨i, h⟩ else b ⟨i, h⟩
end Bernoulli
namespace Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
def EfronProperty (a : Type u) [Fintype a] [DecidableEq a] : Prop :=
  ∀ (θ : ℝ), 0 ≤ θ → θ ≤ 1 → ∀ G : (a → Bool) → ℝ,
    var θ G ≤ expect θ fun w => ∑ t, (G w - G (Function.update w t false)) ^ 2
end Bernoulli
section Coverage
variable {V : Type*} [Fintype V] [DecidableEq V]
def retained (F : Finset (Configuration V)) (σ : V → Bool) : Finset (Configuration V) :=
  F.filter fun c => σ c.j = true ∧ ∀ v ∈ c.τ, σ v = false
def offSide (σ : V → Bool) : Finset V := Finset.univ.filter (fun v => σ v = false)
def covSet (R : Finset (Configuration V)) (v : V) : Finset V :=
  (R.filter (fun c => v ∈ c.τ)).image Configuration.j
def coveredSet (R : Finset (Configuration V)) (σ : V → Bool) (ω : V → Bool) : Finset V :=
  (offSide σ).filter (fun v => ∃ u ∈ covSet R v, ω u = true)
def loseSet (R : Finset (Configuration V)) (σ ω : V → Bool) (u : V) : Finset V :=
  coveredSet R σ ω \ coveredSet R σ (Function.update ω u false)
end Coverage
section MissBound
open Bernoulli
variable {V : Type*} [Fintype V] [DecidableEq V]
end MissBound
end NUS


