-- Prove2me | solution 1 for FourBlockIP.Prop10.aggregated_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:15:42.412599+00:00
-- url     : https://prove2.me/submissions/e5a9e94a-de7e-41c0-8ebe-7cd5bbb4aa85

import Mathlib
import Definitions.hex_4e.hex_b3.Def_FourBlockIP_FPT_Data

namespace FourBlockIP.Prop10Aux
open FourBlockIP.FPT

theorem le_domainLength {ι : Type*} [Fintype ι] (l u : ι → ℤ) (j : ι) :
    |u j - l j| ≤ (domainLength l u : ℤ) := by
  have h : (u j - l j).natAbs ≤ domainLength l u :=
    Finset.le_sup (f := fun j => (u j - l j).natAbs) (Finset.mem_univ j)
  rw [Int.abs_eq_natAbs]; exact_mod_cast h

theorem domainLength_inl_le (I : Instance) :
    domainLength (fun j : Fin I.p => I.l (.inl j)) (fun j => I.u (.inl j)) ≤ domainLength I.l I.u := by
  apply Finset.sup_le
  intro j _
  exact Finset.le_sup (f := fun j => (I.u j - I.l j).natAbs) (Finset.mem_univ (Sum.inl j))

theorem aggregated_bounds (I : Instance) {ℓ : ℕ} (k : Fin ℓ → ℤ) (x : Var I → ℤ)
    (hx : Feasible I x) (a : Fin I.r) (c : Fin ℓ) :
    (∑ ij ∈ Finset.univ.filter (fun ij : Fin I.n × Fin I.t => I.B ij.1 a ij.2 = k c), I.l (.inr ij)) ≤
        ∑ ij ∈ Finset.univ.filter (fun ij : Fin I.n × Fin I.t => I.B ij.1 a ij.2 = k c), x (.inr ij) ∧
      (∑ ij ∈ Finset.univ.filter (fun ij : Fin I.n × Fin I.t => I.B ij.1 a ij.2 = k c), x (.inr ij)) ≤
        ∑ ij ∈ Finset.univ.filter (fun ij : Fin I.n × Fin I.t => I.B ij.1 a ij.2 = k c), I.u (.inr ij) ∧
      (∑ ij : Fin I.n × Fin I.t, |I.u (.inr ij) - I.l (.inr ij)|) ≤
        ((I.t * I.n : ℕ) : ℤ) * (domainLength I.l I.u : ℤ) ∧
      max (domainLength (fun j : Fin I.p => I.l (.inl j)) (fun j => I.u (.inl j)) : ℤ)
          (∑ ij : Fin I.n × Fin I.t, |I.u (.inr ij) - I.l (.inr ij)|) ≤
        ((1 + I.t * I.n : ℕ) : ℤ) * (domainLength I.l I.u : ℤ) := by
  have hb := hx.2.2
  have hsum : (∑ ij : Fin I.n × Fin I.t, |I.u (.inr ij) - I.l (.inr ij)|) ≤
      ((I.t * I.n : ℕ) : ℤ) * (domainLength I.l I.u : ℤ) := by
    calc (∑ ij : Fin I.n × Fin I.t, |I.u (.inr ij) - I.l (.inr ij)|)
        ≤ ∑ _ij : Fin I.n × Fin I.t, (domainLength I.l I.u : ℤ) :=
          Finset.sum_le_sum fun ij _ => le_domainLength I.l I.u (.inr ij)
      _ = ((I.t * I.n : ℕ) : ℤ) * (domainLength I.l I.u : ℤ) := by
          simp [Finset.card_univ, Fintype.card_prod, mul_comm]
  refine ⟨Finset.sum_le_sum fun ij _ => (hb _).1, Finset.sum_le_sum fun ij _ => (hb _).2, hsum, ?_⟩
  have hD : (0 : ℤ) ≤ domainLength I.l I.u := by positivity
  have h1 : (domainLength (fun j : Fin I.p => I.l (.inl j)) (fun j => I.u (.inl j)) : ℤ) ≤
      domainLength I.l I.u := by exact_mod_cast domainLength_inl_le I
  apply max_le
  · push_cast
    have : (0:ℤ) ≤ (I.t : ℤ) * I.n * domainLength I.l I.u := by positivity
    nlinarith
  · push_cast; push_cast at hsum; nlinarith

end FourBlockIP.Prop10Aux

open FourBlockIP.FPT in
theorem solution (I : Instance) {ℓ : ℕ} (k : Fin ℓ → ℤ) (x : Var I → ℤ)
    (hx : Feasible I x) (a : Fin I.r) (c : Fin ℓ) :
    (∑ ij ∈ Finset.univ.filter (fun ij : Fin I.n × Fin I.t => I.B ij.1 a ij.2 = k c), I.l (.inr ij)) ≤
        ∑ ij ∈ Finset.univ.filter (fun ij : Fin I.n × Fin I.t => I.B ij.1 a ij.2 = k c), x (.inr ij) ∧
      (∑ ij ∈ Finset.univ.filter (fun ij : Fin I.n × Fin I.t => I.B ij.1 a ij.2 = k c), x (.inr ij)) ≤
        ∑ ij ∈ Finset.univ.filter (fun ij : Fin I.n × Fin I.t => I.B ij.1 a ij.2 = k c), I.u (.inr ij) ∧
      (∑ ij : Fin I.n × Fin I.t, |I.u (.inr ij) - I.l (.inr ij)|) ≤
        ((I.t * I.n : ℕ) : ℤ) * (domainLength I.l I.u : ℤ) ∧
      max (domainLength (fun j : Fin I.p => I.l (.inl j)) (fun j => I.u (.inl j)) : ℤ)
          (∑ ij : Fin I.n × Fin I.t, |I.u (.inr ij) - I.l (.inr ij)|) ≤
        ((1 + I.t * I.n : ℕ) : ℤ) * (domainLength I.l I.u : ℤ) :=
  FourBlockIP.Prop10Aux.aggregated_bounds I k x hx a c
