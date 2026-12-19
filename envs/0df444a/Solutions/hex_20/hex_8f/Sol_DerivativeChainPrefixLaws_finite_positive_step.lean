-- Prove2me | solution 1 for DerivativeChainPrefixLaws.finite_positive_step
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:43:28.512695+00:00
-- url     : https://prove2.me/submissions/d5dd5677-c56f-4a49-9d59-a25ac65b345b

import Mathlib
import Definitions.hex_8e.hex_d6.Def_DerivativeChainAnalytic_LinearOptimization
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainFiniteHistory
end DerivativeChainFiniteHistory
namespace DerivativeChainPhaseLock
end DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators Topology
open Filter
open DerivativeChainPrefixLaws




theorem solution {ι : Type*} [Fintype ι] (p v : ι → ℝ)
    (hp : ∀ i,0 ≤ p i) (hv : v ∈ _root_.DerivativeChainPrefixLaws.inactiveCone p) :
    ∃ ε : ℝ,0 < ε ∧ ∀ i,0 ≤ p i+ε*v i := by
  have hi (i : ι) : ∀ᶠ t : ℝ in 𝓝 0,p i=0 ∨ 0 < p i+t*v i := by
    by_cases hpi : p i=0
    · exact Filter.Eventually.of_forall (fun _ => Or.inl hpi)
    have hpos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hpi)
    have ho : IsOpen {t : ℝ | 0 < p i+t*v i} := isOpen_lt continuous_const (by fun_prop)
    have he : ∀ᶠ t : ℝ in 𝓝 0,0 < p i+t*v i := ho.mem_nhds (by simpa using hpos)
    exact he.mono (fun _ h => Or.inr h)
  have hall : ∀ᶠ t : ℝ in 𝓝 0,∀ i,p i=0 ∨ 0 < p i+t*v i := Filter.eventually_all.2 hi
  have hright : ∀ᶠ t : ℝ in 𝓝[>] 0,∀ i,p i=0 ∨ 0 < p i+t*v i :=
    hall.filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0,0 < t := self_mem_nhdsWithin
  obtain ⟨ε,he,hε⟩ := (hright.and hpos).exists
  refine ⟨ε,hε,?_⟩
  intro i
  rcases he i with hpi | hpi
  · simpa only [hpi,zero_add] using mul_nonneg hε.le (hv i hpi)
  · exact hpi.le
