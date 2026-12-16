-- Prove2me | Definitions.hex_62.hex_aa.Def_Chemotaxis_Paper1_BrouwerBoundaryDoorParity
-- name    : Chemotaxis_Paper1_BrouwerBoundaryDoorParity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:03:42.296051+00:00
-- url     : https://prove2.me/theorems/62aa5046-d08b-5afb-a5a0-ad98fadac935
-- title:
--   Auxiliary identities for finite permutations
-- statement:
--   Let $\sigma$ and $\tau$ be permutations of $I_n=\{0,\ldots,n-1\}$, and fix $s_0\in I_n$. If $\sigma(s)=\tau(s)$ for every $s\in I_n$ with $s\ne s_0$, then $\sigma=\tau$. Separately, for $n>0$, let $\rho$ be the cyclic rotation that advances each index by one modulo $n$. Its inverse satisfies
--   $$
--   \rho^{-1}(0)=n-1.
--   $$
--
--   The first fact identifies an ordering when its values away from one index are fixed. The second identifies the last step index as the predecessor of the initial index in the endpoint rotation.
-- source:
--   Chemotaxis/Paper1/BrouwerBoundaryDoorParity.lean, lines 108-175, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_62.hex_31.Def_Chemotaxis_Paper1_BrouwerCellRotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper1
open Set Finset
/-- A permutation is determined by its values away from a single point: if `σ` and `σ'` agree
on every `s ≠ s₀`, they agree everywhere (the remaining value is forced by bijectivity). -/
theorem perm_eq_of_eq_off_point {n : ℕ} {σ σ' : Equiv.Perm (Fin n)} {s₀ : Fin n}
    (h : ∀ s, s ≠ s₀ → σ s = σ' s) : σ = σ' := by
  have hs0 : σ s₀ = σ' s₀ := by
    by_contra hne
    -- σ s₀ ≠ σ' s₀.  σ' s₀ = σ s for some s (σ surjective); that s ≠ s₀ (else σ s₀ = σ' s₀)
    obtain ⟨s, hs⟩ := σ.surjective (σ' s₀)
    have hss0 : s ≠ s₀ := by
      intro he; rw [he] at hs; exact hne hs
    -- then σ' s = σ s = σ' s₀ ⟹ s = s₀ by injectivity of σ', contradiction
    have : σ' s = σ' s₀ := by rw [← h s hss0, hs]
    exact hss0 (σ'.injective this)
  refine Equiv.ext (fun s => ?_)
  by_cases hs : s = s₀
  · rw [hs]; exact hs0
  · exact h s hs
/-- The inverse of the endpoint rotation sends `0` to the last step index. -/
theorem finRotate_symm_zero_val {n : ℕ} (hn : 0 < n) :
    ((finRotate n).symm ⟨0, hn⟩).val = n - 1 := by
  let z : Fin n := ⟨0, hn⟩
  have hrot : finRotate n ((finRotate n).symm z) = z := Equiv.apply_symm_apply _ _
  by_contra hne
  have hlt : ((finRotate n).symm z).val + 1 < n := by
    have hxlt : ((finRotate n).symm z).val < n := ((finRotate n).symm z).isLt
    have hxne : ((finRotate n).symm z).val ≠ n - 1 := hne
    omega
  have hval := finRotate_val_of_lt (s := (finRotate n).symm z) hlt
  have hzero : (finRotate n ((finRotate n).symm z)).val = 0 := by
    simpa [z] using congrArg Fin.val hrot
  omega
end Chemotaxis.Paper1
end


