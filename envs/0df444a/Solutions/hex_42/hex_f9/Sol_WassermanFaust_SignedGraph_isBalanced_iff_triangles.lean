-- Prove2me | solution 1 for WassermanFaust.SignedGraph.isBalanced_iff_triangles
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:14:17.640293+00:00
-- url     : https://prove2.me/submissions/b5fcae7e-268c-4050-a0e4-87615c1391d3

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance
import Theorems.hex_21.hex_4e.Thm_WassermanFaust_SignedGraph_isBalanced_iff_exists_bipartition
import Theorems.hex_17.hex_b0.Thm_WassermanFaust_SignedGraph_triangle

section
open SimpleGraph

namespace WassermanFaust

namespace SignedGraph

variable {V : Type*} (S : SignedGraph V)

variable {S}

lemma iff_of_sgn_eq {n : Bool} {a b : Prop} [Decidable a] [Decidable b]
    (h : (if n then 1 else 0 : ZMod 2) = (if a then 1 else 0) + (if b then 1 else 0)) :
    (n = true ↔ (a ↔ ¬ b)) := by
  by_cases ha : a <;> by_cases hb : b <;> cases n <;> simp_all

end SignedGraph

namespace SignedDigraph

variable {V : Type*} (D : SignedDigraph V)

variable {D}

end SignedDigraph

end WassermanFaust
end

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}
theorem solution (hS : S.graph = ⊤) :
    S.IsBalanced ↔ ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → c.length = 3 →
      S.IsPositive c := by
  classical
  refine ⟨fun h u c hc _ => h u c hc, fun h => ?_⟩
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · intro u; exact isEmptyElim u
  rw [isBalanced_iff_exists_bipartition]
  have htri : ∀ u v w, u ≠ v → v ≠ w → u ≠ w →
      S.sgn s(u, v) + S.sgn s(v, w) + S.sgn s(w, u) = 0 := by
    intro u v w huv hvw huw
    obtain ⟨c, hc, hl, hcast, -⟩ := triangle huv hvw huw hS
    have := h u c hc hl
    rwa [IsPositive, ← ZMod.natCast_eq_zero_iff_even, hcast] at this
  -- `v` goes on the other side from `o` exactly when the line `o v` is negative
  let A : Set V := {v | v ≠ o ∧ S.sgn s(o, v) = 1}
  have hχ : ∀ v, ((if v ∈ A then 1 else 0 : ZMod 2)) = if v = o then 0 else S.sgn s(o, v) := by
    intro v
    by_cases hv : v = o
    · simp [A, hv]
    · simp only [A, Set.mem_ofPred_eq, hv, ↓reduceIte]
      unfold sgn; split_ifs <;> simp_all
  refine ⟨A, fun u v huv => iff_of_sgn_eq ?_⟩
  have hne : u ≠ v := huv.ne
  change S.sgn s(u, v) = _
  rw [hχ, hχ]
  by_cases hu : u = o
  · subst hu; simp [hne.symm]
  by_cases hv : v = o
  · subst hv; simp [hu, Sym2.eq_swap]
  simp only [hu, hv, ↓reduceIte]
  have := htri o u v (Ne.symm hu) hne (Ne.symm hv)
  rw [Sym2.eq_swap (a := v)] at this
  generalize S.sgn s(o, u) = a at this ⊢
  generalize S.sgn s(u, v) = b at this ⊢
  generalize S.sgn s(o, v) = c at this ⊢
  revert a b c; decide
