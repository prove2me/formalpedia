-- Prove2me | solution 1 for RSGPaper.lem_2_4_cut_reflection
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T17:18:56.991297+00:00
-- url     : https://prove2.me/submissions/d0a75aa6-6fd3-432a-a846-f3fb938252fa

import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

set_option autoImplicit false

open RSGRecognition RSGPaper SimpleGraph

/-- Cut vertices are preserved by every graph automorphism, including VIG reflections. -/
private theorem cut_preserved {V : Type} (G : SimpleGraph V) (s : GraphAut G) (u : V) :
    let cut := fun x : V =>
      ∃ a b : V, G.Reachable x a ∧ G.Reachable x b ∧ a ≠ x ∧ b ≠ x ∧
        ¬ ∃ p : G.Walk a b, x ∉ p.support
    cut u → cut (s.val u) := by
  dsimp only
  rintro ⟨a, b, reachA, reachB, avoidA, avoidB, separated⟩
  let iso : G ≃g G := { s.val with map_rel_iff' := fun {a b} => s.property a b }
  change ∃ a b : V, G.Reachable (iso u) a ∧ G.Reachable (iso u) b ∧
    a ≠ iso u ∧ b ≠ iso u ∧ ¬ ∃ p : G.Walk a b, iso u ∉ p.support
  refine ⟨iso a, iso b, reachA.map iso.toHom, reachB.map iso.toHom,
    fun h => avoidA (iso.injective h), fun h => avoidB (iso.injective h), ?_⟩
  rintro ⟨p, avoids⟩
  have lifted : ∃ q : G.Walk (iso.symm (iso a)) (iso.symm (iso b)), u ∉ q.support := by
    refine ⟨p.map iso.symm.toHom, ?_⟩
    rw [Walk.support_map, List.mem_map]
    rintro ⟨v, hv, eq⟩
    have image : v = iso u := by
      change iso.symm v = u at eq
      simpa only [RelIso.apply_symm_apply] using congrArg iso eq
    exact avoids (image ▸ hv)
  obtain ⟨q, hq⟩ := lifted
  apply separated
  refine ⟨q.copy (iso.symm_apply_apply a) (iso.symm_apply_apply b), ?_⟩
  simpa only [Walk.support_copy] using hq

theorem solution {V : Type} [Finite V] (G : SimpleGraph V)
    (s : V → GraphAut G) (_valid : ∀ v, ValidAt G (.inl v) (s v))
    {u v : V} (_adjacent : G.Adj u v) :
    let cut := fun x : V =>
      ∃ a b : V, G.Reachable x a ∧ G.Reachable x b ∧ a ≠ x ∧ b ≠ x ∧
        ¬ ∃ p : G.Walk a b, x ∉ p.support
    cut u → cut ((s v).val u) :=
  cut_preserved G (s v) u

#print axioms solution
