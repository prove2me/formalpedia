-- Prove2me | Definitions.hex_ff.hex_fc.Def_Tile_Assembly_Omega_part2
-- name    : Tile_Assembly_Omega_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:16:52.76966+00:00
-- url     : https://prove2.me/theorems/fffc936c-2316-4050-aad1-7884b685bc8c
-- title:
--   Tile.Assembly.Omega (part 2)
-- statement:
--   Pointwise limits of irreversible configuration chains.
--
--   Part 2 of the definition layer of module `Tile.Assembly.Omega` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Assembly/Omega.lean

import Definitions.hex_d9.hex_ed.Def_Tile_Assembly_Omega
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation

namespace Tile

namespace Configuration

namespace OmegaChain

variable {location payload : Type*}

/-- The limit is the least common extension of all stages. -/
theorem limit_least (chain : OmegaChain location payload)
    {upper : Configuration location payload}
    (hupper : ∀ n, IsSubconfiguration (chain.state n) upper) :
    IsSubconfiguration chain.limit upper := by
  intro p value hvalue
  rcases (chain.limit_eq_some_iff p value).mp hvalue with ⟨n, hn⟩
  exact hupper n p value hn

/-- Each single cell has stabilized by some finite stage.  Empty limit cells
are empty at every stage; occupied limit cells stabilize from their first
appearance onward. -/
theorem eventually_eq_limit (chain : OmegaChain location payload)
    (p : location) :
    ∃ N, ∀ n, N ≤ n → chain.state n p = chain.limit p := by
  cases hlimit : chain.limit p with
  | none =>
      refine ⟨0, ?_⟩
      intro n _
      cases hstage : chain.state n p with
      | none => rfl
      | some value =>
          have := chain.stage_le_limit n p value hstage
          rw [hlimit] at this
          contradiction
  | some value =>
      rcases (chain.limit_eq_some_iff p value).mp hlimit with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      intro n hNn
      have hvalue : chain.state n p = some value :=
        chain.mono hNn p value hN
      exact hvalue

/-- Every finite observation region agrees exactly with the omega limit after
one common finite stage. -/
theorem finite_eventually_eq_limit (chain : OmegaChain location payload)
    (region : Finset location) :
    ∃ N, ∀ n, N ≤ n → ∀ p ∈ region,
      chain.state n p = chain.limit p := by
  classical
  induction region using Finset.induction_on with
  | empty =>
      exact ⟨0, by simp⟩
  | @insert p region hp ih =>
      rcases ih with ⟨N, hN⟩
      rcases chain.eventually_eq_limit p with ⟨P, hP⟩
      refine ⟨max N P, ?_⟩
      intro n hn q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hP n ((Nat.le_max_right N P).trans hn)
      · exact hN n ((Nat.le_max_left N P).trans hn) q hq

end OmegaChain

end Configuration

end Tile


