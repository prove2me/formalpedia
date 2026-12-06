-- Prove2me | Definitions.hex_a3.hex_83.Def_Tile_ATAM_FiniteBlockChain_part2
-- name    : Tile_ATAM_FiniteBlockChain_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:38:57.871848+00:00
-- url     : https://prove2.me/theorems/a383da50-7c36-4523-93a1-86bc13fc466c
-- title:
--   Tile.ATAM.FiniteBlockChain (part 2)
-- statement:
--   Compressing finite production blocks.
--
--   Part 2 of the definition layer of module `Tile.ATAM.FiniteBlockChain` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/FiniteBlockChain.lean

import Definitions.hex_c3.hex_09.Def_Tile_ATAM_FiniteBlockChain
import Definitions.hex_5b.hex_02.Def_Tile_Assembly_Configuration_part2
import Definitions.hex_bb.hex_dc.Def_Tile_ATAM_FiniteRun_part3
import Definitions.hex_74.hex_40.Def_Tile_ATAM_Sequence_part3
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation

namespace Tile

namespace ATAM

namespace System

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace FiniteBlockChain

variable {S : System d Label} {initial : S.State}

/-- Cumulative placement count is monotone in the block index. -/
theorem emittedCount_mono (chain : FiniteBlockChain S initial) :
    Monotone chain.emittedCount := by
  intro m n h
  exact (chain.placementsBefore_mono h).length_le

/-- Every block boundary occurs exactly at the compressed time equal to its
cumulative genuine-placement count. -/
theorem compressedRun_state_emittedCount
    (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (n : ℕ) :
    (chain.compressedRun hunbounded).state (chain.emittedCount n) =
      chain.boundary n := by
  apply placementRun_finish_unique S
    (chain.compressedState_isRun hunbounded (chain.emittedCount n))
  have hp : chain.compressedPlacements hunbounded (chain.emittedCount n) =
      chain.placementsBefore n := by
    rw [chain.compressedPlacements_eq_take hunbounded (Nat.le_refl _)]
    simp [emittedCount]
  rw [hp]
  exact chain.placementsBefore_isRun n

/-- Every compressed state is a prefix of some finite block boundary. -/
theorem compressedRun_state_le_some_boundary
    (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) (k : ℕ) :
    ∃ n, Configuration.IsSubconfiguration
      ((chain.compressedRun hunbounded).state k).1
      (chain.boundary n).1 := by
  let n := chain.coverIndex hunbounded k
  rcases placementRun_splitAt S (chain.placementsBefore_isRun n) k with
    ⟨middle, hleading, htrailing⟩
  have hmiddle : middle = chain.compressedState hunbounded k := by
    apply placementRun_finish_unique S
    · exact hleading
    · exact chain.compressedState_isRun hunbounded k
  subst middle
  exact ⟨n, htrailing.isSubconfiguration S⟩

/-- The strict compressed omega run has exactly the pointwise union of the
finite block boundaries. -/
theorem compressedRun_limitRaw (chain : FiniteBlockChain S initial)
    (hunbounded : chain.UnboundedPlacements) :
    (chain.compressedRun hunbounded).limitRaw S = chain.limitRaw := by
  apply Configuration.IsSubconfiguration.antisymm
  · apply (chain.compressedRun hunbounded).toOmegaChain S |>.limit_least
    intro k
    rcases chain.compressedRun_state_le_some_boundary hunbounded k with
      ⟨n, hstate⟩
    exact hstate.trans (chain.toOmegaChain.stage_le_limit n)
  · apply chain.toOmegaChain.limit_least
    intro n
    change Configuration.IsSubconfiguration (chain.boundary n).1
      ((chain.compressedRun hunbounded).limitRaw S)
    rw [← chain.compressedRun_state_emittedCount hunbounded n]
    exact (chain.compressedRun hunbounded).stage_le_limitRaw S
      (chain.emittedCount n)

theorem monotone_nat_eventually_constant_of_bounded
    (f : ℕ → ℕ) (hmono : Monotone f) (bound : ℕ)
    (hbound : ∀ n, f n < bound) :
    ∃ N, ∀ n, N ≤ n → f n = f N := by
  induction bound with
  | zero => exact (Nat.not_lt_zero _ (hbound 0)).elim
  | succ bound ih =>
      by_cases htop : ∃ N, f N = bound
      · rcases htop with ⟨N, hN⟩
        refine ⟨N, ?_⟩
        intro n hn
        apply Nat.le_antisymm
        · calc
            f n ≤ bound := Nat.lt_succ_iff.mp (hbound n)
            _ = f N := hN.symm
        · exact hmono hn
      · have hsmaller : ∀ n, f n < bound := by
          intro n
          have hle : f n ≤ bound := Nat.lt_succ_iff.mp (hbound n)
          have hne : f n ≠ bound := fun heq => htop ⟨n, heq⟩
          omega
        exact ih hsmaller

/-- If the flattened placement count is bounded, all boundary states are
eventually equal.  Empty blocks after the stabilization index are genuine
reflexive productions, not hidden omega stutters. -/
theorem boundary_eventually_constant_of_not_unbounded
    (chain : FiniteBlockChain S initial)
    (hbounded : ¬chain.UnboundedPlacements) :
    ∃ N, ∀ n, N ≤ n → chain.boundary n = chain.boundary N := by
  classical
  rw [UnboundedPlacements] at hbounded
  push Not at hbounded
  rcases hbounded with ⟨bound, hbound⟩
  rcases monotone_nat_eventually_constant_of_bounded chain.emittedCount
      chain.emittedCount_mono bound hbound with ⟨N, hcount⟩
  refine ⟨N, ?_⟩
  intro n hn
  have hprefix := chain.placementsBefore_mono hn
  have hlists : chain.placementsBefore N = chain.placementsBefore n :=
    hprefix.eq_of_length (by
      change chain.emittedCount N = chain.emittedCount n
      exact (hcount n hn).symm)
  apply (placementRun_finish_unique S
    (chain.placementsBefore_isRun N) ?_).symm
  rw [hlists]
  exact chain.placementsBefore_isRun n

/-- In the bounded branch, one finite boundary is the exact pointwise union
of the whole block chain. -/
theorem exists_finite_limit_of_not_unbounded
    (chain : FiniteBlockChain S initial)
    (hbounded : ¬chain.UnboundedPlacements) :
    ∃ N, S.FiniteProduces initial (chain.boundary N) ∧
      (chain.boundary N).1 = chain.limitRaw := by
  rcases chain.boundary_eventually_constant_of_not_unbounded hbounded with
    ⟨N, hstable⟩
  refine ⟨N, (chain.placementsBefore_isRun N).toFiniteProduces S, ?_⟩
  apply Configuration.IsSubconfiguration.antisymm
  · exact chain.toOmegaChain.stage_le_limit N
  · apply chain.toOmegaChain.limit_least
    intro n
    rcases le_total n N with hn | hn
    · exact chain.toOmegaChain.mono hn
    · change Configuration.IsSubconfiguration (chain.boundary n).1
        (chain.boundary N).1
      rw [hstable n hn]
      exact Configuration.isSubconfiguration_refl _

/-- A finite block chain has either a finitely produced stabilized union or a
strict `Nat`-indexed omega run with that same union.  The alternatives are
classified by the cumulative number of actual one-tile placements, not by
the number of source blocks. -/
theorem finite_or_strictOmega_limit
    (chain : FiniteBlockChain S initial) :
    (∃ N, S.FiniteProduces initial (chain.boundary N) ∧
      (chain.boundary N).1 = chain.limitRaw) ∨
      (∃ run : S.OmegaSequence initial,
        run.limitRaw S = chain.limitRaw) := by
  classical
  by_cases hunbounded : chain.UnboundedPlacements
  · exact Or.inr ⟨chain.compressedRun hunbounded,
      chain.compressedRun_limitRaw hunbounded⟩
  · exact Or.inl (chain.exists_finite_limit_of_not_unbounded hunbounded)

/-- Paper-facing consequence: the immutable union of any finite production
block chain is a legal finite-or-omega production result of its initial
state. -/
theorem exists_produces_limit (chain : FiniteBlockChain S initial) :
    ∃ finish : S.State,
      S.Produces initial finish ∧ finish.1 = chain.limitRaw := by
  rcases chain.finite_or_strictOmega_limit with hfinite | homega
  · rcases hfinite with ⟨N, hproduce, hlimit⟩
    exact ⟨chain.boundary N, hproduce.toProduces S, hlimit⟩
  · rcases homega with ⟨run, hlimit⟩
    refine ⟨run.limitState S, ?_, ?_⟩
    · exact (show S.OmegaProduces initial (run.limitState S) from
        ⟨run, rfl⟩).toProduces S
    · exact hlimit

end FiniteBlockChain

end

end System

end ATAM

end Tile


