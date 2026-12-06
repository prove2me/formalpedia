-- Prove2me | Definitions.hex_71.hex_0c.Def_Tile_Movies_OmegaMixed
-- name    : Tile_Movies_OmegaMixed
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:33:45.144992+00:00
-- url     : https://prove2.me/theorems/710ce4d6-47e2-454f-bd52-55aa492aff4a
-- title:
--   Tile.Movies.OmegaMixed
-- statement:
--   Mixed finite/omega Window Movie Lemmas.
--
--   Definition layer of module `Tile.Movies.OmegaMixed` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Movies/OmegaMixed.lean

import Definitions.hex_c1.hex_2e.Def_Tile_Movies_OmegaSplice

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- An omega movie eventually equals a fixed finite batched movie when every
source stage after some finite index has exactly that observable prefix.

This is stronger than saying merely that the fixed list occurs as a prefix:
it records that all later placements are invisible to the window.  The omega
assembly itself may nevertheless continue to grow indefinitely away from the
window. -/
def OmegaMovieEventuallyEq (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) (window : Geometry.Window d)
    (movie : List (Batch d Label)) : Prop :=
  ∃ start, ∀ n, start ≤ n → omegaMoviePrefix S run window n = movie

/-- Reusable interface for a family of intended hybrid boundaries.  Every
target is independently reachable from the seed, and `advance` supplies the
finite splice block between consecutive targets.  Keeping both clauses is
useful: the former constructs canonical legal boundary states, while the
latter certifies chronological compatibility between those choices. -/
structure MixedSchedule (S : System d Label) where
  target : ℕ → RawAssembly d (GluePort Label)
  reaches : ∀ n, ∃ finish : S.State,
    S.FiniteProduces S.seedState finish ∧ finish.1 = target n
  advance : ∀ n, ∀ {current : S.State}, current.1 = target n →
    ∃ finish : S.State,
      S.FiniteProduces current finish ∧ finish.1 = target (n + 1)

/-- The seed followed by one chosen legal representative of each mixed
target.  Choice selects states already accompanied by finite production
witnesses; it never chooses an uncertified assembly. -/
noncomputable def MixedSchedule.boundary (S : System d Label)
    (schedule : MixedSchedule S) : ℕ → S.State
  | 0 => S.seedState
  | n + 1 => Classical.choose (schedule.reaches n)

/-- Every positive-index boundary realizes the corresponding intended raw
hybrid. -/
theorem MixedSchedule.boundary_raw (S : System d Label)
    (schedule : MixedSchedule S) (n : ℕ) :
    (schedule.boundary S (n + 1)).1 = schedule.target n :=
  (Classical.choose_spec (schedule.reaches n)).2

/-- The first chosen target is finitely produced from the seed. -/
theorem MixedSchedule.seed_to_boundary_one (S : System d Label)
    (schedule : MixedSchedule S) :
    S.FiniteProduces S.seedState (schedule.boundary S 1) :=
  (Classical.choose_spec (schedule.reaches 0)).1

/-- Consecutive positive-index boundaries are connected by the schedule's
finite splice block.  State extensionality identifies the block's endpoint
with the independently chosen representative of the next raw target. -/
theorem MixedSchedule.boundary_step (S : System d Label)
    (schedule : MixedSchedule S) (n : ℕ) :
    S.FiniteProduces (schedule.boundary S (n + 1))
      (schedule.boundary S (n + 2)) := by
  rcases schedule.advance n (schedule.boundary_raw S n) with
    ⟨finish, hproduces, hraw⟩
  have hfinish : finish = schedule.boundary S (n + 2) := by
    apply Subtype.ext
    exact hraw.trans (schedule.boundary_raw S (n + 1)).symm
  simpa [hfinish] using hproduces

/-- A mixed schedule becomes a `FiniteBlockChain` rooted at the system seed.
Its zeroth block is the initial finite splice; later blocks use `advance`.
Reflexive blocks are intentionally retained here and compressed only by the
generic finite-block-chain production theorem. -/
noncomputable def MixedSchedule.toBlockChain (S : System d Label)
    (schedule : MixedSchedule S) : S.FiniteBlockChain S.seedState where
  boundary := schedule.boundary S
  boundary_zero := rfl
  block n := by
    cases n with
    | zero => exact schedule.seed_to_boundary_one S
    | succ n => simpa [Nat.add_assoc] using schedule.boundary_step S n

/-- A source interval beginning after movie stabilization emits no observable
batch.  The proof cancels equal finite prefixes by comparing list lengths; it
does not infer geometric emptiness from a picture. -/
theorem omegaPlacementSegment_movie_eq_nil_of_stable
    (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) (window : Geometry.Window d)
    (target : List (Batch d Label)) (start n : ℕ)
    (hstable : ∀ k, start ≤ k →
      omegaMoviePrefix S run window k = target) :
    movieOf (omegaPlacementSegment S run (start + n) 1) window = [] := by
  have hsplit : omegaMoviePrefix S run window (start + n + 1) =
      omegaMoviePrefix S run window (start + n) ++
        movieOf (omegaPlacementSegment S run (start + n) 1) window := by
    simpa using omegaMoviePrefix_eq_append_segment_of_le S run window
      (Nat.le_succ (start + n))
  have hearlier := hstable (start + n) (by omega)
  have hlater := hstable (start + n + 1) (by omega)
  rw [hearlier, hlater] at hsplit
  have hlength := congrArg List.length hsplit
  simp only [List.length_append] at hlength
  apply List.length_eq_zero_iff.mp
  omega

/-- An empty observable movie has an empty bond-filtered movie for every final
assembly.  This bridge lets a stabilized, invisible omega segment discharge
the remaining-movie premise of `finiteSplice_from`. -/
theorem bondMovieOf_eq_nil_of_movieOf_eq_nil
    (glue : GluePhysics Label) (final : RawAssembly d (GluePort Label))
    (window : Geometry.Window d) {S : System d Label}
    (placements : List S.Placement)
    (hempty : movieOf placements window = []) :
    bondMovieOf glue final window placements = [] := by
  rw [bondMovieOf_eq_bondTrace_movieOf, hempty]
  rfl

end

end Movies

end Tile


