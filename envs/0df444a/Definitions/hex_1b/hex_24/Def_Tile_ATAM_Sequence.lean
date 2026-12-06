-- Prove2me | Definitions.hex_1b.hex_24.Def_Tile_ATAM_Sequence
-- name    : Tile_ATAM_Sequence
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:26:10.800375+00:00
-- url     : https://prove2.me/theorems/1b246803-a20c-4fcd-8ce6-351b8c0763d6
-- title:
--   Tile.ATAM.Sequence
-- statement:
--   Finite and omega aTAM assembly sequences.
--
--   Definition layer of module `Tile.ATAM.Sequence` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/ATAM/Sequence.lean

import Definitions.hex_d9.hex_ed.Def_Tile_Assembly_Omega
import Definitions.hex_7d.hex_28.Def_Tile_ATAM_Connectivity
import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A `Nat`-indexed standard aTAM trajectory from a specified legal state. -/
abbrev OmegaSequence (S : System d Label) (initial : S.State) :=
  S.dynamics.OmegaRun initial

namespace OmegaSequence

/-- Forget stability and inventory evidence, retaining the irreversible chain
of raw configurations. -/
def toOmegaChain (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) :
    Configuration.OmegaChain (Geometry.Position d)
      (TileType d (GluePort Label)) where
  state n := (run.state n).1
  mono_succ n := (run.step n).isSubconfiguration S

/-- Pointwise-union result of an omega aTAM sequence. -/
noncomputable def limitRaw (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) : RawAssembly d (GluePort Label) :=
  (run.toOmegaChain S).limit

/-- Every finite stage is a subconfiguration of the omega result. -/
theorem stage_le_limitRaw (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) (n : Nat) :
    Configuration.IsSubconfiguration (run.state n).1 (run.limitRaw S) :=
  (run.toOmegaChain S).stage_le_limit n

/-- A tile occurs in the omega result exactly when it occurs at a finite
stage.  This is finite birth, not a fairness assertion. -/
theorem limitRaw_eq_some_iff (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) (p : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    run.limitRaw S p = some tile ↔
      ∃ n, (run.state n).1 p = some tile :=
  (run.toOmegaChain S).limit_eq_some_iff p tile

/-- The pointwise union still uses only tile types from the finite inventory. -/
theorem limitRaw_usesOnly (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) :
    UsesOnly S.tileSet (run.limitRaw S) := by
  intro p tile htile
  rcases (run.limitRaw_eq_some_iff S p tile).mp htile with ⟨n, hn⟩
  exact (run.state n).2.1 p tile hn

/-- The pointwise union of legal assembly stages remains a nonempty connected
assembly. -/
theorem limitRaw_isAssembly (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) :
    IsAssembly (run.limitRaw S) := by
  constructor
  · exact (run.toOmegaChain S).limit_support_nonempty
      (run.state 0).2.2.1.nonempty
  · exact (run.toOmegaChain S).connectedWithin_limit
      (fun n => (run.state n).2.2.1.connected)

/-- Stability passes to an omega union.  A nontrivial limit cut has two
finite-born witnesses; at a common stage its finite cut certificate exists and
then transports unchanged into the limit. -/
theorem limitRaw_stable (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) :
    Stable S.temperature S.glue.interactionLaw (run.limitRaw S) := by
  intro side hcut
  rcases hcut with ⟨⟨p, hp, hpSide⟩, ⟨q, hq, hqSide⟩⟩
  change p ∈ (run.toOmegaChain S).limit.support at hp
  change q ∈ (run.toOmegaChain S).limit.support at hq
  rw [(run.toOmegaChain S).support_limit, Set.mem_iUnion] at hp hq
  rcases hp with ⟨m, hm⟩
  rcases hq with ⟨n, hn⟩
  let k := max m n
  have hpAtK : p ∈ (run.state k).1.support :=
    ((run.toOmegaChain S).mono (Nat.le_max_left m n)).support_mono hm
  have hqAtK : q ∈ (run.state k).1.support :=
    ((run.toOmegaChain S).mono (Nat.le_max_right m n)).support_mono hn
  have hstageCut : NontrivialCut (run.state k).1 side :=
    ⟨⟨p, hpAtK, hpSide⟩, ⟨q, hqAtK, hqSide⟩⟩
  exact ((run.state k).2.2.2 side hstageCut).mono
    (run.stage_le_limitRaw S k)

/-- Package the omega result as a legal system state. -/
noncomputable def limitState (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) : S.State :=
  ⟨run.limitRaw S, run.limitRaw_usesOnly S,
    run.limitRaw_isAssembly S, run.limitRaw_stable S⟩

@[simp]
theorem limitState_val (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) :
    (run.limitState S).1 = run.limitRaw S := rfl

end OmegaSequence

/-- Production by a genuine infinite assembly sequence and its pointwise
union result. -/
def OmegaProduces (S : System d Label) (before after : S.State) : Prop :=
  ∃ run : S.OmegaSequence before, run.limitState S = after

end System

end ATAM

end Tile


