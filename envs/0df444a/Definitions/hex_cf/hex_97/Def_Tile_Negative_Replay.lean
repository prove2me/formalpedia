-- Prove2me | Definitions.hex_cf.hex_97.Def_Tile_Negative_Replay
-- name    : Tile_Negative_Replay
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:40:03.127361+00:00
-- url     : https://prove2.me/theorems/cf97433d-d51b-46e3-8c6e-7294d7ee0cc4
-- title:
--   Tile.Negative.Replay
-- statement:
--   Endpoint-aware critical replay.
--
--   Definition layer of module `Tile.Negative.Replay` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/Replay.lean

import Definitions.hex_d5.hex_cb.Def_Tile_Negative_DoubleWindow
import Definitions.hex_92.hex_2b.Def_Tile_Negative_ForbiddenReplay

namespace Tile

namespace Negative

open ATAM

/-- The two possible retained copies of a first critical placement.  In the
right case the source coordinates belong to the translated window and are
normalized back into the first window's coordinate frame. -/
inductive CriticalReplayAnchor
    {Label : Type*} [DecidableEq Label]
    {S : System 2 Label} {scale : ℕ+} {column : ℤ}
    {before : S.State} {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData S scale column before placement enabled)
    (window : Geometry.Window 2) (translation : Geometry.Position 2) : Type
  | left
      (parent_side : window data.parent = false)
      (child_vacant : Configuration.Vacant
        (Movies.hybridRaw window translation before.1 before.1)
        placement.position) :
      CriticalReplayAnchor data window translation
  | right
      (parent_side : (window.translate translation) data.parent = true)
      (child_vacant : Configuration.Vacant
        (Movies.hybridRaw window translation before.1 before.1)
        (Movies.normalizePosition translation placement.position)) :
      CriticalReplayAnchor data window translation

namespace CriticalReplayAnchor

variable {Label : Type*} [DecidableEq Label]
  {S : System 2 Label} {scale : ℕ+} {column : ℤ}
  {before : S.State} {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}
  {data : CriticalStepData S scale column before placement enabled}
  {window : Geometry.Window 2} {translation : Geometry.Position 2}

/-- Physical location at which the retained copy of the critical tile is
replayed. -/
def childPosition
    (anchor : CriticalReplayAnchor data window translation) :
    Geometry.Position 2 :=
  match anchor with
  | .left _ _ => placement.position
  | .right _ _ => Movies.normalizePosition translation placement.position

/-- Build the untranslated anchor from the exact forward-copy vacancy. -/
def leftOfForwardVacant
    (hparent : window data.parent = false)
    (hforward : Configuration.Vacant before.1
      (Geometry.Position.translate translation placement.position)) :
    CriticalReplayAnchor data window translation :=
  .left hparent (Movies.hybridRaw_vacant_original window translation
    before.1 before.1 placement.position data.child_vacant hforward)

/-- Build the translated-back anchor from the exact backward-copy vacancy. -/
def rightOfBackwardVacant
    (hparent : (window.translate translation) data.parent = true)
    (hbackward : Configuration.Vacant before.1
      (Movies.normalizePosition translation placement.position)) :
    CriticalReplayAnchor data window translation :=
  .right hparent (Movies.hybridRaw_vacant_normalized window translation
    before.1 before.1 placement.position hbackward data.child_vacant)

end CriticalReplayAnchor

end Negative

end Tile


