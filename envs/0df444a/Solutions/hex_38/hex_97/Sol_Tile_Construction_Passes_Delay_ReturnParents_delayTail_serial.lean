-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.ReturnParents.delayTail_serial
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:45:41.81083+00:00
-- url     : https://prove2.me/submissions/79f13047-80fb-4529-ba2b-c90978df97ff

import Theorems.hex_ca.hex_f0.Thm_Tile_Construction_Passes_Delay_ReturnParents_prefix_fork_lower_bond
import Theorems.hex_07.hex_73.Thm_Tile_Construction_Passes_Delay_ReturnParents_prefix_fork_chain
import Theorems.hex_d6.hex_3a.Thm_Tile_Construction_Passes_Delay_ReturnParents_segments_head_chain
import Definitions.hex_63.hex_82.Def_Tile_Construction_Passes_Delay_SerialClassifier
import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.Construction.Passes.Delay.SerialClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

/-- The incoming face is always the source incoming label at zero, and
otherwise the immediately preceding indexed edge. -/
theorem serialTile_incoming_face (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length) :
    serialTile xs producer incoming edge finalPort i
      (toward (point xs i) (prior xs producer i)) =
      some (if i.val = 0 then incoming else edge (i.val-1)) := by
  simp [serialTile]

end Tile.Construction.Passes.Delay.SerialClassifier



end

-- source: Tile.Construction.Passes.Delay.StageJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Stage.J

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver Tile.Construction.Probe.CrossBlock

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.RouteForcing

open Tile.Construction.Passes.Delay.Delay

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StageGeometry Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey)

open Tile.Construction.Passes.Delay.Inventory (delayFamily)

open Tile.Construction.Travel.TdnJ (oneTileSystem)

noncomputable section

theorem refDly_pos : ∀ g, 0 < refDly.glue.strength g := fun _ => Nat.one_pos

variable {L' : Type} [DecidableEq L']

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

variable (f U) (μ : Mode) (p0 : Parity) (w : List Bool)

variable {f U μ p0 w}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

end

end Tile.Construction.Passes.Delay.Stage.J



end

-- source: Tile.Construction.Intake.DeliveryLinkTypes
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

theorem sLink_of_port {a b : Move} (e : Direction 3) (hpos : Position.translate e.step b.1 = a.1)
    (l : String) (hb : b.2 e = some l) (ha : a.2 e.opposite = some l) : SLink a b := by
  refine ⟨e, hpos, ?_⟩
  apply (GluePhysics.bond_pos_iff _ _ _).mpr
  refine ⟨l, hb, ha, ?_⟩
  exact Nat.zero_lt_one

end Tile.Construction.Intake.DeliveryLinks



end

-- source: Tile.Construction.Passes.Lift.PaintChain
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

/-- Every move after the first bonds to its predecessor: index form. -/
theorem bondChain_index : ∀ (ms : List SMove), BondChain ms →
    ∀ (k : ℕ) (hk : k + 1 < ms.length), Bonds (ms[k]'(by omega)) (ms[k + 1]'hk)
  | [], _, k, hk => by simp at hk
  | [_], _, k, hk => by simp at hk
  | _ :: _ :: _, h, 0, _ => h.1
  | a :: b :: rest, h, k + 1, hk => by
      have hk' : k + 1 < (b :: rest).length := by simpa using hk
      simpa only [List.getElem_cons_succ] using bondChain_index (b :: rest) h.2 k hk'

/-- **Chains glue along a bonded seam.** -/
theorem BondChain.append_of_seam : ∀ (xs ys : List SMove), BondChain xs → BondChain ys →
    (∀ a b, xs.getLast? = some a → ys.head? = some b → Bonds a b) → BondChain (xs ++ ys)
  | [], ys, _, hy, _ => hy
  | [a], ys, _, hy, hs => by
      cases ys with
      | nil => trivial
      | cons b B => exact ⟨hs a b rfl rfl, hy⟩
  | a :: a' :: rest, ys, hx, hy, hs =>
      ⟨hx.1, BondChain.append_of_seam (a' :: rest) ys hx.2 hy
        (fun x y hx' hy' => hs x y (by rw [List.getLast?_cons_cons]; exact hx') hy')⟩

end Tile.Construction.Passes.Lift.PaintChain

namespace Tile.Construction.Passes.Lift.PaintChain.MoveMap

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

variable {L : Type} [DecidableEq L] {G : GluePhysics L}

/-- A positive bond of the source glue between adjacent moves is carried. -/
theorem bonds (F : MoveMap G) (a b : PhysicalMove 3 L) (e : Direction 3)
    (hpos : nbr a.1 e = b.1) (hb : 0 < bondStrength G.interactionLaw a.2 b.2 e) :
    Bonds (F.apply a) (F.apply b) :=
  ⟨F.dir e, by rw [apply_fst, apply_fst, ← F.nbr_eq, hpos], F.bond_pos a.2 b.2 e hb⟩

@[simp] theorem relabel_apply (g : L → String) (m : PhysicalMove 3 L) :
    (relabel (G := G) g).apply m = (m.1, GlueLift.liftTile g m.2) := rfl

@[simp] theorem rotate_apply (q : QuarterTurn) (m : SMove) :
    (rotate q).apply m = (q.rotatePosition m.1, Tile.ATAM.rotateTile q m.2) := rfl

@[simp] theorem translate_apply (v : Position 3) (m : SMove) :
    (translate v).apply m = (Position.translate v m.1, m.2) := rfl

end Tile.Construction.Passes.Lift.PaintChain.MoveMap

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

end Good

end Tile.Construction.Passes.Lift.PaintChain



end

-- source: Tile.Construction.Passes.Delay.DepositFBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

theorem dlyRenderedTile_face (j : Fin 4) (t : PhysicalTile 3
    Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) :
    dlyRenderedTile j t e =
      (t (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e)).map
        (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) := by
  simp only [dlyRenderedTile,Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
      GlueLift.liftTile_apply,
    Tile.Construction.Family.FrameAction.rotateTile_apply,Option.map_map]
  rfl

end Tile.Construction.Passes.Delay.DepositFBoundary



end

-- source: Tile.Construction.Passes.Delay.StationParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationParents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Stage.J

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun NativeFrame SourcePiece Engine columnOrigin delayTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Intake.DeliveryMoves (placed)

noncomputable section

/-- Facewise equality with the installed DELAY renderer. The fixed source
gate's taggedSpell tag (possibly F1) is retained by boundaryRendered.
This is not plainTile, nor Tile.Construction.Frames.Frozen.tile of an untagged String tile. -/
theorem rotated_delay_tile (j : Fin 4)
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow j.val)
      (GlueLift.liftTile
        (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) t) =
    delayTile j t := by
  funext e
  change (t ((Tile.Construction.Native.QT.rhoPow j.val).inverse.rotateDirection e)).map
    (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) =
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j t e
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face]
  rfl

/-- Exactly the expression emitted by the real SourcePiece and placed:
the *tile* is delayTile f.turn; the *position* includes columnOrigin before
outer rotation/translation. No modification of its six-face function. -/
theorem delayFrameMap_apply
    (f : NativeFrame) (v : Position 3)
    (m : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label) :
    (delayFrameMap f v).apply m =
      (f.place (Position.translate v m.1), delayTile f.turn m.2) := by
  simp only [delayFrameMap, Tile.Construction.Passes.Lift.PaintChain.MoveMap.comp_apply,
    Tile.Construction.Passes.Lift.PaintChain.MoveMap.translate_apply,
    Tile.Construction.Passes.Lift.PaintChain.MoveMap.rotate_apply,
    Tile.Construction.Passes.Lift.PaintChain.MoveMap.relabel_apply]
  rw [rotated_delay_tile]
  rfl

theorem bondChain_serial (l : List Tile.Construction.Passes.Lift.PaintChain.SMove)
    (hc : Tile.Construction.Passes.Lift.PaintChain.BondChain l) :
    Serial l := by
  intro i hi
  obtain ⟨e, hp, hb⟩ :=
    Tile.Construction.Passes.Lift.PaintChain.bondChain_index l hc i hi
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond
      ((l[i]'(by omega)).2 e) ((l[i + 1]'hi).2 e.opposite) at hb
  obtain ⟨g, hleft, hright, _⟩ :=
    (GluePhysics.bond_pos_iff _ _ _).mp hb
  refine Tile.Construction.Intake.DeliveryLinks.sLink_of_port e.opposite ?_ g hright ?_
  · change nbr (l[i + 1]'hi).1 e.opposite = (l[i]'(by omega)).1
    rw [← hp]
    exact nbr_nbr_opposite _ _
  · simpa only [Direction.opposite_opposite] using hleft

end

end Tile.Construction.Passes.Delay.StationParents



end

-- source: Tile.Construction.Passes.Delay.ReturnParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnParents

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.Stage.J

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece)

open Tile.Construction.Passes.Lift.PaintChain (BondChain Bonds MoveMap)

noncomputable section

/-- A positive chain remains positive after removing any old prefix.
This handles precisely the *original* delayTail drop. -/
theorem bondChain_drop :
    ∀ (k : Nat) (l : List Tile.Construction.Passes.Lift.PaintChain.SMove),
      BondChain l → BondChain (l.drop k)
  | 0, l, h => by simpa using h
  | _ + 1, [], _ => trivial
  | _ + 1, [_], _ => by simp [List.drop,BondChain]
  | k + 1, a :: b :: rest, h => by
      simpa [List.drop] using
        bondChain_drop k (b :: rest) h.2

open Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame delayTile)

open Tile.Construction.Passes.Delay.StationParents (bondChain_serial)

attribute [local irreducible] Tile.Construction.Passes.Lift.PaintChain.BondChain

theorem prefixFork_last (μ : Mode) (p : Parity) (k : DKey)
    (L : Nat) :
    (prefixPiece μ p k (xcol L) 0 ++ [fork μ p k L]).getLast? =
      some (fork μ p k L) := by
  simp [List.getLast?_append, fork]

theorem fork_head_source_bond (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState) :
    Bonds (F.apply (fork μ p (keyOf s) 0))
      (F.apply (hdFirst μ p (keyOf s))) := by
  let g : Tile.Construction.Passes.Delay.Core.Label := .route μ p (keyOf s) .upperStart
  have hf : (tailForkTile μ p (keyOf s)) zp = some g := rfl
  have hh :
      (headTile μ p (keyOf s) (nextLaunch μ p (keyOf s))
        (-1) 0 Tile.Construction.Passes.Delay.SegmentStarts.headZero) zm = some g := by
    have hin : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (point (headPoints (-1) 0) Tile.Construction.Passes.Delay.SegmentStarts.headZero)
        (prior (headPoints (-1) 0) (-1,8,5) Tile.Construction.Passes.Delay.SegmentStarts.headZero) =
            zm := by decide
    rw [← hin]
    simpa [headTile, g, Tile.Construction.Passes.Delay.SegmentStarts.headZero] using
        Tile.Construction.Passes.Delay.SerialClassifier.serialTile_incoming_face
      (headPoints (-1) 0) (-1,8,5) (.route μ p (keyOf s) .upperStart)
      (fun n => .route μ p (keyOf s) (.headEdge n))
      (some (zp,nextLaunch μ p (keyOf s))) Tile.Construction.Passes.Delay.SegmentStarts.headZero
  apply F.bonds _ _ zp
  · change nbr (pos (-1) 8 5) zp = pos (-1) 8 6
    decide
  · change 0 < GluePhysics.bond refDly.glue
      ((tailForkTile μ p (keyOf s)) zp)
      ((headTile μ p (keyOf s) (nextLaunch μ p (keyOf s)) (-1) 0
        Tile.Construction.Passes.Delay.SegmentStarts.headZero) zm)
    apply (GluePhysics.bond_pos_iff _ _ _).mpr
    exact ⟨g,hf,hh,refDly_pos g⟩

/-- The full actual source continuingPiece is a BondChain for **EVERY**
    L, INCLUDING ZERO. In particular no phantom lower or LU is emitted. -/
theorem continuingPiece_chain (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (L : Nat) :
    BondChain
      ((continuingPiece μ p (keyOf s) 0 0 L).map F.apply) := by
  have hprefix := prefix_fork_chain F μ p s hs L
  obtain ⟨hrest,hfirst⟩ := segments_head_chain F μ p s hs L L le_rfl
  have hbridge :
      ∀ a b,
        ((prefixPiece μ p (keyOf s) (xcol L) 0 ++
          [fork μ p (keyOf s) L]).map F.apply).getLast? = some a →
        ((segments μ p (keyOf s) L L ++ hd μ p (keyOf s)).map F.apply).head? =
          some b → Bonds a b := by
    intro a b ha hb
    rw [List.getLast?_map,prefixFork_last] at ha
    have hae : a = F.apply (fork μ p (keyOf s) L) := by
      simpa using ha.symm
    rw [List.head?_map,hfirst] at hb
    subst a
    cases L with
    | zero =>
        have hbe : b = F.apply (hdFirst μ p (keyOf s)) := by
          simpa using hb.symm
        subst b
        exact fork_head_source_bond F μ p s
    | succ L =>
        have hbe : b = F.apply (lowFirst μ p (keyOf s) true (L+1)) := by
          simpa using hb.symm
        subst b
        exact prefix_fork_lower_bond F μ p s hs (L+1) (by omega)
  have hc := BondChain.append_of_seam _
    _ hprefix hrest hbridge
  simpa only [continuingPiece, xcol, segments, seg, hd,
    List.map_append, List.append_assoc, fork, zero_sub, zero_add] using hc

/-- Real prefix deletion, not an assumption that the old source prefix
    remains in delayTail. No extension to following LU. -/
theorem delayTail_serial_proof (run : DelayRun)
    (deposit : ∃ phase bit first final,
       run.key = .deposit phase bit first final)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (f : NativeFrame) :
    Tile.Construction.Intake.DeliveryLinks.Serial
      (Tile.Construction.Intake.DeliveryMoves.placed f
        ((SourcePiece.delayTail run deposit continuing).moves f.turn)) := by
  let L := run.word.bits.length
  let K := (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints
    (32*(L : Int)-1) 0 run.key).length
  have hs : Tile.Construction.Passes.Delay.West.continuing (keyOf run.finalState) = true :=
    continuing
  have hc := continuingPiece_chain (Tile.Construction.Passes.Delay.StationParents.delayFrameMap f 0)
    run.mode run.parity run.finalState hs L
  have hd := bondChain_drop K _ hc
  have hmap :
      ((continuingPiece run.mode run.parity run.key 0 0 L).map
        (Tile.Construction.Passes.Delay.StationParents.delayFrameMap f 0).apply).drop K =
      Tile.Construction.Intake.DeliveryMoves.placed f
        ((SourcePiece.delayTail run deposit continuing).moves f.turn) := by
    rw [← List.map_drop]
    simp only [Tile.Construction.Intake.DeliveryMoves.placed, SourcePiece.moves,
      List.map_map]
    apply List.map_congr_left
    intro m hm
    simpa only [Position.translate,zero_add, Function.comp_apply] using
        Tile.Construction.Passes.Delay.StationParents.delayFrameMap_apply f 0 m
  change BondChain (((continuingPiece run.mode run.parity run.key 0 0 L).map
    (Tile.Construction.Passes.Delay.StationParents.delayFrameMap f 0).apply).drop K) at hd
  rw [hmap] at hd
  exact bondChain_serial _ hd

end

end Tile.Construction.Passes.Delay.ReturnParents



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.ReturnParents in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock (pos) in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Passes.Delay.StructuralRoutePrefix in
open Tile.Construction.Passes.Delay.StructuralRouteContinuation in
open Tile.Construction.Passes.Delay.Stage.J in
open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece) in
open Tile.Construction.Passes.Lift.PaintChain (BondChain Bonds MoveMap) in
open Tile.Checker.TreeStock in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Delay.StructuralRouteGeometry in
open Tile.Construction.Passes.Delay.StructuralRouteTranslate in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame delayTile) in
theorem solution :
    ∀ (run : DelayRun)
    (deposit : ∃ phase bit first final,
       run.key = .deposit phase bit first final)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (f : NativeFrame),
    Tile.Construction.Intake.DeliveryLinks.Serial
      (Tile.Construction.Intake.DeliveryMoves.placed f
        ((SourcePiece.delayTail run deposit continuing).moves f.turn)) :=
  @Tile.Construction.Passes.Delay.ReturnParents.delayTail_serial_proof
end
