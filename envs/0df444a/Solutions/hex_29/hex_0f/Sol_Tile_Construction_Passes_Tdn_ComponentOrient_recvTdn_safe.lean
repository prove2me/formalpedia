-- Prove2me | solution 1 for Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T11:43:02.630868+00:00
-- url     : https://prove2.me/submissions/2611ddec-b5a9-4d73-a8bb-4a3626f84971

import Theorems.hex_29.hex_92.Thm_Tile_Construction_Passes_Tdn_RouteOrient_inLab_shallow

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Travel.TrvStationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabelMove)

theorem endsBr_append (a c : String) (hc : EndsBr c) : EndsBr (a ++ c) := by
  unfold EndsBr at hc ⊢
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

theorem endsBr_brbr : EndsBr "]]" := by unfold EndsBr; decide

theorem endsBr_br : EndsBr "]" := by unfold EndsBr; decide

end Tile.Construction.Travel.TrvStationOrient



end

-- source: Tile.Construction.Travel.TrvComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces Phase)

open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag outRouteRL trvRoute)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove inLab)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece headPiece segsM sh)

open Tile.Construction.Travel.TrvStationOrient (strTile EndsBr endsBr_append rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir NotBr)

theorem fs_append (a c : String) (hc : c.toList.reverse[1]? ≠ some 'F')
    (hl : 2 ≤ c.toList.length) : FrameSafe (a ++ c) := by
  right
  rw [String.toList_append, List.reverse_append,
    List.getElem?_append_left (by rw [List.length_reverse]; omega)]
  exact hc

end Tile.Construction.Travel.TrvComponentOrient



end

-- source: Tile.Construction.Passes.Tdn.ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (relabel LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Probe.SpellFaithful3 (tagsN tagsR codeG codeL Shp CanonN NSN)

open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Passes.Tdn.StationOrient (RecvN)

open Tile.Construction.Passes.Tdn.RouteOrient (RecvTR inLab_shallow)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem spellN_endsBr (j : Pass) (p b : Bool) (l : LL) (hl : l ≠ .missing) :
    EndsBr (spellN j p b l) := by
  cases l with
  | missing => exact absurd rfl hl
  | shear l k =>
    dsimp only [spellN, Tile.Construction.Passes.Tdn.Core.shearSpelling]
    apply endsBr_append; exact endsBr_br
  | guide g =>
    cases g <;>
    · dsimp only [spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Core.guideIn,
        Tile.Construction.Passes.Tdn.Core.guideEdge, Tile.Construction.Passes.Tdn.Core.guideFork]
      apply endsBr_append; exact endsBr_br
  | reset =>
    dsimp only [spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Core.resetStart]
    apply endsBr_append; exact endsBr_br
  | bridge k o =>
    dsimp only [spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Station.bridgeLab]
    apply endsBr_append; exact endsBr_brbr
  | _ =>
    dsimp only [spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Core.lo,
      Tile.Construction.Passes.Tdn.Core.northBase, Tile.Construction.Passes.Tdn.Station.localLab,
      Tile.Construction.Passes.Tdn.Station.transitionLab, Tile.Construction.Passes.Tdn.Station.sa,
      Tile.Construction.Passes.Tdn.Station.baseLab]
    apply endsBr_append; exact endsBr_brbr

theorem station_endsBr (γ : GLab) (hγ : CanonN γ = true) : EndsBr (spellG γ) := by
  rcases γ with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · by_cases hm : l = .missing
    · subst hm; exact absurd hγ (Bool.eq_false_iff.mp rfl)
    · exact spellN_endsBr j p false l hm
  · by_cases hm : l = .missing
    · subst hm; exact absurd hγ (Bool.eq_false_iff.mp rfl)
    · exact spellN_endsBr j p b l hm

theorem keyed_fs (j : Pass) (base : String) :
    FrameSafe (Tile.Construction.Passes.Tdn.Route.keyed j base) := by
  unfold Tile.Construction.Passes.Tdn.Route.keyed
  apply fs_append
  · fin_cases j <;> decide
  · fin_cases j <;> decide

theorem route_fs (j : Pass) (p : Bool) (l : LR) (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    FrameSafe (spellT j p l) := by
  cases l with
  | resetStart =>
    left
    dsimp only [spellT, Tile.Construction.Passes.Tdn.Core.resetStart]
    apply endsBr_append; exact endsBr_br
  | launch =>
    left
    change EndsBr (Tile.Construction.Passes.Tdn.Core.nextLaunch j p)
    unfold Tile.Construction.Passes.Tdn.Core.nextLaunch
    split
    · dsimp only [Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase]
      apply endsBr_append; exact endsBr_brbr
    · dsimp only [Tile.Construction.Passes.Tdn.Core.q6serLaunch,
        Tile.Construction.Passes.Tdn.Core.northBase]
      apply endsBr_append; exact endsBr_brbr
  | shear l' k =>
    left
    dsimp only [spellT, Tile.Construction.Passes.Tdn.Core.shearSpelling]
    apply endsBr_append; exact endsBr_br
  | missing => exact (hl : False).elim
  | _ => exact keyed_fs j _

theorem recvTdn_safe_proof : Safe RecvTdn := by
  rintro L d (⟨γ, hγ, rfl, -⟩ | ⟨j, p, en, hen, rfl, -⟩)
  · exact Or.inl (station_endsBr γ hγ)
  · exact route_fs j p _ (inLab_shallow en hen)

end Tile.Construction.Passes.Tdn.ComponentOrient



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Tdn in
open Tile.Construction.Passes.Tdn.ComponentOrient in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Tdn.Core (Pass) in
open Tile.Construction.Passes.Lift.Lift1J (relabel LL) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG) in
open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT) in
open Tile.Construction.Probe.SpellFaithful3 (tagsN tagsR codeG codeL Shp CanonN NSN) in
open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT) in
open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe) in
open Tile.Construction.Passes.Tdn.StationOrient (RecvN) in
open Tile.Construction.Passes.Tdn.RouteOrient (RecvTR) in
open Tile.Construction.Travel.TrvStationOrient (EndsBr) in
open Tile.Construction.Travel.TrvComponentOrient (FrameSafe) in
theorem solution :
    Safe RecvTdn :=
  @Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe_proof
end
