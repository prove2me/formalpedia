-- Prove2me | Definitions.hex_02.hex_ee.Def_Tile_Construction_Passes_Delay_StationRegistration
-- name    : Tile_Construction_Passes_Delay_StationRegistration
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:29:08.10072+00:00
-- url     : https://prove2.me/theorems/02ee63c0-2d76-5ab6-8663-da759e0f3030
-- title:
--   Tile.Construction.Passes.Delay.StationRegistration
-- statement:
--   Registration of the original DELAY station. Native north/guide.
--
--   Definition layer of module `Tile.Construction.Passes.Delay.StationRegistration` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/StationRegistration.lean

import Definitions.hex_13.hex_7b.Def_Tile_Construction_Passes_Delay_DepositCatalogForeign
import Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- Exactly the two source constructors of private station wires. -/
def StationWire : Label → Prop
  | .north .. | .guide .. => True
  | _ => False

/-- Real external LO3 senders are retained; their receiving zm case is
already covered by the checked full-star launch fibre. -/
abbrev NotLaunch (g : Label) : Prop :=
  ∀mu p s,g≠.north mu (.lo p s 3)

def Away (s : String) : Prop :=
  ∀g,StationWire g→NotLaunch g→∀r j : Fin 4,
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g
        r≠Tile.Construction.Labels.SourceSpell.frame s j

abbrev TileAway (t : PhysicalTile 3 String) : Prop :=∀e l,t e=some l→Away l

theorem query_frame (g : Label) (wire : StationWire g) (r : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g
        r=Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Passes.Delay.Spelling.spell
        g) r := by
  cases g with
  | north mu port | guide mu p state port =>
    simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
        Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.F0DelayTagged.taggedSpell]
    change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4)+r)=_
    rw [zero_add]
    exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame _ r
  | _ => cases wire

/-- Literal heads of the original station serializer, before arbitrary
state/transition/index/mode/frame suffixes. LO/LN and guide heads retain
the DLY field that distinguishes their genuine shared prefixes. -/
def heads : List String :=
  ["c43-r1-north[north17[base,lo[e,e:kDLY.","c43-r1-north[north17[base,lo[o,o:kDLY.",
   "c43-r1-north[north17[base,ln[e,e:kDLY.","c43-r1-north[north17[base,ln[o,o:kDLY.",
   "c43-r1-north[north17[base,bi[","c43-r1-north[north17[base,cp[",
   "c43-r1-north[north17[base,branch[","c43-r1-north[north17[base,q[",
   "c43-r1-north[north17[base,d[","c43-r1-north[north17[base,sa[",
   "c43-r1-north[north17[base,store[","c43-r1-north[north17[base,np[",
   "c43-r1-north[north17[base,even-jog[","c43-r1-north[north17[base,even-drop[",
   "c43-r1-north[north17[base,odd-repair[","c43-r1-north[north17[base,return[",
   "c43-r1-north[north17[bridge,",
   "c43-r1-guide-in[e,DLY.","c43-r1-guide-in[o,DLY.",
   "c43-r1-edge[guide,e,DLY.","c43-r1-edge[guide,o,DLY.",
   "c43-r1-guide-fork[e,DLY.","c43-r1-guide-fork[o,DLY."]

def AvoidAt (s : String) (n : Nat) (c : Char) : Prop :=
  ∃d,d≠c ∧ s.toList[n]?=some d

theorem avoid_append {s : String} (t : String) {n : Nat} {c : Char}
    (h : AvoidAt s n c) : AvoidAt (s++t) n c := by
  obtain ⟨d,hd,he⟩:=h
  exact ⟨d,hd,Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append s t n d he⟩

theorem apart_of_char (s : String) (n : Nat) (c : Char)
    (hq : ∀g,StationWire g→AvoidAt (Tile.Construction.Passes.Delay.Spelling.spell g) n c)
    (hs : s.toList[n]?=some c) : Away s := by
  intro g wire launch r j he
  obtain ⟨d,hd,hg⟩:=hq g wire
  have h1:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ r n d hg
  have h2:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ j n c hs
  rw [query_frame g wire r] at he
  rw [he,h2] at h1
  exact hd (Option.some.inj h1.symm)

theorem apart_namespace (s : String) (c : Char) (hn : c≠'n') (hg : c≠'g') (he : c≠'e')
    (hs : s.toList[7]?=some c) : Away s := by
  apply apart_of_char s 7 c _ hs
  intro g wire
  cases g with
  | north mu port =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.spell]
    repeat apply avoid_append
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase]
    all_goals repeat apply avoid_append
    all_goals exact ⟨'n',Ne.symm hn,by decide⟩
  | guide mu p s port =>
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell]
    all_goals repeat apply avoid_append
    all_goals first | exact ⟨'g',Ne.symm hg,by decide⟩ | exact ⟨'e',Ne.symm he,by decide⟩
  | _ => cases wire

theorem edge_namespace_apart (s : String) (c : Char)
    (hn : c≠'n') (hi : c≠'i') (hu : c≠'u') (hf : c≠'f')
    (hs : s.toList[13]?=some c) : Away s := by
  apply apart_of_char s 13 c _ hs
  intro g wire
  cases g with
  | north mu port =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.spell]
    repeat apply avoid_append
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase]
    all_goals repeat apply avoid_append
    all_goals exact ⟨'n',Ne.symm hn,by decide⟩
  | guide mu p state port =>
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell]
    all_goals repeat apply avoid_append
    all_goals first | exact ⟨'i',Ne.symm hi,by decide⟩
                    | exact ⟨'u',Ne.symm hu,by decide⟩
                    | exact ⟨'f',Ne.symm hf,by decide⟩
  | _ => cases wire

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

abbrev stationState (run : DelayRun) (column : Fin run.word.bits.length) : DState :=
  Engine.stateAt (.delay run.initial) run.word.bits column.val

abbrev stationNative (run : DelayRun) (column : Fin run.word.bits.length) :=
  Tile.Construction.Passes.Delay.Station.stationPiece run.mode run.parity (stationState run column)
    (run.word.bits[column.val]'column.isLt)

def stationIndex (run : DelayRun) (column : Fin run.word.bits.length)
    (r : Occurrence) (source : r.source=.delayStation run column) :
        Fin (stationNative run column).length :=
  ⟨r.index.val,by
    have h:=r.index.isLt
    simpa only [source,SourcePiece.moves,List.length_map,stationNative,stationState] using h⟩

end

end Tile.Construction.Passes.Delay.StationRegistration


