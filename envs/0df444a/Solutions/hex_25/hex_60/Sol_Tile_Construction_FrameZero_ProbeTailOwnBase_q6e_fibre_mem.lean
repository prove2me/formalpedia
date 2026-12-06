-- Prove2me | solution 1 for Tile.Construction.FrameZero.ProbeTailOwnBase.q6e_fibre_mem
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:04:19.131392+00:00
-- url     : https://prove2.me/submissions/784263ea-4ccf-41f5-9cc7-26ed5dcdfe3d

import Definitions.hex_47.hex_f7.Def_Tile_Construction_FrameZero_ProbeTailOwnBase
import Definitions.hex_ce.hex_d8.Def_Tile_Construction_Prefix_Lo3PrefixEven
import Definitions.hex_52.hex_2a.Def_Tile_Construction_FrameZero_DropSourceInvariants_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

@[simp] theorem family_stock : R.family.stock = R.stock :=
    Tile.Construction.Family.Family.stock_ofFinset R.stock

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Family.OwnedSpellInjChars
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

theorem paritySpell_eq (p : Parity) : paritySpell p = String.ofList (parityChars p) := by
  cases p <;> rfl

theorem bitSpell_eq (b : Bool) : bitSpell b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem toString_eq (n : Nat) : toString n = String.ofList (natChars n) := (rfl)

theorem bitsCode_eq : ∀ w : List Bool, bitsCode w = String.ofList (bitsChars w)
  | [] => by rfl
  | false :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl
  | true :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl

theorem sourceName_eq (s : State) : sourceName s = String.ofList (nameChars s) := by
  cases s with
  | head => rfl
  | bad => rfl
  | done => rfl
  | d0 p =>
      change "Q6SER.D0.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'D', '0', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | d1 p =>
      change "Q6SER.D1.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'D', '1', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | mark p =>
      change "Q6SER.MARK.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'M', 'A', 'R', 'K', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | a i saved p =>
      change "Q6SER.A." ++ toString (i.val + 1) ++ "." ++ bitSpell saved ++ ".p" ++
          bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'A', '.'] ++ natChars (i.val + 1) ++ ['.'] ++
          boolChars saved ++ ['.', 'p'] ++ bitsChars p.1)
      repeat rewrite [String.ofList_append]
      rewrite [toString_eq, bitSpell_eq, bitsCode_eq]
      rfl
  | b i p =>
      change "Q6SER.B." ++ toString (i.val + 1) ++ ".0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'B', '.'] ++ natChars (i.val + 1) ++ ['.', '0', '.', 'p'] ++
          bitsChars p.1)
      repeat rewrite [String.ofList_append]
      rewrite [toString_eq, bitsCode_eq]
      rfl
  | body p =>
      change "Q6SER.BODY.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'B', 'O', 'D', 'Y', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | probe p =>
      change "Q6SER.P.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'P', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | ending p =>
      change "Q6SER.E.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'E', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl

theorem stateSpell_eq (p : Parity) (s : State) :
    stateSpell p s = String.ofList (stateChars p s) := by
  unfold stateSpell stateChars
  rewrite [String.ofList_append, String.ofList_append, paritySpell_eq, sourceName_eq]
  rfl

theorem transitionSpell_eq (tr : Transition) :
    transitionSpell tr = String.ofList (transitionChars tr) := by
  unfold transitionSpell transitionChars
  ((
      
          ((repeat rewrite [String.ofList_append]);
           (repeat rewrite [paritySpell_eq]);
           (repeat rewrite [bitSpell_eq]);
           (repeat rewrite [stateSpell_eq]);
           (repeat rewrite [sourceName_eq]);
           (repeat rewrite [toString_eq]);
           rfl)))

theorem northPortSpell_eq (port : NorthPort) :
    northPortSpell port = String.ofList (northPortChars port) := by
  cases port with
  | store tr edge =>
      cases edge <;>
        (dsimp only [northPortSpell, northPortChars, northBase, northBaseChars, storeEdgeChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq]
         rfl)
  | bridge tr number outgoing =>
      cases outgoing <;>
        (dsimp only [northPortSpell, northPortChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq, toString_eq]
         rfl)
  | lo p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | ln p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | bi p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | cp p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | branch p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | q p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | d p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | sa p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | northPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenJog tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenDrop tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | oddRepair tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | returnPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl

theorem guidePortSpell_eq (p : Parity) (s : State) (g : GuidePort) :
    guidePortSpell p s g = String.ofList (guidePortChars p s g) := by
  cases g with
  | entrance =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | edge i =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | fork =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))

theorem resetKeySpell_eq (k : ResetKey) :
    resetKeySpell k = String.ofList (resetKeyChars k) := by
  cases k with
  | complete => rfl
  | dormant s =>
      dsimp only [resetKeySpell, resetKeyChars]
      rewrite [String.ofList_append, sourceName_eq]
      rfl

/-- **The source spelling is `String.ofList` of its character form**, for every typed
station label. Symbolic: recursion on the `downDown` wrapper, constructor cases otherwise;
no label, state or index is enumerated. Each `change` exposes one branch of the recursive
`labelSpell` without generating its equation lemmas. -/
theorem labelSpell_eq : ∀ l : Label, labelSpell l = String.ofList (labelChars l)
  | .north g => northPortSpell_eq g
  | .downDown g => by
      change "z9-down[z9-down[" ++ labelSpell g ++ "]]" =
        String.ofList (['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ labelChars g ++ [']', ']'])
      rewrite [String.ofList_append, String.ofList_append, labelSpell_eq g]
      rfl
  | .entryRoute => by rfl
  | .guide p s port => guidePortSpell_eq p s port
  | .resetStart p key => by
      change "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '['] ++ parityChars p ++ [','] ++
          resetKeyChars key ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleIn p s b => by
      change "c43-r1-Q6SER-double-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'i', 'n', '['] ++ parityChars p ++ [','] ++
          nameChars s ++ [','] ++ boolChars b ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleOut p s b => by
      change "c43-r1-Q6SER-double-out[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'o', 'u', 't', '['] ++ parityChars p ++ [','] ++
          nameChars s ++ [','] ++ boolChars b ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleEdge p s b i => by
      change "c43-r1-edge[Q6SER,double-store," ++ paritySpell p ++ "," ++ sourceName s ++
          "," ++ bitSpell b ++ "," ++ toString i.val ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'd', 'o', 'u', 'b', 'l', 'e', '-', 's', 't', 'o', 'r', 'e', ','] ++ parityChars p ++
          [','] ++ nameChars s ++ [','] ++ boolChars b ++ [','] ++
          natChars i.val ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .markIn p s => by
      change "c43-r1-Q6SEAL-mark[" ++ guidePortSpell p s GuidePort.entrance ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'm', 'a', 'r', 'k', '['] ++
          guidePortChars p s GuidePort.entrance ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .markEdge p s i => by
      change "c43-r1-edge[Q6SEAL,mark," ++ guidePortSpell p s GuidePort.entrance ++ "," ++
          toString i ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'A', 'L', ',', 'm', 'a', 'r', 'k', ','] ++
          guidePortChars p s GuidePort.entrance ++ [','] ++ natChars i ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .backwriteIn => by rfl
  | .backwriteEdge i => by
      change "c43-r1-edge[Q6SER,backwrite,o," ++ toString i.val ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'b', 'a', 'c', 'k', 'w', 'r', 'i', 't', 'e', ',', 'o', ','] ++ natChars i.val ++
          [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .backwriteResume => by rfl

end Tile.Construction.Family.OwnedSpellInjChars



end

-- source: Tile.Construction.Prefix.PrefixeTypedEven
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedEven

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.Guide (guidePiece guideTile)

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail (markerPiece markerTile markerIncoming markerOutgoing)

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

theorem mem_ite_nil {α : Type} {c : Prop} [Decidable c] {x : α} {L : List α}
    (h : x ∈ if c then L else []) : x ∈ L := by
  split_ifs at h
  · exact h
  · cases h

/-- The three label shapes of the repaired even BACKWRITE detour.  The predicate is a variable,
so that the case dispatch compares label terms only and never unfolds a spelling. -/
theorem detour_cases (P : String → Prop) (hin : P Tile.Construction.Prefix.EvenStation.backwriteIn)
    (hres : P Tile.Construction.Prefix.EvenStation.backwriteResume)
    (hedge : ∀ k, P (Tile.Construction.Prefix.EvenStation.backwriteEdge k))
    (i : Fin Tile.Construction.Prefix.EvenStation.detour.length) (e : Direction 3)
    (ℓ : String) (h : Tile.Construction.Prefix.EvenStation.detourTile i e = some ℓ) : P ℓ := by
  unfold Tile.Construction.Prefix.EvenStation.detourTile at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (have he := Option.some.inj h
       subst he
       first
         | exact hin
         | exact hres
         | exact hedge _)

end Tile.Construction.Prefix.PrefixeTypedEven



end

-- source: Tile.Construction.Prefix.PrefixeTypedFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- The four typed components of the source union. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock ↔
      t ∈ Tile.Construction.Prefix.EvenStation.family.stock ∨
      t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock := by
  simp only [Tile.Construction.Prefix.Lo3PrefixEven.sourceBase,
      Tile.Construction.Family.Family.stock_union, Finset.mem_union]

end Tile.Construction.Prefix.PrefixeTypedFamily



end

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- A separating stem followed by anything is outside the namespace. -/
theorem not_headIn_of_sep {H : List String} {p rest : String} (hp : Sep p H) :
    ¬ HeadIn H (p ++ rest) := by
  rintro ⟨h, hh, hpre⟩
  obtain ⟨hD1, hD2⟩ := hp h hh
  rw [String.toList_append] at hpre
  have hp1 : p.toList <+: p.toList ++ rest.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hpre hp1 with h' | h'
  · exact hD2 h'
  · exact hD1 h'

/-- A separating literal is itself outside the namespace. -/
theorem not_headIn_lit {H : List String} {ℓ : String} (h : Sep ℓ H) : ¬ HeadIn H ℓ := by
  have := not_headIn_of_sep (rest := "") h
  rwa [String.append_empty] at this

end Tile.Construction.Family.ProbeTailOwnStrings



end

-- source: Tile.Construction.FrameZero.ProbeTailOwnBase
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnBase

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Construction.FrameZero.ProbeTailOwnFibre (ClassShaped)

/-- The PROBE heads are the grammar heads: the one comparison of the literal list with its
grammar. -/
theorem HProbe_toList : HProbe.map String.toList =
    Tile.Construction.Prefix.NorthStationHeads.HProbeL := by
  decide +kernel

theorem HP5c_eq_lit : HP5c = HP5cL := by decide +kernel

/-- The character lists of the class heads are `HP5c`. -/
theorem HP5c_eq : HP5.map String.toList = HP5c := by
  rw [HP5, List.map_append, HProbe_toList, HP5c]

/-- The character list of a class head is in `HP5c`. -/
theorem mem_HP5c {s : String} (hs : s ∈ HP5) : s.toList ∈ HP5c := by
  rw [← HP5c_eq]
  exact List.mem_map.mpr ⟨s, hs, rfl⟩

/-- A label whose character list no head is a prefix of is outside the class. -/
theorem not_cls_list {ℓ : String} {L : List Char} (hl : ℓ.toList = L)
    (h : HP5c.all (fun c => !c.isPrefixOf L) = true) : ¬ P5Cls ℓ := by
  rintro ⟨hd, hmem, hpre⟩
  have h1 := List.all_eq_true.mp h hd.toList (mem_HP5c hmem)
  rw [hl] at hpre
  rw [List.isPrefixOf_iff_prefix.mpr hpre] at h1
  simp at h1

/-- The same for a label given by its character list. -/
theorem not_cls_ofList {L : List Char} (h : HP5c.all (fun c => !c.isPrefixOf L) = true) :
    ¬ P5Cls (String.ofList L) :=
  not_cls_list String.toList_ofList h

/-- The same for a closed label: the kernel reads its own characters. -/
theorem not_cls_str {ℓ : String} (h : HP5c.all (fun c => !c.isPrefixOf ℓ.toList) = true) :
    ¬ P5Cls ℓ :=
  not_cls_list rfl h

/-- A stem prefix-incomparable with every head separates, whatever follows it. -/
theorem not_cls_append {a b : String}
    (h : HP5c.all (fun c => !c.isPrefixOf a.toList && !a.toList.isPrefixOf c) = true) :
    ¬ P5Cls (a ++ b) := by
  rintro ⟨hd, hmem, hpre⟩
  have h1 := List.all_eq_true.mp h hd.toList (mem_HP5c hmem)
  rw [String.toList_append] at hpre
  rcases List.prefix_or_prefix_of_prefix hpre (List.prefix_append a.toList b.toList) with
    h' | h'
  · rw [List.isPrefixOf_iff_prefix.mpr h'] at h1
    simp at h1
  · rw [List.isPrefixOf_iff_prefix.mpr h'] at h1
    simp at h1

section Q6SER

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- Every Q6SER state name begins with `Q6SER.`, at the character level. -/
theorem q6_nameChars_stem (s : State) :
    ∃ r : List Char, Tile.Construction.Family.OwnedSpellInjChars.nameChars s = ['Q', '6', 'S', 'E', 'R', '.'] ++
        r := by
  cases s <;> exact ⟨_, rfl⟩

/-- The north ports: the state-name root `Q6SER.` separates. -/
theorem q6_north_off (g : NorthPort) : ¬ P5Cls (labelSpell (.north g)) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    obtain ⟨r, hr⟩ := q6_nameChars_stem s
    cases p <;> ((
                    (rewrite [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq]
                     apply not_cls_ofList
                     dsimp only [Tile.Construction.Family.OwnedSpellInjChars.labelChars,
                         Tile.Construction.Family.OwnedSpellInjChars.northPortChars,
                       Tile.Construction.Family.OwnedSpellInjChars.northBaseChars,
                           Tile.Construction.Family.OwnedSpellInjChars.stateChars,
                       Tile.Construction.Family.OwnedSpellInjChars.transitionChars,
                           Tile.Construction.Family.OwnedSpellInjChars.guidePortChars,
                       Tile.Construction.Family.OwnedSpellInjChars.resetKeyChars]
                     rewrite [Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c_eq_lit, hr]
                     rfl)))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, n⟩ := tr
    obtain ⟨r, hr⟩ := q6_nameChars_stem c
    cases p <;> ((
                    (rewrite [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq]
                     apply not_cls_ofList
                     dsimp only [Tile.Construction.Family.OwnedSpellInjChars.labelChars,
                         Tile.Construction.Family.OwnedSpellInjChars.northPortChars,
                       Tile.Construction.Family.OwnedSpellInjChars.northBaseChars,
                           Tile.Construction.Family.OwnedSpellInjChars.stateChars,
                       Tile.Construction.Family.OwnedSpellInjChars.transitionChars,
                           Tile.Construction.Family.OwnedSpellInjChars.guidePortChars,
                       Tile.Construction.Family.OwnedSpellInjChars.resetKeyChars]
                     rewrite [Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c_eq_lit, hr]
                     rfl)))

/-- The guide, reset-start, double-store and seal-mark ports: the state-name root separates. -/
theorem q6_state_off (p : Parity) (s : State) :
    (∀ port, ¬ P5Cls (labelSpell (.guide p s port))) ∧
    ¬ P5Cls (labelSpell (.resetStart p (.dormant s))) ∧
    (∀ b, ¬ P5Cls (labelSpell (.doubleIn p s b))) ∧
    (∀ b, ¬ P5Cls (labelSpell (.doubleOut p s b))) ∧
    (∀ b i, ¬ P5Cls (labelSpell (.doubleEdge p s b i))) ∧
    ¬ P5Cls (labelSpell (.markIn p s)) ∧
    (∀ i, ¬ P5Cls (labelSpell (.markEdge p s i))) := by
  obtain ⟨r, hr⟩ := q6_nameChars_stem s
  refine ⟨fun port => ?_, ?_, fun b => ?_, fun b => ?_, fun b i => ?_, ?_, fun i => ?_⟩
  · cases p <;> cases port <;> ((
                                   (rewrite [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq]
                                    apply not_cls_ofList
                                    dsimp only [Tile.Construction.Family.OwnedSpellInjChars.labelChars,
                                        Tile.Construction.Family.OwnedSpellInjChars.northPortChars,
                                      Tile.Construction.Family.OwnedSpellInjChars.northBaseChars,
                                          Tile.Construction.Family.OwnedSpellInjChars.stateChars,
                                      Tile.Construction.Family.OwnedSpellInjChars.transitionChars,
                                          Tile.Construction.Family.OwnedSpellInjChars.guidePortChars,
                                      Tile.Construction.Family.OwnedSpellInjChars.resetKeyChars]
                                    rewrite [Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c_eq_lit, hr]
                                    rfl)))
  all_goals (cases p <;> ((
                             (rewrite [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq]
                              apply not_cls_ofList
                              dsimp only [Tile.Construction.Family.OwnedSpellInjChars.labelChars,
                                  Tile.Construction.Family.OwnedSpellInjChars.northPortChars,
                                Tile.Construction.Family.OwnedSpellInjChars.northBaseChars,
                                    Tile.Construction.Family.OwnedSpellInjChars.stateChars,
                                Tile.Construction.Family.OwnedSpellInjChars.transitionChars,
                                    Tile.Construction.Family.OwnedSpellInjChars.guidePortChars,
                                Tile.Construction.Family.OwnedSpellInjChars.resetKeyChars]
                              rewrite [Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c_eq_lit, hr]
                              rfl))))

/-- **No Q6SER typed label is in the P5 class**, at either parity: the state-name root
`Q6SER.` (or a private Q6SER namespace) separates. -/
theorem q6_label_off (l : Label) : ¬ P5Cls (labelSpell l) := by
  cases l with
  | north g => exact q6_north_off g
  | downDown g => ((
                      (rewrite [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq]
                       exact not_cls_ofList (by rewrite [Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c_eq_lit]; rfl))))
  | entryRoute => ((
                      (rewrite [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq]
                       exact not_cls_ofList (by rewrite [Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c_eq_lit]; rfl))))
  | guide p s port => exact (q6_state_off p s).1 port
  | resetStart p key =>
    cases key with
    | complete => cases p <;> ((
                                  (rewrite [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq]
                                   exact not_cls_ofList (by rewrite [Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c_eq_lit]; rfl))))
    | dormant s => exact (q6_state_off p s).2.1
  | doubleIn p s b => exact (q6_state_off p s).2.2.1 b
  | doubleOut p s b => exact (q6_state_off p s).2.2.2.1 b
  | doubleEdge p s b i => exact (q6_state_off p s).2.2.2.2.1 b i
  | markIn p s => exact (q6_state_off p s).2.2.2.2.2.1
  | markEdge p s i => exact (q6_state_off p s).2.2.2.2.2.2 i
  | backwriteIn | backwriteResume => ((
                                         (rewrite [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq]
                                          exact not_cls_ofList (by rewrite [Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c_eq_lit]; rfl))))
  | backwriteEdge i => ((
                           (rewrite [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq]
                            exact not_cls_ofList (by rewrite [Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c_eq_lit]; rfl))))

end Q6SER

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

section WorkingReset

open Tile.Construction.Prefix.WorkingReset

end WorkingReset

section Even

open Tile.Construction.Prefix.EvenStation

theorem backwriteIn_off : ¬ P5Cls backwriteIn := by
  unfold backwriteIn
  ((
      (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (
          ((try simp only [← String.append_assoc, String.reduceAppend])
           (try simp only [String.append_assoc])
           first
             | (exact not_headIn_lit (by decide))
             | (apply not_headIn_of_sep; decide))))))

theorem backwriteResume_off : ¬ P5Cls backwriteResume := by
  unfold backwriteResume
  ((
      (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (
          ((try simp only [← String.append_assoc, String.reduceAppend])
           (try simp only [String.append_assoc])
           first
             | (exact not_headIn_lit (by decide))
             | (apply not_headIn_of_sep; decide))))))

theorem backwriteEdge_off (i : Nat) : ¬ P5Cls (backwriteEdge i) := by
  dsimp only [backwriteEdge]
  ((
      (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (
          ((try simp only [← String.append_assoc, String.reduceAppend])
           (try simp only [String.append_assoc])
           first
             | (exact not_headIn_lit (by decide))
             | (apply not_headIn_of_sep; decide))))))

theorem evenSpell_off (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) : ¬ P5Cls
    (evenSpell l) := by
  cases l
  case backwriteIn => exact backwriteIn_off
  case backwriteResume => exact backwriteResume_off
  all_goals exact q6_label_off _

theorem spellTile_off (t : PhysicalTile 3 Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (e : Direction 3)
    (ℓ : String) (h : spellTile t e = some ℓ) : ¬ P5Cls ℓ := by
  obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact evenSpell_off l

/-- No face label of an even station piece is in the class (the walk of
`Tile.Construction.Prefix.EvenSourceLabels.stationPiece_shaped`). -/
theorem stationPiece_off (s : Tile.Construction.Prefix.State.State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (hm : (q, t) ∈ stationPiece s b)
    (e : Direction 3) (ℓ : String) (h : t e = some ℓ) : ¬ P5Cls ℓ := by
  simp only [stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0, t0⟩, -, he⟩ := List.mem_map.mp hm
    cases he
    exact spellTile_off t0 e ℓ h
  · obtain ⟨i, -, he⟩ := List.mem_map.mp (Tile.Construction.Prefix.PrefixeTypedEven.mem_ite_nil hm)
    cases he
    exact Tile.Construction.Prefix.PrefixeTypedEven.detour_cases (fun ℓ => ¬ P5Cls ℓ)
        backwriteIn_off
      backwriteResume_off backwriteEdge_off i e ℓ h
  · obtain ⟨⟨q0, t0⟩, -, he⟩ := List.mem_map.mp hm
    cases he
    exact spellTile_off t0 e ℓ h

/-- **The even station** presents no class label. -/
theorem even_off : Off Tile.Construction.Prefix.EvenStation.family := by
  intro t ht e ℓ h
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨i, rfl⟩ := ht
  let cell := (stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ stationPiece i.1.1 i.1.2 := List.getElem_mem i.2.isLt
  exact stationPiece_off i.1.1 i.1.2 cell.1 cell.2 hm e ℓ h

end Even

theorem evenSeal_port_off (p : Tile.Construction.Prefix.SealLN.Port) (hp : p ≠ .launch) :
    ¬ P5Cls (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) := by
  cases p
  case launch => exact absurd rfl hp
  case edge ph i =>
    dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell]
    simp only [String.append_assoc]
    exact not_cls_append (by rfl)
  all_goals exact not_cls_str (by rfl)

/-- **The even seal**: a class label on a retained seal tile is the launch, on `zp`. -/
theorem evenSeal_face (τ : PhysicalTile 3 String)
    (hτ : τ ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock)
    (e : Direction 3) (l : String) (h : τ e = some l) (hc : P5Cls l) :
    e = zp ∧ l = evenLaunch := by
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hτ
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r e).map
      Tile.Construction.Prefix.Lo3PrefixEven.sealSpell =
    some l at h
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  by_cases hl : m = .launch
  · subst hl
    refine ⟨?_, rfl⟩
    cases r with
    | cap i =>
      simp only [Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces,
          Tile.Construction.Prefix.SealLN.serialTile] at hm
      split_ifs at hm <;> simp only [Option.some.injEq] at hm
      all_goals first
        | assumption
        | (cases hm)
    | west i =>
      simp only [Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces,
          Tile.Construction.Prefix.SealLN.serialTile] at hm
      split_ifs at hm <;> simp only [Option.some.injEq] at hm
      all_goals first
        | assumption
        | (cases hm)
    | head i =>
      simp only [Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces,
          Tile.Construction.Prefix.SealLN.serialTile] at hm
      split_ifs at hm <;> simp only [Option.some.injEq] at hm
      all_goals first
        | assumption
        | (cases hm)
    | fork =>
      simp only [Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces,
          Tile.Construction.Prefix.SealLN.forkTile] at hm
      split_ifs at hm <;> cases hm
  · exact absurd hc (evenSeal_port_off m hl)

/-- **A frame-zero receiver of a class label in the structural Q6E source is a PROBE station or
reset tile, or an even seal tile at the launch label on `zp`.** -/
theorem q6e_fibre_mem_proof (d : Direction 3) (ℓ : String) (hℓ : P5Cls ℓ)
    (x : PhysicalTile 3 String) (hx : x ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.fibre d
        (some ℓ)) :
    x ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      x ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock ∨
      (x ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock ∧ d = zp ∧ ℓ = evenLaunch) := by
  obtain ⟨hx, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hx
  rcases (Tile.Construction.Prefix.PrefixeTypedFamily.mem_base_stock x).mp hx with
      he | hs | hps | hpr
  · exact absurd hℓ (even_off x he d ℓ hd)
  · obtain ⟨rfl, rfl⟩ := evenSeal_face x hs d ℓ hd hℓ
    exact Or.inr (Or.inr ⟨hs, rfl, rfl⟩)
  · exact Or.inl hps
  · exact Or.inr (Or.inl hpr)

end Tile.Construction.FrameZero.ProbeTailOwnBase



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.FrameZero in
open Tile.Construction.FrameZero.ProbeTailOwnBase in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp) in
open Tile.Construction.Family.ProbeTailOwnStrings in
open Tile.Construction.FrameZero.ProbeTailOwnClass in
open Tile.Construction.FrameZero.ProbeTailOwnFibre (ClassShaped) in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Spelling in
open Tile.Construction.Prefix.DropSource in
open Tile.Construction.Prefix.WorkingReset in
open Tile.Construction.Prefix.EvenStation in
theorem solution :
    ∀ (d : Direction 3) (ℓ : String) (hℓ : P5Cls ℓ)
    (x : PhysicalTile 3 String) (hx : x ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.fibre d
        (some ℓ)),
    x ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      x ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock ∨
      (x ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock ∧ d = zp ∧ ℓ = evenLaunch) :=
  @Tile.Construction.FrameZero.ProbeTailOwnBase.q6e_fibre_mem_proof
end
