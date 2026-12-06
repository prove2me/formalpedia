-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.DepositRepairFibres.travel_gate_fibre
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:28:36.057814+00:00
-- url     : https://prove2.me/submissions/5af6392b-1640-40e4-b3be-978f2a6b024b

import Definitions.hex_21.hex_5b.Def_Tile_Construction_Passes_Delay_TrvStationExclusion
import Theorems.hex_0a.hex_73.Thm_Tile_Construction_Passes_Delay_DepositProbeTailBoundary_oldFork_faces
import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Theorems.hex_3a.hex_44.Thm_Tile_Construction_Passes_Delay_DepositSignature_noAt_taggedSpell
import Theorems.hex_2b.hex_23.Thm_Tile_Construction_Passes_Delay_DepositOldBoundary_F_gate_fibre
import Theorems.hex_c2.hex_e8.Thm_Tile_Construction_Passes_Delay_DepositOldBoundary_nonF_foreign
import Theorems.hex_33.hex_23.Thm_Tile_Construction_FrameZero_ApexSeamRepair_oldFork_mem_r5Inventory

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Labels.SourceLabelGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SourceLabelGrammar

open Tile.Construction.Labels.SourceSpell (frame side)

theorem fin_four_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

@[simp] theorem frame_zero (a : String) : frame a 0 = a := by
  simp [frame, Tile.Construction.Labels.SourceSpell.suffix]

theorem frame_injective (j : Fin 4) : Function.Injective (fun a => frame a j) := by
  intro a b h
  exact (String.append_left_inj _).mp h

theorem lastChar_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    lastChar (frame a j) = some (digit j) := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem digit_injective {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0)
    (h : digit j = digit k) : j = k := by
  ((rcases fin_four_cases j with h | h | h | h <;> subst j)) <;> ((rcases fin_four_cases k with h | h | h | h <;> subst k))
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hk |
    exact absurd h (by decide)

theorem Closed.unframed {a : String} (ha : Closed a) : Unframed a := by
  intro j hj b h
  have hd : some (digit j) = some ']' := by
    rw [← lastChar_frame hj, ← h]
    exact ha
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals exact absurd hd (by decide)

/-- This extends frame uniqueness beyond the Closed/side-zero-shaped restriction. -/
theorem frame_eq_of_unframed {j k : Fin 4} {a b : String}
    (ha : Unframed a) (hb : Unframed b) (h : frame a j = frame b k) :
    j = k ∧ a = b := by
  by_cases hjk : j = k
  · subst k
    exact ⟨rfl, frame_injective j h⟩
  · exfalso
    by_cases hj : j = 0
    · subst j
      have hk : k ≠ 0 := fun hk => hjk hk.symm
      rw [frame_zero] at h
      exact ha k hk b h
    · by_cases hk : k = 0
      · subst k
        rw [frame_zero] at h
        exact hb j hj a h.symm
      · have hd : some (digit j) = some (digit k) := by
          rw [← lastChar_frame hj, ← lastChar_frame hk, h]
        exact hjk (digit_injective hj hk (Option.some.inj hd))

end Tile.Construction.Labels.SourceLabelGrammar



end

-- source: Tile.Construction.Travel.TrvControl
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvKey

@[simp] theorem stateName_initial_D : stateName (initial .D) = .header .D := by decide

@[simp] theorem stateName_initial_T : stateName (initial .T) = .header .T := by decide

end Tile.Construction.Travel.TrvControl



end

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

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {I : Tile.Construction.Family.Inventory Label} {e : Direction 3}
    {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ I.fibre e p ↔ t ∈ I.stock ∧ t e = p :=
  Finset.mem_filter

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.Frames
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace FrameAction

variable {Label : Type}

/-- On a frame-0 tile the standard rotation is the side tile: turned by `ρ^k`, every
label tagged `k` (`PassDriverReturnSides.sideTile`). -/
theorem standard_rotateTile_tag0 (Label₀ : Type) (k : Fin 4) (t : PhysicalTile 3 Label₀) :
    (standard Label₀).rotateTile k (GlueLift.liftTile (tag0 Label₀) t) =
      GlueLift.liftTile (fun l => (l, k))
        (Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow k.val) t) := by
  have h0 : ∀ j : Fin 4, (0 : Fin 4) + j = j := by decide
  funext d
  simp only [rotateTile_apply, standard_rotDir_symm_apply, standard_rotLabel,
    GlueLift.liftTile_apply, Tile.ATAM.rotateTile, Option.map_map]
  congr 1
  funext l
  simp [tagAdd, tag0, h0]

end FrameAction

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem stock_frame (A : FrameAction Label) (k : Fin 4) (F : Family Label) :
    (F.frame A k).stock = F.stock.image (A.rotateTile k) :=
  stock_map _ _

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Travel.TrvStation
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn

open Tile.Construction.Travel.TrvGuide

theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ stationFamily.stock ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3),
        (q, t) ∈ stationPiece p s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨p, s, b⟩, i⟩, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change ((stationPiece p s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨p, s, b, ((stationPiece p s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece p s b)[i.val]'i.isLt ∈ stationPiece p s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece p s b)[i.val]'i.isLt =
        (((stationPiece p s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨p, s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Tile.Construction.Family.Family.mem_stock.mpr
    refine ⟨⟨(p, s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece p s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

end Tile.Construction.Travel.TrvStation



end

-- source: Tile.Construction.Family.F0DelayTagged
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0DelayTagged

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Control

/-- Distinct mode/parity keys have distinct TRAVEL launch base spellings. -/
theorem gateBase_injective :
    Function.Injective (fun k : GateKey => gateBase k.1 k.2) := by
  intro a b h
  have hfinite : ∀ x y : GateKey,
      gateBase x.1 x.2 = gateBase y.1 y.2 → x = y := by decide
  exact hfinite a b h

end Tile.Construction.Family.F0DelayTagged



end

-- source: Tile.Construction.Travel.TrvFamily
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem mem_trvFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ trvFamily.stock ↔
      t ∈ Tile.Construction.Travel.TrvStation.stationFamily.stock ∨
      t ∈ Tile.Construction.Travel.TrvRoute.routeFamily.stock := by
  simp only [trvFamily, Tile.Construction.Family.Family.stock_union, Finset.mem_union]

end Tile.Construction.Travel.TrvFamily



end

-- source: Tile.Construction.FrameZero.ApexSeamCatalog
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- Repaired receiver fibres, from the old ones. -/
theorem mem_seamFibre_iff (I : Tile.Construction.Family.Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (t : PhysicalTile 3 String) :
    t ∈ (mapInventory seamRepairAll I).fibre e g ↔
      (t ∈ I.fibre e g ∧ ¬ Delete6 t) ∨ ∃ j p, j ≠ 2 ∧ t = seamFork j p ∧ seamFork j p e = g := by
  rw [Tile.Construction.Family.Inventory.mem_fibre, mem_seamStock_iff I hold,
      Tile.Construction.Family.Inventory.mem_fibre]
  constructor
  · rintro ⟨(⟨ht, hd⟩ | ⟨j, p, hj, rfl⟩), he⟩
    · exact Or.inl ⟨⟨ht, he⟩, hd⟩
    · exact Or.inr ⟨j, p, hj, rfl, he⟩
  · rintro (⟨⟨ht, he⟩, hd⟩ | ⟨j, p, hj, rfl, he⟩)
    · exact ⟨Or.inl ⟨ht, hd⟩, he⟩
    · exact ⟨Or.inr ⟨j, p, hj, rfl⟩, he⟩

/-- **Fibre transfer.** A fibre whose label no old or seam key carries on that face is unchanged.
This is how every existing census over other labels carries over to the repaired catalog. -/
theorem seamFibre_eq_of_faces (I : Tile.Construction.Family.Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    (mapInventory seamRepairAll I).fibre e g = I.fibre e g := by
  ext t
  rw [mem_seamFibre_iff I hold]
  constructor
  · rintro (⟨ht, -⟩ | ⟨j, p, hj, -, he⟩)
    · exact ht
    · exact absurd he (hsf j p hj)
  · intro ht
    refine Or.inl ⟨ht, fun hd => ?_⟩
    obtain ⟨j, p, hj, rfl⟩ := (delete6_iff t).mp hd
    exact hof j p hj (Tile.Construction.Family.Inventory.mem_fibre.mp ht).2

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.FrameZero.ApexSeamCatalogProduction
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- **Census transfer**: fibres away from the fork faces are unchanged. -/
theorem r5InventorySeam_fibre_eq (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    r5InventorySeam.fibre e g = Tile.Construction.Labels.Inventory.r5Inventory.fibre e g := by
    simpa only [r5InventorySeam] using
      (seamFibre_eq_of_faces Tile.Construction.Labels.Inventory.r5Inventory
        (fun j p _ => oldFork_mem_r5Inventory j p) e g hof hsf)

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Passes.Delay.DepositRepairLabels
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] oldStock oldStrings oldLengths M

/-- The first at-sign determines the normalized outer frame before any
tuple fields are parsed. This proof permits arbitrary decimal edge indices. -/
theorem render_no_at_injective (a b : String) (j k : Fin 4)
    (ha : '@' ∉ a.toList) (hb : '@' ∉ b.toList)
    (h : Tile.Construction.Family.F0DelayTagged.render (a,j) =
        Tile.Construction.Family.F0DelayTagged.render (b,k)) :
    a = b ∧ j = k := by
  by_cases hj : j.val = 0
  · by_cases hk : k.val = 0
    · refine ⟨by simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h,
        Fin.ext (by omega)⟩
    · have he : a = b ++ "@F" ++ toString k.val := by
        simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h
      exfalso
      apply ha
      rw [he]
      simp [String.toList_append]
  · by_cases hk : k.val = 0
    · have he : a ++ "@F" ++ toString j.val = b := by
        simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h
      exfalso
      apply hb
      rw [← he]
      simp [String.toList_append]
    · have hlit : "@F" = String.singleton '@' ++ "F" := by decide
      have he0 : a ++ "@F" ++ toString j.val = b ++ "@F" ++ toString k.val := by
        simpa only [Tile.Construction.Family.F0DelayTagged.render,if_neg hj,if_neg hk] using h
      rw [hlit] at he0
      have he : a ++ String.singleton '@' ++ ("F" ++ toString j.val) =
          b ++ String.singleton '@' ++ ("F" ++ toString k.val) := by
        simpa only [String.append_assoc] using he0
      obtain ⟨hab,hjk⟩ := string_separator_inj '@' _ _ _ _ ha hb he
      refine ⟨hab,Fin.ext ?_⟩
      exact Nat.repr_injective ((String.append_right_inj "F").mp hjk)

end Tile.Construction.Passes.Delay.DepositRepairLabels



end

-- source: Tile.Construction.Passes.Delay.DepositRepairStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward polyline axisSegment)

open Tile.Construction.Passes.Delay.PrefixGeometry (polyline_cleanCorners)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N

attribute [local irreducible] starInventory

theorem mem_E_iff (t : PhysicalTile 3 String) :
    t ∈ E ↔ ∃ a j i, oldTile a j i = t := by
  rw [E,Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨a,j,i⟩,h⟩
    exact ⟨a,j,i,h⟩
  · rintro ⟨a,j,i,h⟩
    exact ⟨⟨a,j,i⟩,h⟩

end Tile.Construction.Passes.Delay.DepositRepairStock



end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem frozen_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s = Tile.Construction.Labels.SourceSpell.frame s j :=
        rfl

theorem seamLabel_eq (s : Fin 4) (p : Bool) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side
          (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p)) s) 2 := rfl

/-- A finite source-head discrepancy survives both arbitrary frame suffixes. -/
theorem frame_ne_of_take (a b : String) (n : Nat)
    (ha : n ≤ a.toList.length) (hb : n ≤ b.toList.length)
    (hne : a.toList.take n ≠ b.toList.take n) (j k : Fin 4) :
    Tile.Construction.Labels.SourceSpell.frame a j ≠ Tile.Construction.Labels.SourceSpell.frame b
        k := by
  intro h
  have ht := congrArg (fun s : String => s.toList.take n) h
  simp only [Tile.Construction.Labels.SourceSpell.frame,Tile.Construction.Labels.SourceSpell.suffix,
      String.toList_append] at ht
  rw [List.take_append_of_le_length ha,List.take_append_of_le_length hb] at ht
  exact hne ht

theorem gate_ne_guide (μ : Mode) (p : Parity) (b : Bool) (j k : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase μ
        p,j) ≠
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Race.Race55Source.baseSpell
          (.guideFork b)) k := by
  rw [render_eq_frame]
  apply frame_ne_of_take _ _ 8
  all_goals cases μ <;> cases p <;> cases b <;> decide

theorem gate_ne_launch (μ : Mode) (p : Parity) (b : Bool) (j k : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase μ
        p,j) ≠
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Race.Race55Source.baseSpell
          (.launchNorth b)) k := by
  rw [render_eq_frame]
  apply frame_ne_of_take _ _ 35
  all_goals cases μ <;> cases p <;> cases b <;> decide

theorem gate_ne_resetSide (μ : Mode) (p : Parity) (b : Bool) (j k side : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase μ
        p,j) ≠
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side
          (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal b)) side) k := by
  rw [render_eq_frame]
  have hb : 8 ≤ (Tile.Construction.Race.Race55Source.baseSpell
      (.resetTerminal b)).toList.length := by
    cases b <;> decide
  apply frame_ne_of_take _ _ 8
  · cases μ <;> cases p <;> decide
  · simp only [Tile.Construction.Labels.SourceSpell.side,
      Tile.Construction.Labels.SourceSpell.suffix,String.toList_append,List.length_append]
    omega
  · simp only [Tile.Construction.Labels.SourceSpell.side,
      Tile.Construction.Labels.SourceSpell.suffix,String.toList_append]
    rw [List.take_append_of_le_length hb]
    cases μ <;> cases p <;> cases b <;> decide

theorem gate_ne_oldFork (μ : Mode) (p : Parity) (j k : Fin 4) (b : Bool) (e : Direction 3) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork k b e ≠
      some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,j)) := by
  intro h
  rcases oldFork_faces k b e _ h with hg | hr | hn
  · exact gate_ne_guide μ p b j k hg
  · exact gate_ne_resetSide μ p b j k 0 hr
  · exact gate_ne_launch μ p b j k hn

theorem gate_ne_seamFork (μ : Mode) (p : Parity) (j k : Fin 4) (b : Bool) (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork k b e ≠
      some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,j)) := by
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamFork
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.newFork
  split_ifs with he
  · intro h
    exact gate_ne_resetSide μ p b j 2 (k+2)
      (by simpa only [seamLabel_eq] using (Option.some.inj h).symm)
  · exact gate_ne_oldFork μ p j k b e

theorem U5_fibre_gate (μ : Mode) (p : Parity) (j : Fin 4) (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e
        (some (Tile.Construction.Family.F0DelayTagged.render
            (Tile.Construction.Family.F0DelayTagged.gateBase μ p,j))) =
      Tile.Construction.Labels.Inventory.r5Inventory.fibre e
        (some (Tile.Construction.Family.F0DelayTagged.render
            (Tile.Construction.Family.F0DelayTagged.gateBase μ p,j))) :=
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq e _
    (fun k b _ => gate_ne_oldFork μ p j k b e)
    (fun k b _ => gate_ne_seamFork μ p j k b e)

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositCatalogForeign
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Family.FamiliesSmall.legKeys

theorem gate_namespace (μ : Mode) (p : Parity) :
    (Tile.Construction.Family.F0DelayTagged.gateBase μ p).toList[7]? = some 'n' := by
  dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase]
  repeat (apply char_append)
  decide

theorem gate_ne_namespace (s : String) (c : Char)
    (hs : s.toList[7]? = some c) (hn : c ≠ 'n')
    (μ : Mode) (p : Parity) (j k : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase μ
        p,j) ≠
      Tile.Construction.Labels.SourceSpell.frame s k := by
  intro h
  rw [render_eq_frame] at h
  have hq := frame_char _ j 7 'n' (gate_namespace μ p)
  rw [h,frame_char s k 7 c hs] at hq
  exact hn (Option.some.inj hq)

theorem gate_char_zero (μ : Mode) (p : Parity) :
    (Tile.Construction.Family.F0DelayTagged.gateBase μ p).toList[0]? = some 'c' := by
  dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase]
  repeat (apply char_append)
  decide

end Tile.Construction.Passes.Delay.DepositCatalogForeign



end

-- source: Tile.Construction.Passes.Delay.TrvStationExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TrvStationExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Travel.TrvControl Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.FrameExclusion Tile.Construction.Passes.Delay.OriginBoundary

open Tile.Construction.Passes.Delay.OriginBoundary

theorem closed_one (a : String) : ClosedString (a ++ "]") := ⟨a,rfl⟩

theorem closed_two (a : String) : ClosedString (a ++ "]]") :=
  ⟨a ++ "]", by simp [String.append_assoc]⟩

theorem north_base_closed (raw : String) : ClosedString (northBase raw) := by
  change ClosedString ("c43-r1-north[north17[base," ++ raw ++ "]]")
  exact closed_two _

theorem north_closed (port : NorthPort) : ClosedString (northPortSpell port) := by
  cases port <;> dsimp only [northPortSpell]
  all_goals first | exact north_base_closed _ | exact closed_two _

theorem guide_closed (p : Parity) (s : State) (port : GuidePort) :
    ClosedString (guidePortSpell p s port) := by
  cases port <;> dsimp only [guidePortSpell] <;> exact closed_one _

theorem reset_closed (p : Parity) (s : State) :
    ClosedString (resetStartSpell p s) := closed_one _

theorem tile2_closed (d₁ d₂ : Direction 3) (g₁ g₂ : String)
    (h₁ : ClosedString g₁) (h₂ : ClosedString g₂) :
    ClosedTile (tile2 d₁ g₁ d₂ g₂) := by
  intro e s h
  unfold tile2 at h
  split_ifs at h <;> cases h
  · exact h₁
  · exact h₂

theorem north_tile2_closed (d₁ d₂ : Direction 3) (a b : NorthPort) :
    ClosedTile (tile2 d₁ (northPortSpell a) d₂ (northPortSpell b)) :=
  tile2_closed _ _ _ _ (north_closed a) (north_closed b)

@[simp] theorem piece_nil : ClosedPiece [] := by simp [ClosedPiece]

@[simp] theorem piece_cons (m) (xs) :
    ClosedPiece (m :: xs) ↔ ClosedTile m.2 ∧ ClosedPiece xs := by
  simp [ClosedPiece]

@[simp] theorem piece_append (xs ys) :
    ClosedPiece (xs ++ ys) ↔ ClosedPiece xs ∧ ClosedPiece ys := by
  simp [ClosedPiece,or_imp,forall_and]

@[simp] theorem piece_map {α : Type} (xs : List α)
    (f : α → Position 3 × PhysicalTile 3 String) :
    ClosedPiece (xs.map f) ↔ ∀ a ∈ xs, ClosedTile (f a).2 := by
  simp [ClosedPiece]

@[simp] theorem piece_flatMap {α : Type} (xs : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String)) :
    ClosedPiece (xs.flatMap f) ↔ ∀ a ∈ xs, ClosedPiece (f a) := by
  constructor
  · intro h a ha m hm
    exact h m (List.mem_flatMap.mpr ⟨a,ha,hm⟩)
  · intro h m hm
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hm
    exact h a ha m hm

theorem reader_closed (p : Parity) (s : State) (b : Bool) (r : Role) :
    ClosedTile (readerTile p s b r) := by
  intro e l h
  cases r <;> simp only [readerTile] at h <;>
    split_ifs at h <;> cases h <;> exact north_closed _

theorem reader_piece_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (readerPiece p s b) := by
  rw [readerPiece,piece_map]
  intro r _
  exact reader_closed p s b r

theorem basic_store_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (startTile p s b) ∧ ClosedTile (startSecondTile p s b) ∧
      ClosedTile (bridgeStartTile p s b) ∧ ClosedTile (northCornerTile p s b) := by
  simp only [startTile,startSecondTile,bridgeStartTile,northCornerTile]
  split_ifs <;> exact ⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
    north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _⟩

theorem terminal_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (evenTerminal p s b) ∧ ClosedPiece (oddTerminal p s b) := by
  simp only [evenTerminal,oddTerminal,piece_cons,piece_nil,and_true]
  exact ⟨⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
    north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _⟩,
    ⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
      north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _⟩⟩

theorem raw_store_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (rawStorePiece p s b) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := basic_store_closed p s b
  obtain ⟨he,ho⟩ := terminal_closed p s b
  unfold rawStorePiece
  split_ifs <;> simp only [piece_append,piece_cons,piece_nil,piece_map,and_true]
  all_goals
    repeat' constructor
    all_goals first | assumption | (intro i _; exact north_tile2_closed _ _ _ _)

theorem store_bridge_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (storeBridge p s b).2 := north_tile2_closed _ _ _ _

theorem changed_store_closed (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : ClosedTile t) :
    ClosedTile (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact north_closed _
  · cases h; exact north_closed _
  · exact ht e l h

theorem native_store_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (nativeStorePiece p s b) := by
  unfold nativeStorePiece
  rw [piece_flatMap]
  rintro ⟨q,t⟩ hm
  have ht := changed_store_closed p s b q t (raw_store_closed p s b _ hm)
  dsimp only
  split_ifs <;> simp only [piece_cons,piece_nil,and_true]
  · exact ⟨store_bridge_closed p s b,ht⟩
  · exact ht

theorem return_closed (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) : ClosedTile (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact north_closed _

theorem return_bridge_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (returnBridge p s b).2 := north_tile2_closed _ _ _ _

theorem changed_return_closed (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    ClosedTile (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact north_closed _
  · cases h; exact north_closed _
  · exact return_closed p s b i e l h

theorem native_return_path_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (nativeReturnPath p s b) := by
  unfold nativeReturnPath
  rw [piece_flatMap]
  intro i _
  split_ifs <;> simp only [piece_cons,piece_nil,and_true]
  · exact ⟨changed_return_closed p s b i,return_bridge_closed p s b⟩
  · exact changed_return_closed p s b i

theorem lo_tail_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (evenLoTail p s b) ∧ ClosedPiece (oddLoTail p s b) := by
  simp only [evenLoTail,oddLoTail,piece_cons,piece_nil,and_true]
  exact ⟨⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
    north_tile2_closed _ _ _ _⟩,north_tile2_closed _ _ _ _⟩

theorem changed_lo_closed (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : ClosedTile t) :
    ClosedTile (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h
  · cases h; exact guide_closed _ _ _
  · exact ht e l h

theorem native_return_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (nativeReturnPiece p s b) := by
  rw [nativeReturnPiece,piece_append]
  refine ⟨native_return_path_closed p s b,?_⟩
  rw [piece_map]
  rintro ⟨q,t⟩ hm
  apply changed_lo_closed p s b q t
  split_ifs at hm
  · exact (lo_tail_closed p s b).2 _ hm
  · exact (lo_tail_closed p s b).1 _ hm

theorem guide_tile_closed (p : Parity) (s : State) (i : Fin 63) :
    ClosedTile (guideTile p s i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guide_closed _ _ _

theorem guide_piece_closed (p : Parity) (s : State) :
    ClosedPiece (guidePiece p s) := by
  rw [guidePiece,piece_map]
  intro i _
  exact guide_tile_closed p s i

theorem fork_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> cases h
  · exact guide_closed _ _ _
  · exact north_closed _
  · exact reset_closed _ _

/-- Every live face in the actual station constructor image is closed. -/
theorem station_face_closed (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : (q,t) ∈ stationPiece p s b)
    (e : Direction 3) (l : String) (hf : t e = some l) : ∃ a, l = a ++ "]" := by
  have hc : ClosedPiece (stationPiece p s b) := by
    simp only [stationPiece,nativeStationPiece,piece_append,piece_cons,piece_nil,and_true]
    exact ⟨⟨⟨⟨reader_piece_closed p s b,native_store_closed p s b⟩,
      native_return_closed p s b⟩,guide_piece_closed p (step s b)⟩,fork_closed p s b⟩
  exact hc _ ht e l hf

end Tile.Construction.Passes.Delay.TrvStationExclusion



end

-- source: Tile.Construction.Passes.Delay.TrvRouteExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TrvRouteExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Spelling

open Tile.Construction.Passes.Delay.FrameExclusion Tile.Construction.Passes.Delay.OriginBoundary

open Tile.Construction.Passes.Delay.OriginBoundary

/-- A serial source role can expose a foreign query only through its explicit
terminal override. The hypothesis concerns its private input/edge alphabet,
not source ownership, reachability, or the desired receiver conclusion. -/
theorem serial_final_of_face (xs : List Tile.Construction.Travel.TrvRoute.Pt)
    (producer : Tile.Construction.Travel.TrvRoute.Pt) (incoming : String) (edge : Nat → String)
    (finalPort : Option (Direction 3 × String)) (i : Fin xs.length)
    (e : Direction 3) (s : String)
    (hin : s ≠ incoming) (hedge : ∀ n, s ≠ edge n)
    (hf : Tile.Construction.Travel.TrvRoute.serialTile xs producer incoming edge finalPort i e =
        some s) :
    i.val + 1 = xs.length ∧ finalPort = some (e,s) := by
  by_cases hi : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Travel.TrvRoute.point xs i) (Tile.Construction.Travel.TrvRoute.prior xs
          producer i)
  · have h : (if i.val = 0 then incoming else edge (i.val - 1)) = s := by
      exact Option.some.inj (by simpa only [Tile.Construction.Travel.TrvRoute.serialTile,hi,
                                  ite_true] using hf)
    by_cases hz : i.val = 0
    · exact False.elim (hin (by simpa only [hz,ite_true] using h.symm))
    · exact False.elim (hedge _ (by simpa only [hz,ite_false] using h.symm))
  · by_cases hn : i.val + 1 < xs.length
    · simp only [Tile.Construction.Travel.TrvRoute.serialTile, hi, ite_false] at hf
      rw [dif_pos hn] at hf
      by_cases ho : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
          (Tile.Construction.Travel.TrvRoute.point xs i)
          (Tile.Construction.Travel.TrvRoute.point xs ⟨i.val + 1, hn⟩)
      · have h : edge i.val = s := by
          simp only at hf
          rw [if_pos ho] at hf
          exact Option.some.inj hf
        exact False.elim (hedge _ h.symm)
      · simp only at hf
        rw [if_neg ho] at hf
        cases hf
    · have hlast : i.val + 1 = xs.length := by omega
      simp only [Tile.Construction.Travel.TrvRoute.serialTile, hi, ite_false] at hf
      rw [dif_neg hn] at hf
      cases finalPort with
      | none =>
        simp only at hf
        cases hf
      | some port =>
        rcases port with ⟨d,l⟩
        by_cases hd : e = d
        · have hl : l = s := by
            simp only at hf
            rw [if_pos hd] at hf
            exact Option.some.inj hf
          subst d
          subst l
          exact ⟨hlast, rfl⟩
        · simp only at hf
          rw [if_neg hd] at hf
          cases hf

open Tile.Construction.Travel.TrvRoute

end Tile.Construction.Passes.Delay.TrvRouteExclusion



end

-- source: Tile.Construction.Passes.Delay.DepositPrefixForeign
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Passes.Delay.Control

theorem PrefixHead.append {l : String} (h : PrefixHead l) (x : String) :
    PrefixHead (l ++ x) := by
  obtain ⟨pc,hp,hl⟩ := h
  refine ⟨pc,hp,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem Head.of_prefix {l : String} (h : PrefixHead l) : Head l := Or.inl h

theorem head_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : SepC pc) : PrefixHead p := by
  subst hp
  exact ⟨pc, hs, by simpa only [String.toList_ofList] using (List.prefix_refl pc)⟩

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

theorem QueryStem.append {l : String} (h : QueryStem l) (x : String) :
    QueryStem (l ++ x) := by
  obtain ⟨q,hq,hl⟩ := h
  refine ⟨q,hq,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem query_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : QueryC pc) : QueryStem p := by
  subst hp
  simpa only [QueryStem,String.toList_ofList] using hs

/-- Every live-key reset spelling has its DELAY key prefix. -/
theorem live_reset_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.live k)) := by
  cases p <;> cases k <;>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
          Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;>
    ((
        (try simp only [Bool.false_eq_true, ↓reduceIte,
           ← String.append_assoc, String.reduceAppend]
         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                 (by decide +kernel))) | apply QueryStem.append))))

/-- The explicit fallback marker has a short fixed query prefix. The
literal check concerns that prefix only, before its remaining suffix. -/
theorem invalid_reset_query (μ : Mode) (p : Parity) :
    QueryStem ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
      "," ++ "INVALID-DORMANT-STATE" ++ "]~" ++
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) := by
  cases p with
  | even =>
    have h : QueryStem "c43-r1-reset-start[e,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)
  | odd =>
    have h : QueryStem "c43-r1-reset-start[o,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)

/-- Raw dormant tokens either carry the dormant spelling or the explicit
invalid marker, both separated from Q6SER/PROBE reset keys. -/
theorem dormant_reset_query (μ : Mode) (p : Parity) (s : DState) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.dormant s)) := by
  have htoken : Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell (.dormant s) =
      (match Tile.Construction.Passes.Delay.StateView.view s with
       | .output phase first held false =>
           if held then "DLYdormantFZ"
           else "DLYdormant" ++ toString phase.val ++ (if first then "F" else "")
       | _ => "INVALID-DORMANT-STATE") := rfl
  cases hv : Tile.Construction.Passes.Delay.StateView.view s with
  | idle ph =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    exact invalid_reset_query μ p
  | output ph first held seen =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    cases seen with
    | false =>
      cases p <;> cases held <;>
        dsimp only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                                              (by decide +kernel))) | apply QueryStem.append))))
    | true => exact invalid_reset_query μ p

/-- Arbitrary key fields do not alter the reset-tail prefix. -/
theorem tail_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) := by
  cases p <;> cases k <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
    Tile.Construction.Passes.Delay.Spelling.routePortSpell,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
    Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;> ((
                                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                     ← String.append_assoc, String.reduceAppend]
                                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                           (by decide +kernel))) | apply QueryStem.append))))

/-- Arbitrary phase and edge indices do not alter the excursion prefix. -/
theorem excursion_query (μ : Mode) (p : Parity) (ph : Nat)
    (bit first final : Bool) (n : Nat) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p (.deposit ph bit first final)
      (.excursionEdge n)) := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  ((
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply QueryStem.append))))

/-- Each gate spells the TRAVEL header state, rather than a Q6SER/PROBE state. -/
theorem gate_query (μ : Mode) (p : Parity) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
  cases p <;> dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase,
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                        ← String.append_assoc, String.reduceAppend]
                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                              (by decide +kernel))) | apply QueryStem.append))))

/-- The exact physical renderer preserves the selected query prefix. -/
theorem foreign_query_rendered (μ : Mode) (p : Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.render (g,j)) := by
  have h : QueryStem g := by
    rcases hg with ⟨k,_,rfl⟩ | ⟨s,_,rfl⟩ | ⟨k,_,rfl⟩ |
      ⟨ph,bit,first,final,n,rfl⟩ | rfl
    · exact live_reset_query μ p k
    · exact dormant_reset_query μ p s
    · exact tail_query μ p k
    · exact excursion_query μ p ph bit first final n
    · exact gate_query μ p
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

/-- An unframed unkeyed PROBE tail is shorter than every compatible
DELAY tail prefix, and distinct from every other query class. -/
theorem probeTail_not_query (p : Bool) : ¬ QueryStem (probeTail p) := by
  cases p <;> unfold QueryStem probeTail Tile.Construction.Prefix.ProbeResetLN.spell
  all_goals dsimp only [Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals decide

/-- Prefix incomparability, with the explicit unkeyed-tail case, excludes
physical label equality directly. -/
theorem Head.ne_query {a b : String} (ha : Head a) (hb : QueryStem b) : a ≠ b := by
  rcases ha with ⟨pc,hp,hpa⟩ | ⟨p,rfl⟩
  · obtain ⟨q,hq,hqb⟩ := hb
    intro he
    rw [he] at hpa
    rcases List.prefix_or_prefix_of_prefix hpa hqb with h | h
    · exact (hp q hq).1 h
    · exact (hp q hq).2 h
  · intro he
    exact probeTail_not_query p (he.symm ▸ hb)

end Tile.Construction.Passes.Delay.DepositPrefixForeign



end

-- source: Tile.Construction.Passes.Delay.DepositCatalogSources
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem sourcePrefix_append (pre s tail : String) (h : SourcePrefix pre s) :
    SourcePrefix pre (s ++ tail) := by
  unfold SourcePrefix at h ⊢
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

theorem sourcePrefix_factor (pre s : String) (h : SourcePrefix pre s) :
    ∃ tail : String, s = pre ++ tail := by
  obtain ⟨tail,ht⟩ := h
  refine ⟨String.ofList tail,?_⟩
  apply String.toList_injective
  simpa only [String.toList_append,String.toList_ofList] using ht.symm

end Tile.Construction.Passes.Delay.DepositCatalogSources



end

-- source: Tile.Construction.Passes.Delay.DepositTravelBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

attribute [local irreducible] Tile.Construction.Travel.TrvControl.row
    Tile.Construction.Travel.TrvControl.stateName
  Tile.Construction.Travel.TrvControl.sourceStateName Tile.Construction.Travel.TrvControl.written
      Tile.Construction.Travel.TrvControl.step
  Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Travel.TrvSpelling.transitionTuple

theorem lo3_formula (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell (.lo p s 3) =
      "c43-r1-north[north17[base,lo[" ++ loPayload p s ++ ",3]]]" := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell,
      Tile.Construction.Travel.TrvSpelling.northBase,loPayload]
  rw [show "c43-r1-north[north17[base,lo[" =
    "c43-r1-north[north17[base," ++ "lo[" by decide]
  rw [show ",3]]]" = "," ++ "3" ++ "]" ++ "]]" by decide]
  rw [show toString (3 : Nat) = "3" by decide]
  simp only [String.append_assoc]

theorem ln0_formula (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell (.ln p s 0) =
      "c43-r1-north[north17[base,ln[" ++ loPayload p s ++ ",0]]]" := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell,
      Tile.Construction.Travel.TrvSpelling.northBase,loPayload]
  rw [show "c43-r1-north[north17[base,ln[" =
    "c43-r1-north[north17[base," ++ "ln[" by decide]
  rw [show ",0]]]" = "," ++ "0" ++ "]" ++ "]]" by decide]
  rw [show toString ((0 : Fin 2).val) = "0" by decide]
  simp only [String.append_assoc]

theorem lu_eq_of_lo3_eq (p q : Tile.Construction.Passes.Delay.Control.Parity)
    (s t : Tile.Construction.Travel.TrvControl.State) (b c : Bool)
    (h : Tile.Construction.Travel.TrvSpelling.northPortSpell (.lo p s 3) =
      Tile.Construction.Travel.TrvSpelling.northPortSpell (.lo q t 3)) :
    Tile.Construction.Travel.TrvReader.readerTile p s b .lu =
        Tile.Construction.Travel.TrvReader.readerTile q t c .lu := by
  have hp : loPayload p s = loPayload q t := by
    rw [lo3_formula,lo3_formula] at h
    exact (String.append_right_inj "c43-r1-north[north17[base,lo[").mp
      ((String.append_left_inj ",3]]]").mp h)
  have hn : Tile.Construction.Travel.TrvSpelling.northPortSpell (.ln p s 0) =
      Tile.Construction.Travel.TrvSpelling.northPortSpell (.ln q t 0) := by
    rw [ln0_formula,ln0_formula,hp]
  funext e
  simp only [Tile.Construction.Travel.TrvReader.readerTile]
  split_ifs <;> first | exact congrArg some h | exact congrArg some hn | rfl

theorem initial_lo3 (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell
      (.lo p (Tile.Construction.Travel.TrvControl.initial (travelMode μ)) 3) =
      Tile.Construction.Family.F0DelayTagged.gateBase μ p := by
  have hc : Tile.Construction.Travel.TrvControl.sourceStateName
      (Tile.Construction.Travel.TrvControl.initial (travelMode μ)) =
      "TRV.H" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ := by
    cases μ with
    | D =>
      rw [travelMode,Tile.Construction.Travel.TrvControl.sourceStateName,
        Tile.Construction.Travel.TrvControl.stateName_initial_D,
            Tile.Construction.Travel.TrvControl.renderStateName]
      rfl
    | T =>
      rw [travelMode,Tile.Construction.Travel.TrvControl.sourceStateName,
        Tile.Construction.Travel.TrvControl.stateName_initial_T,
            Tile.Construction.Travel.TrvControl.renderStateName]
      rfl
  have hp : Tile.Construction.Travel.TrvSpelling.paritySpell p =
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell p := by
    cases p <;> rfl
  rw [lo3_formula]
  unfold loPayload Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Family.F0DelayTagged.gateBase
  rw [hc,hp]
  rw [show ":kTRV.H" = ":k" ++ "TRV.H" by decide]
  simp only [String.append_assoc]

theorem initialLU_face (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) :
    initialLU μ p zm = some (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
  simpa only [initialLU,Tile.Construction.Travel.TrvReader.readerTile,ite_true] using congrArg some
      (initial_lo3 μ p)

theorem initialLU_mem (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) :
    initialLU μ p ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock := by
  apply (Tile.Construction.Travel.TrvFamily.mem_trvFamily_stock_iff (initialLU μ p)).mpr
  apply Or.inl
  apply (Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff (initialLU μ p)).mpr
  refine ⟨p,Tile.Construction.Travel.TrvControl.initial (travelMode μ),false,
    Tile.Construction.Travel.TrvReader.readerPos false .lu,?_⟩
  have hr : (Tile.Construction.Travel.TrvReader.readerPos false .lu,initialLU μ p) ∈
      Tile.Construction.Travel.TrvReader.readerPiece p (Tile.Construction.Travel.TrvControl.initial
          (travelMode μ)) false := by
    apply List.mem_map.mpr
    exact ⟨.lu,by simp,rfl⟩
  simp only [Tile.Construction.Travel.TrvStation.stationPiece,
      Tile.Construction.Travel.TrvStation.nativeStationPiece,List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl hr)))

theorem plain_frame_tile (j : Fin 4) (t : PhysicalTile 3 String) :
    GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) t)) =
            Tile.Construction.Frames.Frozen.tile j t := by
  rw [Tile.Construction.Family.FrameAction.standard_rotateTile_tag0]
  funext e
  simp only [GlueLift.liftTile_apply,Option.map_map,Tile.Construction.Frames.Frozen.tile_apply]
  congr 1
  funext s
  change Tile.Construction.Family.F0DelayTagged.render (s,j) =
      Tile.Construction.Frames.Frozen.label j s
  rw [render_eq_frame,frozen_eq_frame]

theorem component_stock (j : Fin 4) :
    (trvComponent j).stock = Tile.Construction.Travel.TrvFamily.trvFamily.stock.image
        (Tile.Construction.Frames.Frozen.tile j) := by
  rw [trvComponent,Tile.Construction.Family.Family.stock_lift,
      Tile.Construction.Family.Family.stock_frame,Tile.Construction.Family.F0Four.trvTagged,
    Tile.Construction.Family.F0TaggedCore.plainTagged,Tile.Construction.Family.Family.stock_lift,
        Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro t _
  exact plain_frame_tile j t

theorem renderedLU_mem (r : Fin 4) (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) :
    renderedLU r μ p ∈ (trvComponent r).stock := by
  rw [component_stock]
  exact Finset.mem_image.mpr ⟨initialLU μ p,initialLU_mem μ p,rfl⟩

theorem renderedLU_face (r : Fin 4) (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) :
    renderedLU r μ p zm =
      some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r)) := by
  change (initialLU μ p _).map (Tile.Construction.Frames.Frozen.label r) = _
  have hz : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow r.val)).symm zm = zm := by
    fin_cases r <;> rfl
  rw [hz,initialLU_face]
  simp only [Option.map_some]
  congr 1
  rw [frozen_eq_frame,render_eq_frame]

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.DepositPrefixForeign

/-- A literal separating prefix persists after the physical frame suffix. -/
theorem prefix_gate_free (s : String) (hs : PrefixHead s) : GateFree s := by
  intro k μ p r h
  have ha : Head (Tile.Construction.Frames.Frozen.label k s) := Head.of_prefix (hs.append _)
  exact ha.ne_query (foreign_query_rendered μ p _
    (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) r) h

/-- Namespace characters other than n exclude the gate in every frame. -/
theorem namespace_gate_free (s : String) (c : Char)
    (hc : s.toList[7]? = some c) (hn : c ≠ 'n') : GateFree s := by
  intro k μ p r h
  exact gate_ne_namespace s c hc hn μ p r k h.symm

/-- Unframed exclusion follows by specializing both frames to zero. -/
theorem gate_free_base (s : String) (hs : GateFree s) (μ : Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity) :
    s ≠ Tile.Construction.Family.F0DelayTagged.gateBase μ p := by
  simpa only [Tile.Construction.Labels.SourceLabelGrammar.frame_zero,
      Tile.Construction.Family.F0DelayTagged.render,
    Fin.val_zero,ite_true] using hs 0 μ p 0

theorem north_nonlo_free (a : NorthPort) (ha : NonLo a) : GateFree (northPortSpell a) := by
  apply prefix_gate_free
  cases a with
  | lo _ _ _ => exact False.elim ha
  | _ =>
    dsimp only [northPortSpell,northBase]
    ((
        (try simp only [Bool.false_eq_true, ↓reduceIte,
           ← String.append_assoc, String.reduceAppend]
         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                 (by decide +kernel))) | apply PrefixHead.append))))

theorem guide_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (a : GuidePort) :
    GateFree (guidePortSpell p s a) := by
  apply prefix_gate_free
  cases a <;> dsimp only [guidePortSpell] <;> ((
                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                     ← String.append_assoc, String.reduceAppend]
                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                           (by decide +kernel))) | apply PrefixHead.append))))

/-- A zero-level LO port and a level-three gate have different final fields. -/
theorem lo0_ne_gate (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State)
    (μ : Mode) (q : Tile.Construction.Passes.Delay.Control.Parity) : northPortSpell (.lo p s 0) ≠
      Tile.Construction.Family.F0DelayTagged.gateBase μ q := by
  intro h
  have hc := congrArg (fun a : String => a.toList.reverse.take 4) h
  dsimp only [northPortSpell,northBase,Tile.Construction.Family.F0DelayTagged.gateBase] at hc
  simp [String.toList_append,List.reverse_append] at hc

@[simp] theorem noGate_nil : NoGatePiece [] := by simp [NoGatePiece]

@[simp] theorem noGate_cons (m) (xs) :
    NoGatePiece (m :: xs) ↔ NoGateZm m.2 ∧ NoGatePiece xs := by simp [NoGatePiece]

@[simp] theorem noGate_append (xs ys) :
    NoGatePiece (xs ++ ys) ↔ NoGatePiece xs ∧ NoGatePiece ys := by
  simp [NoGatePiece,or_imp,forall_and]

@[simp] theorem noGate_map {α : Type} (xs : List α)
    (f : α → Position 3 × PhysicalTile 3 String) :
    NoGatePiece (xs.map f) ↔ ∀ a ∈ xs, NoGateZm (f a).2 := by simp [NoGatePiece]

@[simp] theorem noGate_flatMap {α : Type} (xs : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String)) :
    NoGatePiece (xs.flatMap f) ↔ ∀ a ∈ xs, NoGatePiece (f a) := by
  constructor
  · intro h a ha m hm
    exact h m (List.mem_flatMap.mpr ⟨a,ha,hm⟩)
  · intro h m hm
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hm
    exact h a ha m hm

/-- Two non-LO north ports cannot receive a gate on any direction. -/
theorem north_tile2_noGate (d₁ d₂ : Direction 3) (a b : NorthPort)
    (ha : NonLo a) (hb : NonLo b) :
    NoGateZm (tile2 d₁ (northPortSpell a) d₂ (northPortSpell b)) := by
  intro μ p h
  unfold tile2 at h
  split_ifs at h
  · exact gate_free_base _ (north_nonlo_free a ha) μ p (Option.some.inj h)
  · exact gate_free_base _ (north_nonlo_free b hb) μ p (Option.some.inj h)

/-- Every raw store role uses the store, north path, bridge or repair grammar. -/
theorem basic_store_noGate (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (b : Bool) :
    NoGateZm (startTile p s b) ∧ NoGateZm (startSecondTile p s b) ∧
      NoGateZm (bridgeStartTile p s b) ∧ NoGateZm (northCornerTile p s b) := by
  simp only [startTile,startSecondTile,bridgeStartTile,northCornerTile]
  split_ifs <;> exact ⟨north_tile2_noGate _ _ _ _ trivial trivial,
    north_tile2_noGate _ _ _ _ trivial trivial,
    north_tile2_noGate _ _ _ _ trivial trivial,
    north_tile2_noGate _ _ _ _ trivial trivial⟩

theorem terminal_noGate (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (b : Bool) :
    NoGatePiece (evenTerminal p s b) ∧ NoGatePiece (oddTerminal p s b) := by
  simp only [evenTerminal,oddTerminal,noGate_cons,noGate_nil,and_true]
  exact ⟨⟨north_tile2_noGate _ _ _ _ trivial trivial,
    north_tile2_noGate _ _ _ _ trivial trivial,north_tile2_noGate _ _ _ _ trivial trivial,
    north_tile2_noGate _ _ _ _ trivial trivial,north_tile2_noGate _ _ _ _ trivial trivial⟩,
    ⟨north_tile2_noGate _ _ _ _ trivial trivial,north_tile2_noGate _ _ _ _ trivial trivial,
    north_tile2_noGate _ _ _ _ trivial trivial,north_tile2_noGate _ _ _ _ trivial trivial,
    north_tile2_noGate _ _ _ _ trivial trivial,north_tile2_noGate _ _ _ _ trivial trivial⟩⟩

theorem raw_store_noGate (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (b : Bool) :
    NoGatePiece (rawStorePiece p s b) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := basic_store_noGate p s b
  obtain ⟨he,ho⟩ := terminal_noGate p s b
  unfold rawStorePiece
  split_ifs <;> simp only [noGate_append,noGate_cons,noGate_nil,noGate_map,and_true]
  all_goals
    repeat' constructor
    all_goals first | assumption |
      (intro i _; exact north_tile2_noGate _ _ _ _ trivial trivial)

/-- The store shear changes only horizontal faces. -/
theorem changed_store_zm (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) :
    changedStoreTile p s b q t zm = t zm := by
  simp [changedStoreTile,zm,yp,ym]

theorem native_store_noGate (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (b : Bool) :
    NoGatePiece (nativeStorePiece p s b) := by
  unfold nativeStorePiece
  rw [noGate_flatMap]
  rintro ⟨q,t⟩ hm
  have ht : NoGateZm (changedStoreTile p s b q t) := by
    intro μ a
    rw [changed_store_zm]
    exact raw_store_noGate p s b _ hm μ a
  dsimp only
  split_ifs <;> simp only [noGate_cons,noGate_nil,and_true]
  · exact ⟨north_tile2_noGate _ _ _ _ trivial trivial,ht⟩
  · exact ht

/-- The only LO value emitted by the ordinary return path has level zero. -/
theorem return_noGate (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (b : Bool)
    (i : Fin (returnPoints p (Tile.Construction.Travel.TrvControl.written s b)).length) :
    NoGateZm (returnTile p s b i) := by
  intro μ q h
  simp only [returnTile] at h
  split_ifs at h
  · exact gate_free_base _
      (north_nonlo_free (.returnPath (transitionOf p s b) i.val) trivial) μ q (Option.some.inj h)
  · exact gate_free_base _
      (north_nonlo_free (.returnPath (transitionOf p s b) (i.val+1)) trivial) μ q
          (Option.some.inj h)
  · exact lo0_ne_gate _ _ μ q (Option.some.inj h)

theorem changed_return_zm (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (b : Bool)
    (i : Fin (returnPoints p (Tile.Construction.Travel.TrvControl.written s b)).length) :
    changedReturnTile p s b i zm = returnTile p s b i zm := by
  simp [changedReturnTile,zm,ym,yp]

theorem native_return_path_noGate (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (b : Bool) :
    NoGatePiece (nativeReturnPath p s b) := by
  unfold nativeReturnPath
  rw [noGate_flatMap]
  intro i _
  have ht : NoGateZm (changedReturnTile p s b i) := by
    intro μ q
    rw [changed_return_zm]
    exact return_noGate p s b i μ q
  split_ifs <;> simp only [noGate_cons,noGate_nil,and_true]
  · exact ⟨ht,north_tile2_noGate _ _ _ _ trivial trivial⟩
  · exact ht

/-- Raw LO tails have horizontal input and upward output, hence no lower face. -/
theorem lo_tail_blank (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (b : Bool) :
    (∀ m ∈ evenLoTail p s b, m.2 zm = none) ∧
    (∀ m ∈ oddLoTail p s b, m.2 zm = none) := by
  simp [evenLoTail,oddLoTail,tile2,zm,xm,xp,zp]

/-- The installed LO repair removes its upward launch and replaces a side
face, while keeping its blank lower face. -/
theorem changed_lo_zm (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) : changedLoTile p s b q t zm = t zm := by
  simp [changedLoTile,zm,zp,xp]

theorem native_return_noGate (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (b : Bool) :
    NoGatePiece (nativeReturnPiece p s b) := by
  rw [nativeReturnPiece,noGate_append]
  refine ⟨native_return_path_noGate p s b,?_⟩
  rw [noGate_map]
  rintro ⟨q,t⟩ hm
  intro μ a h
  dsimp only at h
  rw [changed_lo_zm] at h
  have hb : t zm = none := by
    split_ifs at hm
    · exact (lo_tail_blank p s b).2 _ hm
    · exact (lo_tail_blank p s b).1 _ hm
  rw [hb] at h
  contradiction

theorem guide_noGate (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (i : Fin 63) :
    NoGateZm (guideTile p s i) := by
  intro μ q h
  simp only [guideTile] at h
  split_ifs at h <;> simp only [Option.some.injEq,reduceCtorEq] at h
  all_goals exact gate_free_base _ (guide_free _ _ _) μ q h

/-- The station fork emits LO3 upward, never on its lower face. -/
theorem fork_zm_blank (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (b : Bool) :
    forkTile p s b zm = none := by simp [forkTile,zm,xm,zp,yp]

/-- Among the reader roles, only LU can receive the base gate. Its entire
physical value is determined by that LO3 equality. -/
theorem reader_gate_eq (q : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (b : Bool)
    (role : Tile.Construction.Travel.TrvReader.Role) (μ : Mode)
        (p : Tile.Construction.Passes.Delay.Control.Parity)
    (h : readerTile q s b role zm = some (Tile.Construction.Family.F0DelayTagged.gateBase μ p)) :
    readerTile q s b role = initialLU μ p := by
  cases role
  case lu =>
    have hl : northPortSpell (.lo q s 3) = Tile.Construction.Family.F0DelayTagged.gateBase μ p := by
      simpa [readerTile] using h
    exact lu_eq_of_lo3_eq q p s (Tile.Construction.Travel.TrvControl.initial (travelMode μ)) b false
      (hl.trans (initial_lo3 μ p).symm)
  case pb =>
    have hl : northPortSpell (.bi q s) = Tile.Construction.Family.F0DelayTagged.gateBase μ p := by
      simpa [readerTile,zm,xm] using h
    exact False.elim (gate_free_base _ (north_nonlo_free (.bi q s) trivial) μ p hl)
  all_goals cases b <;> simp [readerTile,zm,xm,xp,ym,yp,zp] at h

/-- The actual station list has no other downward gate receiver. -/
theorem station_gate_eq (q : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (b : Bool)
    (m : Position 3 × PhysicalTile 3 String) (hm : m ∈ stationPiece q s b)
    (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity)
        (hf : m.2 zm = some (Tile.Construction.Family.F0DelayTagged.gateBase μ p)) :
    m.2 = initialLU μ p := by
  simp only [stationPiece,nativeStationPiece,List.mem_append] at hm
  rcases hm with (((hm | hm) | hm) | hm) | hm
  · obtain ⟨role,_,rfl⟩ := List.mem_map.mp hm
    exact reader_gate_eq q s b role μ p hf
  · exact False.elim (native_store_noGate q s b _ hm μ p hf)
  · exact False.elim (native_return_noGate q s b _ hm μ p hf)
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact False.elim (guide_noGate q (Tile.Construction.Travel.TrvControl.step s b) i μ p hf)
  · simp only [List.mem_singleton] at hm
    subst m
    dsimp only at hf
    rw [fork_zm_blank] at hf
    contradiction

open Tile.Construction.Travel.TrvRoute

theorem route_label_free (key : Tile.Construction.Travel.TrvKey.Key) (family : String)
    (fields : List String) (c : Char)
    (hc : ("c43-r1-" ++ family).toList[7]? = some c) (hn : c ≠ 'n') :
    GateFree (routeLabel key family fields) := by
  apply namespace_gate_free _ c ?_ hn
  unfold routeLabel keyed
  repeat (first | exact hc | apply char_append)

theorem route_reset_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    GateFree (Tile.Construction.Travel.TrvRoute.resetStart p key) := by
  apply namespace_gate_free _ 'r' ?_ (by decide)
  dsimp only [Tile.Construction.Travel.TrvRoute.resetStart]
  simp only [String.append_assoc]
  apply char_append
  exact (by decide : ("c43-r1-reset-start[" : String).toList[7]? = some 'r')

@[simp] theorem frameNoGate_append (xs ys) :
    FrameNoGatePiece (xs ++ ys) ↔ FrameNoGatePiece xs ∧ FrameNoGatePiece ys := by
  simp [FrameNoGatePiece,or_imp,forall_and]

/-- A serial match of the framed query must be its final port. The source
constructor keeps the final direction, which is never downward here. -/
theorem serial_noGate (xs : List Tile.Construction.Travel.TrvRoute.Pt)
    (producer : Tile.Construction.Travel.TrvRoute.Pt) (incoming : String) (edge : Nat → String)
    (d : Direction 3) (out : String)
    (hin : GateFree incoming) (hedge : ∀ n, GateFree (edge n)) (hd : d ≠ zm) :
    FrameNoGatePiece (serialPiece xs producer incoming edge (some (d,out))) := by
  intro m hm k μ p r h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp h
  have hin' : a ≠ incoming := by
    intro heq
    subst a
    exact hin k μ p r he
  have hedge' : ∀ n, a ≠ edge n := by
    intro n heq
    subst a
    exact hedge n k μ p r he
  have hf := (Tile.Construction.Passes.Delay.TrvRouteExclusion.serial_final_of_face xs producer
      incoming
    edge (some (d,out)) i zm a hin' hedge' ha).2
  exact hd (Prod.mk.inj (Option.some.inj hf)).1

theorem tail_route_noGate (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) (x : Int) :
    FrameNoGatePiece (tailPiece p key x) := by
  apply serial_noGate
  · exact route_reset_free p key
  · intro n
    exact route_label_free key "edge" _ 'e' (by decide) (by decide)
  · decide

theorem lower_route_noGate (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (first : Bool) (x : Int) : FrameNoGatePiece (lowerPiece p key first x) := by
  apply serial_noGate
  · exact route_label_free key "reset-lower" _ 'r' (by decide) (by decide)
  · intro n
    exact route_label_free key "edge" _ 'e' (by decide) (by decide)
  · decide

theorem head_route_noGate (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    FrameNoGatePiece (headPiece p key) := by
  apply serial_noGate
  · exact route_label_free key "reset-upper" _ 'r' (by decide) (by decide)
  · intro n
    exact route_label_free key "edge" _ 'e' (by decide) (by decide)
  · decide

/-- The two actual keyed forks expose only their private lower-start port
on zm. Their north launch is on zp. -/
theorem route_forks_noGate (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    FrameNoGateZm (tailForkTile p key) ∧ FrameNoGateZm (middleForkTile p key) := by
  constructor <;> intro k μ q r h
  · have he : Tile.Construction.Frames.Frozen.label k (lowerStart p key true) =
        Tile.Construction.Family.F0DelayTagged.render
            (Tile.Construction.Family.F0DelayTagged.gateBase μ q,r) := by
      simpa [tailForkTile,zm,xp,zp] using h
    exact route_label_free key "reset-lower" _ 'r' (by decide) (by decide) k μ q r he
  · have he : Tile.Construction.Frames.Frozen.label k (lowerStart p key false) =
        Tile.Construction.Family.F0DelayTagged.render
            (Tile.Construction.Family.F0DelayTagged.gateBase μ q,r) := by
      simpa [middleForkTile,zm,xp,zp] using h
    exact route_label_free key "reset-lower" _ 'r' (by decide) (by decide) k μ q r he

theorem west_route_noGate (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) (x : Int) :
    FrameNoGatePiece (westPiece p key x) := by
  intro m hm k μ q r h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  simp [westTile,zm,xp,xm] at h

/-- The entire actual keyed-route list has no downward receiver, for every
source/query frame. No key-specific terminal launch is excluded by spelling. -/
theorem route_piece_noGate (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) (n : Fin 5) :
    FrameNoGatePiece (routePiece p key n) := by
  unfold routePiece
  simp only [frameNoGate_append]
  refine ⟨⟨⟨tail_route_noGate p key _,?_⟩,?_⟩,head_route_noGate p key⟩
  · intro m hm
    simp only [List.mem_singleton] at hm
    subst m
    exact (route_forks_noGate p key).1
  · intro m hm
    obtain ⟨i,_,hm⟩ := List.mem_flatMap.mp hm
    have hs : FrameNoGatePiece (segmentPiece p key (decide (i+1=n.val+1)) (i+1)) := by
      unfold segmentPiece
      simp only [frameNoGate_append]
      refine ⟨⟨lower_route_noGate p key _ _,west_route_noGate p key _⟩,?_⟩
      intro m hm
      simp only [List.mem_singleton] at hm
      subst m
      exact (route_forks_noGate p key).2
    exact hs m hm

/-- A source family member is a concrete occurrence of its constructed route. -/
theorem route_member_noGate (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvRoute.routeFamily.stock) : FrameNoGateZm t := by
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact route_piece_noGate i.1.1 i.1.2.1 i.1.2.2 _ (List.getElem_mem i.2.isLt)

/-- Both source LO3 and the queried gate end with the literal source closing
bracket, so their normalized outer frame is determined before base parsing. -/
theorem gate_closed (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
  unfold Tile.Construction.Family.F0DelayTagged.gateBase
      Tile.Construction.Labels.SourceLabelGrammar.Closed
  exact Tile.Construction.Labels.SourceLabelGrammar.lastChar_append _ (by decide)

theorem zm_frame (k : Fin 4) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow k.val)).symm
        zm = zm := by
  fin_cases k <;> rfl

/-- Complete reverse classification of the actual framed TRAVEL stock.
Matching serialized LO3 determines its whole LU tile, including the LN0 face. -/
theorem component_receiver (k r : Fin 4) (μ : Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (t : PhysicalTile 3 String) (ht : t ∈ (trvComponent k).stock)
    (hf : t zm = some (Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) :
    k = r ∧ t = renderedLU r μ p := by
  rw [component_stock] at ht
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
  rw [Tile.Construction.Frames.Frozen.tile_apply,zm_frame] at hf
  rcases Tile.Construction.Travel.TrvFamily.mem_trvFamily_stock_iff u |>.mp hu with hs | hr
  · obtain ⟨q,s,b,pos,hm⟩ := Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff u |>.mp
      hs
    obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨pre,hpre⟩ := Tile.Construction.Passes.Delay.TrvStationExclusion.station_face_closed
      q s b pos u hm zm a ha
    have hclosed : Tile.Construction.Labels.SourceLabelGrammar.Closed a := by
      rw [hpre]
      simp [Tile.Construction.Labels.SourceLabelGrammar.Closed,
          Tile.Construction.Labels.SourceLabelGrammar.lastChar,String.toList_append]
    have hfr : Tile.Construction.Labels.SourceSpell.frame a k =
        Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Family.F0DelayTagged.gateBase
            μ p) r := by
      simpa only [frozen_eq_frame,render_eq_frame] using he
    obtain ⟨hkr,heq⟩ := Tile.Construction.Labels.SourceLabelGrammar.frame_eq_of_unframed
      hclosed.unframed (gate_closed μ p).unframed hfr
    subst r
    rw [heq] at ha
    have hut : u = initialLU μ p := station_gate_eq q s b (pos,u) hm μ p ha
    exact ⟨rfl,congrArg (Tile.Construction.Frames.Frozen.tile k) hut⟩
  · exact False.elim (route_member_noGate u hr k μ p r hf)

/-- Exact cross-frame receiver fibre: the actual initial LU when the
normalized component and query frames agree, and an empty fibre otherwise. -/
theorem trv_gate_fibre (k r : Fin 4) (μ : Mode) (p :
    Tile.Construction.Passes.Delay.Control.Parity) :
    (trvComponent k).fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) =
    if k = r then {renderedLU r μ p} else ∅ := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  by_cases hkr : k = r
  · rw [if_pos hkr,Finset.mem_singleton]
    subst k
    constructor
    · rintro ⟨ht,hf⟩
      exact (component_receiver r r μ p t ht hf).2
    · intro he
      subst t
      exact ⟨renderedLU_mem r μ p,renderedLU_face r μ p⟩
  · rw [if_neg hkr]
    constructor
    · rintro ⟨ht,hf⟩
      exact False.elim (hkr (component_receiver k r μ p t ht hf).1)
    · intro h
      exact False.elim (Finset.notMem_empty _ h)

/-- Every north constructor has the n namespace at its seventh character. -/
theorem north_namespace (a : NorthPort) : (northPortSpell a).toList[7]? = some 'n' := by
  cases a <;> dsimp only [northPortSpell,northBase]
  all_goals simp only [String.append_assoc]
  all_goals apply char_append
  all_goals first
    | exact (by decide : ("c43-r1-north[north17[base," : String).toList[7]? = some 'n')
    | exact (by decide : ("c43-r1-north[north17[bridge," : String).toList[7]? = some 'n')

/-- North and dlyx have distinct literal namespaces after all frame suffixes. -/
theorem north_no_dlyx (a : NorthPort) (k r : Fin 4) (ν : Mode)
    (q : Tile.Construction.Passes.Delay.Control.Parity)
    (ph : Nat) (bit first final : Bool) (n : Nat) :
    Tile.Construction.Frames.Frozen.label k (northPortSpell a) ≠
        Tile.Construction.Family.F0DelayTagged.render
      (Tile.Construction.Passes.Delay.Spelling.routeSpell ν q (.deposit ph bit first final)
          (.excursionEdge n),r) := by
  intro h
  have hsource := frame_char (northPortSpell a) k 7 'n' (north_namespace a)
  have hquery : (Tile.Construction.Passes.Delay.Spelling.routeSpell ν q
      (.deposit ph bit first final) (.excursionEdge n)).toList[7]? = some 'e' := by
    dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
        Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    simp only [String.append_assoc]
    apply char_append
    exact (by decide : ("c43-r1-edge[dlyx," : String).toList[7]? = some 'e')
  have hquery := frame_char _ r 7 'e' hquery
  rw [frozen_eq_frame,render_eq_frame] at h
  rw [h,hquery] at hsource
  contradiction

/-- The actual LU's two north faces remain outside every dlyx query after
independently chosen source and query frames. -/
theorem renderedLU_no_dlyx (k : Fin 4) (μ : Mode) (p :
    Tile.Construction.Passes.Delay.Control.Parity) (e : Direction 3)
    (r : Fin 4) (ν : Mode) (q : Tile.Construction.Passes.Delay.Control.Parity) (ph : Nat)
        (bit first final : Bool) (n : Nat) :
    renderedLU k μ p e ≠ some (Tile.Construction.Family.F0DelayTagged.render
      (Tile.Construction.Passes.Delay.Spelling.routeSpell ν q (.deposit ph bit first final)
          (.excursionEdge n),r)) := by
  intro h
  change ((initialLU μ p) _).map (Tile.Construction.Frames.Frozen.label k) = _ at h
  simp only [initialLU,Tile.Construction.Travel.TrvReader.readerTile] at h
  split_ifs at h <;> simp only [Option.map_some,Option.map_none,Option.some.injEq,reduceCtorEq] at h
  all_goals exact north_no_dlyx _ k r ν q ph bit first final n h

end Tile.Construction.Passes.Delay.DepositTravelBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositSignature
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositSignature

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositBoundaryEncoding

theorem noAt_gateBase (μ : Mode) (p : Parity) : NoAt
    (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
  cases μ <;> cases p <;> unfold NoAt Tile.Construction.Family.F0DelayTagged.gateBase
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell <;> decide

theorem old_excursion_start (ph : Nat) (bit first final : Bool) :
    ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints 31 0 ph bit first final =
      (31,2,0) :: (32,2,0) :: rest := by
  have hc : ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph) bit first final =
      (31,2,0) :: (34,2,0) :: rest := by
    cases first <;> cases final <;> exact ⟨_,rfl⟩
  obtain ⟨rest,hc⟩ := hc
  rw [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints,
    Tile.Construction.Passes.Delay.PrefixGeometry.polyline_cleanCorners,hc]
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  norm_num [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,List.range_succ]

theorem oldPoints_start (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) :
    ∃ rest, Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a = (31,2,0) :: (32,2,0) ::
        rest := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨rest,hr⟩ := old_excursion_start ph b f z
  unfold Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
  simp only [hk,Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints]
  cases z <;> simp only [Bool.false_eq_true,↓reduceIte,hr,List.cons_append]
  all_goals exact ⟨_,rfl⟩

/-- Every old deposit-prefix physical type has a signature face. At zero
the distinct east output supplies it; elsewhere the incoming rule does. -/
theorem oldTyped_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (n : Nat),
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i e =
        some (.route a.1 a.2.1 (Tile.Construction.Passes.Delay.DepositRepairStock.key a)
            (.excursionEdge n)) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  by_cases hz : i.val = 0
  · obtain ⟨rest,hs⟩ := oldPoints_start a
    have hn : i.val + 1 < (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
        a).length := by
      simp only [hs,List.length_cons]
      omega
    have hh : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i = (31,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hnext : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a)
        ⟨i.val+1,hn⟩ = (32,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hin : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i) = ym := by
      simp [hh,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,hz,
          Tile.Construction.Passes.Fan.StructuralGuide.toward,ym]
    have hout : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) ⟨i.val+1,hn⟩) = xp := by
      rw [hh,hnext]
      rfl
    simp only [hz,Nat.zero_add] at hn hout
    refine ⟨xp,0,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i xp = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,hin,
      if_neg (by decide : xp ≠ ym),hz,Nat.zero_add,dif_pos hn,hout,if_pos rfl,
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk,hz,ite_true]
  · refine ⟨Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i),i.val-1,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i _ = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,if_pos rfl,if_neg hz]
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk]

theorem oldTile_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) (j : Fin 4)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (ph : Nat) (b f z : Bool) (n : Nat),
      Tile.Construction.Passes.Delay.DepositRepairStock.key a = .deposit ph b f z ∧
      Tile.Construction.Passes.Delay.DepositRepairStock.oldTile a j i e =
        some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.excursion a.1 a.2.1 ph b f z n) j) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨e,n,he⟩ := oldTyped_dlyx_face a i
  refine ⟨(Tile.Construction.Family.FrameAction.standard String).rotDir j e,ph,b,f,z,n,hk,?_⟩
  simp only [Tile.Construction.Passes.Delay.DepositRepairStock.oldTile,
      Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
    GlueLift.liftTile_apply,Tile.Construction.Family.FrameAction.rotateTile_apply,
        Equiv.symm_apply_apply,
    he,Option.map_some]
  simp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
      Tile.Construction.Passes.Delay.Spelling.spell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Equiv.coe_fn_mk,zero_add,
    Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell,hk]

theorem E_has_dlyx (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Passes.Delay.DepositRepairStock.E) :
    ∃ (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool)
      (n : Nat) (j : Fin 4),
      t e = some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
          (.excursion μ p ph b f z n) j) := by
  obtain ⟨a,j,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff t).mp ht
  obtain ⟨e,ph,b,f,z,n,_,he⟩ := oldTile_dlyx_face a j i
  exact ⟨e,a.1,a.2.1,ph,b,f,z,n,j,he⟩

end Tile.Construction.Passes.Delay.DepositSignature



end

-- source: Tile.Construction.Passes.Delay.DepositFBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

theorem dly_state_prefix (s : DState) : SourcePrefix "DLY."
    (Tile.Construction.Passes.Delay.Control.stateName s) := by
  unfold Tile.Construction.Passes.Delay.Control.stateName
  cases hv : s.val <;> ((repeat (first | apply sourcePrefix_append | decide)))

theorem dly_lo_head (μ : Mode) (p : Parity) (s : DState) (n : Nat) :
    Head (Tile.Construction.Passes.Delay.NorthSpelling.spell μ (.lo p s n)) := by
  obtain ⟨tail,ht⟩ := sourcePrefix_factor _ _ (dly_state_prefix s)
  have he : (Parity.even == Parity.even) = true := rfl
  have ho : (Parity.odd == Parity.even) = false := rfl
  cases p <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
    Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase]
  all_goals simp only [Tile.Construction.Passes.Delay.Control.sourceStateName,he,ho,↓reduceIte,ht,
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
  all_goals ((
                (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                   ← String.append_assoc, String.reduceAppend]
                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                         (by decide +kernel))) | apply PrefixHead.append)))))))

theorem dly_north_head (μ : Mode) (port : Tile.Construction.Passes.Delay.Core.NorthPort) :
    Head (Tile.Construction.Passes.Delay.NorthSpelling.spell μ port) := by
  cases port with
  | lo p s n => exact dly_lo_head μ p s n
  | _ => dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.northBase]
         ((
             (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             (try simp only [Bool.false_eq_true, ↓reduceIte,
                                ← String.append_assoc, String.reduceAppend]
                              repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                  exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                      (by decide +kernel))) | apply PrefixHead.append)))))))

theorem other_dly_head (g : Tile.Construction.Passes.Delay.Core.Label) (hg : OtherDly g) :
    Head (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 := by
  cases g with
  | north μ port => exact dly_north_head μ port
  | guide μ p s port =>
    cases port <;> dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell] <;> ((
                                                                           (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                           (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                              ← String.append_assoc, String.reduceAppend]
                                                                                            repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                    (by decide +kernel))) | apply PrefixHead.append)))))))
  | excursion μ p s b =>
    change Head "UNUSED-EXCURSION-LABEL"
    ((
        (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                           ← String.append_assoc, String.reduceAppend]
                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                 (by decide +kernel))) | apply PrefixHead.append)))))))
  | west g =>
    rcases g with ⟨μ,p,k,port⟩
    cases port <;> dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.WestSpelling.spell,
          Tile.Construction.Passes.Delay.WestSpelling.portSpell] <;> ((
                                                                         (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                         (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                            ← String.append_assoc, String.reduceAppend]
                                                                                          repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                              exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                  (by decide +kernel))) | apply PrefixHead.append)))))))
  | route μ p k port =>
    cases port <;> try exact False.elim hg
    all_goals dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.Spelling.routeSpell,
          Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    all_goals ((
                  (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append)))))))
  | resetStart μ p t => exact False.elim hg
  | gate μ p => exact False.elim hg

theorem dly_boundary_cases (g : Tile.Construction.Passes.Delay.Core.Label) (hg : ¬ OtherDly g) :
    (∃ μ p t, g = .resetStart μ p t) ∨
    (∃ μ p k, g = .route μ p k .tailFork) ∨
    (∃ μ p k n, g = .route μ p k (.excursionEdge n)) ∨
    (∃ μ p, g = .gate μ p) := by
  cases g with
  | resetStart μ p t => exact Or.inl ⟨μ,p,t,rfl⟩
  | gate μ p => exact Or.inr (Or.inr (Or.inr ⟨μ,p,rfl⟩))
  | route μ p k port =>
    cases port with
    | tailFork => exact Or.inr (Or.inl ⟨μ,p,k,rfl⟩)
    | excursionEdge n => exact Or.inr (Or.inr (Or.inl ⟨μ,p,k,n,rfl⟩))
    | _ => exact False.elim (hg trivial)
  | _ => exact False.elim (hg trivial)

theorem reset_chars (μ : Mode) (p : Parity) (t : Tile.Construction.Passes.Delay.Core.ResetToken) :
    (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t).toList[7]? = some 'r' ∧
    (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t).toList[13]? =
        some 's' := by
  constructor <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell]
  all_goals repeat (apply char_append)
  all_goals decide

theorem tail_chars (μ : Mode) (p : Parity) (k : DKey) :
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork).toList[7]? = some 'r' ∧
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork).toList[13]? =
        some 't' := by
  constructor <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  all_goals repeat (apply char_append)
  all_goals decide

theorem excursion_char (μ : Mode) (p : Parity) (k : DKey) (n : Nat) :
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k (.excursionEdge n)).toList[7]? =
        some 'e' := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  repeat (apply char_append)
  decide

theorem dly_gate_preimage (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4)
    (μ : Mode) (p : Parity)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p,r)) :
    g = .gate μ p := by
  have hb : (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 =
      Tile.Construction.Family.F0DelayTagged.gateBase μ p := by
    exact (Tile.Construction.Passes.Delay.DepositRepairLabels.render_no_at_injective _ _ _ r
      (Tile.Construction.Passes.Delay.DepositSignature.noAt_taggedSpell g)
      (Tile.Construction.Passes.Delay.DepositSignature.noAt_gateBase μ p) h).1
  by_cases hg : OtherDly g
  · exact False.elim ((other_dly_head g hg).ne_query (gate_query μ p) hb)
  · rcases dly_boundary_cases g hg with ⟨ν,q,t,rfl⟩ | ⟨ν,q,l,rfl⟩ | ⟨ν,q,l,n,rfl⟩ | ⟨ν,q,rfl⟩
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell] at hc
      rw [(reset_chars ν q t).1,gate_namespace μ p] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell] at hc
      rw [(tail_chars ν q l).1,gate_namespace μ p] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell] at hc
      rw [excursion_char ν q l n,gate_namespace μ p] at hc
      contradiction
    · have hk : (ν,q) = (μ,p) := Tile.Construction.Family.F0DelayTagged.gateBase_injective hb
      cases hk
      rfl

end Tile.Construction.Passes.Delay.DepositFBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem bangs_first : Tile.Construction.Passes.Delay.DepositRepairLabels.bangs.toList[0]? =
    some '!' := by
  simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.bangs,String.toList_ofList,
      List.replicate_succ,
    List.getElem?_cons_zero]

theorem freshBase_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase a).toList[0]? = some '!' := by
  dsimp only [Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase]
  apply char_append
  apply char_append
  exact bangs_first

theorem freshRendered_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (j : Fin 4) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j).toList[0]? =
        some '!' := by
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
      Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact freshBase_first a
  · apply char_append
    apply char_append
    exact freshBase_first a

theorem fresh_ne_gate (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) (j r : Fin 4)
    (μ : Mode) (p : Parity) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j ≠
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p,r) := by
  intro h
  have hh := freshRendered_first a j
  rw [render_eq_frame] at h
  rw [h,frame_char (Tile.Construction.Family.F0DelayTagged.gateBase μ p) r 0 'c'
      (gate_char_zero μ p)] at hh
  contradiction

theorem mem_newFibre (e : Direction 3) (g : GluePort String) (t : PhysicalTile 3 String) :
    t ∈ newFibre e g ↔ t ∈ N ∧ t e = g := Finset.mem_filter

theorem render_freshTag (a : Params) (n : Nat) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render ((Tile.Construction.Family.FrameAction.standard
        String).rotLabel j (freshTag a n)) =
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j := by
  simp only [freshTag,Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk,zero_add,Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered]

theorem serialPort_source {α : Type} (din : Direction 3) (input : α)
    (out : Option (Direction 3 × α)) (e : Direction 3) (g : α)
    (h : serialPort din input out e = some g) :
    (e = din ∧ input = g) ∨ (∃ d, out = some (d,g) ∧ e = d) := by
  unfold serialPort at h
  split_ifs at h with hin
  · exact Or.inl ⟨hin,Option.some.inj h⟩
  · cases ho : out with
    | none => simp only [ho] at h; cases h
    | some dg =>
      rcases dg with ⟨d,l⟩
      simp only [ho] at h
      split_ifs at h with hd
      · obtain rfl := Option.some.inj h
        exact Or.inr ⟨d,rfl,hd⟩

theorem frame_face_eq (j : Fin 4) (e d : Direction 3)
    (h : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e = d) :
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := by
  calc
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) :=
      (Equiv.apply_symm_apply _ e).symm
    _ = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := congrArg _ h

/-- Every face follows the actual serial constructor: its initial reset,
preceding fresh edge, current fresh output, or declared old final handoff. -/
theorem newTile_face_source (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (0 < i.val ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1)) j) ∨
    (∃ hi : i.val+1 < (newPoints a).length,
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j (internalOut a i hi) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) j) ∨
    (∃ d l, ¬ i.val+1 < (newPoints a).length ∧
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
          some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rw [newTile,renderTile_face] at h
  obtain ⟨raw,hraw,hspell⟩ := Option.map_eq_some_iff.mp h
  change serialPort (newInputFace a i) (newInput a i) (newOutput a i)
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) = some raw at hraw
  rcases serialPort_source _ _ _ _ _ hraw with hin | ⟨d,hout,hd⟩
  · have he := frame_face_eq j e (newInputFace a i) hin.1
    have hs : Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (newInput a i)) = g := by
      rw [hin.2]
      exact hspell
    by_cases hz : i.val = 0
    · left
      refine ⟨hz,he,?_⟩
      rw [newInput,if_pos hz] at hs
      exact hs.symm
    · right; left
      refine ⟨by omega,he,?_⟩
      rw [newInput,if_neg hz,render_freshTag] at hs
      exact hs.symm
  · by_cases hi : i.val+1 < (newPoints a).length
    · rw [newOutput,dif_pos hi] at hout
      have hp := Option.some.inj hout
      have hdir := congrArg Prod.fst hp
      have hlabel := congrArg Prod.snd hp
      dsimp only [Prod.snd] at hlabel
      right; right; left
      refine ⟨hi,frame_face_eq j e (internalOut a i hi) (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (freshTag a i.val)) =
              g := by
        rw [hlabel]
        exact hspell
      exact hs.symm.trans (render_freshTag a i.val j)
    · rw [newOutput,dif_neg hi] at hout
      obtain ⟨pair,hfinal,hpair⟩ := Option.map_eq_some_iff.mp hout
      have hdir := congrArg Prod.fst hpair
      have hlabel := congrArg Prod.snd hpair
      dsimp only [Prod.snd] at hlabel
      right; right; right
      refine ⟨pair.1,pair.2,hi,hfinal,frame_face_eq j e pair.1 (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered pair.2 j =
          g := by
        change Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
              (Tile.Construction.Family.F0DelayTagged.taggedSpell pair.2)) = g
        rw [hlabel]
        exact hspell
      exact hs.symm

/-- The boundary consumer needs only the two endpoint kinds or a fresh
internal label; both indexed fresh cases above retain their source frame. -/
theorem newTile_boundary_or_fresh (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (∃ n, g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j) ∨
    (∃ d l, Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rcases newTile_face_source a j i e g h with hreset | hprev | hnext | hfinal
  · exact Or.inl hreset
  · exact Or.inr (Or.inl ⟨i.val-1,hprev.2.2⟩)
  · obtain ⟨hi,_,hg⟩ := hnext
    exact Or.inr (Or.inl ⟨i.val,hg⟩)
  · obtain ⟨d,l,_,hf,he,hg⟩ := hfinal
    exact Or.inr (Or.inr ⟨d,l,hf,he,hg⟩)

end Tile.Construction.Passes.Delay.DepositRepairInternal



end

-- source: Tile.Construction.Passes.Delay.DepositOldBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositOldBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositFBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem nonF_or_F (f : Tile.Construction.Labels.Inventory.Fam) : NonF f ∨ ∃ j, f = .f j := by
  cases f with
  | f j => exact Or.inr ⟨j,rfl⟩
  | _ => exact Or.inl trivial

theorem F_stock (j : Fin 4) :
    (Tile.Construction.Family.F0.family j).stock =
      (((Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).stock ∪
          (dlyComponent j).stock) ∪
        (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).stock) ∪
        (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).stock ∪
        (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).stock := by
  simp only [Tile.Construction.Family.F0.family,Tile.Construction.Family.F0.baseFamily,
    Tile.Construction.Family.F0.taggedFamily,Tile.Construction.Family.F0Four.family,
    Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent,dlyComponent,
        Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent,
    Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent,
        Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent,
    Tile.Construction.Family.Family.stock_lift,Tile.Construction.Family.Family.stock_frame,
        Tile.Construction.Family.Family.stock_union,Finset.image_union]

theorem U0_gate_fibre (r : Fin 4) (μ : Mode) (p : Parity) :
    Tile.Construction.Labels.Inventory.r5Inventory.fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) =
      {Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU r μ p} := by
  ext t
  constructor
  · intro ht
    obtain ⟨hs,hface⟩ := (Tile.Construction.Family.Inventory.mem_fibre
        (I := Tile.Construction.Labels.Inventory.r5Inventory) (t := t)).mp ht
    obtain ⟨f,hf⟩ := (Tile.Construction.Family.Inventory.mem_stock
        (I := Tile.Construction.Labels.Inventory.r5Inventory) (t := t)).mp hs
    rcases nonF_or_F f with hn | ⟨j,rfl⟩
    · have hempty := (nonF_foreign f hn).2 μ p r zm
      have hm : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family f).fibre zm
          (some (Tile.Construction.Family.F0DelayTagged.render
              (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hf,hface⟩
      rw [hempty] at hm
      exact False.elim (Finset.notMem_empty t hm)
    · have hm : t ∈ (Tile.Construction.Family.F0.family j).fibre zm
          (some (Tile.Construction.Family.F0DelayTagged.render
              (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hf,hface⟩
      rw [F_gate_fibre,Tile.Construction.Passes.Delay.DepositTravelBoundary.trv_gate_fibre] at hm
      by_cases hj : j = r
      · simpa only [hj,ite_true] using hm
      · simp only [hj,ite_false,Finset.notMem_empty] at hm
  · intro ht
    obtain rfl := Finset.mem_singleton.mp ht
    apply (Tile.Construction.Family.Inventory.mem_fibre
        (I := Tile.Construction.Labels.Inventory.r5Inventory)
      (t := Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU r μ p)).mpr
    refine ⟨(Tile.Construction.Family.Inventory.mem_stock
        (I := Tile.Construction.Labels.Inventory.r5Inventory)
      (t := Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU r μ p)).mpr
          ⟨Tile.Construction.Labels.Inventory.Fam.f r,?_⟩,
      Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU_face r μ p⟩
    change Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU r μ p ∈
        (Tile.Construction.Family.F0.family r).stock
    rw [F_stock]
    simp only [Finset.mem_union]
    exact Or.inl
        (Or.inl (Or.inl (Or.inl (Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU_mem
        r μ p))))

theorem U5_gate_fibre (r : Fin 4) (μ : Mode) (p : Parity) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) =
      {Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU r μ p} := by
  rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.U5_fibre_gate,U0_gate_fibre]

theorem travel_receiver_survives (r : Fin 4) (μ : Mode) (p : Parity) :
    Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU r μ p ∉
        Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  intro ht
  obtain ⟨e,ν,q,ph,b,f,z,n,k,he⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx _ ht
  exact Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU_no_dlyx r μ p e k ν q ph b f
      z n he

end Tile.Construction.Passes.Delay.DepositOldBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositRepairFibres
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem star_fibre (e : Direction 3) (g : GluePort String) :
    starInventory.fibre e g =
      (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e g \ E) ∪
          newFibre e g := by
  ext t
  simp only [Tile.Construction.Family.Inventory.mem_fibre,mem_star_iff,Finset.mem_union,
      Finset.mem_sdiff,mem_newFibre]
  tauto

theorem final_gate_direction (a : Params) (d : Direction 3)
    (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l))
    (μ : Mode) (p : Parity) (hl : l = .gate μ p) : d = zp := by
  obtain ⟨ph,b,f,z,hk⟩ := key_deposit a
  cases z <;> simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal,hk]
                  at hf <;>
    cases hf <;> simp_all

theorem N_gate_empty (r : Fin 4) (μ : Mode) (p : Parity) :
    newFibre zm (some (Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hface⟩ := (mem_newFibre _ _ t).mp ht
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff t).mp hs
  rcases newTile_boundary_or_fresh a j i _ _ hface with
    ⟨_,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,l,hf,he,hspell⟩
  · have hg := Tile.Construction.Passes.Delay.DepositFBoundary.dly_gate_preimage
      (.resetStart a.1 a.2.1 (.live (key a))) j r μ p hspell.symm
    cases hg
  · exact fresh_ne_gate (fields a n) j r μ p hfresh.symm
  · have hg := Tile.Construction.Passes.Delay.DepositFBoundary.dly_gate_preimage l j r μ p
      hspell.symm
    obtain rfl := final_gate_direction a d l hf μ p hg
    have hdir := congrArg (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm)
        he
    have hz : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm zm = zm :=
      Tile.Construction.Passes.Delay.DepositTravelBoundary.zm_frame j
    simp only [hz,Equiv.symm_apply_apply] at hdir
    exact (by decide : zm ≠ zp) hdir

theorem star_singleton_retained (e : Direction 3) (g : GluePort String)
    (t : PhysicalTile 3 String)
    (hold : Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e g = {t})
        (hsurvive : t ∉ E)
    (hnew : newFibre e g = ∅) : starInventory.fibre e g = {t} := by
  rw [star_fibre,hold,hnew,Finset.union_empty]
  ext u
  simp only [Finset.mem_sdiff,Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · intro h
    subst u
    exact ⟨rfl,hsurvive⟩

/-- The source launch carries its already normalized frame r. A producer
in frame j uses this theorem at r=1+j through the accepted gate renderer. -/
theorem travel_gate_fibre_proof (r : Fin 4) (μ : Mode) (p : Parity) :
    starInventory.fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) =
      {Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU r μ p} := by
  apply star_singleton_retained
  · exact Tile.Construction.Passes.Delay.DepositOldBoundary.U5_gate_fibre r μ p
  · exact Tile.Construction.Passes.Delay.DepositOldBoundary.travel_receiver_survives r μ p
  · exact N_gate_empty r μ p

end Tile.Construction.Passes.Delay.DepositRepairFibres



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.DepositRepairFibres in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.DepositProbeTailBoundary in
open Tile.Construction.Passes.Delay.DepositRepairStock in
theorem solution :
    ∀ (r : Fin 4) (μ : Mode) (p : Parity),
    starInventory.fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) =
      {Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU r μ p} :=
  @Tile.Construction.Passes.Delay.DepositRepairFibres.travel_gate_fibre_proof
end
