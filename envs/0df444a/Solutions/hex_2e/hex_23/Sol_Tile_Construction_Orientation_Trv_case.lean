-- Prove2me | solution 1 for Tile.Construction.Orientation.Trv.case
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:18:18.951746+00:00
-- url     : https://prove2.me/submissions/be5eb917-0cfc-4f77-b5b3-ef42cc7d3b61

import Theorems.hex_4c.hex_f7.Thm_Tile_Construction_Passes_Tdn_StructJ_allShapesN
import Theorems.hex_1b.hex_6c.Thm_Tile_Construction_Family_OwnedFamGroupB_stitch_source_stem
import Theorems.hex_e4.hex_a6.Thm_Tile_Construction_Passes_Tdm_StationRegistration_NativeReceiver_star_station
import Definitions.hex_f4.hex_47.Def_Tile_Construction_Travel_SourceRegistrationTotal_grp
import Theorems.hex_8f.hex_d2.Thm_Tile_Construction_Family_ProbeTailOwnForeign_drp_grammar
import Theorems.hex_2a.hex_51.Thm_Tile_Construction_Family_OwnedFamGroupB_race55_grammar
import Theorems.hex_70.hex_11.Thm_Tile_Construction_Orientation_Trv_f_ne_dormant
import Theorems.hex_f5.hex_9e.Thm_Tile_Construction_Family_OwnedFamGroupA_originGate_grammar
import Theorems.hex_a1.hex_6e.Thm_Tile_Construction_FrameZero_ReaderDrop_old_fibre_empty_of_disjoint
import Definitions.hex_22.hex_71.Def_Tile_Construction_Labels_LabelOwnershipR1FrameZero
import Theorems.hex_8c.hex_4d.Thm_Tile_Construction_Family_OwnedFamGroupA_leg_grammar
import Theorems.hex_23.hex_ed.Thm_Tile_Construction_Family_OwnedFamCbp_cbp_grammar
import Theorems.hex_3b.hex_cc.Thm_Tile_Construction_Travel_TrvRouteAdmitted_star_role
import Theorems.hex_cc.hex_6f.Thm_Tile_Construction_Travel_J_allShapesT
import Theorems.hex_f6.hex_cb.Thm_Tile_Construction_Passes_Delay_TailRegistration_star_lo3_fibre
import Theorems.hex_a7.hex_a7.Thm_Tile_Construction_Passes_Tdn_RouteReceiving_f_lo3
import Theorems.hex_5d.hex_8b.Thm_Tile_Construction_Passes_Tdn_RouteReceiving_N_lo3_ne
import Theorems.hex_f1.hex_36.Thm_Tile_Construction_Passes_Tdn_Lo3NonF_nonF_lo3_zm
import Theorems.hex_11.hex_8f.Thm_Tile_Construction_Family_OwnedFamGroupB_seed_grammar
import Theorems.hex_e0.hex_6b.Thm_Tile_Construction_Family_OwnedFamGroupA_originSeal_grammar
import Theorems.hex_59.hex_2d.Thm_Tile_Construction_Family_OwnedFamRet_retSide_grammar
import Theorems.hex_a4.hex_01.Thm_Tile_Construction_Family_ProbeTailOwnForeign_q6d_grammar
import Theorems.hex_10.hex_1c.Thm_Tile_Construction_Orientation_Trv_station_case_aux
import Theorems.hex_41.hex_33.Thm_Tile_Construction_Passes_Delay_DepositRepairFibres_travel_gate_fibre
import Theorems.hex_47.hex_8f.Thm_Tile_Construction_Family_OwnedFamGroupA_fan_grammar
import Theorems.hex_f5.hex_1f.Thm_Tile_Construction_Family_OwnedFamRet_ret_grammar
import Theorems.hex_45.hex_bd.Thm_Tile_Construction_Passes_Tdn_StationRegistration_NativeReceiver_station_of_incoming_lo3
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Travel.TrvControl
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvKey

@[simp] theorem stateName_initial_D : stateName (initial .D) = .header .D := by decide

@[simp] theorem stateName_initial_T : stateName (initial .T) = .header .T := by decide

end Tile.Construction.Travel.TrvControl



end

-- source: Tile.Checker.TreeStock
section

set_option autoImplicit false

namespace Tile.Checker.TreeStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.IndexTree

variable (N : ℕ)

variable {N}

namespace Stock

variable (s : Stock)

/-- Case analysis over the six directions of the cubic grid. -/
theorem dir_cases (P : Direction 3 → Prop) (h1 : P xm) (h2 : P xp) (h3 : P ym) (h4 : P yp)
    (h5 : P zm) (h6 : P zp) : ∀ d, P d := by
  rintro ⟨a, sg⟩
  fin_cases a <;> cases sg <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

variable {s}

variable (s)

variable {s}

variable (s)

variable {s}

end Stock

end Tile.Checker.TreeStock



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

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

theorem gen_surjective (i : R.Index) : ∃ r : R.RawIndex, R.faces r = R.gen i :=
  R.mem_stock_iff.mp i.2

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Family.SelectKeyedRoute
section

set_option autoImplicit false

namespace Tile.Construction.Family.SelectKeyedRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank faces of a serial cell have one of its two endpoint provenances. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

end Tile.Construction.Family.SelectKeyedRoute



end

-- source: Tile.Construction.Labels.CDprime
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprime

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank serial faces come from one of the two specified pairs. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

/-- Classify both serial endpoints or an internal edge by the independent grammar. -/
theorem sourceFaces_portFace (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) : PortFace d p := by
  cases r with
  | c i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | cont i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | fork =>
    simp only [sourceFaces] at h
    split_ifs at h with h₁ h₂ h₃ <;>
      simp only [Option.some.injEq] at h
    all_goals subst p; simp_all [PortFace]
  | stop =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [PortFace]

end Tile.Construction.Labels.CDprime



end

-- source: Tile.Construction.Frames.Frozen
section

set_option autoImplicit false

namespace Tile.Construction.Frames.Frozen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

@[simp] theorem family_gen_zero (F : Tile.Construction.Family.Family String) (i : F.Index) :
    (family (0 : Fin 4) F).gen i = F.gen i := by
  simp [family, Tile.Construction.Family.Family.map]

end Tile.Construction.Frames.Frozen



end

-- source: Tile.Construction.Labels.LegSource
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LegSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Every live constructor face has a label from the finite source grammar. -/
theorem tile_face (r : Role) (e : Direction 3) (s : String)
    (h : tile r e = some s) : ∃ l : Label, s = spell l := by
  unfold tile Tile.Construction.Family.FamiliesSmall.mk at h
  split_ifs at h <;>
    obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp h <;> exact ⟨l,hl.symm⟩

end Tile.Construction.Labels.LegSource



end

-- source: Tile.Construction.Labels.CDprimeSourceSpell
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprimeSourceSpell

open Tile.ATAM Tile.Geometry

open Tile.Construction.Labels.CDprime

/-- A source face satisfies the independent direction/port grammar after
rendering. The proof eliminates a single optional face, not a stock. -/
theorem stringFamily_faceLabelsIn : stringFamily.FaceLabelsIn baseAllows := by
  intro r d s h
  obtain ⟨p, hp, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨p, sourceFaces_portFace r d p hp, hs⟩

end Tile.Construction.Labels.CDprimeSourceSpell



end

-- source: Tile.Construction.Family.OriginE
section

set_option autoImplicit false

namespace Tile.Construction.Family.OriginE

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OriginEProbeData

theorem probeRace_eq (j : Fin 4) : probeRace j = taggedFamily.map (rotate j) := by
  unfold probeRace
  rfl

theorem retCd_eq (j : Fin 4) : retCd j =
    (Tile.Construction.Family.OriginERetCDData.nativeFamily.map (GlueLift.liftTile tag)).map
        (rotate j) := by
  unfold retCd
  rfl

end Tile.Construction.Family.OriginE



end

-- source: Tile.Construction.Passes.Lift.SpellChars
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Prefix.State (bitsCode)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem boolCode_eq (b : Bool) : boolCode b = String.ofList (boolChars b) := by
  cases b <;> rfl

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
  | start p =>
      change "PROBE6.S.b1.seen0.p" ++ bitsCode p.1 = String.ofList
          (['P', 'R', 'O', 'B', 'E', '6', '.', 'S', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | digits0 p =>
      change "PROBE6.P.b1.seen0.p" ++ bitsCode p.1 = String.ofList
          (['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | digits1 borrow p =>
      change "PROBE6.P.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++
          bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      rfl
  | ending borrow p =>
      change "PROBE6.E.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++
          bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      rfl
  | done borrow =>
      change "PROBE6.DONE.b" ++ boolCode borrow ++ ".seen1.p" =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'D', 'O', 'N', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'])
      rewrite [String.ofList_append, String.ofList_append, boolCode_eq]
      rfl

end Tile.Construction.Passes.Lift.SpellChars



end

-- source: Tile.Construction.Prefix.ProbeTailForkReplacementDesign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem newFork_output (j s : Fin 4) (p : Bool) :
    newFork j s p (outputDir j) = some (seamLabel s p) := by
  unfold newFork
  exact if_pos rfl

theorem newFork_off_output (j s : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : newFork j s p d = oldFork j p d := by
  simp only [newFork, if_neg h]

end Tile.Construction.Prefix.ProbeTailForkReplacementDesign



end

-- source: Tile.Construction.Prefix.PrefixeTypedEven
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedEven

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixeTypedOff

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

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

section Shear

variable (base : LL → String)

end Shear

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

theorem faceF_mono {L L' : List Ent} (h : ∀ x ∈ L, x ∈ L') {en : Ent} {e : Direction 3}
    (hf : FaceF L en e) : FaceF L' en e := by
  rcases hf with h1 | h1 | ⟨l, hl, (⟨hp, n, hn, he⟩ | h2)⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inl ⟨hp, n, h n hn, he⟩⟩)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inr h2⟩)

theorem faceOK_sound {en : Ent} {next : Option Ent} {e : Direction 3} {L : List Ent}
    (hn : ∀ n, next = some n → n ∈ L) (h : faceOK en next e = true) : FaceF L en e := by
  unfold faceOK at h
  cases ht : en.t e with
  | none => exact Or.inl ht
  | some l =>
    rw [ht] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · right; right
      refine ⟨l, ht, ?_⟩
      cases hp : isPriv l
      · rw [hp] at h
        simp only [Bool.false_eq_true, if_false, beq_iff_eq] at h
        exact Or.inr ⟨rfl, h⟩
      · rw [hp] at h
        simp only [if_true] at h
        cases next with
        | none => simp at h
        | some n =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact Or.inl ⟨rfl, n, hn n rfl, h.1, h.2⟩

/-- Every entry of a checked station has an admissible receiving label and
the face grammar. -/
theorem stationCk_ents {p : Parity} {b final : Bool} :
    ∀ (pred : Pt) (L : List Ent), stationCk p b final pred L = true →
      ∀ en ∈ L, inOK p b en = true ∧ ∀ e, FaceF L en e
  | _, [], _ => by simp
  | pred, [en], h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1.1, fun e => faceOK_sound (by simp) (h.1.2 e (mem_dirs e))⟩
  | pred, en :: en' :: rest, h => by
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h1, fun e => faceOK_sound (by simp) (h2 e (mem_dirs e))⟩
    · obtain ⟨a, b'⟩ := stationCk_ents en.c (en' :: rest) h4 x hx
      exact ⟨a, fun e => faceF_mono (fun y hy => List.mem_cons_of_mem _ hy) (b' e)⟩

/-- In a list whose private receiving labels are distinct, the search for an
entry's private label finds that entry. -/
theorem find_inLab {L : List Ent} (hnd : (privLabs L).Nodup) {en : Ent} (hen : en ∈ L)
    (hp : isPriv (inLab en) = true) : L.find? (fun x => inLab x == inLab en) = some en := by
  induction L with
  | nil => simp at hen
  | cons x xs ih =>
    by_cases hx : inLab x = inLab en
    · rw [List.find?_cons_of_pos (by simp [hx])]
      by_cases hxe : x = en
      · rw [hxe]
      · exfalso
        have hen' : en ∈ xs := by
          rcases List.mem_cons.mp hen with h | h
          · exact absurd h.symm hxe
          · exact h
        have hpx : isPriv (inLab x) = true := hx ▸ hp
        simp only [privLabs, List.map_cons, List.filter_cons, hpx, if_true] at hnd
        have hmem : inLab en ∈ (xs.map inLab).filter isPriv :=
          List.mem_filter.mpr ⟨List.mem_map_of_mem hen', hp⟩
        exact (List.nodup_cons.mp hnd).1 (hx ▸ hmem)
    · rw [List.find?_cons_of_neg (by simp [hx])]
      have hen' : en ∈ xs := by
        rcases List.mem_cons.mp hen with h | h
        · exact absurd (congrArg inLab h.symm) hx
        · exact h
      have hnd' : (privLabs xs).Nodup := by
        unfold privLabs at hnd ⊢
        simp only [List.map_cons, List.filter_cons] at hnd
        split_ifs at hnd
        · exact (List.nodup_cons.mp hnd).2
        · exact hnd
      exact ih hnd' hen'

theorem allLab_sound {f : LL → Bool} {t : PhysicalTile 3 LL} (h : allLab f t = true)
    (e : Direction 3) (l : LL) (ht : t e = some l) : f l = true := by
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  rw [ht] at this
  exact this

theorem loTile_nxt (p : Parity) (n : ℕ) (t : PhysicalTile 3 LL) (h : loTileL p n = some t) :
    allLab isNxt t = true := by
  unfold loTileL at h
  cases p <;> rcases n with _ | _ | _ | n <;>
    simp [loPieceL, evenLoTailL, oddLoTailL] at h <;> subst h <;> decide

theorem guideTile_nxt : ∀ i : Fin 63, allLab isNxt (guideTileL i) = true := by decide

theorem forkTile_nxt : allLab isNxt forkTileL = true := by decide

theorem readerTile_cur : ∀ (b : Bool) (r : Tile.Construction.Passes.Lift.Lft1Reader.Role),
    allLab isCur (readerTileL b r) = true := by decide

attribute [local irreducible] stockG

theorem tileEqB_sound {t t' : PhysicalTile 3 LL} (h : tileEqB t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

theorem recvF_eq_of {p : Parity} {l : LL} {en : Ent}
    (h : (match recvF p l with
      | some t => tileEqB t en.t
      | none => false) = true) : recvF p l = some en.t := by
  cases hr : recvF p l with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some t => rw [hr] at h; rw [tileEqB_sound h]

theorem inFace_some {p : Parity} {b : Bool} {en : Ent} (h : inOK p b en = true) :
    en.t en.ind = some (inLab en) := by
  simp only [inOK, Bool.and_eq_true] at h
  have hs := h.1
  unfold inLab
  cases ht : en.t en.ind with
  | none => rw [ht] at hs; exact absurd hs (by simp)
  | some l => rfl

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.FrameZero.Probe
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Probe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact retained source-role provenance for the reset component. -/
theorem mem_reset_stock (t : PhysicalTile 3 String) :
    t ∈ resetFamily.stock ↔ ∃ r : Tile.Construction.Prefix.ProbeResetLN.Role,
      keepReset r = true ∧ Tile.Construction.Prefix.ProbeResetLN.faces r = t := by
  rw [Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨r, hr⟩, ht⟩
    exact ⟨r, hr, ht⟩
  · rintro ⟨r, hr, ht⟩
    exact ⟨⟨r, hr⟩, ht⟩

end Tile.Construction.FrameZero.Probe



end

-- source: Tile.Construction.FrameZero.Seed
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Seed

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact source-role membership for Z10B support. -/
theorem mem_support_stock (t : PhysicalTile 3 String) :
    t ∈ legSupportFamily.stock ↔
      ∃ r ∈ Tile.Construction.Labels.LegSource.roles,
        keepSupport r = true ∧ Tile.Construction.Labels.LegSource.tile r = t := by
  rw [legSupportFamily, Tile.Construction.Family.Family.stock_ofList]
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, hk⟩, ht⟩
    exact ⟨r, hr, hk, ht⟩
  · rintro ⟨r, hr, hk, ht⟩
    exact ⟨r, ⟨hr, hk⟩, ht⟩

/-- The source seed block is exactly the union of its four named roles. -/
theorem family_stock : family.stock =
    legSupportFamily.stock ∪ controllerFamily.stock ∪
      predecessorFamily.stock ∪ rootFamily.stock := by
  simp [family, Tile.Construction.Family.Family.stock_union]

theorem mem_predecessor_stock (t : PhysicalTile 3 String) :
    t ∈ predecessorFamily.stock ↔ t = predecessorTile := by
  rw [predecessorFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

theorem mem_root_stock (t : PhysicalTile 3 String) :
    t ∈ rootFamily.stock ↔ t = rootTile := by
  rw [rootFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

end Tile.Construction.FrameZero.Seed



end

-- source: Tile.Construction.FrameZero.DropFamily
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.DropSource

/-- Exact whole-tile provenance from an occurrence list. -/
theorem mem_occurrence_stock (out : List TileAt) (t : PhysicalTile 3 String) :
    t ∈ (occurrenceFamily out).stock ↔ ∃ q, (q,t) ∈ out := by
  rw [Tile.Construction.Family.Family.mem_stock]
  change (∃ i : Fin out.length, (out[i]).2 = t) ↔ ∃ q, (q,t) ∈ out
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨(out[i]).1, ?_⟩
    have hm := List.getElem_mem i.isLt
    have hp : out[i] = ((out[i]).1,t) := Prod.ext rfl hi
    rw [← hp]
    exact hm
  · rintro ⟨q, hq⟩
    obtain ⟨i, hi, ht⟩ := List.getElem_of_mem hq
    exact ⟨⟨i,hi⟩, congrArg Prod.snd ht⟩

theorem mem_private_stock (t : PhysicalTile 3 String) :
    t ∈ privateFamily.stock ↔ ∃ q, (q,t) ∈ privateTiles := mem_occurrence_stock _ _

theorem family_stock : family.stock = oldFamily.stock ∪ privateFamily.stock :=
  Tile.Construction.Family.Family.stock_union _ _

end Tile.Construction.FrameZero.Drop



end

-- source: Tile.Construction.FrameZero.ReaderDrop
section

set_option autoImplicit false

set_option linter.unnecessarySimpa false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.FrameZero.ReaderDrop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.DropSource Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.ReaderRoute

/-- The private source writer excludes any query distinct from its preserved
launch and its outer namespace. This only inverts the private label map. -/
theorem private_fibre_empty_of_disjoint (query : String) (e : Direction 3)
    (hlaunch : Tile.Construction.Labels.DRPString.portLabel ≠ query)
    (hprivate : ∀ g, "DRP7_Q6SER_PRIVATE:" ++ g ≠ query) :
    Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some query) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨q, hq⟩ := (Tile.Construction.FrameZero.Drop.mem_private_stock t).mp hs
  obtain ⟨u, _, hu⟩ := List.mem_map.mp hq
  cases hu
  change (u.2 e).map (fun l => if l = Tile.Construction.Labels.DRPString.portLabel then l
    else "DRP7_Q6SER_PRIVATE:" ++ l) = some query at hf
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hf
  split_ifs at hg with he
  · exact hlaunch (he ▸ hg)
  · exact hprivate g hg

end Tile.Construction.FrameZero.ReaderDrop



end

-- source: Tile.Construction.FrameZero.ApexSeamRepair
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem seamFork_output (j : Fin 4) (p : Bool) :
    seamFork j p (outputDir j) = some (seamLabel (j + 2) p) :=
  newFork_output j (j + 2) p

theorem seamFork_off_output (j : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : seamFork j p d = oldFork j p d :=
  newFork_off_output j (j + 2) p d h

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Prefix.PrefixeTypedProbe
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedProbe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.PrefixeTypedOff

open Tile.Construction.Passes.Lift.SpellChars (nameChars sourceName_eq)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem nameChars_cons (s : State) : ∃ r : List Char, nameChars s = 'P' :: r := by
  cases s <;> exact ⟨_, rfl⟩

theorem ofList_P (r : List Char) : String.ofList ('P' :: r) = "P" ++ String.ofList r := by
  have h1 : ("P" : String) = String.ofList ['P'] := by rfl
  rewrite [h1, ← String.ofList_append]
  rfl

/-- **Every PROBE state name begins with `P`.** -/
theorem probe_name_stem (s : State) : ∃ r : String, sourceName s = "P" ++ r := by
  obtain ⟨r, hr⟩ := nameChars_cons s
  exact ⟨String.ofList r, by rw [sourceName_eq, hr, ofList_P]⟩

/-- A face of a repaired tile is a face of the tile, or its `yp` face tagged `#side0`. -/
theorem repair_face (t : PhysicalTile 3 String) (d : Direction 3) (ℓ : String)
    (h : Tile.Construction.FrameZero.Probe.repair t d = some ℓ) :
    t d = some ℓ ∨ ∃ ℓ0, t Tile.Checker.TreeStock.yp = some ℓ0 ∧ ℓ = ℓ0 ++ "#side0" := by
  unfold Tile.Construction.FrameZero.Probe.repair at h
  split_ifs at h
  · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
    split_ifs at h
    · obtain ⟨ℓ0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or.inr ⟨ℓ0, h0, rfl⟩
    · exact Or.inl h
  · exact Or.inl h

end Tile.Construction.Prefix.PrefixeTypedProbe



end

-- source: Tile.Construction.Prefix.PrefixeTypedFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.PrefixeTypedOff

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

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem prefix_append_str {p a : String} (h : p.toList <+: a.toList) (b : String) :
    p.toList <+: (a ++ b).toList := by
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

/-- **Every Q6SER state name begins with `Q6SER.`** (one case per state constructor). -/
theorem q6ser_name_stem (s : Tile.Construction.Prefix.State.State) :
    ∃ r, Tile.Construction.Prefix.State.sourceName s = "Q6SER." ++ r := by
  have key : ("Q6SER." : String).toList <+: (Tile.Construction.Prefix.State.sourceName
      s).toList := by
    cases s <;>
      simp only [Tile.Construction.Prefix.State.sourceName, ← String.append_assoc,
          String.reduceAppend] <;>
      repeat (first
        | (decide)
        | apply prefix_append_str)
  obtain ⟨t, ht⟩ := key
  refine ⟨String.ofList t, ?_⟩
  calc Tile.Construction.Prefix.State.sourceName s
        = String.ofList (Tile.Construction.Prefix.State.sourceName s).toList :=
            (String.ofList_toList).symm
    _ = String.ofList ("Q6SER.".toList ++ t) := by rw [ht]
    _ = String.ofList "Q6SER.".toList ++ String.ofList t := String.ofList_append
    _ = "Q6SER." ++ String.ofList t := by rw [String.ofList_toList]

/-- A generated face of frame `j` is the frame label of a face of a source-union tile. -/
theorem family_face (j : Fin 4) (i : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).Index)
    (e : Direction 3) (l : String) (h : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen
        i e = some l) :
    ∃ t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock, ∃ d : Direction 3, ∃ ℓ : String,
      t d = some ℓ ∧ l = Tile.Construction.Frames.Frozen.label j ℓ := by
  change Tile.Construction.Frames.Frozen.tile j
      (Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.gen i) e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨ℓ, hℓ, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Prefix.Lo3PrefixEven.sourceBase i, _, ℓ, hℓ, rfl⟩

end Tile.Construction.Prefix.EvenSourceLabels



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

/-- **Every face of the reference stock is either the receiving face of its
port or points the opposite way.**  The source paths are serial: a port is
carried on exactly one receiving face (`inDir`, by the role `recvR`), and every
other occurrence is a producing face pointing `(inDir p).opposite`. -/
theorem face_spec (t : RT) (e : Direction 3) (p : Port) (h : tileOf t e = some p) :
    (t = recvR p ∧ e = inDir p) ∨ e = (inDir p).opposite := by
  cases t with
  | lu =>
    simp only [tileOf, luTile] at h
    split_ifs at h with he
    cases h
    exact Or.inl ⟨rfl, he⟩
  | stand =>
    simp only [tileOf, standTile] at h
    split_ifs at h with he
    cases h
    right
    rw [he]
    rfl
  | role r =>
    cases r with
    | tailRest i =>
      rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨he, hp⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | tailFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | middleFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | lower ph i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | west i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; rfl
        · subst he hp; rfl
    | head i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

end Good

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Travel.J
section

set_option autoImplicit false

namespace Tile.Construction.Travel.J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove spellW tile2L readerTileL readerPieceL startTileL startSecondTileL bridgeStartTileL northCornerTileL northRunTileL evenTerminalL oddTerminalL rawStorePieceL storeBridgeL changedStoreTileL nativeStorePieceL returnTileL returnBridgeL changedReturnTileL nativeReturnPathL evenLoTailL oddLoTailL changedLoTileL loPieceL nativeReturnPieceL nativeStationPieceL guideTileL guidePieceL forkTileL stationPieceL)

section Mirror

open Tile.Construction.Travel.TrvReader (Role readerPos)

theorem readerTile_eqT (p : Parity) (s : State) (b : Bool) (r : Role) :
    Tile.Construction.Travel.TrvReader.readerTile p s b r =
      relabel (spellT p s b) (readerTileL b (roleL r)) := by
  funext e
  cases r <;> cases b <;>
    simp only [Tile.Construction.Travel.TrvReader.readerTile, readerTileL, relabel, roleL] <;>
    split_ifs <;> rfl

end Mirror

section Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents find_inLab allLab_sound tileEqB_sound recvF_eq_of loTile_nxt guideTile_nxt forkTile_nxt readerTile_cur inFace_some guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

theorem tag'_priv (p : Parity) (s : State) (b : Bool) (q : State) (l : LL)
    (h : isPriv l = true) : tag' p s b q l = .prv p s b l := by
  cases l <;> simp_all [isPriv, tag']

theorem allLab_sound {f : LL → Bool} {t : PhysicalTile 3 LL} (h : allLab f t = true)
    (e : Direction 3) (l : LL) (ht : t e = some l) : f l = true := by
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  rw [ht] at this
  exact this

theorem tag'_cur (p : Parity) (s : State) (b b' : Bool) (q q' : State) (l : LL)
    (h : isCur l = true) : tag' p s b q l = tag' p s b' q' l := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isCur, tag']
  | _ => simp_all [isCur, tag']

theorem tag'_nxt (p : Parity) (s s' : State) (b b' : Bool) (q : State) (l : LL)
    (h : isNxt l = true) : tag' p s b q l = tag' p s' b' q l := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isNxt, tag']
  | _ => simp_all [isNxt, tag']

/-- Current-state labels are tagged independently of the bit and the successor. -/
theorem relabel_tag'_cur {t : PhysicalTile 3 LL} (h : allLab isCur t = true) (p : Parity)
    (s : State) (b b' : Bool) (q q' : State) :
    relabel (tag' p s b q) t = relabel (tag' p s b' q') t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag'_cur p s b b' q q' l hl)

/-- Next-state labels are tagged independently of the current state and bit. -/
theorem relabel_tag'_nxt {t : PhysicalTile 3 LL} (h : allLab isNxt t = true) (p : Parity)
    (s s' : State) (b b' : Bool) (q : State) :
    relabel (tag' p s b q) t = relabel (tag' p s' b' q) t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag'_nxt p s s' b b' q l hl)

theorem loTile_nxt (p : Parity) (n : ℕ) (t : PhysicalTile 3 LL) (h : loTileL p n = some t) :
    allLab isNxt t = true := by
  unfold loTileL at h
  cases p <;> rcases n with _ | _ | _ | n <;>
    simp [loPieceL, evenLoTailL, oddLoTailL] at h <;> subst h <;> decide

theorem guideTile_nxt : ∀ i : Fin 63, allLab isNxt (guideTileL i) = true := by decide

theorem forkTile_nxt : allLab isNxt forkTileL = true := by decide

theorem readerTile_cur : ∀ (b : Bool) (r : Tile.Construction.Passes.Lift.Lft1Reader.Role),
    allLab isCur (readerTileL b r) = true := by decide

attribute [local irreducible] stockG

theorem tileEqB_sound {t t' : PhysicalTile 3 LL} (h : tileEqB t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

theorem ShapeFacts.ent {p : Parity} {b w : Bool} (hF : ShapeFacts p b w) :
    ∀ en ∈ entsT p b w, inOK p b en = true ∧ ∀ e, FaceF (entsT p b w) en e :=
  stationCk_ents parentC _ (hF.ck false)

theorem recvF_eq_of {p : Parity} {l : LL} {en : Ent}
    (h : (match recvF p l with
      | some t => tileEqB t en.t
      | none => false) = true) : recvF p l = some en.t := by
  cases hr : recvF p l with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some t => rw [hr] at h; rw [tileEqB_sound h]

/-- **The receiving face of every station entry.**  In the context
`(p, s, b)`, the global label an entry receives has that entry (tagged) as
its unique receiver, on the entry's receiving face.  By cases on the label:
private labels by the search (distinct private labels); state-scoped labels
by their formula tile, whose tags agree because current-state tiles carry only
current-state labels and next-state tiles only next-state labels. -/
theorem recv_in (p : Parity) (s : State) (b : Bool) (hF : ShapeFacts p b (written s b))
    (en : Ent) (hen : en ∈ entsT p b (written s b)) :
    recvTile (tag p s b (inLab en)) = some (relabel (tag p s b) en.t) ∧
      dirG (tag p s b (inLab en)) = en.ind := by
  obtain ⟨hin, -⟩ := hF.ent en hen
  simp only [inOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hin
  obtain ⟨-, hpriv | ⟨⟨hcond, hind⟩, hrec⟩⟩ := hin
  · rw [tag, tag'_priv _ _ _ _ _ hpriv]
    simp only [recvTile, dirG, searchDir, searchEnt]
    rw [find_inLab hF.nodup hen hpriv]
    simp [tag]
  · have hr := recvF_eq_of hrec
    revert hcond hind hr
    generalize inLab en = l
    intro hcond hind hr
    cases l with
    | lo nxt n =>
      by_cases hn : n = 3
      · subst hn
        have hnx : nxt = false := by simpa using hcond
        subst hnx
        simp only [recvF, if_true] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, tag', Bool.false_eq_true, if_false, recvTile, recvF, tagFor, if_true,
          Option.map_some, Option.some.injEq]
        rw [← Option.some.inj hr]
        exact relabel_tag'_cur (readerTile_cur false .lu) _ _ _ _ _ _
      · have hnx : nxt = true := by simpa [hn] using hcond
        subst hnx
        simp only [recvF, hn, if_false] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, tag', if_true, recvTile, recvF, tagFor, hn, if_false, hr, Option.map_some]
        rw [relabel_tag'_nxt (loTile_nxt p n en.t hr) p (step s b) s false b]
    | ln e =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF] at hr
      have hc : allLab isCur en.t = true := by
        split_ifs at hr <;> rw [← Option.some.inj hr] <;> exact readerTile_cur _ _
      rw [relabel_tag'_cur hc p s false b (step s false) (step s b)]
    | bi =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag'_cur (hr ▸ readerTile_cur _ _) p s false b (step s false) (step s b)]
    | cp =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag'_cur (hr ▸ readerTile_cur _ _) p s false b (step s false) (step s b)]
    | branch b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | q b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | d b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | sa b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | guide g =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      have hn : allLab isNxt en.t = true := by
        cases g with
        | entrance =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact guideTile_nxt _
        | edge i =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact guideTile_nxt _
        | fork =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact forkTile_nxt
      rw [relabel_tag'_nxt hn p (step s b) s false b]
    | reset => simp at hcond
    | _ => simp [recvF] at hr

theorem inFace_some {p : Parity} {b : Bool} {en : Ent} (h : inOK p b en = true) :
    en.t en.ind = some (inLab en) := by
  simp only [inOK, Bool.and_eq_true] at h
  have hs := h.1
  unfold inLab
  cases ht : en.t en.ind with
  | none => rw [ht] at hs; exact absurd hs (by simp)
  | some l => rfl

theorem dirG_tag_nonpriv (p : Parity) (s : State) (b : Bool) (q : State) (l : LL)
    (h : isPriv l = false) : dirG (tag' p s b q l) = dirF l := by
  cases l with
  | lo nxt n => simp [tag', dirG, dirF]
  | _ => simp_all [isPriv, tag', dirG]

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

section Route

open Tile.Construction.Travel.TrvRoute (point prior)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Family.SelectKeyedRoute (Port Phase Role sourceFaces)

end Route

section RouteJ

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces)

open Tile.Construction.Passes.Out.BtermLiftJ (blockersL cellsM luTile luEntry toMove sh bodyM headCell)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Seams

open Tile.Construction.Travel.TrvKey (Key Mode receiver)

open Tile.Construction.Travel.TrvRoute (nextLaunch trvLaunch tdnLaunch resetStart)

end Seams

end Tile.Construction.Travel.J



end

-- source: Tile.Construction.Labels.LabelOwnershipR1Gates
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1Gates

open Tile.ATAM Tile.Geometry

/-- Source-key faces contain only the RET input and the frame-selected BF wire. -/
theorem source_sound (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.sourceKey j e = some l) :
    l = "c43-r1-RET:ret[D,gate]" ∨ l = Tile.Construction.Frames.FrozenBgate.bfLaunch j := by
  unfold Tile.Construction.Frames.FrozenBgate.sourceKey Tile.Construction.Family.FamiliesSmall.mk
      at h
  split_ifs at h <;> simp_all

/-- Physical rotation preserves the source grammar while adding its frame suffix. -/
theorem frameKey_sound (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.frameKey j e = some l) : allows j e l := by
  change (Tile.Construction.Frames.FrozenBgate.sourceKey j
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at h
  cases hs : Tile.Construction.Frames.FrozenBgate.sourceKey j
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    rcases source_sound j _ s hs with rfl | rfl
    · exact Or.inl hl.symm
    · exact Or.inr hl.symm

/-- Soundness for every frame of the source-shaped BGATE constructor. -/
theorem sound (j : Fin 4) :
    (Tile.Construction.Frames.FrozenBgate.family j).FaceLabelsIn (allows j) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Frames.FrozenBgate.sourceKey j := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change Tile.Construction.Frames.Frozen.tile j i.val e = some l at h
  rw [hi] at h
  exact frameKey_sound j e l h

/-- The frame-zero catalog branch obeys the same two-production grammar. -/
theorem zero_sound : Tile.Construction.Family.FamiliesSmall.bgateFamily.FaceLabelsIn
    (allows 0) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Family.FamiliesSmall.bgateKey := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change i.val e = some l at h
  rw [hi] at h
  have hs := source_sound 0 e l h
  simpa [allows] using hs

/-- All sixteen side/outer-frame gate instances share one source proof. -/
theorem side_sound (side outer : Fin 4) :
    (Tile.Construction.Frames.FrozenBgateSides.family side outer).FaceLabelsIn
        (sideAllows side outer) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Frames.FrozenBgateSides.key side outer := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change i.val e = some l at h
  rw [hi] at h
  unfold Tile.Construction.Frames.FrozenBgateSides.key at h
  by_cases he : e = Tile.Construction.Frames.FrozenBgateSides.inputDir side outer
  · exact Or.inl ⟨he, (Option.some.inj (by simpa [he] using h)).symm⟩
  · exact Or.inr ⟨he, frameKey_sound _ e l (by simpa [he] using h)⟩

/-- The installed BGATE entry uses the literal source at zero and the framed
source elsewhere; both obey the same parameterized grammar. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgate j)).FaceLabelsIn (allows j) := by
  change (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.bgateFamily
    else Tile.Construction.Frames.FrozenBgate.family j).FaceLabelsIn (allows j)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    simpa using zero_sound
  · rw [if_neg hj]
    exact sound j

/-- The installed side-gate entries are exactly the source-shaped constructors. -/
theorem installed_side_sound (side outer : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgateSide side outer)).FaceLabelsIn
      (sideAllows side outer) := by
  change (Tile.Construction.Frames.FrozenBgateSides.family side outer).FaceLabelsIn
      (sideAllows side outer)
  exact side_sound side outer

end Tile.Construction.Labels.LabelOwnershipR1Gates



end

-- source: Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch

open Tile.ATAM Tile.Geometry

/-- Each canonical physical splice index has a source role, so its occupied
faces satisfy the constructor grammar even after physical deduplication. -/
theorem source_sound :
    Tile.Construction.Prefix.Stitch.family.FaceLabelsIn sourceAllows := by
  intro i e l h
  obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Stitch.recipe.gen_surjective i
  change Tile.Construction.Prefix.Stitch.recipe.gen i e = some l at h
  rw [← hr] at h
  cases r with
  | workingReset p k => exact Or.inl ⟨p, k, h⟩
  | resetFork b => exact Or.inr (Or.inl ⟨b, h⟩)
  | periodicReturn r => exact Or.inr (Or.inr (Or.inl ⟨r, h⟩))
  | capReentry => exact Or.inr (Or.inr (Or.inr h))

/-- All source-generated frame images satisfy the rotated constructor grammar. -/
theorem frame_sound (j : Fin 4) :
    (Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j).FaceLabelsIn (allows j) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.Stitch.family.gen i) e =
      some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Prefix.Stitch.family.gen i
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    exact ⟨s, source_sound i _ s hs, hl.symm⟩

/-- The installed family uses the direct structural source at frame zero and
its physical frame images at frames one through three. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6eStitch j)).FaceLabelsIn
        (allows j) := by
  change (if j.val = 0 then Tile.Construction.Prefix.Stitch.family
    else Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j).FaceLabelsIn (allows j)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    intro i e l h
    have h0 := frame_sound (0 : Fin 4) i e l
    apply h0
    simpa [Tile.Construction.Frames.FrozenFamilies.frame,
        Tile.Construction.Frames.FrozenFamilies.source,
      Tile.Construction.Frames.Frozen.family_gen_zero] using h
  · simpa [hj] using frame_sound j

end Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch



end

-- source: Tile.Construction.Labels.LabelOwnershipR1FrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1FrameZero

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Each source generator satisfies its own face-indexed emission grammar. -/
theorem emits_sound (F : Tile.Construction.Family.Family String) :
    F.FaceLabelsIn (Emits F) := by
  intro i e l h
  exact ⟨i, h⟩

/-- A source union emits on a face through one of its two summands. -/
theorem union_sound (F G : Tile.Construction.Family.Family String)
    (P Q : Direction 3 → String → Prop)
    (hF : F.FaceLabelsIn P) (hG : G.FaceLabelsIn Q) :
    (F.union G).FaceLabelsIn (fun e l => P e l ∨ Q e l) := by
  intro i e l h
  cases i with
  | inl i => exact Or.inl (hF i e l h)
  | inr i => exact Or.inr (hG i e l h)

/-- The complete structural base obeys the seed/DROP/core grammar. This
follows the source union constructor, without a stock or codebook check. -/
theorem base_sound : Tile.Construction.FrameZero.Z10BStructural.base.FaceLabelsIn sourceAllows := by
  exact union_sound _ _ _ _ (emits_sound _)
    (union_sound _ _ _ _ (emits_sound _) (emits_sound _))

/-- Every installed frame obeys the transported source grammar. The proof
inverts the option map on one generator face, without inspecting stock. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).FaceLabelsIn (allows j) := by
  intro i e l h
  change (Tile.Construction.FrameZero.Z10BStructural.base.gen i
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at h
  obtain ⟨a, ha, hl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨a, base_sound i _ a ha, hl⟩

end Tile.Construction.Labels.LabelOwnershipR1FrameZero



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

theorem boundary_gate (μ : Mode) (p : Parity) (j : Fin 4) :
    boundaryRendered (.gate μ p) j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p, (1 : Fin 4)+j) := rfl

end Tile.Construction.Passes.Delay.DepositRepairLabels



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

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Seed.ForeignLabelCensus
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

/-- `rlab` always renders in the restart namespace: it is `lab` applied to
`"c43-r1-" ++ family`, so its value is literally `"c43-r1-"` followed by the
rest of the render, for every family name and argument list. -/
theorem rlab_prefix (fam : String) (args : List String) :
    Tile.Construction.Labels.SourceSpell.rlab fam args =
      "c43-r1-" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
  simp only [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
      String.append_assoc]

/-- `Tile.Construction.Labels.SourceSpell.pfx driver` applied to a value that already carries the
restart root renders `"c43-r1-" ++ driver ++ ":"` followed by that value's own
tail, read off the literal 7-character length of `"c43-r1-"`. -/
theorem pfx_of_append (driver tail : String) :
    Tile.Construction.Labels.SourceSpell.pfx driver ("c43-r1-" ++ tail) = "c43-r1-" ++ driver ++
        ":" ++ tail := by
  have hstarts : ("c43-r1-" ++ tail).startsWith "c43-r1-" = true := by
    simp [String.startsWith_string_iff]
  unfold Tile.Construction.Labels.SourceSpell.pfx
  rw [if_pos hstarts, String.toList_append]
  have h7 : ("c43-r1-" : String).toList.length = 7 := by decide
  rw [List.drop_left' h7, String.ofList_toList]

/-- Every frame-zero CDPRIME face spells `"c43-r1-RET:" ++ rest` for some
`rest`: `Tile.Construction.Labels.SourceSpell.pfx "RET" base` strips `base`'s own `"c43-r1-"` and
replaces it, and every CDPRIME base (a `walker.chain`/`rlab` render) carries
that root. -/
theorem cdprime_base_prefix (p : Tile.Construction.Labels.CDprime.Port) :
    ∃ rest, Tile.Construction.Labels.CDprimeSourceSpell.spell p = "c43-r1-RET:" ++ rest := by
  have hconv : ∀ rest : String, "c43-r1-" ++ "RET" ++ ":" ++ rest = "c43-r1-RET:" ++ rest := by
    intro rest; congr 1
  have hmain : ∀ (fam : String) (args : List String),
      Tile.Construction.Labels.SourceSpell.pfx "RET" (Tile.Construction.Labels.SourceSpell.rlab fam
          args) =
        "c43-r1-RET:" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
    intro fam args
    rw [rlab_prefix, pfx_of_append, hconv]
  cases p with
  | konn => exact ⟨_, hmain "ret" ["konn"]⟩
  | cEdge i => exact ⟨_, hmain "ret" [Tile.Construction.Labels.SourceSpell.ChainFamily.c.tupleText,
      toString i.val]⟩
  | dEntry => exact ⟨_, hmain "ret" ["D", "entry"]⟩
  | dCont => exact ⟨_, hmain "ret" ["D", "cont"]⟩
  | dStop => exact ⟨_, hmain "ret" ["D", "stop"]⟩
  | contEdge i =>
      exact ⟨_, hmain "ret" [Tile.Construction.Labels.SourceSpell.ChainFamily.dcont.tupleText,
      toString i.val]⟩
  | dGate => exact ⟨_, hmain "ret" ["D", "gate"]⟩

theorem fup_labelName_prefix (side : Fin 4) (k : Fin 7888) :
    ∃ rest, Tile.Construction.Passes.Fup.String.labelName side k = "c43-r1-F" ++ rest := by
  have hFUP : "c43-r1-FUP" = "c43-r1-F" ++ "UP" := by decide
  have hFAN : "c43-r1-FAN" = "c43-r1-F" ++ "AN" := by decide
  unfold Tile.Construction.Passes.Fup.String.labelName
  split_ifs
  · refine ⟨"AN" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      "north[north17[base,lo[e,e:kFAN" ++
      Tile.Construction.Passes.Fup.String.sideText side ++ ".14,3]]]", ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fanEven Tile.Construction.Passes.Fup.String.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"AN" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      "north[north17[base,lo[o,o:kFAN" ++
      Tile.Construction.Passes.Fup.String.sideText side ++ ".14,3]]]", ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fanOdd Tile.Construction.Passes.Fup.String.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"UP" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      Tile.Construction.Passes.Fup.G4Spell.tailG k, ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fupPrefix
    rw [hFUP]; simp only [String.append_assoc]

open Tile.Construction.Return.Source

open Tile.Construction.Return.BodyGrammar (Body Digit digitsText)

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte)

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Passes.Tdn.StructJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StructJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdm.North (sourceStartY sourceStoreY storeX northRunCount returnPoints toward northShift point)

open Tile.Construction.Passes.Tdn.Station (northBefore northAfter returnBefore returnAfter returnX outerShift)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove tile2L setFaceL MoveL readerTileL startTileL guideTileL forkTileL guidePieceL)

section Mirror

end Mirror

section Source

open Tile.Construction.Passes.Tdn.Station (localLab transitionLab bridgeLab)

end Source

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents find_inLab allLab_sound tileEqB_sound recvF_eq_of loTile_nxt guideTile_nxt forkTile_nxt readerTile_cur inFace_some guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

theorem tag_priv (j : Pass) (p b : Bool) (l : LL) (h : isPriv l = true) :
    tag j p b l = .prv j p b l := by
  cases l <;> simp_all [isPriv, tag]

theorem tag_nonpriv (j : Pass) (p b b' : Bool) (l : LL) (h : isPriv l = false) :
    tag j p b l = tag j p b' l := by
  cases l <;> simp_all [isPriv, tag]

theorem isPriv_of_cur {l : LL} (h : isCur l = true) : isPriv l = false := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isCur, isPriv]
  | _ => simp_all [isCur, isPriv]

theorem isPriv_of_nxt {l : LL} (h : isNxt l = true) : isPriv l = false := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isNxt, isPriv]
  | _ => simp_all [isNxt, isPriv]

/-- A tile carrying only non-private labels is tagged independently of the bit. -/
theorem relabel_tag_of {f : LL → Bool} (hf : ∀ l, f l = true → isPriv l = false)
    {t : PhysicalTile 3 LL} (h : allLab f t = true) (j : Pass) (p b b' : Bool) :
    relabel (tag j p b) t = relabel (tag j p b') t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag_nonpriv j p b b' l (hf l hl))

theorem relabel_tag_cur {t : PhysicalTile 3 LL} (h : allLab isCur t = true) (j : Pass)
    (p b b' : Bool) : relabel (tag j p b) t = relabel (tag j p b') t :=
  relabel_tag_of (fun _ => isPriv_of_cur) h j p b b'

theorem relabel_tag_nxt {t : PhysicalTile 3 LL} (h : allLab isNxt t = true) (j : Pass)
    (p b b' : Bool) : relabel (tag j p b) t = relabel (tag j p b') t :=
  relabel_tag_of (fun _ => isPriv_of_nxt) h j p b b'

theorem ShapeFacts.ent {p b : Bool} (hF : ShapeFacts p b) :
    ∀ en ∈ entsN p b, inOK (par p) b en = true ∧ ∀ e, FaceF (entsN p b) en e :=
  stationCk_ents parentC _ (hF.ck false)

/-- **The receiving face of every station entry.**  In the context `(j, p, b)`
the global label an entry receives has that entry (tagged) as its unique
receiver, on the entry's receiving face.  By cases on the label: private labels
by the search (distinct private labels); scoped labels by their formula tile,
whose tags agree because reader tiles carry only current-state labels and the
LO tail, guide and fork tiles only next-state labels. -/
theorem recv_in (j : Pass) (p b : Bool) (hF : ShapeFacts p b) (en : Ent) (hen : en ∈ entsN p b) :
    recvTile (tag j p b (inLab en)) = some (relabel (tag j p b) en.t) ∧
      dirG (tag j p b (inLab en)) = en.ind := by
  obtain ⟨hin, -⟩ := hF.ent en hen
  simp only [inOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hin
  obtain ⟨-, hpriv | ⟨⟨hcond, hind⟩, hrec⟩⟩ := hin
  · rw [tag_priv _ _ _ _ hpriv]
    simp only [recvTile, dirG, searchDir, searchEnt]
    rw [find_inLab hF.nodup hen hpriv]
    simp
  · have hr := recvF_eq_of hrec
    revert hcond hind hr
    generalize inLab en = l
    intro hcond hind hr
    cases l with
    | lo nxt n =>
      by_cases hn : n = 3
      · subst hn
        simp only [recvF, if_true] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, recvTile, recvF, tagFor, if_true, Option.map_some, Option.some.injEq]
        rw [← Option.some.inj hr]
        exact relabel_tag_cur (readerTile_cur false .lu) _ _ _ _
      · simp only [recvF, hn, if_false] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, recvTile, recvF, tagFor, hn, if_false, hr, Option.map_some]
        rw [relabel_tag_nxt (loTile_nxt (par p) n en.t hr) j p false b]
    | ln e =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      simp only [recvF] at hr
      have hc : allLab isCur en.t = true := by
        split_ifs at hr <;> rw [← Option.some.inj hr] <;> exact readerTile_cur _ _
      rw [relabel_tag_cur hc j p false b]
    | bi =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag_cur (hr ▸ readerTile_cur _ _) j p false b]
    | cp =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag_cur (hr ▸ readerTile_cur _ _) j p false b]
    | branch b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | q b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | d b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | sa b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | guide g =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      have hn : allLab isNxt en.t = true := by
        cases g with
        | entrance =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact guideTile_nxt _
        | edge i =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact guideTile_nxt _
        | fork =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact forkTile_nxt
      rw [relabel_tag_nxt hn j p false b]
    | reset => simp at hcond
    | _ => simp [recvF] at hr

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Native.KeyParams (keySourceCell)

end Tile.Construction.Passes.Tdn.StructJ



end

-- source: Tile.Construction.Passes.Delay.DepositTravelBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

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

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Travel.TrvRoute

end Tile.Construction.Passes.Delay.DepositTravelBoundary



end

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

theorem digits_isDigit (i : ℕ) : ∀ a ∈ Nat.toDigits 10 i, a.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellR spellWR baseR spellGR GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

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

end Tile.Construction.Passes.Delay.DepositOldBoundary



end

-- source: Tile.Construction.Travel.TrvStationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG recv_in dirG_tag_nonpriv allShapesT inFace_some)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabelMove)

/-- The receiving face of an entry carries a label. -/
theorem in_some (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) : (strTile p s b en en.ind).isSome = true := by
  have h := inFace_some ((allShapesT p b (written s b)).ent en hen).1
  simp only [strTile, relabel, h, Option.map_some, Option.isSome_some]

theorem endsBr_append (a c : String) (hc : EndsBr c) : EndsBr (a ++ c) := by
  unfold EndsBr at hc ⊢
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

theorem endsBr_brbr : EndsBr "]]" := by unfold EndsBr; decide

theorem endsBr_br : EndsBr "]" := by unfold EndsBr; decide

theorem northPort_endsBr (x : NorthPort) : EndsBr (northPortSpell x) := by
  cases x
  all_goals
    unfold northPortSpell
    try unfold northBase
    apply endsBr_append
    exact endsBr_brbr

theorem guidePort_endsBr (p : Parity) (q : State) (g : GuidePort) :
    EndsBr (guidePortSpell p q g) := by
  cases g
  all_goals
    unfold guidePortSpell
    apply endsBr_append
    exact endsBr_br

theorem reset_endsBr (p : Parity) (q : State) : EndsBr (resetStartSpell p q) := by
  unfold resetStartSpell
  apply endsBr_append
  exact endsBr_br

end Tile.Construction.Travel.TrvStationOrient



end

-- source: Tile.Construction.Travel.TrvLabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvLabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State StateName renderStateName stateName)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort paritySpell)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (GLab spellG spellT baseT dirG portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (LL dirF)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr northPort_endsBr guidePort_endsBr reset_endsBr)

theorem char7_eq {c c' : Char} {L : String} (h : Char7 c L) (h' : Char7 c' L) : c = c' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  rw [hr] at hr'
  simp only [List.cons.injEq] at hr'
  exact hr'.2.2.2.2.2.2.2.1

theorem northPort_c7 (g : NorthPort) : Char7 'n' (northPortSpell g) := by
  cases g <;>
    (dsimp only [Char7, northPortSpell, northBase]) <;> simp []

theorem reset_c7 (p : Parity) (q : State) : Char7 'r' (resetStartSpell p q) := by
  dsimp only [Char7, resetStartSpell]; simp []

theorem rst_endsBr (p : Parity) (k : Key) : EndsBr
    (Tile.Construction.Travel.TrvRoute.resetStart p k) := by
  unfold Tile.Construction.Travel.TrvRoute.resetStart
  apply endsBr_append
  exact endsBr_br

/-- Every non-launch port label is keyed by its route key. -/
theorem port_keyed (p : Parity) (k : Key) (π : Port) (hπ : π ≠ .launch) :
    ∃ base, portSpell p k π = Tile.Construction.Travel.TrvRoute.keyed k base := by
  cases π with
  | launch => exact absurd rfl hπ
  | tailEdge i => exact ⟨_, rfl⟩
  | tailFork => exact ⟨_, rfl⟩
  | resetLower f => cases f <;> exact ⟨_, rfl⟩
  | lowerEdge f i => cases f <;> exact ⟨_, rfl⟩
  | resetWestIn => exact ⟨_, rfl⟩
  | westEdge i => exact ⟨_, rfl⟩
  | resetArrive => exact ⟨_, rfl⟩
  | resetUpper => exact ⟨_, rfl⟩
  | headEdge i => exact ⟨_, rfl⟩

theorem stateName_trv (n : StateName) : ∃ r, renderStateName n = "TRV." ++ r := by
  rcases n with i | (_ | _) | k
  · exact ⟨"q" ++ toString i, by simp only [renderStateName]; rw [← String.append_assoc]; rfl⟩
  · exact ⟨"HD", rfl⟩
  · exact ⟨"HT", rfl⟩
  · exact ⟨"END." ++ Tile.Construction.Travel.TrvControl.renderFinalKey k, by
      simp only [renderStateName]; rw [← String.append_assoc]; rfl⟩

/-- The three spelling classes of a canonical station label. -/
theorem station_class (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ =
    true) :
    (∃ g, spellG γ = northPortSpell g) ∨
    (∃ p x g, spellG γ = guidePortSpell p x g) ∨
    (dirG γ = ym ∧ ∃ p x, spellG γ = resetStartSpell p x) := by
  rcases γ with ⟨p, x, l⟩ | ⟨p, s, b, l⟩
  · cases l with
    | lo nxt n => exact Or.inl ⟨.lo p x n, rfl⟩
    | ln e => exact Or.inl ⟨.ln p x e, rfl⟩
    | bi => exact Or.inl ⟨.bi p x, rfl⟩
    | cp => exact Or.inl ⟨.cp p x, rfl⟩
    | branch b' => exact Or.inl ⟨.branch p x b', rfl⟩
    | q b' => exact Or.inl ⟨.q p x b', rfl⟩
    | d b' => exact Or.inl ⟨.d p x b', rfl⟩
    | sa b' => exact Or.inl ⟨.sa p x b', rfl⟩
    | guide g => exact Or.inr (Or.inl ⟨p, x, baseT.guidePortT g, rfl⟩)
    | reset => exact Or.inr (Or.inr ⟨rfl, p, x, rfl⟩)
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonT,
        Tile.Construction.Passes.Lift.Lift1J.isCur])
  · cases l with
    | store e => exact Or.inl ⟨.store (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        (baseT.storeEdgeT e), rfl⟩
    | northPath n => exact Or.inl ⟨.northPath (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) n, rfl⟩
    | evenJog e => exact Or.inl ⟨.evenJog (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        e, rfl⟩
    | evenDrop e => exact Or.inl ⟨.evenDrop (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) e, rfl⟩
    | oddRepair n => exact Or.inl ⟨.oddRepair (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) n, rfl⟩
    | returnPath n => exact Or.inl ⟨.returnPath (Tile.Construction.Travel.TrvSpelling.transitionOf p
        s b) n, rfl⟩
    | bridge k o => exact Or.inl ⟨.bridge (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        k o, rfl⟩
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonT,
        Tile.Construction.Passes.Delay.SpellFaithful2.privBase])

theorem station_endsBr (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ =
    true) : EndsBr (spellG γ) := by
  rcases station_class γ hγ with ⟨g, hg⟩ | ⟨p, x, g, hg⟩ | ⟨-, p, x, hg⟩ <;> rw [hg]
  · exact northPort_endsBr g
  · exact guidePort_endsBr p x g
  · exact reset_endsBr p x

end Tile.Construction.Travel.TrvLabelDir



end

-- source: Tile.Construction.Travel.TrvComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces Phase)

open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag outRouteRL trvRoute recv_in allShapesT inFace_some)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove inLab)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece headPiece segsM sh)

open Tile.Construction.Travel.TrvStationOrient (strTile EndsBr endsBr_append rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir NotBr)

theorem recvR_inPort (π : Port) (r : Role) (h : recvR π = .role r) : π = inPort r := by
  cases π with
  | tailEdge i => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | tailFork => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | resetLower ph => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | lowerEdge ph i =>
    simp only [recvR, RT.role.injEq] at h; subst h
    simp only [inPort, Fin.val_succ, Nat.add_one_ne_zero, dite_false]
    rfl
  | resetWestIn => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | westEdge i =>
    simp only [recvR, RT.role.injEq] at h; subst h
    simp only [inPort, Fin.val_succ, Nat.add_one_ne_zero, dite_false]
    rfl
  | resetArrive => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | resetUpper => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | headEdge i =>
    simp only [recvR, RT.role.injEq] at h; subst h
    simp only [inPort, Fin.val_succ, Nat.add_one_ne_zero, dite_false]
    rfl
  | launch => simp [recvR] at h

theorem recvR_of_inPort (r : Role) : recvR (inPort r) = .role r := by
  cases r with
  | tailRest i => rfl
  | tailFork => rfl
  | lower ph i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega
  | west i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega
  | middleFork => rfl
  | head i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega

theorem role_in (p : Parity) (k : Key) (r : Role) :
    roleTile p k r (inR r) = some (portSpell p k (inPort r)) := by
  have h := Tile.Construction.Passes.Out.BtermLiftJ.recv_face (inPort r)
  rw [recvR_of_inPort] at h
  simp only [roleTile, relabel, inR]
  change (sourceFaces r (inDir (inPort r))).map (portSpell p k) = _
  rw [show sourceFaces r (inDir (inPort r)) = some (inPort r) from h]
  rfl

theorem tail0_ym (p : Parity) (k : Key) :
    tail0Tile p k ym = some (Tile.Construction.Travel.TrvRoute.resetStart p k) := rfl

theorem fs_append (a c : String) (hc : c.toList.reverse[1]? ≠ some 'F')
    (hl : 2 ≤ c.toList.length) : FrameSafe (a ++ c) := by
  right
  rw [String.toList_append, List.reverse_append,
    List.getElem?_append_left (by rw [List.length_reverse]; omega)]
  exact hc

theorem keyName_fs (k : Key) :
    (keyName k).toList.reverse[1]? ≠ some 'F' ∧ 2 ≤ (keyName k).toList.length := by
  cases k <;> exact ⟨by decide, by decide⟩

theorem keyed_fs (k : Key) (base : String) : FrameSafe
    (Tile.Construction.Travel.TrvRoute.keyed k base) := by
  unfold Tile.Construction.Travel.TrvRoute.keyed
  exact fs_append _ _ (keyName_fs k).1 (keyName_fs k).2

theorem tilde_fs (m : String) (hm : m = "~D" ∨ m = "~T") :
    m.toList.reverse[1]? ≠ some 'F' ∧ 2 ≤ m.toList.length := by
  rcases hm with rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem launch_fs (p : Parity) (k : Key) : FrameSafe
    (Tile.Construction.Travel.TrvRoute.nextLaunch p k) := by
  cases k
  case contD | nextD => exact Or.inl (Tile.Construction.Travel.TrvStationOrient.northPort_endsBr _)
  case contT | nextT => exact Or.inl (Tile.Construction.Travel.TrvStationOrient.northPort_endsBr _)
  case delayD =>
    show FrameSafe (Tile.Construction.Passes.Delay.NorthSpelling.portSpell _ ++ "~" ++ "D")
    rw [String.append_assoc]
    exact fs_append _ _ (tilde_fs "~D" (Or.inl (by decide))).1
        (tilde_fs "~D" (Or.inl (by decide))).2
  case delayT =>
    show FrameSafe (Tile.Construction.Passes.Delay.NorthSpelling.portSpell _ ++ "~" ++ "T")
    rw [String.append_assoc]
    exact fs_append _ _ (tilde_fs "~T" (Or.inr (by decide))).1
        (tilde_fs "~T" (Or.inr (by decide))).2
  case tdmD =>
    show FrameSafe (_ ++ (if false = true then "~T" else "~D"))
    exact fs_append _ _ (by decide) (by decide)
  case tdmT =>
    show FrameSafe (_ ++ (if true = true then "~T" else "~D"))
    exact fs_append _ _ (by decide) (by decide)
  all_goals
    left
    unfold Tile.Construction.Travel.TrvRoute.nextLaunch Tile.Construction.Travel.TrvRoute.tdnLaunch
    apply endsBr_append
    unfold EndsBr; decide

theorem recvDir_fs {L : String} {d : Direction 3} (h : RecvDir L d) : FrameSafe L := by
  rcases h with ⟨γ, hγ, rfl, -⟩ | ⟨p, k, π, rfl, -⟩ | ⟨p, k, rfl, -⟩
  · exact Or.inl (Tile.Construction.Travel.TrvLabelDir.station_endsBr γ hγ)
  · by_cases hπ : π = .launch
    · subst hπ; exact launch_fs p k
    · obtain ⟨base, hb⟩ := Tile.Construction.Travel.TrvLabelDir.port_keyed p k π hπ
      rw [hb]; exact keyed_fs k base
  · exact Or.inl (Tile.Construction.Travel.TrvLabelDir.rst_endsBr p k)

theorem suffix_facts (j : Fin 4) (hj : j.val ≠ 0) :
    (Tile.Construction.Frames.Frozen.suffix j).toList.getLast? =
        some (Tile.Construction.Travel.TrvStationOrient.lastChar j) ∧
    (Tile.Construction.Frames.Frozen.suffix j).toList.reverse[1]? = some 'F' ∧
    2 ≤ (Tile.Construction.Frames.Frozen.suffix j).toList.length := by
  fin_cases j
  · exact absurd rfl hj
  all_goals exact ⟨by decide, by decide, by decide⟩

theorem lastChar_ne (j : Fin 4) (hj : j.val ≠ 0) :
    Tile.Construction.Travel.TrvStationOrient.lastChar j ≠ ']' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem label_last_ne0 (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    (Tile.Construction.Frames.Frozen.label j a).toList.getLast? =
        some (Tile.Construction.Travel.TrvStationOrient.lastChar j) := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append, List.getLast?_append, (suffix_facts j hj).1]
  rfl

theorem label_second_ne0 (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    (Tile.Construction.Frames.Frozen.label j a).toList.reverse[1]? = some 'F' := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append, List.reverse_append,
    List.getElem?_append_left (by rw [List.length_reverse]; have := (suffix_facts j hj).2.2; omega)]
  exact (suffix_facts j hj).2.1

theorem not_fs_label (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    ¬ FrameSafe (Tile.Construction.Frames.Frozen.label j a) := by
  rintro (h | h)
  · unfold EndsBr at h
    rw [label_last_ne0 j hj a] at h
    exact lastChar_ne j hj (Option.some.inj h)
  · exact h (label_second_ne0 j hj a)

theorem label_zero_eq (j : Fin 4) (hj : j.val = 0) (a : String) :
    Tile.Construction.Frames.Frozen.label j a = a := by
  have : j = 0 := Fin.ext hj
  subst this
  exact Tile.Construction.Frames.Frozen.label_zero a

/-- A framed label whose base is frame-safe determines its frame and its base. -/
theorem frame_eq {a c : String} {j j' : Fin 4} (ha : FrameSafe a) (hc : FrameSafe c)
    (h : Tile.Construction.Frames.Frozen.label j a = Tile.Construction.Frames.Frozen.label j' c) :
        j = j' ∧ a = c := by
  have hjj : j = j' := by
    by_cases hj : j.val = 0 <;> by_cases hj' : j'.val = 0
    · exact Fin.ext (hj.trans hj'.symm)
    · rw [label_zero_eq j hj] at h
      exact absurd (h ▸ ha) (not_fs_label j' hj' c)
    · rw [label_zero_eq j' hj'] at h
      exact absurd (h ▸ hc) (not_fs_label j hj a)
    · have h1 := label_last_ne0 j hj a
      rw [h, label_last_ne0 j' hj' c] at h1
      have h2 := Option.some.inj h1
      revert h2 hj hj'
      fin_cases j <;> fin_cases j' <;> decide
  subst hjj
  exact ⟨rfl, Tile.Construction.Frames.Frozen.label_injective j h⟩

end Tile.Construction.Travel.TrvComponentOrient



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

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

theorem StemIn.lit {P : List String} {ℓ : String} (h : ℓ ∈ P) : StemIn P ℓ :=
  ⟨ℓ, h, "", by simp⟩

theorem StemIn.append {P : List String} {ℓ : String} (h : StemIn P ℓ) (x : String) :
    StemIn P (ℓ ++ x) := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, rest ++ x, String.append_assoc ..⟩

theorem StemIn.mono {P P' : List String} {ℓ : String} (h : StemIn P ℓ) (hs : ∀ p ∈ P, p ∈ P') :
    StemIn P' ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hs p hp, rest, rfl⟩

/-- A label with a stem separating from `H` is outside the namespace of `H`. -/
theorem not_headIn_of_stemIn {H P : List String} (hsep : ∀ p ∈ P, Sep p H) {ℓ : String}
    (h : StemIn P ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact not_headIn_of_sep (hsep p hp)

theorem stemGrammar_of_gen {P : List String} {F : Family String}
    (h : ∀ (i : F.Index) (e : Direction 3) (l : String), F.gen i e = some l → StemIn P l) :
    StemGrammar P F := by
  intro x hx d ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  exact h i d ℓ hℓ

theorem stemGrammar_of_faceLabelsIn {P : List String} {F : Family String}
    (h : F.FaceLabelsIn (fun _ ℓ => StemIn P ℓ)) : StemGrammar P F :=
  stemGrammar_of_gen h

/-- **The disjointness table entry**: a family whose stems all separate from the heads `H` is
free of the namespace `HeadIn H`.  The separation is a decidable literal fact. -/
theorem free_of_stemGrammar {H P : List String} {F : Family String} (hG : StemGrammar P F)
    (hsep : ∀ p ∈ P, Sep p H) : Free (HeadIn H) F :=
  fun x hx d ℓ hℓ => not_headIn_of_stemIn hsep (hG x hx d ℓ hℓ)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

theorem HeadIn.of_stemIn {H : List String} {ℓ : String} (h : StemIn H ℓ) : HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact List.prefix_append _ _⟩

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Passes.Delay.StemClash
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StemClash

open Tile.Construction.Family.OwnedCore

/-- A clash survives any extension of both sides. -/
theorem clash_ext :
    ∀ {a b a' b' : List Char}, Clash a b = true → a <+: a' → b <+: b' → ¬ a' <+: b'
  | [], _, _, _, h, _, _ => by simp [Clash] at h
  | _ :: _, [], _, _, h, _, _ => by simp [Clash] at h
  | x :: xs, y :: ys, a', b', h, ⟨ra, ha⟩, ⟨rb, hb⟩ => by
    subst ha; subst hb
    rintro ⟨r, hr⟩
    simp only [List.cons_append, List.append_assoc, List.cons.injEq] at hr
    obtain ⟨hxy, hr⟩ := hr
    simp only [Clash, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | h
    · exact h hxy
    · exact clash_ext h (List.prefix_append xs ra) (List.prefix_append ys rb)
        ⟨r, by rw [List.append_assoc]; exact hr⟩

theorem clash_comm : ∀ a b : List Char, Clash a b = Clash b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [Clash, clash_comm xs ys]
    cases h : (x == y) <;> simp_all [bne, BEq.comm]

/-- Separation of a stem list from a head list, from the clash of their character lists. -/
theorem sep_all_of_lists {P H : List String} {PL HL : List (List Char)}
    (hP : P.map String.toList = PL) (hH : H.map String.toList = HL)
    (h : PL.all (fun a => HL.all (fun b => Clash a b)) = true) : ∀ p ∈ P, Sep p H := by
  intro p hp q hq
  have ha : p.toList ∈ PL := hP ▸ List.mem_map_of_mem hp
  have hb : q.toList ∈ HL := hH ▸ List.mem_map_of_mem hq
  have hc : Clash p.toList q.toList = true :=
    List.all_eq_true.mp (List.all_eq_true.mp h _ ha) _ hb
  refine ⟨clash_ext hc (List.prefix_refl _) (List.prefix_refl _), ?_⟩
  rw [clash_comm] at hc
  exact clash_ext hc (List.prefix_refl _) (List.prefix_refl _)

end Tile.Construction.Passes.Delay.StemClash



end

-- source: Tile.Construction.Family.OwnedFamHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamHeads

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

/-- A label spelled `p ++ rest` has the first stem of `p :: P`. -/
theorem stemIn_head {p : String} {P : List String} {ℓ : String} (rest : String)
    (h : ℓ = p ++ rest) : StemIn (p :: P) ℓ :=
  ⟨p, List.Mem.head _, rest, h⟩

/-- Weakening by one more stem in front. -/
theorem stemIn_tail {q : String} {P : List String} {ℓ : String} (h : StemIn P ℓ) :
    StemIn (q :: P) ℓ :=
  h.mono (fun _ hp => List.Mem.tail _ hp)

/-- A label with a literal prefix `p ∈ P` has a stem of `P`. -/
theorem stemIn_of_prefix {p : String} {P : List String} {ℓ : String} (hp : p ∈ P)
    (h : p.toList <+: ℓ.toList) : StemIn P ℓ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨p, hp, String.ofList t, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

/-- A frozen frame only appends its suffix. -/
theorem stemIn_frame {P : List String} {ℓ : String} (h : StemIn P ℓ) (j : Fin 4) :
    StemIn P (Tile.Construction.Frames.Frozen.label j ℓ) :=
  h.append _

theorem resetTerminal_spell (p : Bool) :
    Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) =
      if p then "c43-r1-reset-start[o,terminal]" else "c43-r1-reset-start[e,terminal]" := by
  cases p <;> rfl

/-- **The seam label begins with `c43-r1-reset-start[<parity>,terminal]`.** -/
theorem seam_grammar (s : Fin 4) (p : Bool) :
    StemIn seamStems (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p) := by
  have h : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
        ("#side" ++ toString s.val ++ Tile.Construction.Frames.Frozen.suffix 2) := by
    unfold Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        Tile.Construction.Frames.Frozen.label Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
    exact String.append_assoc ..
  rw [resetTerminal_spell] at h
  cases p
  · exact stemIn_tail (stemIn_head _ h)
  · exact stemIn_head _ h

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



end

-- source: Tile.Construction.Family.OwnedFamGroupA
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupA

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

theorem grammar_of_gen {P : List String} {k : Fam} (h : Gen P k) :
    StemGrammar P (Inv.family k) :=
  stemGrammar_of_faceLabelsIn h

theorem gates_allows_stem (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Labels.LabelOwnershipR1Gates.allows j e l) : StemIn gateStems l := by
  rcases h with hl | hl
  · exact stemIn_head (Tile.Construction.Frames.Frozen.suffix j) (by rw [hl]; rfl)
  · have hl' : l = "c43-r1-BF" ++
        (toString (Tile.Construction.Frames.FrozenBgate.bfIndex j) ++
          (":north[north17[base,lo[e,e:kH.sel,3]]]" ++ Tile.Construction.Frames.Frozen.suffix
              j)) := by
      rw [hl]; simp [Tile.Construction.Frames.Frozen.label,
          Tile.Construction.Frames.FrozenBgate.bfLaunch, String.append_assoc]
    exact stemIn_tail (stemIn_head _ hl')

theorem bgate_gen (j : Fin 4) : Gen gateStems (.bgate j) := by
  intro i e l h
  exact gates_allows_stem j e l (Tile.Construction.Labels.LabelOwnershipR1Gates.installed_sound j i
      e l h)

theorem bgateSide_gen (side outer : Fin 4) : Gen gateSideStems (.bgateSide side outer) := by
  intro i e l h
  rcases Tile.Construction.Labels.LabelOwnershipR1Gates.installed_side_sound side outer i e l h with
      ⟨_, hl⟩ | ⟨_, hl⟩
  · have hl' : l = "c43-r1-ret[D,gate]#side" ++
        (toString side.val ++ Tile.Construction.Frames.Frozen.suffix outer) := by
      rw [hl]
      unfold Tile.Construction.Frames.FrozenBgateSides.inputLabel
          Tile.Construction.Frames.Frozen.label
      exact String.append_assoc ..
    exact stemIn_head _ hl'
  · exact stemIn_tail (gates_allows_stem _ e l hl)

theorem cdprime_gen (j : Fin 4) : Gen cdprimeStems (.cdprime j) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Labels.CDprimeString.base.gen i)
      e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Labels.CDprimeString.base.gen i
      ((FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm e) with
  | none => simp [hs] at h
  | some x =>
    have hl : Tile.Construction.Frames.Frozen.label j x = l := by simpa [hs] using h
    change Tile.Construction.Labels.CDprimeSourceSpell.stringFamily.gen i _ = some x at hs
    obtain ⟨p, _, hp⟩ := Tile.Construction.Labels.CDprimeSourceSpell.stringFamily_faceLabelsIn i _ x
        hs
    obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.cdprime_base_prefix p
    have hl' : l = "c43-r1-RET:" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [← hl, Tile.Construction.Frames.Frozen.label, ← hp, hrest, String.append_assoc]
    exact stemIn_head _ hl'

set_option backward.isDefEq.respectTransparency false in
theorem fup_gen (side : Fin 4) : Gen fupStems (.fup side) := by
  unfold Gen
  change (Tile.Construction.Passes.Fup.String.family side).FaceLabelsIn _
  rw [show Tile.Construction.Passes.Fup.String.family side =
      Tile.Construction.Frames.Frozen.family (Tile.Construction.Passes.Fup.String.outerFrame side)
          (Tile.Construction.Passes.Fup.String.sourceFamily side) from rfl,
    show Tile.Construction.Passes.Fup.String.sourceFamily side =
      Tile.Construction.Passes.Fup.Restrict.fupFamily.map
          (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side)) from rfl]
  intro i e l h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    GlueLift.liftTile_apply, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.fup_labelName_prefix side k
  have hl' : l = "c43-r1-F" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Fup.String.outerFrame side)) := by
    rw [← hk]
    unfold Tile.Construction.Frames.Frozen.label
    rw [hrest, String.append_assoc]
  exact stemIn_head _ hl'

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

set_option backward.isDefEq.respectTransparency false in
theorem originProbeRace_gen (j : Fin 4) : Gen originTagStems (.originProbeRace j) := by
  unfold Gen
  change (Tile.Construction.Family.OriginE.probeRace j).FaceLabelsIn _
  rw [Tile.Construction.Family.OriginE.probeRace_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Tile.Construction.Family.OriginE.taggedFamily, Tile.Construction.Family.Family.map,
      Function.comp_apply,
    GlueLift.liftTile_apply, Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact stemIn_head _ hl'

set_option backward.isDefEq.respectTransparency false in
theorem originRetCd_gen (j : Fin 4) : Gen originTagStems (.originRetCd j) := by
  unfold Gen
  change (Tile.Construction.Family.OriginE.retCd j).FaceLabelsIn _
  rw [Tile.Construction.Family.OriginE.retCd_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply, GlueLift.liftTile_apply,
    Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact stemIn_head _ hl'

theorem bgate_grammar (j : Fin 4) : StemGrammar gateStems (Inv.family (.bgate j)) :=
  grammar_of_gen (bgate_gen j)

theorem bgateSide_grammar (s j : Fin 4) :
    StemGrammar gateSideStems (Inv.family (.bgateSide s j)) :=
  grammar_of_gen (bgateSide_gen s j)

theorem cdprime_grammar (j : Fin 4) : StemGrammar cdprimeStems (Inv.family (.cdprime j)) :=
  grammar_of_gen (cdprime_gen j)

theorem fup_grammar (s : Fin 4) : StemGrammar fupStems (Inv.family (.fup s)) :=
  grammar_of_gen (fup_gen s)

theorem originProbeRace_grammar (j : Fin 4) :
    StemGrammar originTagStems (Inv.family (.originProbeRace j)) :=
  grammar_of_gen (originProbeRace_gen j)

theorem originRetCd_grammar (j : Fin 4) :
    StemGrammar originTagStems (Inv.family (.originRetCd j)) :=
  grammar_of_gen (originRetCd_gen j)

end Tile.Construction.Family.OwnedFamGroupA



end

-- source: Tile.Construction.Family.OwnedBaseAtWalk
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedBaseAtWalk

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads

/-- A closed label one of whose stems is found by evaluation. -/
theorem stemIn_of_any {Q : List String} {ℓ : String}
    (h : (Q.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : StemIn Q ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact stemIn_of_prefix hp (List.isPrefixOf_iff_prefix.mp hpre)

section Probe

open Tile.Construction.Prefix.State (bitsCode)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Passes.Lift.SpellChars

end Probe

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Tile.Construction.Family.OwnedBaseAtWalk



end

-- source: Tile.Construction.Family.OwnedFamGroupB
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupB

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

section Seed

open Tile.Construction.Family.Seed

end Seed

section Stitch

open Tile.Construction.Prefix.Stitch

theorem q6eStitch_grammar (j : Fin 4) :
    StemGrammar stitchStems (Inv.family (.q6eStitch j)) := by
  apply stemGrammar_of_gen
  intro i e l h
  obtain ⟨x, hx, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.installed_sound j
      i e l h
  rw [hl]
  exact stemIn_frame (stitch_source_stem _ x hx) j

end Stitch

end Tile.Construction.Family.OwnedFamGroupB



end

-- source: Tile.Construction.Passes.Tdm.LabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.LabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab inFace_some)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG tag entsN recv_in allShapesN)

open Tile.Construction.Passes.Tdm.StationRef (spellM strTileM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr NS)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem spellGM_tag (jm : Pass) (μ : Mode) (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (p b : Bool) (l : LL) : spellGM jm μ (tag j p b l) = spellM jm μ p b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | guide g => cases g <;> rfl
  | _ => rfl

end Tile.Construction.Passes.Tdm.LabelDir



end

-- source: Tile.Construction.Passes.Tdm.CrossOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.CrossOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab)

open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy)

open Tile.Construction.Passes.Tdm.ComponentOrient (RecvTdm)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM RecvM)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Passes.Tdm.SpellInj (phi modeStr)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

theorem avoid_append {c : Char} {a b : String}
    (ha : Avoid c a) (hb : Avoid c b) : Avoid c (a ++ b) := by
  simpa only [Avoid, String.toList_append, List.mem_append, not_or] using And.intro ha hb

theorem avoid_nat (c : Char) (hc : c.isDigit ≠ true) (n : Nat) :
    Avoid c (toString n) := by
  intro hn
  exact hc (Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n c (by simpa using hn))

theorem avoid_ite (c : Char) (P : Prop) [Decidable P] {a b : String}
    (ha : Avoid c a) (hb : Avoid c b) : Avoid c (if P then a else b) := by
  split <;> assumption

attribute [local irreducible] Avoid

theorem trv_key_avoids (k : Tile.Construction.Travel.TrvKey.Key) :
    Avoid '~' (Tile.Construction.Travel.TrvKey.keyName k) := by
  cases k <;> simp [Tile.Construction.Travel.TrvKey.keyName, Avoid]

theorem trv_name_avoids (s : Tile.Construction.Travel.TrvControl.State) :
    Avoid '~' (Tile.Construction.Travel.TrvControl.sourceStateName s) := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  cases Tile.Construction.Travel.TrvControl.stateName s with
  | q n =>
    dsimp only [Tile.Construction.Travel.TrvControl.renderStateName]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
            first
                | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))
  | header mu => cases mu <;> simp [Tile.Construction.Travel.TrvControl.renderStateName, Avoid]
  | final k =>
    cases k with
    | live k =>
      change Avoid '~' ("TRV.END." ++ Tile.Construction.Travel.TrvKey.keyName k)
      exact avoid_append (by simp [Avoid]) (trv_key_avoids k)
    | dormantBad => simp [Tile.Construction.Travel.TrvControl.renderStateName,
        Tile.Construction.Travel.TrvControl.renderFinalKey, Avoid]

theorem trv_par_avoids (p : Tile.Construction.Passes.Delay.Control.Parity) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.paritySpell p) := by
  cases p <;> simp [Tile.Construction.Travel.TrvSpelling.paritySpell, Avoid]

theorem trv_bit_avoids (b : Bool) : Avoid '~'
    (Tile.Construction.Travel.TrvSpelling.bitSpell b) := by
  cases b <;> simp [Tile.Construction.Travel.TrvSpelling.bitSpell, Avoid]

theorem trv_store_avoids (e : Tile.Construction.Travel.TrvSpelling.StoreEdge) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.storeEdgeSpell e) := by
  cases e <;> simp [Tile.Construction.Travel.TrvSpelling.storeEdgeSpell, Avoid]

theorem trv_scoped_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) : Avoid '~'
        (Tile.Construction.Travel.TrvSpelling.sourceStateName p s) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.sourceStateName]
  exact avoid_append (avoid_append (trv_par_avoids p) (by simp [Avoid])) (trv_name_avoids s)

theorem trv_tuple_avoids (tr : Tile.Construction.Travel.TrvSpelling.Transition) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.transitionTuple tr) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.transitionTuple]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
          first
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
              | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                    first
                        | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                        | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                        | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                        | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))

theorem trv_reset_token_avoids (s : Tile.Construction.Travel.TrvControl.State) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.resetTokenSpell s) := by
  unfold Tile.Construction.Travel.TrvSpelling.resetTokenSpell
  cases Tile.Construction.Travel.TrvControl.finalKey s with
  | none => exact avoid_append (by simp [Avoid]) (trv_name_avoids s)
  | some k =>
    cases k with
    | live k => exact trv_key_avoids k
    | dormantBad => simp [Avoid]

theorem trv_north_base_avoids (s : String) (hs : Avoid '~' s) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.northBase s) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.northBase]
  exact avoid_append (avoid_append (by simp [Avoid]) hs) (by simp [Avoid])

theorem trv_north_avoids (g : Tile.Construction.Travel.TrvSpelling.NorthPort) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.northPortSpell g) := by
  cases g
  case bridge tr n out =>
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
            first
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_tuple_avoids _
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_reset_token_avoids _
                | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                      first
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
                          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                first
                                    | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                    | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                    | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                    | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))))
  all_goals
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell]
    apply trv_north_base_avoids
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
            first
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_tuple_avoids _
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_reset_token_avoids _
                | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                      first
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
                          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                first
                                    | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                    | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                    | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                    | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))))

theorem trv_guide_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (g :
        Tile.Construction.Travel.TrvSpelling.GuidePort) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.guidePortSpell p s g) := by
  cases g <;> dsimp only [Tile.Construction.Travel.TrvSpelling.guidePortSpell] <;> ((
                                                                                       repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                                                                           first
                                                                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_tuple_avoids _
                                                                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_reset_token_avoids _
                                                                                               | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                                                                                     first
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
                                                                                                         | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                                                                                               first
                                                                                                                   | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                                                                                                   | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                                                                                                   | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                                                                                                   | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                                                                                                   | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))))

theorem trv_reset_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) : Avoid '~'
        (Tile.Construction.Travel.TrvSpelling.resetStartSpell p s) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.resetStartSpell]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
          first
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_tuple_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_reset_token_avoids _
              | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                    first
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
                        | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                              first
                                  | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                  | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                  | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                  | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                  | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))))

theorem trv_station_avoids (gamma : Tile.Construction.Travel.J.GLab)
    (hg : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT gamma = true) :
        Avoid '~' (Tile.Construction.Travel.J.spellG gamma) := by
  rcases Tile.Construction.Travel.TrvLabelDir.station_class gamma hg with
    ⟨g,he⟩ | ⟨p,s,g,he⟩ | ⟨hd,p,s,he⟩
  · rw [he]; exact trv_north_avoids g
  · rw [he]; exact trv_guide_avoids p s g
  · rw [he]; exact trv_reset_avoids p s

namespace LftClean

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

variable (c : Char) (hc : c = 'M' ∨ c = 'Y')

include hc

end LftClean

attribute [local irreducible] HasM

end Tile.Construction.Passes.Tdm.CrossOrient



end

-- source: Tile.Construction.Orientation.Projection
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Projection

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- Positive R5 contact carries one common, nonblank physical label. -/
theorem positive_faces (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    ∃ label : String, u e = some label ∧ v e.opposite = some label := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  obtain ⟨label,hu,hv,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact ⟨label,hu,hv⟩

section Projection

variable {Source : Type}
    (sourceTile : Source → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
  (sourcePred : Source → Direction 3)

end Projection

end Tile.Construction.Orientation.Projection



end

-- source: Tile.Construction.Travel.TrvStationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationRegistration

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym yp xm xp zm zp)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG allShapesT)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inLab inOK inFace_some)

open Tile.Construction.Travel.TrvStationOrient (strTile rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir station_class station_endsBr char7_eq)

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

namespace SourceGrammar

end SourceGrammar

namespace QueryHeads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

namespace Z10Source

theorem leg_stem (l : Tile.Construction.Labels.LegSource.Label) :
    StemIn zheads (Tile.Construction.Labels.LegSource.spell l) := by
  cases
      l <;> (try (rename_i b; cases
              b)) <;> dsimp only [Tile.Construction.Labels.LegSource.spell] <;> (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationForeign Tile.Construction.Family.ProbeTailOwnForeign Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in (
                                                                                    ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                                                                                       String.reduceAppend])
                                                                                     repeat (first
                                                                                       | with_reducible apply StemIn.append
                                                                                       | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
                                                                                     done)))

theorem root_stem : StemIn zheads Tile.Construction.FrameZero.Seed.privateRootGlue := by
  dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
  (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationForeign Tile.Construction.Family.ProbeTailOwnForeign Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in (
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
       done)))

/-- **Seed block**: every face label has a separated stem. -/
theorem seed_stem : ∀ τ ∈ Tile.Construction.FrameZero.Seed.family.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn zheads l := by
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      StemIn zheads l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_stem m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_stem .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk,
          xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_stem)

section Drop

open Tile.Construction.Prefix.DropSource

theorem prefix_stem (g : String) : StemIn zheads (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationForeign Tile.Construction.Family.ProbeTailOwnForeign Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in (
        ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
           String.reduceAppend])
         repeat (first
           | with_reducible apply StemIn.append
           | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
         done)))
  · (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationForeign Tile.Construction.Family.ProbeTailOwnForeign Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in (
        ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
           String.reduceAppend])
         repeat (first
           | with_reducible apply StemIn.append
           | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
         done)))

theorem bridge_stem (g : String) (k : Nat) : StemIn zheads (bridgeLabel g k) := by
  dsimp only [bridgeLabel]
  (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationForeign Tile.Construction.Family.ProbeTailOwnForeign Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in (
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
       done)))

theorem oldLaunch_stem : StemIn zheads (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationForeign Tile.Construction.Family.ProbeTailOwnForeign Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in (
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
       done)))

theorem portLabel_stem : StemIn zheads Tile.Construction.Labels.DRPString.portLabel := by
  dsimp only [Tile.Construction.Labels.DRPString.portLabel]
  (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationForeign Tile.Construction.Family.ProbeTailOwnForeign Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in (
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
       done)))

theorem private_prefix_stem (g : String) : StemIn zheads ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationForeign Tile.Construction.Family.ProbeTailOwnForeign Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in (
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
       done)))

theorem old_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn zheads l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_stem g))
    (fun g k hg => hn (hg ▸ bridge_stem g k))
    (fun hg => hn (hg ▸ oldLaunch_stem))] at hm
  exact Finset.notMem_empty _ hm

theorem private_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.stock, ∀ (e :
    Direction 3)
    (l : String), τ e = some l → StemIn zheads l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_stem))
    (fun g hg => hn (hg ▸ private_prefix_stem g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block**: every face label has a separated stem. -/
theorem drop_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.family.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn zheads l := by
  intro τ hτ e l hl
  rw [Tile.Construction.FrameZero.Drop.family_stock, Finset.mem_union] at hτ
  rcases hτ with h | h
  · exact old_stem τ h e l hl
  · exact private_stem τ h e l hl

end Drop

end Z10Source

end QueryHeads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Family.Inventory.stock Tile.Construction.Family.Family.stock

namespace ResetReceiver

open Tile.Construction.Travel.TrvComponentOrient

open Tile.Construction.Family.FOrientCore

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

end ResetReceiver

namespace SourceRoute

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.Lift1J (LL stepOK stationCk readGuardC exitGuardC exitDir exitCell exitLab)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P mv dirs)

open Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

end

end SourceRoute

end Tile.Construction.Travel.TrvStationRegistration



end

-- source: Tile.Construction.Passes.Lift.LftCopyReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.Colour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver.Colour

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.PaintLiftStock (copyRef)

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.FOrientCore (OrientedBy)

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft)

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMarks

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.Construction.Passes.Lift.LftCopyGrammar

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMarks

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.DlyMarks

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver.DlyMarks

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

open Tile.Construction.Family.FOrientCore (OrientedBy)

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft)

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drp_grammar q6d_grammar)

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.sourceStateName

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.OwnedCore

namespace Z10Source

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10Source

end Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Family.OwnedCore

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Travel.TrvStationOrient (rot)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P blk GoodRoute mem_dirs)

open SourceMembership (actualE)

variable {L' : Type} [DecidableEq L']

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

/-- The last original COPY pass answers its actual TRAVEL launch with the
complete first reader. The query carries the COPY source's outer frame;
there is no intrinsic DELAY gate rotation at this handoff. -/
theorem copy1_launch_fibre (f : Fin 4) (p : Parity) (mu : Mode) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre zm
      (some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 1 mu))) =
      {Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU f (if mu then .T else .D)
          p.flip} := by
  have launch : Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 1 mu =
      Tile.Construction.Family.F0DelayTagged.gateBase (if mu then .T else .D) p.flip := by
    change Tile.Construction.Travel.TrvRoute.trvLaunch p.flip (if mu then .T else .D) = _
    cases mu
    · exact Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3 .D p.flip
    · exact Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3 .T p.flip
  rw [launch, Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame,
    ← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame]
  exact Tile.Construction.Passes.Delay.DepositRepairFibres.travel_gate_fibre f
      (if mu then .T else .D) p.flip

end Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal



end

-- source: Tile.Construction.Passes.Tdn.RouteReceiving
section

set_option autoImplicit false

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab inFace_some relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL spellT)

open Tile.Construction.Passes.Tdn.StructJ (tag entsN allShapesN spellN spellG)

open Tile.Construction.Passes.Tdn.RouteOrient (rTile)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm xp)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab inFace_some readerTileL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN allShapesN recv_in spellG)

open Tile.Construction.Passes.Tdn.StationOrient (strTile)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab relabel)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR spellT)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

theorem seam_ne_prefixed (side : Fin 4) (q : Bool)
    (head tail : String) (f : Fin 4)
    (apart : ∀ s ∈ seamStems, Sep s [head]) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
      Tile.Construction.Frames.Frozen.label f (head ++ tail) := by
  intro equal
  have start : HeadIn [head] head :=
    HeadIn.of_stemIn (StemIn.lit (by simp))
  have incoming := (start.append tail).append (Tile.Construction.Frames.Frozen.suffix f)
  change HeadIn [head] (Tile.Construction.Frames.Frozen.label f (head ++ tail)) at incoming
  rw [← equal] at incoming
  exact not_headIn_of_stemIn apart (seam_grammar side q) incoming

theorem seam_north_label_ne (side : Fin 4) (q : Bool)
    (raw : String) (f : Fin 4) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
      Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.northBase
          raw) := by
  have apart := seam_ne_prefixed side q
    "c43-r1-north[north17[base," (raw ++ "]]") f (by decide +kernel)
  change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
    Tile.Construction.Frames.Frozen.label f (("c43-r1-north[north17[base," ++ raw) ++ "]]")
  rw [String.append_assoc]
  exact apart

theorem seam_lo3_label_ne (side : Fin 4) (q : Bool)
    (j : Pass) (p : Bool) (f : Fin 4) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
      Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.lo j p 3) := by
  change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
    Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.northBase _)
  exact seam_north_label_ne side q _ f

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear)

open Tile.Construction.Family.OwnedCore

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm)

/-- The actual LO3 receiving face selects the complete first TDN station tile
from the original repaired stock. The genuine seed launch on zp is retained. -/
theorem star_lo3 (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) (f : Fin 4)
    (u : PhysicalTile 3 String)
        (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdn.Core.lo j p 3))) :
    u = Tile.Construction.Frames.Frozen.tile f (firstLO3 j p) := by
  have old (u : PhysicalTile 3 String)
      (owned : u ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock)
      (face : u zm = some (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Tdn.Core.lo j p 3))) :
      u = Tile.Construction.Frames.Frozen.tile f (firstLO3 j p) := by
    obtain ⟨fam, member⟩ := (Tile.Construction.Family.Inventory.mem_stock
        (I := Tile.Construction.Labels.Inventory.r5Inventory)).mp owned
    rcases Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_or_F fam with nonF | ⟨frame,rfl⟩
    · exact (Tile.Construction.Passes.Tdn.Lo3NonF.nonF_lo3_zm fam
        (by intro frame equal; cases equal; exact nonF) u member j p f face).elim
    · exact f_lo3 j p f frame u member face
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with
      ⟨prior,_⟩ | fresh
  · rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff u).mp prior
      with
      ⟨owned,_⟩ | ⟨side,q,_,rfl⟩
    · exact old u owned face
    · by_cases output : zm = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir side
      · rw [output,Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output,Option.some.injEq]
          at face
        exact (seam_lo3_label_ne (side+2) q j p f face).elim
      · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output side q zm output] at face
        have owned : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork side q ∈
            (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b side)).stock := by
          change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork side q ∈
              (Tile.Construction.Frames.Frozen.family side
              Tile.Construction.FrameZero.Z10BStructural.base).stock
          exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base side q
        exact (Tile.Construction.Passes.Tdn.Lo3NonF.nonF_lo3_zm (.z10b side)
          (by intro jf same; cases same) _ owned j p f face).elim
  · exact (N_lo3_ne j p f u fresh face).elim

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR spellT)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drp_grammar q6d_grammar)

end Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

end Tile.Construction.Passes.Tdn.RouteReceiving



end

-- source: Tile.Construction.Orientation.Tdn
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Tdn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

open Tile.Construction.Orientation.Projection (positive_faces)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The first reader cell of the LU on its receiving face. -/
theorem readerTileL_lu_zm :
    Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.lu zm =
      some (Tile.Construction.Passes.Lift.Lift1J.LL.lo false 3) := rfl

theorem readerTileL_lu_xp :
    Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.lu xp =
      some (Tile.Construction.Passes.Lift.Lift1J.LL.ln 0) := rfl

theorem readerTileL_lu_other (d : Direction 3) (h1 : d ≠ zm) (h2 : d ≠ xp) :
    Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.lu d = none := by
  simp only [Tile.Construction.Passes.Lift.Lift1J.readerTileL]
  rw [if_neg h1, if_neg h2]

/-- **The first station entry**: the LU receives `lo … 3` on `zm`. -/
theorem lu_entry (j : Pass) (p b : Bool) (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (htile : en.t = Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.lu) :
    en.ind = zm ∧ Tile.Construction.Passes.Lift.Lift1J.inLab en =
        Tile.Construction.Passes.Lift.Lift1J.LL.lo false 3 := by
  have hface := Tile.Construction.Passes.Lift.Lift1J.inFace_some
      ((Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).ent en hen).1
  rw [htile] at hface
  have hdir := (Tile.Construction.Passes.Tdn.StructJ.recv_in j p b
      (Tile.Construction.Passes.Tdn.StructJ.allShapesN p b) en hen).2
  by_cases hz : en.ind = zm
  · refine ⟨hz, ?_⟩
    rw [hz, readerTileL_lu_zm] at hface
    exact (Option.some.inj hface).symm
  · exfalso
    have hxp : en.ind = xp := by
      by_contra hx
      rw [readerTileL_lu_other en.ind hz hx] at hface
      exact absurd hface (by simp)
    have hinl : Tile.Construction.Passes.Lift.Lift1J.inLab en =
        Tile.Construction.Passes.Lift.Lift1J.LL.ln 0 := by
      rw [hxp, readerTileL_lu_xp] at hface
      exact (Option.some.inj hface).symm
    rw [hinl, hxp] at hdir
    have hd : Tile.Construction.Passes.Tdn.StructJ.dirG
        (Tile.Construction.Passes.Tdn.StructJ.tag j p b (Tile.Construction.Passes.Lift.Lift1J.LL.ln
        0)) = xm := rfl
    rw [hd] at hdir
    exact absurd hdir (by decide)

section LaunchReceiver

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.EvenStation

end LaunchReceiver

section LaunchExtras

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.EvenStation

end LaunchExtras

section LaunchInstalled

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.State

open Tile.Construction.Labels.Inventory (Fam)

end LaunchInstalled

namespace NP

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

section Lo

end Lo

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FLCTrv

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

end NP

namespace LftWalk

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end LftWalk

namespace Z10BWalk

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.RootedNative (seedClosure seedLabel drpLabel XLabel)

open Tile.Construction.Seed.ClosureZLabels (ZLabel)

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10BT

end Z10BWalk

section LaunchAway

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.ProbeTailFSourceExclusion

open Tile.Construction.Family.ProbeTailFSourceTransport

open Tile.Construction.Family.F0TaggedCore

end LaunchAway

section LaunchReceiverFinal

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

end LaunchReceiverFinal

open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint prevPoint nextPoint toward)

end Tile.Construction.Orientation.Tdn



end

-- source: Tile.Construction.Travel.TrvRouteAdmitted
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvRouteAdmitted

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym yp xm xp zm zp pos)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG allShapesT)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inLab inOK inFace_some)

open Tile.Construction.Travel.TrvStationOrient (strTile rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir station_class station_endsBr char7_eq)

open Tile.Construction.Travel.TrvComponentOrient (roleTile tail0Tile inR inPort role_in recvDir_fs frame_eq)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary in
theorem boundary_non_gate (g : Tile.Construction.Passes.Delay.Core.Label)
    (notGate : ∀ mu q, g ≠ .gate mu q) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
      Tile.Construction.Frames.Frozen.label j (Tile.Construction.Passes.Delay.Spelling.spell
          g) := by
  have tagged : Tile.Construction.Family.F0DelayTagged.taggedSpell g =
      (Tile.Construction.Passes.Delay.Spelling.spell g, (0 : Fin 4)) := by
    cases g with
    | gate mu q => exact (notGate mu q rfl).elim
    | _ => rfl
  change Tile.Construction.Family.F0DelayTagged.render
    ((Tile.Construction.Family.F0DelayTagged.taggedSpell g).1,
        (Tile.Construction.Family.F0DelayTagged.taggedSpell g).2+j) = _
  rw [tagged]
  change Tile.Construction.Family.F0DelayTagged.render
      (Tile.Construction.Passes.Delay.Spelling.spell g, (0 : Fin 4)+j) = _
  rw [zero_add, Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame,
    Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame]

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Family.Inventory.stock Tile.Construction.Family.Family.stock

/-- The literal DELAY North-LO3 boundary spelling is the framed launch label. -/
theorem boundary_lo3_frame (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (state : Tile.Construction.Passes.Delay.Control.DState) (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.north mu (.lo p state 3))
        f =
      Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Delay.NorthSpelling.spell mu
          (.lo p state 3)) := by
  simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.FrameAction.standard_rotLabel,
    Tile.Construction.Family.F0DelayTagged.taggedSpell]
  change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4)+f) = _
  rw [zero_add]
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame _ f

/-- Whole-stock first TRAVEL reader at the actual TRAVEL launch label. -/
theorem star_first_trv (f : Fin 4) (p : Parity) (mu : Tile.Construction.Travel.TrvKey.Mode)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.TrvRoute.trvLaunch p mu))) :
    u = Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Travel.TrvReader.readerTile p (Tile.Construction.Travel.TrvControl.initial
          mu) false .lu) := by
  have mem : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre zm
      (some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.TrvRoute.trvLaunch p
          mu))) :=
    Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hu, face⟩
  cases mu with
  | D =>
    have key : Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p.flip 1 false =
        Tile.Construction.Travel.TrvRoute.trvLaunch p .D := by
      unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
      rw [if_neg (by decide)]
      cases p <;> rfl
    rw [← key] at mem
    rw [Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal.copy1_launch_fibre f p.flip false]
        at mem
    rw [Finset.mem_singleton] at mem
    rw [mem]
    simp only [Bool.false_eq_true, if_false]
    cases p <;> rfl
  | T =>
    have key : Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p.flip 1 true =
        Tile.Construction.Travel.TrvRoute.trvLaunch p .T := by
      unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
      rw [if_neg (by decide)]
      cases p <;> rfl
    rw [← key] at mem
    rw [Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal.copy1_launch_fibre f p.flip true]
        at mem
    rw [Finset.mem_singleton] at mem
    rw [mem]
    simp only [if_true]
    cases p <;> rfl

/-- Whole-stock first DELAY reader at the actual DELAY launch label. -/
theorem star_first_dly (f : Fin 4) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
      (Tile.Construction.Passes.Delay.NorthSpelling.spell mu
        (.lo p Tile.Construction.Passes.Delay.Control.initial 3)))) :
    u = Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile f
      (Tile.Construction.Passes.Delay.Driver.luTile mu p
          Tile.Construction.Passes.Delay.Control.initial) := by
  have mem : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre zm
      (some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Delay.NorthSpelling.spell mu
        (.lo p Tile.Construction.Passes.Delay.Control.initial 3)))) :=
    Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hu, face⟩
  rw [← boundary_lo3_frame mu p Tile.Construction.Passes.Delay.Control.initial f] at mem
  rw [Tile.Construction.Passes.Delay.TailRegistration.star_lo3_fibre mu p
      Tile.Construction.Passes.Delay.Control.initial f] at mem
  exact Finset.mem_singleton.mp mem

/-- Whole-stock first TDM station tile at the actual TDM LO3 launch label. -/
theorem star_first_tdm (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent) (member : en ∈
        Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (input : en.ind = zm)
    (entry : Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en zm =
      some (Tile.Construction.Passes.Tdm.North.lo j mu p 3))
    (f : Fin 4) (u : PhysicalTile 3 String)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdm.North.lo j mu p 3))) :
    u = Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.StationRef.strTileM j
        mu p b en) := by
  have atInput : Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en en.ind =
      some (Tile.Construction.Passes.Tdm.StationRef.spellM j mu p b
          (Tile.Construction.Passes.Lift.Lift1J.inLab en)) := by
    change (en.t en.ind).map (Tile.Construction.Passes.Tdm.StationRef.spellM j mu p b) = _
    rw [Tile.Construction.Passes.Lift.Lift1J.inFace_some
        ((Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).ent en member).1]
    rfl
  have oldInput : Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en en.ind =
      some (Tile.Construction.Passes.Tdm.North.lo j mu p 3) := by
    rw [input]
    exact entry
  have query : Tile.Construction.Passes.Tdm.LabelDir.spellGM j mu
      (Tile.Construction.Passes.Tdn.StructJ.tag 0 p b (Tile.Construction.Passes.Lift.Lift1J.inLab
      en)) =
      Tile.Construction.Passes.Tdm.North.lo j mu p 3 := by
    rw [Tile.Construction.Passes.Tdm.LabelDir.spellGM_tag]
    exact Option.some.inj (atInput.symm.trans oldInput)
  have direction : Tile.Construction.Travel.TrvStationOrient.rot f en.ind = zm := by
    rw [input]
    fin_cases f <;> rfl
  apply Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.star_station u stock j mu p
      b en member f
  rw [direction, query]
  exact face

/-- Whole-stock first TDN station tile at the actual TDN LO3 label. -/
theorem star_first_tdn (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) (f : Fin 4)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdn.Core.lo j q 3))) :
    u = Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3
        j q) :=
  Tile.Construction.Passes.Tdn.RouteReceiving.star_lo3 j q f u hu face

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

attribute [local irreducible] SourcePiece.moves

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Select.SeamLifts

end Tile.Construction.Travel.TrvRouteAdmitted



end

-- source: Tile.Construction.Orientation.Trv
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedVariables false

namespace Tile.Construction.Orientation.Trv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step finalKey initial)

open Tile.Construction.Travel.TrvKey (Key)

open Tile.Construction.Family.SelectKeyedRoute (Port Role)

open Tile.Construction.Passes.Lift.Lift1J (Ent)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

open Tile.Construction.Orientation.Projection (positive_faces)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem tileRaw_station (f : Fin 4) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : EnOk p s b en)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvStationOrient.strTile p s b en))) :
    tileRaw (.station f p s b en hen hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvStationOrient.strTile p s
          b en) := rfl

theorem tileRaw_role (f : Fin 4) (p : Parity) (k : Key) (r : Role)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r))) :
    tileRaw (.role f p k r hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvComponentOrient.roleTile p
          k r) := rfl

theorem tileRaw_tail (f : Fin 4) (p : Parity) (k : Key)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k))) :
    tileRaw (.tail f p k hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvComponentOrient.tail0Tile
          p k) := rfl

theorem input_station (f : Fin 4) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : EnOk p s b en)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvStationOrient.strTile p s b en))) :
    input (.station f p s b en hen hmem) = Tile.Construction.Travel.TrvStationOrient.rot f en.ind :=
        rfl

theorem input_role (f : Fin 4) (p : Parity) (k : Key) (r : Role)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r))) :
    input (.role f p k r hmem) = Tile.Construction.Travel.TrvStationOrient.rot f
        (Tile.Construction.Travel.TrvComponentOrient.inR r) :=
  rfl

theorem input_tail (f : Fin 4) (p : Parity) (k : Key)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k))) :
    input (.tail f p k hmem) = Tile.Construction.Travel.TrvStationOrient.rot f ym := rfl

/-- A frame sends the source face `d` to the framed face `rot f d`, with the framed label. -/
theorem frozen_face (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Travel.TrvStationOrient.rot f d) =
      (T d).map (Tile.Construction.Frames.Frozen.label f) := by
  change Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow f.val) d) = _
  rw [Tile.Construction.Frames.Frozen.tile_apply, Equiv.symm_apply_apply]

/-- Framing preserves nonblankness of a face. -/
theorem frozen_isSome (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    (Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Travel.TrvStationOrient.rot f
        d)).isSome = (T d).isSome := by
  rw [frozen_face, Option.isSome_map]

/-- The frame rotation commutes with the opposite face. -/
theorem rot_opp (f : Fin 4) : ∀ x : Direction 3,
    (Tile.Construction.Travel.TrvStationOrient.rot f x).opposite =
        Tile.Construction.Travel.TrvStationOrient.rot f x.opposite := by
  fin_cases f <;> apply Tile.Checker.TreeStock.Stock.dir_cases <;> decide

/-- The frame rotation fixes the `z` faces. -/
theorem rot_zm (f : Fin 4) : Tile.Construction.Travel.TrvStationOrient.rot f zm = zm := by
  fin_cases f <;> rfl

/-- Recover the source face of a framed face. -/
theorem exists_unrot (f : Fin 4) (e : Direction 3) :
    ∃ d : Direction 3, e = Tile.Construction.Travel.TrvStationOrient.rot f d :=
  ⟨(Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow f.val)).symm
      e, by
    change e = Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow f.val)
      ((Equiv.symm (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow f.val))) e)
    exact (Equiv.apply_symm_apply _ e).symm⟩

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .station f p s b en hen _ => by
      rw [tileRaw_station, input_station, frozen_isSome]
      exact Tile.Construction.Travel.TrvStationOrient.in_some p s b en hen.out
  | .role f p k r _ => by
      rw [tileRaw_role, input_role, frozen_isSome,
          Tile.Construction.Travel.TrvComponentOrient.role_in p k r]
      rfl
  | .tail f p k _ => by
      rw [tileRaw_tail, input_tail, frozen_isSome,
          Tile.Construction.Travel.TrvComponentOrient.tail0_ym]
      rfl

/-- **The role of a nonlaunch port**: its receiving role, with that port for input. -/
theorem recvR_of_port (π : Port) (hπ : π ≠ .launch) :
    ∃ r : Role, Tile.Construction.Passes.Out.BtermLiftJ.recvR π = .role r ∧
      Tile.Construction.Travel.TrvComponentOrient.inPort r = π := by
  cases π with
  | launch => exact absurd rfl hπ
  | tailEdge i => exact ⟨.tailRest i, rfl, rfl⟩
  | tailFork => exact ⟨.tailFork, rfl, rfl⟩
  | resetLower ph => exact ⟨.lower ph 0, rfl, by decide +revert⟩
  | lowerEdge ph i =>
      refine ⟨.lower ph i.succ, rfl, ?_⟩
      simp only [Tile.Construction.Travel.TrvComponentOrient.inPort, Fin.val_succ,
          Nat.add_one_ne_zero,
        dite_false]
      exact congrArg (Port.lowerEdge ph) (Fin.ext (by simp only [Fin.val_succ]; omega))
  | resetWestIn => exact ⟨.west 0, rfl, by decide +revert⟩
  | westEdge i =>
      refine ⟨.west i.succ, rfl, ?_⟩
      simp only [Tile.Construction.Travel.TrvComponentOrient.inPort, Fin.val_succ,
          Nat.add_one_ne_zero,
        dite_false]
      exact congrArg Port.westEdge (Fin.ext (by simp only [Fin.val_succ]; omega))
  | resetArrive => exact ⟨.middleFork, rfl, rfl⟩
  | resetUpper => exact ⟨.head 0, rfl, by decide +revert⟩
  | headEdge i =>
      refine ⟨.head i.succ, rfl, ?_⟩
      simp only [Tile.Construction.Travel.TrvComponentOrient.inPort, Fin.val_succ,
          Nat.add_one_ne_zero,
        dite_false]
      exact congrArg Port.headEdge (Fin.ext (by simp only [Fin.val_succ]; omega))

/-- The LU entry's String tile is the source reader LU. -/
theorem strTile_lu (p : Parity) (s : State) (b : Bool) (en : Ent)
    (ht : en.t = Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.lu) :
    Tile.Construction.Travel.TrvStationOrient.strTile p s b en =
      Tile.Construction.Travel.TrvReader.readerTile p s b .lu := by
  rw [Tile.Construction.Travel.TrvStationOrient.strTile, ht,
      Tile.Construction.Travel.J.readerTile_eqT p s b .lu]
  rfl

theorem readerTileL_lu_zm :
    Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.lu zm =
      some (Tile.Construction.Passes.Lift.Lift1J.LL.lo false 3) := rfl

theorem readerTileL_lu_xp :
    Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.lu xp =
      some (Tile.Construction.Passes.Lift.Lift1J.LL.ln 0) := rfl

theorem readerTileL_lu_other (d : Direction 3) (h1 : d ≠ zm) (h2 : d ≠ xp) :
    Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.lu d = none := by
  simp only [Tile.Construction.Passes.Lift.Lift1J.readerTileL]
  rw [if_neg h1, if_neg h2]

/-- **The first station entry**: the LU receives `lo … 3` on `zm`. -/
theorem lu_entry (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b))
    (htile : en.t = Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.lu) :
    en.ind = zm ∧ Tile.Construction.Passes.Lift.Lift1J.inLab en =
        Tile.Construction.Passes.Lift.Lift1J.LL.lo false 3 := by
  have hface := Tile.Construction.Passes.Lift.Lift1J.inFace_some
      ((Tile.Construction.Travel.J.allShapesT p b (written s b)).ent en hen).1
  rw [htile] at hface
  have hdir := (Tile.Construction.Travel.J.recv_in p s b
      (Tile.Construction.Travel.J.allShapesT p b (written s b)) en hen).2
  by_cases hz : en.ind = zm
  · refine ⟨hz, ?_⟩
    rw [hz, readerTileL_lu_zm] at hface
    exact (Option.some.inj hface).symm
  · exfalso
    have hxp : en.ind = xp := by
      by_contra hx
      rw [readerTileL_lu_other en.ind hz hx] at hface
      exact absurd hface (by simp)
    have hinl : Tile.Construction.Passes.Lift.Lift1J.inLab en =
        Tile.Construction.Passes.Lift.Lift1J.LL.ln 0 := by
      rw [hxp, readerTileL_lu_xp] at hface
      exact (Option.some.inj hface).symm
    rw [hinl, hxp] at hdir
    have hd : Tile.Construction.Travel.J.dirG (Tile.Construction.Travel.J.tag p s b
        (Tile.Construction.Passes.Lift.Lift1J.LL.ln 0)) = xm :=
      Tile.Construction.Travel.J.dirG_tag_nonpriv p s b (step s b) _ rfl
    rw [hd] at hdir
    exact absurd hdir (by decide)

/-- The literal TDN launch `1` is the `lo … 3` of TDN pass 0. -/
theorem tdnLaunch_one (p : Parity) :
    Tile.Construction.Travel.TrvRoute.tdnLaunch p 1 =
      Tile.Construction.Passes.Tdn.Core.lo ⟨0, by decide⟩
          (Tile.Construction.Travel.TrvRoute.boolParity p) 3 := by
  cases p <;> decide

theorem tdnLaunch_four (p : Parity) :
    Tile.Construction.Travel.TrvRoute.tdnLaunch p 4 =
      Tile.Construction.Passes.Tdn.Core.lo ⟨3, by decide⟩
          (Tile.Construction.Travel.TrvRoute.boolParity p) 3 := by
  cases p <;> decide

theorem tdnLaunch_ten (p : Parity) :
    Tile.Construction.Travel.TrvRoute.tdnLaunch p 10 =
      Tile.Construction.Passes.Tdn.Core.lo ⟨9, by decide⟩
          (Tile.Construction.Travel.TrvRoute.boolParity p) 3 := by
  cases p <;> decide

/-- **The TRV hand-off child**: the next pass's reader LU is a source of this block. -/
theorem trv_lu_child (f : Fin 4) (p : Parity) (mu : Tile.Construction.Travel.TrvKey.Mode)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.TrvRoute.trvLaunch p mu))) :
    ∃ s' : Src, tileRaw s' = u ∧ input s' = zm := by
  have htile := Tile.Construction.Travel.TrvRouteAdmitted.star_first_trv f p mu u hu face
  obtain ⟨en, hhead, -, ht⟩ := (Tile.Construction.Travel.J.allShapesT p false
      (written (initial mu) false)).head
  have hen : en ∈ entsT p false (written (initial mu) false) := List.mem_of_mem_head? hhead
  obtain ⟨hind, -⟩ := lu_entry p (initial mu) false en hen ht
  have hstr := strTile_lu p (initial mu) false en ht
  have hmem : Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Travel.TrvStationOrient.strTile p (initial mu) false en) ∈
          starInventory.stock := by
    rw [hstr, ← htile]
    exact hu
  refine ⟨.station f p (initial mu) false en ⟨hen⟩ ⟨hmem⟩, ?_, ?_⟩
  · show Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvStationOrient.strTile p
      (initial mu) false en) = u
    rw [hstr]
    exact htile.symm
  · show Tile.Construction.Travel.TrvStationOrient.rot f en.ind = zm
    rw [hind, rot_zm]

/-- **The TDM hand-off child**: the TDM first station of the pass. -/
theorem tdm_launch_child (f : Fin 4) (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p b : Bool)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdm.North.lo j mu p 3))) :
    ∃ s' : Tile.Construction.Orientation.Tdm.Src, Tile.Construction.Orientation.Tdm.tileRaw s' = u ∧
      Tile.Construction.Orientation.Tdm.input s' = zm := by
  obtain ⟨en, hhead, -, ht⟩ := (Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).head
  have hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b := List.mem_of_mem_head? hhead
  obtain ⟨hind, -⟩ := Tile.Construction.Orientation.Tdn.lu_entry ⟨0, by decide⟩ p b en hen ht
  have hstr : Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en zm =
      some (Tile.Construction.Passes.Tdm.North.lo j mu p 3) := by
    show (en.t zm).map (Tile.Construction.Passes.Tdm.StationRef.spellM j mu p b) = _
    rw [ht]
    rfl
  have htile := Tile.Construction.Travel.TrvRouteAdmitted.star_first_tdm j mu p b en hen hind hstr f
      u hu face
  have hmem : Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en) ∈
      starInventory.stock := by
    rw [← htile]
    exact hu
  refine ⟨.station f j mu p b en hen hmem, htile.symm, ?_⟩
  show Tile.Construction.Travel.TrvStationOrient.rot f en.ind = zm
  rw [hind, rot_zm]

/-- **The TDN hand-off child**: the TDN first LO3 reader of the pass. -/
theorem tdn_launch_child (f : Fin 4) (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdn.Core.lo j q 3))) :
    ∃ s' : Tile.Construction.Orientation.Tdn.Src, Tile.Construction.Orientation.Tdn.tileRaw s' = u ∧
      Tile.Construction.Orientation.Tdn.input s' = zm := by
  have htile := Tile.Construction.Travel.TrvRouteAdmitted.star_first_tdn j q f u hu face
  obtain ⟨en, hhead, -, ht⟩ := (Tile.Construction.Passes.Tdn.StructJ.allShapesN q false).head
  have hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN q false := List.mem_of_mem_head? hhead
  obtain ⟨hind, hinl⟩ := Tile.Construction.Orientation.Tdn.lu_entry j q false en hen ht
  have hstr : Tile.Construction.Passes.Tdn.StationOrient.strTile j q false en =
      Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 j q :=
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.station_of_incoming_lo3 j q
        false en hen
      (by rw [hinl]; rfl)
  have hmem : Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Passes.Tdn.StationOrient.strTile j q false en) ∈
      starInventory.stock := by
    rw [hstr, ← htile]
    exact hu
  refine ⟨.station f j q false en hen hmem, ?_, ?_⟩
  · show Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.StationOrient.strTile
      j q false en) = u
    rw [hstr]
    exact htile.symm
  · show Tile.Construction.Travel.TrvStationOrient.rot f en.ind = zm
    rw [hind, rot_zm]

/-- **The DELAY hand-off child**: the DELAY first reader of the mode, named exactly. -/
theorem dly_launch_child (f : Fin 4) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Passes.Delay.Control.Mode) (u : PhysicalTile 3 String)
    (hu : u ∈ starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
      (Tile.Construction.Passes.Delay.NorthSpelling.spell mu
        (.lo p Tile.Construction.Passes.Delay.Control.initial 3)))) :
    u = Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile f
      (Tile.Construction.Passes.Delay.Driver.luTile mu p
          Tile.Construction.Passes.Delay.Control.initial) :=
  Tile.Construction.Travel.TrvRouteAdmitted.star_first_dly f p mu u hu face

/-- **The `ConeLaw` clause of every keyed-route role**, all eleven launch keys. -/
theorem role_case (f : Fin 4) (p : Parity) (k : Key) (r : Role)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r))) :
    Case (.role f p k r hmem) := by
  intro u e hu hpos
  obtain ⟨d, rfl⟩ := exists_unrot f e
  by_cases hdi : d = Tile.Construction.Travel.TrvComponentOrient.inR r
  · exact Or.inl (by rw [hdi]; rfl)
  obtain ⟨L, hX, hY⟩ := positive_faces (tileRaw (.role f p k r hmem)) u
    (Tile.Construction.Travel.TrvStationOrient.rot f d) hpos
  rw [tileRaw_role, frozen_face] at hX
  obtain ⟨a, ha, hLa⟩ := Option.map_eq_some_iff.mp hX
  rw [rot_opp, ← hLa] at hY
  obtain ⟨π, hface, hπa⟩ := Option.map_eq_some_iff.mp ha
  rw [← hπa] at hY
  rcases Tile.Construction.Passes.Out.BtermLiftJ.face_spec (.role r) d π hface with ⟨hr, hd⟩ | hd
  · have heq : Tile.Construction.Passes.Out.BtermLiftJ.inDir π =
      Tile.Construction.Travel.TrvComponentOrient.inR r := by
      rw [Tile.Construction.Travel.TrvComponentOrient.recvR_inPort π r hr.symm]
      rfl
    exact absurd (hd.trans heq) hdi
  · rw [hd, Direction.opposite_opposite] at hY
    by_cases hπ : π = .launch
    · have hzm : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.TrvRoute.nextLaunch p k)) := by
        have h2 : u (Tile.Construction.Travel.TrvStationOrient.rot f zm) =
            some
                (Tile.Construction.Frames.Frozen.label f
                (Tile.Construction.Travel.TrvRoute.nextLaunch p k)) := by
          rw [hπ] at hY
          exact hY
        rwa [rot_zm] at h2
      have hgoal : ∀ s' : Src, tileRaw s' = u → input s' = zm →
          (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite = input s' := by
        intro s' _ hi
        rw [hi, rot_opp, hd, Direction.opposite_opposite, hπ]
        exact rot_zm f
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
      · obtain ⟨s', ht, hi⟩ := trv_lu_child f p.flip .D u hu (by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .contD =
            Tile.Construction.Travel.TrvRoute.trvLaunch p.flip .D from rfl] at hzm
          exact hzm)
        exact Or.inr (Or.inl ⟨s', ht, hgoal s' ht hi⟩)
      · obtain ⟨s', ht, hi⟩ := trv_lu_child f p.flip .T u hu (by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .contT =
            Tile.Construction.Travel.TrvRoute.trvLaunch p.flip .T from rfl] at hzm
          exact hzm)
        exact Or.inr (Or.inl ⟨s', ht, hgoal s' ht hi⟩)
      · obtain ⟨s', ht, hi⟩ := trv_lu_child f p.flip .D u hu (by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .nextD =
            Tile.Construction.Travel.TrvRoute.trvLaunch p.flip .D from rfl] at hzm
          exact hzm)
        exact Or.inr (Or.inl ⟨s', ht, hgoal s' ht hi⟩)
      · obtain ⟨s', ht, hi⟩ := trv_lu_child f p.flip .T u hu (by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .nextT =
            Tile.Construction.Travel.TrvRoute.trvLaunch p.flip .T from rfl] at hzm
          exact hzm)
        exact Or.inr (Or.inl ⟨s', ht, hgoal s' ht hi⟩)
      · have hface' : u zm = some (Tile.Construction.Frames.Frozen.label f
            (Tile.Construction.Passes.Delay.NorthSpelling.spell
              (Tile.Construction.Travel.TrvRoute.delayMode Tile.Construction.Travel.TrvKey.Mode.D)
              (.lo p.flip Tile.Construction.Passes.Delay.Control.initial 3))) := by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .delayD =
            Tile.Construction.Travel.TrvRoute.delayLaunch p.flip
                Tile.Construction.Travel.TrvKey.Mode.D from rfl] at hzm
          exact hzm
        have hdly := dly_launch_child f p.flip _ u hu hface'
        refine Or.inr (Or.inr (Or.inl ⟨f, _, p.flip, hdly, ?_⟩))
        rw [rot_opp, hd, Direction.opposite_opposite, hπ]
        exact rot_zm f
      · have hface' : u zm = some (Tile.Construction.Frames.Frozen.label f
            (Tile.Construction.Passes.Delay.NorthSpelling.spell
              (Tile.Construction.Travel.TrvRoute.delayMode Tile.Construction.Travel.TrvKey.Mode.T)
              (.lo p.flip Tile.Construction.Passes.Delay.Control.initial 3))) := by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .delayT =
            Tile.Construction.Travel.TrvRoute.delayLaunch p.flip
                Tile.Construction.Travel.TrvKey.Mode.T from rfl] at hzm
          exact hzm
        have hdly := dly_launch_child f p.flip _ u hu hface'
        refine Or.inr (Or.inr (Or.inl ⟨f, _, p.flip, hdly, ?_⟩))
        rw [rot_opp, hd, Direction.opposite_opposite, hπ]
        exact rot_zm f
      · have hface' : u zm = some (Tile.Construction.Frames.Frozen.label f
            (Tile.Construction.Passes.Tdm.North.lo ⟨0, by decide⟩
              (Tile.Construction.Travel.TrvRoute.tdmMode Tile.Construction.Travel.TrvKey.Mode.D)
              (Tile.Construction.Travel.TrvRoute.boolParity p.flip) 3)) := by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .tdmD =
            Tile.Construction.Travel.TrvRoute.tdmLaunch p.flip
                Tile.Construction.Travel.TrvKey.Mode.D from rfl] at hzm
          exact hzm
        obtain ⟨s', ht, hi⟩ := tdm_launch_child f ⟨0, by decide⟩ _ _ false u hu hface'
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨s', ht, ?_⟩)))
        rw [hi, rot_opp, hd, Direction.opposite_opposite, hπ]
        exact rot_zm f
      · have hface' : u zm = some (Tile.Construction.Frames.Frozen.label f
            (Tile.Construction.Passes.Tdm.North.lo ⟨0, by decide⟩
              (Tile.Construction.Travel.TrvRoute.tdmMode Tile.Construction.Travel.TrvKey.Mode.T)
              (Tile.Construction.Travel.TrvRoute.boolParity p.flip) 3)) := by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .tdmT =
            Tile.Construction.Travel.TrvRoute.tdmLaunch p.flip
                Tile.Construction.Travel.TrvKey.Mode.T from rfl] at hzm
          exact hzm
        obtain ⟨s', ht, hi⟩ := tdm_launch_child f ⟨0, by decide⟩ _ _ false u hu hface'
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨s', ht, ?_⟩)))
        rw [hi, rot_opp, hd, Direction.opposite_opposite, hπ]
        exact rot_zm f
      · have hface' : u zm = some (Tile.Construction.Frames.Frozen.label f
            (Tile.Construction.Passes.Tdn.Core.lo ⟨0, by decide⟩
              (Tile.Construction.Travel.TrvRoute.boolParity p.flip) 3)) := by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .tdn0 =
            Tile.Construction.Travel.TrvRoute.tdnLaunch p.flip 1 from rfl,
            tdnLaunch_one p.flip] at hzm
          exact hzm
        obtain ⟨s', ht, hi⟩ := tdn_launch_child f ⟨0, by decide⟩ _ u hu hface'
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨s', ht, ?_⟩)))
        rw [hi, rot_opp, hd, Direction.opposite_opposite, hπ]
        exact rot_zm f
      · have hface' : u zm = some (Tile.Construction.Frames.Frozen.label f
            (Tile.Construction.Passes.Tdn.Core.lo ⟨3, by decide⟩
              (Tile.Construction.Travel.TrvRoute.boolParity p.flip) 3)) := by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .tdn1 =
            Tile.Construction.Travel.TrvRoute.tdnLaunch p.flip 4 from rfl,
            tdnLaunch_four p.flip] at hzm
          exact hzm
        obtain ⟨s', ht, hi⟩ := tdn_launch_child f ⟨3, by decide⟩ _ u hu hface'
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨s', ht, ?_⟩)))
        rw [hi, rot_opp, hd, Direction.opposite_opposite, hπ]
        exact rot_zm f
      · have hface' : u zm = some (Tile.Construction.Frames.Frozen.label f
            (Tile.Construction.Passes.Tdn.Core.lo ⟨9, by decide⟩
              (Tile.Construction.Travel.TrvRoute.boolParity p.flip) 3)) := by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .tdn3 =
            Tile.Construction.Travel.TrvRoute.tdnLaunch p.flip 10 from rfl,
            tdnLaunch_ten p.flip] at hzm
          exact hzm
        obtain ⟨s', ht, hi⟩ := tdn_launch_child f ⟨9, by decide⟩ _ u hu hface'
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨s', ht, ?_⟩)))
        rw [hi, rot_opp, hd, Direction.opposite_opposite, hπ]
        exact rot_zm f
    · obtain ⟨r', hr, hπr⟩ := recvR_of_port π hπ
      have hinR : Tile.Construction.Travel.TrvComponentOrient.inR r' =
          Tile.Construction.Passes.Out.BtermLiftJ.inDir π := by
        simp only [Tile.Construction.Travel.TrvComponentOrient.inR, hπr]
      have hface' : u (Tile.Construction.Travel.TrvStationOrient.rot f
          (Tile.Construction.Travel.TrvComponentOrient.inR r')) =
          some (Tile.Construction.Frames.Frozen.label f
            (Tile.Construction.Travel.J.portSpell p k
                (Tile.Construction.Travel.TrvComponentOrient.inPort r'))) := by
        rw [hinR, hπr]
        exact hY
      have htile := Tile.Construction.Travel.TrvRouteAdmitted.star_role p k r' u hu f hface'
      have hmem' : Tile.Construction.Frames.Frozen.tile f
          (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r') ∈
          starInventory.stock := by
        rw [← htile]
        exact hu
      refine Or.inr (Or.inl ⟨.role f p k r' ⟨hmem'⟩, ?_, ?_⟩)
      · show Tile.Construction.Frames.Frozen.tile f
          (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r') = u
        exact htile.symm
      · show (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
          Tile.Construction.Travel.TrvStationOrient.rot f
              (Tile.Construction.Travel.TrvComponentOrient.inR r')
        rw [hinR, rot_opp, hd, Direction.opposite_opposite]

/-- The reset-tail head's producing face. -/
theorem tail0_zp (p : Parity) (k : Key) :
    Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k zp =
        some (Tile.Construction.Travel.TrvRoute.tailEdge p k 0) := by
  simp only [Tile.Construction.Travel.TrvComponentOrient.tail0Tile,
      Tile.Construction.Passes.Lift.Lift1J.relabel, Tile.Construction.Travel.J.tail0RL]
  rw [if_neg (by decide : ¬ (zp = ym)), if_true]
  rfl

/-- No other face of the reset-tail head carries a label. -/
theorem tail0_other (p : Parity) (k : Key) (d : Direction 3) (h1 : d ≠ ym) (h2 : d ≠ zp) :
    Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k d = none := by
  simp only [Tile.Construction.Travel.TrvComponentOrient.tail0Tile,
      Tile.Construction.Passes.Lift.Lift1J.relabel, Tile.Construction.Travel.J.tail0RL]
  rw [if_neg h1, if_neg h2]
  rfl

/-- The opposite of `zp` is `zm`. -/
theorem zp_opp : (zp : Direction 3).opposite = zm := by decide

/-- The first tail role's input face. -/
theorem inR_tailRest_zero :
    Tile.Construction.Travel.TrvComponentOrient.inR (.tailRest 0) = zm := by decide

/-- **The `ConeLaw` clause of every reset-tail head**: the tail's first role. -/
theorem tail_case (f : Fin 4) (p : Parity) (k : Key)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k))) :
    Case (.tail f p k hmem) := by
  intro u e hu hpos
  obtain ⟨d, rfl⟩ := exists_unrot f e
  by_cases hdi : d = ym
  · exact Or.inl (by rw [hdi]; rfl)
  obtain ⟨L, hX, hY⟩ := positive_faces (tileRaw (.tail f p k hmem)) u
    (Tile.Construction.Travel.TrvStationOrient.rot f d) hpos
  rw [tileRaw_tail, frozen_face] at hX
  have hd : d = zp := by
    by_contra hz
    rw [tail0_other p k d hdi hz] at hX
    exact absurd hX (by simp)
  have hL : L = Tile.Construction.Frames.Frozen.label f
      (Tile.Construction.Travel.TrvRoute.tailEdge p k 0) := by
    have hsp : Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k d =
        some (Tile.Construction.Travel.TrvRoute.tailEdge p k 0) := by
      rw [hd]
      exact tail0_zp p k
    rw [hsp, Option.map_some, Option.some.injEq] at hX
    exact hX.symm
  have hface : u (Tile.Construction.Travel.TrvStationOrient.rot f
      (Tile.Construction.Travel.TrvComponentOrient.inR (.tailRest 0))) =
      some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.J.portSpell p k
            (Tile.Construction.Travel.TrvComponentOrient.inPort (.tailRest 0)))) := by
    show u (Tile.Construction.Travel.TrvStationOrient.rot f zm) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.TrvRoute.tailEdge p k
          0))
    rw [rot_opp, hd, zp_opp, hL] at hY
    rw [rot_zm] at hY ⊢
    exact hY
  have htile := Tile.Construction.Travel.TrvRouteAdmitted.star_role p k (.tailRest 0) u hu f hface
  have hmem' : Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Travel.TrvComponentOrient.roleTile p k (.tailRest 0)) ∈
      starInventory.stock := by
    rw [← htile]
    exact hu
  refine Or.inr (Or.inl ⟨.role f p k (.tailRest 0) ⟨hmem'⟩, ?_, ?_⟩)
  · show Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Travel.TrvComponentOrient.roleTile p k (.tailRest 0)) = u
    exact htile.symm
  · show (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      Tile.Construction.Travel.TrvStationOrient.rot f
          (Tile.Construction.Travel.TrvComponentOrient.inR (.tailRest 0))
    rw [rot_opp, hd, zp_opp, inR_tailRest_zero]

open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint prevPoint nextPoint toward)

open Tile.Construction.Passes.Lift.Lft1Guide (incoming outgoing)

open Tile.Construction.Travel.TrvSpelling (resetStartSpell resetTokenSpell paritySpell)

open Tile.Construction.Family.OwnedCore (Sep StemIn StemGrammar HeadIn Free free_of_stemGrammar not_headIn_of_stemIn not_headIn_of_sep)

/-- A literal head of a head list is a prefix of the list's head followed by anything. -/
theorem headIn_append {hd : String} {H : List String} (hm : hd ∈ H) (rest : String) :
    HeadIn H (hd ++ rest) :=
  ⟨hd, hm, by rw [String.toList_append]; exact List.prefix_append _ _⟩

/-- **A dormant reset spelling lies in the `dormantHeads` namespace.** -/
theorem dormant_head (p : Parity) (q : State)
    (hq : ∀ k : Key, finalKey q ≠ some (.live k)) :
    HeadIn dormantHeads (resetStartSpell p q) := by
  have hbase : resetStartSpell p q = "c43-r1-reset-start[" ++ paritySpell p ++ "," ++
      resetTokenSpell q ++ "]" := rfl
  cases hf : finalKey q with
  | some k =>
      cases k with
      | live k => exact absurd hf (hq k)
      | dormantBad =>
          have htok : resetTokenSpell q = "dormant-bad" := by
            unfold resetTokenSpell
            rw [hf]
          cases p
          · have he : resetStartSpell .even q = "c43-r1-reset-start[e,dormant-bad]" ++ "" := by
              rw [hbase, htok]
              simp only [paritySpell, ← String.append_assoc, String.reduceAppend]
            rw [he]
            exact headIn_append (List.Mem.head _) ""
          · have he : resetStartSpell .odd q = "c43-r1-reset-start[o,dormant-bad]" ++ "" := by
              rw [hbase, htok]
              simp only [paritySpell, ← String.append_assoc, String.reduceAppend]
            rw [he]
            exact headIn_append (List.Mem.tail _ (List.Mem.head _)) ""
  | none =>
      obtain ⟨r, hr⟩ := Tile.Construction.Travel.TrvLabelDir.stateName_trv
          (Tile.Construction.Travel.TrvControl.stateName q)
      have htok : resetTokenSpell q = "dormant-TRV." ++ r := by
        unfold resetTokenSpell
        rw [hf]
        show "dormant-" ++ Tile.Construction.Travel.TrvControl.sourceStateName q = "dormant-TRV." ++
            r
        rw [show Tile.Construction.Travel.TrvControl.sourceStateName q =
          Tile.Construction.Travel.TrvControl.renderStateName
              (Tile.Construction.Travel.TrvControl.stateName q) from rfl, hr]
        simp only [← String.append_assoc, String.reduceAppend]
      cases p
      · have he : resetStartSpell .even q = "c43-r1-reset-start[e,dormant-TRV." ++ (r ++ "]") := by
          rw [hbase, htok]
          simp only [paritySpell, ← String.append_assoc, String.reduceAppend]
        rw [he]
        exact headIn_append (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (r ++ "]")
      · have he : resetStartSpell .odd q = "c43-r1-reset-start[o,dormant-TRV." ++ (r ++ "]") := by
          rw [hbase, htok]
          simp only [paritySpell, ← String.append_assoc, String.reduceAppend]
        rw [he]
        exact headIn_append (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
          (r ++ "]")

theorem free_bgate (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgate j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupA.bgate_grammar j) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                                                        exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                            (by decide +kernel))))

theorem free_bgateSide (s j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.bgateSide s j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupA.bgateSide_grammar s j)
    (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
            exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                (by decide +kernel))))

theorem free_cbp (s : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp s)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamCbp.cbp_grammar s) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                                                   exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                       (by decide +kernel))))

theorem free_cdprime (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.cdprime j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupA.cdprime_grammar j) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                                                          exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                              (by decide +kernel))))

theorem free_drp (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family (.drp j)) :=
  free_of_stemGrammar (Tile.Construction.Family.ProbeTailOwnForeign.drp_grammar j) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                                                           exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                               (by decide +kernel))))

theorem free_fan (s : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family (.fan s)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupA.fan_grammar s) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                                                      exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                          (by decide +kernel))))

theorem free_fup (s : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family (.fup s)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupA.fup_grammar s) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                                                      exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                          (by decide +kernel))))

theorem free_leg (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family (.leg j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupA.leg_grammar j) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                                                      exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                          (by decide +kernel))))

theorem free_originGate (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.originGate j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupA.originGate_grammar j) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                                                             exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                                 (by decide +kernel))))

theorem free_originProbeRace (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.originProbeRace j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupA.originProbeRace_grammar j)
    (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
            exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                (by decide +kernel))))

theorem free_originRetCd (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.originRetCd j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupA.originRetCd_grammar j)
    (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
            exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                (by decide +kernel))))

theorem free_originSeal (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.originSeal j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupA.originSeal_grammar j) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                                                             exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                                 (by decide +kernel))))

theorem free_stitch (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.q6eStitch j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupB.q6eStitch_grammar j) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                                                            exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                                (by decide +kernel))))

theorem free_race55 (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.race55 j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupB.race55_grammar j) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                                                         exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                             (by decide +kernel))))

theorem free_ret (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family (.ret j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamRet.ret_grammar j) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                                                   exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                       (by decide +kernel))))

theorem free_retSide (s : Fin 3) (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.retSide s j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamRet.retSide_grammar s j) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                                                         exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                             (by decide +kernel))))

theorem free_seed :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family .seed) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupB.seed_grammar) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                                                     exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                         (by decide +kernel))))

/-- Every regular catalogue family is free of the dormant namespace. -/
theorem regular_free (family : Tile.Construction.Labels.Inventory.Fam) (nonF : ∀ j, family ≠ .f j)
    (nonQ6D : ∀ j, family ≠ .q6d j) (nonQ6E : ∀ j, family ≠ .q6e j)
    (nonZ : ∀ j, family ≠ .z10b j) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family family) := by
  cases family with
  | bgate j => exact free_bgate j
  | bgateSide s j => exact free_bgateSide s j
  | cbp s => exact free_cbp s
  | cdprime j => exact free_cdprime j
  | drp j => exact free_drp j
  | f j => exact (nonF j rfl).elim
  | fan s => exact free_fan s
  | fup s => exact free_fup s
  | leg j => exact free_leg j
  | originGate j => exact free_originGate j
  | originProbeRace j => exact free_originProbeRace j
  | originRetCd j => exact free_originRetCd j
  | originSeal j => exact free_originSeal j
  | q6d j => exact (nonQ6D j rfl).elim
  | q6eStitch j => exact free_stitch j
  | q6e j => exact (nonQ6E j rfl).elim
  | race55 j => exact free_race55 j
  | ret j => exact free_ret j
  | retSide s j => exact free_retSide s j
  | seed => exact free_seed
  | z10b j => exact (nonZ j rfl).elim

/-- The TRAVEL dormant reset label is a receiving label, at `ym`. -/
theorem recvDormant (p : Parity) (q : State) :
    Tile.Construction.Travel.TrvLabelDir.RecvDir (resetStartSpell p q) ym :=
  Or.inl ⟨GLab.rdr p q .reset, rfl, rfl, rfl⟩

/-- A reset label carries no mode marker. -/
theorem noTildeD (p : Parity) (q : State) : '~' ∉ (resetStartSpell p q).toList :=
  Tile.Construction.Passes.Tdm.CrossOrient.trv_station_avoids (GLab.rdr p q .reset) rfl

/-- `HeadIn` survives an appended suffix. -/
theorem headIn_append' {H : List String} {l : String} (h : HeadIn H l) (x : String) :
    HeadIn H (l ++ x) := by
  obtain ⟨hd, hm, hp⟩ := h
  refine ⟨hd, hm, ?_⟩
  rw [String.toList_append]
  exact hp.trans (List.prefix_append _ _)

/-- The Q6D head source is free of the dormant namespace. -/
theorem free_q6d (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d j)) :=
  free_of_stemGrammar (Tile.Construction.Family.ProbeTailOwnForeign.q6d_grammar j) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                                                           exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                               (by decide +kernel))))

/-- The reset label begins with the root. -/
theorem root_prefix_dormant (p : Parity) (q : State) :
    dormantRoot.toList <+: (resetStartSpell p q).toList := by
  unfold dormantRoot resetStartSpell
  simp only [String.toList_append]
  exact List.prefix_append _ _

/-- A label incomparable with the root is never a dormant reset label, in any frame. -/
theorem ne_dormant_of_sep {a : String}
    (h1 : ¬ dormantRoot.toList <+: a.toList) (h2 : ¬ a.toList <+: dormantRoot.toList)
    (j f : Fin 4) (p : Parity) (q : State) :
    a ++ Tile.Construction.Frames.Frozen.suffix j ≠ resetStartSpell p q ++
        Tile.Construction.Frames.Frozen.suffix f := by
  intro h
  have hD : dormantRoot.toList <+: (resetStartSpell p q).toList := root_prefix_dormant p q
  have ha : a.toList <+: (resetStartSpell p q ++ Tile.Construction.Frames.Frozen.suffix
      f).toList := by
    rw [← h, String.toList_append]
    exact List.prefix_append _ _
  have hD' : (resetStartSpell p q).toList <+:
      (resetStartSpell p q ++ Tile.Construction.Frames.Frozen.suffix f).toList := by
    rw [String.toList_append]
    exact List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix ha hD' with hc | hc
  · exact (List.prefix_or_prefix_of_prefix hc hD).elim h2 h1
  · exact h1 (hD.trans hc)

/-- The DELAY gate base is received at `zm`. -/
theorem gate_recv_base (mu : Tile.Construction.Passes.Delay.Control.Mode) (q : Parity) :
    Tile.Construction.Travel.TrvLabelDir.RecvDir (Tile.Construction.Family.F0DelayTagged.gateBase mu
        q) zm := by
  refine Or.inl ⟨GLab.rdr q
    (Tile.Construction.Travel.TrvControl.initial
        (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode mu))
    (.lo false 3), rfl, ?_, rfl⟩
  exact Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3 mu q

theorem marker_bare (a b : String) : '~' ∈ (a ++ "~" ++ b).toList := by
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by decide))

theorem marker_close (a b : String) : '~' ∈ (a ++ "]~" ++ b).toList := by
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by decide))

/-- Every DELAY label except the literal gate and excursion cases carries the marker. -/
theorem mode_marker_dormant (g : Tile.Construction.Passes.Delay.Core.Label)
    (notGate : ∀ mu p, g ≠ .gate mu p)
    (notExcursion : ∀ mu p k i, g ≠ .excursion mu p k i) :
    '~' ∈ (Tile.Construction.Passes.Delay.Spelling.spell g).toList := by
  cases g with
  | north mu port => exact marker_bare _ _
  | guide mu p st port =>
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell] <;> exact marker_close _ _
  | excursion mu p k i => exact (notExcursion mu p k i rfl).elim
  | resetStart mu p token => exact marker_close _ _
  | west g => exact marker_bare _ _
  | route mu p k port => exact marker_bare _ _
  | gate mu p => exact (notGate mu p rfl).elim

theorem tilde_frame_dormant (a : String) (h : '~' ∉ a.toList) (f : Fin 4) :
    '~' ∉ (Tile.Construction.Frames.Frozen.label f a).toList := by
  fin_cases f <;>
    simp [Tile.Construction.Frames.Frozen.label, Tile.Construction.Frames.Frozen.suffix,
        String.toList_append, h] <;> decide

/-- **No DELAY boundary label of any frame is the dormant reset label.** -/
theorem boundary_ne_dormant (g : Tile.Construction.Passes.Delay.Core.Label) (j : Fin 4)
    (p : Parity) (q : State) (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
      Tile.Construction.Frames.Frozen.label f (resetStartSpell p q) := by
  intro equal
  by_cases gate : ∃ mu x, g = .gate mu x
  · obtain ⟨mu, x, rfl⟩ := gate
    rw [Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame,
      ← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] at equal
    have bases := (Tile.Construction.Travel.TrvComponentOrient.frame_eq
      (Tile.Construction.Travel.TrvComponentOrient.recvDir_fs (gate_recv_base mu x))
      (Tile.Construction.Travel.TrvComponentOrient.recvDir_fs (recvDormant p q)) equal).2
    have hc := Tile.Construction.Travel.TrvLabelDir.northPort_c7
      (.lo x (Tile.Construction.Travel.TrvControl.initial
          (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode mu)) 3)
    rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3, bases] at hc
    exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq hc
        (Tile.Construction.Travel.TrvLabelDir.reset_c7 p q)) (by decide)
  have nongate : ∀ mu x, g ≠ .gate mu x := fun mu x h => gate ⟨mu, x, h⟩
  rw [Tile.Construction.Travel.TrvRouteAdmitted.boundary_non_gate g nongate j] at equal
  by_cases excursion : ∃ mu x k i, g = .excursion mu x k i
  · obtain ⟨mu, x, k, i, rfl⟩ := excursion
    have hl : Tile.Construction.Passes.Delay.Spelling.spell
        (Tile.Construction.Passes.Delay.Core.Label.excursion mu x k i) =
        "UNUSED-EXCURSION-LABEL" := rfl
    rw [hl] at equal
    exact ne_dormant_of_sep (a := "UNUSED-EXCURSION-LABEL") (by decide) (by decide) j f p q
      (by simpa only [Tile.Construction.Frames.Frozen.label] using equal)
  have nonexcursion : ∀ mu x k i, g ≠ .excursion mu x k i := fun mu x k i h =>
    excursion ⟨mu, x, k, i, h⟩
  have has : '~' ∈ (Tile.Construction.Frames.Frozen.label j
      (Tile.Construction.Passes.Delay.Spelling.spell g)).toList := by
    unfold Tile.Construction.Frames.Frozen.label
    rw [String.toList_append]
    exact List.mem_append_left _ (mode_marker_dormant g nongate nonexcursion)
  exact tilde_frame_dormant _ (noTildeD p q) f (equal ▸ has)

/-- Every fresh deposit spelling starts with a literal bang block. -/
theorem fresh_head_dormant (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (j : Fin 4) :
    StemIn ["!"] (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j) := by
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
  rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame, ← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame]
  apply StemIn.append
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase
  apply StemIn.append
  apply StemIn.append
  have bangs : Tile.Construction.Passes.Delay.DepositRepairLabels.bangs = "!" ++
      String.ofList (List.replicate Tile.Construction.Passes.Delay.DepositRepairLabels.M '!') := by
    unfold Tile.Construction.Passes.Delay.DepositRepairLabels.bangs
    rw [List.replicate_succ]
    change String.ofList
        (['!'] ++ List.replicate Tile.Construction.Passes.Delay.DepositRepairLabels.M '!') = _
    rw [String.ofList_append]
  rw [bangs]
  exact (StemIn.lit (by simp)).append _

/-- **No fresh replacement tile of any frame carries the dormant reset label.** -/
theorem new_ne_dormant (t : PhysicalTile 3 String)
    (owned : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.N)
    (p : Parity) (q : State) (hq : ∀ k : Key, finalKey q ≠ some (.live k)) (f : Fin 4) :
    t (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p q)) := by
  intro equal
  obtain ⟨a, j, i, rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff t).mp owned
  rcases Tile.Construction.Passes.Delay.DepositRepairInternal.newTile_boundary_or_fresh a j i _ _
      equal with
    res | fresh | fin
  · exact boundary_ne_dormant _ j p q f res.2.2.symm
  · obtain ⟨n, spelling⟩ := fresh
    have hhead : HeadIn dormantHeads (Tile.Construction.Frames.Frozen.label f
        (resetStartSpell p q)) :=
      headIn_append' (dormant_head p q hq) _
    rw [spelling] at hhead
    exact not_headIn_of_stemIn (H := dormantHeads) (P := ["!"]) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                                        exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                            (by decide +kernel))))
      (fresh_head_dormant (Tile.Construction.Passes.Delay.DepositRepairStock.fields a n) j) hhead
  · obtain ⟨d, l, hf, he, hg⟩ := fin
    exact boundary_ne_dormant l j p q f hg.symm

theorem DPre.not_headIn {ℓ : String} (h : DPre ℓ) : ¬ HeadIn dormantHeads ℓ := by
  obtain ⟨p, hs, hp⟩ := h
  rintro ⟨hd, hmem, hpre⟩
  obtain ⟨h1, h2⟩ := hs hd hmem
  rcases List.prefix_or_prefix_of_prefix hp hpre with h' | h'
  · exact h1 h'
  · exact h2 h'

/-- A separating stem survives an appended suffix. -/
theorem DPre.append {a : String} (h : DPre a) (x : String) : DPre (a ++ x) := by
  obtain ⟨p, hs, hp⟩ := h
  exact ⟨p, hs, by rw [String.toList_append]; exact hp.trans (List.prefix_append _ _)⟩

theorem dpre_lit {ℓ : String} (h : Sep ℓ dormantHeads) : DPre ℓ :=
  ⟨ℓ, h, by simp⟩

theorem dpre_append {p : String} (h : Sep p dormantHeads) (x : String) : DPre (p ++ x) :=
  ⟨p, h, by rw [String.toList_append]; exact List.prefix_append _ _⟩

/-- Every spelling of the even label grammar is outside the dormant namespace. -/
theorem labelSpell_dpre (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    DPre (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north g =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      cases g <;>
        (first
         | (dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
             Tile.Construction.Prefix.Spelling.northBase]
            ((
                (try (simp only [← String.append_assoc, String.reduceAppend])
                 try (simp only [String.append_assoc])
                 first
                 | exact dpre_lit (by decide)
                 | exact dpre_append (by decide) _))))
         | (dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell]
            ((
                (try (simp only [← String.append_assoc, String.reduceAppend])
                 try (simp only [String.append_assoc])
                 first
                 | exact dpre_lit (by decide)
                 | exact dpre_append (by decide) _)))))
  | downDown g =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | entryRoute =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | guide p s port =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      cases port <;>
        (dsimp only [Tile.Construction.Prefix.Spelling.guidePortSpell]
         ((
             (try (simp only [← String.append_assoc, String.reduceAppend])
              try (simp only [String.append_assoc])
              first
              | exact dpre_lit (by decide)
              | exact dpre_append (by decide) _))))
  | resetStart p key =>
      cases key with
      | complete =>
          dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
              Tile.Construction.Prefix.Spelling.resetKeySpell]
          cases p
          · simp only [Tile.Construction.Prefix.Spelling.paritySpell, Bool.false_eq_true, if_false]
            ((
                (try (simp only [← String.append_assoc, String.reduceAppend])
                 try (simp only [String.append_assoc])
                 first
                 | exact dpre_lit (by decide)
                 | exact dpre_append (by decide) _)))
          · simp only [Tile.Construction.Prefix.Spelling.paritySpell, if_true]
            ((
                (try (simp only [← String.append_assoc, String.reduceAppend])
                 try (simp only [String.append_assoc])
                 first
                 | exact dpre_lit (by decide)
                 | exact dpre_append (by decide) _)))
      | dormant s =>
          obtain ⟨r, hr⟩ := Tile.Construction.Prefix.EvenSourceLabels.q6ser_name_stem s
          cases p
          · dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
              Tile.Construction.Prefix.Spelling.resetKeySpell]
            rw [hr]
            simp only [Tile.Construction.Prefix.Spelling.paritySpell, Bool.false_eq_true, if_false]
            ((
                (try (simp only [← String.append_assoc, String.reduceAppend])
                 try (simp only [String.append_assoc])
                 first
                 | exact dpre_lit (by decide)
                 | exact dpre_append (by decide) _)))
          · dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
              Tile.Construction.Prefix.Spelling.resetKeySpell]
            rw [hr]
            simp only [Tile.Construction.Prefix.Spelling.paritySpell, if_true]
            ((
                (try (simp only [← String.append_assoc, String.reduceAppend])
                 try (simp only [String.append_assoc])
                 first
                 | exact dpre_lit (by decide)
                 | exact dpre_append (by decide) _)))
  | doubleIn p s b =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | doubleOut p s b =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | doubleEdge p s b i =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | markIn p s =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | markEdge p s i =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | backwriteIn =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | backwriteEdge i =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | backwriteResume =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))

/-- The even spelling agrees with the plain one except at the two private BACKWRITE ports. -/
theorem evenSpell_dpre (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    DPre (Tile.Construction.Prefix.EvenStation.evenSpell l) := by
  cases l with
  | backwriteIn =>
      dsimp only [Tile.Construction.Prefix.EvenStation.evenSpell,
          Tile.Construction.Prefix.EvenStation.backwriteIn]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | backwriteResume =>
      dsimp only [Tile.Construction.Prefix.EvenStation.evenSpell,
          Tile.Construction.Prefix.EvenStation.backwriteResume]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | north g => exact labelSpell_dpre (.north g)
  | downDown g => exact labelSpell_dpre (.downDown g)
  | entryRoute => exact labelSpell_dpre .entryRoute
  | guide p s port => exact labelSpell_dpre (.guide p s port)
  | resetStart p key => exact labelSpell_dpre (.resetStart p key)
  | doubleIn p s b => exact labelSpell_dpre (.doubleIn p s b)
  | doubleOut p s b => exact labelSpell_dpre (.doubleOut p s b)
  | doubleEdge p s b i => exact labelSpell_dpre (.doubleEdge p s b i)
  | markIn p s => exact labelSpell_dpre (.markIn p s)
  | markEdge p s i => exact labelSpell_dpre (.markEdge p s i)
  | backwriteEdge i => exact labelSpell_dpre (.backwriteEdge i)

theorem backwriteEdge_dpre (i : Nat) :
    DPre (Tile.Construction.Prefix.EvenStation.backwriteEdge i) := by
  dsimp only [Tile.Construction.Prefix.EvenStation.backwriteEdge]
  ((
      (try (simp only [← String.append_assoc, String.reduceAppend])
       try (simp only [String.append_assoc])
       first
       | exact dpre_lit (by decide)
       | exact dpre_append (by decide) _)))

/-- A spelled even tile face is outside the dormant namespace. -/
theorem spellTile_dpre {t : PhysicalTile 3 Tile.Construction.Prefix.PrefixStructuralReader.Label}
    (e : Direction 3) (ℓ : String) (h : Tile.Construction.Prefix.EvenStation.spellTile t e =
        some ℓ) :
    DPre ℓ := by
  obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact evenSpell_dpre l

/-- Every face label of an even station piece is outside the dormant namespace. -/
theorem stationPiece_dpre (s : Tile.Construction.Prefix.State.State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (hm : (q, t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s
        b)
    (e : Direction 3) (ℓ : String) (h : t e = some ℓ) : DPre ℓ := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0, t0⟩, -, he⟩ := List.mem_map.mp hm
    cases he
    exact spellTile_dpre e ℓ h
  · obtain ⟨i, -, he⟩ := List.mem_map.mp (Tile.Construction.Prefix.PrefixeTypedEven.mem_ite_nil hm)
    cases he
    exact Tile.Construction.Prefix.PrefixeTypedEven.detour_cases DPre
      (by
        dsimp only [Tile.Construction.Prefix.EvenStation.backwriteIn]
        ((
            (try (simp only [← String.append_assoc, String.reduceAppend])
             try (simp only [String.append_assoc])
             first
             | exact dpre_lit (by decide)
             | exact dpre_append (by decide) _))))
      (by
        dsimp only [Tile.Construction.Prefix.EvenStation.backwriteResume]
        ((
            (try (simp only [← String.append_assoc, String.reduceAppend])
             try (simp only [String.append_assoc])
             first
             | exact dpre_lit (by decide)
             | exact dpre_append (by decide) _))))
      (fun k => backwriteEdge_dpre k) i e ℓ h
  · obtain ⟨⟨q0, t0⟩, -, he⟩ := List.mem_map.mp hm
    cases he
    exact spellTile_dpre e ℓ h

/-- Every face label of the even station family is outside the dormant namespace. -/
theorem station_dpre (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock) (e : Direction 3) (ℓ : String)
    (h : t e = some ℓ) : DPre ℓ := by
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
    Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨i, rfl⟩ := ht
  exact stationPiece_dpre i.1.1 i.1.2 _ _ (List.getElem_mem i.2.isLt) e ℓ h

/-- Every spelling of the PROBE label grammar is outside the dormant namespace. -/
theorem probeLabel_dpre (l : Tile.Construction.Prefix.ProbeReader.Label) :
    DPre (Tile.Construction.Prefix.ProbeReader.labelSpell l) := by
  cases l with
  | north g =>
      dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell]
      cases g <;>
        (first
         | (dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
              Tile.Construction.Prefix.ProbeReader.northBase]
            ((
                (try (simp only [← String.append_assoc, String.reduceAppend])
                 try (simp only [String.append_assoc])
                 first
                 | exact dpre_lit (by decide)
                 | exact dpre_append (by decide) _))))
         | (dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell]
            ((
                (try (simp only [← String.append_assoc, String.reduceAppend])
                 try (simp only [String.append_assoc])
                 first
                 | exact dpre_lit (by decide)
                 | exact dpre_append (by decide) _)))))
  | guide p s port =>
      dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell]
      cases port <;>
        (dsimp only [Tile.Construction.Prefix.ProbeReader.guidePortSpell]
         ((
             (try (simp only [← String.append_assoc, String.reduceAppend])
              try (simp only [String.append_assoc])
              first
              | exact dpre_lit (by decide)
              | exact dpre_append (by decide) _))))
  | resetStart p key =>
      cases key with
      | continueKey =>
          dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
              Tile.Construction.Prefix.ProbeReader.resetKeySpell]
          cases p
          · simp only [Tile.Construction.Prefix.ProbeReader.paritySpell, Bool.false_eq_true,
              if_false]
            ((
                (try (simp only [← String.append_assoc, String.reduceAppend])
                 try (simp only [String.append_assoc])
                 first
                 | exact dpre_lit (by decide)
                 | exact dpre_append (by decide) _)))
          · simp only [Tile.Construction.Prefix.ProbeReader.paritySpell, if_true]
            ((
                (try (simp only [← String.append_assoc, String.reduceAppend])
                 try (simp only [String.append_assoc])
                 first
                 | exact dpre_lit (by decide)
                 | exact dpre_append (by decide) _)))
      | terminalKey =>
          dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
              Tile.Construction.Prefix.ProbeReader.resetKeySpell]
          cases p
          · simp only [Tile.Construction.Prefix.ProbeReader.paritySpell, Bool.false_eq_true,
              if_false]
            ((
                (try (simp only [← String.append_assoc, String.reduceAppend])
                 try (simp only [String.append_assoc])
                 first
                 | exact dpre_lit (by decide)
                 | exact dpre_append (by decide) _)))
          · simp only [Tile.Construction.Prefix.ProbeReader.paritySpell, if_true]
            ((
                (try (simp only [← String.append_assoc, String.reduceAppend])
                 try (simp only [String.append_assoc])
                 first
                 | exact dpre_lit (by decide)
                 | exact dpre_append (by decide) _)))
      | dormant s =>
          obtain ⟨r, hr⟩ := Tile.Construction.Prefix.PrefixeTypedProbe.probe_name_stem s
          cases p
          · dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
              Tile.Construction.Prefix.ProbeReader.resetKeySpell]
            rw [hr]
            simp only [Tile.Construction.Prefix.ProbeReader.paritySpell, Bool.false_eq_true,
                if_false]
            ((
                (try (simp only [← String.append_assoc, String.reduceAppend])
                 try (simp only [String.append_assoc])
                 first
                 | exact dpre_lit (by decide)
                 | exact dpre_append (by decide) _)))
          · dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
              Tile.Construction.Prefix.ProbeReader.resetKeySpell]
            rw [hr]
            simp only [Tile.Construction.Prefix.ProbeReader.paritySpell, if_true]
            ((
                (try (simp only [← String.append_assoc, String.reduceAppend])
                 try (simp only [String.append_assoc])
                 first
                 | exact dpre_lit (by decide)
                 | exact dpre_append (by decide) _)))

theorem sealSpell_dpre (p : Tile.Construction.Prefix.SealLN.Port) :
    DPre (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) := by
  cases p with
  | edge ph i =>
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | forkIn =>
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | continuePort =>
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | stopPort =>
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | originalReset =>
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell,
          Tile.Construction.Prefix.Stitch.resetEntry]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | directReturn =>
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell,
          Tile.Construction.Prefix.Stitch.returnExit]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | launch => exact probeLabel_dpre (.north (.lo true .head 3))

/-- Every face label of the retained seal is outside the dormant namespace. -/
theorem seal_dpre (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock) (d : Direction 3)
        (ℓ : String)
    (h : t d = some ℓ) : DPre ℓ := by
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact sealSpell_dpre p

/-- Every face label of a repaired PROBE station tile is outside the dormant namespace. -/
theorem probeStation_dpre (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : DPre ℓ := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change Tile.Construction.FrameZero.Probe.repair
    (Tile.Construction.Prefix.ProbeReader.physicalSpell
        (Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i)) d =
      some ℓ at h
  generalize Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i = a at h
  rcases Tile.Construction.Prefix.PrefixeTypedProbe.repair_face _ _ _ h with h' | ⟨ℓ0, h'', heq⟩
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact probeLabel_dpre l
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h''
    exact heq ▸ (probeLabel_dpre l).append "#side0"

/-- Every retained PROBE reset spelling is outside the dormant namespace. -/
theorem resetPort_dpre (p : Tile.Construction.Prefix.ProbeResetLN.Port) :
    DPre (Tile.Construction.Prefix.ProbeResetLN.spell p) := by
  cases p with
  | edge ph i =>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
          Tile.Construction.Prefix.ProbeResetLN.phaseStem]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | continueIn q =>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
      cases q <;>
        (simp only [Tile.Construction.Prefix.ProbeReader.paritySpell, if_true, Bool.false_eq_true,
            if_false]
         ((
             (try (simp only [← String.append_assoc, String.reduceAppend])
              try (simp only [String.append_assoc])
              first
              | exact dpre_lit (by decide)
              | exact dpre_append (by decide) _))))
  | terminalIn q =>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
      cases q <;>
        (simp only [Tile.Construction.Prefix.ProbeReader.paritySpell, if_true, Bool.false_eq_true,
            if_false]
         ((
             (try (simp only [← String.append_assoc, String.reduceAppend])
              try (simp only [String.append_assoc])
              first
              | exact dpre_lit (by decide)
              | exact dpre_append (by decide) _))))
  | tailFork q =>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | lower q first =>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | westIn q =>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | arrive q =>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | upper q =>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))
  | launch q => exact probeLabel_dpre (.north (.lo (!q) .head 3))
  | r2 =>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
      ((
          (try (simp only [← String.append_assoc, String.reduceAppend])
           try (simp only [String.append_assoc])
           first
           | exact dpre_lit (by decide)
           | exact dpre_append (by decide) _)))

/-- Every face label of the retained PROBE reset roles is outside the dormant namespace. -/
theorem resetFamily_dpre (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : DPre ℓ := by
  obtain ⟨r, -, rfl⟩ := (Tile.Construction.FrameZero.Probe.mem_reset_stock t).mp ht
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces r d).map
      Tile.Construction.Prefix.ProbeResetLN.spell =
    some ℓ at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact resetPort_dpre p

/-- **No Q6E source face label lies in the dormant namespace.** -/
theorem q6e_sourceBase_dpre (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock) (d : Direction 3)
        (ℓ : String)
    (h : t d = some ℓ) : DPre ℓ := by
  rcases (Tile.Construction.Prefix.PrefixeTypedFamily.mem_base_stock t).mp ht with ht | ht | ht | ht
  · exact station_dpre t ht d ℓ h
  · exact seal_dpre t ht d ℓ h
  · exact probeStation_dpre t ht d ℓ h
  · exact resetFamily_dpre t ht d ℓ h

/-- **The Q6E family carries no dormant reset label on any face, in any frame.** -/
theorem free_q6e (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.q6e j)) := by
  intro x hx d ℓ hℓ
  change x ∈ (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).stock at hx
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  change (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen i d = some ℓ at hℓ
  obtain ⟨t, hmem, d0, ℓ0, hℓ0, rfl⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_face j i d
      ℓ hℓ
  exact ((q6e_sourceBase_dpre t hmem d0 ℓ0 hℓ0).append
      (Tile.Construction.Frames.Frozen.suffix j)).not_headIn

theorem ZStem.lit {l : String} (h : Sep l dormantHeads) : ZStem l := ⟨l, "", h, by simp⟩

theorem ZStem.append {l : String} (h : ZStem l) (x : String) : ZStem (l ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc⟩

theorem ZStem.outside {l : String} (h : ZStem l) : ¬ HeadIn dormantHeads l := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact not_headIn_of_sep hp

theorem DPre.to_zstem {l : String} (h : DPre l) : ZStem l := by
  obtain ⟨p, hs, hp⟩ := h
  obtain ⟨t, ht⟩ := hp
  refine ⟨p, String.ofList t, hs, ?_⟩
  apply String.toList_injective
  rw [String.toList_append, String.toList_ofList]
  exact ht.symm

/-- Every typed even station label has a separating stem. -/
theorem q6_label_t (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    ZStem (Tile.Construction.Prefix.Spelling.labelSpell l) :=
  (labelSpell_dpre l).to_zstem

/-- Every typed PROBE station label has a separating stem. -/
theorem probe_label_t (l : Tile.Construction.Prefix.ProbeReader.Label) :
    ZStem (Tile.Construction.Prefix.ProbeReader.labelSpell l) :=
  (probeLabel_dpre l).to_zstem

theorem reset_namespace_t (l : String) :
    ZStem (Tile.Construction.Prefix.WorkingReset.namespaceReset l) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]
  ((repeat (first | exact ZStem.lit (by decide) | apply ZStem.append)))

theorem reset_first_t (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    ZStem (Tile.Construction.Prefix.WorkingReset.firstLabel a) := by
  cases a <;>
    (dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]; try simp only []) <;> ((repeat (first | exact ZStem.lit (by decide) | apply ZStem.append)))

theorem reset_final_t (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    ZStem (Tile.Construction.Prefix.WorkingReset.finalLabel a) := by
  cases a <;>
    (dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
      Tile.Construction.Prefix.WorkingReset.returnEntry,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]; try simp only []) <;> ((repeat (first | exact ZStem.lit (by decide) | apply ZStem.append)))

theorem reset_edge_t (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) :
    ZStem (Tile.Construction.Prefix.WorkingReset.edge a k) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]
  ((repeat (first | exact ZStem.lit (by decide) | apply ZStem.append)))

theorem reset_role_t (r : Tile.Construction.Prefix.WorkingReset.ResetRole)
    (e : Direction 3) (l : String)
    (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : ZStem l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Tile.Construction.Prefix.WorkingReset.faces,
      Tile.Construction.Prefix.WorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_t _
      | with_reducible exact reset_final_t _
      | with_reducible exact reset_edge_t _ _
  | inr b =>
    cases b <;>
      simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_t _
      | with_reducible exact reset_namespace_t _

theorem return_port_t (a : Tile.Construction.Prefix.Return.Port) :
    ZStem (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;>
    (dsimp only [Tile.Construction.Prefix.Return.spell,
      Tile.Construction.Prefix.Return.lab]; try simp only []) <;> ((repeat (first | exact ZStem.lit (by decide) | apply ZStem.append)))

theorem probe_reset_port_t (a : Tile.Construction.Prefix.ProbeResetLN.Port) :
    ZStem (Tile.Construction.Prefix.ProbeResetLN.spell a) :=
  (resetPort_dpre a).to_zstem

theorem seal_port_t (a : Tile.Construction.Prefix.SealLN.Port) :
    ZStem (Tile.Construction.Prefix.SealLN.spell a) := by
  cases a with
  | launch => exact probe_label_t (.north (.lo false .head 3))
  | _ =>
    (dsimp only [Tile.Construction.Prefix.SealLN.spell,
      Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
      Tile.Construction.Prefix.WorkingReset.returnExit]; try simp only [])
    ((repeat (first | exact ZStem.lit (by decide) | apply ZStem.append)))

theorem core_t : FaceZ Tile.Construction.FrameZero.Core.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Tile.Construction.Prefix.OddFamily.stationTile i e).map
      Tile.Construction.Prefix.Spelling.labelSpell = some l at h
    obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact q6_label_t m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_t r e l h
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
      Tile.Construction.Prefix.Return.spell = some l at h
    obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_t m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
      Tile.Construction.Prefix.SealLN.spell = some l at h
    obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_t m
  · change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e = some l at h
    have hbase : ∀ f m, (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) f = some m →
        ZStem m := by
      intro f m hm
      obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_label_t a
    unfold Tile.Construction.FrameZero.Probe.repair at h
    split at h
    · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hbase _ m hm).append _
      · exact hbase e l h
    · exact hbase e l h
  · change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val e).map
      Tile.Construction.Prefix.ProbeResetLN.spell = some l at h
    obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_reset_port_t m

/-- **The Z10B family carries no dormant reset label on any face, in any frame.** -/
theorem free_z10b (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.z10b j)) := by
  intro x hx e ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  obtain ⟨a, source, render⟩ := Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j
      i e ℓ hℓ
  rw [← render]
  intro hd
  rcases source with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
  · exact not_headIn_of_stemIn
      (P := Tile.Construction.Travel.TrvStationRegistration.QueryHeads.Z10Source.zheads)
      (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
              exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                  (by decide +kernel))))
      ((Tile.Construction.Travel.TrvStationRegistration.QueryHeads.Z10Source.seed_stem _
        (Tile.Construction.Family.Family.gen_mem_stock Tile.Construction.FrameZero.Seed.family k) _
            a hk).append
        (Tile.Construction.Frames.Frozen.suffix j)) hd
  · exact not_headIn_of_stemIn
      (P := Tile.Construction.Travel.TrvStationRegistration.QueryHeads.Z10Source.zheads)
      (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
              exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                  (by decide +kernel))))
      ((Tile.Construction.Travel.TrvStationRegistration.QueryHeads.Z10Source.drop_stem _
        (Tile.Construction.Family.Family.gen_mem_stock Tile.Construction.FrameZero.Drop.family k) _
            a hk).append
        (Tile.Construction.Frames.Frozen.suffix j)) hd
  · exact ((core_t k _ a hk).append (Tile.Construction.Frames.Frozen.suffix j)).outside hd

/-- **No P5 seam fork answers the dormant reset label.** -/
theorem seam_ne_dormant (j : Fin 4) (b : Bool) (p : Parity) (s : State)
    (hs : ∀ k : Key, finalKey s ≠ some (.live k)) (f : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork j b
        (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p s)) := by
  intro face
  have hhead : HeadIn dormantHeads (Tile.Construction.Frames.Frozen.label f
      (resetStartSpell p s)) :=
    headIn_append' (dormant_head p s hs) _
  by_cases output : Tile.Construction.Travel.TrvStationOrient.rot f ym =
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j
  · rw [output, Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output] at face
    have same := Option.some.inj face
    rw [← same] at hhead
    exact not_headIn_of_stemIn (P := Tile.Construction.Family.OwnedFamHeads.seamStems)
      (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
              exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                  (by decide +kernel)))) (Tile.Construction.Family.OwnedFamHeads.seam_grammar (j + 2) b) hhead
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j b _ output] at face
    have old : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j b ∈
        (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).stock := by
      change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j b ∈
        (Tile.Construction.Frames.Frozen.family j
            Tile.Construction.FrameZero.Z10BStructural.base).stock
      exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base j b
    have hz := free_z10b j (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j b) old
      (Tile.Construction.Travel.TrvStationOrient.rot f ym)
          (Tile.Construction.Frames.Frozen.label f (resetStartSpell p s)) face
    exact hz hhead

/-- **No non-`F` catalogue family answers the dormant reset label.** -/
theorem nonF_ne_dormant (family : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ j, family ≠ .f j)
    (t : PhysicalTile 3 String) (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        family).stock)
    (e : Direction 3) (p : Parity) (s : State)
    (hs : ∀ k : Key, finalKey s ≠ some (.live k)) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p s)) := by
  have hfree : Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
      family) := by
    by_cases hd : ∃ j, family = .q6d j
    · obtain ⟨j, rfl⟩ := hd
      exact free_q6d j
    by_cases he : ∃ j, family = .q6e j
    · obtain ⟨j, rfl⟩ := he
      exact free_q6e j
    by_cases hz : ∃ j, family = .z10b j
    · obtain ⟨j, rfl⟩ := hz
      exact free_z10b j
    · exact regular_free family nonF (fun j h => hd ⟨j, h⟩) (fun j h => he ⟨j, h⟩)
        (fun j h => hz ⟨j, h⟩)
  intro equal
  exact hfree t owned e _ equal (headIn_append' (dormant_head p s hs) _)

/-- **No tile of the installed star stock carries the dormant reset label on `rot f ym`.** -/
theorem dormant_no_receiver (f : Fin 4) (p : Parity) (s : State)
    (hs : ∀ k : Key, finalKey s ≠ some (.live k)) :
    ∀ u, u ∈ starInventory.stock → u (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p s)) := by
  intro u hu
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with
      ⟨old, -⟩ | fresh
  · rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff u).mp old with
      ⟨original, -⟩ | ⟨j, b, -, rfl⟩
    · obtain ⟨family, source⟩ := Tile.Construction.Family.Inventory.mem_stock.mp original
      by_cases isF : ∃ j, family = .f j
      · obtain ⟨j, rfl⟩ := isF
        exact f_ne_dormant j u source p s hs f
      · exact nonF_ne_dormant family (fun j eq => isF ⟨j, eq⟩) u source
          (Tile.Construction.Travel.TrvStationOrient.rot f ym) p s hs f
    · exact seam_ne_dormant j b p s hs f
  · exact new_ne_dormant u fresh p s hs f

theorem station_case (f : Fin 4) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : EnOk p s b en)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvStationOrient.strTile p s b en))) :
    Case (.station f p s b en hen hmem) :=
  station_case_aux dormant_no_receiver f p s b en hen hmem

/-- **The whole cone law of the row-21 block.** -/
theorem case_proof : ∀ s : Src, Case s
  | .station f p s b en hen hmem => station_case f p s b en hen hmem
  | .role f p k r hmem => role_case f p k r hmem
  | .tail f p k hmem => tail_case f p k hmem

end Tile.Construction.Orientation.Trv



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.Trv in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Travel.TrvControl (State written step finalKey initial) in
open Tile.Construction.Travel.TrvKey (Key) in
open Tile.Construction.Family.SelectKeyedRoute (Port Role) in
open Tile.Construction.Passes.Lift.Lift1J (Ent) in
open Tile.Construction.Travel.J (GLab entsT tag dirG spellG) in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank) in
open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint prevPoint nextPoint toward) in
open Tile.Construction.Passes.Lift.Lft1Guide (incoming outgoing) in
open Tile.Construction.Travel.TrvSpelling (resetStartSpell resetTokenSpell paritySpell) in
open Tile.Construction.Family.OwnedCore (Sep StemIn StemGrammar HeadIn Free) in
theorem solution :
    ∀ s : Src, Case s :=
  @Tile.Construction.Orientation.Trv.case_proof
end
