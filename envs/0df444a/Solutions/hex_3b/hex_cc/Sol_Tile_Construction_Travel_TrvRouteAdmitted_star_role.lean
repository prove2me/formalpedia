-- Prove2me | solution 1 for Tile.Construction.Travel.TrvRouteAdmitted.star_role
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:17:39.508661+00:00
-- url     : https://prove2.me/submissions/3a8076c6-48d1-48ab-9c8f-1e0a2c5bf88a

import Theorems.hex_ab.hex_f6.Thm_Tile_Construction_Travel_TrvLabelDir_recvDir_functional
import Definitions.hex_f4.hex_47.Def_Tile_Construction_Travel_SourceRegistrationTotal_grp
import Theorems.hex_1b.hex_6c.Thm_Tile_Construction_Family_OwnedFamGroupB_stitch_source_stem
import Theorems.hex_49.hex_f1.Thm_Tile_Construction_Passes_Tdn_ComponentOrient_tdn_oriented
import Theorems.hex_e3.hex_31.Thm_Tile_Construction_Family_FReceivingCompat_functional
import Theorems.hex_2a.hex_51.Thm_Tile_Construction_Family_OwnedFamGroupB_race55_grammar
import Theorems.hex_20.hex_ec.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_nodup_all
import Theorems.hex_f5.hex_9e.Thm_Tile_Construction_Family_OwnedFamGroupA_originGate_grammar
import Theorems.hex_29.hex_92.Thm_Tile_Construction_Passes_Tdn_RouteOrient_inLab_shallow
import Theorems.hex_a1.hex_6e.Thm_Tile_Construction_FrameZero_ReaderDrop_old_fibre_empty_of_disjoint
import Theorems.hex_46.hex_80.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_shearedRoute_eq
import Theorems.hex_8c.hex_4d.Thm_Tile_Construction_Family_OwnedFamGroupA_leg_grammar
import Theorems.hex_11.hex_8f.Thm_Tile_Construction_Family_OwnedFamGroupB_seed_grammar
import Theorems.hex_29.hex_0f.Thm_Tile_Construction_Passes_Tdn_ComponentOrient_recvTdn_safe
import Theorems.hex_23.hex_ed.Thm_Tile_Construction_Family_OwnedFamCbp_cbp_grammar
import Theorems.hex_e0.hex_6b.Thm_Tile_Construction_Family_OwnedFamGroupA_originSeal_grammar
import Definitions.hex_22.hex_71.Def_Tile_Construction_Labels_LabelOwnershipR1FrameZero
import Theorems.hex_2e.hex_c4.Thm_Tile_Construction_Passes_Tdm_CrossOrient_tdm_has_tilde
import Theorems.hex_ac.hex_63.Thm_Tile_Construction_Passes_Tdm_ComponentOrient_tdm_oriented
import Theorems.hex_ec.hex_da.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_recvLft_safe
import Theorems.hex_8e.hex_49.Thm_Tile_Construction_Passes_Lift_Lift1J_allShapes
import Theorems.hex_59.hex_2d.Thm_Tile_Construction_Family_OwnedFamRet_retSide_grammar
import Theorems.hex_f7.hex_95.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_faces_all
import Theorems.hex_b5.hex_29.Thm_Tile_Construction_Travel_TrvStationRegistration_SourceGrammar_q6e_base_noV
import Theorems.hex_47.hex_8f.Thm_Tile_Construction_Family_OwnedFamGroupA_fan_grammar
import Theorems.hex_f5.hex_1f.Thm_Tile_Construction_Family_OwnedFamRet_ret_grammar
import Theorems.hex_8f.hex_d2.Thm_Tile_Construction_Family_ProbeTailOwnForeign_drp_grammar
import Theorems.hex_c6.hex_fd.Thm_Tile_Construction_Travel_TrvRouteAdmitted_native
import Theorems.hex_c1.hex_a9.Thm_Tile_Construction_Passes_Tdm_CrossOrient_tdm_trv_agree
import Theorems.hex_76.hex_92.Thm_Tile_Construction_Passes_Tdm_ComponentOrient_recvTdm_functional
import Theorems.hex_ca.hex_f0.Thm_Tile_Construction_Passes_Lift_Lft1StationOrient_stationTile_cases
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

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

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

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

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

theorem gen_surjective (i : R.Index) : ∃ r : R.RawIndex, R.faces r = R.gen i :=
  R.mem_stock_iff.mp i.2

end Recipe

end Tile.Construction.Prefix.Index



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

-- source: Tile.Construction.Prefix.Decrement
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Decrement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

/-- The direct-even repair and odd reader both retain the raw HEAD interfaces. -/
theorem reader_eq_raw (p b : Bool) : reader p b = rawTile p .head b .lu := by
  funext e
  cases p <;> simp [reader, Tile.Construction.Prefix.EvenStation.reader, readerTile,
    Tile.Construction.Prefix.Transition.hasTail]

/-- A landing reader emits only its source input and output ports. -/
theorem sound : family.FaceLabelsIn allows := by
  intro i e l h
  change (reader (parity i) false e).map labelSpell = some l at h
  rw [reader_eq_raw] at h
  simp only [rawTile] at h
  split_ifs at h with hz hx
  · exact ⟨parity i, Or.inr ⟨hz, (Option.some.inj h).symm⟩⟩
  · exact ⟨parity i, Or.inl ⟨hx, (Option.some.inj h).symm⟩⟩
  · cases h

/-- The even literal key is the restored direct-even HEAD reader. -/
theorem even_key : Tile.Construction.Family.FamiliesSmall.q6dKeys[0] = family.gen (0 : Fin 2) := by
  funext ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

/-- The odd literal key is the native odd HEAD reader. -/
theorem odd_key : Tile.Construction.Family.FamiliesSmall.q6dKeys[1] = family.gen (1 : Fin 2) := by
  funext ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

/-- Reindex each of the two installed keys by its semantic reader role.
This is a two-constructor unfolding, not a stock or codebook certificate. -/
theorem installed_reindex (i : Tile.Construction.Family.FamiliesSmall.q6dFamily.Index) :
    ∃ r : Fin 2, Tile.Construction.Family.FamiliesSmall.q6dFamily.gen i = family.gen r := by
  have hi := i.property
  change i.val ∈ Tile.Construction.Family.FamiliesSmall.q6dKeys.toFinset at hi
  simp only [List.mem_toFinset, Tile.Construction.Family.FamiliesSmall.q6dKeys, List.mem_cons,
    List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi
  · exact ⟨0, hi.trans even_key⟩
  · exact ⟨1, hi.trans odd_key⟩

/-- The installed base inherits its contract from the semantic reader family. -/
theorem installed_sound : Tile.Construction.Family.FamiliesSmall.q6dFamily.FaceLabelsIn allows := by
  intro i e l h
  obtain ⟨r, hr⟩ := installed_reindex i
  rw [hr] at h
  exact sound r e l h

end Tile.Construction.Prefix.Decrement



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
    ∀ en ∈ ents p b w, inOK p b en = true ∧ ∀ e, FaceF (ents p b w) en e :=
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
    (en : Ent) (hen : en ∈ ents p b (written s b)) :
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

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Lift.Lift1RouteJBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Route (point prior)

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

end Mirror

section Shear

variable (base : LR → String)

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

theorem sub_allE : (∀ x ∈ eT, x ∈ allE) ∧ (∀ x ∈ eLo true, x ∈ allE) ∧
    (∀ x ∈ eLo false, x ∈ allE) ∧ (∀ x ∈ eW, x ∈ allE) ∧ (∀ x ∈ eH, x ∈ allE) := by
  simp only [allE, List.mem_append, List.mem_singleton]
  exact ⟨fun x h => by simp [h], fun x h => by simp [h], fun x h => by simp [h],
    fun x h => by simp [h], fun x h => by simp [h]⟩

theorem find_allE {L : List EntR} (hnd : (L.map inLabR).Nodup) {en : EntR} (hen : en ∈ L) :
    L.find? (fun x => inLabR x == inLabR en) = some en := by
  induction L with
  | nil => simp at hen
  | cons x xs ih =>
    by_cases hx : inLabR x = inLabR en
    · rw [List.find?_cons_of_pos (by simp [hx])]
      by_contra hxe
      have hen' : en ∈ xs := by
        rcases List.mem_cons.mp hen with h | h
        · exact absurd (congrArg some h.symm) hxe
        · exact h
      exact (List.nodup_cons.mp hnd).1 (hx ▸ List.mem_map_of_mem hen')
    · rw [List.find?_cons_of_neg (by simp [hx])]
      have hen' : en ∈ xs := by
        rcases List.mem_cons.mp hen with h | h
        · exact absurd (congrArg inLabR h.symm) hx
        · exact h
      exact ih (List.nodup_cons.mp hnd).2 hen'

/-- **The receiving face of every route entry**: the tagged label it receives
has that tagged entry as its unique receiver, on its receiving face. -/
theorem recvR_in (p : Parity) (k : RouteKey) (en : EntR) (hen : en ∈ allE) :
    recvR (tagR p k (inLabR en)) = some (relabel (tagR p k) en.t) ∧
      dirR (tagR p k (inLabR en)) = en.ind := by
  simp only [tagR, recvR, dirR, searchR, find_allE nodup_all hen]
  exact ⟨rfl, rfl⟩

end RouteRef

end Tile.Construction.Passes.Lift.Lift1RouteJ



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

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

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

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Route

variable {L' : Type} [DecidableEq L']

end Route

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

theorem spellG_tag (p : Parity) (s : State) (b : Bool) (l : LL) :
    spellG (tag p s b l) = spellC p s b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

theorem relabel_relabel {α β γ : Type} (g : β → γ) (h : α → β) (t : PhysicalTile 3 α) :
    relabel g (relabel h t) = relabel (g ∘ h) t := by
  funext e
  simp [relabel, Option.map_map]

theorem spellG_comp_tag (p : Parity) (s : State) (b : Bool) :
    spellG ∘ tag p s b = spellC p s b := funext (spellG_tag p s b)

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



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

-- source: Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement

open Tile.ATAM Tile.Geometry

/-- Transport a frame-zero grammar through the source's physical rotation and
label suffix. The source grammar is stated on generator faces, independently
of stock and fibres. -/
theorem framed_sound (F : Tile.Construction.Family.Family String)
    (P : Direction 3 → String → Prop)
    (hF : F.FaceLabelsIn P) (j : Fin 4) :
    (Tile.Construction.Frames.Frozen.family j F).FaceLabelsIn
      (fun e l => ∃ s,
        P ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
            j.val)).symm e) s ∧
        l = Tile.Construction.Frames.Frozen.label j s) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (F.gen i) e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : F.gen i
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    exact ⟨s, hF i _ s hs, hl.symm⟩

/-- The installed landing pair inherits its grammar by reindexing the two
literal keys to the native odd and restored direct-even HEAD readers. -/
theorem q6dSource_sound : Tile.Construction.Family.FamiliesSmall.q6dFamily.FaceLabelsIn
    q6dSourceAllows := by
  exact Tile.Construction.Prefix.Decrement.installed_sound

/-- One proof covers the Q6D source and all of its physical frame images. -/
theorem q6d_sound (j : Fin 4) :
    (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.q6dFamily
      else Tile.Construction.Frames.FrozenFamilies.frame .q6d j).FaceLabelsIn (q6dAllows j) := by
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    have h0 := framed_sound Tile.Construction.Family.FamiliesSmall.q6dFamily
      q6dSourceAllows q6dSource_sound (0 : Fin 4)
    intro i e l h
    apply h0 i e l
    simpa [Tile.Construction.Frames.Frozen.family_gen_zero] using h
  · simp only [hj, if_false]
    change
        (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.Family.FamiliesSmall.q6dFamily).FaceLabelsIn (q6dAllows j)
    intro i e l h
    exact framed_sound Tile.Construction.Family.FamiliesSmall.q6dFamily q6dSourceAllows
        q6dSource_sound j i e l h

/-- Exact registry target: every installed Q6D frame has the semantic
even/odd HEAD landing labels on the rotated source faces. -/
theorem q6d_installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d j)).FaceLabelsIn
        (q6dAllows j) := by
  change (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.q6dFamily
    else Tile.Construction.Frames.FrozenFamilies.frame .q6d j).FaceLabelsIn (q6dAllows j)
  exact q6d_sound j

end Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement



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

theorem shallow_of_B {l : LR} (h : shallowB l = true) : Shallow l := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
  case shear =>
    rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
    all_goals first | trivial | exact absurd h (by simp [shallowB, notShearB])
  all_goals first | trivial | exact absurd h (by simp [shallowB])

/-- Every face label of the fixed local route blocks is shallow (fixed blocks, not a stock). -/
theorem allE_shallowB : (allE.all fun en =>
    (Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
      match en.t e with | some l => shallowB l | none => true)) = true := by
  decide +kernel

theorem allE_shallow (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR) (hen : en ∈ allE)
    (e : Direction 3) (l : LR) (hl : en.t e = some l) : Shallow l := by
  have h1 := List.all_eq_true.mp allE_shallowB en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs e)
  rw [hl] at h2
  exact shallow_of_B h2

theorem intercalate1 (s a : String) : String.intercalate s [a] = a := rfl

theorem intercalate2 (s a b : String) : String.intercalate s [a, b] = a ++ s ++ b := rfl

theorem intercalate3 (s a b c : String) :
    String.intercalate s [a, b, c] = a ++ s ++ b ++ s ++ c := rfl

theorem intercalate4 (s a b c d : String) :
    String.intercalate s [a, b, c, d] = a ++ s ++ b ++ s ++ c ++ s ++ d := rfl

end Tile.Construction.Passes.Lift.SpellFaithful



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

theorem dlyComponent_mem (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (dlyComponent j).stock ↔ ∃ u ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock,
      dlyRenderedTile j u = t := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp h
    exact ⟨_,Tile.Construction.Family.Family.gen_mem_stock
        Tile.Construction.Passes.Delay.Inventory.delayFamily i,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
    exact Tile.Construction.Family.Family.gen_mem_stock (dlyComponent j) i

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

-- source: Tile.Construction.Passes.Delay.SpellFaithful2
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

section Tdn

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (spellT GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

end Tdn

section Travel

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

end Travel

section Bterm

open Tile.Construction.Family.SelectKeyedRoute (Port spell launchSpell stem parityName keyName phaseName)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

@[simp] theorem toString_str (s : String) : toString s = s := rfl

end Bterm

section CdRet

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Family.FrameAction (dirPerm)

end CdRet

section LiftStation

open Tile.Construction.Passes.Lift.Lift1J (GLab LL spellG spellC spellW baseL tag tag' ents stockG ctxTiles t0Tile globSys isCur)

open Tile.Construction.Passes.Lift.Lft1Control (State step written stateName finalKey renderStateName StateName renderFinalKey)

theorem name_head (x : State) : ∃ rest,
    (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName x).toList =
      'L' :: 'F' :: 'T' :: '1' :: '.' :: rest := by
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  rcases stateName x with i | _ | k
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩

/-- **Every face label of the fixed local station blocks is in the alphabet** (eight fixed
station shapes, not a stock). -/
theorem ents_okL : ∀ (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (b w : Bool),
    ((ents p b w).all fun en =>
      (Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
        match en.t e with | some l => okL l | none => true)) = true := by
  intro p b w
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem tag_canon (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (s : State) (b : Bool) (l : LL)
    (hl : okL l = true) : CanonB (tag p s b l) = true := by
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    ⟨l, k⟩ | _ <;>
  simp_all [tag, tag', CanonB, okL, isCur, privBase]

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

theorem trv_keyName_head (k : Tile.Construction.Travel.TrvKey.Key) : ∃ rest,
    (Tile.Construction.Travel.TrvKey.keyName k).toList = 'T' :: 'R' :: 'V' :: rest := by
  cases k <;> exact ⟨_, by simp [Tile.Construction.Travel.TrvKey.keyName]; exact rfl⟩

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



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

end Tile.Construction.Passes.Delay.DepositOldBoundary



end

-- source: Tile.Construction.Probe.SpellFaithful3
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SpellFaithful3

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

theorem intercalate5 (s a b c d e : String) :
    String.intercalate s [a, b, c, d, e] = a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e := rfl

theorem intercalate6 (s a b c d e f : String) :
    String.intercalate s [a, b, c, d, e, f] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f := rfl

theorem intercalate7 (s a b c d e f g : String) :
    String.intercalate s [a, b, c, d, e, f, g] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f ++ s ++ g := rfl

section TdnStation

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN spellBase tag entsN stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

open Tile.Checker.TreeStock (ym zp)

end TdnStation

section PatchTdn

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG t0Tile globSys entsN tag)

open Tile.Construction.Passes.Tdn.RouteJ (spellT headE eT)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Checker.TreeStock (ym zp)

open Tile.Construction.Native.KeyParams (frameTile)

end PatchTdn

section PatchTrvRoute

open Tile.Construction.Travel.J (portSpell)

open Tile.Construction.Passes.Out.BtermLiftJ (luTile refSys tileOf_mem)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Family.SelectKeyedRoute (Port zm)

end PatchTrvRoute

section Transfer

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Transfer

end Tile.Construction.Probe.SpellFaithful3



end

-- source: Tile.Construction.Travel.TrvStationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabel_relabel relabelMove)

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

-- source: Tile.Construction.Passes.Lift.Lft1StationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State written step)

open Tile.Construction.Passes.Lift.Lft1Spelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (GLab spellG spellC baseL spellW tag ents dirG recv_in dirG_tag_nonpriv allShapes inFace_some spellG_comp_tag Ent LL relabel inLab isPriv dirF FaceF relabel_relabel relabelMove)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr)

/-- Every labelled face of an entry other than its receiving face is `(dirG γ).opposite`. -/
theorem face_out (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b (written s b)) (e : Direction 3) (γ : GLab)
    (h : relabel (tag p s b) en.t e = some γ) (he : e ≠ en.ind) :
    e = (dirG γ).opposite := by
  obtain ⟨-, hface⟩ := (allShapes p b (written s b)).ent en hen
  simp only [relabel] at h
  cases ht : en.t e with
  | none => rw [ht] at h; cases h
  | some l =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rcases hface e with hb | hind | ⟨l', hl', hcase⟩
    · rw [ht] at hb; cases hb
    · exact absurd hind he
    · rw [ht] at hl'
      have hll := Option.some.inj hl'
      subst hll
      rcases hcase with ⟨-, n, hn, he', hln⟩ | ⟨hp, he'⟩
      · rw [hln, (recv_in p s b (allShapes p b (written s b)) n hn).2]
        exact he'
      · rw [tag, dirG_tag_nonpriv _ _ _ _ _ hp]
        exact he'

theorem strTile_eq (p : Parity) (s : State) (b : Bool) (en : Ent) :
    strTile p s b en = relabel spellG (relabel (tag p s b) en.t) := by
  rw [relabel_relabel, spellG_comp_tag]
  rfl

theorem in_some (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b (written s b)) : (strTile p s b en en.ind).isSome = true := by
  have h := inFace_some ((allShapes p b (written s b)).ent en hen).1
  simp only [strTile, relabel, h, Option.map_some, Option.isSome_some]

theorem face_canon (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b (written s b)) (e : Direction 3) (γ : GLab)
    (h : relabel (tag p s b) en.t e = some γ) : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB
        γ = true := by
  simp only [relabel] at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.all_eq_true.mp (Tile.Construction.Passes.Delay.SpellFaithful2.ents_okL p b
      (written s b)) en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs e)
  rw [hl] at h2
  exact Tile.Construction.Passes.Delay.SpellFaithful2.tag_canon p s b l h2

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

theorem mem_station_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearedStationFamily.stock) :
    ∃ p s b en, en ∈ ents p b (written s b) ∧ t = strTile p s b en := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact stationTile_cases i

end Tile.Construction.Passes.Lift.Lft1StationOrient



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

theorem rst_endsBr (p : Parity) (k : Key) : EndsBr
    (Tile.Construction.Travel.TrvRoute.resetStart p k) := by
  unfold Tile.Construction.Travel.TrvRoute.resetStart
  apply endsBr_append
  exact endsBr_br

theorem notBr_append (a c : String) (hc : NotBr c) (hne : c.toList ≠ []) : NotBr (a ++ c) := by
  unfold NotBr at hc ⊢
  rw [String.toList_append, List.getLast?_append]
  cases h : c.toList.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
  | some x => rw [h] at hc; simpa using hc

theorem keyName_notBr (k : Key) : NotBr (keyName k) ∧ (keyName k).toList ≠ [] := by
  cases k <;> exact ⟨by unfold NotBr; decide, by decide⟩

theorem keyed_notBr (k : Key) (base : String) : NotBr
    (Tile.Construction.Travel.TrvRoute.keyed k base) := by
  unfold Tile.Construction.Travel.TrvRoute.keyed
  exact notBr_append _ _ (keyName_notBr k).1 (keyName_notBr k).2

theorem not_endsBr_notBr {L : String} (h1 : EndsBr L) (h2 : NotBr L) : False := h2 h1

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

theorem port_notBr (p : Parity) (k : Key) (π : Port) (hπ : π ≠ .launch) :
    NotBr (portSpell p k π) := by
  obtain ⟨base, hb⟩ := port_keyed p k π hπ
  rw [hb]
  exact keyed_notBr k base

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

-- source: Tile.Construction.Passes.Lift.Lft1RouteOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1RouteOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR EntR allE eT eLo eW eH annotateR tagR dirR recvR faces_all recvR_in inLabR spellR routeR txR TR LoR WR HR shearedRoute_eq luE)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

/-- Every labelled face of a route entry other than its receiving face is `(dirR γ).opposite`. -/
theorem face_outR (p : Parity) (k : RouteKey) (en : EntR) (hen : en ∈ allE) (e : Direction 3)
    (γ : GR) (h : relabel (tagR p k) en.t e = some γ) (he : e ≠ en.ind) :
    e = (dirR γ).opposite := by
  obtain ⟨-, hface⟩ := faces_all en hen
  simp only [relabel] at h
  cases ht : en.t e with
  | none => rw [ht] at h; cases h
  | some l =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rcases hface e with hb | hind | ⟨n, hn, he', hl⟩
    · rw [ht] at hb; cases hb
    · exact absurd hind he
    · rw [ht] at hl
      have hll := Option.some.inj hl
      subst hll
      rw [(recvR_in p k n hn).2]
      exact he'

/-- The translation of a move keeps its tile. -/
theorem txR_snd (d : ℤ) (m : Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR) : (txR d m).2 = m.2 :=
    rfl

theorem annotateR_tiles : ∀ (pr : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (L : List Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR),
    ∀ m ∈ L, ∃ en ∈ annotateR pr L, en.t = m.2
  | _, [], m, hm => by simp at hm
  | pr, a :: rest, m, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨en, hen, he⟩ := annotateR_tiles _ rest m hm
      exact ⟨en, List.mem_cons_of_mem _ hen, he⟩

/-- Every move of the local route is a block entry tile. -/
theorem routeR_tiles (n : ℕ) (m : Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR)
    (hm : m ∈ routeR n) :
    ∃ en ∈ allE, en.t = m.2 := by
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := Tile.Construction.Passes.Lift.Lift1RouteJ.sub_allE
  simp only [routeR, List.mem_append, List.mem_map, List.mem_flatMap] at hm
  rcases hm with (⟨m0, hm0, rfl⟩ | ⟨i, -, m0, hm0, rfl⟩) | hm
  · obtain ⟨en, hen, he⟩ := annotateR_tiles _ _ m0 hm0
    exact ⟨en, sT en hen, he⟩
  · rw [txR_snd]
    rcases hm0 with hm0 | hm0
    · cases hf : decide (i + 1 = n)
      · rw [hf] at hm0
        obtain ⟨en, hen, he⟩ := annotateR_tiles _ _ m0 hm0
        exact ⟨en, sLf en hen, he⟩
      · rw [hf] at hm0
        obtain ⟨en, hen, he⟩ := annotateR_tiles _ _ m0 hm0
        exact ⟨en, sLt en hen, he⟩
    · obtain ⟨en, hen, he⟩ := annotateR_tiles _ _ m0 hm0
      exact ⟨en, sW en hen, he⟩
  · obtain ⟨en, hen, he⟩ := annotateR_tiles _ _ m hm
    exact ⟨en, sH en hen, he⟩

theorem routeTile_cases (i : Tile.Construction.Passes.Lift.Lft1Shear.RouteIndex) :
    ∃ p k en, en ∈ allE ∧ Tile.Construction.Passes.Lift.Lft1Shear.shearedRouteFamily.gen i =
        rTile p k en := by
  obtain ⟨x, j⟩ := i
  have key : ∀ m ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearedRoutePiece x.1 x.2.1 x.2.2, ∃ en,
      en ∈ allE ∧ m.2 = rTile x.1 x.2.1 en := by
    intro m hm
    have h1 : Tile.Construction.Passes.Lift.Lft1Shear.shearedRoutePiece x.1 x.2.1 x.2.2 =
        (routeR (x.2.2.val + 1)).map (relabelMove (spellR x.1 x.2.1)) :=
      shearedRoute_eq x.1 x.2.1 (x.2.2.val + 1) (by omega)
    rw [h1] at hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    obtain ⟨en, hen, he⟩ := routeR_tiles _ m0 hm0
    exact ⟨en, hen, by simp only [relabelMove, rTile, he]⟩
  obtain ⟨en, hen, he⟩ := key _ (List.getElem_mem j.isLt)
  exact ⟨_, _, en, hen, he⟩

/-- **Every LIFT_1 route tile is a block entry tile.** -/
theorem mem_route_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearedRouteFamily.stock) :
    ∃ p k en, en ∈ allE ∧ t = rTile p k en := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact routeTile_cases i

end Tile.Construction.Passes.Lift.Lft1RouteOrient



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

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove relabel_relabel inLab)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece headPiece segsM sh)

open Tile.Construction.Travel.TrvStationOrient (strTile EndsBr endsBr_append rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir recvDir_functional NotBr)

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

-- source: Tile.Construction.Passes.Lift.Lft1LabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1LabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State)

open Tile.Construction.Passes.Lift.Lft1Spelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routeKeyName)

open Tile.Construction.Passes.Lift.Lift1J (GLab spellG spellC baseL spellW dirG LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR dirR spellR spellWR baseR)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br)

open Tile.Construction.Travel.TrvLabelDir (Char7 NotBr notBr_append not_endsBr_notBr)

theorem north_endsBr (g : NorthPort) : EndsBr (northPortSpell g) :=
  Tile.Construction.Passes.Lift.Lft1StationOrient.northPort_endsBr g

theorem shear_endsBr (x : String) (k : ℕ) : EndsBr
    (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x k) := by
  unfold Tile.Construction.Passes.Lift.Lft1Shear.shearLabel
  apply endsBr_append
  exact endsBr_br

theorem rst_endsBr (p : Parity) (k : RouteKey) : EndsBr
    (Tile.Construction.Passes.Lift.Lft1Route.resetStart p k) := by
  unfold Tile.Construction.Passes.Lift.Lft1Route.resetStart
  apply endsBr_append
  exact endsBr_br

/-- The four spelling classes of a canonical LIFT_1 station label. -/
theorem station_class (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ =
    true) :
    (∃ g, spellG γ = northPortSpell g) ∨
    (∃ p x g, spellG γ = guidePortSpell p x g) ∨
    (dirG γ = ym ∧ ∃ p x, spellG γ = resetStartSpell p x) ∨
    (∃ g k, spellG γ = Tile.Construction.Passes.Lift.Lft1Shear.shearLabel (northPortSpell g)
        k) := by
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
    | guide g => exact Or.inr (Or.inl ⟨p, x, g, rfl⟩)
    | reset => exact Or.inr (Or.inr (Or.inl ⟨rfl, p, x, rfl⟩))
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
        Tile.Construction.Passes.Lift.Lift1J.isCur])
  · cases l with
    | store e => exact Or.inl ⟨.store (transitionOf p s b) e, rfl⟩
    | northPath n => exact Or.inl ⟨.northPath (transitionOf p s b) n, rfl⟩
    | evenJog e => exact Or.inl ⟨.evenJog (transitionOf p s b) e, rfl⟩
    | evenDrop e => exact Or.inl ⟨.evenDrop (transitionOf p s b) e, rfl⟩
    | oddRepair n => exact Or.inl ⟨.oddRepair (transitionOf p s b) n, rfl⟩
    | returnPath n => exact Or.inl ⟨.returnPath (transitionOf p s b) n, rfl⟩
    | bridge k o => exact Or.inl ⟨.bridge (transitionOf p s b) k o, rfl⟩
    | shear l k =>
      refine Or.inr (Or.inr (Or.inr ?_))
      cases l with
      | store e => exact ⟨.store (transitionOf p s b) e, k, rfl⟩
      | northPath n => exact ⟨.northPath (transitionOf p s b) n, k, rfl⟩
      | evenJog e => exact ⟨.evenJog (transitionOf p s b) e, k, rfl⟩
      | evenDrop e => exact ⟨.evenDrop (transitionOf p s b) e, k, rfl⟩
      | oddRepair n => exact ⟨.oddRepair (transitionOf p s b) n, k, rfl⟩
      | returnPath n => exact ⟨.returnPath (transitionOf p s b) n, k, rfl⟩
      | bridge k' o => exact ⟨.bridge (transitionOf p s b) k' o, k, rfl⟩
      | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
          Tile.Construction.Passes.Delay.SpellFaithful2.privBase])
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
        Tile.Construction.Passes.Delay.SpellFaithful2.privBase])

theorem station_endsBr (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ =
    true) : EndsBr (spellG γ) := by
  rcases station_class γ hγ with ⟨g, hg⟩ | ⟨p, x, g, hg⟩ | ⟨-, p, x, hg⟩ | ⟨g, k, hg⟩ <;> rw [hg]
  · exact north_endsBr g
  · exact Tile.Construction.Passes.Lift.Lft1StationOrient.guidePort_endsBr p x g
  · exact Tile.Construction.Passes.Lift.Lft1StationOrient.reset_endsBr p x
  · exact shear_endsBr _ k

end Tile.Construction.Passes.Lift.Lft1LabelDir



end

-- source: Tile.Construction.Family.FOrientCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.FOrientCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe frame_eq)

theorem mono {R R' : String → Direction 3 → Prop} (h : ∀ L d, R L d → R' L d)
    {T : PhysicalTile 3 String} {i : Direction 3} (hT : OrientedBy R T i) : OrientedBy R' T i :=
  ⟨fun L hL => h _ _ (hT.1 L hL), fun e L hL he => h _ _ (hT.2 e L hL he)⟩

theorem trv_functional : Functional Tile.Construction.Travel.TrvLabelDir.RecvDir :=
  fun _ _ _ h h' => Tile.Construction.Travel.TrvLabelDir.recvDir_functional h h'

theorem trv_safe : Safe Tile.Construction.Travel.TrvLabelDir.RecvDir :=
  fun _ _ h => Tile.Construction.Travel.TrvComponentOrient.recvDir_fs h

theorem oriented_fs {R : String → Direction 3 → Prop} (hS : Safe R) {T : PhysicalTile 3 String}
    {i : Direction 3} (hT : OrientedBy R T i) (d : Direction 3) (a : String) (h : T d = some a) :
    FrameSafe a := by
  by_cases hd : d = i
  · subst hd; exact hS _ _ (hT.1 a h)
  · exact hS _ _ (hT.2 d a h hd)

end Tile.Construction.Family.FOrientCore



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

theorem HeadIn.of_stemIn {H : List String} {ℓ : String} (h : StemIn H ℓ) : HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact List.prefix_append _ _⟩

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Passes.Lift.Lft1ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State written)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routeKeyName)

open Tile.Construction.Passes.Lift.Lift1J (Ent ents relabel inLab tag recv_in allShapes inFace_some)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE tagR dirR recvR_in inLabR spellR)

open Tile.Construction.Passes.Lift.Lft1StationOrient (strTile strTile_eq face_out face_canon)

open Tile.Construction.Passes.Lift.Lft1RouteOrient (rTile face_outR)

open Tile.Construction.Passes.Lift.Lft1LabelDir (RecvL)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem keyed_fs (k : RouteKey) (base : String) : FrameSafe
    (Tile.Construction.Passes.Lift.Lft1Route.keyed k base) := by
  unfold Tile.Construction.Passes.Lift.Lft1Route.keyed
  cases k <;> exact fs_append _ _ (by decide) (by decide)

theorem last_append (a c : String) (ch : Char) (hc : c.toList.getLast? = some ch) :
    (a ++ c).toList.getLast? = some ch := by
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

/-- A string ending in a one-character string after a non-`F` character is frame-safe. -/
theorem fs_snoc (x y : String) (c d : Char) (hy : y.toList = [d])
    (hx : x.toList.getLast? = some c) (hc : c ≠ 'F') : FrameSafe (x ++ y) := by
  right
  rw [String.toList_append, hy, List.reverse_append]
  show (d :: x.toList.reverse)[1]? ≠ some 'F'
  have h0 : x.toList.reverse[0]? = some c := by
    rw [← hx, ← List.head?_reverse]
    generalize x.toList.reverse = r
    cases r <;> rfl
  rw [List.getElem?_cons_succ, h0]
  intro h
  exact hc (Option.some.inj h)

theorem launch_fs (p : Parity) (k : RouteKey) : FrameSafe
    (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  unfold Tile.Construction.Passes.Lift.Lft1Route.nextLaunch
  cases k
  · exact fs_snoc _ _ '~' 'D' (by decide) (last_append _ _ _ (by decide)) (by decide)
  · exact fs_snoc _ _ '~' 'T' (by decide) (last_append _ _ _ (by decide)) (by decide)

theorem route_fs (p : Parity) (k : RouteKey) (l : LR)
    (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    FrameSafe (spellR p k l) := by
  cases l with
  | resetStart => exact Or.inl (Tile.Construction.Passes.Lift.Lft1LabelDir.rst_endsBr p k)
  | launch => exact launch_fs p k
  | shear l' n => exact Or.inl (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_endsBr _ n)
  | missing => exact (hl : False).elim
  | _ => exact keyed_fs k _

theorem recvL_safe : Safe RecvL := by
  rintro L d (⟨γ, hγ, rfl, -⟩ | ⟨p, k, l, hl, rfl, -⟩)
  · exact Or.inl (Tile.Construction.Passes.Lift.Lft1LabelDir.station_endsBr γ hγ)
  · exact route_fs p k l hl

end Tile.Construction.Passes.Lift.Lft1ComponentOrient



end

-- source: Tile.Construction.Travel.TrvStationInverse
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationInverse

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvSpelling (northPortSpell guidePortSpell resetStartSpell)

open Tile.Construction.Travel.TrvKey (Key)

open Tile.Construction.Family.SelectKeyedRoute (Role Port)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG recvTile ShapeFacts portSpell)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab inFace_some inOK isPriv)

open Tile.Construction.Travel.TrvStationOrient (strTile rot)

open Tile.Construction.Travel.TrvComponentOrient (Oriented FrameSafe frame_eq roleTile tail0Tile inR inPort)

open Tile.Construction.Travel.TrvLabelDir (RecvDir recvDir_functional station_class station_endsBr port_notBr not_endsBr_notBr)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe oriented_fs trv_functional trv_safe)

/-- An oriented candidate that carries the label `label` on the query face `rot f d`
has `label` on its own input face `i`, in the query frame. -/
theorem input_from_query {R : String → Direction 3 → Prop}
    (functional : Functional R) (safe : Safe R)
    {t : PhysicalTile 3 String} {i : Direction 3}
    (oriented : OrientedBy R t i)
    (label : String) (d : Direction 3) (receiving : R label d)
    (f f' : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile f' t (rot f d) =
        some (Tile.Construction.Frames.Frozen.label f label)) :
    f' = f ∧ d = i ∧ t i = some label := by
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a, ha, labels⟩ := Option.map_eq_some_iff.mp face
  -- keep the two components named: a `rfl` pattern would eliminate `label`
  obtain ⟨hframe, hlabel⟩ := frame_eq
    (oriented_fs safe oriented _ a ha) (safe label d receiving) labels
  rw [hframe, hlabel] at ha
  have actual : t d = some label := by
    simpa only [rot, Equiv.symm_apply_apply] using ha
  by_cases same : d = i
  · exact ⟨hframe, same, same ▸ actual⟩
  · have output := oriented.2 d label actual same
    have impossible := functional label d d.opposite receiving output
    exact (Direction.opposite_ne_self d impossible.symm).elim

/-- No keyed-route role is entered at the `launch` port: `inPort` is a
tail, lower, west, arrive or head port. -/
theorem inPort_ne_launch (r : Role) : inPort r ≠ Port.launch := by
  cases r with
  | tailRest i => simp [inPort]
  | tailFork => simp [inPort]
  | lower ph i => by_cases h : i.val = 0 <;> simp [inPort, h]
  | west i => by_cases h : i.val = 0 <;> simp [inPort, h]
  | middleFork => simp [inPort]
  | head i => by_cases h : i.val = 0 <;> simp [inPort, h]

end Tile.Construction.Travel.TrvStationInverse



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

-- source: Tile.Construction.Passes.Lift.LftCopyGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Select.StoreSpelling (NoByte NoStartIn)

open Tile.Construction.Labels.ReplaceChunks (concat render Chunk)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR setFaceR shiftedR crossedGlueR bridgeTileR bridgeMovesR beforeBridgeR afterBridgeR shearGoR shearMovesR headPieceR WR HR TR LoR allE luE luTileR)

open Tile.Construction.Passes.Lift.PaintLiftRaw (cleanL cleanTile noLaunch launchZp TBr LoBr)

open Tile.Construction.Passes.Out.BtermLiftJ (mem_dirs)

end Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

theorem RouteFace_shallow {l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR} (h : RouteFace l) :
    Tile.Construction.Passes.Lift.SpellFaithful.Shallow l := by
  obtain ⟨en, hen, e, he⟩ := h
  exact Tile.Construction.Passes.Lift.SpellFaithful.allE_shallow en hen e l he

open Tile.Construction.Passes.Lift.Lift1J (Ent GLab LL ents relabel tag spellG2 dirG allShapes inFace_some inLab recv_in spellW)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

open Tile.Construction.Passes.Lift.Lft1Control (State written step)

open Tile.Construction.Passes.Lift.Lft1Spelling

attribute [local irreducible] Old

end Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem lift_station_oriented (p : Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (b : Bool) (en : Ent) (hen : en ∈ ents p b (Tile.Construction.Passes.Lift.Lft1Control.written s
        b)) :
    OrientedBy RecvLift (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s b en)
        en.ind := by
  constructor
  · intro L h
    rw [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_eq] at h
    obtain ⟨gamma,hgamma,rfl⟩ := Option.map_eq_some_iff.mp h
    have hin := inFace_some ((allShapes p b (Tile.Construction.Passes.Lift.Lft1Control.written s
        b)).ent en hen).1
    have he : gamma = tag p s b (inLab en) := by
      simp only [relabel,hin,Option.map_some,Option.some.injEq] at hgamma
      exact hgamma.symm
    subst gamma
    exact Or.inl ⟨_,⟨p,s,b,en,hen,en.ind,by simp only [relabel,hin,Option.map_some]⟩,
      rfl,(recv_in p s b (allShapes p b (Tile.Construction.Passes.Lift.Lft1Control.written s b)) en
          hen).2⟩
  · intro e L h he
    rw [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_eq] at h
    obtain ⟨gamma,hgamma,rfl⟩ := Option.map_eq_some_iff.mp h
    refine Or.inl ⟨gamma,⟨p,s,b,en,hen,e,hgamma⟩,rfl,?_⟩
    rw [Tile.Construction.Passes.Lift.Lft1StationOrient.face_out p s b en hen e gamma hgamma he,
      Direction.opposite_opposite]

theorem lift_route_oriented (p : Parity) (k :
    Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (en : EntR) (hen : en ∈ allE) :
    OrientedBy RecvLift (Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p k en) en.ind := by
  constructor
  · intro L h
    change (en.t en.ind).map (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k) = some L at h
    obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp h
    have hd := (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p k en hen).2
    have hil : Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en = l := by
      simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR,hl,Option.getD_some]
    rw [hil] at hd
    exact Or.inr ⟨p,k,l,⟨en,hen,en.ind,hl⟩,rfl,hd⟩
  · intro e L h he
    change (en.t e).map (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k) = some L at h
    obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp h
    have ho := Tile.Construction.Passes.Lift.Lft1RouteOrient.face_outR p k en hen e (p,k,l)
      (by simp only [Tile.Construction.Passes.Lift.Lift1J.relabel,hl,Option.map_some,
          Tile.Construction.Passes.Lift.Lift1RouteJ.tagR]) he
    refine Or.inr ⟨p,k,l,⟨en,hen,e,hl⟩,rfl,?_⟩
    rw [ho,Direction.opposite_opposite]

theorem lift1_source_oriented (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.Lft1Shear.lift1Family.stock) :
    ∃ d, OrientedBy RecvLift t d ∧ (t d).isSome = true := by
  rw [Tile.Construction.Passes.Lift.Lft1Shear.lift1Family,
      Tile.Construction.Family.Family.stock_union,Finset.mem_union] at ht
  rcases ht with hs | hr
  · obtain ⟨p,s,b,en,hen,rfl⟩ := Tile.Construction.Passes.Lift.Lft1StationOrient.mem_station_cases t
      hs
    exact ⟨en.ind,lift_station_oriented p s b en hen,
      Tile.Construction.Passes.Lift.Lft1StationOrient.in_some p s b en hen⟩
  · obtain ⟨p,k,en,hen,rfl⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.mem_route_cases t hr
    refine ⟨en.ind,lift_route_oriented p k en hen,?_⟩
    change ((en.t en.ind).map (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k)).isSome = true
    rw [Option.isSome_map]
    exact (Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all en hen).1

end Tile.Construction.Passes.Lift.LftCopyGrammar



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

-- source: Tile.Construction.Family.FReceivingCompat
section

set_option autoImplicit false

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.Core (Pass)

theorem lft_name_hasL (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s).toList := by
  obtain ⟨rest, h⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.name_head s
  rw [h]
  simp

theorem lft_north_hasL (g : Tile.Construction.Passes.Lift.Lft1Spelling.NorthPort) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell g).toList := by
  cases g <;>
    (dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell,
        Tile.Construction.Passes.Lift.Lft1Spelling.northBase,
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple,
          Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName]) <;>
    simp [String.toList_append, lft_name_hasL]

theorem lft_guide_hasL (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (g : Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell p s g).toList := by
  cases g <;> (dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell]) <;>
    simp [String.toList_append, lft_name_hasL]

theorem lft_shear_hasL (x : String) (n : Nat) (hx : 'L' ∈ x.toList) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x n).toList := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  simp [String.toList_append, hx]

theorem lft_station_marker (γ : Tile.Construction.Passes.Lift.Lift1J.GLab)
    (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ = true) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lift1J.spellG γ).toList ∨
      (Tile.Construction.Passes.Lift.Lift1J.dirG γ = ym ∧ ∃ p s,
        Tile.Construction.Passes.Lift.Lift1J.spellG γ =
            Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p s) := by
  rcases Tile.Construction.Passes.Lift.Lft1LabelDir.station_class γ hγ with
      ⟨g, hg⟩ | ⟨p, s, g, hg⟩ | ⟨hd, p, s, hg⟩ | ⟨g, n, hg⟩
  · left; rw [hg]; exact lft_north_hasL g
  · left; rw [hg]; exact lft_guide_hasL p s g
  · exact Or.inr ⟨hd, p, s, hg⟩
  · left; rw [hg]; exact lft_shear_hasL _ n (lft_north_hasL g)

theorem lft_key_hasL (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k).toList := by
  cases k <;> decide

theorem lft_keyed_hasL (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) (base : String) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.keyed k base).toList := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Route.keyed]
  simp [String.toList_append, lft_key_hasL]

theorem lft_base_hasL (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.NotShear l) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l).toList := by
  cases l with
  | resetStart =>
    change 'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.resetStart p k).toList
    dsimp only [Tile.Construction.Passes.Lift.Lft1Route.resetStart]
    simp [String.toList_append, lft_key_hasL]
  | launch =>
    change 'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k).toList
    dsimp only [Tile.Construction.Passes.Lift.Lft1Route.nextLaunch]
    simp [String.toList_append]
  | shear l n => exact (hl : False).elim
  | missing => exact (hl : False).elim
  | _ => exact lft_keyed_hasL k _

theorem lft_route_hasL (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l).toList := by
  cases l with
  | shear l n => exact lft_shear_hasL _ n (lft_base_hasL p k l hl)
  | missing => exact (hl : False).elim
  | _ => exact lft_base_hasL p k _ hl

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.Core (Pass)

theorem avoidsLV_append (s t : String) :
    AvoidsLV (s ++ t) ↔ AvoidsLV s ∧ AvoidsLV t := by
  simp only [AvoidsLV, String.toList_append, List.mem_append, not_or]
  constructor
  · rintro ⟨⟨hLs, hLt⟩, ⟨hVs, hVt⟩⟩
    exact ⟨⟨hLs, hVs⟩, ⟨hLt, hVt⟩⟩
  · rintro ⟨⟨hLs, hVs⟩, ⟨hLt, hVt⟩⟩
    exact ⟨⟨hLs, hLt⟩, ⟨hVs, hVt⟩⟩

theorem nat_avoidsLV (n : Nat) : AvoidsLV (toString n) := by
  constructor
  · intro h
    have hh := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'L' (by simpa using h)
    simp at hh
  · intro h
    have hh := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'V' (by simpa using h)
    simp at hh

theorem tdn_par_avoids (p : Bool) : AvoidsLV (Tile.Construction.Passes.Tdn.Core.parityName p) := by
  cases p <;> decide

theorem tdn_bit_avoids (b : Bool) : AvoidsLV (Tile.Construction.Passes.Tdn.Core.bitName b) := by
  cases b <;> decide

theorem tdn_pass_avoids (j : Pass) : AvoidsLV (Tile.Construction.Passes.Tdn.Core.passName j) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.passName]
  simp only [avoidsLV_append, nat_avoidsLV, and_true]
  decide

theorem tdn_state_avoids (j : Pass) (p : Bool) :
    AvoidsLV (Tile.Construction.Passes.Tdn.Core.stateName j p) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.stateName]
  simp only [avoidsLV_append, tdn_par_avoids, tdn_pass_avoids, true_and, and_true]
  decide

theorem tdn_key_avoids (j : Pass) : AvoidsLV (Tile.Construction.Passes.Tdn.Core.keyName j) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.keyName]
  split
  · simp only [avoidsLV_append, nat_avoidsLV, and_true]
    decide
  · decide

theorem store_edge_avoids (e : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    AvoidsLV (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e) := by
  cases e <;> decide

theorem inout_avoids (b : Bool) :
    AvoidsLV (if b then "out" else "in") := by
  cases b <;> decide

theorem first_middle_avoids (b : Bool) :
    AvoidsLV (if b then "first" else "middle") := by
  cases b <;> decide

theorem tdn_lo_avoids (j : Pass) (p : Bool) (n : Nat) :
    AvoidsLV (Tile.Construction.Passes.Tdn.Core.lo j p n) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase]
  simp only [avoidsLV_append, tdn_par_avoids, tdn_state_avoids, nat_avoidsLV,
    true_and, and_true]
  decide

theorem tdn_q6_avoids (p : Bool) : AvoidsLV (Tile.Construction.Passes.Tdn.Core.q6serLaunch p) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.q6serLaunch,
      Tile.Construction.Passes.Tdn.Core.northBase]
  simp only [avoidsLV_append, tdn_par_avoids, true_and, and_true]
  decide

theorem tdn_next_avoids (j : Pass) (p : Bool) :
    AvoidsLV (Tile.Construction.Passes.Tdn.Core.nextLaunch j p) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.nextLaunch]
  split
  · exact tdn_lo_avoids _ _ _
  · exact tdn_q6_avoids _

theorem tdn_base_avoids (j : Pass) (p b : Bool) (l : LL) :
    AvoidsLV (Tile.Construction.Passes.Tdn.StructJ.spellBase j p b l) := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      (_ | _ | _) | _ | _ | _ <;>
    (dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellBase,
        Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
      Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
          Tile.Construction.Passes.Tdn.Core.guideFork,
      Tile.Construction.Passes.Tdn.Core.resetStart, Tile.Construction.Passes.Tdn.Station.localLab,
      Tile.Construction.Passes.Tdn.Station.transitionLab,
          Tile.Construction.Passes.Tdn.Station.transitionFields,
      Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
      Tile.Construction.Passes.Tdn.Station.baseLab,
          Tile.Construction.Passes.Tdn.Station.rawLab]) <;>
    (try simp only [List.cons_append, List.nil_append,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      Tile.Construction.Probe.SpellFaithful3.intercalate5,
          Tile.Construction.Probe.SpellFaithful3.intercalate6,
      Tile.Construction.Probe.SpellFaithful3.intercalate7, avoidsLV_append,
      tdn_par_avoids, tdn_state_avoids, tdn_pass_avoids, tdn_key_avoids,
      tdn_bit_avoids, nat_avoidsLV, store_edge_avoids, inout_avoids,
      true_and, and_true]) <;>
    decide

theorem tdn_spellN_avoids (j : Pass) (p b : Bool) (l : LL) :
    AvoidsLV (Tile.Construction.Passes.Tdn.StructJ.spellN j p b l) := by
  induction l with
  | shear l n ih =>
    dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellN,
        Tile.Construction.Passes.Tdn.Core.shearSpelling]
    simp only [avoidsLV_append, ih, nat_avoidsLV, true_and, and_true]
    decide
  | missing => change AvoidsLV "<missing-crossing>"; decide
  | _ => exact tdn_base_avoids j p b _

theorem tdn_spellT_avoids (j : Pass) (p : Bool) (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR) :
    AvoidsLV (Tile.Construction.Passes.Tdn.RouteJ.spellT j p l) := by
  induction l with
  | shear l n ih =>
    dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
        Tile.Construction.Passes.Tdn.Core.shearSpelling]
    simp only [avoidsLV_append, ih, nat_avoidsLV, true_and, and_true]
    decide
  | launch => exact tdn_next_avoids j p
  | missing => change AvoidsLV "<missing-crossing>"; decide
  | _ =>
    dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
        Tile.Construction.Passes.Tdn.Core.resetStart,
      Tile.Construction.Passes.Tdn.Route.tailEdge, Tile.Construction.Passes.Tdn.Route.tailFork,
      Tile.Construction.Passes.Tdn.Route.lowerStart, Tile.Construction.Passes.Tdn.Route.lowerEdge,
      Tile.Construction.Passes.Tdn.Route.westIn, Tile.Construction.Passes.Tdn.Route.westEdge,
      Tile.Construction.Passes.Tdn.Route.westArrive, Tile.Construction.Passes.Tdn.Route.upperStart,
      Tile.Construction.Passes.Tdn.Route.headEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
      Tile.Construction.Passes.Tdn.Route.keyed]
    try simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      avoidsLV_append, tdn_par_avoids, tdn_key_avoids, nat_avoidsLV,
      first_middle_avoids, true_and, and_true]
    decide

theorem recvTdn_avoids {L : String} {d : Direction 3}
    (h : Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn L d) : AvoidsLV L := by
  rcases h with ⟨γ, hγ, rfl, hd⟩ | ⟨j, p, en, hen, rfl, hd⟩
  · cases γ <;> exact tdn_spellN_avoids _ _ _ _
  · exact tdn_spellT_avoids _ _ _

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvLabelDir (Char7)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

theorem trv_nat_noL (n : Nat) : 'L' ∉ (toString n).toList := by
  intro h
  have hd := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'L' (by simpa using h)
  simp at hd

theorem trv_parity_noL (p : Tile.Construction.Passes.Delay.Control.Parity) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.paritySpell p).toList := by
  cases p <;> decide

theorem trv_key_noL (k : Tile.Construction.Travel.TrvKey.Key) :
    'L' ∉ (Tile.Construction.Travel.TrvKey.keyName k).toList := by
  cases k <;> decide

theorem noL_not_mem {s : String} (h : NoL s) : 'L' ∉ s.toList := h

theorem noL_append {s t : String} (hs : NoL s) (ht : NoL t) : NoL (s ++ t) := by
  simpa only [NoL, String.toList_append, List.mem_append, not_or] using And.intro hs ht

theorem noL_ite (P : Prop) [Decidable P] {s t : String} (hs : NoL s) (ht : NoL t) :
    NoL (if P then s else t) := by split <;> assumption

theorem noL_parity (p : Tile.Construction.Passes.Delay.Control.Parity) :
    NoL (Tile.Construction.Travel.TrvSpelling.paritySpell p) := trv_parity_noL p

theorem noL_nat (n : Nat) : NoL (toString n) := trv_nat_noL n

theorem noL_key (k : Tile.Construction.Travel.TrvKey.Key) :
    NoL (Tile.Construction.Travel.TrvKey.keyName k) := trv_key_noL k

attribute [local irreducible] NoL

theorem trv_port_noL (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) (pi : Tile.Construction.Family.SelectKeyedRoute.Port)
    (hp : pi ≠ .launch) : 'L' ∉ (Tile.Construction.Travel.J.portSpell p k pi).toList := by
  apply noL_not_mem
  cases pi <;> (try cases ‹Tile.Construction.Family.SelectKeyedRoute.Phase›) <;>
    (try exact (hp rfl).elim) <;>
    dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
      Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.tailEdge,
          Tile.Construction.Travel.TrvRoute.tailFork,
      Tile.Construction.Travel.TrvRoute.lowerStart, Tile.Construction.Travel.TrvRoute.lowerEdge,
      Tile.Construction.Travel.TrvRoute.westIn, Tile.Construction.Travel.TrvRoute.westEdge,
      Tile.Construction.Travel.TrvRoute.westArrive, Tile.Construction.Travel.TrvRoute.upperStart,
      Tile.Construction.Travel.TrvRoute.headEdge, Tile.Construction.Travel.TrvRoute.routeLabel,
          Tile.Construction.Travel.TrvRoute.keyed]
  all_goals
    try simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
            first
                | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_scoped _ _
                | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_tuple _
                | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
                      first
                          | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
                          | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
                          | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))))

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvLabelDir (Char7 port_keyed)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_brbr)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

theorem trv_key_hasV (k : Tile.Construction.Travel.TrvKey.Key) :
    'V' ∈ (Tile.Construction.Travel.TrvKey.keyName k).toList := by
  obtain ⟨r, hr⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.trv_keyName_head k
  rw [hr]
  simp

theorem trv_keyed_hasV (k : Tile.Construction.Travel.TrvKey.Key) (base : String) :
    'V' ∈ (Tile.Construction.Travel.TrvRoute.keyed k base).toList := by
  dsimp only [Tile.Construction.Travel.TrvRoute.keyed]
  simp only [String.toList_append, List.mem_append, trv_key_hasV, or_true]

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy)

theorem safe : Safe Recv := by
  rintro L d (ht | hl | hn)
  · exact Tile.Construction.Family.FOrientCore.trv_safe L d ht
  · exact Tile.Construction.Passes.Lift.Lft1ComponentOrient.recvL_safe L d hl
  · exact Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe L d hn

theorem tdn_mono {T : PhysicalTile 3 String} {i : Direction 3}
    (h : OrientedBy Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn T i) :
    OrientedBy Recv T i :=
  Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inr (Or.inr h)) h

end Tile.Construction.Family.FReceivingCompat



end

-- source: Tile.Construction.Passes.Tdm.ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG dirG)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Passes.Delay.SpellFaithful2 (tagsT codeT)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN Shp)

open Tile.Construction.Passes.Tdm.StationRef (spellM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP RecvM)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Passes.Tdn.RouteOrient (inLab_shallow)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem final_launch (j : Pass) (μ : Mode) (p : Bool) (hj : ¬ j.val < 2) :
    spellTM j μ p .launch = delayBase p ++ modeStr μ := by
  change Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p = _
  dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch]
  rw [dif_neg hj]
  cases μ <;>
    simp [Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Tdm.RouteFamily.delayMode,
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell, modeStr, delayBase,
          String.append_assoc]

theorem mode_suffix_fs (μ : Mode) (base : String) : FrameSafe (base ++ modeStr μ) :=
  fs_append _ _ (by cases μ <;> decide) (by cases μ <;> decide)

theorem modeSpell_fs (μ : Mode) (base : String) :
    FrameSafe (Tile.Construction.Passes.Tdm.Core.modeSpell μ base) := mode_suffix_fs μ base

theorem spellM_fs (jm : Pass) (μ : Mode) (p b : Bool) (l : LL) (hl : l ≠ .missing) :
    FrameSafe (spellM jm μ p b l) := by
  cases l with
  | missing => exact absurd rfl hl
  | shear l k =>
      left
      dsimp only [spellM, Tile.Construction.Family.F0Tdm.shearSpelling]
      apply endsBr_append
      exact endsBr_br
  | guide g => cases g <;> exact modeSpell_fs μ _
  | _ => exact modeSpell_fs μ _

theorem spellGM_fs (jm : Pass) (μ : Mode) (γ : GLab) (hγ : CanonN γ = true) :
    FrameSafe (spellGM jm μ γ) := by
  rcases γ with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · by_cases hm : l = .missing
    · subst l
      exact absurd hγ (Bool.eq_false_iff.mp rfl)
    · exact spellM_fs jm μ p false l hm
  · by_cases hm : l = .missing
    · subst l
      exact absurd hγ (Bool.eq_false_iff.mp rfl)
    · exact spellM_fs jm μ p b l hm

theorem route_fs (jr : Pass) (ν : Mode) (p : Bool) (l : LR) (hl : Shallow l) :
    FrameSafe (spellTM jr ν p l) := by
  cases l with
  | missing => exact (hl : False).elim
  | shear a k =>
      left
      dsimp only [spellTM, Tile.Construction.Family.F0Tdm.shearSpelling]
      apply endsBr_append
      exact endsBr_br
  | launch =>
      by_cases hj : jr.val < 2
      · change FrameSafe (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch jr ν p)
        dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch]
        rw [dif_pos hj]
        exact modeSpell_fs ν _
      · rw [final_launch jr ν p hj]
        exact mode_suffix_fs ν _
  | _ => exact modeSpell_fs ν _

theorem recvTdm_safe : Safe RecvTdm := by
  rintro L d (⟨jm, μ, γ, hγ, rfl, -⟩ | ⟨jr, ν, p, en, hen, rfl, -⟩)
  · exact spellGM_fs jm μ γ hγ
  · exact route_fs jr ν p _ (inLab_shallow en hen)

end Tile.Construction.Passes.Tdm.ComponentOrient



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

open Tile.Construction.Passes.Tdm.ComponentOrient (RecvTdm recvTdm_functional recvTdm_safe)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn recvTdn_safe)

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

theorem trv_par_avoids (p : Tile.Construction.Passes.Delay.Control.Parity) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.paritySpell p) := by
  cases p <;> simp [Tile.Construction.Travel.TrvSpelling.paritySpell, Avoid]

theorem trv_port_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) (pi : Tile.Construction.Family.SelectKeyedRoute.Port)
    (hp : pi ≠ .launch) : Avoid '~' (Tile.Construction.Travel.J.portSpell p k pi) := by
  cases pi <;> (try cases ‹Tile.Construction.Family.SelectKeyedRoute.Phase›) <;>
    (try exact (hp rfl).elim) <;>
    dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
      Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.tailEdge,
          Tile.Construction.Travel.TrvRoute.tailFork,
      Tile.Construction.Travel.TrvRoute.lowerStart, Tile.Construction.Travel.TrvRoute.lowerEdge,
      Tile.Construction.Travel.TrvRoute.westIn, Tile.Construction.Travel.TrvRoute.westEdge,
      Tile.Construction.Travel.TrvRoute.westArrive, Tile.Construction.Travel.TrvRoute.upperStart,
      Tile.Construction.Travel.TrvRoute.headEdge, Tile.Construction.Travel.TrvRoute.routeLabel,
          Tile.Construction.Travel.TrvRoute.keyed]
  all_goals
    try simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4]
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

namespace LftClean

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

variable (c : Char) (hc : c = 'M' ∨ c = 'Y')

include hc

end LftClean

attribute [local irreducible] HasM

end Tile.Construction.Passes.Tdm.CrossOrient



end

-- source: Tile.Construction.Passes.Lift.LftTravelReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftTravelReceiver

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym yp xm xp zm zp)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvKey (Key)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG ShapeFacts)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inFace_some inOK inLab)

open Tile.Construction.Travel.TrvStationOrient (strTile rot)

open Tile.Construction.Travel.TrvComponentOrient (Oriented FrameSafe frame_eq recvDir_fs fs_append)

open Tile.Construction.Travel.TrvLabelDir (RecvDir station_class)

open Tile.Construction.Family.FReceivingCompat (lft_station_marker lft_route_hasL)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft RecvLift RecvCopy lftFamily_oriented recvLft_safe StationFace RouteFace)

open Tile.Construction.Family.FOrientCore (OrientedBy oriented_fs Functional Safe)

open Tile.Construction.Passes.Lift.CopyFamily (lftFamily copyFamily nextLaunch setLastLaunch orderedPass shearedPass copySpell copyTile copyStationPiece modeSpell sourceBits WordIndex Pass Mode)

open Tile.Construction.Passes.Lift.Lft1Shear (lift1Family setFace)

open Tile.Construction.Passes.Lift.Lft1Route (routePieceN)

theorem FaceGood.mono {Orig Orig' : PhysicalTile 3 String → Prop}
    (h : ∀ T, Orig T → Orig' T) {T} (hT : FaceGood Orig T) : FaceGood Orig' T := by
  intro e l hl
  rcases hT e l hl with hs | ⟨T₀, hO, hface⟩
  · exact Or.inl hs
  · exact Or.inr ⟨T₀, h T₀ hO, hface⟩

/-- Frames are not involved here; the tile component survives `shifted`. -/
theorem shifted_tile (m : Position 3 × PhysicalTile 3 String) :
    (Tile.Construction.Passes.Lift.Lft1Shear.shifted m).2 = m.2 := rfl

theorem FaceGood.of_orig {Orig : PhysicalTile 3 String → Prop} {T : PhysicalTile 3 String}
    (h : Orig T) : FaceGood Orig T :=
  fun e l hl => Or.inr ⟨T, h, hl⟩

/-- `beforeBridge` overwrites exactly one face with `shearLabel crossed 0`, keeps the rest. -/
theorem beforeBridge_faceGood {Orig} {a : Position 3 × PhysicalTile 3 String}
    (ha : FaceGood Orig a.2) (crossed : String) (up : Bool) :
    FaceGood Orig (Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge a crossed up).2 := by
  intro e l hl
  by_cases he : e = if up then yp else ym
  · -- overwritten face
    have ht : (Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge a crossed up).2 e
        = some (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel crossed 0) := by
      simp only [Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge, setFace, he, if_true]
    rw [ht] at hl
    exact Or.inl ⟨crossed, 0, (Option.some.inj hl).symm⟩
  · -- retained face
    have ht : (Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge a crossed up).2 e = a.2 e := by
      simp only [Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge, setFace, he, if_false]
    rw [ht] at hl
    exact ha e l hl

/-- `afterBridge` clears one face and overwrites another with `shearLabel crossed 7`. -/
theorem afterBridge_faceGood {Orig} {b : Position 3 × PhysicalTile 3 String}
    (hb : FaceGood Orig b.2) (crossed : String) (up : Bool) :
    FaceGood Orig (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge b crossed up).2 := by
  intro e l hl
  by_cases hcl : e = if up then ym else yp
  · -- cleared face: `none = some l`
    have ht : (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge b crossed up).2 e = none := by
      have hcross : (if up then ym else yp) ≠ (if up then zm else zp) := by
        cases up <;> decide
      simp only [Tile.Construction.Passes.Lift.Lft1Shear.afterBridge, setFace, hcl, hcross,
          if_false, if_true]
    rw [ht] at hl
    exact absurd hl (by simp)
  · by_cases hov : e = if up then zm else zp
    · -- overwritten face
      have ht : (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge b crossed up).2 e
          = some (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel crossed 7) := by
        simp only [Tile.Construction.Passes.Lift.Lft1Shear.afterBridge, setFace, hcl, hov, if_false,
            if_true]
      rw [ht] at hl
      exact Or.inl ⟨crossed, 7, (Option.some.inj hl).symm⟩
    · -- retained face
      have ht : (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge b crossed up).2 e = b.2 e := by
        simp only [Tile.Construction.Passes.Lift.Lft1Shear.afterBridge, setFace, hcl, hov, if_false]
      rw [ht] at hl
      exact hb e l hl

/-- Every face of a `bridgeTile` carries a `shearLabel`; the witness index is `k.val` on the
incoming face and `k.val+1` on the outgoing one. -/
theorem bridgeTile_faceGood (crossed : String) (up : Bool) (k : Fin 7) :
    FaceGood (fun _ => False) (Tile.Construction.Passes.Lift.Lft1Shear.bridgeTile crossed up
        k) := by
  intro e l hl
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.bridgeTile] at hl
  split_ifs at hl
  all_goals
    first
      | exact Or.inl ⟨crossed, k.val, (Option.some.inj hl).symm⟩
      | exact Or.inl ⟨crossed, k.val + 1, (Option.some.inj hl).symm⟩
      | exact absurd hl (by simp)

theorem bridgeMoves_faceGood {Orig} (crossed : String) (up : Bool)
    (a b : Position 3 × PhysicalTile 3 String) :
    ∀ m ∈ Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves a b crossed up,
        FaceGood Orig m.2 := by
  intro m hm
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves, List.mem_map] at hm
  obtain ⟨k, -, rfl⟩ := hm
  exact (bridgeTile_faceGood crossed up k).mono (fun _ h => h.elim)

/-- **The shear invariant, with both induction hypotheses (Hprev) and (Hrem).** -/
theorem shearGo_faceGood (Orig : PhysicalTile 3 String → Prop) :
    ∀ (xs : List (Position 3 × PhysicalTile 3 String)), (∀ m ∈ xs, Orig m.2) →
      ∀ (oldPrev shiftedPrev : Position 3 × PhysicalTile 3 String),
        FaceGood Orig shiftedPrev.2 →
        ∀ m ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearGo oldPrev shiftedPrev xs,
            FaceGood Orig m.2
  | [], _, _, _, hprev, m, hm => by
    rw [Tile.Construction.Passes.Lift.Lft1Shear.shearGo, List.mem_singleton] at hm
    subst hm
    exact hprev
  | cur :: rest, hrem, oldPrev, shiftedPrev, hprev, m, hm => by
    have hcur : Orig cur.2 := hrem cur List.mem_cons_self
    have hrest : ∀ x ∈ rest, Orig x.2 := fun x hx => hrem x (List.mem_cons_of_mem cur hx)
    rw [Tile.Construction.Passes.Lift.Lft1Shear.shearGo] at hm
    split_ifs at hm with hup hdown
    · -- crossing up: beforeBridge :: bridgeMoves ++ shearGo cur (afterBridge …) rest
      simp only [List.mem_cons, List.mem_append] at hm
      rcases hm with (rfl | hm) | hm
      · exact beforeBridge_faceGood hprev _ true
      · exact bridgeMoves_faceGood _ true _ _ m hm
      · refine shearGo_faceGood Orig rest hrest cur
          (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge
              (Tile.Construction.Passes.Lift.Lft1Shear.shifted cur)
            (Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue oldPrev true) true) ?_ m hm
        exact afterBridge_faceGood (FaceGood.of_orig hcur) _ true
    · -- crossing down
      simp only [List.mem_cons, List.mem_append] at hm
      rcases hm with (rfl | hm) | hm
      · exact beforeBridge_faceGood hprev _ false
      · exact bridgeMoves_faceGood _ false _ _ m hm
      · refine shearGo_faceGood Orig rest hrest cur
          (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge
              (Tile.Construction.Passes.Lift.Lft1Shear.shifted cur)
            (Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue oldPrev false) false) ?_ m hm
        exact afterBridge_faceGood (FaceGood.of_orig hcur) _ false
    · -- no crossing
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact hprev
      · refine shearGo_faceGood Orig rest hrest cur (Tile.Construction.Passes.Lift.Lft1Shear.shifted
          cur) ?_ m hm
        rw [shifted_tile]
        exact FaceGood.of_orig hcur

/-- Instantiation at the whole pass: every occupied face of a `shearMoves` output is a
`shearLabel` or the same-face label of an original input tile. -/
theorem shearMoves_faceGood (xs : List (Position 3 × PhysicalTile 3 String)) :
    ∀ m ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearMoves xs,
      FaceGood (fun T => ∃ x ∈ xs, x.2 = T) m.2 := by
  intro m hm
  cases xs with
  | nil => simp [Tile.Construction.Passes.Lift.Lft1Shear.shearMoves] at hm
  | cons first rest =>
    refine shearGo_faceGood (fun T => ∃ x ∈ first :: rest, x.2 = T) rest ?_
      first (Tile.Construction.Passes.Lift.Lft1Shear.shifted first)
              (FaceGood.of_orig ⟨first, List.mem_cons_self, rfl⟩) m ?_
    · intro x hx
      exact ⟨x, List.mem_cons_of_mem first hx, rfl⟩
    · simpa only [Tile.Construction.Passes.Lift.Lft1Shear.shearMoves] using hm

theorem copySpell_has_tilde (j : Pass) (mu : Mode) (l : String) :
    '~' ∈ (copySpell j mu l).toList := by
  simp [copySpell, modeSpell]

theorem copyTile_paint {j : Pass} {mu : Mode} {t : PhysicalTile 3 String}
    {d : Direction 3} {l : String} (h : copyTile j mu t d = some l) :
    '~' ∈ l.toList := by
  obtain ⟨l₀, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact copySpell_has_tilde j mu l₀

theorem setLastLaunch_mem : ∀ (xs : List (Position 3 × PhysicalTile 3 String))
    (launch : String) (q : Position 3) (T : PhysicalTile 3 String),
    (q, T) ∈ setLastLaunch xs launch →
      (∃ (q₀ : Position 3) (T₀ : PhysicalTile 3 String), (q₀, T₀) ∈ xs ∧
        ∀ e l, T e = some l → T₀ e = some l) ∨
      (∃ (q₀ : Position 3) (T₀ : PhysicalTile 3 String), (q₀, T₀) ∈ xs ∧
        T = setFace T₀ zp (some launch))
  | [], _, _, _, hm => by simp [setLastLaunch] at hm
  | [m], launch, q, T, hm => by
      simp only [setLastLaunch, List.mem_singleton, Prod.mk.injEq] at hm
      exact Or.inr ⟨m.1, m.2, List.mem_singleton.mpr rfl, hm.2⟩
  | m :: n :: rest, launch, q, T, hm => by
      simp only [setLastLaunch, List.mem_cons] at hm
      rcases hm with heq | hm
      · rw [Prod.mk.injEq] at heq
        obtain ⟨-, rfl⟩ := heq
        exact Or.inl ⟨m.1, m.2, List.mem_cons_self, fun e l hl => hl⟩
      · rcases setLastLaunch_mem (n :: rest) launch q T hm with
          ⟨q₀, T₀, hmem, hface⟩ | ⟨q₀, T₀, hmem, rfl⟩
        · exact Or.inl ⟨q₀, T₀, List.mem_cons_of_mem m hmem, hface⟩
        · exact Or.inr ⟨q₀, T₀, List.mem_cons_of_mem m hmem, rfl⟩

/-- The pre-shear pass: every label is painted, except the final `zp` launch. -/
theorem orderedPass_labels (p : Parity) (j : Pass) (mu : Mode) (bits : List Bool)
    (q : Position 3) (T : PhysicalTile 3 String) (hmem : (q, T) ∈ orderedPass p j mu bits)
    (e : Direction 3) (l : String) (hface : T e = some l) :
    '~' ∈ l.toList ∨ (e = zp ∧ l = nextLaunch p j mu) := by
  simp only [orderedPass, List.mem_append] at hmem
  rcases hmem with hst | hrt
  · -- station cells: every tile is a `copyTile`
    simp only [List.mem_flatMap] at hst
    obtain ⟨⟨b, i⟩, -, hst'⟩ := hst
    -- unwrap the `stations` map, then the `copyStationPiece` map
    simp only [List.mem_map] at hst'
    obtain ⟨⟨q₁, T₁⟩, hpiece, hEq⟩ := hst'
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨-, rfl⟩ := hEq
    simp only [copyStationPiece, List.mem_map] at hpiece
    obtain ⟨⟨q₂, T₂⟩, -, hT₂⟩ := hpiece
    simp only [Prod.mk.injEq] at hT₂
    obtain ⟨-, rfl⟩ := hT₂
    exact Or.inl (copyTile_paint hface)
  · -- keyed-route cells, possibly with the final launch overwrite
    have hrt' : (q, T) ∈ setLastLaunch ((routePieceN p .D bits.length).map
        fun m => (m.1, copyTile j mu m.2)) (nextLaunch p j mu) := by
      simpa only [orderedPass] using hrt
    rcases setLastLaunch_mem _ _ q T hrt' with ⟨q₀, T₀, hmem₀, hkeep⟩ | ⟨q₀, T₀, hmem₀, rfl⟩
    · -- a non-final route tile: still a `copyTile`
      simp only [List.mem_map] at hmem₀
      obtain ⟨⟨q₁, T₁⟩, -, hT₁⟩ := hmem₀
      simp only [Prod.mk.injEq] at hT₁
      obtain ⟨-, hT₁'⟩ := hT₁
      have hface0 := hkeep e l hface
      rw [← hT₁'] at hface0
      exact Or.inl (copyTile_paint hface0)
    · -- the final tile with the `zp` launch
      by_cases hz : e = zp
      · exact Or.inr ⟨hz, by
          rw [hz] at hface
          simp only [setFace, if_true, Option.some.injEq] at hface
          exact hface.symm⟩
      · -- first recover that the overwritten tile `T₀` is a `copyTile` of the route map
        simp only [List.mem_map] at hmem₀
        obtain ⟨⟨q₁, T₁⟩, -, hT₁⟩ := hmem₀
        simp only [Prod.mk.injEq] at hT₁
        obtain ⟨-, rfl⟩ := hT₁
        exact Or.inl (copyTile_paint (by simpa only [setFace, hz, if_false] using hface))

end Tile.Construction.Passes.Lift.LftTravelReceiver



end

-- source: Tile.Construction.Passes.Tdm.StationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

namespace StationNamespace

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems drp_grammar)

open Tile.Construction.Passes.Tdm.StationHeadGrammar (SepL StemInL)

namespace Z10B

end Z10B

end StationNamespace

namespace NativeReceiver

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab inFace_some)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP)

open Tile.Construction.Passes.Tdm.StationRef (strTileM)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

open Tile.Construction.Passes.Tdm.SpellInj (castP)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL luE)

open Tile.Construction.Probe.SpellFaithful3 (tagsN codeG Shp)

open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT)

theorem plain_component_stock (F : Tile.Construction.Family.Family String) (j : Fin 4) :
    (((F.lift (Tile.Construction.Family.FrameAction.tag0 String)).frame
        (Tile.Construction.Family.FrameAction.standard String) j).lift
      Tile.Construction.Family.F0TaggedCore.render).stock =
          F.stock.image (Tile.Construction.Frames.Frozen.tile j) := by
  rw [Tile.Construction.Family.Family.stock_lift,Tile.Construction.Family.Family.stock_frame,
      Tile.Construction.Family.Family.stock_lift,Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro t _
  exact Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile j t

end NativeReceiver

namespace SourceRoute

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab stepOK stationCk readGuardC exitGuardC exitDir exitCell exitLab)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P mv dirs)

open Tile.Simulation

open Tile.Construction.Passes.Tdn.StructJ (entsN)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

end

end SourceRoute

end Tile.Construction.Passes.Tdm.StationRegistration



end

-- source: Tile.Construction.Travel.TrvStationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationRegistration

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym yp xm xp zm zp)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inLab inOK inFace_some)

open Tile.Construction.Travel.TrvStationOrient (strTile rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir station_class station_endsBr)

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

namespace SourceGrammar

theorem append {a b : String} (ha : NoV a) (hb : NoV b) : NoV (a ++ b) := by
  simpa only [NoV, String.toList_append, List.mem_append, not_or] using And.intro ha hb

theorem nat (n : Nat) : NoV (toString n) := by
  intro h
  exact (by decide : ('V').isDigit ≠ true)
    (Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'V' (by simpa using h))

theorem conditional (P : Prop) [Decidable P] {a b : String}
    (ha : NoV a) (hb : NoV b) : NoV (if P then a else b) := by
  split <;> assumption

theorem bits_noV (w : List Bool) : NoV (Tile.Construction.Prefix.State.bitsCode w) := by
  induction w with
  | nil => change NoV ""; unfold NoV; decide
  | cons b w ih =>
    cases b <;> dsimp only [Tile.Construction.Prefix.State.bitsCode] <;>
      apply append <;> first | exact ih | (unfold NoV; decide)

theorem q6_name_noV (s : Tile.Construction.Prefix.State.State) :
    NoV (Tile.Construction.Prefix.State.sourceName s) := by
  cases s <;> dsimp only [Tile.Construction.Prefix.State.sourceName]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem probe_bool_noV (b : Bool) : NoV (Tile.Construction.Prefix.ProbeState.boolCode
    b) := by
  cases b <;> unfold NoV Tile.Construction.Prefix.ProbeState.boolCode <;> decide

theorem probe_name_noV (s : Tile.Construction.Prefix.ProbeState.State) :
    NoV (Tile.Construction.Prefix.ProbeState.sourceName s) := by
  cases s <;> dsimp only [Tile.Construction.Prefix.ProbeState.sourceName]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem q6_state_noV (p : Bool) (s : Tile.Construction.Prefix.State.State) :
    NoV (Tile.Construction.Prefix.Spelling.stateSpell p s) := by
  dsimp only [Tile.Construction.Prefix.Spelling.stateSpell,
      Tile.Construction.Prefix.Spelling.paritySpell]
  repeat ((
             first
                 | with_reducible_and_instances
                     apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                 | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                 | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem q6_transition_noV (t : Tile.Construction.Prefix.PrefixStructuralReader.Transition) :
    NoV (Tile.Construction.Prefix.Spelling.transitionSpell t) := by
  dsimp only [Tile.Construction.Prefix.Spelling.transitionSpell,
      Tile.Construction.Prefix.Spelling.paritySpell,
    Tile.Construction.Prefix.Spelling.bitSpell]
  repeat ((
             first
                 | with_reducible_and_instances
                     apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                 | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                 | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem q6_store_noV (e : Tile.Construction.Prefix.PrefixStructuralReader.StoreEdge) :
    NoV (Tile.Construction.Prefix.Spelling.storeEdgeSpell e) := by
  cases e <;> unfold NoV Tile.Construction.Prefix.Spelling.storeEdgeSpell <;> decide

theorem q6_north_noV (g : Tile.Construction.Prefix.PrefixStructuralReader.NorthPort) :
    NoV (Tile.Construction.Prefix.Spelling.northPortSpell g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
    Tile.Construction.Prefix.Spelling.northBase, Tile.Construction.Prefix.Spelling.paritySpell,
    Tile.Construction.Prefix.Spelling.bitSpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem q6_guide_noV (p : Bool) (s : Tile.Construction.Prefix.State.State)
    (g : Tile.Construction.Prefix.PrefixStructuralReader.GuidePort) :
    NoV (Tile.Construction.Prefix.Spelling.guidePortSpell p s g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.Spelling.guidePortSpell,
    Tile.Construction.Prefix.Spelling.paritySpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem q6_reset_noV (k : Tile.Construction.Prefix.PrefixStructuralReader.ResetKey) :
    NoV (Tile.Construction.Prefix.Spelling.resetKeySpell k) := by
  cases k <;> dsimp only [Tile.Construction.Prefix.Spelling.resetKeySpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

/-- Structural induction retains the original recursive downDown labels;
there is no bound or enumeration of Q6 states or words. -/
theorem q6_label_noV (g : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    'V' ∉ (Tile.Construction.Prefix.Spelling.labelSpell g).toList := by
  change NoV _
  induction g <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
    Tile.Construction.Prefix.Spelling.paritySpell, Tile.Construction.Prefix.Spelling.bitSpell]
  all_goals repeat first | assumption | ((
                                            first
                                                | with_reducible_and_instances
                                                    apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                                                | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                                                | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                                                | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                                                | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                                                | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem probe_state_noV (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State) :
    NoV (Tile.Construction.Prefix.ProbeReader.stateSpell p s) := by
  dsimp only [Tile.Construction.Prefix.ProbeReader.stateSpell,
      Tile.Construction.Prefix.ProbeReader.paritySpell]
  repeat ((
             first
                 | with_reducible_and_instances
                     apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                 | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                 | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem probe_transition_noV (t : Tile.Construction.Prefix.ProbeReader.Transition) :
    NoV (Tile.Construction.Prefix.ProbeReader.transitionSpell t) := by
  dsimp only [Tile.Construction.Prefix.ProbeReader.transitionSpell,
      Tile.Construction.Prefix.ProbeReader.paritySpell,
    Tile.Construction.Prefix.ProbeReader.bitSpell]
  repeat ((
             first
                 | with_reducible_and_instances
                     apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                 | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                 | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem probe_north_noV (g : Tile.Construction.Prefix.ProbeReader.NorthPort) :
    NoV (Tile.Construction.Prefix.ProbeReader.northPortSpell g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
    Tile.Construction.Prefix.ProbeReader.northBase,
        Tile.Construction.Prefix.ProbeReader.paritySpell,
    Tile.Construction.Prefix.ProbeReader.bitSpell]
  all_goals repeat first | ((
                               first
                                   | with_reducible_and_instances
                                       apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                                   | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                                   | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                                   | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                                   | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                                   | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide))) | split

theorem probe_guide_noV (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State)
    (g : Tile.Construction.Prefix.ProbeReader.GuidePort) :
    NoV (Tile.Construction.Prefix.ProbeReader.guidePortSpell p s g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.ProbeReader.guidePortSpell,
    Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem probe_reset_noV (k : Tile.Construction.Prefix.ProbeReader.ResetKey) :
    NoV (Tile.Construction.Prefix.ProbeReader.resetKeySpell k) := by
  cases k <;> dsimp only [Tile.Construction.Prefix.ProbeReader.resetKeySpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

/-- The PROBE source constructor grammar shares the same invariant, with
arbitrary original state prefixes and countdown values. -/
theorem probe_label_noV (g : Tile.Construction.Prefix.ProbeReader.Label) :
    'V' ∉ (Tile.Construction.Prefix.ProbeReader.labelSpell g).toList := by
  change NoV _
  cases g <;> dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
    Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem reset_namespace_noV (l : String) (h : NoV l) :
    NoV (Tile.Construction.Prefix.WorkingReset.namespaceReset l) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]
  repeat first | assumption | ((
                                  first
                                      | with_reducible_and_instances
                                          apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                                      | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                                      | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                                      | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                                      | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                                      | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem reset_first_noV (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    NoV (Tile.Construction.Prefix.WorkingReset.firstLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
    Tile.Construction.Prefix.WorkingReset.resetEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem reset_final_noV (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    NoV (Tile.Construction.Prefix.WorkingReset.finalLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
    Tile.Construction.Prefix.WorkingReset.returnEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem reset_edge_noV (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) :
    NoV (Tile.Construction.Prefix.WorkingReset.edge a k) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.edgeStem,
    Tile.Construction.Prefix.WorkingReset.namespaceReset]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

/-- Working-reset namespace wrapping is used only on its actual source
arguments; an unrestricted arbitrary String would not imply this invariant. -/
theorem reset_role_noV (r : Tile.Construction.Prefix.WorkingReset.ResetRole)
    (e : Direction 3)
    (l : String) (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : NoV l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_noV _
      | with_reducible exact reset_final_noV _
      | with_reducible exact reset_edge_noV _ _
  | inr b =>
    cases b <;> simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetFork,
      Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_noV _
      | with_reducible exact reset_namespace_noV _ (by unfold NoV; decide)

theorem return_port_noV (a : Tile.Construction.Prefix.Return.Port) :
    NoV (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.Return.spell,
      Tile.Construction.Prefix.Return.lab]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem probe_reset_port_noV (a : Tile.Construction.Prefix.ProbeResetLN.Port) :
    NoV (Tile.Construction.Prefix.ProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_label_noV (.north (.lo (!b) .head 3))
  | edge p ph i =>
    cases ph <;> dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
      Tile.Construction.Prefix.ProbeResetLN.phaseStem,
          Tile.Construction.Prefix.ProbeReader.paritySpell]
    all_goals repeat ((
                         first
                             | with_reducible_and_instances
                                 apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                             | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                             | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))
  | _ =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
        Tile.Construction.Prefix.ProbeReader.paritySpell]
    all_goals repeat ((
                         first
                             | with_reducible_and_instances
                                 apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                             | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                             | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem seal_port_noV (a : Tile.Construction.Prefix.SealLN.Port) :
    NoV (Tile.Construction.Prefix.SealLN.spell a) := by
  cases a with
  | launch => exact probe_label_noV (.north (.lo false .head 3))
  | edge ph i =>
    cases ph <;> dsimp only [Tile.Construction.Prefix.SealLN.spell,
        Tile.Construction.Prefix.SealLN.phaseName,
      Tile.Construction.Prefix.SealLN.oddNamespace]
    all_goals repeat ((
                         first
                             | with_reducible_and_instances
                                 apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                             | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                             | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))
  | _ =>
    dsimp only [Tile.Construction.Prefix.SealLN.spell, Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]
    all_goals repeat ((
                         first
                             | with_reducible_and_instances
                                 apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                             | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                             | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

/-- Complete original Z10B core source walk. The source seed and DROP
branches remain separate because their PRIVATE strings can contain V. -/
theorem q6_core_noV : Tile.Construction.FrameZero.Core.coreFamily.FaceLabelsIn
    (fun _ l => 'V' ∉ l.toList) := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Tile.Construction.Prefix.OddFamily.stationTile i e).map
      Tile.Construction.Prefix.Spelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact q6_label_noV m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_noV r e l h
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_noV m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_noV m
  · change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e = some l at h
    have hbase : ∀ f m, (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) f = some m →
        NoV m := by
      intro f m hm
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_label_noV a
    unfold Tile.Construction.FrameZero.Probe.repair at h
    split at h
    · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact append (hbase _ m hm) (by unfold NoV; decide)
      · exact hbase e l h
    · exact hbase e l h
  · change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val e).map
      Tile.Construction.Prefix.ProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_reset_port_noV m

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

-- source: Tile.Construction.Travel.TrvRouteAdmitted
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvRouteAdmitted

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym yp xm xp zm zp pos)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inLab inOK inFace_some)

open Tile.Construction.Travel.TrvStationOrient (strTile rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir station_class station_endsBr)

open Tile.Construction.Travel.TrvComponentOrient (roleTile tail0Tile inR inPort recvDir_fs frame_eq)

open Tile.Construction.Travel.TrvStationInverse (inPort_ne_launch)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Family.OwnedCore

/-- The keyed-role port is received on its own role input face. -/
theorem port_recv (p : Parity) (k : Key) (role : Role) :
    RecvDir (Tile.Construction.Travel.J.portSpell p k (inPort role)) (inR role) :=
  Or.inr (Or.inl ⟨p, k, inPort role, rfl, rfl⟩)

/-- Every original nonlaunch port spelling carries the key marker `V`. -/
theorem trv_port_hasV (p : Parity) (k : Key) (pi : Port) (hpi : pi ≠ .launch) :
    'V' ∈ (Tile.Construction.Travel.J.portSpell p k pi).toList := by
  obtain ⟨base, hb⟩ := Tile.Construction.Travel.TrvLabelDir.port_keyed p k pi hpi
  rw [hb]
  exact Tile.Construction.Family.FReceivingCompat.trv_keyed_hasV k base

/-- A physical frame suffix preserves V-freeness. -/
theorem frameNoV (a : String) (h : NoV a) (f : Fin 4) :
    NoV (Tile.Construction.Frames.Frozen.label f a) := by
  unfold NoV at h ⊢
  fin_cases f <;>
    simp [Tile.Construction.Frames.Frozen.label, Tile.Construction.Frames.Frozen.suffix,
        String.toList_append, h] <;> decide

/-- A V-free label is never the actual keyed port query. -/
theorem noV_ne (a : String) (h : NoV a) (j : Fin 4)
    (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.label j a ≠
      Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role)) := by
  intro equal
  have has : 'V' ∈
      (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role))).toList := by
    unfold Tile.Construction.Frames.Frozen.label
    rw [String.toList_append]
    exact List.mem_append_left _
      (trv_port_hasV p k (inPort role) (inPort_ne_launch role))
  exact frameNoV a h j (equal.symm ▸ has)

theorem tdmTrv_functional : Tile.Construction.Family.FOrientCore.Functional TdmTrv := by
  intro L d e h h'
  rcases h with hm | ht <;> rcases h' with hm' | ht'
  · exact Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_functional L d e hm hm'
  · exact Tile.Construction.Passes.Tdm.CrossOrient.tdm_trv_agree hm ht'
  · exact (Tile.Construction.Passes.Tdm.CrossOrient.tdm_trv_agree hm' ht).symm
  · exact Tile.Construction.Family.FOrientCore.trv_functional L d e ht ht'

theorem tdmTrv_safe : Tile.Construction.Family.FOrientCore.Safe TdmTrv := by
  intro L d h
  rcases h with hm | ht
  · exact Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_safe L d hm
  · exact Tile.Construction.Family.FOrientCore.trv_safe L d ht

/-- No TDM component face carries a nonlaunch keyed TRAVEL port label. -/
theorem tdm_ne (p : Parity) (k : Key) (role : Role) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (rot f (inR role)) ≠
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role))) := by
  intro face
  obtain ⟨i, hi, occupied⟩ := Tile.Construction.Passes.Tdm.ComponentOrient.tdm_oriented t ht
  have ho : Tile.Construction.Family.FOrientCore.OrientedBy TdmTrv t i :=
    Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h) hi
  obtain ⟨_, _, input⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    tdmTrv_functional tdmTrv_safe ho _ (inR role) (Or.inr (port_recv p k role)) f j face
  exact Tile.Construction.Passes.Tdm.CrossOrient.trv_port_avoids p k (inPort role)
      (inPort_ne_launch role)
    (Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde (hi.1 _ input))

/-- No TDN component face carries a nonlaunch keyed TRAVEL port label: every
TDN label lacks the key marker `V` which the query carries. -/
theorem tdn_ne (p : Parity) (k : Key) (role : Role) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock) (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (rot f (inR role)) ≠
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role))) := by
  intro face
  obtain ⟨i, hi, occupied⟩ := Tile.Construction.Passes.Tdn.ComponentOrient.tdn_oriented t ht
  obtain ⟨_, _, input⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    Tile.Construction.Family.FReceivingCompat.functional
        Tile.Construction.Family.FReceivingCompat.safe
    (Tile.Construction.Family.FReceivingCompat.tdn_mono hi) _ (inR role)
    (Or.inl (port_recv p k role)) f j face
  exact (Tile.Construction.Family.FReceivingCompat.recvTdn_avoids (hi.1 _ input)).2
    (trv_port_hasV p k (inPort role) (inPort_ne_launch role))

/-- The actual DELAY gate base spelling ends in the closing bracket, unlike
every nonlaunch keyed port label. -/
theorem gateBase_endsBr (mu : Tile.Construction.Passes.Delay.Control.Mode) (q : Parity) :
    Tile.Construction.Travel.TrvStationOrient.EndsBr
      (Tile.Construction.Family.F0DelayTagged.gateBase mu q) := by
  unfold Tile.Construction.Family.F0DelayTagged.gateBase
  apply Tile.Construction.Travel.TrvStationOrient.endsBr_append
  exact Tile.Construction.Travel.TrvStationOrient.endsBr_brbr

/-- Every nonlaunch keyed port spelling starts with one of the literal heads. -/
theorem port_stem (p : Parity) (k : Key) (pi : Port) (hpi : pi ≠ .launch) :
    StemIn portHeads (Tile.Construction.Travel.J.portSpell p k pi) := by
  cases pi with
  | launch => exact (hpi rfl).elim
  | tailEdge i =>
    dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
      Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.tailEdge,
          Tile.Construction.Travel.TrvRoute.routeLabel,
      Tile.Construction.Travel.TrvRoute.keyed]
    simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      ← String.append_assoc, String.reduceAppend]
    repeat ((
               first
                   | with_reducible_and_instances apply Tile.Construction.Family.OwnedCore.StemIn.append
                   | exact Tile.Construction.Family.OwnedCore.StemIn.lit (by decide)))
  | tailFork =>
    dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
      Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.tailFork,
          Tile.Construction.Travel.TrvRoute.routeLabel,
      Tile.Construction.Travel.TrvRoute.keyed]
    simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      ← String.append_assoc, String.reduceAppend]
    repeat ((
               first
                   | with_reducible_and_instances apply Tile.Construction.Family.OwnedCore.StemIn.append
                   | exact Tile.Construction.Family.OwnedCore.StemIn.lit (by decide)))
  | resetLower ph =>
    cases ph
    · dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
        Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.lowerStart,
            Tile.Construction.Travel.TrvRoute.routeLabel,
        Tile.Construction.Travel.TrvRoute.keyed]
      simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
        ← String.append_assoc, String.reduceAppend]
      repeat ((
                 first
                     | with_reducible_and_instances apply Tile.Construction.Family.OwnedCore.StemIn.append
                     | exact Tile.Construction.Family.OwnedCore.StemIn.lit (by decide)))
    · dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
        Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.lowerStart,
            Tile.Construction.Travel.TrvRoute.routeLabel,
        Tile.Construction.Travel.TrvRoute.keyed]
      simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
        ← String.append_assoc, String.reduceAppend]
      repeat ((
                 first
                     | with_reducible_and_instances apply Tile.Construction.Family.OwnedCore.StemIn.append
                     | exact Tile.Construction.Family.OwnedCore.StemIn.lit (by decide)))
  | lowerEdge ph i =>
    cases ph
    · dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
        Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.lowerEdge,
            Tile.Construction.Travel.TrvRoute.routeLabel,
        Tile.Construction.Travel.TrvRoute.keyed]
      simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
        ← String.append_assoc, String.reduceAppend]
      repeat ((
                 first
                     | with_reducible_and_instances apply Tile.Construction.Family.OwnedCore.StemIn.append
                     | exact Tile.Construction.Family.OwnedCore.StemIn.lit (by decide)))
    · dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
        Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.lowerEdge,
            Tile.Construction.Travel.TrvRoute.routeLabel,
        Tile.Construction.Travel.TrvRoute.keyed]
      simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
        ← String.append_assoc, String.reduceAppend]
      repeat ((
                 first
                     | with_reducible_and_instances apply Tile.Construction.Family.OwnedCore.StemIn.append
                     | exact Tile.Construction.Family.OwnedCore.StemIn.lit (by decide)))
  | resetWestIn =>
    dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
      Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.westIn,
          Tile.Construction.Travel.TrvRoute.routeLabel,
      Tile.Construction.Travel.TrvRoute.keyed]
    simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      ← String.append_assoc, String.reduceAppend]
    repeat ((
               first
                   | with_reducible_and_instances apply Tile.Construction.Family.OwnedCore.StemIn.append
                   | exact Tile.Construction.Family.OwnedCore.StemIn.lit (by decide)))
  | westEdge i =>
    dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
      Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.westEdge,
          Tile.Construction.Travel.TrvRoute.routeLabel,
      Tile.Construction.Travel.TrvRoute.keyed]
    simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      ← String.append_assoc, String.reduceAppend]
    repeat ((
               first
                   | with_reducible_and_instances apply Tile.Construction.Family.OwnedCore.StemIn.append
                   | exact Tile.Construction.Family.OwnedCore.StemIn.lit (by decide)))
  | resetArrive =>
    dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
      Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.westArrive,
          Tile.Construction.Travel.TrvRoute.routeLabel,
      Tile.Construction.Travel.TrvRoute.keyed]
    simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      ← String.append_assoc, String.reduceAppend]
    repeat ((
               first
                   | with_reducible_and_instances apply Tile.Construction.Family.OwnedCore.StemIn.append
                   | exact Tile.Construction.Family.OwnedCore.StemIn.lit (by decide)))
  | resetUpper =>
    dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
      Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.upperStart,
          Tile.Construction.Travel.TrvRoute.routeLabel,
      Tile.Construction.Travel.TrvRoute.keyed]
    simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      ← String.append_assoc, String.reduceAppend]
    repeat ((
               first
                   | with_reducible_and_instances apply Tile.Construction.Family.OwnedCore.StemIn.append
                   | exact Tile.Construction.Family.OwnedCore.StemIn.lit (by decide)))
  | headEdge i =>
    dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
      Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.headEdge,
          Tile.Construction.Travel.TrvRoute.routeLabel,
      Tile.Construction.Travel.TrvRoute.keyed]
    simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      ← String.append_assoc, String.reduceAppend]
    repeat ((
               first
                   | with_reducible_and_instances apply Tile.Construction.Family.OwnedCore.StemIn.append
                   | exact Tile.Construction.Family.OwnedCore.StemIn.lit (by decide)))

/-- The keyed port query carries a literal port head in every source frame. -/
theorem query_head (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    HeadIn portHeads (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.J.portSpell p k (inPort role))) :=
  HeadIn.of_stemIn
    (StemIn.append (port_stem p k (inPort role) (inPort_ne_launch role))
      (Tile.Construction.Frames.Frozen.suffix f))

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

theorem marker_bare (a b : String) : '~' ∈ (a ++ "~" ++ b).toList := by
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by decide))

theorem marker_close (a b : String) : '~' ∈ (a ++ "]~" ++ b).toList := by
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by decide))

/-- Every genuine DELAY label except the two literal gate/excursion cases
carries the mode marker. -/
theorem mode_marker (g : Tile.Construction.Passes.Delay.Core.Label)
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

theorem gate_receiving (mu : Tile.Construction.Passes.Delay.Control.Mode) (q : Parity) :
    RecvDir (Tile.Construction.Family.F0DelayTagged.gateBase mu q) zm := by
  refine Or.inl ⟨GLab.rdr q
    (Tile.Construction.Travel.TrvControl.initial
        (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode mu))
    (.lo false 3), rfl, ?_, rfl⟩
  exact Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3 mu q

theorem tildeFrame (a : String) (h : '~' ∉ a.toList) (f : Fin 4) :
    '~' ∉ (Tile.Construction.Frames.Frozen.label f a).toList := by
  fin_cases f <;>
    simp [Tile.Construction.Frames.Frozen.label, Tile.Construction.Frames.Frozen.suffix,
        String.toList_append, h] <;> decide

/-- No DELAY deposit boundary label is the nonlaunch keyed port query. -/
theorem boundary_ne (g : Tile.Construction.Passes.Delay.Core.Label) (j : Fin 4)
    (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
      Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role)) := by
  intro equal
  by_cases gate : ∃ mu q, g = .gate mu q
  · obtain ⟨mu, q, rfl⟩ := gate
    rw [Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame,
      ← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] at equal
    have bases := (Tile.Construction.Travel.TrvComponentOrient.frame_eq
      (Tile.Construction.Travel.TrvComponentOrient.recvDir_fs (gate_receiving mu q))
      (Tile.Construction.Travel.TrvComponentOrient.recvDir_fs (port_recv p k role)) equal).2
    exact Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr (bases ▸ gateBase_endsBr mu q)
      (Tile.Construction.Travel.TrvLabelDir.port_notBr p k (inPort role) (inPort_ne_launch role))
  have nongate : ∀ mu q, g ≠ .gate mu q := by
    intro mu q same; exact gate ⟨mu,q,same⟩
  rw [boundary_non_gate g nongate j] at equal
  by_cases excursion : ∃ mu q key i, g = .excursion mu q key i
  · obtain ⟨mu,q,key,i,rfl⟩ := excursion
    exact noV_ne "UNUSED-EXCURSION-LABEL" (by decide) j p k role f equal
  have nonexcursion : ∀ mu q key i, g ≠ .excursion mu q key i := by
    intro mu q key i same; exact excursion ⟨mu,q,key,i,same⟩
  have has : '~' ∈ (Tile.Construction.Frames.Frozen.label j
      (Tile.Construction.Passes.Delay.Spelling.spell g)).toList := by
    unfold Tile.Construction.Frames.Frozen.label
    rw [String.toList_append]
    exact List.mem_append_left _ (mode_marker g nongate nonexcursion)
  exact tildeFrame _ (Tile.Construction.Passes.Tdm.CrossOrient.trv_port_avoids p k (inPort role)
    (inPort_ne_launch role)) f (equal ▸ has)

/-- No DELAY component face is the nonlaunch keyed port query. -/
theorem dly_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).stock)
    (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    t (rot f (inR role)) ≠
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role))) := by
  intro equal
  obtain ⟨u, hu, rfl⟩ := (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem j t).mp
      ht
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at equal
  obtain ⟨g, source, labels⟩ := Option.map_eq_some_iff.mp equal
  exact boundary_ne g j p k role f labels

theorem noV_append {a b : String}
    (ha : NoV a) (hb : NoV b) : NoV (a ++ b) := by
  simpa only [NoV, String.toList_append, List.mem_append, not_or] using And.intro ha hb

theorem lift_renderFinalKey_noV (k : Tile.Construction.Passes.Lift.Lft1Control.FinalKey) :
    NoV (Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k) := by
  cases k <;> decide

theorem lift_renderStateName_noV (n : Tile.Construction.Passes.Lift.Lft1Control.StateName) :
    NoV (Tile.Construction.Passes.Lift.Lft1Control.renderStateName n) := by
  cases n with
  | q n =>
    change NoV ("LFT1.q" ++ toString n)
    exact noV_append (by decide) (Tile.Construction.Family.FReceivingCompat.nat_avoidsLV n).2
  | header => decide
  | final k =>
    change NoV ("LFT1.END." ++ Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k)
    exact noV_append (by decide) (lift_renderFinalKey_noV k)

theorem lift_sourceName_noV (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    NoV (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s) := by
  change NoV (Tile.Construction.Passes.Lift.Lft1Control.renderStateName
      (Tile.Construction.Passes.Lift.Lft1Control.stateName s))
  exact lift_renderStateName_noV (Tile.Construction.Passes.Lift.Lft1Control.stateName s)

theorem lift_resetToken_noV (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    NoV (Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell s) := by
  cases h : Tile.Construction.Passes.Lift.Lft1Control.finalKey s with
  | none =>
    rw [Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell, h]
    exact noV_append (by decide) (lift_sourceName_noV s)
  | some k =>
    cases k <;> simp only [Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell, h] <;> decide

theorem lift_resetStart_noV (p : Parity) (s :
    Tile.Construction.Passes.Lift.Lft1Control.State) :
    NoV (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p s) := by
  change NoV ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell p ++
      "," ++
    Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell s ++ "]")
  exact noV_append (noV_append (noV_append (noV_append (by decide)
    (by cases p <;> decide)) (by decide)) (lift_resetToken_noV s)) (by decide)

/-- The sheared LFT-facing labels end in the closing bracket. -/
theorem shearLabel_endsBr (c : String) (n : Nat) :
    Tile.Construction.Travel.TrvStationOrient.EndsBr
        (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel c n) := by
  unfold Tile.Construction.Passes.Lift.Lft1Shear.shearLabel
  apply Tile.Construction.Travel.TrvStationOrient.endsBr_append
  exact Tile.Construction.Travel.TrvStationOrient.endsBr_br

/-- No LIFT1 component face is the nonlaunch keyed port query. -/
theorem lift1_port_face_ne (p : Parity) (k : Key) (role : Role)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Passes.Lift.Lft1Shear.lift1Family.stock)
    (e : Direction 3) :
    t e ≠ some (Tile.Construction.Travel.J.portSpell p k (inPort role)) := by
  intro ha
  obtain ⟨i, hOrt, -⟩ := Tile.Construction.Passes.Lift.LftCopyGrammar.lift1_source_oriented t ht
  have hrec : ∃ d, Tile.Construction.Passes.Lift.LftCopyGrammar.RecvLift
      (Tile.Construction.Travel.J.portSpell p k (inPort role)) d := by
    by_cases hie : e = i
    · exact ⟨i, hOrt.1 _ (hie ▸ ha)⟩
    · exact ⟨e.opposite, hOrt.2 e _ ha hie⟩
  obtain ⟨d, hrec⟩ := hrec
  rcases hrec with ⟨gamma, hStat, heq, -⟩ | ⟨q, c, l, hRt, heq, -⟩
  · obtain ⟨q0, s0, b0, en0, hen0, e0, he0⟩ := hStat
    have hcanon : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB gamma = true :=
      Tile.Construction.Passes.Lift.Lft1StationOrient.face_canon q0 s0 b0 en0 hen0 e0 gamma he0
    rcases Tile.Construction.Family.FReceivingCompat.lft_station_marker gamma hcanon with
        hL | ⟨-, q, s, hreset⟩
    · exact Tile.Construction.Family.FReceivingCompat.trv_port_noL p k (inPort role)
        (inPort_ne_launch role)
        (heq ▸ hL)
    · apply lift_resetStart_noV q s
      rw [← hreset, heq]
      exact trv_port_hasV p k (inPort role) (inPort_ne_launch role)
  · exact Tile.Construction.Family.FReceivingCompat.trv_port_noL p k (inPort role)
      (inPort_ne_launch role)
      (heq ▸ Tile.Construction.Family.FReceivingCompat.lft_route_hasL q c l
        (Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace_shallow hRt))

/-- No COPY component face at the role input is the nonlaunch keyed port query. -/
theorem copy_port_face_ne (p : Parity) (k : Key) (role : Role)
    (q : Parity) (j0 : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (bits : List Bool) (m : Position 3 × PhysicalTile 3 String)
    (hm : m ∈ Tile.Construction.Passes.Lift.CopyFamily.shearedPass q j0 mu bits) :
    m.2 (inR role) ≠ some (Tile.Construction.Travel.J.portSpell p k (inPort role)) := by
  intro hface
  have hgood := Tile.Construction.Passes.Lift.LftTravelReceiver.shearMoves_faceGood
    (Tile.Construction.Passes.Lift.CopyFamily.orderedPass q j0 mu bits) m hm
  rcases hgood (inR role) (Tile.Construction.Travel.J.portSpell p k (inPort role)) hface with
    ⟨c, n, hshear⟩ | ⟨T0, ⟨x, hx, hTx⟩, hface0⟩
  · exact Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr (hshear ▸ shearLabel_endsBr c n)
      (Tile.Construction.Travel.TrvLabelDir.port_notBr p k (inPort role) (inPort_ne_launch role))
  · rw [← hTx] at hface0
    rcases Tile.Construction.Passes.Lift.LftTravelReceiver.orderedPass_labels q j0 mu bits x.1 x.2
        hx
      (inR role) (Tile.Construction.Travel.J.portSpell p k (inPort role)) hface0 with
          htilde | ⟨hezp, hnext⟩
    · exact Tile.Construction.Passes.Tdm.CrossOrient.trv_port_avoids p k (inPort role)
        (inPort_ne_launch role) htilde
    · by_cases hz : j0.val = 0
      · have ht : '~' ∈ (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch q j0 mu).toList := by
          unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
          rw [if_pos hz]
          unfold Tile.Construction.Passes.Lift.CopyFamily.modeSpell
          exact marker_bare _ _
        exact Tile.Construction.Passes.Tdm.CrossOrient.trv_port_avoids p k (inPort role)
          (inPort_ne_launch role) (hnext.symm ▸ ht)
      · have hn : Tile.Construction.Passes.Lift.CopyFamily.nextLaunch q j0 mu =
            Tile.Construction.Travel.TrvRoute.trvLaunch q.flip (if mu then .T else .D) := by
          unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
          rw [if_neg hz]
        exact Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr
          (hnext.symm ▸ hn ▸ Tile.Construction.Travel.TrvStationOrient.northPort_endsBr
              (.lo q.flip _ 3))
          (Tile.Construction.Travel.TrvLabelDir.port_notBr p k (inPort role)
              (inPort_ne_launch role))

/-- Exact original LFT/COPY keyed-port receiving-face exclusion; both frames
are arbitrary. -/
theorem lft_travel_port_receiver_ne (p : Parity) (k : Key) (role : Role)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock)
    (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (rot f (inR role)) ≠
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role))) := by
  intro face
  have hRecv : RecvDir (Tile.Construction.Travel.J.portSpell p k (inPort role)) (inR role) :=
    port_recv p k role
  have hFS : Tile.Construction.Travel.TrvComponentOrient.FrameSafe
      (Tile.Construction.Travel.J.portSpell p k (inPort role)) := recvDir_fs hRecv
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a, ha, hlabel⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i, hOrt, -⟩ := Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented t ht
  obtain ⟨hframe, hlab⟩ := Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Family.FOrientCore.oriented_fs (R :=
        Tile.Construction.Passes.Lift.LftCopyGrammar.RecvLft)
      Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_safe hOrt _ a ha) hFS hlabel
  rw [hlab, hframe] at ha
  simp only [rot, Equiv.symm_apply_apply] at ha
  rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.stock_union, Finset.mem_union] at ht
  rcases ht with ht | ht
  · exact lift1_port_face_ne p k role t ht (inR role) ha
  · obtain ⟨ix, hix⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    obtain ⟨⟨q, j0, mu, n, u, v⟩, idx⟩ := ix
    have hi : idx.val < (Tile.Construction.Passes.Lift.CopyFamily.shearedPass q j0 mu
        (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v)).length := idx.isLt
    have hm : ((Tile.Construction.Passes.Lift.CopyFamily.shearedPass q j0 mu
        (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v))[idx.val]'hi) ∈
        Tile.Construction.Passes.Lift.CopyFamily.shearedPass q j0 mu
            (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v) :=
      List.getElem_mem hi
    have htile : (((Tile.Construction.Passes.Lift.CopyFamily.shearedPass q j0 mu
        (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v))[idx.val]'hi).2) = t := by
      have hget := hix
      dsimp only [Tile.Construction.Passes.Lift.CopyFamily.copyFamily] at hget
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hget
      exact hget
    exact copy_port_face_ne p k role q j0 mu (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n
        u v) _ hm
      ((congrArg (fun T : PhysicalTile 3 String => T (inR role)) htile).trans ha)

/-- The whole frame-`j` F component: the query tile is the actual role tile. -/
theorem f_receiver (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Family.F0.family j).stock)
    (p : Parity) (k : Key) (role : Role) (f : Fin 4)
    (face : t (rot f (inR role)) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role)))) :
    t = Tile.Construction.Frames.Frozen.tile f (roleTile p k role) := by
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact native p k role u hu f j face
  · exact (dly_ne j t ht p k role f face).elim
  · change t ∈ (((Tile.Construction.Passes.Lift.CopyFamily.lftFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (lft_travel_port_receiver_ne p k role u hu f j face).elim
  · change t ∈ (((Tile.Construction.Passes.Tdm.PassFamily.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (tdm_ne p k role u hu f j face).elim
  · change t ∈ (((Tile.Construction.Family.F0Tdn.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (tdn_ne p k role u hu f j face).elim

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Family.Inventory.stock Tile.Construction.Family.Family.stock

/-- Every fresh deposit spelling starts with a literal bang block. -/
theorem fresh_head (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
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

theorem regular_ne_grammar_bgate : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgate j)) ∧
      ∀ a ∈ P, Sep a portHeads := by
  intro j
  exact ⟨_, bgate_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                    exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                        (by decide +kernel)))⟩

theorem regular_ne_grammar_bgateSide : ∀ side j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgateSide side j)) ∧
      ∀ a ∈ P, Sep a portHeads := by
  intro side j
  exact ⟨_, bgateSide_grammar side j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                             exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                 (by decide +kernel)))⟩

theorem regular_ne_grammar_cbp : ∀ side, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp side)) ∧
      ∀ a ∈ P, Sep a portHeads := by
  intro side
  exact ⟨_, cbp_grammar side, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                     exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                         (by decide +kernel)))⟩

theorem regular_ne_grammar_cdprime : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.cdprime j)) ∧
      ∀ a ∈ P, Sep a portHeads := by
  intro j
  exact ⟨_, cdprime_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                      exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                          (by decide +kernel)))⟩

theorem regular_ne_grammar_drp : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.drp j)) ∧
      ∀ a ∈ P, Sep a portHeads := by
  intro j
  exact ⟨_, Tile.Construction.Family.ProbeTailOwnForeign.drp_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                                               exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                   (by decide +kernel)))⟩

theorem regular_ne_grammar_fan : ∀ side, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.fan side)) ∧
      ∀ a ∈ P, Sep a portHeads := by
  intro side
  exact ⟨_, fan_grammar side, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                     exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                         (by decide +kernel)))⟩

theorem regular_ne_grammar_fup : ∀ side, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.fup side)) ∧
      ∀ a ∈ P, Sep a portHeads := by
  intro side
  exact ⟨_, fup_grammar side, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                     exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                         (by decide +kernel)))⟩

theorem regular_ne_grammar_leg : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.leg j)) ∧
      ∀ a ∈ P, Sep a portHeads := by
  intro j
  exact ⟨_, leg_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                  exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                      (by decide +kernel)))⟩

theorem regular_ne_grammar_originGate : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.originGate j)) ∧
      ∀ a ∈ P, Sep a portHeads := by
  intro j
  exact ⟨_, originGate_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                         exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                             (by decide +kernel)))⟩

theorem regular_ne_grammar_originProbeRace : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.originProbeRace j)) ∧
      ∀ a ∈ P, Sep a portHeads := by
  intro j
  exact ⟨_, originProbeRace_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                              exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                  (by decide +kernel)))⟩

theorem regular_ne_grammar_originRetCd : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.originRetCd j)) ∧
      ∀ a ∈ P, Sep a portHeads := by
  intro j
  exact ⟨_, originRetCd_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                          exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                              (by decide +kernel)))⟩

theorem regular_ne_grammar_originSeal : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.originSeal j)) ∧
      ∀ a ∈ P, Sep a portHeads := by
  intro j
  exact ⟨_, originSeal_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                         exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                             (by decide +kernel)))⟩

theorem regular_ne_grammar_q6eStitch : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6eStitch j)) ∧
      ∀ a ∈ P, Sep a portHeads := by
  intro j
  exact ⟨_, q6eStitch_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                        exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                            (by decide +kernel)))⟩

theorem regular_ne_grammar_race55 : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.race55 j)) ∧
      ∀ a ∈ P, Sep a portHeads := by
  intro j
  exact ⟨_, race55_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                     exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                         (by decide +kernel)))⟩

theorem regular_ne_grammar_ret : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.ret j)) ∧
      ∀ a ∈ P, Sep a portHeads := by
  intro j
  exact ⟨_, ret_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                  exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                      (by decide +kernel)))⟩

theorem regular_ne_grammar_retSide : ∀ side j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.retSide side j)) ∧
      ∀ a ∈ P, Sep a portHeads := by
  intro side j
  exact ⟨_, retSide_grammar side j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                           exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                               (by decide +kernel)))⟩

theorem regular_ne_grammar_seed : ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.seed)) ∧
      ∀ a ∈ P, Sep a portHeads := by
  exact ⟨_, seed_grammar, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                 exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                     (by decide +kernel)))⟩

/-- Every non-F, non-Q6D/Q6E/Z10B old family has a literal stem grammar whose
stems are prefix-incomparable with the nine keyed port heads. -/
theorem regular_ne (family : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ j, family ≠ .f j) (nonD : ∀ j, family ≠ .q6d j)
    (nonE : ∀ j, family ≠ .q6e j) (nonZ : ∀ j, family ≠ .z10b j)
    (t : PhysicalTile 3 String) (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        family).stock)
    (e : Direction 3) (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.J.portSpell p k (inPort role))) := by
  have grammar : ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family family) ∧
      ∀ a ∈ P, Sep a portHeads := by
    cases family with
    | bgate j => exact regular_ne_grammar_bgate j
    | bgateSide side j => exact regular_ne_grammar_bgateSide side j
    | cbp side => exact regular_ne_grammar_cbp side
    | cdprime j => exact regular_ne_grammar_cdprime j
    | drp j => exact regular_ne_grammar_drp j
    | f j => exact (nonF j rfl).elim
    | fan side => exact regular_ne_grammar_fan side
    | fup side => exact regular_ne_grammar_fup side
    | leg j => exact regular_ne_grammar_leg j
    | originGate j => exact regular_ne_grammar_originGate j
    | originProbeRace j => exact regular_ne_grammar_originProbeRace j
    | originRetCd j => exact regular_ne_grammar_originRetCd j
    | originSeal j => exact regular_ne_grammar_originSeal j
    | q6d j => exact (nonD j rfl).elim
    | q6eStitch j => exact regular_ne_grammar_q6eStitch j
    | q6e j => exact (nonE j rfl).elim
    | race55 j => exact regular_ne_grammar_race55 j
    | ret j => exact regular_ne_grammar_ret j
    | retSide side j => exact regular_ne_grammar_retSide side j
    | seed => exact regular_ne_grammar_seed
    | z10b j => exact (nonZ j rfl).elim
  obtain ⟨P, source, separate⟩ := grammar
  intro equal
  exact not_headIn_of_stemIn separate (source t owned e _ equal)
    (query_head p k role f)

/-- Nothing in the Q6D landing family is the nonlaunch keyed port query. -/
theorem q6d_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d j)).stock)
    (e : Direction 3) (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.J.portSpell p k (inPort role))) := by
  intro equal
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp owned
  obtain ⟨a,source,render⟩ :=
      Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement.q6d_installed_sound j i e _ equal
  obtain ⟨q,source⟩ := source
  rcases source with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    exact noV_ne _ (Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_label_noV _)
      j p k role f render.symm

/-- Nothing in the Q6E family is the nonlaunch keyed port query. -/
theorem q6e_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6e j)).stock)
    (e : Direction 3) (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.J.portSpell p k (inPort role))) := by
  intro equal
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp owned
  obtain ⟨u,hu,d,a,source,render⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_face j i e _
      equal
  obtain ⟨index,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
  exact noV_ne a (Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6e_base_noV index d
      a source)
    j p k role f render.symm

/-- Nothing in the Z10B family is the nonlaunch keyed port query. -/
theorem z10_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).stock)
    (e : Direction 3) (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.J.portSpell p k (inPort role))) := by
  intro equal
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp owned
  obtain ⟨a,source,render⟩ := Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j i
      e _ equal
  rcases source with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩
  · have query := query_head p k role f
    rw [← render] at query
    exact not_headIn_of_stemIn
      (P := Tile.Construction.Travel.TrvStationRegistration.QueryHeads.Z10Source.zheads)
          (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                  exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                      (by decide +kernel))))
      ((Tile.Construction.Travel.TrvStationRegistration.QueryHeads.Z10Source.seed_stem _
        (Tile.Construction.Family.Family.gen_mem_stock Tile.Construction.FrameZero.Seed.family i) _
            a hi).append
        (Tile.Construction.Frames.Frozen.suffix j)) query
  · have query := query_head p k role f
    rw [← render] at query
    exact not_headIn_of_stemIn
      (P := Tile.Construction.Travel.TrvStationRegistration.QueryHeads.Z10Source.zheads)
          (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                  exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                      (by decide +kernel))))
      ((Tile.Construction.Travel.TrvStationRegistration.QueryHeads.Z10Source.drop_stem _
        (Tile.Construction.Family.Family.gen_mem_stock Tile.Construction.FrameZero.Drop.family i) _
            a hi).append
        (Tile.Construction.Frames.Frozen.suffix j)) query
  · exact noV_ne a (Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_core_noV i _ a
      hi)
      j p k role f render

/-- Every non-F old family face is excluded at the nonlaunch keyed port query. -/
theorem nonF_ne (family : Tile.Construction.Labels.Inventory.Fam) (nonF : ∀ j, family ≠ .f j)
    (t : PhysicalTile 3 String) (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        family).stock)
    (e : Direction 3) (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.J.portSpell p k (inPort role))) := by
  by_cases hd : ∃ j, family = .q6d j
  · obtain ⟨j,rfl⟩ := hd
    exact q6d_ne j t owned e p k role f
  by_cases he : ∃ j, family = .q6e j
  · obtain ⟨j,rfl⟩ := he
    exact q6e_ne j t owned e p k role f
  by_cases hz : ∃ j, family = .z10b j
  · obtain ⟨j,rfl⟩ := hz
    exact z10_ne j t owned e p k role f
  exact regular_ne family nonF (fun j h => hd ⟨j,h⟩) (fun j h => he ⟨j,h⟩)
    (fun j h => hz ⟨j,h⟩) t owned e p k role f

/-- No fresh deposit tile is the nonlaunch keyed port query. -/
theorem new_ne (t : PhysicalTile 3 String) (owned : t ∈
    Tile.Construction.Passes.Delay.DepositRepairStock.N)
    (p : Parity) (k : Key) (role : Role) (f : Fin 4) :
    t (rot f (inR role)) ≠
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role))) := by
  intro equal
  obtain ⟨a,j,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff t).mp owned
  rcases Tile.Construction.Passes.Delay.DepositRepairInternal.newTile_boundary_or_fresh a j i _ _
      equal with
    reset | fresh | final
  · exact boundary_ne _ j p k role f reset.2.2.symm
  · obtain ⟨n,spelling⟩ := fresh
    have query := query_head p k role f
    rw [spelling] at query
    exact not_headIn_of_stemIn (P := ["!"]) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                    exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                        (by decide +kernel)))) (fresh_head _ j) query
  · obtain ⟨d,label,final,direction,spelling⟩ := final
    exact boundary_ne label j p k role f spelling.symm

/-- No seam fork tile is the nonlaunch keyed port query. -/
theorem seam_ne (j : Fin 4) (q : Bool) (p : Parity) (k : Key) (role : Role)
    (f : Fin 4) : Tile.Construction.FrameZero.ApexSeamRepair.seamFork j q (rot f (inR role)) ≠
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role))) := by
  intro face
  by_cases output : rot f (inR role) =
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j
  · rw [output, Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output] at face
    have same := Option.some.inj face
    have query := query_head p k role f
    rw [← same] at query
    exact not_headIn_of_stemIn (P := seamStems) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                        exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                            (by decide +kernel))))
      (seam_grammar (j+2) q) query
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j q _ output] at face
    have old : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j q ∈
        (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).stock := by
      change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j q ∈
        (Tile.Construction.Frames.Frozen.family j
            Tile.Construction.FrameZero.Z10BStructural.base).stock
      exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base j q
    exact nonF_ne (.z10b j) (by intro j h; cases h) _ old _ p k role f face

/-- **The whole-star keyed-role inverse.**  A whole-stock tile that carries the
actual nonlaunch port spelling on the role input face *is* the actual role tile
in the queried frame. -/
theorem star_role_proof (p : Parity) (k : Key) (role : Role) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) (f : Fin 4)
    (face : u (rot f (inR role)) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role)))) :
    u = Tile.Construction.Frames.Frozen.tile f (roleTile p k role) := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with
      ⟨old,surviving⟩ | fresh
  · rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff u).mp old with
      ⟨original,surviving⟩ | ⟨j,q,side,rfl⟩
    · obtain ⟨family,source⟩ := Tile.Construction.Family.Inventory.mem_stock.mp original
      by_cases isF : ∃ j, family = .f j
      · obtain ⟨j,rfl⟩ := isF
        exact f_receiver j u source p k role f face
      · exact (nonF_ne family (fun j equal => isF ⟨j,equal⟩) u source _ p k role f face).elim
    · exact (seam_ne j q p k role f face).elim
  · exact (new_ne u fresh p k role f face).elim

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

section
open Tile in
open Tile.Construction in
open Tile.Construction.Travel in
open Tile.Construction.Travel.TrvRouteAdmitted in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (ym yp xm xp zm zp pos) in
open Tile.Construction.Travel.TrvControl (State written) in
open Tile.Construction.Travel.J (GLab entsT tag dirG spellG) in
open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inLab inOK) in
open Tile.Construction.Travel.TrvStationOrient (strTile rot) in
open Tile.Construction.Travel.TrvLabelDir (RecvDir) in
open Tile.Construction.Travel.TrvComponentOrient (roleTile tail0Tile inR inPort) in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Family.OwnedFamRet in
theorem solution :
    ∀ (p : Parity) (k : Key) (role : Role) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) (f : Fin 4)
    (face : u (rot f (inR role)) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.portSpell p k
          (inPort role)))),
    u = Tile.Construction.Frames.Frozen.tile f (roleTile p k role) :=
  @Tile.Construction.Travel.TrvRouteAdmitted.star_role_proof
end
