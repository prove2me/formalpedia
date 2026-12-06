-- Prove2me | solution 1 for Tile.Construction.Prefix.ReaderCensus.z10b_owns
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:21:39.358852+00:00
-- url     : https://prove2.me/submissions/154d9bc2-50e7-497d-a2c6-41e8a2325758

import Definitions.hex_62.hex_10.Def_Tile_Construction_Prefix_ReceiverCentre_grp
import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Theorems.hex_d0.hex_4f.Thm_Tile_Construction_Prefix_StringLo3_string_lo3_fibre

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

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

theorem fibre_union (F G : Family Label) (e : Direction 3) (p : GluePort Label) :
    (F.union G).fibre e p = F.fibre e p ∪ G.fibre e p := by
  simp only [fibre, stock_union, Finset.filter_union]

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

theorem gen_surjective (i : R.Index) : ∃ r : R.RawIndex, R.faces r = R.gen i :=
  R.mem_stock_iff.mp i.2

end Recipe

end Tile.Construction.Prefix.Index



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

-- source: Tile.Construction.Prefix.Return
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Return

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

theorem mem_stock_iff (t : PhysicalTile 3 String) :
    t ∈ recipe.stock ↔ ∃ r : Role, faces r = t := recipe.mem_stock_iff

end Tile.Construction.Prefix.Return



end

-- source: Tile.Construction.Prefix.SealLN
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.SealLN

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.StationRouteReceivers

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

/-- Exact physical stock image of the retained cap, west, head and fork roles. -/
theorem mem_stock_iff (t : PhysicalTile 3 String) :
    t ∈ family.stock ↔ ∃ r : Role, faces r = t := by
  change t ∈ recipe.family.stock ↔ _
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
  rfl

end Tile.Construction.Prefix.SealLN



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

-- source: Tile.Construction.FrameZero.Core
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Core

open Tile.Checker.FiniteSingletonTrace

/-- Physical union of the six source stocks, retaining their source order. -/
theorem core_stock : coreFamily.stock =
    Tile.Construction.Prefix.OddFamily.stringFamily.stock ∪
      (Tile.Construction.Prefix.WorkingReset.family.stock ∪
        (Tile.Construction.Prefix.Return.family.stock ∪
          (Tile.Construction.Prefix.SealLN.family.stock ∪
            (Tile.Construction.FrameZero.Probe.stationFamily.stock ∪
              Tile.Construction.FrameZero.Probe.resetFamily.stock)))) := by
  simp only [coreFamily, Tile.Construction.Family.Family.stock_union]

/-- Every core tile has provenance in one of the six source components. -/
theorem mem_core_stock (t : PhysicalTile 3 String) :
    t ∈ coreFamily.stock ↔
      t ∈ Tile.Construction.Prefix.OddFamily.stringFamily.stock ∨
      t ∈ Tile.Construction.Prefix.WorkingReset.family.stock ∨
      t ∈ Tile.Construction.Prefix.Return.family.stock ∨
      t ∈ Tile.Construction.Prefix.SealLN.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock := by
  simp only [core_stock, Finset.mem_union]

end Tile.Construction.FrameZero.Core



end

-- source: Tile.Construction.FrameZero.DropFamily
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.DropSource

/-- The executable totalization is exactly the successful source call. -/
theorem writer_output_eq (bits : List Bool) (ox y : Int) (launch : String) :
    writer bits ox y launch = some (writerOutput bits ox y launch) := by
  obtain ⟨out, h⟩ := writer_some bits ox y launch
  simp [writerOutput, h]

/-- Exact old source call equation; no caller-supplied success assumption. -/
theorem old_writer_eq : writer Tile.Construction.FrameZero.Words.oldWord
    (sourceOrigin Tile.Construction.FrameZero.Words.oldWord) 0
        (Tile.Construction.Labels.DRPString.oldLaunch false) = some oldTiles :=
  writer_output_eq _ _ _ _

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

theorem mem_old_stock (t : PhysicalTile 3 String) :
    t ∈ oldFamily.stock ↔ ∃ q, (q,t) ∈ oldTiles := mem_occurrence_stock _ _

theorem mem_private_stock (t : PhysicalTile 3 String) :
    t ∈ privateFamily.stock ↔ ∃ q, (q,t) ∈ privateTiles := mem_occurrence_stock _ _

theorem family_stock : family.stock = oldFamily.stock ∪ privateFamily.stock :=
  Tile.Construction.Family.Family.stock_union _ _

end Tile.Construction.FrameZero.Drop



end

-- source: Tile.Construction.FrameZero.Base
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Z10BStructural

open Tile.Checker.FiniteSingletonTrace

/-- Physical stock of the source union, with the same right association as
the family constructor. This exposes component provenance to the catalog. -/
theorem base_stock : base.stock =
    Tile.Construction.FrameZero.Seed.family.stock ∪
      (Tile.Construction.FrameZero.Drop.family.stock ∪
          Tile.Construction.FrameZero.Core.coreFamily.stock) := by
  simp only [base, Tile.Construction.Family.Family.stock_union]

/-- A source-base tile comes from the seed, one of the DROP writers, or the
six-component core. This membership interface does not require disjointness. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ base.stock ↔
      t ∈ Tile.Construction.FrameZero.Seed.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Drop.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Core.coreFamily.stock := by
  simp only [base_stock, Finset.mem_union]

end Tile.Construction.FrameZero.Z10BStructural



end

-- source: Tile.Construction.FrameZero.Lo3Drop
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Lo3Drop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Spelling

theorem bridge_ne (g : String) (k : Nat) (s : State) :
    bridgeLabel g k ≠ query s := by
  intro he
  have hc := congrArg (fun a : String => a.toList[0]?) he
  dsimp only [bridgeLabel, query, Tile.Construction.Prefix.Spelling.labelSpell,
      Tile.Construction.Prefix.Spelling.northPortSpell, Tile.Construction.Prefix.Spelling.northBase]
      at hc ⊢
  simpa [String.toList_append] using hc

theorem prefix_ne (g : String) (s : State) :
    prefixLabel "DRP7" g ≠ query s := by
  unfold prefixLabel
  split_ifs
  · intro he
    have hc := congrArg (fun a : String => a.toList[7]?) he
    dsimp only [query, Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase] at hc ⊢
    simpa [String.toList_append] using hc
  · intro he
    have hc := congrArg (fun a : String => a.toList[0]?) he
    dsimp only [query, Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase] at hc ⊢
    simpa [String.toList_append] using hc

theorem old_launch_ne (s : State) :
    Tile.Construction.Labels.DRPString.oldLaunch false ≠ query s := by
  intro he
  have hc := congrArg (fun a : String => a.toList[7]?) he
  dsimp only [Tile.Construction.Labels.DRPString.oldLaunch, query,
      Tile.Construction.Prefix.Spelling.labelSpell,
      Tile.Construction.Prefix.Spelling.northPortSpell, Tile.Construction.Prefix.Spelling.northBase]
      at hc ⊢
  simpa [String.toList_append] using hc

theorem relabel7_clean (s : State) (launch : String)
    (hlaunch : launch ≠ query s) (t : TileAt) :
    clean s (relabel7 launch t) := by
  intro he
  change (t.2 zm).map (fun l => if l = launch then l else prefixLabel "DRP7" l) =
    some (query s) at he
  cases hx : t.2 zm with
  | none => simp [hx] at he
  | some g =>
    simp only [hx, Option.map_some, Option.some.injEq] at he
    split_ifs at he with hg
    · exact hlaunch (hg ▸ he)
    · exact prefix_ne g s he

theorem relabel7_clean_of_launch_free (s : State) (launch : String)
    (t : TileAt) (hfree : t.2 zm ≠ some launch) :
    clean s (relabel7 launch t) := by
  intro he
  change (t.2 zm).map (fun l => if l = launch then l else prefixLabel "DRP7" l) =
    some (query s) at he
  cases hx : t.2 zm with
  | none => simp [hx] at he
  | some g =>
    simp only [hx, Option.map_some, Option.some.injEq] at he
    split_ifs at he with hg
    · exact hfree (hg ▸ hx)
    · exact prefix_ne g s he

theorem shearStep_clean (s : State) (y : Int)
    (previous : Option TileAt) (rev : List TileAt) (t : TileAt)
    (out : List TileAt) (hr : cleanList s rev) (ht : clean s t)
    (ho : shearStep y previous rev t = some out) : cleanList s out := by
  have hb (g : String) (k : Nat) : some (bridgeLabel g k) ≠ some (query s) := by
    simpa only [ne_eq, Option.some.injEq] using bridge_ne g k s
  have hi (P Q : Prop) [Decidable P] [Decidable Q] (g : String) (n m : Nat) :
      (if P then some (bridgeLabel g n) else
       if Q then some (bridgeLabel g m) else none) ≠ some (query s) := by
    split_ifs <;> first | exact hb _ _ | simp
  cases previous with
  | none =>
    simp only [shearStep, Option.some.injEq] at ho
    subst out
    simpa [cleanList, clean] using And.intro ht hr
  | some old =>
    cases rev with
    | nil =>
      simp only [shearStep, Option.some.injEq] at ho
      subst out
      simpa [cleanList, clean] using ht
    | cons a rest =>
      dsimp only [shearStep] at ho
      split at ho
      · cases ho
        simpa [cleanList, clean] using And.intro ht hr
      · split at ho
        · contradiction
        · rename_i g hg
          split at ho
          · contradiction
          · split at ho
            · contradiction
            · cases ho
              simp only [cleanList, List.mem_cons, List.mem_append,
                List.mem_reverse, List.mem_map, forall_eq_or_imp,
                forall_exists_index, and_imp]
              constructor
              · simp only [clean, withFace]
                split_ifs <;> first | exact hb _ _ | exact ht | simp
              · intro u hu
                rcases hu with ⟨j, hj, rfl⟩ | rfl | hu
                · exact hi _ _ g _ _
                · simp only [clean, withFace]
                  split_ifs
                  · exact hb _ _
                  · exact hr a (by simp)
                · exact hr u (by simp [hu])

theorem shearAux_clean (s : State) (y : Int) (ts : List TileAt)
    (previous : Option TileAt) (rev out : List TileAt)
    (ht : cleanList s ts) (hr : cleanList s rev)
    (ho : shearAux y previous rev ts = some out) : cleanList s out := by
  induction ts generalizing previous rev out with
  | nil =>
    simp only [shearAux, Option.some.injEq] at ho
    subst out
    simpa [cleanList] using hr
  | cons t ts ih =>
    simp only [shearAux] at ho
    cases hs : shearStep y previous rev t with
    | none => simp [hs] at ho
    | some next =>
      simp only [hs, Option.bind_some] at ho
      exact ih (some t) next out
        (fun u hu => ht u (by simp [hu]))
        (shearStep_clean s y previous rev t next hr (ht t (by simp)) hs) ho

theorem drp_prefix_ne_port (g : String) :
    prefixLabel "DRP" g ≠ Tile.Construction.Labels.DRPString.portLabel := by
  unfold prefixLabel
  split_ifs
  · intro he
    have hc := congrArg (fun a : String => a.toList[7]?) he
    dsimp only [Tile.Construction.Labels.DRPString.portLabel] at hc ⊢
    simpa [String.toList_append] using hc
  · intro he
    have hc := congrArg (fun a : String => a.toList[0]?) he
    dsimp only [Tile.Construction.Labels.DRPString.portLabel] at hc ⊢
    simpa [String.toList_append] using hc

theorem relabel_drp_zm_ne_port (t : TileAt) :
    (relabel "DRP" t).2 zm ≠ some Tile.Construction.Labels.DRPString.portLabel := by
  intro he
  change (t.2 zm).map (prefixLabel "DRP") = some Tile.Construction.Labels.DRPString.portLabel at he
  cases hx : t.2 zm with
  | none => simp [hx] at he
  | some g =>
    simp only [hx, Option.map_some, Option.some.injEq] at he
    exact drp_prefix_ne_port g he

theorem keyedRoute_zm_launch_free (p : Bool) (ox y : Int) (n : Nat) :
    ∀ t ∈ keyedRoute p ox y n Tile.Construction.Labels.DRPString.portLabel,
      t.2 zm ≠ some Tile.Construction.Labels.DRPString.portLabel := by
  intro t ht
  unfold keyedRoute at ht
  obtain ⟨ti, hti, rfl⟩ := List.mem_map.mp ht
  dsimp only
  split_ifs <;> intro he
  all_goals
    apply relabel_drp_zm_ne_port _
    simpa [withFace, zm, zp] using he

theorem private_pass_zm_launch_free :
    ∀ t ∈ passTiles Tile.Construction.FrameZero.Words.privateWord
      (Tile.Construction.FrameZero.Drop.sourceOrigin Tile.Construction.FrameZero.Words.privateWord)
          0
      Tile.Construction.Labels.DRPString.portLabel,
      t.2 zm ≠ some Tile.Construction.Labels.DRPString.portLabel := by
  intro t ht
  simp only [passTiles, List.mem_append] at ht
  rcases ht with hs | hr
  · obtain ⟨bi, hbi, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
    exact relabel_drp_zm_ne_port _
  · exact keyedRoute_zm_launch_free false _ _ _ t hr

theorem old_faces (s : State) : ∀ t ∈ Tile.Construction.FrameZero.Drop.oldTiles,
    t.2 zm ≠ some (query s) := by
  have hc : cleanList s ((passTiles Tile.Construction.FrameZero.Words.oldWord
      (Tile.Construction.FrameZero.Drop.sourceOrigin Tile.Construction.FrameZero.Words.oldWord) 0
      (Tile.Construction.Labels.DRPString.oldLaunch false)).map
          (relabel7 (Tile.Construction.Labels.DRPString.oldLaunch false))) := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact relabel7_clean s _ (old_launch_ne s) u
  have hw := Tile.Construction.FrameZero.Drop.old_writer_eq
  simp only [writer, shear] at hw
  have h := shearAux_clean s 0 _ none [] Tile.Construction.FrameZero.Drop.oldTiles hc
    (by simp [cleanList]) hw
  intro t ht
  exact h t ht

theorem private_faces (s : State) :
    ∀ t ∈ Tile.Construction.FrameZero.Drop.privateTiles, t.2 zm ≠ some (query s) := by
  have hc : cleanList s ((passTiles Tile.Construction.FrameZero.Words.privateWord
      (Tile.Construction.FrameZero.Drop.sourceOrigin Tile.Construction.FrameZero.Words.privateWord)
          0
      Tile.Construction.Labels.DRPString.portLabel).map (relabel7
          Tile.Construction.Labels.DRPString.portLabel)) := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact relabel7_clean_of_launch_free s _ u
      (private_pass_zm_launch_free u hu)
  have hw := Tile.Construction.FrameZero.Drop.writer_output_eq
    Tile.Construction.FrameZero.Words.privateWord
    (Tile.Construction.FrameZero.Drop.sourceOrigin Tile.Construction.FrameZero.Words.privateWord) 0
    Tile.Construction.Labels.DRPString.portLabel
  change writer Tile.Construction.FrameZero.Words.privateWord
    (Tile.Construction.FrameZero.Drop.sourceOrigin Tile.Construction.FrameZero.Words.privateWord) 0
    Tile.Construction.Labels.DRPString.portLabel = some
        Tile.Construction.FrameZero.Drop.privateRawTiles at hw
  simp only [writer, shear] at hw
  have hraw := shearAux_clean s 0 _ none [] Tile.Construction.FrameZero.Drop.privateRawTiles hc
    (by simp [cleanList]) hw
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  intro he
  change (u.2 zm).map (fun l => if l = Tile.Construction.Labels.DRPString.portLabel then l
    else "DRP7_Q6SER_PRIVATE:" ++ l) = some (query s) at he
  cases hf : u.2 zm with
  | none => simp [hf] at he
  | some l =>
    simp only [hf, Option.map_some, Option.some.injEq] at he
    split_ifs at he with hl
    · exact hraw u hu (by rw [hf, he])
    · have hc0 := congrArg (fun a : String => a.toList[0]?) he
      dsimp only [query, Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.northPortSpell,
          Tile.Construction.Prefix.Spelling.northBase] at hc0 ⊢
      simpa [String.toList_append] using hc0

theorem old_lo3_empty (s : State) :
    Tile.Construction.FrameZero.Drop.oldFamily.fibre zm (some (query s)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨q, hq⟩ := (Tile.Construction.FrameZero.Drop.mem_old_stock t).mp hs
  exact old_faces s (q, t) hq hf

theorem private_lo3_empty (s : State) :
    Tile.Construction.FrameZero.Drop.privateFamily.fibre zm (some (query s)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨q, hq⟩ := (Tile.Construction.FrameZero.Drop.mem_private_stock t).mp hs
  exact private_faces s (q, t) hq hf

theorem drop_lo3_empty (s : State) :
    Tile.Construction.FrameZero.Drop.family.fibre zm (some (query s)) = ∅ := by
  simp [Tile.Construction.FrameZero.Drop.family, Tile.Construction.Family.Family.fibre_union,
    old_lo3_empty, private_lo3_empty]

end Tile.Construction.FrameZero.Lo3Drop



end

-- source: Tile.Construction.FrameZero.Lo3Core
section

set_option autoImplicit false

set_option linter.unnecessarySimpa false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.FrameZero.Lo3

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

theorem q6_name_prefix (s : State) : ∃ tail, (sourceName s).toList = 'Q' :: tail := by
  cases s <;> (dsimp only [sourceName]; simp [String.toList_append])

theorem probe_name_prefix (s : Tile.Construction.Prefix.ProbeState.State) :
    ∃ tail, (Tile.Construction.Prefix.ProbeState.sourceName s).toList = 'P' :: tail := by
  cases s <;> (dsimp only [Tile.Construction.Prefix.ProbeState.sourceName]; simp
                  [String.toList_append])

/-- PROBE's source names separate even the north-LO constructor from Q6SER. -/
theorem probe_label_ne_lo3 (l : Tile.Construction.Prefix.ProbeReader.Label) (s : State) :
    Tile.Construction.Prefix.ProbeReader.labelSpell l ≠ labelSpell (.north (.lo true s 3)) := by
  intro he
  cases l with
  | north n =>
    cases n with
    | lo p s' i =>
      obtain ⟨qs,hq⟩ := q6_name_prefix s
      obtain ⟨ps,hp⟩ := probe_name_prefix s'
      cases p <;>
        (have hc := congrArg (fun a : String => a.toList[34]?) he
         dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
             Tile.Construction.Prefix.ProbeReader.northPortSpell,
             Tile.Construction.Prefix.ProbeReader.northBase,
             Tile.Construction.Prefix.ProbeReader.stateSpell,
             Tile.Construction.Prefix.ProbeReader.paritySpell, labelSpell, northPortSpell,
             northBase, stateSpell, paritySpell] at hc ⊢
         simpa [String.toList_append, hq, hp] using hc)
    | _ =>
      first
        | (have hc := congrArg (fun a : String => a.toList[26]?) he
           dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
               Tile.Construction.Prefix.ProbeReader.northPortSpell,
               Tile.Construction.Prefix.ProbeReader.northBase, labelSpell, northPortSpell,
               northBase] at hc ⊢
           simpa [String.toList_append] using hc)
        | (have hc := congrArg (fun a : String => a.toList[27]?) he
           dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
               Tile.Construction.Prefix.ProbeReader.northPortSpell,
               Tile.Construction.Prefix.ProbeReader.northBase, labelSpell, northPortSpell,
               northBase] at hc ⊢
           simpa [String.toList_append] using hc)
  | guide p s' port =>
    cases port <;>
      (have hc := congrArg (fun a : String => a.toList[7]?) he
       dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
           Tile.Construction.Prefix.ProbeReader.guidePortSpell, labelSpell, northPortSpell,
           northBase] at hc ⊢
       simpa [String.toList_append] using hc)
  | resetStart p k =>
    have hc := congrArg (fun a : String => a.toList[7]?) he
    dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell, labelSpell, northPortSpell,
        northBase] at hc ⊢
    simpa [String.toList_append] using hc

/-- Side-zero repair preserves the downward face, so PROBE supplies no LO3 receiver. -/
theorem probe_station_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  have he : (Tile.Construction.FrameZero.Probe.stationFamily.gen i) zm =
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) zm := by
    change Tile.Construction.FrameZero.Probe.repair _ zm = _
    unfold Tile.Construction.FrameZero.Probe.repair
    split <;> simp [Tile.Construction.Prefix.InventoryRepair.sideZeroFork, zm, yp]
  rw [he]
  intro hf
  change (Tile.Construction.Prefix.ProbeFamily.stationTile i zm).map
    Tile.Construction.Prefix.ProbeReader.labelSpell = _ at hf
  obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp hf
  exact probe_label_ne_lo3 l s hl

theorem probe_reset_port_ne_lo3 (p : Tile.Construction.Prefix.ProbeResetLN.Port)
    (s : State) :
    Tile.Construction.Prefix.ProbeResetLN.spell p ≠ labelSpell (.north (.lo true s 3)) := by
  cases p with
  | launch p => exact probe_label_ne_lo3 (.north (.lo (!p) .head 3)) s
  | _ =>
    intro he
    have hc := congrArg (fun a : String => a.toList[7]?) he
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell, labelSpell, northPortSpell, northBase]
        at hc ⊢
    simpa [String.toList_append] using hc

/-- All retained reset roles use reset ports or the separate PROBE launch. -/
theorem probe_reset_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  obtain ⟨r,_,rfl⟩ := (Tile.Construction.FrameZero.Probe.mem_reset_stock t).mp ht
  intro hf
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces r zm).map
    Tile.Construction.Prefix.ProbeResetLN.spell = _ at hf
  obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp hf
  exact probe_reset_port_ne_lo3 l s hl

theorem seal_port_ne_lo3 (p : Tile.Construction.Prefix.SealLN.Port) (s : State) :
    Tile.Construction.Prefix.SealLN.spell p ≠ labelSpell (.north (.lo true s 3)) := by
  cases p with
  | launch => exact probe_label_ne_lo3 (.north (.lo false .head 3)) s
  | _ =>
    intro he
    have hc := congrArg (fun a : String => a.toList[7]?) he
    dsimp only [Tile.Construction.Prefix.SealLN.spell, Tile.Construction.Prefix.SealLN.oddNamespace,
        Tile.Construction.Prefix.WorkingReset.resetEntry,
        Tile.Construction.Prefix.WorkingReset.returnExit, labelSpell, northPortSpell, northBase]
        at hc ⊢
    simpa [String.toList_append] using hc

/-- Seal roles use a private namespace and PROBE's source launch, never Q6SER LO3. -/
theorem seal_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.SealLN.family.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  obtain ⟨r,rfl⟩ := (Tile.Construction.Prefix.SealLN.mem_stock_iff t).mp ht
  intro hf
  change (Tile.Construction.Prefix.SealLN.typedFaces r zm).map
      Tile.Construction.Prefix.SealLN.spell = _ at hf
  obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp hf
  exact seal_port_ne_lo3 l s hl

theorem return_port_ne_lo3 (p : Tile.Construction.Prefix.Return.Port) (s : State) :
    Tile.Construction.Prefix.Return.spell p ≠ labelSpell (.north (.lo true s 3)) := by
  intro he
  have hc := congrArg (fun a : String => a.toList[7]?) he
  cases p <;> (dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab, labelSpell, northPortSpell, northBase]
                  at hc ⊢; simpa [String.toList_append] using hc)

/-- Periodic-return constructor ports are separated by their return namespace. -/
theorem return_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Return.family.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  change t ∈ Tile.Construction.Prefix.Return.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock] at ht
  obtain ⟨r,rfl⟩ := (Tile.Construction.Prefix.Return.mem_stock_iff t).mp ht
  intro hf
  change (Tile.Construction.Prefix.Return.typedFaces r zm).map
      Tile.Construction.Prefix.Return.spell = _ at hf
  obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp hf
  exact return_port_ne_lo3 l s hl

theorem namespace_reset_ne_lo3 (l : String) (s : State) :
    Tile.Construction.Prefix.WorkingReset.namespaceReset l ≠
        labelSpell (.north (.lo true s 3)) := by
  intro he
  have hc := congrArg (fun a : String => a.toList[7]?) he
  dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset, labelSpell, northPortSpell,
      northBase] at hc ⊢
  simpa [String.toList_append] using hc

theorem reset_first_ne_lo3 (p : Tile.Construction.Prefix.Stitch.ResetPhase) (s : State) :
    Tile.Construction.Prefix.WorkingReset.firstLabel p ≠ labelSpell (.north (.lo true s 3)) := by
  cases p <;> first
    | exact namespace_reset_ne_lo3 _ s
    | (intro he
       have hc := congrArg (fun a : String => a.toList[7]?) he
       dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
           Tile.Construction.Prefix.WorkingReset.resetEntry, labelSpell, northPortSpell, northBase]
           at hc ⊢
       simpa [String.toList_append] using hc)

theorem reset_final_ne_lo3 (p : Tile.Construction.Prefix.Stitch.ResetPhase) (s : State) :
    Tile.Construction.Prefix.WorkingReset.finalLabel p ≠ labelSpell (.north (.lo true s 3)) := by
  cases p <;> first
    | exact namespace_reset_ne_lo3 _ s
    | (intro he
       have hc := congrArg (fun a : String => a.toList[7]?) he
       dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
           Tile.Construction.Prefix.WorkingReset.returnEntry, labelSpell, northPortSpell, northBase]
           at hc ⊢
       simpa [String.toList_append] using hc)

/-- Arbitrary working-reset positions are excluded without inspecting a path index. -/
theorem reset_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.WorkingReset.family.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  change t ∈ Tile.Construction.Prefix.WorkingReset.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨r,hr⟩ := ht
  change Tile.Construction.Prefix.WorkingReset.faces r = t at hr
  subst t
  intro hf
  rcases r with ⟨p,i⟩ | b
  · dsimp only [Tile.Construction.Prefix.WorkingReset.faces,
      Tile.Construction.Prefix.WorkingReset.resetTile] at hf
    split_ifs at hf <;> simp only [Option.some.injEq, reduceCtorEq] at hf
    all_goals first
      | exact reset_first_ne_lo3 _ s hf
      | exact namespace_reset_ne_lo3 _ s hf
      | exact reset_final_ne_lo3 _ s hf
  · change Tile.Construction.Prefix.WorkingReset.resetFork b zm = _ at hf
    cases b <;> (dsimp only [Tile.Construction.Prefix.WorkingReset.resetFork] at hf; simp
                    [zm, Tile.Construction.Prefix.Return.zm, Tile.Construction.Prefix.Return.xp,
                    Tile.Construction.Prefix.Return.zp] at hf)
    all_goals exact reset_first_ne_lo3 _ s hf

theorem leg_port_ne_lo3 (p : Tile.Construction.Labels.LegSource.Label) (s : State) :
    Tile.Construction.Labels.LegSource.spell p ≠ labelSpell (.north (.lo true s 3)) := by
  intro he
  have hc := congrArg (fun a : String => a.toList[4]?) he
  cases p <;> (dsimp only [Tile.Construction.Labels.LegSource.spell, labelSpell, northPortSpell,
                  northBase] at hc; simp [String.toList_append] at hc)
  case flow b => cases b <;> (dsimp only [Tile.Construction.Labels.LegSource.spell] at hc; simp
                              at hc)

theorem leg_no_lo3 (r : Tile.Construction.Labels.LegSource.Role) (s : State) :
    Tile.Construction.Labels.LegSource.tile r zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  intro hf
  obtain ⟨l,hl⟩ := Tile.Construction.Labels.LegSource.tile_face r zm _ hf
  exact leg_port_ne_lo3 l s hl.symm

/-- Seed support and controller labels belong to LEG; both singleton roots
have blank downward faces. The source shape list is never enumerated. -/
theorem seed_no_lo3 (s : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Seed.family.stock) :
    t zm ≠ some (labelSpell (.north (.lo true s 3))) := by
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r,_,_,rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock t).mp hs
    exact leg_no_lo3 r s
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r,_,rfl⟩ := hc
    exact leg_no_lo3 r s
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst t
    simp [Tile.Construction.FrameZero.Seed.predecessorTile,
        Tile.Construction.Family.FamiliesSmall.mk, zm, xm, xp, ym, yp, zp]
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst t
    simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk, zm,
        xm, xp, ym, yp, zp]

end Tile.Construction.FrameZero.Lo3



end

-- source: Tile.Construction.FrameZero.Lo3
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Lo3

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- The unframed source union has exactly the odd station's LU receiver at LO3.
This is unconditional in both the source state and the arbitrary read bit. -/
theorem base_lo3_fibre (s : State) (b : Bool) :
    Z10BStructural.base.fibre zm (some (labelSpell (.north (.lo true s 3)))) =
      {physicalSpell (readerTile true s b .lu)} := by
  apply Finset.ext
  intro t
  rw [Tile.Construction.Family.Family.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    rcases (Z10BStructural.mem_base_stock t).mp ht with hs | hd | hc
    · exact False.elim (seed_no_lo3 s t hs hf)
    · have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨hd,hf⟩
      rw [Tile.Construction.FrameZero.Lo3Drop.drop_lo3_empty s] at hm
      exact False.elim (Finset.notMem_empty t hm)
    · rcases (Tile.Construction.FrameZero.Core.mem_core_stock t).mp hc with
        ho | hr | hret | hseal | hp | hpr
      · have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨ho,hf⟩
        rw [Tile.Construction.Prefix.StringLo3.string_lo3_fibre s b] at hm
        exact Finset.mem_singleton.mp hm
      · exact False.elim (reset_no_lo3 s t hr hf)
      · exact False.elim (return_no_lo3 s t hret hf)
      · exact False.elim (seal_no_lo3 s t hseal hf)
      · exact False.elim (probe_station_no_lo3 s t hp hf)
      · exact False.elim (probe_reset_no_lo3 s t hpr hf)
  · rintro rfl
    have hm : physicalSpell (readerTile true s b .lu) ∈
        Tile.Construction.Prefix.OddFamily.stringFamily.fibre zm
          (some (labelSpell (.north (.lo true s 3)))) := by
      rw [Tile.Construction.Prefix.StringLo3.string_lo3_fibre s b]
      exact Finset.mem_singleton_self _
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    exact ⟨(Z10BStructural.mem_base_stock _).mpr
      (Or.inr (Or.inr ((Tile.Construction.FrameZero.Core.mem_core_stock _).mpr (Or.inl ht)))),hf⟩

end Tile.Construction.FrameZero.Lo3



end

-- source: Tile.Construction.Prefix.Lo3PrefixDecrementAbsorption
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Lo3PrefixDecrementAbsorption

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- The odd replacement key is the HEAD station's LU tile, for either bit. -/
theorem q6d_head_duplicate (b : Bool) :
    Tile.Construction.Family.FamiliesSmall.q6dKeys[1] =
        physicalSpell (readerTile true .head b .lu) := by
  cases b <;> decide +kernel

end Tile.Construction.Prefix.Lo3PrefixDecrementAbsorption



end

-- source: Tile.Construction.Family.AlphabetPresenter
section

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.RootedNative (seedClosure seedLabel drpLabel XLabel NoStartIn)

open Tile.Construction.Seed.ClosureZLabels (ZLabel)

theorem prefix_append_str (p r : String) : p.toList <+: (p ++ r).toList := by
  rw [String.toList_append]
  exact List.prefix_append _ _

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft)

end CBP

end Tile.Construction.Family.AlphabetPresenter

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

namespace NP

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

theorem Stem.lit {ℓ : String} (h : Sep ℓ) : Stem ℓ := ⟨ℓ, "", h, by simp⟩

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

/-- **A separated label is never a framed Q6SER port.** -/
theorem Stem.not_port {ℓ : String} (h : Stem ℓ) (k : Fin 4) :
    ℓ ≠ Tile.Construction.Frames.Frozen.label k Tile.Construction.Labels.DRPString.portLabel := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  intro he
  have hp : p.toList <+: (p ++ rest).toList := prefix_append_str _ _
  have hq : Tile.Construction.Labels.DRPString.portLabel.toList <+: (p ++ rest).toList := by
    rw [he]; exact prefix_append_str _ _
  rcases List.prefix_or_prefix_of_prefix hp hq with h' | h'
  · exact h1 h'
  · exact h2 h'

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

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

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

end FLCLft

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

section F

open Tile.Construction.Family.F0TaggedCore

end F

end NP

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Construction.Seed.RootedNative (seedClosure)

end Tile.Construction.Family.AlphabetPresenter

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.RootedNative (seedClosure seedLabel drpLabel XLabel)

open Tile.Construction.Seed.ClosureZLabels (ZLabel)

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end Z10BT

end Tile.Construction.Family.AlphabetPresenter



end

-- source: Tile.Construction.Passes.Out.PresenterParentSafe
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.PresenterParentSafe

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.RootedNative (seedClosure)

open Tile.Construction.Family.AlphabetPresenter (NP.Stem NP.Sep NP.Stem.lit NP.Stem.append NP.Stem.not_port)

section Drop

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.Spelling

theorem OK.none : OK none := fun _ h => by cases h

theorem OK.some {ℓ : String} (h : NP.Stem ℓ) : OK (some ℓ) := fun _ he => by
  cases he; exact h

theorem bridge_stem (g : String) (k : Nat) : NP.Stem (bridgeLabel g k) := by
  unfold bridgeLabel
  repeat (first | exact NP.Stem.lit (by decide) | apply NP.Stem.append)

theorem prefix7_stem (g : String) : NP.Stem (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · rw [show "c43-r1-" ++ "DRP7" ++ ":" = "c43-r1-DRP7:" by decide]
    exact NP.Stem.append (NP.Stem.lit (by decide)) _
  · rw [show "DRP7" ++ ":" = "DRP7:" by decide]
    exact NP.Stem.append (NP.Stem.lit (by decide)) _

theorem ite_bridge_ok (P Q : Prop) [Decidable P] [Decidable Q] (g : String) (n m : Nat) :
    OK (if P then some (bridgeLabel g n) else if Q then some (bridgeLabel g m) else none) := by
  split_ifs
  · exact OK.some (bridge_stem _ _)
  · exact OK.some (bridge_stem _ _)
  · exact OK.none

theorem shearStep_clean (y : Int) (previous : Option TileAt) (rev : List TileAt) (t : TileAt)
    (out : List TileAt) (hr : CleanList rev) (ht : Clean t)
    (ho : shearStep y previous rev t = some out) : CleanList out := by
  cases previous with
  | none =>
    simp only [shearStep, Option.some.injEq] at ho
    subst out
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ht
    · exact hr u hu
  | some old =>
    cases rev with
    | nil =>
      simp only [shearStep, Option.some.injEq] at ho
      subst out
      intro u hu
      rcases List.mem_singleton.mp hu with rfl
      exact ht
    | cons a rest =>
      dsimp only [shearStep] at ho
      split at ho
      · cases ho
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ht
        · exact hr u hu
      · split at ho
        · contradiction
        · rename_i g hg
          split at ho
          · contradiction
          · split at ho
            · contradiction
            · cases ho
              intro u hu
              simp only [List.mem_cons, List.mem_append, List.mem_reverse,
                List.mem_map] at hu
              rcases hu with rfl | ⟨j, hj, rfl⟩ | rfl | hu
              · simp only [Clean, withFace]
                split_ifs <;> first | exact OK.some (bridge_stem _ _) | exact OK.none | exact ht
              · exact ite_bridge_ok _ _ g _ _
              · simp only [Clean, withFace]
                split_ifs <;> first | exact OK.some (bridge_stem _ _) | exact OK.none |
                  exact hr a (by simp)
              · exact hr u (by simp [hu])

theorem shearAux_clean (y : Int) (ts : List TileAt) (previous : Option TileAt)
    (rev out : List TileAt) (ht : CleanList ts) (hr : CleanList rev)
    (ho : shearAux y previous rev ts = some out) : CleanList out := by
  induction ts generalizing previous rev out with
  | nil =>
    simp only [shearAux, Option.some.injEq] at ho
    subst out
    intro u hu
    exact hr u (List.mem_reverse.mp hu)
  | cons t ts ih =>
    simp only [shearAux] at ho
    cases hs : shearStep y previous rev t with
    | none => simp [hs] at ho
    | some next =>
      simp only [hs, Option.bind_some] at ho
      exact ih (some t) next out
        (fun u hu => ht u (by simp [hu]))
        (shearStep_clean y previous rev t next hr (ht t (by simp)) hs) ho

theorem drp_prefix_ne_port (g : String) : prefixLabel "DRP" g ≠
    Tile.Construction.Labels.DRPString.portLabel := by
  unfold prefixLabel
  split_ifs
  · intro he
    have hc := congrArg (fun a : String => a.toList[7]?) he
    simpa [Tile.Construction.Labels.DRPString.portLabel, String.toList_append] using hc
  · intro he
    have hc := congrArg (fun a : String => a.toList[0]?) he
    simpa [Tile.Construction.Labels.DRPString.portLabel, String.toList_append] using hc

theorem relabel_drp_zm_ne_port (t : TileAt) :
    (relabel "DRP" t).2 zm ≠ some Tile.Construction.Labels.DRPString.portLabel := by
  intro he
  change (t.2 zm).map (prefixLabel "DRP") = some Tile.Construction.Labels.DRPString.portLabel at he
  cases hx : t.2 zm with
  | none => simp [hx] at he
  | some g =>
    simp only [hx, Option.map_some, Option.some.injEq] at he
    exact drp_prefix_ne_port g he

/-- The source keyed route puts the launch on `+z` only. -/
theorem keyedRoute_zm_free (p : Bool) (ox y : Int) (n : Nat) :
    ∀ t ∈ keyedRoute p ox y n Tile.Construction.Labels.DRPString.portLabel, t.2 zm ≠
        some Tile.Construction.Labels.DRPString.portLabel := by
  intro t ht
  unfold keyedRoute at ht
  obtain ⟨ti, hti, rfl⟩ := List.mem_map.mp ht
  dsimp only
  split_ifs <;> intro he
  all_goals
    apply relabel_drp_zm_ne_port _
    simpa [withFace, zm, zp] using he

/-- **The private writer's source pass never has the launch on `−z`.** -/
theorem private_pass_zm_free (bits : List Bool) (ox y : Int) :
    ∀ t ∈ passTiles bits ox y Tile.Construction.Labels.DRPString.portLabel, t.2 zm ≠
        some Tile.Construction.Labels.DRPString.portLabel := by
  intro t ht
  simp only [passTiles, List.mem_append] at ht
  rcases ht with hs | hr
  · obtain ⟨bi, hbi, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
    exact relabel_drp_zm_ne_port _
  · exact keyedRoute_zm_free false _ _ _ t hr

theorem oldLaunch_stem : NP.Stem (Tile.Construction.Labels.DRPString.oldLaunch false) :=
  NP.Stem.lit (by unfold Tile.Construction.Labels.DRPString.oldLaunch; decide)

theorem relabel7_clean (launch : String) (hl : NP.Stem launch) (t : TileAt) :
    Clean (relabel7 launch t) := by
  intro ℓ he
  change (t.2 zm).map (fun l => if l = launch then l else prefixLabel "DRP7" l) = some ℓ at he
  cases hx : t.2 zm with
  | none => simp [hx] at he
  | some g =>
    simp only [hx, Option.map_some, Option.some.injEq] at he
    split_ifs at he with hg
    · subst he; rw [hg]; exact hl
    · subst he; exact prefix7_stem g

theorem relabel7_clean_of_free (launch : String) (t : TileAt) (hfree : t.2 zm ≠ some launch) :
    Clean (relabel7 launch t) := by
  intro ℓ he
  change (t.2 zm).map (fun l => if l = launch then l else prefixLabel "DRP7" l) = some ℓ at he
  cases hx : t.2 zm with
  | none => simp [hx] at he
  | some g =>
    simp only [hx, Option.map_some, Option.some.injEq] at he
    split_ifs at he with hg
    · exact absurd (hg ▸ hx) hfree
    · subst he; exact prefix7_stem g

/-- **Old (B0) DROP7 writer**: every `−z` label is port-separated. -/
theorem old_clean : CleanList Tile.Construction.FrameZero.Drop.oldTiles := by
  have hw := Tile.Construction.FrameZero.Drop.old_writer_eq
  simp only [writer, shear] at hw
  refine shearAux_clean 0 _ none [] _ ?_ (fun u hu => by simp at hu) hw
  intro t ht
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
  exact relabel7_clean _ oldLaunch_stem u

/-- **Private (Q6SER) DROP7 writer**: every `−z` label is port-separated. -/
theorem private_clean : CleanList Tile.Construction.FrameZero.Drop.privateTiles := by
  have hw := Tile.Construction.FrameZero.Drop.writer_output_eq
    Tile.Construction.FrameZero.Words.privateWord
    (Tile.Construction.FrameZero.Drop.sourceOrigin Tile.Construction.FrameZero.Words.privateWord) 0
    Tile.Construction.Labels.DRPString.portLabel
  change writer Tile.Construction.FrameZero.Words.privateWord
    (Tile.Construction.FrameZero.Drop.sourceOrigin Tile.Construction.FrameZero.Words.privateWord) 0
    Tile.Construction.Labels.DRPString.portLabel = some
        Tile.Construction.FrameZero.Drop.privateRawTiles at hw
  simp only [writer, shear] at hw
  have hraw := shearAux_clean 0 _ none [] Tile.Construction.FrameZero.Drop.privateRawTiles
    (by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact relabel7_clean_of_free _ u (private_pass_zm_free _ _ _ u hu))
    (fun u hu => by simp at hu) hw
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  intro ℓ he
  change (u.2 zm).map (fun l => if l = Tile.Construction.Labels.DRPString.portLabel then l
    else "DRP7_Q6SER_PRIVATE:" ++ l) = some ℓ at he
  cases hf : u.2 zm with
  | none => simp [hf] at he
  | some l =>
    simp only [hf, Option.map_some, Option.some.injEq] at he
    split_ifs at he with hl
    · exfalso
      have hs := hraw u hu l hf
      exact NP.Stem.not_port hs 0 (by rw [hl]; simp)
    · subst he
      exact NP.Stem.append (NP.Stem.lit (by decide)) _

/-- **DROP7 `−z` grammar**: every `−z` label of a DROP7 source tile is port-separated. -/
theorem drop_zDown_stem (s : PhysicalTile 3 String)
    (hs : s ∈ Tile.Construction.FrameZero.Drop.family.stock)
    (ℓ : String) (h : s zm = some ℓ) : NP.Stem ℓ := by
  rw [Tile.Construction.FrameZero.Drop.family_stock, Finset.mem_union] at hs
  rcases hs with hs | hs
  · obtain ⟨q, hq⟩ := (Tile.Construction.FrameZero.Drop.mem_old_stock s).mp hs
    exact old_clean _ hq ℓ h
  · obtain ⟨q, hq⟩ := (Tile.Construction.FrameZero.Drop.mem_private_stock s).mp hs
    exact private_clean _ hq ℓ h

end Drop

end Tile.Construction.Passes.Out.PresenterParentSafe



end

-- source: Tile.Construction.Prefix.ReaderCensus
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderCensus

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Labels.Inventory (r5Inventory Fam)

open Tile.Construction.Family.AlphabetPresenter (NoZFace)

open Tile.Construction.Family.AlphabetPresenter.NP (Stem Sep)

/-- Frames turn about the `z` axis. -/
theorem rot_zm (j : Fin 4) : (Tile.Construction.Family.FrameAction.dirPerm
    (Tile.Construction.Native.QT.rhoPow j.val)).symm zm = zm := by
  fin_cases j <;> rfl

theorem EndsBr.app {a b : String} (h : EndsBr b) : EndsBr (a ++ b) := by
  unfold EndsBr at *
  rw [String.toList_append, List.getLast?_append, h]
  rfl

theorem portLabel_endsBr : EndsBr Tile.Construction.Labels.DRPString.portLabel := by decide

theorem label_last (k : Fin 4) (a : String) :
    (Tile.Construction.Frames.Frozen.label k a).toList.getLast? =
      (Tile.Construction.Frames.Frozen.suffix k).toList.getLast?.or a.toList.getLast? := by
  rw [Tile.Construction.Frames.Frozen.label, String.toList_append, List.getLast?_append]

/-- **Frame separation.**  Two framed labels whose sources end in `]` agree only in one frame
and with one source: the last character of a framed label is the frame digit or `]`. -/
theorem cross {k j : Fin 4} {a b : String} (ha : EndsBr a) (hb : EndsBr b)
    (h : Tile.Construction.Frames.Frozen.label k a = Tile.Construction.Frames.Frozen.label j b) :
        k = j ∧ a = b := by
  by_cases hkj : k = j
  · subst hkj
    exact ⟨rfl, Tile.Construction.Frames.Frozen.label_injective k h⟩
  · exfalso
    have hl := congrArg (fun s : String => s.toList.getLast?) h
    simp only [label_last] at hl
    unfold EndsBr at ha hb
    rw [ha, hb] at hl
    revert hl hkj
    fin_cases k <;> fin_cases j <;> decide

/-- `portLabel` is the structural odd HEAD `lo3` spelling. -/
theorem port_spell : Tile.Construction.Labels.DRPString.portLabel =
    Tile.Construction.Prefix.Spelling.labelSpell (.north (.lo true .head 3)) := by
  decide

section Race

open Tile.Construction.Race.Race55Source

end Race

section Ret

open Tile.Construction.Return.Source

end Ret

section Z10B

theorem leg_stem (l : Tile.Construction.Labels.LegSource.Label) :
    Stem (Tile.Construction.Labels.LegSource.spell l) := by
  cases
      l <;> (try (rename_i b; cases
              b)) <;> simp only [Tile.Construction.Labels.LegSource.spell] <;> ((
                                                                                   repeat (first | exact Tile.Construction.Family.AlphabetPresenter.NP.Stem.lit
                                                                                                     (by decide) |
                                                                                       apply Tile.Construction.Family.AlphabetPresenter.NP.Stem.append)))

theorem root_stem : Stem Tile.Construction.FrameZero.Seed.privateRootGlue := by
  (dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]; try simp only [])
  ((
      repeat (first | exact Tile.Construction.Family.AlphabetPresenter.NP.Stem.lit
                        (by decide) |
          apply Tile.Construction.Family.AlphabetPresenter.NP.Stem.append)))

/-- The seed block: LEG word ports and the private DROP7 root glue, on every face. -/
theorem seed_stem (τ : PhysicalTile 3 String) (ht : τ ∈
    Tile.Construction.FrameZero.Seed.family.stock)
    (e : Direction 3) (l : String) (hl : τ e = some l) : Stem l := by
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      Stem l := by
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

theorem q6_label_e (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    EndsBr (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north g =>
    cases g <;> (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
                    Tile.Construction.Prefix.Spelling.northPortSpell,
                    Tile.Construction.Prefix.Spelling.northBase]; try simp only []) <;> ((repeat (first | decide | apply EndsBr.app | (split <;> decide))))
  | guide a b port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
                    Tile.Construction.Prefix.Spelling.guidePortSpell]; try
                    simp only []) <;> ((repeat (first | decide | apply EndsBr.app | (split <;> decide))))
  | _ => (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]; try
          simp only []) <;> ((repeat (first | decide | apply EndsBr.app | (split <;> decide))))

theorem probe_label_e (l : Tile.Construction.Prefix.ProbeReader.Label) :
    EndsBr (Tile.Construction.Prefix.ProbeReader.labelSpell l) := by
  cases l with
  | north g =>
    cases g <;> (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
                    Tile.Construction.Prefix.ProbeReader.northPortSpell,
                    Tile.Construction.Prefix.ProbeReader.northBase]; try
                    simp only []) <;> ((repeat (first | decide | apply EndsBr.app | (split <;> decide))))
  | guide a b port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
                    Tile.Construction.Prefix.ProbeReader.guidePortSpell]; try
                    simp only []) <;> ((repeat (first | decide | apply EndsBr.app | (split <;> decide))))
  | _ => (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell]; try
          simp only []) <;> ((repeat (first | decide | apply EndsBr.app | (split <;> decide))))

theorem reset_namespace_e (l : String) :
    EndsBr (Tile.Construction.Prefix.WorkingReset.namespaceReset l) := by
  (dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]; try simp only [])
  ((repeat (first | decide | apply EndsBr.app | (split <;> decide))))

theorem reset_first_e (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    EndsBr (Tile.Construction.Prefix.WorkingReset.firstLabel a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
                  Tile.Construction.Prefix.WorkingReset.resetEntry,
                  Tile.Construction.Prefix.WorkingReset.namespaceReset]; try
                  simp only []) <;> ((repeat (first | decide | apply EndsBr.app | (split <;> decide))))

theorem reset_final_e (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    EndsBr (Tile.Construction.Prefix.WorkingReset.finalLabel a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
                  Tile.Construction.Prefix.WorkingReset.returnEntry,
                  Tile.Construction.Prefix.WorkingReset.namespaceReset]; try
                  simp only []) <;> ((repeat (first | decide | apply EndsBr.app | (split <;> decide))))

theorem reset_edge_e (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) :
    EndsBr (Tile.Construction.Prefix.WorkingReset.edge a k) := by
  (dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]; try simp only [])
  ((repeat (first | decide | apply EndsBr.app | (split <;> decide))))

theorem reset_role_e (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : EndsBr l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_e _
      | with_reducible exact reset_final_e _
      | with_reducible exact reset_edge_e _ _
  | inr b =>
    cases b <;>
      simp only [Tile.Construction.Prefix.WorkingReset.faces,
          Tile.Construction.Prefix.WorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_e _
      | with_reducible exact reset_namespace_e _

theorem return_port_e (a : Tile.Construction.Prefix.Return.Port) :
    EndsBr (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab]; try simp only []) <;> ((repeat (first | decide | apply EndsBr.app | (split <;> decide))))

theorem probe_reset_port_e (a : Tile.Construction.Prefix.ProbeResetLN.Port) :
    EndsBr (Tile.Construction.Prefix.ProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_label_e (.north (.lo (!b) .head 3))
  | _ => (dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]; try simp only []); ((repeat (first | decide | apply EndsBr.app | (split <;> decide))))

theorem seal_port_e (a : Tile.Construction.Prefix.SealLN.Port) :
    EndsBr (Tile.Construction.Prefix.SealLN.spell a) := by
  cases a with
  | launch => exact probe_label_e (.north (.lo false .head 3))
  | _ => (dsimp only [Tile.Construction.Prefix.SealLN.spell,
          Tile.Construction.Prefix.SealLN.oddNamespace,
          Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]; try simp only []); ((repeat (first | decide | apply EndsBr.app | (split <;> decide))))

/-- The six core components: every `−z` label ends in `]`.  The PROBE side-zero repair keeps
`−z`. -/
theorem core_e (i : Tile.Construction.FrameZero.Core.coreFamily.Index) (l : String)
    (h : Tile.Construction.FrameZero.Core.coreFamily.gen i zm = some l) : EndsBr l := by
  rcases i with i | i | i | i | i | i
  · change (Tile.Construction.Prefix.OddFamily.stationTile i zm).map
      Tile.Construction.Prefix.Spelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact q6_label_e m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i zm = some l at h
    rw [← hr] at h
    exact reset_role_e r zm l h
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i zm = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r zm).map
        Tile.Construction.Prefix.Return.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_e m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i zm = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r zm).map
        Tile.Construction.Prefix.SealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_e m
  · have he : (Tile.Construction.FrameZero.Probe.stationFamily.gen i) zm =
        (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) zm := by
      change Tile.Construction.FrameZero.Probe.repair _ zm = _
      unfold Tile.Construction.FrameZero.Probe.repair
      split <;> simp [Tile.Construction.Prefix.InventoryRepair.sideZeroFork, zm, yp]
    change (Tile.Construction.FrameZero.Probe.stationFamily.gen i) zm = some l at h
    rw [he] at h
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_label_e a
  · change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val zm).map
      Tile.Construction.Prefix.ProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_reset_port_e m

/-- **Every `−z` label of the Z10B source base is a stem or ends in `]`.** -/
theorem base_good (u : PhysicalTile 3 String) (hu : u ∈
    Tile.Construction.FrameZero.Z10BStructural.base.stock)
    (a : String) (ha : u zm = some a) : Good a := by
  rcases (Tile.Construction.FrameZero.Z10BStructural.mem_base_stock u).mp hu with hs | hd | hc
  · exact Or.inl (seed_stem u hs zm a ha)
  · exact Or.inl (Tile.Construction.Passes.Out.PresenterParentSafe.drop_zDown_stem u hd a ha)
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hc
    exact Or.inr (core_e i a ha)

end Z10B

/-- **Z10B**: a frame-`k` tile with the target on `−z` comes from a source tile receiving
`portLabel` on `−z` in the same frame (`cross`), and that source fibre is the odd HEAD LU. -/
theorem z10b_owns_proof (j k : Fin 4) : Owns j (r5Inventory.family (.z10b k)) := by
  intro t ht he
  change t ∈ (Tile.Construction.Frames.Frozen.family k
      Tile.Construction.FrameZero.Z10BStructural.base).stock at ht
  rw [Tile.Construction.Frames.Frozen.stock_family] at ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  rw [Tile.Construction.Frames.Frozen.tile_apply, rot_zm] at he
  obtain ⟨a, ha, hla⟩ := Option.map_eq_some_iff.mp he
  rcases base_good u hu a ha with hs | hb
  · exact absurd hla ((hs.append (Tile.Construction.Frames.Frozen.suffix k)).not_port j)
  · obtain ⟨rfl, rfl⟩ := cross (b := Tile.Construction.Labels.DRPString.portLabel) hb
      portLabel_endsBr hla
    have hm : u ∈ Tile.Construction.FrameZero.Z10BStructural.base.fibre zm
        (some (Tile.Construction.Prefix.Spelling.labelSpell (.north (.lo true .head 3)))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨hu, by rw [ha, port_spell]⟩
    rw [Tile.Construction.FrameZero.Lo3.base_lo3_fibre .head true, Finset.mem_singleton] at hm
    rw [hm, ← Tile.Construction.Prefix.Lo3PrefixDecrementAbsorption.q6d_head_duplicate true]
    rfl

end Tile.Construction.Prefix.ReaderCensus



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.ReaderCensus in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (xm xp ym yp zm zp) in
open Tile.Construction.Labels.Inventory (r5Inventory Fam) in
open Tile.Construction.Family.AlphabetPresenter (NoZFace) in
open Tile.Construction.Family.AlphabetPresenter.NP (Stem Sep) in
open Tile.Construction.Race.Race55Source in
open Tile.Construction.Return.Source in
theorem solution :
    ∀ (j k : Fin 4),
    Owns j (r5Inventory.family (.z10b k)) :=
  @Tile.Construction.Prefix.ReaderCensus.z10b_owns_proof
end
