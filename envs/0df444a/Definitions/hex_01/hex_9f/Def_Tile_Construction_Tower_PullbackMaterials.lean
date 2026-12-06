-- Prove2me | Definitions.hex_01.hex_9f.Def_Tile_Construction_Tower_PullbackMaterials
-- name    : Tile_Construction_Tower_PullbackMaterials
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:58:48.084511+00:00
-- url     : https://prove2.me/theorems/019f9e1c-13fc-5ab9-b32a-4cf5a08aefbc
-- title:
--   Tile.Construction.Tower.PullbackMaterials
-- statement:
--   # Relations to the source materials -/.
--
--   Definition layer of module `Tile.Construction.Tower.PullbackMaterials` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/PullbackMaterials.lean

import Definitions.hex_0f.hex_de.Def_Tile_Construction_Tower_PullbackAncestry
import Definitions.hex_78.hex_b9.Def_Tile_Construction_Tower_HseKeptMaterials

set_option autoImplicit false

namespace Tile.Construction.Tower.PullbackMaterials

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Tower.BindingReindex Tile.Construction.Tower.DecorationReindex

open Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.RecipeReindex Tile.Construction.Tower.HseKeptMaterials

open Tile.Construction.Tower.PullbackAncestry SourceMaterial

open Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Pullback

variable {Y : (simulator code hcode hseed).State} {B : SourceHistory code hcode hseed Y}
  (src : Family B) (coh : Coherent src)

theorem good_registered (y : B.NonseedOccurrence) {entry : (src y).Q.history.NonseedOccurrence}
    (hentry : (src y).Good ((src y).Q.history.rank entry)) {own : Position 2}
    {source : AuthSource code hcode hseed}
    (r : RegisteredEarlier (src y).Q.ancestry entry own source) :
    (src y).Good ((src y).Q.history.rank r.occurrence) :=
  le_trans (Nat.le_of_lt r.earlier) hentry

/-- A registered earlier writer at a good entry, moved to `B`. -/
def registeredG (y : B.NonseedOccurrence) {entry : (src y).Q.history.NonseedOccurrence}
    (hentry : (src y).Good ((src y).Q.history.rank entry)) {own own' : Position 2}
    {source source' : AuthSource code hcode hseed}
    (r : RegisteredEarlier (src y).Q.ancestry entry own source)
    (hs : AuthSource.reindex (src y).rk source = source') (ho : own = own') :
    RegisteredEarlier (ancG src coh) ((src y).toB entry) own' source' where
  occurrence := (src y).toB r.occurrence
  source_eq := by
    rw [ancG_source,srcB_toB src coh y (good_registered src y hentry r),r.source_eq,hs]
  earlier := by
    rw [(src y).toB_rank (good_registered src y hentry r),(src y).toB_rank hentry]
    exact (src y).hlt _ _ (good_registered src y hentry r) hentry r.earlier
  decoration := Tile.Construction.Tower.HseKeptAncestry.castDecoration (by rw [← hs,owner_reindex])
      ho
    (decoration_reindex (src y).hlook (src y).hlt hentry ((src y).toB_rank hentry)
      r.decoration ((src y).decoration_good hentry r.decoration))

/-- A realized recipe at a good entry, moved to `B`. -/
def realizedG (y : B.NonseedOccurrence) {entry : (src y).Q.history.NonseedOccurrence}
    (hentry : (src y).Good ((src y).Q.history.rank entry)) {own own' : Position 2}
    {T : Stage code} {need : Need} {r : Recipe code hcode hseed T need}
    (rr : Realized (src y).Q.ancestry entry own r) (ho : own = own') :
    Realized (ancG src coh) ((src y).toB entry) own' (Recipe.reindex (src y).rk r) where
  writer source hw :=
    registeredG src coh y hentry
      (rr.writer (r.writer.get (writer_isSome hw)) (Option.some_get _).symm)
      (writer_get_eq hw) ho
  auxiliary source hm :=
    registeredG src coh y hentry
      (rr.auxiliary (choose (aux_exists hm)) (choose_spec (aux_exists hm)).1)
      (choose_spec (aux_exists hm)).2 ho

/-- The entry material of `y`, reindexed from that of `x`. -/
def entryMaterialG (y : B.NonseedOccurrence) {T : Stage code}
    (m : EntryMaterial (src y).Q.ancestry (src y).x T)
    (hst : stage ((src y).Q.ancestry.registration (src y).x).source = some T) :
    EntryMaterial (ancG src coh) y (Stage.reindex (src y).rk T) where
  entry := (src y).toB m.entry
  sameStage := by
    rw [ancG_source,srcB_toB src coh y m.at_or_before,stage_reindex,m.sameStage]
    rfl
  first := by
    rw [ancG_source,srcB_toB src coh y m.at_or_before]
    exact (isEntry_reindex _ _).mpr m.first
  at_or_before := by
    rw [(src y).toB_rank m.at_or_before,(src y).hrank]
    exact (src y).rk_le m.at_or_before (src y).good_x m.at_or_before
  recipe i := castNeed (get_cast_eq' (needs_reindex (src y).rk T) i)
    (Recipe.reindex (src y).rk
      (m.recipe (Fin.cast (congrArg List.length (needs_reindex (src y).rk T)) i)))
  realized i := castRealized (get_cast_eq' (needs_reindex (src y).rk T) i)
    (realizedG src coh y m.at_or_before
      (m.realized (Fin.cast (congrArg List.length (needs_reindex (src y).rk T)) i))
      (owner_reindex _ _).symm)

theorem stageG (y : B.NonseedOccurrence) :
    stage ((ancG src coh).registration y).source =
      (stage ((src y).Q.ancestry.registration (src y).x).source).map
        (Stage.reindex (src y).rk) := by
  rw [ancG_source]
  exact stage_reindex _ _

theorem stage_isSome (y : B.NonseedOccurrence) {T' : Stage code}
    (hT' : stage ((ancG src coh).registration y).source = some T') :
    (stage ((src y).Q.ancestry.registration (src y).x).source).isSome := by
  rw [stageG] at hT'
  cases h : stage ((src y).Q.ancestry.registration (src y).x).source with
  | none => rw [h] at hT'; cases hT'
  | some _ => rfl

def stageOf (y : B.NonseedOccurrence) {T' : Stage code}
    (hT' : stage ((ancG src coh).registration y).source = some T') : Stage code :=
  (stage ((src y).Q.ancestry.registration (src y).x).source).get (stage_isSome src coh y hT')

theorem stageOf_spec (y : B.NonseedOccurrence) {T' : Stage code}
    (hT' : stage ((ancG src coh).registration y).source = some T') :
    stage ((src y).Q.ancestry.registration (src y).x).source = some (stageOf src coh y hT') :=
  (Option.some_get _).symm

theorem stageOf_eq (y : B.NonseedOccurrence) {T' : Stage code}
    (hT' : stage ((ancG src coh).registration y).source = some T') :
    Stage.reindex (src y).rk (stageOf src coh y hT') = T' := by
  have h := hT'
  rw [stageG,stageOf_spec src coh y hT'] at h
  exact Option.some.inj h

def materialsG : AuthenticatedMaterials (ancG src coh) where
  material y T' hT' := castStage (stageOf_eq src coh y hT')
    (entryMaterialG src coh y
      ((src y).Q.materials.material (src y).x _ (stageOf_spec src coh y hT'))
      (stageOf_spec src coh y hT'))

theorem registeredG_rel (y : B.NonseedOccurrence) {entry : (src y).Q.history.NonseedOccurrence}
    (hentry : (src y).Good ((src y).Q.history.rank entry)) {own own' : Position 2}
    {source source' : AuthSource code hcode hseed}
    (r : RegisteredEarlier (src y).Q.ancestry entry own source)
    (hs : AuthSource.reindex (src y).rk source = source') (ho : own = own') :
    CertificateTransport.Registered (src y).rk (src y).toB r
      (registeredG src coh y hentry r hs ho) := by
  refine ⟨rfl,?_,?_⟩
  · rw [← hs]
    exact source_reindex _ _
  · exact Tile.Construction.Tower.HseKeptAncestry.decoration_cast_rel _ _ _ _
      (decoration_reindex_rel (src y).hlook (src y).hlt hentry ((src y).toB_rank hentry) _
        ((src y).decoration_good hentry r.decoration))

theorem realizedG_rel (y : B.NonseedOccurrence) {entry : (src y).Q.history.NonseedOccurrence}
    (hentry : (src y).Good ((src y).Q.history.rank entry)) {own own' : Position 2}
    {T : Stage code} {need : Need} {r : Recipe code hcode hseed T need}
    (rr : Realized (src y).Q.ancestry entry own r) (ho : own = own') :
    CertificateTransport.Realized (src y).rk (src y).toB rr
      (realizedG src coh y hentry rr ho) := by
  unfold CertificateTransport.Realized
  refine ⟨?_,?_,?_,?_⟩
  · rw [Recipe.writer_reindex]
    cases r.writer with
    | none => trivial
    | some s => exact source_reindex _ s
  · rw [Recipe.auxiliary_reindex]
    exact forall₂_map _ _
  · intro oldSource oldWriter newSource newWriter
    have e : r.writer.get (writer_isSome newWriter) = oldSource :=
      Option.some.inj ((Option.some_get _).trans oldWriter)
    exact registered_heq e _ _ (writer_heq rr _ _ e) _
      (registeredG_rel src coh y hentry _ (writer_get_eq newWriter) ho)
  · intro oldSource oldMember
    have newMember : AuthSource.reindex (src y).rk oldSource ∈
        (Recipe.reindex (src y).rk r).auxiliary := by
      rw [Recipe.auxiliary_reindex]
      exact List.mem_map_of_mem oldMember
    refine ⟨AuthSource.reindex (src y).rk oldSource,newMember,?_⟩
    have e : choose (aux_exists newMember) = oldSource :=
      auxiliary_subsingleton r _ (choose_spec (aux_exists newMember)).1 _ oldMember
    exact registered_heq e _ _ (aux_heq rr _ _ e) _
      (registeredG_rel src coh y hentry _ (choose_spec (aux_exists newMember)).2 ho)

theorem entryMaterialG_rel (y : B.NonseedOccurrence) {T : Stage code}
    (m : EntryMaterial (src y).Q.ancestry (src y).x T)
    (hst : stage ((src y).Q.ancestry.registration (src y).x).source = some T) :
    CertificateTransport.Material (src y).rk (src y).toB m (entryMaterialG src coh y m hst) := by
  refine ⟨rfl,needs_reindex _ _,?_⟩
  intro oldIndex newIndex heq
  have e : Fin.cast (congrArg List.length (needs_reindex (src y).rk T)) newIndex = oldIndex :=
    Fin.ext heq
  subst e
  exact (realized_castNeed _ _ _).mpr (realizedG_rel src coh y _ _ _)

theorem material_rel (y : B.NonseedOccurrence) (T : Stage code)
    (hT : stage ((src y).Q.ancestry.registration (src y).x).source = some T) (T' : Stage code)
    (hT' : stage ((ancG src coh).registration y).source = some T') :
    CertificateTransport.Material (src y).rk (src y).toB
        ((src y).Q.materials.material (src y).x T hT)
      ((materialsG src coh).material y T' hT') := by
  change CertificateTransport.Material _ _ _ (castStage _ _)
  rw [material_castStage]
  have e : stageOf src coh y hT' = T :=
    Option.some.inj ((stageOf_spec src coh y hT').symm.trans hT)
  exact material_heq e _ _ (material_heq_self (src y).Q.materials _ e _ _) _
    (entryMaterialG_rel src coh y _ _)

/-- The pulled-back stage exists whenever the source stage does. -/
theorem stage_some (y : B.NonseedOccurrence) {T : Stage code}
    (hT : stage ((src y).Q.ancestry.registration (src y).x).source = some T) :
    stage ((ancG src coh).registration y).source = some (Stage.reindex (src y).rk T) := by
  rw [stageG,hT]
  rfl

end Pullback

end

end Tile.Construction.Tower.PullbackMaterials


