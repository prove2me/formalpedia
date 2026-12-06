-- Prove2me | Definitions.hex_78.hex_b9.Def_Tile_Construction_Tower_HseKeptMaterials
-- name    : Tile_Construction_Tower_HseKeptMaterials
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:47:05.774271+00:00
-- url     : https://prove2.me/theorems/78b9bb6f-1a50-5390-a5fb-7911aca8d86e
-- title:
--   Tile.Construction.Tower.HseKeptMaterials
-- statement:
--   # Generic casts and congruences -/.
--
--   Definition layer of module `Tile.Construction.Tower.HseKeptMaterials` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/HseKeptMaterials.lean

import Definitions.hex_41.hex_72.Def_Tile_Construction_Tower_HseKeptAncestry
import Definitions.hex_20.hex_e5.Def_Tile_Construction_Tower_RecipeReindex

set_option autoImplicit false

namespace Tile.Construction.Tower.HseKeptMaterials

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Tower.KeptHistory Tile.Construction.Tower.BindingReindex

open Tile.Construction.Tower.DecorationReindex Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.RecipeReindex Tile.Construction.Tower.HseKeep

open Tile.Construction.Tower.HseKeptAncestry SourceMaterial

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

theorem get_cast_eq' {α : Type*} {l l' : List α} (e : l' = l) (i : Fin l'.length) :
    l.get (Fin.cast (congrArg List.length e) i) = l'.get i := by
  subst e
  rfl

theorem auxiliary_subsingleton {T : Stage code} {need : Need}
    (r : Recipe code hcode hseed T need) :
    ∀ a ∈ r.auxiliary, ∀ b ∈ r.auxiliary, a = b := by
  intro a ha b hb
  cases r <;> simp_all [Recipe.auxiliary]

theorem forall₂_map (f : ℕ → ℕ) :
    ∀ l : List (AuthSource code hcode hseed),
      List.Forall₂ (SourceTransport.Source f) l (l.map (AuthSource.reindex f))
  | [] => .nil
  | a :: l => .cons (source_reindex f a) (forall₂_map f l)

theorem writer_isSome {f : ℕ → ℕ} {T : Stage code} {need : Need}
    {r : Recipe code hcode hseed T need} {source : AuthSource code hcode hseed}
    (hw : (Recipe.reindex f r).writer = some source) : r.writer.isSome := by
  rw [Recipe.writer_reindex] at hw
  cases h : r.writer with
  | none => rw [h] at hw; cases hw
  | some _ => rfl

theorem writer_get_eq {f : ℕ → ℕ} {T : Stage code} {need : Need}
    {r : Recipe code hcode hseed T need} {source : AuthSource code hcode hseed}
    (hw : (Recipe.reindex f r).writer = some source) :
    AuthSource.reindex f (r.writer.get (writer_isSome hw)) = source := by
  have h := hw
  rw [Recipe.writer_reindex,← Option.some_get (writer_isSome hw)] at h
  exact Option.some.inj h

theorem aux_exists {f : ℕ → ℕ} {T : Stage code} {need : Need}
    {r : Recipe code hcode hseed T need} {source : AuthSource code hcode hseed}
    (hm : source ∈ (Recipe.reindex f r).auxiliary) :
    ∃ s0 ∈ r.auxiliary, AuthSource.reindex f s0 = source := by
  rw [Recipe.auxiliary_reindex] at hm
  exact List.mem_map.mp hm

section Casts

variable {Y : (simulator code hcode hseed).State} {hist : SourceHistory code hcode hseed Y}
  {raw : RawSkeleton hist} {anc : AuthenticatedAncestry raw}

def castNeed {T : Stage code} {n n' : Need} (e : n = n') (r : Recipe code hcode hseed T n) :
    Recipe code hcode hseed T n' := e ▸ r

def castRealized {entry : hist.NonseedOccurrence} {own : Position 2} {T : Stage code}
    {n n' : Need} (e : n = n') {r : Recipe code hcode hseed T n}
    (rr : Realized anc entry own r) : Realized anc entry own (castNeed e r) := by
  subst e
  exact rr

def castStage {y : hist.NonseedOccurrence} {T T' : Stage code} (e : T = T')
    (m : EntryMaterial anc y T) : EntryMaterial anc y T' := e ▸ m

theorem writer_heq {entry : hist.NonseedOccurrence} {own : Position 2} {T : Stage code}
    {need : Need} {r : Recipe code hcode hseed T need} (rr : Realized anc entry own r)
    {s s' : AuthSource code hcode hseed} (hs : r.writer = some s) (hs' : r.writer = some s')
    (e : s = s') : HEq (rr.writer s hs) (rr.writer s' hs') := by
  subst e
  rfl

theorem aux_heq {entry : hist.NonseedOccurrence} {own : Position 2} {T : Stage code}
    {need : Need} {r : Recipe code hcode hseed T need} (rr : Realized anc entry own r)
    {s s' : AuthSource code hcode hseed} (hs : s ∈ r.auxiliary) (hs' : s' ∈ r.auxiliary)
    (e : s = s') : HEq (rr.auxiliary s hs) (rr.auxiliary s' hs') := by
  subst e
  rfl

theorem material_heq_self (m : AuthenticatedMaterials anc) (x : hist.NonseedOccurrence)
    {T T' : Stage code} (e : T = T')
    (h : stage (anc.registration x).source = some T)
    (h' : stage (anc.registration x).source = some T') :
    HEq (m.material x T h) (m.material x T' h') := by
  subst e
  rfl

end Casts

section Relations

variable {X Y : (simulator code hcode hseed).State}
  {old : SourceHistory code hcode hseed X} {new : SourceHistory code hcode hseed Y}
  {rawA : RawSkeleton old} {rawB : RawSkeleton new}
  {ancA : AuthenticatedAncestry rawA} {ancB : AuthenticatedAncestry rawB}
  {f : ℕ → ℕ} {occ : old.NonseedOccurrence → new.NonseedOccurrence}

theorem realized_castNeed {a : old.NonseedOccurrence} {ownA : Position 2}
    {TA : Stage code} {needA : Need} {recipeA : Recipe code hcode hseed TA needA}
    (before : Realized ancA a ownA recipeA)
    {entry : new.NonseedOccurrence} {own : Position 2} {T : Stage code} {n n' : Need}
    (e : n = n') {r : Recipe code hcode hseed T n} (rr : Realized ancB entry own r) :
    CertificateTransport.Realized f occ before (castRealized e rr) ↔
      CertificateTransport.Realized f occ before rr := by
  subst e
  rfl

theorem material_castStage {a : old.NonseedOccurrence} {TA : Stage code}
    (before : EntryMaterial ancA a TA) {y : new.NonseedOccurrence} {T T' : Stage code}
    (e : T = T') (m : EntryMaterial ancB y T) :
    CertificateTransport.Material f occ before (castStage e m) ↔
      CertificateTransport.Material f occ before m := by
  subst e
  rfl

theorem registered_heq {entry : old.NonseedOccurrence} {own : Position 2}
    {s s' : AuthSource code hcode hseed} (e : s = s')
    (b : RegisteredEarlier ancA entry own s) (b' : RegisteredEarlier ancA entry own s')
    (heq : HEq b b') {entry' : new.NonseedOccurrence} {own' : Position 2}
    {src' : AuthSource code hcode hseed} (a : RegisteredEarlier ancB entry' own' src')
    (h : CertificateTransport.Registered f occ b a) : CertificateTransport.Registered f occ b'
        a := by
  subst e
  obtain rfl := eq_of_heq heq
  exact h

theorem material_heq {x : old.NonseedOccurrence} {T1 T2 : Stage code} (e : T1 = T2)
    (m1 : EntryMaterial ancA x T1) (m2 : EntryMaterial ancA x T2) (heq : HEq m1 m2)
    {y : new.NonseedOccurrence} {T' : Stage code} (n : EntryMaterial ancB y T')
    (h : CertificateTransport.Material f occ m1 n) : CertificateTransport.Material f occ m2 n := by
  subst e
  obtain rfl := eq_of_heq heq
  exact h

end Relations

section Kept

variable {X : (simulator code hcode hseed).State} (cX : SourceCertificate code hcode hseed X)
  (K : KeptHistory cX.history (Keep cX))

/-- A registered earlier writer, moved to its kept image. -/
def registeredH {entry : cX.history.NonseedOccurrence} {own own' : Position 2}
    {source source' : AuthSource code hcode hseed}
    (r : RegisteredEarlier cX.ancestry entry own source) (hentry : Keep cX entry)
    (hown : Dec X own) (hs : AuthSource.reindex (rk cX) source = source') (ho : own = own') :
    RegisteredEarlier (ancH cX K) (K.occ entry hentry) own' source' where
  occurrence := K.occ r.occurrence (registered_keep cX r hown)
  source_eq := by
    rw [ancH_source,K.src_occ,r.source_eq,hs]
  earlier := K.rank_lt (registered_keep cX r hown) hentry r.earlier
  decoration := castDecoration (by rw [← hs,owner_reindex]) ho
    (decoration_reindex (hlook cX K) (hlt cX) (good_keep cX hentry) (K.occ_rank entry hentry)
      r.decoration (decoration_good cX r.decoration))

/-- A realized recipe, moved to the kept entry. -/
def realizedH {entry : cX.history.NonseedOccurrence} {own own' : Position 2} {T : Stage code}
    {need : Need} {r : Recipe code hcode hseed T need}
    (rr : Realized cX.ancestry entry own r) (hentry : Keep cX entry) (hown : Dec X own)
    (ho : own = own') :
    Realized (ancH cX K) (K.occ entry hentry) own' (Recipe.reindex (rk cX) r) where
  writer source hw :=
    registeredH cX K (rr.writer (r.writer.get (writer_isSome hw)) (Option.some_get _).symm)
      hentry hown (writer_get_eq hw) ho
  auxiliary source hm :=
    registeredH cX K (rr.auxiliary (choose (aux_exists hm)) (choose_spec (aux_exists hm)).1)
      hentry hown (choose_spec (aux_exists hm)).2 ho

/-- The entry material of `y`, reindexed from that of `K.src y`. -/
def entryMaterialH (y : K.hist.NonseedOccurrence) {T : Stage code}
    (m : EntryMaterial cX.ancestry (K.src y) T)
    (hst : stage (cX.ancestry.registration (K.src y)).source = some T) :
    EntryMaterial (ancH cX K) y (Stage.reindex (rk cX) T) where
  entry := K.occ m.entry (entry_keep cX m hst (K.src_keep y))
  sameStage := by
    rw [ancH_source,K.src_occ,stage_reindex,m.sameStage]
    rfl
  first := by
    rw [ancH_source,K.src_occ]
    exact (isEntry_reindex _ _).mpr m.first
  at_or_before := by
    rw [K.occ_rank,rank_src cX K y]
    exact Nat.count_monotone _ m.at_or_before
  recipe i := castNeed (get_cast_eq' (needs_reindex (rk cX) T) i)
    (Recipe.reindex (rk cX) (m.recipe (Fin.cast (congrArg List.length (needs_reindex (rk cX) T))
        i)))
  realized i := castRealized (get_cast_eq' (needs_reindex (rk cX) T) i)
    (realizedH cX K (m.realized (Fin.cast (congrArg List.length (needs_reindex (rk cX) T)) i))
      (entry_keep cX m hst (K.src_keep y)) (K.src_keep y) (owner_reindex _ _).symm)

theorem stage_isSome (y : K.hist.NonseedOccurrence) {T' : Stage code}
    (hT' : stage ((ancH cX K).registration y).source = some T') :
    (stage (cX.ancestry.registration (K.src y)).source).isSome := by
  rw [ancH_source,stage_reindex] at hT'
  cases h : stage (cX.ancestry.registration (K.src y)).source with
  | none => rw [h] at hT'; cases hT'
  | some _ => rfl

def stageOf (y : K.hist.NonseedOccurrence) {T' : Stage code}
    (hT' : stage ((ancH cX K).registration y).source = some T') : Stage code :=
  (stage (cX.ancestry.registration (K.src y)).source).get (stage_isSome cX K y hT')

theorem stageOf_spec (y : K.hist.NonseedOccurrence) {T' : Stage code}
    (hT' : stage ((ancH cX K).registration y).source = some T') :
    stage (cX.ancestry.registration (K.src y)).source = some (stageOf cX K y hT') :=
  (Option.some_get _).symm

theorem stageOf_eq (y : K.hist.NonseedOccurrence) {T' : Stage code}
    (hT' : stage ((ancH cX K).registration y).source = some T') :
    Stage.reindex (rk cX) (stageOf cX K y hT') = T' := by
  have h := hT'
  rw [ancH_source,stage_reindex,stageOf_spec cX K y hT'] at h
  exact Option.some.inj h

def materialsH : AuthenticatedMaterials (ancH cX K) where
  material y T' hT' := castStage (stageOf_eq cX K y hT')
    (entryMaterialH cX K y (cX.materials.material (K.src y) _ (stageOf_spec cX K y hT'))
      (stageOf_spec cX K y hT'))

variable (occT : cX.history.NonseedOccurrence → K.hist.NonseedOccurrence)
  (hocc : ∀ x hx, occT x = K.occ x hx)

include hocc

theorem registeredH_rel {entry : cX.history.NonseedOccurrence} {own own' : Position 2}
    {source source' : AuthSource code hcode hseed}
    (r : RegisteredEarlier cX.ancestry entry own source) (hentry : Keep cX entry)
    (hown : Dec X own) (hs : AuthSource.reindex (rk cX) source = source') (ho : own = own') :
    CertificateTransport.Registered (rk cX) occT r (registeredH cX K r hentry hown hs ho) := by
  refine ⟨(hocc _ _).symm,?_,?_⟩
  · rw [← hs]
    exact source_reindex _ _
  · exact decoration_cast_rel _ _ _ _
      (decoration_reindex_rel (hlook cX K) (hlt cX) (good_keep cX hentry)
        (K.occ_rank entry hentry) _ (decoration_good cX r.decoration))

theorem realizedH_rel {entry : cX.history.NonseedOccurrence} {own own' : Position 2}
    {T : Stage code} {need : Need} {r : Recipe code hcode hseed T need}
    (rr : Realized cX.ancestry entry own r) (hentry : Keep cX entry) (hown : Dec X own)
    (ho : own = own') :
    CertificateTransport.Realized (rk cX) occT rr (realizedH cX K rr hentry hown ho) := by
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
      (registeredH_rel cX K occT hocc _ hentry hown (writer_get_eq newWriter) ho)
  · intro oldSource oldMember
    have newMember : AuthSource.reindex (rk cX) oldSource ∈
        (Recipe.reindex (rk cX) r).auxiliary := by
      rw [Recipe.auxiliary_reindex]
      exact List.mem_map_of_mem oldMember
    refine ⟨AuthSource.reindex (rk cX) oldSource,newMember,?_⟩
    have e : choose (aux_exists newMember) = oldSource :=
      auxiliary_subsingleton r _ (choose_spec (aux_exists newMember)).1 _ oldMember
    exact registered_heq e _ _ (aux_heq rr _ _ e) _
      (registeredH_rel cX K occT hocc _ hentry hown (choose_spec (aux_exists newMember)).2 ho)

theorem entryMaterialH_rel (y : K.hist.NonseedOccurrence) {T : Stage code}
    (m : EntryMaterial cX.ancestry (K.src y) T)
    (hst : stage (cX.ancestry.registration (K.src y)).source = some T) :
    CertificateTransport.Material (rk cX) occT m (entryMaterialH cX K y m hst) := by
  refine ⟨(hocc _ _).symm,needs_reindex _ _,?_⟩
  intro oldIndex newIndex heq
  have e : Fin.cast (congrArg List.length (needs_reindex (rk cX) T)) newIndex = oldIndex :=
    Fin.ext heq
  subst e
  exact (realized_castNeed _ _ _).mpr (realizedH_rel cX K occT hocc _ _ _ _)

theorem material_rel (y : K.hist.NonseedOccurrence) (x : cX.history.NonseedOccurrence)
    (hx : K.src y = x) (T : Stage code)
    (hT : stage (cX.ancestry.registration x).source = some T) (T' : Stage code)
    (hT' : stage ((ancH cX K).registration y).source = some T') :
    CertificateTransport.Material (rk cX) occT (cX.materials.material x T hT)
      ((materialsH cX K).material y T' hT') := by
  subst hx
  change CertificateTransport.Material _ _ _ (castStage _ _)
  rw [material_castStage]
  have e : stageOf cX K y hT' = T := Option.some.inj ((stageOf_spec cX K y hT').symm.trans hT)
  exact material_heq e _ _ (material_heq_self cX.materials _ e _ _) _
    (entryMaterialH_rel cX K occT hocc y _ _)

end Kept

end

end Tile.Construction.Tower.HseKeptMaterials


