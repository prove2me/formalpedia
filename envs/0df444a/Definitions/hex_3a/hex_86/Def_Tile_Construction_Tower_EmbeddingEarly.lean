-- Prove2me | Definitions.hex_3a.hex_86.Def_Tile_Construction_Tower_EmbeddingEarly
-- name    : Tile_Construction_Tower_EmbeddingEarly
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-28T03:07:10.530822+00:00
-- url     : https://prove2.me/theorems/3a86094f-5d8b-4017-8bc3-fbcbd64aa0ba
-- title:
--   Tile.Construction.Tower.Embedding early part
-- statement:
--   Stage inclusions into the tower's chosen level-snapshot certificate.
--
--   Definition layer of module `Tile.Construction.Tower.Embedding` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the declarations of the module that the proofs of its theorem nodes use, placed before the first declaration that needs a theorem node, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/Embedding.lean

import Definitions.hex_2a.hex_87.Def_Tile_Construction_Tower_LimitCertificate
import Theorems.hex_51.hex_bc.Thm_Tile_Construction_Tower_Sites_TowerData_source_cocone
import Definitions.hex_74.hex_e6.Def_Tile_Construction_Tower_Materials
import Definitions.hex_b0.hex_1f.Def_Tile_Construction_Tower_Records_part2

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Tower.RecordReindex Tile.Construction.Tower.RecipeReindex

open Tile.Construction.Tower.HseKeptMaterials

open Tile.Construction.Tower.LineageTransport SourceMaterial Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Factor

variable {first middle last : (simulator code hcode hseed).State}
  {before : SourceHistory code hcode hseed first}
  {intermediate : SourceHistory code hcode hseed middle}
  {after : SourceHistory code hcode hseed last}
  {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
  {c : after.NonseedOccurrence}

theorem atom_factor {oldAtom : before.EarlierAtom a} {midAtom : intermediate.EarlierAtom b}
    {newAtom : after.EarlierAtom c} (f g : Nat → Nat)
    (leading : CertificateTransport.Atom f oldAtom midAtom)
    (canonical : CertificateTransport.Atom (g ∘ f) oldAtom newAtom) :
    CertificateTransport.Atom g midAtom newAtom := by
  obtain ⟨ha,hp,ht⟩ := leading
  obtain ⟨hc,hq,hu⟩ := canonical
  refine ⟨?_,hq.trans hp.symm,hu.trans ht.symm⟩
  rw [ha,← EntryRef.reindex_comp]
  exact hc

variable {rawA : RawSkeleton before} {rawB : RawSkeleton intermediate} {rawC : RawSkeleton after}
  {ancA : AuthenticatedAncestry rawA} {ancB : AuthenticatedAncestry rawB}
  {ancC : AuthenticatedAncestry rawC}

end Factor

namespace TowerData

variable (T : TowerData code hcode hseed)

/-- A finite parent atom factors towards its fixed canonical limit atom. -/
theorem parent_transport {n s : Nat} (o : T.Occ n) (q : T.Occ s)
    (hp : T.pos s q = T.pos n o) {finish : (simulator code hcode hseed).State}
    {H : SourceHistory code hcode hseed finish} {child : H.NonseedOccurrence}
    (atom : H.EarlierAtom child)
    (canonical : CertificateTransport.Atom (T.g s) ((T.cs s).raw.parent q).atom atom) :
    CertificateTransport.Atom (T.g n) ((T.cs n).raw.parent o).atom atom := by
  rcases le_total n s with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hn := (T.iter n k).parent o
    rw [T.iter_occ_of_pos n k hp] at hn
    have hc := atom_comp (T.iter n k).history.rankMap (T.g (n+k)) hn canonical
    rw [T.g_iter] at hc
    exact hc
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hn := (T.iter s k).parent q
    rw [T.iter_occ_of_pos s k hp.symm] at hn
    apply atom_factor (T.iter s k).history.rankMap (T.g (s+k)) hn
    rw [T.g_iter]
    exact canonical

/-- The raw parent keeps its actual atom in the limit history. -/
theorem parent_cocone (n : Nat) (o : T.Occ n) :
    CertificateTransport.Atom (T.g n) ((T.cs n).raw.parent o).atom
      (T.rawL.parent (T.occL n o)).atom := by
  apply T.parent_transport o (T.XY (T.occL n o))
    (by
      change T.pos _ (T.snapOcc (T.lsite (T.occL n o)).2) = _
      rw [T.snapOcc_pos,T.lsite_occL]
      rfl)
  exact Tile.Construction.Tower.PointedReindex.atom_reindex_rel (T.lookY _) (T.ltY _)
      (T.rank_snap _)
    ((T.cs (T.NY (T.occL n o))).raw.parent (T.XY (T.occL n o))).atom
    (T.parent_good (T.lsite (T.occL n o)).2)

/-- Parent directions are fixed by the actual stage inclusions. -/
theorem direction_span {n s : Nat} (o : T.Occ n) (q : T.Occ s)
    (hp : T.pos s q = T.pos n o) :
    ((T.cs s).raw.parent q).direction = ((T.cs n).raw.parent o).direction := by
  rcases le_total n s with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hd := (T.iter n k).direction o
    rw [T.iter_occ_of_pos n k hp] at hd
    exact hd
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hd := (T.iter s k).direction q
    rw [T.iter_occ_of_pos s k hp.symm] at hd
    exact hd.symm

theorem direction_cocone (n : Nat) (o : T.Occ n) :
    (T.rawL.parent (T.occL n o)).direction = ((T.cs n).raw.parent o).direction := by
  apply T.direction_span o (T.XY (T.occL n o))
  change T.pos _ (T.snapOcc (T.lsite (T.occL n o)).2) = _
  rw [T.snapOcc_pos,T.lsite_occL]
  rfl

theorem alias_span {n s : Nat} (o : T.Occ n) (q : T.Occ s)
    (hp : T.pos s q = T.pos n o) :
    ((T.cs s).raw.sourceAlias q).val = ((T.cs n).raw.sourceAlias o).val := by
  rcases le_total n s with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hd := (T.iter n k).alias_eq o
    rw [T.iter_occ_of_pos n k hp] at hd
    exact hd
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hd := (T.iter s k).alias_eq q
    rw [T.iter_occ_of_pos s k hp.symm] at hd
    exact hd.symm

theorem alias_cocone (n : Nat) (o : T.Occ n) :
    (T.rawL.sourceAlias (T.occL n o)).val = ((T.cs n).raw.sourceAlias o).val := by
  apply T.alias_span o (T.XY (T.occL n o))
  change T.pos _ (T.snapOcc (T.lsite (T.occL n o)).2) = _
  rw [T.snapOcc_pos,T.lsite_occL]
  rfl

theorem parent_occurrence_cocone (n : Nat) (o p : T.Occ n)
    (hp : ((T.cs n).raw.parent o).atom.ref = .birth (T.rk n p)) :
    (T.rawL.parent (T.occL n o)).atom.ref = .birth (T.LH.rank (T.occL n p)) := by
  have h := (T.parent_cocone n o).1
  rw [hp] at h
  rw [T.rank_occL]
  exact h

end TowerData

end

end Tile.Construction.Tower.Sites

open Tile.Construction.Tower.Sites in
#print axioms atom_factor

open Tile.Construction.Tower.Sites in
#print axioms TowerData.source_cocone

open Tile.Construction.Tower.Sites in
#print axioms TowerData.parent_cocone

open Tile.Construction.Tower.Sites in
#print axioms TowerData.direction_cocone


