-- Prove2me | Definitions.hex_b0.hex_1f.Def_Tile_Construction_Tower_Records_part2
-- name    : Tile_Construction_Tower_Records_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-27T16:41:19.800794+00:00
-- url     : https://prove2.me/theorems/b01f5608-30a0-50be-baa5-903f21187e73
-- title:
--   Tile.Construction.Tower.Records (part 2)
-- statement:
--   # Snapshots and the limit record of a site -/.
--
--   Part 2 of the definition layer of module `Tile.Construction.Tower.Records` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names. It imports the statement(s) of `Tile_Construction_Tower_Sites_TowerData_regL_occL`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/Records.lean

import Theorems.hex_3d.hex_63.Thm_Tile_Construction_Tower_Sites_TowerData_regL_occL

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.AuthEdgeReindex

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

namespace TowerData

variable (T : TowerData code hcode hseed)

section Good

variable {p : Position 3} (hp : T.Present p)

end Good

theorem selectedRootL (y : T.LH.NonseedOccurrence) (d : Dispatch.Occurrence)
    (hd : (T.regL y).source = .dispatch d) :
    SelectedRootBinding T.regL y d.source.root := by
  change AuthSource.reindex (T.g (T.NY y)) (T.reg _ (T.XY y)) = .dispatch d at hd
  rcases hs : T.reg _ (T.XY y) with ⟨context,role⟩ | ⟨role,choice⟩ | ⟨role,choice⟩ | d0 | role
  all_goals rw [hs] at hd
  all_goals try (cases hd; done)
  change AuthSource.dispatch (dispatchReindex (T.g (T.NY y)) d0) = .dispatch d at hd
  cases hd
  obtain ⟨sel,term,role,final,lc,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,
    h18⟩ := (T.cs (T.NY y)).ancestry.selected_root (T.XY y) d0 hs
  replace h4 : T.reg _ sel = .selectStation role (some d0.source.root.selected) := h4
  replace h5 : T.reg _ term = .selectReturn final lc := h5
  have hdsel : T.DNeed _ sel (T.XY y) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d0,hs,h1⟩))))
  have hdterm : T.DNeed _ term (T.XY y) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d0,final,lc,hs,h5,by rw [← h7,h12],h3⟩)))))
  have hgsel : T.Good _ (T.XY y) (T.rk _ sel) :=
    T.good_of_dneed (T.lsite y).2 (by rw [h1] at h2; exact Nat.le_of_lt h2)
      (fun z hz _ => by rw [T.rk_injective hz]; exact hdsel)
  have hgterm : T.Good _ (T.XY y) (T.rk _ term) :=
    T.good_of_dneed (T.lsite y).2 (Nat.le_of_lt h3)
      (fun z hz _ => by rw [T.rk_injective hz]; exact hdterm)
  have hsel : (T.regL (T.occL _ sel)).source =
      AuthSource.reindex (T.g (T.NY y)) (T.reg _ sel) :=
    T.regL_occL sel (T.snap_le_need hdsel) (Or.inl (by rw [h4]; intro h; cases h))
  have hterm : (T.regL (T.occL _ term)).source =
      AuthSource.reindex (T.g (T.NY y)) (T.reg _ term) :=
    T.regL_occL term (T.snap_le_need hdterm) (Or.inl (by rw [h5]; exact id))
  change SelectedRootBinding T.regL y
    (SourceTransport.dispatchPiece (T.g (T.NY y)) d0.source).root
  rw [Tile.Construction.Tower.HseKeptAncestry.dispatchPiece_root]
  refine ⟨T.occL _ sel,T.occL _ term,SelectStationRole.reindex (T.g (T.NY y)) role,
    SelectReturnRole.reindex (T.g (T.NY y)) final,lc.reindex (T.g (T.NY y)),?_,?_,?_,?_,?_,h6,?_,
    h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18⟩
  · change d0.source.root.selected.reindex (T.g (T.NY y)) = _
    rw [h1,T.rank_occL]
    rfl
  · change T.LH.Earlier (d0.source.root.selected.reindex (T.g (T.NY y))) y
    rw [h1] at h2 ⊢
    change T.g _ (T.rk _ sel) < T.LH.rank y
    rw [T.rank_snap y]
    exact T.ltY y _ hgsel h2
  · change T.LH.rank (T.occL _ term) < T.LH.rank y
    rw [T.rank_occL,T.rank_snap y]
    exact T.ltY y _ hgterm h3
  · rw [hsel,h4]
    rfl
  · rw [hterm,h5]
    rfl
  · change role.word.reindex (T.g (T.NY y)) = final.word.reindex (T.g (T.NY y))
    rw [h7]

theorem sourceEdgeL (y : T.LH.NonseedOccurrence) :
    (T.regL y).source.Initial ((T.rawL).parent y).atom.ref (.birth (T.LH.rank y)) ∨
    ∃ parent : T.LH.NonseedOccurrence,
      ((T.rawL).parent y).atom.ref = .birth (T.LH.rank parent) ∧
      AuthSourceEdge (.birth (T.LH.rank y)) (T.regL parent).source (T.regL y).source := by
  rcases (T.cs (T.NY y)).ancestry.source_edge (T.XY y) with hi | ⟨p,hp,he⟩
  · left
    have hi' := initial_reindex (T.g (T.NY y)) hi
    rw [T.rank_snap y]
    exact hi'
  · right
    have hd : T.DNeed _ p (T.XY y) := Or.inl hp
    have hreg : (T.regL (T.occL _ p)).source = AuthSource.reindex (T.g (T.NY y)) (T.reg _ p) := by
      apply T.regL_occL p (T.snap_le_need hd)
      by_cases hu : Unbound (T.reg _ p)
      · right
        rw [T.snap_eq_of_lvl (T.lvl_edge_unbound he hu),T.snap_pos_XY]
      · exact Or.inl hu
    refine ⟨T.occL _ p,?_,?_⟩
    · rw [T.rawL_ref,hp,T.rank_occL]
      rfl
    · rw [hreg,T.regL_source,T.rank_snap y]
      exact authSourceEdge_reindex (T.g (T.NY y)) he

def ancL : AuthenticatedAncestry T.rawL where
  registration := T.regL
  selected_root := T.selectedRootL
  declared_parent y := by
    change (AuthSource.reindex (T.g (T.NY y)) (T.reg _ (T.XY y))).DeclaredParent
      (((T.cs (T.NY y)).raw.parent (T.XY y)).atom.ref.reindex (T.g (T.NY y)))
    exact declaredParent_reindex _ ((T.cs (T.NY y)).ancestry.declared_parent (T.XY y))
  source_edge := T.sourceEdgeL
  represented_parent := T.decorationL

end TowerData

end

end Tile.Construction.Tower.Sites

open Tile.Construction.Tower.Sites in
#print axioms TowerData.rawL

open Tile.Construction.Tower.Sites in
#print axioms TowerData.ancL


