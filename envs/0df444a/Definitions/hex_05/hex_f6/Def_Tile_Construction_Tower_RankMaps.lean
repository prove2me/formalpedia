-- Prove2me | Definitions.hex_05.hex_f6.Def_Tile_Construction_Tower_RankMaps
-- name    : Tile_Construction_Tower_RankMaps
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-27T15:56:14.51824+00:00
-- url     : https://prove2.me/theorems/05f644b3-b2b0-46c0-8d7a-5a4c3adf1fbf
-- title:
--   Tile.Construction.Tower.RankMaps
-- statement:
--   # Composite rank maps -/.
--
--   Definition layer of module `Tile.Construction.Tower.RankMaps` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/RankMaps.lean

import Definitions.hex_e8.hex_7e.Def_Tile_Construction_Tower_Enumeration

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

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

/-- The supplied rank map of stage `m`. -/
def fr (m : ℕ) : ℕ → ℕ := (T.emb m).history.rankMap

/-- The composite rank map from stage `n` to stage `n+k`. -/
def fc (n : ℕ) : ℕ → ℕ → ℕ
  | 0 => id
  | k+1 => T.fr (n+k) ∘ fc n k

theorem iter_rank (n k : ℕ) : (T.iter n k).history.rankMap = T.fc n k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [T.iter_rank_succ,ih]; rfl

theorem fc_succ' (n k : ℕ) : T.fc n (k+1) = T.fc (n+1) k ∘ T.fr n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show T.fr (n+(k+1)) ∘ T.fc n (k+1) = T.fr (n+1+k) ∘ T.fc (n+1) k ∘ T.fr n
    rw [ih,show n+(k+1) = n+1+k by omega]

/-- `r` is the rank at stage `m` of the occurrence at `p`. -/
def Val (m r : ℕ) (p : Position 3) : Prop := ∃ o : T.Occ m, T.rk m o = r ∧ T.pos m o = p

theorem val_step {m r : ℕ} {p : Position 3} (h : T.Val m r p) : T.Val (m+1) (T.fr m r) p := by
  obtain ⟨o,rfl,rfl⟩ := h
  exact ⟨(T.emb m).occurrence o,(T.emb m).rank_eq o,T.emb_pos m o⟩

theorem val_unique {m r : ℕ} {p p' : Position 3} (h : T.Val m r p) (h' : T.Val m r p') : p =
    p' := by
  obtain ⟨o,ho,rfl⟩ := h
  obtain ⟨o',ho',rfl⟩ := h'
  rw [T.rk_injective (ho.trans ho'.symm)]

theorem val_present {m r : ℕ} {p : Position 3} (h : T.Val m r p) : T.Present p := by
  obtain ⟨o,-,rfl⟩ := h
  exact T.present_pos m o

theorem val_iter {n k r : ℕ} {p : Position 3} (h : T.Val (n+k) (T.fc n k r) p) (d : ℕ) :
    T.Val (n+(k+d)) (T.fc n (k+d) r) p := by
  induction d with
  | zero => exact h
  | succ d ih => exact T.val_step ih

/-- Eventually valid with site `p`. -/
def Ev (n r : ℕ) (p : Position 3) : Prop := ∃ k, T.Val (n+k) (T.fc n k r) p

theorem ev_of_val {n r : ℕ} {p : Position 3} (h : T.Val n r p) : T.Ev n r p := ⟨0,h⟩

theorem ev_present {n r : ℕ} {p : Position 3} (h : T.Ev n r p) : T.Present p := by
  obtain ⟨k,hk⟩ := h
  exact T.val_present hk

theorem ev_unique {n r : ℕ} {p p' : Position 3} (h : T.Ev n r p) (h' : T.Ev n r p') : p = p' := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨k',hk'⟩ := h'
  rcases le_total k k' with hle | hle
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
    exact T.val_unique (T.val_iter hk d) hk'
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
    exact T.val_unique hk (T.val_iter hk' d)

theorem ev_step {n r : ℕ} {p : Position 3} : T.Ev n r p ↔ T.Ev (n+1) (T.fr n r) p := by
  constructor
  · rintro ⟨k,hk⟩
    have h1 := T.val_iter hk 1
    rw [T.fc_succ',show n+(k+1) = n+1+k by omega] at h1
    exact ⟨k,h1⟩
  · rintro ⟨k,hk⟩
    refine ⟨k+1,?_⟩
    rw [T.fc_succ',show n+(k+1) = n+1+k by omega]
    exact hk

/-- The limit rank of the eventual site of `r`, else `0`. -/
def g (n r : ℕ) : ℕ :=
  if h : ∃ p, T.Ev n r p then T.kr ⟨Classical.choose h,T.ev_present (Classical.choose_spec h)⟩
  else 0

theorem g_of_ev {n r : ℕ} {p : Position 3} (h : T.Ev n r p) : T.g n r =
    T.kr ⟨p,T.ev_present h⟩ := by
  unfold g
  rw [dif_pos ⟨p,h⟩]
  exact congrArg T.kr (Subtype.ext (T.ev_unique (Classical.choose_spec ⟨p,h⟩) h))

theorem g_step (n r : ℕ) : T.g n r = T.g (n+1) (T.fr n r) := by
  by_cases h : ∃ p, T.Ev n r p
  · obtain ⟨p,hp⟩ := h
    rw [T.g_of_ev hp,T.g_of_ev (T.ev_step.mp hp)]
  · have h' : ¬ ∃ p, T.Ev (n+1) (T.fr n r) p := fun ⟨p,hp⟩ => h ⟨p,T.ev_step.mpr hp⟩
    unfold g
    rw [dif_neg h,dif_neg h']

theorem g_fc (n k : ℕ) : T.g (n+k) ∘ T.fc n k = T.g n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext r
    show T.g (n+k+1) (T.fr (n+k) (T.fc n k r)) = T.g n r
    rw [← T.g_step]
    exact congrFun ih r

theorem g_iter (n k : ℕ) : T.g (n+k) ∘ (T.iter n k).history.rankMap = T.g n := by
  rw [T.iter_rank]
  exact T.g_fc n k

/-- The site of a stage occurrence. -/
def site (n : ℕ) (o : T.Occ n) : T.Site := ⟨T.pos n o,T.present_pos n o⟩

theorem g_rk (n : ℕ) (o : T.Occ n) : T.g n (T.rk n o) = T.kr (T.site n o) :=
  T.g_of_ev (T.ev_of_val ⟨o,rfl,rfl⟩)

theorem g_edge {n : ℕ} {z o : T.Occ n} (h : T.Edge (T.pos n z) (T.pos n o)) :
    T.g n (T.rk n z) < T.g n (T.rk n o) := by
  rw [T.g_rk,T.g_rk]
  exact T.kr_edge h

/-- The limit source history. -/
abbrev LH : SourceHistory code hcode hseed T.finish := T.limitHistory.hist

/-- The limit occurrence of a stage occurrence. -/
def occL (n : ℕ) (o : T.Occ n) : T.LH.NonseedOccurrence := T.limitHistory.occ (T.site n o)

theorem rank_site (v : T.Site) : T.LH.rank (T.limitHistory.occ v) = T.kr v :=
  T.limitHistory.rank_occ v

theorem placement_site (v : T.Site) : T.LH.placement (T.limitHistory.occ v) = T.node v :=
  T.limitHistory.placement_occ v

theorem rank_occL (n : ℕ) (o : T.Occ n) : T.LH.rank (T.occL n o) = T.g n (T.rk n o) := by
  rw [T.g_rk]
  exact T.rank_site _

theorem placement_occL (n : ℕ) (o : T.Occ n) :
    T.LH.placement (T.occL n o) = (T.cs n).history.placement o := by
  unfold occL
  rw [T.placement_site]
  exact T.node_eq _ o rfl

theorem lookup_site (v : T.Site) :
    T.LH.lookup (T.kr v) = some (v.1,(T.node v).tile) := by
  have h := SourceHistory.lookup_rank T.LH (T.limitHistory.occ v)
  rw [T.rank_site,T.placement_site,T.node_position] at h
  exact h

theorem lookup_g {n r : ℕ} {q : Position 3} {t : TileType 3 (GluePort String)}
    (h : (T.cs n).history.lookup r = some (q,t)) : T.LH.lookup (T.g n r) = some (q,t) := by
  obtain ⟨z,rfl,hzpos,hztile⟩ := Tile.Construction.Tower.BindingReindex.lookup_some _ h
  change T.LH.lookup (T.g n (T.rk n z)) = _
  rw [T.g_rk,T.lookup_site]
  have hn := T.node_eq (T.site n z) z rfl
  change some (T.pos n z,(T.node (T.site n z)).tile) = some (q,t)
  rw [hn,hztile]
  exact congrArg (fun p => some (p,t)) hzpos

/-- The history embedding of stage `n` into the limit, with rank map `g n`. -/
def historyEmb (n : ℕ) : (T.cs n).history.Embedding T.LH where
  rankMap := T.g n
  lookup_preserved := fun _ _ _ h => T.lookup_g h

/-- Actual ranks of stage `N`, order-preserved by `g N` below the child `o`. -/
def Good (N : ℕ) (o : T.Occ N) (m : ℕ) : Prop :=
  (∃ z : T.Occ N, T.rk N z = m) ∧ (m < T.rk N o → T.g N m < T.g N (T.rk N o))

theorem good_lookup (N : ℕ) (o : T.Occ N) :
    ∀ m, T.Good N o m → T.LH.lookup (T.g N m) = (T.cs N).history.lookup m := by
  rintro m ⟨⟨z,rfl⟩,-⟩
  have h := SourceHistory.lookup_rank (T.cs N).history z
  change T.LH.lookup (T.g N ((T.cs N).history.rank z)) =
      (T.cs N).history.lookup ((T.cs N).history.rank z)
  rw [h]
  exact T.lookup_g h

theorem good_lt (N : ℕ) (o : T.Occ N) :
    ∀ m, T.Good N o m → m < (T.cs N).history.rank o →
      T.g N m < T.g N ((T.cs N).history.rank o) :=
  fun _ h hm => h.2 hm

/-- An actual rank with a chronology edge (or not below the child) is good. -/
theorem good_of_edge {N : ℕ} {o z : T.Occ N}
    (h : T.rk N z < T.rk N o → T.Edge (T.pos N z) (T.pos N o)) : T.Good N o (T.rk N z) :=
  ⟨⟨z,rfl⟩,fun hlt => T.g_edge (h hlt)⟩

/-- The child itself is good. -/
theorem good_self (N : ℕ) (o : T.Occ N) : T.Good N o (T.rk N o) :=
  ⟨⟨o,rfl⟩,fun h => absurd h (lt_irrefl _)⟩

end TowerData

end

end Tile.Construction.Tower.Sites

open Tile.Construction.Tower.Sites in
#print axioms TowerData.g_iter

open Tile.Construction.Tower.Sites in
#print axioms TowerData.historyEmb

open Tile.Construction.Tower.Sites in
#print axioms TowerData.good_lookup


