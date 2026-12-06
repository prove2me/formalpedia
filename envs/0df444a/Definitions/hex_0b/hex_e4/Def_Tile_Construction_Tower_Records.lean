-- Prove2me | Definitions.hex_0b.hex_e4.Def_Tile_Construction_Tower_Records
-- name    : Tile_Construction_Tower_Records
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-27T16:07:00.827347+00:00
-- url     : https://prove2.me/theorems/0be459e5-816b-4681-be07-35c30499ca4b
-- title:
--   Tile.Construction.Tower.Records
-- statement:
--   # Snapshots and the limit record of a site -/.
--
--   Definition layer of module `Tile.Construction.Tower.Records` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim. It imports the statement(s) of `Tile_Construction_Tower_Sites_TowerData_F_fin`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/Records.lean

import Definitions.hex_05.hex_f6.Def_Tile_Construction_Tower_RankMaps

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

theorem snapStage_mono {m m' : ℕ} (h : m ≤ m') : T.snapStage m ≤ T.snapStage m' := by
  apply Finset.sup_mono
  intro p hp
  have hp' := (T.F_fin m).mem_toFinset.mp hp
  exact (T.F_fin m').mem_toFinset.mpr ⟨hp'.1,le_trans hp'.2 h⟩

theorem snap_le_of_lvl {n : ℕ} {p o : T.Occ n} (h : T.lvl (T.reg n p) ≤ T.lvl (T.reg n o)) :
    T.snap (T.pos n p) ≤ T.snap (T.pos n o) := by
  apply T.snapStage_mono
  rw [T.M_pos,T.M_pos]
  exact h

theorem snap_eq_of_lvl {n : ℕ} {p o : T.Occ n} (h : T.lvl (T.reg n p) = T.lvl (T.reg n o)) :
    T.snap (T.pos n p) = T.snap (T.pos n o) := by
  unfold snap
  rw [T.M_pos,T.M_pos,h]

/-- The limit record of a site: its snapshot record, reindexed. -/
def R (v : T.Site) : AuthSource code hcode hseed :=
  AuthSource.reindex (T.g (T.snap v.1)) (T.reg (T.snap v.1) (T.snapOcc v.2))

theorem R_owner (v : T.Site) : (T.R v).owner = T.owner v.1 := by
  unfold R
  rw [owner_reindex,← T.owner_pos,T.snapOcc_pos]

/-- The site of a limit occurrence. -/
abbrev lsite (y : T.LH.NonseedOccurrence) : T.Site := T.limitHistory.site y

theorem lsite_occL (n : ℕ) (p : T.Occ n) : T.lsite (T.occL n p) = T.site n p :=
  T.limitHistory.site_occ _

theorem site_snapOcc {p : Position 3} (hp : T.Present p) :
    T.site (T.snap p) (T.snapOcc hp) = ⟨p,hp⟩ :=
  Subtype.ext (T.snapOcc_pos hp)

theorem rank_lsite (y : T.LH.NonseedOccurrence) : T.LH.rank y = T.kr (T.lsite y) := by
  have h := T.rank_site (T.lsite y)
  rw [T.limitHistory.occ_site] at h
  exact h

theorem rank_snap (y : T.LH.NonseedOccurrence) :
    T.LH.rank y = T.g (T.snap (T.lsite y).1) (T.rk _ (T.snapOcc (T.lsite y).2)) := by
  rw [T.g_rk,T.site_snapOcc,T.rank_lsite]
  rfl

theorem placement_snap (y : T.LH.NonseedOccurrence) :
    T.LH.placement y = (T.cs (T.snap (T.lsite y).1)).history.placement
        (T.snapOcc (T.lsite y).2) := by
  have h := T.placement_site (T.lsite y)
  rw [T.limitHistory.occ_site] at h
  rw [h]
  exact T.node_eq _ _ (T.snapOcc_pos _)

theorem occL_rank_eq {n : ℕ} (p : T.Occ n) {y : T.LH.NonseedOccurrence}
    (h : T.LH.rank y = T.g n (T.rk n p)) : y = T.occL n p :=
  Tile.Construction.Tower.KeptHistory.rank_injective' T.LH (h.trans (T.rank_occL n p).symm)

section Good

variable {p : Position 3} (hp : T.Present p)

theorem good_of_dneed {m : ℕ} (hm : m ≤ T.rk _ (T.snapOcc hp))
    (he : ∀ z : T.Occ (T.snap p), T.rk _ z = m → z ≠ T.snapOcc hp → T.DNeed _ z (T.snapOcc hp)) :
    T.Good (T.snap p) (T.snapOcc hp) m := by
  rcases Nat.lt_or_eq_of_le hm with hlt | heq
  · obtain ⟨z,hz0⟩ := Tile.Construction.Tower.HseKeep.exists_rank_of_lt (T.cs (T.snap p)).history
      hlt
    have hz : T.rk _ z = m := hz0
    have hne : z ≠ T.snapOcc hp := by
      rintro rfl
      change T.rk _ (T.snapOcc hp) = m at hz
      omega
    refine ⟨⟨z,hz⟩,fun _ => ?_⟩
    have hedge := T.edge_of_dneed hp (he z hz hne)
    rw [← hz,T.g_rk _ z,T.g_rk _ (T.snapOcc hp),T.site_snapOcc]
    exact T.kr_edge (x := T.site _ z) (y := ⟨p,hp⟩) hedge
  · subst heq
    exact T.good_self _ _

theorem ref_good {ref : EntryRef}
    (hle : (T.cs (T.snap p)).history.Earlier ref (T.snapOcc hp) ∨
      ref = .birth (T.rk _ (T.snapOcc hp)))
    (he : ∀ z : T.Occ (T.snap p), ref = .birth (T.rk _ z) → z ≠ T.snapOcc hp →
      T.DNeed _ z (T.snapOcc hp)) :
    Tile.Construction.Tower.BindingReindex.RefGood (T.Good (T.snap p) (T.snapOcc hp)) ref := by
  cases ref with
  | seed q => trivial
  | birth m =>
    have hm : m ≤ T.rk _ (T.snapOcc hp) := by
      rcases hle with h | h
      · exact Nat.le_of_lt h
      · exact le_of_eq (EntryRef.birth.inj h)
    exact T.good_of_dneed hp hm (fun z hz hne => he z (by rw [hz]) hne)

theorem parent_good :
    Tile.Construction.Tower.BindingReindex.RefGood (T.Good (T.snap p) (T.snapOcc hp))
      ((T.cs (T.snap p)).raw.parent (T.snapOcc hp)).atom.ref :=
  T.ref_good hp (Or.inl ((T.cs (T.snap p)).raw.parent (T.snapOcc hp)).atom.earlier)
    (fun _ hz _ => Or.inl hz)

theorem choice_good :
    Tile.Construction.Tower.BindingReindex.ChoiceRefsGood (T.Good (T.snap p) (T.snapOcc hp))
      (T.reg _ (T.snapOcc hp)) := by
  have hb := ((T.cs (T.snap p)).ancestry.registration (T.snapOcc hp)).choice_bound
  have hd : ∀ ref, Tile.Construction.Tower.ReferenceOwner.choiceRef (T.reg _ (T.snapOcc hp)) =
      some ref →
      ((T.cs (T.snap p)).history.Earlier ref (T.snapOcc hp) ∨
        ref = .birth (T.rk _ (T.snapOcc hp))) →
      Tile.Construction.Tower.BindingReindex.RefGood (T.Good (T.snap p) (T.snapOcc hp)) ref :=
    fun ref hc hle => T.ref_good hp hle
      (fun z hz hne => Or.inr (Or.inr (Or.inl ⟨hc.trans (congrArg some hz),hne⟩)))
  change (T.reg _ (T.snapOcc hp)).ChoiceBound _ _ at hb
  generalize T.reg _ (T.snapOcc hp) = a at hb hd ⊢
  cases a with
  | receiver => trivial
  | selectStation role choice =>
    intro ref hr
    subst hr
    obtain ⟨i,-,hrest⟩ := hb
    exact hd _ rfl hrest.2.2
  | selectReturn role choice => exact hd choice rfl (Or.inl hb.2)
  | dispatch role =>
    intro ref hr
    rcases hb.2.2 ref hr with hE | hE
    · exact hd ref hr (Or.inl hE)
    · exact hd ref hr (Or.inr (hE.trans hb.1))
  | outgoing role =>
    intro ref hr
    rcases hb.2.2 ref hr with hE | hE
    · exact hd ref hr (Or.inl hE)
    · exact hd ref hr (Or.inr (hE.trans hb.1))

theorem head_good :
    Tile.Construction.Tower.BindingReindex.HeadGood (T.Good (T.snap p) (T.snapOcc hp))
        (T.reg _ (T.snapOcc hp)) := by
  have hb := ((T.cs (T.snap p)).ancestry.registration (T.snapOcc hp)).root_bound
  change (T.reg _ (T.snapOcc hp)).RootBound _ _ at hb
  generalize hs : T.reg _ (T.snapOcc hp) = a at hb ⊢
  cases a with
  | receiver context role =>
    obtain ⟨⟨head,hhead,hle,-⟩,-⟩ := hb
    change Tile.Construction.Tower.BindingReindex.RefGood _ context.head
    apply T.ref_good hp
    · rw [hhead]
      rcases Nat.lt_or_eq_of_le hle with h | h
      · exact Or.inl h
      · exact Or.inr (congrArg EntryRef.birth h)
    · intro z hz hne
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨context,role,hs,hz,hne⟩)))
  | _ => trivial

theorem decoration_good {q : T.Occ (T.snap p)}
    (hq : ((T.cs (T.snap p)).raw.parent (T.snapOcc hp)).atom.ref = .birth (T.rk _ q)) :
    ∀ c, (T.cs (T.snap p)).ancestry.represented_parent (T.snapOcc hp) q hq = .represented c →
      ∀ cell member, Tile.Construction.Tower.BindingReindex.RefGood
          (T.Good (T.snap p) (T.snapOcc hp))
        (commitAtom c cell member).ref := by
  intro c hc cell member
  exact T.ref_good hp (Or.inl (commitAtom c cell member).earlier)
    (fun z hz _ => Or.inr (Or.inl ⟨q,hq,c,cell,member,hc,hz⟩))

end Good

/-- Shorthand: the snapshot stage and occurrence of a limit occurrence. -/
abbrev NY (y : T.LH.NonseedOccurrence) : ℕ := T.snap (T.lsite y).1

abbrev XY (y : T.LH.NonseedOccurrence) : T.Occ (T.NY y) := T.snapOcc (T.lsite y).2

theorem lookY (y : T.LH.NonseedOccurrence) :
    ∀ m, T.Good (T.NY y) (T.XY y) m → T.LH.lookup (T.g (T.NY y) m) =
      (T.cs (T.NY y)).history.lookup m :=
  T.good_lookup _ _

theorem ltY (y : T.LH.NonseedOccurrence) :
    ∀ m, T.Good (T.NY y) (T.XY y) m → m < (T.cs (T.NY y)).history.rank (T.XY y) →
      T.g (T.NY y) m < T.g (T.NY y) ((T.cs (T.NY y)).history.rank (T.XY y)) :=
  T.good_lt _ _

/-- The raw parent atom of a limit occurrence. -/
def parentAtomL (y : T.LH.NonseedOccurrence) : T.LH.EarlierAtom y :=
  Tile.Construction.Tower.PointedReindex.atom_reindex (T.lookY y) (T.ltY y) (T.rank_snap y)
    ((T.cs (T.NY y)).raw.parent (T.XY y)).atom (T.parent_good (T.lsite y).2)

def rawL : RawSkeleton T.LH where
  sourceAlias y := ⟨((T.cs (T.NY y)).raw.sourceAlias (T.XY y)).val,by
    rw [((T.cs (T.NY y)).raw.sourceAlias (T.XY y)).property,T.placement_snap]⟩
  parent y := {
    atom := T.parentAtomL y
    direction := ((T.cs (T.NY y)).raw.parent (T.XY y)).direction
    adjacent := by
      rw [T.placement_snap]
      exact ((T.cs (T.NY y)).raw.parent (T.XY y)).adjacent
    positive := by
      rw [T.placement_snap]
      exact ((T.cs (T.NY y)).raw.parent (T.XY y)).positive }

theorem rawL_ref (y : T.LH.NonseedOccurrence) :
    ((T.rawL).parent y).atom.ref =
      ((T.cs (T.NY y)).raw.parent (T.XY y)).atom.ref.reindex (T.g (T.NY y)) := rfl

/-- The registration of a limit occurrence. -/
def regL (y : T.LH.NonseedOccurrence) : AuthRegistration T.LH y :=
  Tile.Construction.Tower.PointedReindex.registration_reindex (T.lookY y) (T.ltY y) (T.rank_snap y)
    ((T.cs (T.NY y)).ancestry.registration (T.XY y)) (T.placement_snap y)
    (T.choice_good (T.lsite y).2) (T.head_good (T.lsite y).2)

theorem regL_source (y : T.LH.NonseedOccurrence) : (T.regL y).source = T.R (T.lsite y) := rfl

theorem snap_pos_XY (y : T.LH.NonseedOccurrence) : T.snap (T.pos _ (T.XY y)) = T.NY y := by
  rw [T.snapOcc_pos]

/-- A stage need of the snapshot occurrence is at its snapshot or earlier. -/
theorem snap_le_need {y : T.LH.NonseedOccurrence} {z : T.Occ (T.NY y)}
    (h : T.DNeed _ z (T.XY y)) : T.snap (T.pos _ z) ≤ T.NY y := by
  have := T.snap_le_of_lvl (T.dneed_lvl h)
  rw [T.snap_pos_XY] at this
  exact this

/-- The parent of a limit occurrence, at the snapshot stage. -/
theorem parent_stage (y q : T.LH.NonseedOccurrence)
    (hq : ((T.rawL).parent y).atom.ref = .birth (T.LH.rank q)) :
    ∃ p : T.Occ (T.NY y),
      ((T.cs (T.NY y)).raw.parent (T.XY y)).atom.ref = .birth (T.rk _ p) ∧ q = T.occL _ p := by
  have he := ((T.cs (T.NY y)).raw.parent (T.XY y)).atom.earlier
  rw [T.rawL_ref] at hq
  generalize ((T.cs (T.NY y)).raw.parent (T.XY y)).atom.ref = ref at he hq ⊢
  cases ref with
  | seed r => cases hq
  | birth n =>
    change n < (T.cs (T.NY y)).history.rank (T.XY y) at he
    obtain ⟨p,hp⟩ := Tile.Construction.Tower.HseKeep.exists_rank_of_lt (T.cs (T.NY y)).history he
    refine ⟨p,by rw [← hp]; rfl,T.occL_rank_eq p ?_⟩
    change EntryRef.birth (T.g _ n) = _ at hq
    rw [← (EntryRef.birth.inj hq),← hp]
    rfl

def parentOfL (y q : T.LH.NonseedOccurrence)
    (hq : ((T.rawL).parent y).atom.ref = .birth (T.LH.rank q)) : T.Occ (T.NY y) :=
  choose (T.parent_stage y q hq)

theorem parentOfL_spec (y q : T.LH.NonseedOccurrence)
    (hq : ((T.rawL).parent y).atom.ref = .birth (T.LH.rank q)) :
    ((T.cs (T.NY y)).raw.parent (T.XY y)).atom.ref = .birth (T.rk _ (T.parentOfL y q hq)) ∧
      q = T.occL _ (T.parentOfL y q hq) :=
  choose_spec (T.parent_stage y q hq)

theorem owner_parentOfL (y q : T.LH.NonseedOccurrence)
    (hq : ((T.rawL).parent y).atom.ref = .birth (T.LH.rank q)) :
    (T.reg _ (T.parentOfL y q hq)).owner = (T.regL q).source.owner := by
  obtain ⟨-,hq2⟩ := T.parentOfL_spec y q hq
  generalize T.parentOfL y q hq = p at hq2 ⊢
  subst hq2
  rw [T.regL_source,T.R_owner,T.lsite_occL]
  exact (T.owner_pos _ _).symm

/-- The parent decoration of a limit occurrence. -/
def decorationL (y q : T.LH.NonseedOccurrence)
    (hq : ((T.rawL).parent y).atom.ref = .birth (T.LH.rank q)) :
    Tile.Construction.Prefix.DecoderWitness.ParentDecoration T.LH y (T.regL q).source.owner
        (T.regL y).source.owner :=
  Tile.Construction.Tower.HseKeptAncestry.castDecoration (T.owner_parentOfL y q hq)
      (owner_reindex _ _).symm
    (Tile.Construction.Tower.PointedReindex.decoration_reindex (T.lookY y) (T.ltY y) (T.rank_snap y)
      ((T.cs (T.NY y)).ancestry.represented_parent (T.XY y) (T.parentOfL y q hq)
        (T.parentOfL_spec y q hq).1)
      (T.decoration_good (T.lsite y).2 _))

end TowerData

end

end Tile.Construction.Tower.Sites

open Tile.Construction.Tower.Sites in
#print axioms TowerData.rawL


