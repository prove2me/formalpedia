-- Prove2me | Definitions.hex_f4.hex_73.Def_Tile_Construction_Tower_Height
-- name    : Tile_Construction_Tower_Height
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:23:30.463583+00:00
-- url     : https://prove2.me/theorems/f4735333-b33c-4f10-ba30-4324d265b739
-- title:
--   Tile.Construction.Tower.Height
-- statement:
--   # The well-founded site measure -/.
--
--   Definition layer of module `Tile.Construction.Tower.Height` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/Height.lean

import Definitions.hex_d8.hex_76.Def_Tile_Construction_Tower_OwnerStable_grp
import Definitions.hex_e3.hex_9a.Def_Tile_Construction_Tower_HseKeep
import Definitions.hex_ae.hex_16.Def_Tile_Construction_Intake_ReceiverCube_grp

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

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

/-- The l¹ norm of a lattice site. -/
def norm3 (p : Position 3) : ℕ := (p 0).natAbs + (p 1).natAbs + (p 2).natAbs

/-- Exact decoder witnesses of one block in one state have one cell set. -/
theorem witness_cells_eq {st : (simulator code hcode hseed).State} {b : Position 2}
    {t t' : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed st b t)
    (w' : ExactDecoderWitness code hcode hseed st b t') : w.cells = w'.cells := by
  cases w with
  | seed c p s =>
    cases w' with
    | seed => rfl
    | commit c' p' ns' =>
      exfalso
      rw [p] at p'
      cases p'
      rw [s] at ns'
      cases ns'
  | commit c p ns side i se bd tk tp tc pt pp pc ee =>
    cases w' with
    | seed c' p' s' =>
      exfalso
      rw [p] at p'
      cases p'
      rw [s'] at ns
      cases ns
    | commit c' p' ns' side' i' se' bd' tk' tp' tc' pt' pp' pc' ee' =>
      rw [p] at p'
      cases p'
      rw [se] at se'
      cases se'
      have key : ∀ (j j' : ℕ) (tkj : TileType 3 (GluePort String))
          (tpj : Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) st.1
            (Tile.Construction.Encoding.GridLayout.slice.embed b)
            ((Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).station side
                j) = some tkj)
          (tcj : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).IsTake side
              j tkj)
          (ptj : Fin j' → TileType 3 (GluePort String))
          (ppj : ∀ k : Fin j', Blocks.extract (Tile.Construction.Model.Repr.blockScale
              code.tiles.length) st.1
            (Tile.Construction.Encoding.GridLayout.slice.embed b)
            ((Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).station side
                k.val) = some (ptj k))
          (pcj : ∀ k : Fin j', (Tile.Construction.Platform.Construction.layout code hcode hseed 0
              []).IsPass side k.val
            (ptj k)), ¬ j < j' := by
        intro j j' tkj tpj tcj ptj ppj pcj hlt
        have e := (ppj ⟨j,hlt⟩).symm.trans tpj
        cases e
        exact (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).take_not_pass
            side j _ tcj
          (pcj ⟨j,hlt⟩)
      have hi : i = i' := by
        rcases lt_trichotomy i i' with h | h | h
        · exact absurd h (key i i' tk tp tc pt' pp' pc')
        · exact h
        · exact absurd h (key i' i tk' tp' tc' pt pp pc)
      subst hi
      rfl

namespace TowerData

variable (T : TowerData code hcode hseed)

/-- The birth-stage rank of an occurrence. -/
def rk (n : ℕ) (o : T.Occ n) : ℕ := (T.cs n).history.rank o

theorem rk_injective {n : ℕ} {a b : T.Occ n} (h : T.rk n a = T.rk n b) : a = b :=
  Tile.Construction.Progress.ReceiverIdentity.rank_injective _ h

/-- Birth stage and birth rank; off the sites, the bottom. -/
def meas (p : Position 3) : ℕ ×ₗ ℕ :=
  if h : T.Present p then toLex (T.birth p + 1,T.rk (T.birth p) (T.birthOcc h)) else toLex (0,0)

theorem rk_birthOcc {p : Position 3} (hp : T.Present p) {n : ℕ} (hn : T.birth p = n)
    (z : T.Occ n) (hz : T.pos n z = p) : T.rk (T.birth p) (T.birthOcc hp) = T.rk n z := by
  subst hn
  rw [T.occ_eq ((T.birthOcc_pos hp).trans hz.symm)]

theorem not_present_of_seed {p : Position 3} {t : TileType 3 (GluePort String)}
    (h : (simulator code hcode hseed).seed p = some t) : ¬ T.Present p := by
  rintro ⟨n,o,rfl⟩
  rw [T.occ_nonseed n o] at h
  cases h

theorem meas_lt_of_occ {p : Position 3} (hp : T.Present p) (z : T.Occ (T.birth p))
    (hz : T.rk _ z < T.rk _ (T.birthOcc hp)) : T.meas (T.pos _ z) < T.meas p := by
  have hq : T.Present (T.pos _ z) := T.present_pos _ z
  have hle : T.birth (T.pos _ z) ≤ T.birth p := T.birth_le z rfl
  unfold meas
  rw [dif_pos hq,dif_pos hp,Prod.Lex.lt_iff]
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl (by simp only [ofLex_toLex]; omega)
  · refine Or.inr ⟨by simp only [ofLex_toLex]; omega,?_⟩
    simp only [ofLex_toLex]
    rw [T.rk_birthOcc hq heq z rfl]
    exact hz

theorem meas_lt_of_seed {p q : Position 3} (hp : T.Present p) (hq : ¬ T.Present q) :
    T.meas q < T.meas p := by
  unfold meas
  rw [dif_pos hp,dif_neg hq,Prod.Lex.lt_iff]
  exact Or.inl (by simp only [ofLex_toLex]; omega)

/-- The decoder cells of a represented decoration. -/
def decCells {n : ℕ} {x : T.Occ n} {po co : Position 2}
    (d : ParentDecoration (T.cs n).history x po co) : Finset (Position 3) :=
  match d with
  | .same _ => ∅
  | .represented dc => dc.commit.witness.cells.image
      (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
          (Tile.Construction.Encoding.GridLayout.slice.embed po))

/-- The sites of the Commit decorating the raw birth parent. -/
def atomPreds (n : ℕ) (o : T.Occ n) : Finset (Position 3) :=
  if hq : ∃ q : T.Occ n, ((T.cs n).raw.parent o).atom.ref = .birth (T.rk n q) then
    T.decCells ((T.cs n).ancestry.represented_parent o (Classical.choose hq)
      (Classical.choose_spec hq))
  else ∅

/-- The receiver HEAD site, when distinct. -/
def headPreds (n : ℕ) (o : T.Occ n) : Finset (Position 3) :=
  match T.reg n o with
  | .receiver c _ => if c.headPosition = T.pos n o then ∅ else {c.headPosition}
  | _ => ∅

/-- Immediate predecessors, read in the birth stage. -/
def preds (p : Position 3) : Finset (Position 3) :=
  if h : T.Present p then T.headPreds _ (T.birthOcc h) ∪ T.atomPreds _ (T.birthOcc h) else ∅

theorem decCells_congr {n : ℕ} {o q q' : T.Occ n}
    (hq : ((T.cs n).raw.parent o).atom.ref = .birth (T.rk n q))
    (hq' : ((T.cs n).raw.parent o).atom.ref = .birth (T.rk n q')) (e : q = q') :
    T.decCells ((T.cs n).ancestry.represented_parent o q hq) =
      T.decCells ((T.cs n).ancestry.represented_parent o q' hq') := by
  subst e; rfl

theorem atomPreds_eq {n : ℕ} {o q : T.Occ n}
    (hq : ((T.cs n).raw.parent o).atom.ref = .birth (T.rk n q)) :
    T.atomPreds n o = T.decCells ((T.cs n).ancestry.represented_parent o q hq) := by
  have hex : ∃ q : T.Occ n, ((T.cs n).raw.parent o).atom.ref = .birth (T.rk n q) := ⟨q,hq⟩
  unfold atomPreds
  rw [dif_pos hex]
  apply T.decCells_congr
  apply T.rk_injective
  have := (Classical.choose_spec hex).symm.trans hq
  injection this

theorem mem_headPreds {n : ℕ} {o : T.Occ n} {x : Position 3} (h : x ∈ T.headPreds n o) :
    ∃ (c : ReceiverContext code) (role : ReceiverRole hcode hseed c),
      T.reg n o = .receiver c role ∧ x = c.headPosition ∧ c.headPosition ≠ T.pos n o := by
  unfold headPreds at h
  split at h
  next c role hr =>
    split_ifs at h with hne
    · simp at h
    · exact ⟨c,role,hr,Finset.mem_singleton.mp h,hne⟩
  all_goals simp at h

theorem mem_atomPreds {n : ℕ} {o : T.Occ n} {x : Position 3} (h : x ∈ T.atomPreds n o) :
    ∃ (q : T.Occ n) (hq : ((T.cs n).raw.parent o).atom.ref = .birth (T.rk n q))
      (dc : DecoratedCommit (T.cs n).history o (T.reg n q).owner)
      (cell : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length)),
      (T.cs n).ancestry.represented_parent o q hq = .represented dc ∧
      cell ∈ dc.commit.witness.cells ∧
      x = Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (Tile.Construction.Encoding.GridLayout.slice.embed (T.reg n q).owner) cell := by
  unfold atomPreds at h
  split_ifs at h with hex
  · generalize hd : (T.cs n).ancestry.represented_parent o (Classical.choose hex)
      (Classical.choose_spec hex) = d at h
    cases d with
    | same e => simp [decCells] at h
    | represented dc =>
      simp only [decCells,Finset.mem_image] at h
      obtain ⟨cell,hc,rfl⟩ := h
      exact ⟨_,_,dc,cell,hd,hc,rfl⟩
  · simp at h

/-- The atom sites of a Commit decoration are strictly below the decorated site. -/
theorem commit_cell_meas_lt {p : Position 3} (hp : T.Present p) {po : Position 2}
    (dc : DecoratedCommit (T.cs (T.birth p)).history (T.birthOcc hp) po)
    {cell : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length)}
    (hc : cell ∈ dc.commit.witness.cells) :
    T.meas (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed po) cell) < T.meas p := by
  have m : dc.commit.witness.ContainsCell cell := by
    unfold ExactDecoderWitness.ContainsCell; exact hc
  obtain ⟨hpos,-⟩ := Tile.Construction.Tower.DecorationReindex.commitAtom_spec dc cell m
  rw [← hpos]
  have hb := (commitAtom dc cell m).bound
  have he := (commitAtom dc cell m).earlier
  rcases hr : (commitAtom dc cell m).ref with q | k
  · rw [hr] at hb
    obtain ⟨hq,hs⟩ := hb
    rw [hq] at hs
    exact T.meas_lt_of_seed hp (T.not_present_of_seed hs)
  · rw [hr] at hb he
    change (T.cs (T.birth p)).history.lookup k =
      some ((commitAtom dc cell m).position,(commitAtom dc cell m).tile) at hb
    obtain ⟨z,hz,zpos,-⟩ := Tile.Construction.Tower.BindingReindex.lookup_some _ hb
    change k < (T.cs (T.birth p)).history.rank (T.birthOcc hp) at he
    have := T.meas_lt_of_occ hp z (by unfold rk; rw [hz]; exact he)
    unfold pos at this
    rwa [zpos] at this

theorem pred_lt {x p : Position 3} (h : x ∈ T.preds p) : T.meas x < T.meas p := by
  unfold preds at h
  split_ifs at h with hp
  · rcases Finset.mem_union.mp h with h | h
    · obtain ⟨c,role,hr,rfl,hne⟩ := T.mem_headPreds h
      have hb := ((T.cs (T.birth p)).ancestry.registration (T.birthOcc hp)).root_bound
      change (T.reg _ (T.birthOcc hp)).RootBound _ _ at hb
      rw [hr] at hb
      obtain ⟨⟨z,-,hle,hpos,-⟩,-⟩ := hb
      have hzo : z ≠ T.birthOcc hp := by
        rintro rfl; exact hne (hpos.symm.trans rfl)
      have hlt : T.rk _ z < T.rk _ (T.birthOcc hp) := by
        rcases Nat.lt_or_eq_of_le hle with hl | hl
        · exact hl
        · exact absurd (T.rk_injective hl) hzo
      have := T.meas_lt_of_occ hp z hlt
      unfold pos at this
      rwa [hpos] at this
    · obtain ⟨q,hq,dc,cell,-,hc,rfl⟩ := T.mem_atomPreds h
      exact T.commit_cell_meas_lt hp dc hc
  · simp at h

theorem wf_preds : WellFounded (fun x p => x ∈ T.preds p) :=
  Subrelation.wf (fun h => T.pred_lt h) (InvImage.wf T.meas wellFounded_lt)

/-- The decode height of a site. -/
def d : Position 3 → ℕ :=
  T.wf_preds.fix (fun p IH =>
    if T.Present p then 1 + norm3 p + (T.preds p).attach.sup (fun x => IH x.1 x.2) else norm3 p)

theorem d_eq (p : Position 3) : T.d p =
    if T.Present p then 1 + norm3 p + (T.preds p).attach.sup (fun x => T.d x.1) else norm3 p := by
  unfold d
  rw [WellFounded.fix_eq]

theorem present_of_mem_preds {x p : Position 3} (h : x ∈ T.preds p) : T.Present p := by
  unfold preds at h
  split_ifs at h with hp
  · exact hp
  · simp at h

theorem d_pred {x p : Position 3} (h : x ∈ T.preds p) : T.d x < T.d p := by
  have hp := T.present_of_mem_preds h
  rw [T.d_eq p,if_pos hp]
  have : T.d x ≤ (T.preds p).attach.sup (fun x => T.d x.1) :=
    Finset.le_sup (f := fun x : {x // x ∈ T.preds p} => T.d x.1) (Finset.mem_attach _ ⟨x,h⟩)
  omega

theorem one_le_d {p : Position 3} (hp : T.Present p) : 1 ≤ T.d p := by
  rw [T.d_eq p,if_pos hp]; omega

/-- The cell set of a decoder witness of `b` in the limit, or empty. -/
def cellsOf (b : Position 2) : Finset (Blocks.Offset 3
    (Tile.Construction.Model.Repr.blockScale code.tiles.length)) :=
  if h : ∃ t, Nonempty (ExactDecoderWitness code hcode hseed T.finish b t) then
    (Classical.choice (Classical.choose_spec h)).cells
  else ∅

theorem cellsOf_eq {b : Position 2} {t : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed T.finish b t) : T.cellsOf b = w.cells := by
  unfold cellsOf
  rw [dif_pos ⟨t,⟨w⟩⟩]
  exact witness_cells_eq _ _

theorem cellsOf_sub {A : (simulator code hcode hseed).State} {b : Position 2}
    {t : TileType 2 (GluePort code.Label)} (w : ExactDecoderWitness code hcode hseed A b t)
    (sub : Configuration.IsSubconfiguration A.1 T.finish.1) : w.cells = T.cellsOf b := by
  rw [T.cellsOf_eq (Tile.Construction.Tower.WitnessTransfer.transferSub w sub)]
  exact (Tile.Construction.Tower.WitnessTransfer.transfer_cells w _).symm

/-- Every Commit decoration of a stage has the limit cells of its block. -/
theorem decoration_cells {n : ℕ} {x : T.Occ n} {po : Position 2}
    (dc : DecoratedCommit (T.cs n).history x po) : dc.commit.witness.cells = T.cellsOf po :=
  T.cellsOf_sub dc.commit.witness
    (fun q v h => T.boundary_le_finish n q v (Tile.Construction.Invariant.ParentPresent.past_sub x
        dc.commit.past q v h))

theorem center_mem_cells {st : (simulator code hcode hseed).State} {b : Position 2}
    {t : TileType 2 (GluePort code.Label)} (w : ExactDecoderWitness code hcode hseed st b t) :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center ∈ w.cells := by
  cases w
  · exact Finset.mem_singleton_self _
  · exact Finset.mem_insert_self _ _

/-- The decoded owner of every stage record decodes in the limit. -/
theorem dec_owner (n : ℕ) (o : T.Occ n) : Tile.Construction.Tower.HseKeep.Dec T.finish
    (T.reg n o).owner := by
  obtain ⟨tile,ht⟩ := (T.cs n).owner_decoded o
  have hrep : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice
      (T.chain.boundary n).1 (T.reg n o).owner = some tile := by
    rw [(T.cs n).decode_eq]; exact ht
  rw [Tile.Construction.Tower.HseKeep.represented_eq_decode] at hrep
  obtain ⟨w⟩ := ExactDecoderWitness.nonempty_of_decode hrep
  exact Tile.Construction.Tower.HseKeep.dec_of_witness w (T.boundary_le_finish n)

theorem center_mem_cellsOf {b : Position 2} (h : Tile.Construction.Tower.HseKeep.Dec T.finish b) :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center ∈
        T.cellsOf b := by
  obtain ⟨t,ht⟩ := h
  rw [Tile.Construction.Tower.HseKeep.represented_eq_decode] at ht
  obtain ⟨w⟩ := ExactDecoderWitness.nonempty_of_decode ht
  rw [T.cellsOf_eq w]
  exact center_mem_cells w

/-- One more than the height of the limit decoder cells of `b`. -/
def hgt (b : Position 2) : ℕ :=
  1 + (T.cellsOf b).sup (fun c => T.d (Blocks.cellOf
      (Tile.Construction.Model.Repr.blockScale code.tiles.length)
    (Tile.Construction.Encoding.GridLayout.slice.embed b) c))

theorem d_lt_hgt {b : Position 2} {c : Blocks.Offset 3
                                    (Tile.Construction.Model.Repr.blockScale code.tiles.length)}
    (hc : c ∈ T.cellsOf b) :
    T.d (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (Tile.Construction.Encoding.GridLayout.slice.embed b) c) <
      T.hgt b := by
  have := Finset.le_sup (f := fun c => T.d (Blocks.cellOf
      (Tile.Construction.Model.Repr.blockScale code.tiles.length)
    (Tile.Construction.Encoding.GridLayout.slice.embed b) c)) hc
  unfold hgt; omega

theorem hgt_le_of_cells {b : Position 2} {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ c ∈ T.cellsOf b, T.d (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale
        code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed b) c) < k) : T.hgt b ≤ k := by
  unfold hgt
  have : (T.cellsOf b).sup (fun c => T.d (Blocks.cellOf
      (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed b) c)) < k :=
    (Finset.sup_lt_iff (show (⊥ : ℕ) < k by rw [Nat.bot_eq_zero]; omega)).mpr h
  omega

/-- The level of a receiver context: its receiver, and its incoming sender
unless it is the literal seed entry. -/
def recvLvl (c : ReceiverContext code) : ℕ :=
  match c.gate with
  | .birth _ => max (T.hgt c.receiver) (T.hgt c.original.sender)
  | .seed _ => T.hgt c.receiver

/-- The level of a source record. -/
def lvl : AuthSource code hcode hseed → ℕ
  | .receiver c _ => T.recvLvl c
  | .selectStation role _ => T.hgt role.word.sender
  | .selectReturn role _ => T.hgt role.word.sender
  | .dispatch role => T.hgt role.owner
  | .outgoing role => T.hgt role.owner

theorem recvLvl_birth {c : ReceiverContext code} {k : ℕ} (hg : c.gate = .birth k) :
    T.recvLvl c = max (T.hgt c.receiver) (T.hgt c.original.sender) := by
  unfold recvLvl; rw [hg]

theorem recvLvl_seed {c : ReceiverContext code} {q : Position 3} (hg : c.gate = .seed q) :
    T.recvLvl c = T.hgt c.receiver := by
  unfold recvLvl; rw [hg]

theorem hgt_le_recvLvl (c : ReceiverContext code) : T.hgt c.receiver ≤ T.recvLvl c := by
  cases hg : c.gate with
  | seed q => rw [T.recvLvl_seed hg]
  | birth k => rw [T.recvLvl_birth hg]; exact le_max_left _ _

theorem recvLvl_reindex (f : ℕ → ℕ) (c : ReceiverContext code) :
    T.recvLvl (SourceTransport.receiverContext f c) = T.recvLvl c := by
  unfold recvLvl
  simp only [SourceTransport.receiverContext]
  cases c.gate <;> rfl

theorem hgt_owner_le_lvl (s : AuthSource code hcode hseed) : T.hgt s.owner ≤ T.lvl s := by
  cases s with
  | receiver c role => exact T.hgt_le_recvLvl c
  | _ => exact le_refl _

theorem lvl_nonreceiver {s : AuthSource code hcode hseed}
    (h : ∀ (c : ReceiverContext code) (r : ReceiverRole hcode hseed c), s ≠ .receiver c r) :
    T.lvl s = T.hgt s.owner := by
  cases s with
  | receiver c r => exact absurd rfl (h c r)
  | _ => rfl

theorem lvl_receiver_birth {c : ReceiverContext code} {r : ReceiverRole hcode hseed c} {k : ℕ}
    (hg : c.gate = .birth k) :
    T.lvl (.receiver c r) = max (T.hgt c.receiver) (T.hgt c.original.sender) :=
  T.recvLvl_birth hg

theorem lvl_receiver_seed {c : ReceiverContext code} {r : ReceiverRole hcode hseed c}
    {q : Position 3} (hg : c.gate = .seed q) : T.lvl (.receiver c r) = T.hgt c.receiver :=
  T.recvLvl_seed hg

/-- A record transported to a receiver came from a receiver of the same anchored context. -/
theorem source_receiver_inv {f : ℕ → ℕ} {a : AuthSource code hcode hseed}
    {c : ReceiverContext code} {r : ReceiverRole hcode hseed c}
    (h : SourceTransport.Source f a (.receiver c r)) :
    ∃ (c0 : ReceiverContext code) (r0 : ReceiverRole hcode hseed c0),
      a = .receiver c0 r0 ∧ c = SourceTransport.receiverContext f c0 ∧
        SourceTransport.receiverIndex r = SourceTransport.receiverIndex r0 := by
  cases a with
  | receiver c0 r0 => exact ⟨c0,r0,rfl,h.1,h.2⟩
  | _ => exact h.elim

theorem lvl_source {f : ℕ → ℕ} {a b : AuthSource code hcode hseed}
    (h : SourceTransport.Source f a b) : T.lvl b = T.lvl a := by
  cases b with
  | receiver c r =>
    obtain ⟨c0,r0,rfl,rfl,-⟩ := source_receiver_inv h
    exact T.recvLvl_reindex f c0
  | _ =>
    have ho := Tile.Construction.Tower.OwnerTransport.source_owner f h
    cases a with
    | receiver c0 r0 => exact h.elim
    | _ =>
      rw [T.lvl_nonreceiver (by intro c r hc; cases hc),
        T.lvl_nonreceiver (by intro c r hc; cases hc),ho]

theorem lvl_of_pos {n m : ℕ} (o : T.Occ n) (o' : T.Occ m) (hp : T.pos m o' = T.pos n o) :
    T.lvl (T.reg m o') = T.lvl (T.reg n o) := by
  rcases le_total n m with h | h
  · obtain ⟨f,hf⟩ := T.source_of_pos h o o' hp
    exact T.lvl_source hf
  · obtain ⟨f,hf⟩ := T.source_of_pos h o' o hp.symm
    exact (T.lvl_source hf).symm

/-- The stage-independent level of a site. -/
def M (p : Position 3) : ℕ := if h : T.Present p then T.lvl (T.reg (T.birth p) (T.birthOcc h)) else
                                                        0

theorem M_pos (n : ℕ) (o : T.Occ n) : T.M (T.pos n o) = T.lvl (T.reg n o) := by
  have hp := T.present_pos n o
  unfold M; rw [dif_pos hp]
  exact T.lvl_of_pos o _ (T.birthOcc_pos hp)

theorem handoff_q6_sender {piece : SourcePiece} {frame : NativeFrame} {word : WordVersion}
    {parity : Bool} {frame' : NativeFrame}
    (h : piece.handoff frame = some (.q6 word parity frame')) :
    word.sender = piece.context.word.sender := by
  cases piece <;> simp only [SourcePiece.handoff,travelReceiver] at h <;>
    first
      | (cases h; rfl)
      | (cases h)
      | (split at h <;> first | (cases h; rfl) | (cases h))

theorem sender_ne_receiver (c : ReceiverContext code) : c.original.sender ≠ c.receiver := by
  rw [c.sender_eq]
  intro h
  apply Tile.Construction.Model.ServiceInstallLayout.sideStep_ne_zero c.side
  have h' : Tile.Construction.Model.ServiceInstallLayout.sideStep c.side + c.receiver = 0 +
      c.receiver := by
    rw [zero_add]; exact h
  exact add_right_cancel h'

/-- Lemma 5.1 at the birth stage. -/
theorem sender_le_head_birth {p : Position 3} (hp : T.Present p) {c : ReceiverContext code}
    {col : Fin c.original.bits.length} {idx : Fin (c.q6Moves col).length}
    (hreg : T.reg (T.birth p) (T.birthOcc hp) = .receiver c (.q6 col idx))
    (hcol : col.val = 0) (hidx : idx.val = 0) {k : ℕ} (hg : c.gate = .birth k) :
    T.hgt c.original.sender ≤ T.d p := by
  set n := T.birth p
  set o := T.birthOcc hp
  have hop : T.pos n o = p := T.birthOcc_pos hp
  rcases (T.cs n).ancestry.source_edge o with hinit | ⟨q,hq,hedge⟩
  · change (T.reg n o).Initial _ _ at hinit
    rw [hreg] at hinit
    obtain ⟨anchor,hrest⟩ := hinit
    have hgs := hrest.2.2.2.2.1
    rw [hg] at hgs
    cases hgs
  · change AuthSourceEdge _ (T.reg n q) (T.reg n o) at hedge
    rw [hreg] at hedge
    generalize hs : T.reg n q = s at hedge
    cases hedge with
    | receiver _ before _ edge =>
      exfalso
      cases edge with
      | q6 _ i j next => omega
      | q6Column _ _ i j column => omega
    | outgoingReceiver before _ column index target =>
      have hown : (T.reg n q).owner = c.original.sender := by
        rw [hs]
        exact (handoff_q6_sender target).symm
      have hrq : ((T.cs n).raw.parent o).atom.ref = .birth (T.rk n q) := hq
      have hdec := (T.cs n).ancestry.represented_parent o q hrq
      have hcells := T.atomPreds_eq hrq
      generalize hd : (T.cs n).ancestry.represented_parent o q hrq = dd at hcells
      cases dd with
      | same e =>
        exfalso
        change (T.reg n q).owner = (T.reg n o).owner at e
        rw [hown,hreg] at e
        exact sender_ne_receiver c e
      | represented dc =>
        have hcs : dc.commit.witness.cells = T.cellsOf (T.reg n q).owner := T.decoration_cells dc
        rw [hown] at hcs
        apply T.hgt_le_of_cells (T.one_le_d hp)
        intro cell hcell
        have hmem : Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
            (Tile.Construction.Encoding.GridLayout.slice.embed c.original.sender) cell ∈
                T.preds p := by
          unfold preds
          rw [dif_pos hp]
          apply Finset.mem_union_right
          change _ ∈ T.atomPreds n o
          rw [hcells]
          simp only [decCells,Finset.mem_image]
          refine ⟨cell,?_,?_⟩
          swap
          · change Blocks.cellOf _ (Tile.Construction.Encoding.GridLayout.slice.embed
              (T.reg n q).owner) cell = _
            rw [hown]
          rw [hcs]
          exact hcell
        exact T.d_pred hmem

/-- Lemma 5.1 at any stage. -/
theorem sender_le_head {n : ℕ} {z : T.Occ n} {c : ReceiverContext code}
    {col : Fin c.original.bits.length} {idx : Fin (c.q6Moves col).length}
    (hreg : T.reg n z = .receiver c (.q6 col idx)) (hcol : col.val = 0) (hidx : idx.val = 0)
    {k : ℕ} (hg : c.gate = .birth k) : T.hgt c.original.sender ≤ T.d (T.pos n z) := by
  have hp := T.present_pos n z
  obtain ⟨f,hf⟩ := T.source_of_pos (T.birth_le z rfl) (T.birthOcc hp) z (T.birthOcc_pos hp).symm
  rw [hreg] at hf
  obtain ⟨c0,r0,h0,rfl,hidx0⟩ := source_receiver_inv hf
  cases r0 with
  | q6 col0 idx0 =>
    simp only [SourceTransport.receiverIndex,Prod.mk.injEq] at hidx0
    have hg0 : ∃ k0, c0.gate = .birth k0 := by
      change c0.gate.reindex f = _ at hg
      cases hc : c0.gate with
      | seed q => rw [hc] at hg; cases hg
      | birth k0 => exact ⟨k0,rfl⟩
    obtain ⟨k0,hk0⟩ := hg0
    have := T.sender_le_head_birth hp h0 (by omega) (by omega) hk0
    exact this
  | _ => simp [SourceTransport.receiverIndex] at hidx0

/-- A receiver record's HEAD site is at or below it. -/
theorem d_head_le {n : ℕ} {z zh : T.Occ n} {c : ReceiverContext code}
    {role : ReceiverRole hcode hseed c} (hreg : T.reg n z = .receiver c role)
    (hzh : T.pos n zh = c.headPosition) : T.d (T.pos n zh) ≤ T.d (T.pos n z) := by
  by_cases he : T.pos n zh = T.pos n z
  · rw [he]
  apply le_of_lt
  have hp := T.present_pos n z
  obtain ⟨f,hf⟩ := T.source_of_pos (T.birth_le z rfl) (T.birthOcc hp) z (T.birthOcc_pos hp).symm
  rw [hreg] at hf
  obtain ⟨c0,r0,h0,hc,-⟩ := source_receiver_inv hf
  apply T.d_pred
  unfold preds
  rw [dif_pos hp]
  apply Finset.mem_union_left
  have hhp : c0.headPosition = c.headPosition := by rw [hc]; rfl
  unfold headPreds
  rw [h0]
  simp only
  rw [if_neg (by rw [T.birthOcc_pos hp,hhp,← hzh]; exact he),Finset.mem_singleton,hhp,hzh]

theorem lvl_le_of_cell {n : ℕ} (z : T.Occ n) {b : Position 2}
    {cell : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length)}
        (hc : cell ∈ T.cellsOf b)
    (hpos : T.pos n z = Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed b) cell)
    (hown : (T.reg n z).owner = b) : T.lvl (T.reg n z) ≤ T.hgt b := by
  have hlt : T.d (T.pos n z) < T.hgt b := by rw [hpos]; exact T.d_lt_hgt hc
  rcases hr : T.reg n z with ⟨c,role⟩ | ⟨role,ch⟩ | ⟨role,ch⟩ | role | role
  · rw [hr] at hown
    change c.receiver = b at hown
    cases hg : c.gate with
    | seed q => rw [T.lvl_receiver_seed hg,hown]
    | birth k =>
      rw [T.lvl_receiver_birth hg,hown,max_le_iff]
      refine ⟨le_refl _,?_⟩
      obtain ⟨zh,-,⟨col,idx,hzq,hcol,hidx⟩,-,hzh,-⟩ :=
        Tile.Construction.Progress.ReceiverIdentity.receiver_head_root (T.cs n).ancestry (show
          ((T.cs n).ancestry.registration z).source = .receiver c role from hr)
      have h1 := T.sender_le_head (z := zh) hzq hcol hidx hg
      have h2 := T.d_head_le hr hzh
      omega
  all_goals
    rw [hr] at hown
    rw [T.lvl_nonreceiver (by intro c r hc; cases hc),hown]

/-- A claim, RET or C′/D′ record bounds its incoming sender by its receiver. -/
theorem sender_le_of_afterClaim {n : ℕ} (z : T.Occ n) {c : ReceiverContext code}
    {role : ReceiverRole hcode hseed c} (hreg : T.reg n z = .receiver c role)
    (hrole : Tile.Construction.Invariant.SourceAncestry.AfterClaim role) :
    T.lvl (.receiver c role) = T.hgt c.receiver := by
  obtain ⟨y,-,hy⟩ := Tile.Construction.Invariant.SourceAncestry.claim_ancestor (T.cs n).ancestry z c
      role hreg hrole
  have hyc : T.reg n y = .receiver c .claim := hy
  have hcen := T.center_mem_cellsOf (T.dec_owner n y)
  rw [hyc] at hcen
  change _ ∈ T.cellsOf c.receiver at hcen
  have hpos : T.pos n y = Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed c.receiver)
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center := by
    have hnode := ((T.cs n).ancestry.registration y).node_eq
    rw [hy] at hnode
    have : (AuthSource.move (hcode := hcode) (hseed := hseed) (.receiver c .claim)).1 =
        ((T.cs n).history.placement y).position := congrArg Prod.fst hnode
    unfold pos
    rw [← this,Tile.Construction.Invariant.RootOwnership.layout_center]
    exact Tile.Construction.Intake.ReceiverCube.context_centre (hcode := hcode) (hseed := hseed) c
  have hca := T.lvl_le_of_cell y hcen hpos (by rw [hyc]; rfl)
  rw [hyc] at hca
  have hle : T.lvl (.receiver c role) ≤ T.hgt c.receiver := by
    cases hg : c.gate with
    | seed q => rw [T.lvl_receiver_seed hg]
    | birth k =>
      rw [T.lvl_receiver_birth hg (r := .claim)] at hca
      rw [T.lvl_receiver_birth hg]
      exact hca
  exact le_antisymm hle (T.hgt_owner_le_lvl (.receiver c role))

/-- The sites of level at most `m`. -/
def F (m : ℕ) : Set (Position 3) := {p | T.Present p ∧ T.M p ≤ m}

end TowerData

end

end Tile.Construction.Tower.Sites


