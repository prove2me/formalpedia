-- Prove2me | Definitions.hex_e8.hex_7e.Def_Tile_Construction_Tower_Enumeration
-- name    : Tile_Construction_Tower_Enumeration
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-27T15:50:21.574869+00:00
-- url     : https://prove2.me/theorems/e87e56f5-6b21-5681-b11a-490e2d3145c3
-- title:
--   Tile.Construction.Tower.Enumeration
-- statement:
--   # A dependency rank -/.
--
--   Definition layer of module `Tile.Construction.Tower.Enumeration` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/Enumeration.lean

import Definitions.hex_dc.hex_7e.Def_Tile_Construction_Tower_Chronology_part2

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.System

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

section Rank

variable {V : Type*}

theorem not_transGen_self {R : V → V → Prop} (hwf : WellFounded R) (x : V) :
    ¬ Relation.TransGen R x x :=
  WellFounded.induction (C := fun y => ¬ Relation.TransGen R y y) hwf.transGen x
    (fun y ih hy => ih y hy hy)

theorem dependencyRank_exists [Countable V] (R : V → V → Prop) (hwf : WellFounded R)
    (hfin : ∀ y, Set.Finite {x | Relation.TransGen R x y}) :
    ∃ k : V → ℕ, Function.Injective k ∧ (∀ x y, R x y → k x < k y) ∧
      ∀ y n, n < k y → ∃ x, k x = n := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat V
  let A : V → Finset V := fun y => (hfin y).toFinset
  let L : V → ℕ := fun y => (insert y (A y)).sup e
  let key : V → Lex (ℕ × Lex (ℕ × ℕ)) := fun y => toLex (L y,toLex ((A y).card,e y))
  have hA : ∀ x y, x ∈ A y ↔ Relation.TransGen R x y := fun x y => by
    simp only [A,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
  have hsub : ∀ x y, Relation.TransGen R x y → insert x (A x) ⊆ A y := by
    intro x y hxy z hz
    rw [Finset.mem_insert] at hz
    rw [hA]
    rcases hz with rfl | hz
    · exact hxy
    · exact ((hA z x).mp hz).trans hxy
  have he_le : ∀ x, e x ≤ L x := fun x => Finset.le_sup (f := e) (Finset.mem_insert_self x _)
  have hkeyL : ∀ x y, key x < key y → L x ≤ L y := by
    intro x y h
    rcases Prod.Lex.lt_iff.mp h with h | ⟨h,-⟩
    · exact h.le
    · exact h.le
  have hkey : ∀ x y, Relation.TransGen R x y → key x < key y := by
    intro x y hxy
    have hs := hsub x y hxy
    have hL : L x ≤ L y := by
      apply Finset.sup_le
      intro z hz
      exact Finset.le_sup (f := e) (Finset.mem_insert_of_mem (hs hz))
    have hcard : (A x).card < (A y).card := by
      apply Finset.card_lt_card
      refine ⟨fun z hz => hs (Finset.mem_insert_of_mem hz),fun h => ?_⟩
      have : x ∈ A x := h (hs (Finset.mem_insert_self x _))
      exact not_transGen_self hwf x ((hA x x).mp this)
    rcases hL.lt_or_eq with hlt | heq
    · exact Prod.Lex.lt_iff.mpr (Or.inl hlt)
    · exact Prod.Lex.lt_iff.mpr (Or.inr ⟨heq,Prod.Lex.lt_iff.mpr (Or.inl hcard)⟩)
  have hkey_inj : ∀ x y, key x = key y → x = y := by
    intro x y h
    have h2 := congrArg (fun q => (ofLex (ofLex q).2).2) h
    exact he h2
  have hlow : ∀ y, Set.Finite {x | key x < key y} := by
    intro y
    apply ((Set.finite_Iic (L y)).preimage he.injOn).subset
    intro x hx
    exact le_trans (he_le x) (hkeyL x y hx)
  let B : V → Finset V := fun y => (hlow y).toFinset
  have hB : ∀ x y, x ∈ B y ↔ key x < key y := fun x y => by
    simp only [B,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
  let k : V → ℕ := fun y => (B y).card
  have hmono : ∀ x y, key x < key y → k x < k y := by
    intro x y h
    apply Finset.card_lt_card
    refine ⟨fun z hz => (hB z y).mpr (lt_trans ((hB z x).mp hz) h),fun hsub => ?_⟩
    exact lt_irrefl _ ((hB x x).mp (hsub ((hB x y).mpr h)))
  refine ⟨k,?_,fun x y h => hmono x y (hkey x y (Relation.TransGen.single h)),?_⟩
  · intro x y h
    by_contra hne
    rcases lt_trichotomy (key x) (key y) with hlt | heq | hgt
    · exact (hmono x y hlt).ne h
    · exact hne (hkey_inj x y heq)
    · exact (hmono y x hgt).ne h.symm
  · intro y n hn
    have himg : (B y).image k = Finset.range (k y) := by
      apply Finset.eq_of_subset_of_card_le
      · intro m hm
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_range.mpr (hmono x y ((hB x y).mp hx))
      · rw [Finset.card_range,Finset.card_image_of_injOn]
        intro a _ b _ hab
        by_contra hne
        rcases lt_trichotomy (key a) (key b) with hlt | heq | hgt
        · exact (hmono a b hlt).ne hab
        · exact hne (hkey_inj a b heq)
        · exact (hmono b a hgt).ne hab.symm
    have : n ∈ (B y).image k := by rw [himg]; exact Finset.mem_range.mpr hn
    obtain ⟨x,-,hx⟩ := Finset.mem_image.mp this
    exact ⟨x,hx⟩

end Rank

section Run

variable {d : ℕ} {Label : Type*} [DecidableEq Label] {S : System d Label} {start : S.State}

theorem placement_ext {x y : S.Placement} (h1 : x.position = y.position) (h2 : x.tile = y.tile) :
    x = y := by
  cases x; cases y; cases h1; cases h2; rfl

/-- Placements with an injective gapless rank and earlier threshold parents. -/
structure Plan (S : System d Label) (start : S.State) where
  V : Type
  node : V → S.Placement
  k : V → ℕ
  inj : Function.Injective k
  gap : ∀ v n, n < k v → ∃ w, k w = n
  pos_inj : ∀ v w, (node v).position = (node w).position → v = w
  vacant : ∀ v, start.1 (node v).position = none
  tile_mem : ∀ v, (node v).tile ∈ S.tileSet
  parent : ∀ v,
    (∃ q t, start.1 q = some t ∧ ThresholdRouteStep S.temperature S.glue.interactionLaw (q,t)
        ((node v).position,(node v).tile)) ∨
      ∃ w, k w < k v ∧ ThresholdRouteStep S.temperature S.glue.interactionLaw
        ((node w).position,(node w).tile) ((node v).position,(node v).tile)

namespace Plan

variable (P : Plan S start)

/-- The cells after attaching every member of rank `< i`. -/
def Inv (i : ℕ) (s : S.State) : Prop :=
  ∀ p t, s.1 p = some t ↔
    start.1 p = some t ∨ ∃ v, P.k v < i ∧ (P.node v).position = p ∧ (P.node v).tile = t

theorem inv_zero : P.Inv 0 start := by
  intro p t
  simp only [Nat.not_lt_zero,false_and,exists_false,or_false]

theorem canAttach_of_inv {i : ℕ} {s : S.State} (hs : P.Inv i s) {v : P.V} (hv : P.k v = i) :
    S.CanAttach s (P.node v).position (P.node v).tile := by
  have hfree : Configuration.Vacant s.1 (P.node v).position := by
    unfold Configuration.Vacant
    cases h : s.1 (P.node v).position with
    | none => rfl
    | some t =>
      exfalso
      rcases (hs _ t).mp h with h0 | ⟨w,hw,hpos,-⟩
      · rw [P.vacant v] at h0; cases h0
      · have := P.pos_inj w v hpos
        subst this
        omega
  rcases P.parent v with ⟨q,t,hq,hroute⟩ | ⟨w,hw,hroute⟩
  · exact System.CanAttach.of_thresholdRouteStep S s ((hs q t).mpr (Or.inl hq))
      (P.tile_mem v) hfree hroute
  · exact System.CanAttach.of_thresholdRouteStep S s
      ((hs _ _).mpr (Or.inr ⟨w,hv ▸ hw,rfl,rfl⟩)) (P.tile_mem v) hfree hroute

theorem inv_attach {i : ℕ} {s : S.State} (hs : P.Inv i s) {v : P.V} (hv : P.k v = i)
    (h : S.CanAttach s (P.node v).position (P.node v).tile) :
    P.Inv (i+1) (S.attachState s (P.node v).position (P.node v).tile h) := by
  intro p t
  rw [S.attachState_val]
  by_cases hp : p = (P.node v).position
  · subst hp
    rw [Configuration.place_same]
    constructor
    · intro ht
      obtain rfl := Option.some.inj ht
      exact Or.inr ⟨v,by omega,rfl,rfl⟩
    · rintro (h0 | ⟨w,-,hpos,ht⟩)
      · rw [P.vacant v] at h0; cases h0
      · have := P.pos_inj w v hpos
        subst this
        rw [ht]
  · rw [Configuration.place_of_ne _ _ hp,hs p t]
    constructor
    · rintro (h0 | ⟨w,hw,hpos,ht⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨w,by omega,hpos,ht⟩
    · rintro (h0 | ⟨w,hw,hpos,ht⟩)
      · exact Or.inl h0
      · refine Or.inr ⟨w,?_,hpos,ht⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hlt | heq
        · exact hlt
        · exfalso
          apply hp
          rw [← hpos,P.inj (heq.trans hv.symm)]

theorem inv_skip {i : ℕ} {s : S.State} (hs : P.Inv i s) (hv : ¬ ∃ v, P.k v = i) :
    P.Inv (i+1) s := by
  intro p t
  rw [hs p t]
  constructor
  · rintro (h0 | ⟨w,hw,hpos,ht⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨w,by omega,hpos,ht⟩
  · rintro (h0 | ⟨w,hw,hpos,ht⟩)
    · exact Or.inl h0
    · refine Or.inr ⟨w,?_,hpos,ht⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hlt | heq
      · exact hlt
      · exact (hv ⟨w,heq⟩).elim

/-- One step: attach the member of rank `i`, if any. -/
def next (i : ℕ) (s : {s : S.State // P.Inv i s}) : {s : S.State // P.Inv (i+1) s} :=
  if h : ∃ v, P.k v = i then
    ⟨S.attachState s.1 (P.node (Classical.choose h)).position (P.node (Classical.choose h)).tile
      (P.canAttach_of_inv s.2 (Classical.choose_spec h)),
     P.inv_attach s.2 (Classical.choose_spec h) _⟩
  else ⟨s.1,P.inv_skip s.2 h⟩

/-- The states of the rank-order attachment. -/
def st : (i : ℕ) → {s : S.State // P.Inv i s}
  | 0 => ⟨start,P.inv_zero⟩
  | i+1 => P.next i (st i)

theorem st_succ_pos {i : ℕ} (h : ∃ v, P.k v = i) :
    (P.st (i+1)).1 = S.attachState (P.st i).1 (P.node (Classical.choose h)).position
      (P.node (Classical.choose h)).tile (P.canAttach_of_inv (P.st i).2
          (Classical.choose_spec h)) := by
  show (P.next i (P.st i)).1 = _
  unfold next
  rw [dif_pos h]

theorem st_succ_neg {i : ℕ} (h : ¬ ∃ v, P.k v = i) : (P.st (i+1)).1 = (P.st i).1 := by
  show (P.next i (P.st i)).1 = _
  unfold next
  rw [dif_neg h]

theorem choose_k (v : P.V) : Classical.choose (⟨v,rfl⟩ : ∃ w, P.k w = P.k v) = v :=
  P.inj (Classical.choose_spec (⟨v,rfl⟩ : ∃ w, P.k w = P.k v))

/-- The placement of rank `i`, if any. -/
def pl (i : ℕ) : Option S.Placement :=
  if h : ∃ v, P.k v = i then some (P.node (Classical.choose h)) else none

theorem pl_k (v : P.V) : P.pl (P.k v) = some (P.node v) := by
  unfold pl
  rw [dif_pos ⟨v,rfl⟩,P.choose_k v]

/-- The placements of rank `< j`, in rank order. -/
def lst (j : ℕ) : List S.Placement := (List.range j).filterMap P.pl

theorem run (j : ℕ) : S.PlacementRun start (P.lst j) (P.st j).1 := by
  induction j with
  | zero => exact PlacementRun.nil _
  | succ j ih =>
    show S.PlacementRun start ((List.range (j+1)).filterMap P.pl) _
    rw [List.range_succ,List.filterMap_append]
    by_cases h : ∃ v, P.k v = j
    · have hpl : P.pl j = some (P.node (Classical.choose h)) := dif_pos h
      simp only [List.filterMap_cons,List.filterMap_nil,hpl]
      exact PlacementRun.snoc S ih _ (P.st_succ_pos h)
    · have hpl : P.pl j = none := dif_neg h
      simp only [List.filterMap_cons,List.filterMap_nil,hpl,List.append_nil]
      rw [P.st_succ_neg h]
      exact ih

theorem lst_spec (j : ℕ) (hall : ∀ i < j, ∃ v, P.k v = i) :
    (P.lst j).length = j ∧ ∀ i, i < j → (P.lst j)[i]? = P.pl i := by
  induction j with
  | zero => exact ⟨rfl,fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ j ih =>
    have ih' := ih (fun i hi => hall i (by omega))
    have hj := hall j (by omega)
    have hpl : P.pl j = some (P.node (Classical.choose hj)) := dif_pos hj
    have hl : P.lst (j+1) = P.lst j ++ [P.node (Classical.choose hj)] := by
      show (List.range (j+1)).filterMap P.pl = _
      rw [List.range_succ,List.filterMap_append]
      simp only [List.filterMap_cons,List.filterMap_nil,hpl]
      rfl
    rw [hl]
    refine ⟨by rw [List.length_append,ih'.1]; rfl,fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [List.getElem?_append_left (by rw [ih'.1]; exact hlt)]
      exact ih'.2 i hlt
    · rw [List.getElem?_append_right (by rw [ih'.1]),ih'.1,Nat.sub_self,hpl]
      rfl

variable {X : S.State}
  (hX : ∀ p t, X.1 p = some t ↔
    start.1 p = some t ∨ ∃ v, (P.node v).position = p ∧ (P.node v).tile = t)

include hX

theorem st_eq_of_bound {j : ℕ} (hb : ∀ v, P.k v < j) : (P.st j).1 = X := by
  apply Subtype.ext
  funext p
  apply Option.ext
  intro t
  rw [(P.st j).2 p t,hX p t]
  constructor
  · rintro (h0 | ⟨v,-,hv⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨v,hv⟩
  · rintro (h0 | ⟨v,hv⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨v,hb v,hv⟩

omit hX in
/-- The rank-order attachment of an unbounded plan. -/
def omegaSeq (hall : ∀ i, ∃ v, P.k v = i) : S.OmegaSequence start where
  state i := (P.st i).1
  start := rfl
  step i := by
    rw [P.st_succ_pos (hall i)]
    exact S.canAttach_oneStep _ _ _ _

omit hX in
def omegaTrace (hall : ∀ i, ∃ v, P.k v = i) :
    OmegaCausalProjection.OmegaPlacementTrace S (P.omegaSeq hall) where
  placement i := P.node (Classical.choose (hall i))
  enabled i := P.canAttach_of_inv (P.st i).2 (Classical.choose_spec (hall i))
  state_succ i := P.st_succ_pos (hall i)

theorem omega_limit (hall : ∀ i, ∃ v, P.k v = i) :
    (P.omegaSeq hall).limitState S = X := by
  apply Subtype.ext
  rw [OmegaSequence.limitState_val]
  funext p
  apply Option.ext
  intro t
  rw [OmegaSequence.limitRaw_eq_some_iff,hX p t]
  constructor
  · rintro ⟨n,hn⟩
    rcases ((P.st n).2 p t).mp hn with h0 | ⟨v,-,hv⟩
    · exact Or.inl h0
    · exact Or.inr ⟨v,hv⟩
  · rintro (h0 | ⟨v,hv⟩)
    · exact ⟨0,h0⟩
    · exact ⟨P.k v + 1,((P.st _).2 p t).mpr (Or.inr ⟨v,Nat.lt_succ_self _,hv⟩)⟩

omit hX in
theorem finite_bound (hall : ¬ ∀ i, ∃ v, P.k v = i) :
    ∃ L, (∀ v, P.k v < L) ∧ ∀ i < L, ∃ v, P.k v = i := by
  have hex : ∃ n, ¬ ∃ v, P.k v = n := not_forall.mp hall
  refine ⟨Nat.find hex,fun v => ?_,fun i hi => not_not.mp (Nat.find_min hex hi)⟩
  by_contra hcon
  rcases (Nat.le_of_not_lt hcon).lt_or_eq with hlt | heq
  · exact Nat.find_spec hex (P.gap v _ hlt)
  · exact Nat.find_spec hex ⟨v,heq.symm⟩

end Plan

end Run

section Enumerate

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A source history whose occurrences are exactly the members of a plan, at their rank. -/
structure Enumerated (X : (simulator code hcode hseed).State)
    (P : Plan (simulator code hcode hseed) (simulator code hcode hseed).seedState) where
  hist : SourceHistory code hcode hseed X
  occ : P.V → hist.NonseedOccurrence
  rank_occ : ∀ v, hist.rank (occ v) = P.k v
  placement_occ : ∀ v, hist.placement (occ v) = P.node v
  site : hist.NonseedOccurrence → P.V
  occ_site : ∀ o, occ (site o) = o
  site_occ : ∀ v, site (occ v) = v

def Plan.enumerate {X : (simulator code hcode hseed).State}
    (P : Plan (simulator code hcode hseed) (simulator code hcode hseed).seedState)
    (hX : ∀ p t, X.1 p = some t ↔ (simulator code hcode hseed).seedState.1 p = some t ∨
      ∃ v, (P.node v).position = p ∧ (P.node v).tile = t) :
    Enumerated X P := by
  by_cases hall : ∀ i, ∃ v, P.k v = i
  · exact {
      hist := .omega (P.omegaSeq hall) (P.omegaTrace hall) (P.omega_limit hX hall)
      occ := fun v => (P.k v : ℕ)
      rank_occ := fun v => rfl
      placement_occ := fun v => by
        change P.node (Classical.choose (hall (P.k v))) = P.node v
        rw [P.choose_k v]
      site := fun o => Classical.choose (hall o)
      occ_site := fun o => Classical.choose_spec (hall o)
      site_occ := fun v => P.choose_k v }
  · let L := Classical.choose (P.finite_bound hall)
    have hb : ∀ v, P.k v < L := (Classical.choose_spec (P.finite_bound hall)).1
    have hall' : ∀ i < L, ∃ v, P.k v = i := (Classical.choose_spec (P.finite_bound hall)).2
    have hspec := P.lst_spec L hall'
    have hrun : (simulator code hcode hseed).PlacementRun
        (simulator code hcode hseed).seedState (P.lst L) X :=
      (P.st_eq_of_bound hX hb) ▸ P.run L
    have hocc : ∀ v, P.k v < (P.lst L).length := fun v => by rw [hspec.1]; exact hb v
    have hsite : ∀ o : Fin (P.lst L).length, ∃ v, P.k v = o.val :=
      fun o => hall' o.val (lt_of_lt_of_eq o.isLt hspec.1)
    exact {
      hist := .finite (P.lst L) hrun
      occ := fun v => ⟨P.k v,hocc v⟩
      rank_occ := fun v => rfl
      placement_occ := fun v => by
        change (P.lst L).get ⟨P.k v,hocc v⟩ = P.node v
        have h := hspec.2 (P.k v) (hb v)
        rw [P.pl_k v,List.getElem?_eq_getElem (hocc v)] at h
        rw [List.get_eq_getElem]
        exact Option.some.inj h
      site := fun o => Classical.choose (hsite o)
      occ_site := fun o => Fin.ext (Classical.choose_spec (hsite o))
      site_occ := fun v => by
        have h := Classical.choose_spec (hsite ⟨P.k v,hocc v⟩)
        exact P.inj h }

end Enumerate

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

namespace TowerData

variable (T : TowerData code hcode hseed)

/-- The sites of the tower. -/
abbrev Site : Type := {p : Position 3 // T.Present p}

/-- The chronology on sites. -/
def SiteEdge (x y : T.Site) : Prop := T.Edge x.1 y.1

theorem siteEdge_wf : WellFounded T.SiteEdge :=
  InvImage.wf Subtype.val T.chronology_wf

theorem siteEdge_finite (y : T.Site) : Set.Finite {x | Relation.TransGen T.SiteEdge x y} := by
  apply ((T.chronology_finite y.1).preimage Subtype.val_injective.injOn).subset
  have hl : ∀ {a b : T.Site}, Relation.TransGen T.SiteEdge a b →
      Relation.TransGen T.Edge a.1 b.1 := by
    intro a b h
    induction h with
    | single h => exact .single h
    | tail _ h ih => exact ih.tail h
  intro x hx
  exact hl hx

theorem rank_exists : ∃ k : T.Site → ℕ, Function.Injective k ∧
    (∀ x y, T.SiteEdge x y → k x < k y) ∧ ∀ y n, n < k y → ∃ x, k x = n :=
  dependencyRank_exists T.SiteEdge T.siteEdge_wf T.siteEdge_finite

/-- The chronology rank of a site. -/
def kr : T.Site → ℕ := Classical.choose T.rank_exists

theorem kr_inj : Function.Injective T.kr := (Classical.choose_spec T.rank_exists).1

theorem kr_edge {x y : T.Site} (h : T.Edge x.1 y.1) : T.kr x < T.kr y :=
  (Classical.choose_spec T.rank_exists).2.1 x y h

theorem kr_gap (y : T.Site) (n : ℕ) (h : n < T.kr y) : ∃ x, T.kr x = n :=
  (Classical.choose_spec T.rank_exists).2.2 y n h

/-- The physical node of a site (its birth placement). -/
def node (v : T.Site) : (simulator code hcode hseed).Placement :=
  (T.cs (T.birth v.1)).history.placement (T.birthOcc v.2)

theorem node_position (v : T.Site) : (T.node v).position = v.1 := T.birthOcc_pos v.2

theorem placement_eq_of_pos {n m : ℕ} (o : T.Occ n) (o' : T.Occ m) (h : T.pos n o = T.pos m o') :
    (T.cs n).history.placement o = (T.cs m).history.placement o' := by
  have h1 := T.occ_final n o
  have h2 := T.occ_final m o'
  rw [h,h2] at h1
  exact placement_ext h (Option.some.inj h1).symm

theorem node_eq (v : T.Site) {n : ℕ} (o : T.Occ n) (h : T.pos n o = v.1) :
    T.node v = (T.cs n).history.placement o :=
  T.placement_eq_of_pos _ _ ((T.birthOcc_pos v.2).trans h.symm)

theorem node_final (v : T.Site) : T.finish.1 v.1 = some (T.node v).tile := by
  have h := T.occ_final _ (T.birthOcc v.2)
  rw [T.birthOcc_pos v.2] at h
  exact h

theorem seed_le_finish : Configuration.IsSubconfiguration
    (simulator code hcode hseed).seedState.1 T.finish.1 := by
  intro p t h
  have hprod := ((T.cs 0).history.producible)
  exact T.boundary_le_finish 0 p t (Produces.isSubconfiguration _ hprod p t h)

theorem node_parent (v : T.Site) :
    (∃ q t, (simulator code hcode hseed).seedState.1 q = some t ∧
      ThresholdRouteStep (simulator code hcode hseed).temperature
        (simulator code hcode hseed).glue.interactionLaw (q,t)
        ((T.node v).position,(T.node v).tile)) ∨
    ∃ w, T.kr w < T.kr v ∧ ThresholdRouteStep (simulator code hcode hseed).temperature
        (simulator code hcode hseed).glue.interactionLaw
        ((T.node w).position,(T.node w).tile) ((T.node v).position,(T.node v).tile) := by
  let N := T.snap v.1
  let o := T.snapOcc v.2
  let pp := (T.cs N).raw.parent o
  have hthr := Tile.Construction.Tower.KeptHistory.threshold_of_parent pp
  have hnode : T.node v = (T.cs N).history.placement o := T.node_eq v o (T.snapOcc_pos v.2)
  rw [hnode]
  rcases hr : pp.atom.ref with q | r
  · have hb := pp.atom.bound
    rw [hr] at hb
    obtain ⟨hq,hseedq⟩ := hb
    left
    refine ⟨pp.atom.position,pp.atom.tile,?_,hthr⟩
    rw [seedState_raw,← hq]
    exact hseedq
  · have hb := pp.atom.bound
    rw [hr] at hb
    obtain ⟨z,hzr,hzpos,hztile⟩ := Tile.Construction.Tower.BindingReindex.lookup_some _ hb
    have hd : T.DNeed N z o := Or.inl (by rw [hr]; exact congrArg EntryRef.birth hzr.symm)
    have hedge := T.edge_of_dneed v.2 hd
    let w : T.Site := ⟨T.pos N z,T.present_pos N z⟩
    have hwnode : T.node w = (T.cs N).history.placement z := T.node_eq w z rfl
    right
    refine ⟨w,T.kr_edge (x := w) (y := v) hedge,?_⟩
    rw [hwnode,hzpos,hztile]
    exact hthr

/-- The tower plan: sites in chronology order. -/
def plan : Plan (simulator code hcode hseed) (simulator code hcode hseed).seedState where
  V := T.Site
  node := T.node
  k := T.kr
  inj := T.kr_inj
  gap := T.kr_gap
  pos_inj := fun v w h => Subtype.ext ((T.node_position v).symm.trans (h.trans (T.node_position w)))
  vacant := fun v => by
    rw [seedState_raw]
    have h := T.occ_nonseed _ (T.birthOcc v.2)
    exact h
  tile_mem := fun v => by
    rw [Tile.Construction.Platform.Construction.simulator_stock code hcode hseed 0 []]
    exact SourceHistory.placement_mem _ _
  parent := T.node_parent

theorem finish_cells (p : Position 3) (t : TileType 3 (GluePort String)) :
    T.finish.1 p = some t ↔ (simulator code hcode hseed).seedState.1 p = some t ∨
      ∃ v : T.Site, (T.node v).position = p ∧ (T.node v).tile = t := by
  constructor
  · intro h
    rw [T.hfinish] at h
    obtain ⟨n,hn⟩ := (T.chain.toOmegaChain.limit_eq_some_iff p t).mp h
    rcases Tile.Construction.Tower.KeptHistory.seed_or_occurrence (T.cs n).history hn with
        hs | ⟨o,ho,ht⟩
    · left; rw [seedState_raw]; exact hs
    · right
      let v : T.Site := ⟨p,⟨n,o,ho⟩⟩
      refine ⟨v,T.node_position v,?_⟩
      rw [T.node_eq v o ho]
      exact ht
  · rintro (h | ⟨v,hp,ht⟩)
    · exact T.seed_le_finish p t h
    · rw [← hp,← ht,T.node_position v]
      exact T.node_final v

/-- The limit history: an actual source history of `finish` whose occurrences are
the tower sites, at their chronology rank. -/
def limitHistory : Enumerated T.finish T.plan := T.plan.enumerate T.finish_cells

end TowerData

end

end Tile.Construction.Tower.Sites

open Tile.Construction.Tower.Sites in
#print axioms dependencyRank_exists

open Tile.Construction.Tower.Sites in
#print axioms Plan.enumerate

open Tile.Construction.Tower.Sites in
#print axioms TowerData.limitHistory


