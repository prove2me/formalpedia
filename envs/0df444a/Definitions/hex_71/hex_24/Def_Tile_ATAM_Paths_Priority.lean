-- Prove2me | Definitions.hex_71.hex_24.Def_Tile_ATAM_Paths_Priority
-- name    : Tile_ATAM_Paths_Priority
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:28:24.0052+00:00
-- url     : https://prove2.me/theorems/7124e23b-1ba4-4f6d-8e4b-96b996630cf2
-- title:
--   Tile.ATAM.Paths.Priority
-- statement:
--   Typed priority of planar typed words.
--
--   Definition layer of module `Tile.ATAM.Paths.Priority` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/ATAM/Paths/Priority.lean

import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_d8.hex_8c.Def_Tile_Geometry_Planar_Turn
import Definitions.hex_5f.hex_e8.Def_Tile_Geometry_Planar_Visibility

namespace Tile

namespace ATAM

namespace Paths

open Geometry Geometry.Planar

variable {PortState : Type*}

/-- **The one fixed tile rank** (plan Q8, P r07 C1.4): an inventory and a rank of tile
types into `ℕ`, injective on the inventory.  Smaller rank = more priority (MW17 Def. 2.7(b)). -/
structure TileRank (PortState : Type*) where
  /-- The inventory on which the rank is injective. -/
  inventory : Set (TileType 2 PortState)
  /-- The rank. -/
  rank : TileType 2 PortState → ℕ
  /-- Injectivity on the inventory. -/
  injOn : Set.InjOn rank inventory

/-- After the explicit edge `u → x`, the continuation `x → z` is strictly more `ε`-priority
than `x → y` (both nonbacktracking), in the fixed order of `Geometry/Planar/Turn`. -/
def TurnBeats (ε : AxisSign) (u x y z : Position 2) : Prop :=
  ∃ (hux : Adjacent u x) (hxy : Adjacent x y) (hxz : Adjacent x z),
    outgoingTurnOrder ε hux hxy hxz

namespace TurnBeats

theorem irrefl (ε : AxisSign) (u x y : Position 2) : ¬TurnBeats ε u x y y := by
  rintro ⟨hux, hxy, hxy', h⟩
  unfold outgoingTurnOrder at h
  exact signedOutgoingOrder_irrefl ε _ _ h

theorem ne {ε : AxisSign} {u x y z : Position 2} (h : TurnBeats ε u x y z) : y ≠ z := by
  rintro rfl
  exact irrefl ε u x y h

theorem trans {ε : AxisSign} {u x y z w : Position 2} (h1 : TurnBeats ε u x y z)
    (h2 : TurnBeats ε u x z w) : TurnBeats ε u x y w := by
  obtain ⟨hux, hxy, hxz, h1⟩ := h1
  obtain ⟨hux', hxz', hxw, h2⟩ := h2
  unfold outgoingTurnOrder at h1 h2
  exact ⟨hux, hxy, hxw, signedOutgoingOrder_trans h1 h2⟩

/-- Two distinct nonbacktracking continuations are comparable. -/
theorem trichotomous (ε : AxisSign) {u x y z : Position 2} (hux : Adjacent u x)
    (hxy : Adjacent x y) (hxz : Adjacent x z) (hyu : y ≠ u) (hzu : z ≠ u) (hyz : y ≠ z) :
    TurnBeats ε u x y z ∨ TurnBeats ε u x z y := by
  have hy : incomingHeading hxy ≠ (incomingHeading hux).opposite :=
    (translate_ne_predecessor_iff hux _).mp (by rw [← incomingHeading_spec hxy]; exact hyu)
  have hz : incomingHeading hxz ≠ (incomingHeading hux).opposite :=
    (translate_ne_predecessor_iff hux _).mp (by rw [← incomingHeading_spec hxz]; exact hzu)
  have hne : incomingHeading hxy ≠ incomingHeading hxz := by
    intro h
    apply hyz
    calc y = Position.translate (incomingHeading hxy).step x := incomingHeading_spec hxy
      _ = Position.translate (incomingHeading hxz).step x := by rw [h]
      _ = z := (incomingHeading_spec hxz).symm
  rcases signedOutgoingOrder_trichotomous ε hy hz hne with h | h
  · exact Or.inl ⟨hux, hxy, hxz, h⟩
  · exact Or.inr ⟨hux, hxz, hxy, h⟩

end TurnBeats

theorem getElem?_eq_of_take_eq {α : Type*} {A B : List α} {k m : ℕ}
    (h : A.take k = B.take k) (hm : m < k) : A[m]? = B[m]? := by
  have := congrArg (fun l => l[m]?) h
  simpa [List.getElem?_take, hm] using this

theorem take_eq_of_take_eq {α : Type*} {A B : List α} {k m : ℕ}
    (h : A.take k = B.take k) (hm : m ≤ k) : A.take m = B.take m := by
  have := congrArg (List.take m) h
  simpa [List.take_take, Nat.min_eq_left hm] using this

/-- The incoming edge `pos A_{k-2} → pos A_{k-1}` at index `k` (none for `k < 2`). -/
def incomingEdge (A : TypedWord 2 PortState) (k : ℕ) : Option (Position 2 × Position 2) :=
  if 2 ≤ k then (A[k - 2]?).bind fun u => (A[k - 1]?).map fun x => (u.1, x.1) else none

theorem incomingEdge_congr {A B : TypedWord 2 PortState} {k : ℕ} (h : A.take k = B.take k) :
    incomingEdge A k = incomingEdge B k := by
  unfold incomingEdge
  split_ifs with hk
  · rw [getElem?_eq_of_take_eq h (by omega), getElem?_eq_of_take_eq h (by omega)]
  · rfl

theorem incomingEdge_eq {A : TypedWord 2 PortState} {m : ℕ} (hlen : m + 2 ≤ A.length) :
    incomingEdge A (m + 2) = some ((A[m]'(by omega)).1, (A[m + 1]'(by omega)).1) := by
  unfold incomingEdge
  rw [if_pos (by omega), show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega,
    List.getElem?_eq_getElem (show m < A.length by omega),
    List.getElem?_eq_getElem (show m + 1 < A.length by omega)]
  rfl

variable (ε : AxisSign) (R : TileRank PortState)

/-- **The fixed trie-child order** at one node: with incoming edge `e`, the node `b` beats
the node `a` by a geometric turn, or at the same position by the smaller tile rank. -/
def NodeBeats (e : Option (Position 2 × Position 2)) (a b : Node 2 PortState) : Prop :=
  (∃ u x, e = some (u, x) ∧ TurnBeats ε u x a.1 b.1) ∨ (a.1 = b.1 ∧ R.rank b.2 < R.rank a.2)

variable {ε R}

theorem NodeBeats.irrefl (e : Option (Position 2 × Position 2)) (a : Node 2 PortState) :
    ¬NodeBeats ε R e a a := by
  rintro (⟨u, x, -, h⟩ | ⟨-, h⟩)
  · exact TurnBeats.irrefl ε u x a.1 h
  · exact lt_irrefl _ h

theorem NodeBeats.trans {e : Option (Position 2 × Position 2)} {a b c : Node 2 PortState}
    (h1 : NodeBeats ε R e a b) (h2 : NodeBeats ε R e b c) : NodeBeats ε R e a c := by
  rcases h1 with ⟨u, x, he, h1⟩ | ⟨hab, h1⟩ <;> rcases h2 with ⟨u', x', he', h2⟩ | ⟨hbc, h2⟩
  · obtain ⟨rfl, rfl⟩ : u = u' ∧ x = x' := by simpa using he.symm.trans he'
    exact Or.inl ⟨u, x, he, h1.trans h2⟩
  · exact Or.inl ⟨u, x, he, by rw [← hbc]; exact h1⟩
  · exact Or.inl ⟨u', x', he', by rw [hab]; exact h2⟩
  · exact Or.inr ⟨hab.trans hbc, h2.trans h1⟩

variable (ε R)

/-- **Priority decided at index `k`**: `A` and `B` agree before `k`, and the node of `B` at
`k` beats the node of `A` in the fixed trie-child order. -/
def PriorityAt (k : ℕ) (A B : TypedWord 2 PortState) : Prop :=
  A.take k = B.take k ∧
    ∃ a b, A[k]? = some a ∧ B[k]? = some b ∧ NodeBeats ε R (incomingEdge A k) a b

/-- **Typed priority** (ORD1): `B` has strictly more `ε`-priority than `A`. -/
def TypedPriority (A B : TypedWord 2 PortState) : Prop := ∃ k, PriorityAt ε R k A B

variable {ε R}

theorem PriorityAt.irrefl (k : ℕ) (A : TypedWord 2 PortState) : ¬PriorityAt ε R k A A := by
  rintro ⟨-, a, b, ha, hb, h⟩
  rw [ha] at hb
  cases hb
  exact NodeBeats.irrefl _ _ h

/-- At the deciding index the two nodes differ. -/
theorem PriorityAt.ne {k : ℕ} {A B : TypedWord 2 PortState} (h : PriorityAt ε R k A B) :
    A[k]? ≠ B[k]? := by
  obtain ⟨-, a, b, ha, hb, h⟩ := h
  rw [ha, hb]
  intro hab
  cases hab
  exact NodeBeats.irrefl _ _ h

/-- **P9.cmp** (P r02 E4, F r07 D.6, D r08 C2).  If `B` beats `T` at `β` and `V` beats `B`
at `α`, then `V` beats `T` at `min α β`.  Every word is an actual word; successors at the
compared indices are its own nodes (an endpoint proposal enters as `A ++ [z]`). -/
theorem typedPriority_compose {T B V : TypedWord 2 PortState} {α β : ℕ}
    (hTB : PriorityAt ε R β T B) (hBV : PriorityAt ε R α B V) :
    PriorityAt ε R (min α β) T V := by
  obtain ⟨hTBt, t, b, ht, hb, hTB⟩ := hTB
  obtain ⟨hBVt, b', v, hb', hv, hBV⟩ := hBV
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · rw [min_eq_left hlt.le]
    have htake : T.take α = B.take α := take_eq_of_take_eq hTBt hlt.le
    refine ⟨htake.trans hBVt, b', v, ?_, hv, ?_⟩
    · rw [getElem?_eq_of_take_eq hTBt hlt]; exact hb'
    · rw [incomingEdge_congr htake]; exact hBV
  · rw [min_self]
    rw [hb] at hb'
    cases hb'
    refine ⟨hTBt.trans hBVt, t, v, ht, hv, ?_⟩
    rw [incomingEdge_congr hTBt] at hTB ⊢
    exact hTB.trans hBV
  · rw [min_eq_right hgt.le]
    have htake : B.take β = V.take β := take_eq_of_take_eq hBVt hgt.le
    refine ⟨hTBt.trans htake, t, b, ht, ?_, hTB⟩
    rw [← getElem?_eq_of_take_eq hBVt hgt]; exact hb

theorem typedPriority_trans {A B C : TypedWord 2 PortState} (h1 : TypedPriority ε R A B)
    (h2 : TypedPriority ε R B C) : TypedPriority ε R A C := by
  obtain ⟨β, h1⟩ := h1
  obtain ⟨α, h2⟩ := h2
  exact ⟨_, typedPriority_compose h1 h2⟩

/-- The comparison at `k` only reads `take (k + 1)` of both words. -/
theorem priorityAt_take_locality {k : ℕ} {A A' B B' : TypedWord 2 PortState}
    (hA : A.take (k + 1) = A'.take (k + 1)) (hB : B.take (k + 1) = B'.take (k + 1)) :
    PriorityAt ε R k A B ↔ PriorityAt ε R k A' B' := by
  have hA1 : A.take k = A'.take k := take_eq_of_take_eq hA (by omega)
  have hB1 : B.take k = B'.take k := take_eq_of_take_eq hB (by omega)
  have hA2 : A[k]? = A'[k]? := getElem?_eq_of_take_eq hA (by omega)
  have hB2 : B[k]? = B'[k]? := getElem?_eq_of_take_eq hB (by omega)
  unfold PriorityAt
  rw [hA1, hB1, hA2, hB2, incomingEdge_congr hA1]

/-- For two words that first differ at `k`, typed priority is the comparison at `k`. -/
theorem typedPriority_iff_priorityAt {k : ℕ} {A B : TypedWord 2 PortState}
    (htake : A.take k = B.take k) (hdiff : A[k]? ≠ B[k]?) :
    TypedPriority ε R A B ↔ PriorityAt ε R k A B := by
  refine ⟨fun ⟨k', h⟩ => ?_, fun h => ⟨k, h⟩⟩
  rcases lt_trichotomy k' k with hlt | rfl | hgt
  · exact absurd (getElem?_eq_of_take_eq htake hlt) h.ne
  · exact h
  · exact absurd (getElem?_eq_of_take_eq h.1 hgt) hdiff

/-- **Locality of typed priority.**  If `A, B` first differ at `k`, and `A', B'` agree with
them through index `k`, the comparisons agree. -/
theorem typedPriority_take_locality {k : ℕ} {A A' B B' : TypedWord 2 PortState}
    (htake : A.take k = B.take k) (hdiff : A[k]? ≠ B[k]?)
    (hA : A.take (k + 1) = A'.take (k + 1)) (hB : B.take (k + 1) = B'.take (k + 1)) :
    TypedPriority ε R A B ↔ TypedPriority ε R A' B' := by
  have h1 : A'.take k = B'.take k := by
    rw [← take_eq_of_take_eq hA (Nat.le_succ k), ← take_eq_of_take_eq hB (Nat.le_succ k)]
    exact htake
  have h2 : A'[k]? ≠ B'[k]? := by
    rw [← getElem?_eq_of_take_eq hA (Nat.lt_succ_self k),
      ← getElem?_eq_of_take_eq hB (Nat.lt_succ_self k)]
    exact hdiff
  rw [typedPriority_iff_priorityAt htake hdiff, typedPriority_iff_priorityAt h1 h2]
  exact priorityAt_take_locality hA hB

/-- **The ORD1 comparison domain** (P r07 C1.4, D r07 D3): words of length at least two with
distinct, grid-adjacent consecutive positions, inventory tiles, common first two
positions, and no member a proper prefix of another. -/
structure PriorityDomain (R : TileRank PortState) (F : Set (TypedWord 2 PortState)) :
    Prop where
  two_le : ∀ A ∈ F, 2 ≤ A.length
  nodup : ∀ A ∈ F, (A.map Prod.fst).Nodup
  adjacent : ∀ A ∈ F, A.IsChain (fun m n => Adjacent m.1 n.1)
  inventory : ∀ A ∈ F, ∀ n ∈ A, n.2 ∈ R.inventory
  firstTwo : ∀ A ∈ F, ∀ B ∈ F, (A.map Prod.fst).take 2 = (B.map Prod.fst).take 2
  nonPrefix : ∀ A ∈ F, ∀ B ∈ F, A <+: B → A = B

/-- Two words neither of which is a prefix of the other first differ at some index. -/
theorem exists_firstDiff {α : Type*} :
    ∀ (A B : List α), ¬A <+: B → ¬B <+: A →
      ∃ k, A.take k = B.take k ∧ ∃ a b, A[k]? = some a ∧ B[k]? = some b ∧ a ≠ b
  | [], _, h, _ => absurd (List.nil_prefix) h
  | _ :: _, [], _, h => absurd (List.nil_prefix) h
  | a :: A, b :: B, h1, h2 => by
    by_cases hab : a = b
    · subst hab
      obtain ⟨k, hk, a', b', ha, hb, hne⟩ :=
        exists_firstDiff A B (fun h => h1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          (fun h => h2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
      exact ⟨k + 1, by simp [hk], a', b', by simpa using ha, by simpa using hb, hne⟩
    · exact ⟨0, rfl, a, b, rfl, rfl, hab⟩

/-- **ORD1** (plan §7.10 `typedPriority_strictTotal`).  With one fixed rank and the fixed
signed child order, typed priority is irreflexive and transitive, and on every
`PriorityDomain` any two distinct members are comparable. -/
theorem typedPriority_strictTotal (ε : AxisSign) (R : TileRank PortState)
    {F : Set (TypedWord 2 PortState)} (hF : PriorityDomain R F) :
    (∀ A, ¬TypedPriority ε R A A) ∧
      (∀ A B C, TypedPriority ε R A B → TypedPriority ε R B C → TypedPriority ε R A C) ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → TypedPriority ε R A B ∨ TypedPriority ε R B A) := by
  refine ⟨fun A ⟨k, h⟩ => PriorityAt.irrefl k A h, fun _ _ _ => typedPriority_trans, ?_⟩
  intro A hA B hB hAB
  obtain ⟨k, htake, a, b, ha, hb, hne⟩ := exists_firstDiff A B
    (fun h => hAB (hF.nonPrefix A hA B hB h))
    (fun h => hAB (hF.nonPrefix B hB A hA h).symm)
  obtain ⟨hkA, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hkB, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  by_cases hpos : A[k].1 = B[k].1
  · -- type-only difference: decided by the fixed rank
    have htype : A[k].2 ≠ B[k].2 := fun h => hne (Prod.ext hpos h)
    have hrank : R.rank A[k].2 ≠ R.rank B[k].2 := fun h =>
      htype (R.injOn (hF.inventory A hA _ (List.getElem_mem _))
        (hF.inventory B hB _ (List.getElem_mem _)) h)
    rcases lt_or_gt_of_ne hrank with h | h
    · exact Or.inr ⟨k, htake.symm, B[k], A[k], hb, ha, Or.inr ⟨hpos.symm, h⟩⟩
    · exact Or.inl ⟨k, htake, A[k], B[k], ha, hb, Or.inr ⟨hpos, h⟩⟩
  · -- positional difference: `k ≥ 2`, decided by the turn order
    have hk2 : 2 ≤ k := by
      by_contra hk
      apply hpos
      have h := getElem?_eq_of_take_eq (hF.firstTwo A hA B hB) (show k < 2 by omega)
      simp [List.getElem?_map, ha, hb] at h
      exact h
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have eu : A[m]'(by omega) = B[m]'(by omega) := by
      have h := getElem?_eq_of_take_eq htake (show m < m + 2 by omega)
      rw [List.getElem?_eq_getElem (show m < A.length by omega),
        List.getElem?_eq_getElem (show m < B.length by omega)] at h
      exact Option.some.inj h
    have ex : A[m + 1]'(by omega) = B[m + 1]'(by omega) := by
      have h := getElem?_eq_of_take_eq htake (show m + 1 < m + 2 by omega)
      rw [List.getElem?_eq_getElem (show m + 1 < A.length by omega),
        List.getElem?_eq_getElem (show m + 1 < B.length by omega)] at h
      exact Option.some.inj h
    have hux : Adjacent (A[m]'(by omega)).1 (A[m + 1]'(by omega)).1 :=
      (hF.adjacent A hA).getElem m (by omega)
    have hxa : Adjacent (A[m + 1]'(by omega)).1 A[m + 2].1 :=
      (hF.adjacent A hA).getElem (m + 1) (by omega)
    have hxb : Adjacent (A[m + 1]'(by omega)).1 B[m + 2].1 := by
      have h : Adjacent (B[m + 1]'(by omega)).1 B[m + 2].1 :=
        (hF.adjacent B hB).getElem (m + 1) (by omega)
      rw [congrArg Prod.fst ex]
      exact h
    have hau : A[m + 2].1 ≠ (A[m]'(by omega)).1 := by
      intro h
      have := (hF.nodup A hA).getElem_inj_iff.mp
        (show (A.map Prod.fst)[m + 2]'(by simp; omega) =
          (A.map Prod.fst)[m]'(by simp; omega) by simpa using h)
      omega
    have hbu : B[m + 2].1 ≠ (A[m]'(by omega)).1 := by
      intro h
      have h' : B[m + 2].1 = (B[m]'(by omega)).1 := h.trans (congrArg Prod.fst eu)
      have := (hF.nodup B hB).getElem_inj_iff.mp
        (show (B.map Prod.fst)[m + 2]'(by simp; omega) =
          (B.map Prod.fst)[m]'(by simp; omega) by simpa using h')
      omega
    have hedge := incomingEdge_eq (A := A) (m := m) hkA.le
    rcases TurnBeats.trichotomous ε hux hxa hxb hau hbu hpos with h | h
    · exact Or.inl ⟨m + 2, htake, A[m + 2], B[m + 2], ha, hb, Or.inl ⟨_, _, hedge, h⟩⟩
    · exact Or.inr ⟨m + 2, htake.symm, B[m + 2], A[m + 2], hb, ha,
        Or.inl ⟨_, _, (incomingEdge_congr htake).symm.trans hedge, h⟩⟩

/-- Consecutive positions of a typed path are grid-adjacent. -/
theorem TypedPath.adjacent_chain {law : Model.InteractionLaw PortState}
    (P : TypedPath 2 law) : P.nodes.IsChain (fun m n => Adjacent m.1 n.1) :=
  P.chain.imp fun _ _ ⟨e, he, _⟩ => Adjacent.symm ⟨e, he.symm⟩

namespace PriorityExample

end PriorityExample

end Paths

end ATAM

end Tile


