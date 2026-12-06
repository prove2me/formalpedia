-- Prove2me | Definitions.hex_0a.hex_53.Def_Tile_ATAM_Paths_PositionPriority
-- name    : Tile_ATAM_Paths_PositionPriority
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:29:26.152758+00:00
-- url     : https://prove2.me/theorems/0a53349b-0481-48ab-8fa5-f90a236a51e1
-- title:
--   Tile.ATAM.Paths.PositionPriority
-- statement:
--   Positional, prefix-inclusive priority.
--
--   Definition layer of module `Tile.ATAM.Paths.PositionPriority` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/ATAM/Paths/PositionPriority.lean

import Definitions.hex_71.hex_24.Def_Tile_ATAM_Paths_Priority
import Definitions.hex_38.hex_3f.Def_Tile_Geometry_LatticePath

namespace Tile

namespace ATAM

namespace Paths

open Geometry Geometry.Planar

/-- **X28-a (unit embedding).**  A list of positions as a typed word over the one-element port
state `Unit`: every position carries the unique tile type `fun _ => ()`. -/
def toTyped (a : List (Position 2)) : TypedWord 2 Unit :=
  a.map (fun p => (p, fun _ => ()))

/-- **X28-a (unit rank).**  The rank on `TileType 2 Unit` (a one-element type): inventory
`univ`, rank `0`. -/
def unitRank : TileRank Unit where
  inventory := Set.univ
  rank _ := 0
  injOn := by
    intro s _ t _ _
    funext e
    rfl

/-- **X28-a (position priority).**  `b` has strictly more `ε`-priority than `a`, as the unit-typed
embedding of the typed priority of `Paths/Priority`. -/
def PositionPriority (ε : AxisSign) (a b : List (Position 2)) : Prop :=
  TypedPriority ε unitRank (toTyped a) (toTyped b)

theorem toTyped_injective : Function.Injective toTyped := by
  apply List.map_injective_iff.mpr
  intro p q h
  exact congrArg Prod.fst h

@[simp] theorem toTyped_length (a : List (Position 2)) : (toTyped a).length = a.length := by
  simp [toTyped]

theorem toTyped_take (a : List (Position 2)) (k : ℕ) :
    (toTyped a).take k = toTyped (a.take k) := by
  simp [toTyped, List.map_take]

theorem toTyped_getElem? (a : List (Position 2)) (k : ℕ) :
    (toTyped a)[k]? = (a[k]?).map (fun p => (p, fun _ => ())) := by
  simp [toTyped]

theorem toTyped_take_eq_iff {a b : List (Position 2)} {k : ℕ} :
    (toTyped a).take k = (toTyped b).take k ↔ a.take k = b.take k := by
  rw [toTyped_take, toTyped_take]
  exact toTyped_injective.eq_iff

theorem toTyped_getElem?_ne {a b : List (Position 2)} {k : ℕ} (h : a[k]? ≠ b[k]?) :
    (toTyped a)[k]? ≠ (toTyped b)[k]? := by
  rw [toTyped_getElem?, toTyped_getElem?]
  intro h'
  apply h
  have hinj : Function.Injective (fun p : Position 2 => (p, fun _ : Direction 2 => ())) := by
    intro p q hpq
    exact congrArg Prod.fst hpq
  exact Option.map_injective hinj h'

/-- **X28-a (first-difference characterization).**  `PositionPriority ε a b` holds iff for some
`k ≥ 2` the words agree before `k`, both have a position at `k`, and after the common incoming
edge `a[k-2] → a[k-1]` the continuation to `b[k]` beats the one to `a[k]` (`TurnBeats`).  No
tile-type tie-break exists on the unit embedding. -/
theorem positionPriority_iff (ε : AxisSign) (a b : List (Position 2)) :
    PositionPriority ε a b ↔
      ∃ k, 2 ≤ k ∧ a.take k = b.take k ∧ ∃ u x p q,
        a[k - 2]? = some u ∧ a[k - 1]? = some x ∧ a[k]? = some p ∧ b[k]? = some q ∧
          TurnBeats ε u x p q := by
  constructor
  · rintro ⟨k, htake, A, B, hA, hB, hnb⟩
    rw [toTyped_getElem?] at hA hB
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hA
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hB
    rcases hnb with ⟨u', x', he, hturn⟩ | ⟨-, hr⟩
    · have hk : 2 ≤ k := by
        by_contra hk
        simp [incomingEdge, hk] at he
      simp only [incomingEdge, if_pos hk, toTyped_getElem?] at he
      cases h1 : a[k - 2]? with
      | none => simp [h1] at he
      | some u0 =>
        cases h2 : a[k - 1]? with
        | none => simp [h1, h2] at he
        | some x0 =>
          simp [h1, h2] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨k, hk, toTyped_take_eq_iff.mp htake, u0, x0, p, q, h1, h2, hp, hq, hturn⟩
    · exact absurd hr (by simp [unitRank])
  · rintro ⟨k, hk, htake, u, x, p, q, hu, hx, hp, hq, hturn⟩
    refine ⟨k, toTyped_take_eq_iff.mpr htake, (p, fun _ => ()), (q, fun _ => ()),
      by simp [toTyped_getElem?, hp], by simp [toTyped_getElem?, hq], Or.inl ⟨u, x, ?_, hturn⟩⟩
    simp [incomingEdge, hk, toTyped_getElem?, hu, hx]

/-- At a first difference of a position priority the two positions are defined and distinct. -/
theorem PositionPriority.exists_firstDiff {ε : AxisSign} {a b : List (Position 2)}
    (h : PositionPriority ε a b) :
    ∃ k, a.take k = b.take k ∧ ∃ p q, a[k]? = some p ∧ b[k]? = some q ∧ p ≠ q := by
  obtain ⟨k, -, htake, u, x, p, q, -, -, hp, hq, hturn⟩ := (positionPriority_iff ε a b).mp h
  exact ⟨k, htake, p, q, hp, hq, hturn.ne⟩

/-- **T1.**  Irreflexive on all words. -/
theorem positionPriority_irrefl (ε : AxisSign) (a : List (Position 2)) :
    ¬PositionPriority ε a a :=
  fun ⟨k, h⟩ => PriorityAt.irrefl k _ h

/-- **T1.**  Transitive on all words. -/
theorem positionPriority_trans {ε : AxisSign} {a b c : List (Position 2)}
    (h1 : PositionPriority ε a b) (h2 : PositionPriority ε b c) : PositionPriority ε a c :=
  typedPriority_trans h1 h2

/-- **T3 (locality).**  If `a, b` first differ at `k` and `a', b'` agree with them through
index `k`, the comparisons agree. -/
theorem positionPriority_take_locality {ε : AxisSign} {k : ℕ} {a a' b b' : List (Position 2)}
    (htake : a.take k = b.take k) (hdiff : a[k]? ≠ b[k]?)
    (ha : a.take (k + 1) = a'.take (k + 1)) (hb : b.take (k + 1) = b'.take (k + 1)) :
    PositionPriority ε a b ↔ PositionPriority ε a' b' := by
  refine typedPriority_take_locality (toTyped_take_eq_iff.mpr htake) (toTyped_getElem?_ne hdiff)
    (toTyped_take_eq_iff.mpr ha) (toTyped_take_eq_iff.mpr hb)

/-- **X28-b.**  The structural facts a family of position words needs for trichotomy: every word
has length `≥ 2`, distinct positions and grid-adjacent consecutive positions, and all words share
their first two positions.  No `nonPrefix` and no finiteness. -/
structure PositionDomain (F : Set (List (Position 2))) : Prop where
  two_le : ∀ a ∈ F, 2 ≤ a.length
  nodup : ∀ a ∈ F, a.Nodup
  chain : ∀ a ∈ F, a.IsChain Adjacent
  firstTwo : ∀ a ∈ F, ∀ b ∈ F, a.take 2 = b.take 2

/-- **T4.**  Two members of a `PositionDomain`, neither a prefix of the other, are comparable
by `PositionPriority` (the auxiliary two-element family is an ORD1 `PriorityDomain`). -/
theorem positionPriority_total (ε : AxisSign) {F : Set (List (Position 2))}
    (hF : PositionDomain F) {a b : List (Position 2)} (ha : a ∈ F) (hb : b ∈ F)
    (hab : ¬a <+: b) (hba : ¬b <+: a) :
    PositionPriority ε a b ∨ PositionPriority ε b a := by
  have hmap : ∀ c : List (Position 2), (toTyped c).map Prod.fst = c := by
    intro c
    simp [toTyped, Function.comp_def]
  have hdom : PriorityDomain unitRank ({toTyped a, toTyped b} : Set (TypedWord 2 Unit)) := by
    have mem : ∀ A ∈ ({toTyped a, toTyped b} : Set (TypedWord 2 Unit)),
        ∃ c ∈ F, A = toTyped c := by
      intro A hA
      rcases hA with rfl | hA
      · exact ⟨a, ha, rfl⟩
      · rw [Set.mem_singleton_iff] at hA
        exact ⟨b, hb, hA⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA
      obtain ⟨c, hc, rfl⟩ := mem A hA
      simpa using hF.two_le c hc
    · intro A hA
      obtain ⟨c, hc, rfl⟩ := mem A hA
      rw [hmap]
      exact hF.nodup c hc
    · intro A hA
      obtain ⟨c, hc, rfl⟩ := mem A hA
      unfold toTyped
      rw [List.isChain_map]
      exact hF.chain c hc
    · intro A _ n _
      exact Set.mem_univ _
    · intro A hA B hB
      obtain ⟨c, hc, rfl⟩ := mem A hA
      obtain ⟨d, hd, rfl⟩ := mem B hB
      rw [hmap, hmap]
      exact hF.firstTwo c hc d hd
    · intro A hA B hB hAB
      rcases hA with rfl | hA <;> rcases hB with rfl | hB
      · rfl
      · exfalso
        rw [Set.mem_singleton_iff] at hB
        subst hB
        have := hAB.map Prod.fst
        rw [hmap, hmap] at this
        exact hab this
      · exfalso
        rw [Set.mem_singleton_iff] at hA
        subst hA
        have := hAB.map Prod.fst
        rw [hmap, hmap] at this
        exact hba this
      · rw [Set.mem_singleton_iff] at hA hB
        rw [hA, hB]
  have := (typedPriority_strictTotal ε unitRank hdom).2.2 (toTyped a) (Or.inl rfl) (toTyped b)
    (Or.inr rfl)
  by_cases hne : a = b
  · subst hne
    exact absurd (List.prefix_refl a) hab
  · exact this (fun h => hne (toTyped_injective h))

/-- **X28-b (extension priority).**  `b` beats `a` if `b` beats `a` at a first difference, or `a`
is a strict prefix of `b` (a strict extension beats its strict prefix). -/
def ExtensionPriority (ε : AxisSign) (a b : List (Position 2)) : Prop :=
  PositionPriority ε a b ∨ (a <+: b ∧ a ≠ b)

theorem take_eq_of_isPrefix {b c : List (Position 2)} (h : b <+: c) {n : ℕ}
    (hn : n ≤ b.length) : b.take n = c.take n := by
  obtain ⟨t, rfl⟩ := h
  rw [List.take_append_of_le_length hn]

theorem lt_length_of_properPrefix {a b : List (Position 2)} (h : a <+: b) (hne : a ≠ b) :
    a.length < b.length :=
  lt_of_le_of_ne h.length_le (fun hl => hne (h.eq_of_length hl))

/-- **X28-b.**  `ExtensionPriority` is irreflexive on all words. -/
theorem extensionPriority_irrefl (ε : AxisSign) (a : List (Position 2)) :
    ¬ExtensionPriority ε a a := by
  rintro (h | ⟨-, h⟩)
  · exact positionPriority_irrefl ε a h
  · exact h rfl

/-- **X28-b.**  `ExtensionPriority` is transitive on all words (the four cases of F6-1 §2.3). -/
theorem extensionPriority_trans {ε : AxisSign} {a b c : List (Position 2)}
    (h1 : ExtensionPriority ε a b) (h2 : ExtensionPriority ε b c) :
    ExtensionPriority ε a c := by
  rcases h1 with h1 | ⟨hab, hne1⟩ <;> rcases h2 with h2 | ⟨hbc, hne2⟩
  · -- turn, turn
    exact Or.inl (positionPriority_trans h1 h2)
  · -- turn, extension: the first difference lies strictly inside `b`
    left
    obtain ⟨k, htake, p, q, hp, hq, hpq⟩ := h1.exists_firstDiff
    have hk : k < b.length := (List.getElem?_eq_some_iff.mp hq).1
    have hbc' : b.take (k + 1) = c.take (k + 1) := take_eq_of_isPrefix hbc (by omega)
    exact (positionPriority_take_locality (a' := a) (b' := c) htake
      (by rw [hp, hq]; simpa using hpq) rfl hbc').mp h1
  · -- extension, turn
    obtain ⟨k, htake, p, q, hp, hq, hpq⟩ := h2.exists_firstDiff
    have hlen : a.length < b.length := lt_length_of_properPrefix hab hne1
    have hkc : k < c.length := (List.getElem?_eq_some_iff.mp hq).1
    by_cases hm : a.length ≤ k
    · -- `a` is a proper prefix of `c`
      right
      have hac : a = c.take a.length := by
        calc a = b.take a.length := by
              obtain ⟨t, rfl⟩ := hab
              simp
          _ = (b.take k).take a.length := by rw [List.take_take, Nat.min_eq_left hm]
          _ = (c.take k).take a.length := by rw [htake]
          _ = c.take a.length := by rw [List.take_take, Nat.min_eq_left hm]
      refine ⟨by rw [hac]; exact List.take_prefix _ _, fun h => ?_⟩
      subst h
      omega
    · -- `a` covers the first difference
      left
      have hak : b.take (k + 1) = a.take (k + 1) :=
        (take_eq_of_isPrefix hab (by omega)).symm
      exact (positionPriority_take_locality (a' := a) (b' := c) htake
        (by rw [hp, hq]; simpa using hpq) hak rfl).mp h2
  · -- extension, extension
    right
    refine ⟨hab.trans hbc, fun h => ?_⟩
    have h1 := lt_length_of_properPrefix hab hne1
    have h2 := lt_length_of_properPrefix hbc hne2
    subst h
    omega

/-- **X28-b.**  `ExtensionPriority` is trichotomous on every `PositionDomain`: two distinct
members are comparable one way or the other. -/
theorem extensionPriority_trichotomous (ε : AxisSign) {F : Set (List (Position 2))}
    (hF : PositionDomain F) {a b : List (Position 2)} (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) :
    ExtensionPriority ε a b ∨ ExtensionPriority ε b a := by
  by_cases h1 : a <+: b
  · exact Or.inl (Or.inr ⟨h1, hab⟩)
  by_cases h2 : b <+: a
  · exact Or.inr (Or.inr ⟨h2, hab.symm⟩)
  rcases positionPriority_total ε hF ha hb h1 h2 with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)

namespace PositionPriorityExample

end PositionPriorityExample

end Paths

end ATAM

end Tile


