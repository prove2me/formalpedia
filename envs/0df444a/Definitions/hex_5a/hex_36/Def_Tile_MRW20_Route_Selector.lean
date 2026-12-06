-- Prove2me | Definitions.hex_5a.hex_36.Def_Tile_MRW20_Route_Selector
-- name    : Tile_MRW20_Route_Selector
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:30:38.46739+00:00
-- url     : https://prove2.me/theorems/5a3641b1-4314-493c-84f6-bda47916e81c
-- title:
--   Tile.MRW20.Route.Selector
-- statement:
--   Height-first route selector.
--
--   Definition layer of module `Tile.MRW20.Route.Selector` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/Route/Selector.lean

import Definitions.hex_0a.hex_53.Def_Tile_ATAM_Paths_PositionPriority
import Mathlib.Data.Set.Finite.Basic

namespace Tile

namespace MRW20

namespace Route

open Geometry ATAM.Paths

/-- **X28-c (height).**  The second coordinate of the last position of `a` (`0` if `a` is empty). -/
def height (a : List (Position 2)) : ℤ :=
  (a.getLast?.map fun p => p 1).getD 0

/-- **X28-c (height-first order).**  `b` is higher than `a`, or at equal height `b` beats `a` in
`ExtensionPriority .positive`. -/
def succH (a b : List (Position 2)) : Prop :=
  height a < height b ∨ (height a = height b ∧ ExtensionPriority .positive a b)

/-- `succH` is irreflexive on all words. -/
theorem succH_irrefl (a : List (Position 2)) : ¬succH a a := by
  rintro (h | ⟨-, h⟩)
  · exact lt_irrefl _ h
  · exact extensionPriority_irrefl .positive a h

/-- `succH` is transitive on all words. -/
theorem succH_trans {a b c : List (Position 2)} (h1 : succH a b) (h2 : succH b c) :
    succH a c := by
  rcases h1 with h1 | ⟨e1, p1⟩ <;> rcases h2 with h2 | ⟨e2, p2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1 ▸ h2)
  · exact Or.inr ⟨e1.trans e2, extensionPriority_trans p1 p2⟩

/-- `succH` is trichotomous on every `PositionDomain`. -/
theorem succH_trichotomous {F : Set (List (Position 2))} (hF : PositionDomain F)
    {a b : List (Position 2)} (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) :
    succH a b ∨ succH b a := by
  rcases lt_trichotomy (height a) (height b) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases extensionPriority_trichotomous .positive hF ha hb hab with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

/-- `q` is the `succH`-greatest element of `F`. -/
def IsSuccHGreatest (F : Set (List (Position 2))) (q : List (Position 2)) : Prop :=
  q ∈ F ∧ ∀ b ∈ F, b ≠ q → succH b q

/-- Existence of a greatest element of a finite nonempty set under a transitive relation that
is total on the set. -/
theorem exists_greatest_finset {α : Type*} (r : α → α → Prop)
    (htrans : ∀ a b c, r a b → r b c → r a c) (s : Finset α)
    (htot : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → r a b ∨ r b a) :
    s.Nonempty → ∃ q ∈ s, ∀ b ∈ s, b ≠ q → r b q := by
  classical
  induction s using Finset.induction_on with
  | empty => intro h; exact absurd h (by simp)
  | insert a s ha ih =>
    intro _
    by_cases hs : s.Nonempty
    · obtain ⟨q, hq, hmax⟩ := ih (fun x hx y hy => htot x (Finset.mem_insert_of_mem hx) y
        (Finset.mem_insert_of_mem hy)) hs
      have haq : a ≠ q := fun h => ha (h ▸ hq)
      rcases htot a (Finset.mem_insert_self _ _) q (Finset.mem_insert_of_mem hq) haq with h | h
      · refine ⟨q, Finset.mem_insert_of_mem hq, fun b hb hbq => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact h
        · exact hmax b hb hbq
      · refine ⟨a, Finset.mem_insert_self _ _, fun b hb hba => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact absurd rfl hba
        · by_cases hbq : b = q
          · exact hbq ▸ h
          · exact htrans _ _ _ (hmax b hb hbq) h
    · refine ⟨a, Finset.mem_insert_self _ _, fun b hb hba => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact absurd rfl hba
      · exact absurd ⟨b, hb⟩ hs

/-- **X28-c (unique maximum).**  A finite nonempty `PositionDomain` has a unique
`succH`-greatest element `q*`. -/
theorem exists_unique_succH_greatest {F : Set (List (Position 2))} (hF : PositionDomain F)
    (hfin : F.Finite) (hne : F.Nonempty) : ∃! q, IsSuccHGreatest F q := by
  classical
  obtain ⟨q, hq, hmax⟩ := exists_greatest_finset succH (fun _ _ _ => succH_trans) hfin.toFinset
    (fun a ha b hb hab => succH_trichotomous hF (hfin.mem_toFinset.mp ha)
      (hfin.mem_toFinset.mp hb) hab)
    (by obtain ⟨x, hx⟩ := hne; exact ⟨x, hfin.mem_toFinset.mpr hx⟩)
  refine ⟨q, ⟨hfin.mem_toFinset.mp hq, fun b hb hbq =>
    hmax b (hfin.mem_toFinset.mpr hb) hbq⟩, ?_⟩
  rintro q' ⟨hq', hmax'⟩
  by_contra hne'
  have h1 : succH q' q := hmax q' (hfin.mem_toFinset.mpr hq') hne'
  have h2 : succH q q' := hmax' q (hfin.mem_toFinset.mp hq) (Ne.symm hne')
  exact succH_irrefl _ (succH_trans h1 h2)

end Route

end MRW20

end Tile


