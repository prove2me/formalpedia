-- Prove2me | Definitions.hex_da.hex_82.Def_SQChunk065h1
-- name    : SQChunk065h1
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:29:36.007339+00:00
-- url     : https://prove2.me/theorems/da82a545-13fa-5f9d-a529-36631737504c
-- title:
--   SQChunk065h1
-- statement:
--   SQChunk065h1 is a chunk in the square-exponent development defining Grid cells and nonempty oriented seams, seam ranks, stations and ports, following the published development. It is the g1-repair successor: its body is byte-identical to the burned 065g1 body, with a Mathlib-only header, because the body references no names from the predecessor chunk.

import Mathlib

set_option autoImplicit false

/-! # Cells of a network and their nonempty oriented seams -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

structure Grid (V E C : Type) where
  src : E → V
  dst : E → V
  cell : V → C
  stationRank : V → ℕ := fun _ => 0
  cellRank : C → ℕ := fun _ => 0
  packetRank : E → ℕ := fun _ => 0

namespace Grid
open Finset
open scoped Classical

variable {V E C : Type} (g : Grid V E C)

abbrev Seam := {p : C × C // p.1 ≠ p.2 ∧ ∃ e, g.cell (g.src e) = p.1 ∧ g.cell (g.dst e) = p.2}

def seamRank (v : g.Seam) := Nat.pair (g.cellRank v.val.1) (g.cellRank v.val.2)

def stations [Fintype V] (c : C) := univ.filter fun v => g.cell v = c

def ports [Fintype C] (c : C) := univ.filter fun s : g.Seam => s.val.1 = c ∨ s.val.2 = c

def uses [Fintype E] (v : V) := univ.filter fun e => g.src e = v ∨ g.dst e = v

def carries [Fintype E] (s : g.Seam) :=
  univ.filter fun e => g.cell (g.src e) = s.val.1 ∧ g.cell (g.dst e) = s.val.2

end Grid
end OAI.LinearAlgebra.MatrixExponent.Sphere
end

/-! # Counting port incidences in a grid of stations -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Grid
open Finset
open scoped Classical

variable {V E C : Type} [Fintype C] (g : Grid V E C)

/-- Each crossing wire along a port charges its unique endpoint in this cell. -/
theorem carries_le_uses [Fintype V] [Fintype E] (c : C) :
    ∑ s ∈ g.ports c, (g.carries s).card ≤ ∑ v ∈ g.stations c, (g.uses v).card := by
  rw [← card_sigma, ← card_sigma]
  let charge (p : Σ _ : g.Seam, E) : Σ _ : V, E :=
    ⟨if p.1.val.1 = c then g.src p.2 else g.dst p.2, p.2⟩
  apply card_le_card_of_injOn charge
  · rintro ⟨s, e⟩ he
    obtain ⟨hs, ha, hb⟩ : (s.val.1 = c ∨ s.val.2 = c) ∧
        g.cell (g.src e) = s.val.1 ∧ g.cell (g.dst e) = s.val.2 := by
      simpa only [mem_coe, mem_sigma, ports, carries, mem_filter_univ] using he
    by_cases hd : s.val.1 = c
    · simp [charge, hd, stations, uses, ha]
    · simp [charge, hd, stations, uses, hb, hs.resolve_left hd]
  · rintro ⟨s, e⟩ he ⟨t, a⟩ ha eq
    have ee : e = a := congrArg (fun p => p.2) eq
    subst a
    have hs := (mem_filter.mp (mem_sigma.mp he).2).2
    have ht := (mem_filter.mp (mem_sigma.mp ha).2).2
    have st : s = t := Subtype.ext (Prod.ext (hs.1.symm.trans ht.1) (hs.2.symm.trans ht.2))
    cases st
    rfl

/-- Each neighboring cell contributes at most two oriented ports. -/
theorem ports_bound (N : C → Finset C) (sym : ∀ c d, d ∈ N c → c ∈ N d)
    (adj : ∀ e, g.cell (g.src e) ≠ g.cell (g.dst e) → g.cell (g.dst e) ∈ N (g.cell (g.src e)))
    (c : C) : (g.ports c).card ≤ 2 * (N c).card := by
  calc
    _ ≤ (({c} ×ˢ N c) ∪ (N c ×ˢ {c})).card := by
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro s hs
      obtain ⟨hne, e, ha, hb⟩ := s.property
      have hn : s.val.2 ∈ N s.val.1 := by rw [← ha, ← hb] at hne ⊢; exact adj e hne
      rcases (mem_filter.mp hs).2 with rfl | rfl
      · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _, hn⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨sym _ _ hn, mem_singleton_self _⟩)
    _ ≤ _ := by simpa [Nat.two_mul] using card_union_le ({c} ×ˢ N c) (N c ×ˢ {c})

end OAI.LinearAlgebra.MatrixExponent.Sphere.Grid
end


