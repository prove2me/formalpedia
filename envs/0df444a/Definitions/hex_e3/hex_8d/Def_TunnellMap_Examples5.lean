-- Prove2me | Definitions.hex_e3.hex_8d.Def_TunnellMap_Examples5
-- name    : TunnellMap_Examples5
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T06:48:16.688606+00:00
-- url     : https://prove2.me/theorems/e38d3a69-fd79-5b49-b301-95c75ce4d4bb
-- title:
--   Examples5
-- statement:
--   Definitions and structural lemmas for Examples5, from Aakash Gurung (GrgAakash/tunnell-two-to-one-map; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Two-to-one executable map between Tunnell representation sets development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples5.lean

import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
set_option autoImplicit true
namespace TunnellMap
namespace Examples5
theorem pos5 : (0 : ℤ) < 5 := by decide
theorem odd5 : Odd (5 : ℤ) := ⟨2, by ring⟩
theorem squarefree5 : Squarefree (5 : ℤ) :=
  (by norm_num : Prime (5 : ℤ)).squarefree
theorem isEmpty_bRep5 : IsEmpty (BRep 5) := by
  constructor
  rintro ⟨⟨x, y, z⟩, h⟩
  change 2 * x ^ 2 + y ^ 2 + 8 * z ^ 2 = 5 at h
  have hx₁ : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg (x - 1)]
  have hx₂ : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg (x + 1)]
  have hy₁ : y ≤ 2 := by nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg (y - 2)]
  have hy₂ : -2 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg (y + 2)]
  have hz₁ : z ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (z - 1)]
  have hz₂ : -1 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (z + 1)]
  interval_cases x <;> interval_cases y <;> interval_cases z <;> omega
theorem isEmpty_aRep5 : IsEmpty (ARep 5) := by
  constructor
  rintro ⟨⟨x, y, z⟩, h⟩
  change 2 * x ^ 2 + y ^ 2 + 32 * z ^ 2 = 5 at h
  have hx₁ : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg (x - 1)]
  have hx₂ : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg (x + 1)]
  have hy₁ : y ≤ 2 := by nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg (y - 2)]
  have hy₂ : -2 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg (y + 2)]
  have hz₁ : z ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (z - 1)]
  have hz₂ : -1 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (z + 1)]
  interval_cases x <;> interval_cases y <;> interval_cases z <;> omega
theorem balance5 : Nat.card (BRep 5) = 2 * Nat.card (ARep 5) := by
  have h₁ : Nat.card (BRep 5) = 0 := @Nat.card_of_isEmpty _ isEmpty_bRep5
  have h₂ : Nat.card (ARep 5) = 0 := @Nat.card_of_isEmpty _ isEmpty_aRep5
  rw [h₁, h₂]
def tunnellMap5 : BRep 5 → ARep 5 :=
  paperTunnellMapTotal odd5 pos5 squarefree5 balance5
def runCheck5 (name : String) (b : Bool) : IO Unit :=
  unless b do throw (IO.userError ("n = 5 regression test failed: " ++ name))
def runEmptyCaseTests : IO Unit := do
  runCheck5 "the source enumeration is empty" (bRepList 5).isEmpty
  runCheck5 "the target enumeration is empty" (aRepList 5).isEmpty
  runCheck5 "the public map is total on all sources"
    ((bRepList 5).all fun p => decide (tunnellMap5 p = tunnellMap5 p))
  IO.println ("fallback-free public map at n = 5 (empty case): all executable tests passed")
end Examples5
end TunnellMap


