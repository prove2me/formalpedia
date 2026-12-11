-- Prove2me | Definitions.hex_36.hex_8e.Def_SQChunk074mb
-- name    : SQChunk074mb
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:03:35.636452+00:00
-- url     : https://prove2.me/theorems/368eb2dc-2ea4-581a-a365-c0036b4499f2
-- title:
--   SQChunk074mb
-- statement:
--   SQChunk074mb is a chunk of the square-exponent development, importing only the published server module Def_SQChunk074ma. It compares the long addresses once at every host in the History.Reset.Tile section, with the maskCost definition and mask_net theorem, as the finer recut of the burned SQChunk074kb body (block 3 only). $$\\mathrm{mass}(G)\\le L.\\mathrm{cap}$$ The mass bound after reset is the load budget needed for subsequent assembly steps. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_SQChunk074ma (job 7ab96562 PUBLISHED run444).

import Definitions.hex_4f.hex_5d.Def_SQChunk074ma

set_option autoImplicit false

/-! # Comparing the long addresses once at every host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
open Coloring Neighborhood
variable {F : Type} [Field F] (A : Template F) (n : ℕ)
local notation "m" => A.scheme.m
local notation "d" => A.scheme.d

def maskCost := A.format.width + 2 ^ m * (100 + (m + 2 ^ ((d + 1) * n))) ^ 50

theorem mask_net (hn : 0 < n) : Circuit F A.format (.vec m (coincides d n)) (mask A n) (maskCost A n) := by
  have nav : Circuit F A.format (Neighborhood.Rows m d) A.nav (A.format.width + 2 * (Neighborhood.Rows m d).width) :=
    Circuit.project (A := A.format) (D := Neighborhood.Rows m d) (fun z => .inl (z.1, .inl z.2)) (fun _ _ => rfl)
  let t := m + 2 ^ ((d + 1) * n)
  obtain ⟨s, net, hs⟩ := (cheap_walks F m d n hn).comp (cheap_equal F (Nat.le_add_right ..) (Nat.le_add_left ..))
  refine (nav.comp net).mono ?_
  have hq := Nat.two_pow_pos ((d + 1) * n)
  have hc : 2 * (2 ^ m * (100 + t) ^ 26) ≤ 2 ^ m * (100 + t) ^ 50 := calc
    _ = 2 ^ m * (2 * (100 + t) ^ 26) := mul_left_comm ..
    _ ≤ 2 ^ m * (100 + t) ^ 27 := by rw [pow_succ' (100 + t) 26]; gcongr; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  change (Neighborhood.Rows m d).width + _ + s ≤ 2 ^ m * (100 + t) ^ 26 at hs
  change _ ≤ A.format.width + 2 ^ m * (100 + t) ^ 50
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
end


