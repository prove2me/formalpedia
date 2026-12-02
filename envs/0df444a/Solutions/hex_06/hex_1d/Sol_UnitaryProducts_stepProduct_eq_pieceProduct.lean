-- Prove2me | solution 1 for UnitaryProducts.stepProduct_eq_pieceProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:05:42.703154+00:00
-- url     : https://prove2.me/submissions/352bcc9d-63f2-4da0-a1fe-ff21139d36aa

module
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_d8.hex_ac.Def_UnitaryProducts_Walks_Logarithm

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Real
open UnitaryProducts
open UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {W G : ℝ → 𝕄} {N : ℕ}
    (h : ∀ j : ℕ, j < N → evol (G (j / N)) 1 = W (j / N)) :
    ∀ n ≤ N, stepProduct W N n = pieceProduct (fun _ ↦ 1) (fun j ↦ G (j / N)) n := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih => rw [stepProduct, ← h n (by omega), ih (by omega)]; rfl
end UnitaryProducts
