-- Prove2me | solution 3 for NaturalProofs.pre_last
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:22.467503+00:00
-- url     : https://prove2.me/submissions/7921cf77-cd2c-427e-9dee-1a0465df121f

module
public import Definitions.hex_c3.hex_41.Def_NaturalProofs_Circuits
public import Definitions.hex_ab.hex_51.Def_NaturalProofs_Prob
public import Definitions.hex_a6.hex_63.Def_NaturalProofs_GGM
set_option autoImplicit true
@[expose] public section
public section
open NaturalProofs
open MCircuit
variable (G : (k : ℕ) → (Fin k → Bool) → Fin (2 * k) → Bool)
theorem solution {n : ℕ} (i : ℕ) (x : Fin n → Bool) :
    pre (i + 1) x (Fin.last i) = (List.ofFn x).getD i false := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold pre; try unfold Fin.last; try unfold List.ofFn; first | rfl | omega | ring | norm_num | simp_all | grind)
