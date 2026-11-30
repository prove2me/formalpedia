-- Prove2me | solution 1 for GlobalTheory.KummerTorsor.smul_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:26:23.676643+00:00
-- url     : https://prove2.me/submissions/374fae41-0efa-42af-9f92-50f0adfded7c

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective
import Theorems.hex_23.hex_94.Thm_GlobalTheory_KummerTorsor_gen_pow
import Theorems.hex_f9.hex_eb.Thm_GlobalTheory_KummerAlg_prod_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KummerTorsor
open GlobalTheory.KummerAlg
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {n : ℕ}
  (φ : MultilinearMap B (fun _ : Fin (n + 1) => L) B)
namespace GlobalTheory.KummerTorsor
theorem _root_.solution (e f : L) :
    (φ fun _ => f) • gen φ e = φ (Fin.cons e (fun _ => f) : Fin (n + 1) → L) • gen φ f := by
  rw [Algebra.smul_def, Algebra.smul_def, ← gen_pow, ← prod_gen, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring
end GlobalTheory.KummerTorsor
