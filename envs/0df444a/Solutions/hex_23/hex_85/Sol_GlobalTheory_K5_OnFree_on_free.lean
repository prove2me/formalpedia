-- Prove2me | solution 1 for GlobalTheory.K5.OnFree.on_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:02:46.872169+00:00
-- url     : https://prove2.me/submissions/7c519b55-b4ed-466b-b580-105ed14e99db

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_26.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPow
import Theorems.hex_11.hex_1b.Thm_GlobalTheory_K5_OnFree_exists_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OnFree
namespace GlobalTheory.K5.OnFree
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    ∃ b : Module.Basis (Fin (Nat.totient (p ^ n)) × Fin (p ^ n)) (O0 p) (On p n),
      ∀ i j, b (i, j) = xn p n ^ (i : ℕ) * yn p n ^ (j : ℕ) := by
  rcases subsingleton_or_nontrivial (O0 p) with h | h
  · haveI : Subsingleton (On p n) := Module.subsingleton (O0 p) _
    exact ⟨Module.Basis.ofRepr (LinearEquiv.ofSubsingleton _ _), fun _ _ => Subsingleton.elim _ _⟩
  · have hpos : 0 < p ^ n := pow_pos hp.out.pos n
    exact exists_basis (cyclotomic (p ^ n) (O0 p)) (p ^ n) (qO p) (cyclotomic.monic _ _) _
      (natDegree_cyclotomic _ _) (Nat.totient_pos.2 hpos) hpos.ne'
end GlobalTheory.K5.OnFree
