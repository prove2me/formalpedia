-- Prove2me | solution 1 for LateralTheory.DivDb.ConjugateIdempotents.compose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:52:53.362541+00:00
-- url     : https://prove2.me/submissions/1ab892cc-bf4e-4512-8ce0-1cedbc25e29f

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_05.hex_77.Def_Development_EtaleCohomology_DivisorCycles_ConjugateIdempotents
import Theorems.hex_33.hex_69.Thm_LateralTheory_DivDb_ConjugateIdempotents_right_p
import Theorems.hex_33.hex_4e.Thm_LateralTheory_DivDb_ConjugateIdempotents_left_q

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ConjugateIdempotents
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.ConjugateIdempotents
theorem _root_.solution {A : Subalgebra C (Mat C N)} {p q : Fin n → Mat C N} (hp : Sys p) (hq : Sys q)
    {j j' k k' : Fin n} (h1 : Iso A (q j) (p k)) (h2 : Iso A (q j) (p k')) (h3 : Iso A (q j') (p k)) :
    Iso A (q j') (p k') := by
  obtain ⟨α1, hα1, β1, hβ1, e1, f1, g1, k1⟩ := h1
  obtain ⟨α2, hα2, β2, hβ2, e2, f2, g2, k2⟩ := h2
  obtain ⟨α3, hα3, β3, hβ3, e3, f3, g3, k3⟩ := h3
  have a3p := right_p (hp.1.idem k) g3
  have qa1 := left_q (hq.1.idem j) g1
  have qa2 := left_q (hq.1.idem j) g2
  have pb1 := left_q (hp.1.idem k) k1
  have b2q := right_p (hq.1.idem j) k2
  have pb3 := left_q (hp.1.idem k) k3
  have qa3 := left_q (hq.1.idem j') g3
  have a2p := right_p (hp.1.idem k') g2
  have pb2 := left_q (hp.1.idem k') k2
  have b3q := right_p (hq.1.idem j') k3
  refine ⟨α3 * β1 * α2, A.mul_mem (A.mul_mem hα3 hβ1) hα2, β2 * α1 * β3,
    A.mul_mem (A.mul_mem hβ2 hα1) hβ3, ?_, ?_, ?_, ?_⟩
  · simp only [mul_assoc]
    rw [← mul_assoc α2 β2, e2, ← mul_assoc (q j) α1, qa1, ← mul_assoc β1 α1, f1, ← mul_assoc, a3p, e3]
  · simp only [mul_assoc]
    rw [← mul_assoc β3 α3, f3, ← mul_assoc (p k) β1, pb1, ← mul_assoc α1 β1, e1, qa2, f2]
  · rw [← mul_assoc, ← mul_assoc, qa3, mul_assoc, a2p]
  · rw [← mul_assoc, ← mul_assoc, pb2, mul_assoc, b3q]
end LateralTheory.DivDb.ConjugateIdempotents
