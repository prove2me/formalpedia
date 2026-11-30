-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.dz_smul_I_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:23:40.957199+00:00
-- url     : https://prove2.me/submissions/5f578667-848c-4a41-a9c6-01b670ac9627

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable {m : ℕ}
namespace GlobalTheory.TorsionForm.Pullback
theorem _root_.solution (f : Pt E g → ℂ) (P v : Pt E g) :
    d10 f P (Complex.I • v) = Complex.I • d10 f P v := by
  simp only [d10, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, smul_eq_mul]; ring_nf
  simp only [Complex.I_sq]; ring
end GlobalTheory.TorsionForm.Pullback
