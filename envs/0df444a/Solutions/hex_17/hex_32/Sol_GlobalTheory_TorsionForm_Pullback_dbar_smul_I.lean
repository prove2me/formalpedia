-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.dbar_smul_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:23:49.233916+00:00
-- url     : https://prove2.me/submissions/0d79fd9f-8a87-455a-b651-c271b58d3cd8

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
theorem _root_.solution (f : Pt E g → Ext m) (P v : Pt E g) :
    d01 f P (Complex.I • v) = -Complex.I • d01 f P v := by
  simp only [d01, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
end GlobalTheory.TorsionForm.Pullback
