-- Prove2me | solution 1 for GlobalTheory.AlmostEt.IsDerOn.pow_succ_der
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:50:35.207978+00:00
-- url     : https://prove2.me/submissions/2e796366-397e-44d7-9683-b6ae4f0e4211

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_15.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationOnISupOfCompatible
import Definitions.hex_f9.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationTowerLevelAlgebraPrescribedStatement
import Definitions.hex_0d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTowerUnionZetaDerivationModIntegralClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt
variable {A S M : Type*} [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M]
namespace GlobalTheory.AlmostEt
namespace IsDerOn
theorem _root_.solution {B : Subalgebra A S} {D : S → M} (h : IsDerOn B D) {x : S} (hx : x ∈ B)
    (k : ℕ) : D (x ^ (k + 1)) = (((k + 1 : ℕ) : S) * x ^ k) • D x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [_root_.pow_succ' x (k + 1), h.mul x hx _ (pow_mem hx _), ih, smul_smul, ← add_smul]
    congr 1
    push_cast
    ring
end IsDerOn
end GlobalTheory.AlmostEt
