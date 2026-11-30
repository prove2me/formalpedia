-- Prove2me | solution 1 for GlobalTheory.SUCong.card_skewTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:56:50.315642+00:00
-- url     : https://prove2.me/submissions/a6e0ac7b-7a6f-4892-b3a6-64ccfc4af21b

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_1e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewTangentReductionStatement
import Definitions.hex_97.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraFiniteCardStatement
import Definitions.hex_92.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFormResidueFieldDataStatement
import Definitions.hex_cf.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSkewTraceEq
import Theorems.hex_51.hex_72.Thm_GlobalTheory_SUCong_exists_resInv
import Theorems.hex_07.hex_bb.Thm_GlobalTheory_T_good_form_residue_field_data
import Theorems.hex_59.hex_d1.Thm_GlobalTheory_T_skew_tangent_reduction
import Theorems.hex_7e.hex_69.Thm_GlobalTheory_T_unitary_lie_algebra_finite_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCong
namespace GlobalTheory.SUCong
theorem _root_.solution : ∀ {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (S : Subring A) (σ : A →+* A) (H : Matrix n n A) (ϖ : A) (q : ℕ), GoodRing S σ ϖ q → GoodForm S σ H → Nat.card (skewTr S σ H ϖ) = q ^ (Fintype.card n ^ 2 - 1) := by
  intro A _ n _ _ S σ H ϖ q hR hF
  obtain ⟨τ, hτ⟩ := exists_resInv S σ ϖ hR.2.2.1 hR.2.1 hR.2.2.2.1
  obtain ⟨k, w, H', hk, hw1, hwu, hdec, hinv, hq, hH, hH'⟩ := GlobalTheory.T.good_form_residue_field_data S σ H ϖ q τ hR hF hτ
  rw [GlobalTheory.T.skew_tangent_reduction S σ H ϖ τ hR.2.2.1 hR.2.1 hF.1 hτ]
  exact GlobalTheory.T.unitary_lie_algebra_finite_card τ k w _ H' q hk hw1 hwu hdec hinv hq hH hH'
end GlobalTheory.SUCong
