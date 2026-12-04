-- Prove2me | solution 1 for GlobalTheory.FockHol.fockL_aniso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:32:47.280406+00:00
-- url     : https://prove2.me/submissions/416a7c34-b063-467b-b7be-87277a640116

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjointStatement
import Definitions.hex_d6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockActionsIsHolomorphicProductKRepFamily
import Theorems.hex_78.hex_50.Thm_Formalism_L2_DIV_fockL_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockHol
open Matrix
namespace GlobalTheory.FockHol
theorem _root_.solution {σ : Type} (f : MvPolynomial σ ℂ) (h : Formalism.L2.DIV.fockL f f = 0) : f = 0 := by
  by_contra hf
  have e : Formalism.L2.DIV.fockL f f =
      ((∑ m ∈ f.support, ‖f.coeff m‖ ^ 2 * (Formalism.L2.DIV.mfact m : ℝ) : ℝ) : ℂ) := by
    rw [Formalism.L2.DIV.fockL_apply]
    unfold Formalism.L2.DIV.fockS
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Complex.conj_mul']
    rfl
  rw [e, Complex.ofReal_eq_zero] at h
  refine ne_of_gt (Finset.sum_pos (fun m hm => mul_pos (pow_pos (norm_pos_iff.mpr
    (MvPolynomial.mem_support_iff.mp hm)) 2) ?_) (MvPolynomial.support_nonempty.mpr hf)) h
  exact_mod_cast Finset.prod_pos fun k _ => Nat.factorial_pos _
end GlobalTheory.FockHol
