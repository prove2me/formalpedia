-- Prove2me | solution 1 for GlobalTheory.LeviCut.phiL_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:20:57.932139+00:00
-- url     : https://prove2.me/submissions/b7c1cf03-35dc-4496-9b60-07b65c362798

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_fb.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylRestrictionLatticeTensorOfSubstitutionSt
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
namespace GlobalTheory.LeviCut
theorem _root_.solution (p q : ℕ) (h : MvPolynomial (Fin p × Fin p) ℤ) :
    phiL p q (map (C : ℤ →+* MvPolynomial (Fin q × Fin q) ℤ) h) = h ⊗ₜ 1 := by
  have : (phiL p q).comp (map (C : ℤ →+* MvPolynomial (Fin q × Fin q) ℤ)) =
      (Algebra.TensorProduct.includeLeft : _ →ₐ[ℤ] _ ⊗[ℤ] MvPolynomial (Fin q × Fin q) ℤ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int (((phiL p q).comp (map (C : ℤ →+* MvPolynomial (Fin q × Fin q) ℤ))).comp C) (((Algebra.TensorProduct.includeLeft : _ →ₐ[ℤ] _ ⊗[ℤ] MvPolynomial (Fin q × Fin q) ℤ).toRingHom).comp C)) r
    intro v; (simp [phiL])
  exact DFunLike.congr_fun this h
end GlobalTheory.LeviCut
