-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Hz.LeafSup_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:50:18.973353+00:00
-- url     : https://prove2.me/submissions/c3e40ec7-81d9-40fe-af22-5ce9717557fa

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_ce.hex_96.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSupPf
import Theorems.hex_a5.hex_fb.Thm_LateralTheory_CohomologicalPurity_Hz_sup_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz
namespace LateralTheory.CohomologicalPurity.Hz
theorem _root_.solution : LeafSup := by
  intro A S S' _ _ _ φ φ' I h h'
  let _ : Algebra A S := φ.toAlgebra
  let _ : Algebra A S' := φ'.toAlgebra
  refine ⟨S ⊗[A] S', inferInstance, (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := S) (B := S') : S →ₐ[A] S ⊗[A] S').toRingHom,
    (Algebra.TensorProduct.includeRight (R := A) (A := S) (B := S') : S' →ₐ[A] S ⊗[A] S').toRingHom, ?_, ?_⟩
  · exact RingHom.ext fun a => ((Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := S) (B := S')).commutes a).trans
      ((Algebra.TensorProduct.includeRight (R := A) (A := S) (B := S')).commutes a).symm
  · have e : (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := S) (B := S') : S →ₐ[A] S ⊗[A] S').toRingHom.comp φ =
        algebraMap A (S ⊗[A] S') :=
      RingHom.ext fun a => (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := S) (B := S')).commutes a
    rw [e]
    exact sup_good I h h'
end LateralTheory.CohomologicalPurity.Hz
