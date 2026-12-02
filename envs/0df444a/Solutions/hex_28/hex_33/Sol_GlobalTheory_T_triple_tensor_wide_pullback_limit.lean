-- Prove2me | solution 1 for GlobalTheory.T.triple_tensor_wide_pullback_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T15:07:03.556162+00:00
-- url     : https://prove2.me/submissions/a03aa985-69a6-43e7-a903-ffda5b51b0ef

import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTensorWidePullbackLimit
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
import Definitions.hex_da.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTensorWidePullbackLimitStatement
import Theorems.hex_9d.hex_40.Thm_GlobalTheory_CechOne_spec_tensor3_isLimit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC GlobalTheory.CechOne
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B], Nonempty (IsLimit (WidePullbackCone.mk (f := fun _ : Fin (2 + 1) => GlobalTheory.CechOne.fB A B) (Spec.map (CommRingCat.ofHom (algebraMap A (B ⊗[A] (B ⊗[A] B))))) (GlobalTheory.CechOne.y2 A B) (GlobalTheory.CechOne.hy2 A B))) := by
  first | (exact @GlobalTheory.CechOne.spec_tensor3_isLimit) | (exact GlobalTheory.CechOne.spec_tensor3_isLimit) | (intros; apply GlobalTheory.CechOne.spec_tensor3_isLimit  <;> assumption)
end _root_.GlobalTheory.T
