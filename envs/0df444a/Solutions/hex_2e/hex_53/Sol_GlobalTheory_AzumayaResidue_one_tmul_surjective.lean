-- Prove2me | solution 1 for GlobalTheory.AzumayaResidue.one_tmul_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:34:00.432114+00:00
-- url     : https://prove2.me/submissions/49961724-a804-48f5-af2d-304d10c3e5ab

import Mathlib
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaBaseChange
import Definitions.hex_cd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOneTmulEq
import Definitions.hex_9d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsResidueIdempotent
import Theorems.hex_ed.hex_ff.Thm_GlobalTheory_OneTensorExistence_exists_one_tmul_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct
open GlobalTheory GlobalTheory.AzumayaResidue
namespace GlobalTheory.AzumayaResidue
theorem _root_.solution (A : Type) [CommRing A] [IsLocalRing A] (Λ : Type)
    [Ring Λ] [Algebra A Λ] (z : ResidueField A ⊗[A] Λ) : ∃ y : Λ, (1 : ResidueField A) ⊗ₜ[A] y = z := by
  first
  | exact @_root_.GlobalTheory.OneTensorExistence.exists_one_tmul_eq
  | exact _root_.GlobalTheory.OneTensorExistence.exists_one_tmul_eq
  | (apply _root_.GlobalTheory.OneTensorExistence.exists_one_tmul_eq <;> assumption)
  | (intros; apply _root_.GlobalTheory.OneTensorExistence.exists_one_tmul_eq <;> assumption)
  | (intros; apply @_root_.GlobalTheory.OneTensorExistence.exists_one_tmul_eq <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.OneTensorExistence.exists_one_tmul_eq ..)
end GlobalTheory.AzumayaResidue
