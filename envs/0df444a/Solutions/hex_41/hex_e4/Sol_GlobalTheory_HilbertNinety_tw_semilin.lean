-- Prove2me | solution 1 for GlobalTheory.HilbertNinety.tw_semilin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:40:12.15362+00:00
-- url     : https://prove2.me/submissions/f6411765-07c1-4cd4-8a71-c5e992253081

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_03.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLinearEquivOfPiFinPowFiniteStatement
import Definitions.hex_6a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentSemilinearBijectiveStatement
import Definitions.hex_df.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundaryOfNormOneInSubalgebra
import Theorems.hex_17.hex_b2.Thm_GlobalTheory_HilbertNinety_tw_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.HilbertNinety
variable {F F' : Type} [Field F] [Field F'] [Algebra F F']
namespace GlobalTheory.HilbertNinety
theorem _root_.solution (s : F' ≃ₐ[F] F') {n : ℕ} (B : Subalgebra F' (Matrix (Fin n) (Fin n) F'))
    (hB : ∀ x ∈ B, x.map s ∈ B) (δ : GL (Fin n) F')
    (hδ : ((δ⁻¹ : GL (Fin n) F') : Matrix (Fin n) (Fin n) F') ∈ B) (c : F') (v : B) :
    tw s B hB δ hδ (c • v) = s c • tw s B hB δ hδ v := by
  apply Subtype.ext
  simp only [tw_apply, SetLike.val_smul, mapS_smul, smul_mul_assoc]
end GlobalTheory.HilbertNinety
