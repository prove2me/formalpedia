-- Prove2me | solution 1 for GlobalTheory.HilbertNinety.tw_pow_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:57:37.176587+00:00
-- url     : https://prove2.me/submissions/15b405dc-9110-4201-80b9-62a2f7c5b130

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_03.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLinearEquivOfPiFinPowFiniteStatement
import Definitions.hex_6a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentSemilinearBijectiveStatement
import Definitions.hex_df.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundaryOfNormOneInSubalgebra
import Theorems.hex_c8.hex_fc.Thm_GlobalTheory_HilbertNinety_tw_pow
import Theorems.hex_f4.hex_ad.Thm_GlobalTheory_HilbertNinety_pow_finrank_eq_one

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
theorem _root_.solution [Finite F'] (s : F' ≃ₐ[F] F') {n : ℕ} (B : Subalgebra F' (Matrix (Fin n) (Fin n) F'))
    (hB : ∀ x ∈ B, x.map s ∈ B) (δ : GL (Fin n) F')
    (hδ : ((δ⁻¹ : GL (Fin n) F') : Matrix (Fin n) (Fin n) F') ∈ B)
    (h1 : nrmG (galAct F F' n) s (Module.finrank F F') δ = 1) :
    tw s B hB δ hδ ^ Module.finrank F F' = 1 := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [tw_pow, pow_finrank_eq_one, h1]
  ext i k
  simp
end GlobalTheory.HilbertNinety
