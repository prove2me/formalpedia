-- Prove2me | solution 1 for GlobalTheory.T.flat_quotient_smul_top_of_surjective_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:24:38.027999+00:00
-- url     : https://prove2.me/submissions/3a3a7f28-4221-4cd9-a391-51cc27d149d3

import Mathlib
import Definitions.hex_a9.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatQuotientSmulTopOfSurjectiveFlat
import Mathlib
import Definitions.hex_2f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatQuotientSmulTopOfSurjectiveFlatStatement
import Theorems.hex_bf.hex_b7.Thm_GlobalTheory_flat_quot_smul_top_of_surj_flat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P R₁ B B₁ : Type) [CommRing P] [CommRing R₁] [CommRing B] [CommRing B₁] [Algebra P B] (f₁ : P →+* R₁) (a₁ : R₁ →+* B₁) (c₁ : B →+* B₁), Function.Surjective f₁ → Function.Surjective c₁ → c₁.comp (algebraMap P B) = a₁.comp f₁ → RingHom.ker c₁ = (RingHom.ker f₁).map (algebraMap P B) → a₁.Flat → Module.Flat (P ⧸ RingHom.ker f₁) (B ⧸ (RingHom.ker f₁ • ⊤ : Submodule P B)) := by
  first | exact @GlobalTheory.flat_quot_smul_top_of_surj_flat | exact GlobalTheory.flat_quot_smul_top_of_surj_flat | (intros; apply GlobalTheory.flat_quot_smul_top_of_surj_flat <;> assumption)
end _root_.GlobalTheory.T
