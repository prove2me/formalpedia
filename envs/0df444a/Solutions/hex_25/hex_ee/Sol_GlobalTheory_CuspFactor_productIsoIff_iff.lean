-- Prove2me | solution 1 for GlobalTheory.CuspFactor.productIsoIff_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:04:01.220769+00:00
-- url     : https://prove2.me/submissions/cafa9753-26e5-4833-a906-39a558464a15

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
import Theorems.hex_31.hex_34.Thm_GlobalTheory_CuspFactor_finiteDimensional_of_irr
import Theorems.hex_01.hex_5f.Thm_GlobalTheory_CuspFactor_distinct_of_regular
import Theorems.hex_ec.hex_ed.Thm_GlobalTheory_CuspFactor_regular_of_distinct
import Theorems.hex_13.hex_6b.Thm_GlobalTheory_CuspFactor_factorSet_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspFactor
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke Representation
variable {F : Type} [Field F] {r : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {V' : Type} [AddCommGroup V'] [Module ℂ V']
namespace GlobalTheory.CuspFactor
theorem _root_.solution : BlockProductIsomorphism.ProductIsoIff ↔ BlockEmbeddingFactors.ProductIsoIff := by
  constructor
  · intro H F _ _ r b b' V _ _ _ V' _ _ _ σ σ' hσ hd hσ' hd'
    obtain ⟨d, W, _, _, ρ, h⟩ := regular_of_distinct hσ hd
    obtain ⟨d', W', _, _, ρ', h'⟩ := regular_of_distinct hσ' hd'
    exact (H F r b V σ d W ρ b' V' σ' d' W' ρ' h h').trans (factorSet_iff h h')
  · intro H F _ _ r b V _ _ σ d W _ _ ρ b' V' _ _ σ' d' W' _ _ ρ' h h'
    have := finiteDimensional_of_irr σ h.1.irr
    have := finiteDimensional_of_irr σ' h'.1.irr
    exact (H F r b b' V V' σ σ' h.1 (distinct_of_regular h).2 h'.1 (distinct_of_regular h').2).trans
      (factorSet_iff h h').symm
end GlobalTheory.CuspFactor
