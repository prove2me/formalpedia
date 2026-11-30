-- Prove2me | solution 1 for GlobalTheory.CuspFactor.exists_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:39:40.489448+00:00
-- url     : https://prove2.me/submissions/38dad431-3e81-43d0-85d8-a8c10f2c340e

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
import Theorems.hex_1d.hex_8b.Thm_GlobalTheory_CuspFactor_exists_type
import Theorems.hex_98.hex_e8.Thm_GlobalTheory_CuspFactor_diagBlock_emb_self
import Theorems.hex_f0.hex_b7.Thm_GlobalTheory_CuspFactor_diagBlock_emb_ne
import Theorems.hex_4b.hex_81.Thm_GlobalTheory_CuspFactor_apply_eq_of_diagBlock
import Theorems.hex_89.hex_19.Thm_GlobalTheory_CuspFactor_card_block
import Theorems.hex_19.hex_62.Thm_GlobalTheory_CuspFactor_blockHom_eq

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
theorem _root_.solution [Finite F] {b : Fin r → ℕ} {σ : Representation ℂ (blockTri (κ := F) b) V} (hσ : IsCuspDatum b σ)
    (c : ℕ) : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (ρ : Representation ℂ (GL (Fin (BlockProductIsomorphism.block b c).card) F) W), BlockProductIsomorphism.IsFactor b σ c ρ := by
  have h := card_block b c
  obtain ⟨W, i1, i2, ρ, hρ, H⟩ := exists_type σ hσ.irr (BlockEmbeddingFactors.blockEmb b c h) fun p => by
    let E := (Matrix.reindexAlgEquiv F F (monoEquivOfFin (BlockEmbeddingFactors.Block b c) h).toEquiv).toMulEquiv
    let g : GL (Fin (BlockProductIsomorphism.block b c).card) F := (E.symm.toMonoidHom.comp (diagBlock b c)).toHomUnits p
    have hg : diagBlock b c (BlockEmbeddingFactors.blockEmb b c h g) = diagBlock b c p := by
      rw [diagBlock_emb_self]
      exact E.apply_symm_apply _
    refine ⟨g, p * (BlockEmbeddingFactors.blockEmb b c h g)⁻¹, by rw [inv_mul_cancel_right], fun x => ?_⟩
    refine apply_eq_of_diagBlock hσ fun e => ?_
    rw [map_mul _ (p * _), map_mul _ _ (p * _)]
    by_cases he : e = c
    · subst he
      rw [map_mul, ← hg, ← map_mul, mul_inv_cancel, map_one, one_mul, mul_one]
    · rw [diagBlock_emb_ne b c e he, one_mul, mul_one]
  refine ⟨W, i1, i2, ρ, hρ, rfl, ?_⟩
  rw [blockHom_eq b c rfl h]
  exact H
end GlobalTheory.CuspFactor
