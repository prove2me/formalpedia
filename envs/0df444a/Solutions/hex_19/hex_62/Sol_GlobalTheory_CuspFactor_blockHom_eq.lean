-- Prove2me | solution 1 for GlobalTheory.CuspFactor.blockHom_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:14:24.496376+00:00
-- url     : https://prove2.me/submissions/3c5260aa-cf35-4a4d-a18b-00d2031d4521

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
import Theorems.hex_81.hex_8e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockEmbeddingFactors_blockEmb_in
import Theorems.hex_f8.hex_5f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockEmbeddingFactors_blockEmb_out
import Theorems.hex_64.hex_32.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockProductIsomorphism_extendMat_in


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
theorem _root_.solution (b : Fin r → ℕ) (c : ℕ) {d : ℕ} (h : (BlockProductIsomorphism.block b c).card = d)
    (h' : Fintype.card (BlockEmbeddingFactors.Block b c) = d) : BlockProductIsomorphism.blockHom F b c h = BlockEmbeddingFactors.blockEmb b c h' := by
  have he : ∀ a, (monoEquivOfFin (BlockEmbeddingFactors.Block b c) h' a).1 = BlockProductIsomorphism.blockEnum b c h a := by
    have := Finset.orderEmbOfFin_unique h (f := fun a => (monoEquivOfFin (BlockEmbeddingFactors.Block b c) h' a).1)
      (fun a => Finset.mem_filter.2 ⟨Finset.mem_univ _, (monoEquivOfFin (BlockEmbeddingFactors.Block b c) h' a).2⟩)
      (fun a a' haa => (monoEquivOfFin (BlockEmbeddingFactors.Block b c) h').strictMono haa)
    exact fun a => congrFun this a
  ext g i j
  show BlockProductIsomorphism.extendMat (BlockProductIsomorphism.blockEnum b c h) (g : Matrix (Fin d) (Fin d) F) i j = _
  by_cases hij : b i = c ∧ b j = c
  · obtain ⟨a, ha⟩ := (monoEquivOfFin (BlockEmbeddingFactors.Block b c) h').surjective ⟨i, hij.1⟩
    obtain ⟨a', ha'⟩ := (monoEquivOfFin (BlockEmbeddingFactors.Block b c) h').surjective ⟨j, hij.2⟩
    have h1 := BlockEmbeddingFactors.blockEmb_in b c h' g a a'
    have h2 := BlockProductIsomorphism.extendMat_in (BlockProductIsomorphism.blockEnum b c h) (g : Matrix (Fin d) (Fin d) F) a a'
    rw [← he, ← he] at h2
    rw [ha, ha'] at h1 h2
    exact h2.trans h1.symm
  · rw [BlockEmbeddingFactors.blockEmb_out b c h' g i j hij, BlockProductIsomorphism.extendMat_out]
    by_contra hc
    push Not at hc
    obtain ⟨⟨a, rfl⟩, ⟨a', rfl⟩⟩ := hc
    exact hij ⟨BlockProductIsomorphism.blockEnum_mem b c h a, BlockProductIsomorphism.blockEnum_mem b c h a'⟩
end GlobalTheory.CuspFactor
