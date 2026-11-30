-- Prove2me | solution 1 for GlobalTheory.CuspFactor.factorSet_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:44:18.450163+00:00
-- url     : https://prove2.me/submissions/16414c3e-026d-4085-9f41-437089bbc5df

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
import Theorems.hex_2f.hex_86.Thm_GlobalTheory_CuspFactor_nontrivial_of_irr
import Theorems.hex_32.hex_66.Thm_GlobalTheory_CuspFactor_isoGL_iff_sameFactor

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
theorem _root_.solution [Finite F] {b b' : Fin r → ℕ} {σ : Representation ℂ (blockTri (κ := F) b) V}
    {σ' : Representation ℂ (blockTri (κ := F) b') V'}
    {d : ℕ → ℕ} {W : ℕ → Type} [∀ c, AddCommGroup (W c)] [∀ c, Module ℂ (W c)]
    {ρ : ∀ c, Representation ℂ (GL (Fin (d c)) F) (W c)}
    {d' : ℕ → ℕ} {W' : ℕ → Type} [∀ c, AddCommGroup (W' c)] [∀ c, Module ℂ (W' c)]
    {ρ' : ∀ c, Representation ℂ (GL (Fin (d' c)) F) (W' c)}
    (H : BlockProductIsomorphism.IsRegularCusp b σ d W ρ) (H' : BlockProductIsomorphism.IsRegularCusp b' σ' d' W' ρ') :
    ((∀ c ∈ Set.range b, ∃ c' ∈ Set.range b', BlockProductIsomorphism.IsoGL (ρ c) (ρ' c')) ∧
      (∀ c' ∈ Set.range b', ∃ c ∈ Set.range b, BlockProductIsomorphism.IsoGL (ρ c) (ρ' c'))) ↔ BlockEmbeddingFactors.SameFactorSet b σ b' σ' := by
  have := nontrivial_of_irr σ H.1.irr
  have := nontrivial_of_irr σ' H'.1.irr
  exact and_congr
    (forall₂_congr fun c hc => exists_congr fun c' => and_congr_right fun hc' =>
      isoGL_iff_sameFactor (H.2.1 c hc) (H'.2.1 c' hc'))
    (forall₂_congr fun c' hc' => exists_congr fun c => and_congr_right fun hc =>
      isoGL_iff_sameFactor (H.2.1 c hc) (H'.2.1 c' hc'))
end GlobalTheory.CuspFactor
