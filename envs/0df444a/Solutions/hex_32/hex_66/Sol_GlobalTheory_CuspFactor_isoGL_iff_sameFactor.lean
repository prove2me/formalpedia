-- Prove2me | solution 1 for GlobalTheory.CuspFactor.isoGL_iff_sameFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:32:39.901194+00:00
-- url     : https://prove2.me/submissions/b697525e-8d77-40f0-bce2-1b704d71756b

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
import Theorems.hex_b1.hex_03.Thm_GlobalTheory_CuspFactor_nonempty_equiv_iff
import Theorems.hex_8d.hex_d1.Thm_GlobalTheory_CuspFactor_type_unique
import Theorems.hex_83.hex_c4.Thm_GlobalTheory_CuspFactor_isFactor_iff
import Theorems.hex_75.hex_f9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockProductIsomorphism_isoGL_iff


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
theorem _root_.solution [Finite F] [Nontrivial V] [Nontrivial V'] {b b' : Fin r → ℕ}
    {σ : Representation ℂ (blockTri (κ := F) b) V} {σ' : Representation ℂ (blockTri (κ := F) b') V'} {c c' d d' : ℕ}
    {W : Type} [AddCommGroup W] [Module ℂ W] {W' : Type} [AddCommGroup W'] [Module ℂ W']
    {ρ : Representation ℂ (GL (Fin d) F) W} {ρ' : Representation ℂ (GL (Fin d') F) W'}
    (H : BlockProductIsomorphism.IsFactor b σ c ρ) (H' : BlockProductIsomorphism.IsFactor b' σ' c' ρ') :
    BlockProductIsomorphism.IsoGL ρ ρ' ↔ BlockEmbeddingFactors.SameFactor b σ c b' σ' c' := by
  obtain ⟨h, H⟩ := (isFactor_iff b σ c ρ).1 H
  obtain ⟨h', H'⟩ := (isFactor_iff b' σ' c' ρ').1 H'
  constructor
  · intro hiso
    obtain rfl : d' = d := hiso.1
    obtain ⟨e⟩ := (nonempty_equiv_iff _ _).1 ((BlockProductIsomorphism.isoGL_iff ρ ρ').1 hiso)
    exact ⟨d', h, h', W, _, _, ρ, H, H.1, H'.2.of_linearEquiv_type e.symm⟩
  · rintro ⟨d₀, h₀, h₀', W₀, _, _, ρ₀, K, K'⟩
    obtain rfl : d₀ = d := h₀.symm.trans h
    obtain rfl : d₀ = d' := h₀'.symm.trans h'
    obtain ⟨e⟩ := type_unique _ _ _ H.2 K.2
    obtain ⟨e'⟩ := type_unique _ _ _ K'.2 H'.2
    exact (BlockProductIsomorphism.isoGL_iff ρ ρ').2 ((nonempty_equiv_iff _ _).2 ⟨e.trans e'⟩)
end GlobalTheory.CuspFactor
