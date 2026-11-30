-- Prove2me | Definitions.hex_e3.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleSumEighthOf
-- name    : Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleSumEighthOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T06:16:33.594861+00:00
-- url     : https://prove2.me/theorems/e3b507ed-02e5-5677-98b7-be8cce76b9ec
-- title:
--   Triple Sum Eighth Of
-- statement:
--   Definitions and structural lemmas for Triple Sum Eighth Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/TripleSumEighthOf.lean

import Definitions.hex_86.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_GaussDegenerate
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply


set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
namespace Formalism.L2.Th1.H
namespace Tri
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def pairs (Λ₁ Λ₂ Λ₃ : AddSubgroup V) : AddSubgroup (V × V) where
  carrier := {p | p.1 ∈ Λ₃ ∧ p.2 ∈ Λ₂ ∧ p.1 + p.2 ∈ Λ₁}
  zero_mem' := ⟨Λ₃.zero_mem, Λ₂.zero_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨Λ₃.add_mem a1 b1, Λ₂.add_mem a2 b2, ?_⟩
    have h := Λ₁.add_mem a3 b3
    simp only [Prod.fst_add, Prod.snd_add]
    convert h using 1; abel
  neg_mem' := by
    rintro a ⟨a1, a2, a3⟩
    refine ⟨Λ₃.neg_mem a1, Λ₂.neg_mem a2, ?_⟩
    have h := Λ₁.neg_mem a3
    simp only [Prod.fst_neg, Prod.snd_neg]
    convert h using 1; abel
def triv (Λ₁ Λ₂ Λ₃ : AddSubgroup V) : AddSubgroup (V × V) where
  carrier := {p | p.1 ∈ Λ₂ ⊓ Λ₃ ∧ p.1 + p.2 ∈ Λ₁ ⊓ Λ₂}
  zero_mem' := ⟨(Λ₂ ⊓ Λ₃).zero_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨a1, a3⟩ ⟨b1, b3⟩
    refine ⟨(Λ₂ ⊓ Λ₃).add_mem a1 b1, ?_⟩
    have h := (Λ₁ ⊓ Λ₂).add_mem a3 b3
    simp only [Prod.fst_add, Prod.snd_add]
    convert h using 1; abel
  neg_mem' := by
    rintro a ⟨a1, a3⟩
    refine ⟨(Λ₂ ⊓ Λ₃).neg_mem a1, ?_⟩
    have h := (Λ₁ ⊓ Λ₂).neg_mem a3
    simp only [Prod.fst_neg, Prod.snd_neg]
    convert h using 1; abel
abbrev Quo (Λ₁ Λ₂ Λ₃ : AddSubgroup V) : Type :=
  pairs Λ₁ Λ₂ Λ₃ ⧸ (triv Λ₁ Λ₂ Λ₃).addSubgroupOf (pairs Λ₁ Λ₂ Λ₃)
def phi (H : Sesq V) (α : V → ℂ) (Λ₁ Λ₂ Λ₃ : AddSubgroup V) (c : Quo Λ₁ Λ₂ Λ₃) : ℂ :=
  psiT H α (Quotient.out c : pairs Λ₁ Λ₂ Λ₃).1.1 (Quotient.out c : pairs Λ₁ Λ₂ Λ₃).1.2
def idx (Λ₁ : AddSubgroup V) (S₂ S₃ : Finset V) : Finset (V × V) := by
  classical exact (S₃ ×ˢ S₂).filter fun p => p.1 + p.2 ∈ Λ₁
end Tri
open Tri
end Formalism.L2.Th1.H


