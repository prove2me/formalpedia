-- Prove2me | Definitions.hex_35.hex_e4.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitTripleEquations_MuOneOfSplit
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitTripleEquations_MuOneOfSplit
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T10:46:29.519076+00:00
-- url     : https://prove2.me/theorems/35e427dd-ce07-4a91-aebb-7ec3b3559a94
-- title:
--   Mu One Of Split
-- statement:
--   Definitions and structural lemmas for Mu One Of Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SplitTripleEquations/MuOneOfSplit.lean

import Mathlib
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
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
open Classical
namespace Formalism.L2.PairingIndexBounds.Eq.Sq
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
structure SplitTri (H : Sesq V) (α : V → ℂ) (Λ₁ Λ₂ Λ₃ A A' : AddSubgroup V) : Prop where
  meet : ∀ x, x ∈ A → x ∈ A' → x ∈ Λ₁ ∧ x ∈ Λ₂ ∧ x ∈ Λ₃
  dec₁ : ∀ x ∈ Λ₁, ∃ a ∈ A, ∃ b ∈ A', a ∈ Λ₁ ∧ b ∈ Λ₁ ∧ x = a + b
  dec₂ : ∀ x ∈ Λ₂, ∃ a ∈ A, ∃ b ∈ A', a ∈ Λ₂ ∧ b ∈ Λ₂ ∧ x = a + b
  dec₃ : ∀ x ∈ Λ₃, ∃ a ∈ A, ∃ b ∈ A', a ∈ Λ₃ ∧ b ∈ Λ₃ ∧ x = a + b
  isoA : ∀ z y, z ∈ A → y ∈ A → z ∈ Λ₃ → y ∈ Λ₂ → z + y ∈ Λ₁ → psiT H α z y = 1
  isoA' : ∀ z y, z ∈ A' → y ∈ A' → z ∈ Λ₃ → y ∈ Λ₂ → z + y ∈ Λ₁ → psiT H α z y = 1
def gGrp (Λ₁ Λ₂ Λ₃ A' : AddSubgroup V) : AddSubgroup V where
  carrier := {p | p ∈ Λ₃ ∧ p ∈ A' ∧ ∃ r, r ∈ Λ₂ ∧ r ∈ A' ∧ p + r ∈ Λ₁}
  zero_mem' := ⟨Λ₃.zero_mem, A'.zero_mem, 0, Λ₂.zero_mem, A'.zero_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨ha3, haA, r, hr2, hrA, har⟩ ⟨hb3, hbA, s, hs2, hsA, hbs⟩
    refine ⟨Λ₃.add_mem ha3 hb3, A'.add_mem haA hbA, r + s, Λ₂.add_mem hr2 hs2, A'.add_mem hrA hsA, ?_⟩
    have e : a + b + (r + s) = (a + r) + (b + s) := by abel
    rw [e]; exact Λ₁.add_mem har hbs
  neg_mem' := by
    rintro a ⟨ha3, haA, r, hr2, hrA, har⟩
    refine ⟨Λ₃.neg_mem ha3, A'.neg_mem haA, -r, Λ₂.neg_mem hr2, A'.neg_mem hrA, ?_⟩
    have e : -a + -r = -(a + r) := by abel
    rw [e]; exact Λ₁.neg_mem har
end Formalism.L2.PairingIndexBounds.Eq.Sq


