-- Prove2me | Definitions.hex_a9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InductionInStagesTwoFactorsEquiv
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_InductionInStagesTwoFactorsEquiv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T06:12:08.685065+00:00
-- url     : https://prove2.me/theorems/a994b547-dfde-592b-a0bb-75e548079794
-- title:
--   Induction In Stages Two Factors Equiv
-- statement:
--   Definitions and structural lemmas for Induction In Stages Two Factors Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InductionInStagesTwoFactorsEquiv.lean

import Mathlib
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.SmGL.StagesTwo
open GlobalTheory.SmGL.MultiIrr
section Mid
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {a b n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  {β : Type} [Fintype β] [LinearOrder β] {m : β → Type} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def blocks (h : a ⊕ b ≃ n) : parab k (two h) →* GL a k × GL b k :=
  (leviTwo k a b).symm.toMonoidHom.comp (leviProj k (two h))
def mid (h : a ⊕ b ≃ n) (ψ : (Σ j, m j) ≃ b) : Subgroup (GL n k) :=
  ((parab k ψ).comap ((MonoidHom.snd _ _).comp (blocks k h))).map (parab k (two h)).subtype
theorem mid_le (h : a ⊕ b ≃ n) (ψ : (Σ j, m j) ≃ b) : mid k h ψ ≤ parab k (two h) :=
  Subgroup.map_subtype_le _
theorem coe_mem_mid (h : a ⊕ b ≃ n) (ψ : (Σ j, m j) ≃ b) (q : parab k (two h)) :
    (q : GL n k) ∈ mid k h ψ ↔ (blocks k h q).2 ∈ parab k ψ :=
  Subgroup.mem_map_iff_mem Subtype.val_injective
def midIncl (h : a ⊕ b ≃ n) (ψ : (Σ j, m j) ≃ b) : mid k h ψ →* parab k (two h) :=
  Subgroup.inclusion (mid_le k h ψ)
def midSnd (h : a ⊕ b ≃ n) (ψ : (Σ j, m j) ≃ b) : mid k h ψ →* parab k ψ :=
  ((MonoidHom.snd _ _).comp ((blocks k h).comp (midIncl k h ψ))).codRestrict (parab k ψ)
    fun q => (coe_mem_mid k h ψ (midIncl k h ψ q)).1 q.2
def midProj (h : a ⊕ b ≃ n) (ψ : (Σ j, m j) ≃ b) : mid k h ψ →* Levi k m × GL a k :=
  ((leviProj k ψ).comp (midSnd k h ψ)).prod ((MonoidHom.fst _ _).comp ((blocks k h).comp (midIncl k h ψ)))
def midChar (ψ : (Σ j, m j) ≃ b) : Levi k m × GL a k →* ℂˣ :=
  (deltaHalf k (Two a b)).comp ((leviTwo k a b).toMonoidHom.comp
      ((MonoidHom.snd _ _).prod ((leviEmb k ψ).comp (MonoidHom.fst _ _)))) *
    (deltaHalf k m).comp (MonoidHom.fst _ _)
def midRep (h : a ⊕ b ≃ n) (ψ : (Σ j, m j) ≃ b) (ρ : Representation ℂ (Levi k m) W)
    (π : Representation ℂ (GL a k) V) : Representation ℂ (mid k h ψ) (W ⊗[ℂ] V) :=
  twist ((extTensor ρ π).comp (midProj k h ψ)) ((midChar k ψ).comp (midProj k h ψ))
end Mid
end GlobalTheory.SmGL.StagesTwo
namespace GlobalTheory.SmGL.StagesTwo
open GlobalTheory.SmGL.MultiIrr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {a b n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  {β : Type} [Fintype β] [LinearOrder β] {m : β → Type} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
  {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
end GlobalTheory.SmGL.StagesTwo
namespace GlobalTheory.SmGL.StagesTwo
open GlobalTheory.SmGL.MultiIrr
section Lex
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {β₀ β₁ : Type} [Fintype β₀] [LinearOrder β₀] [Fintype β₁] [LinearOrder β₁]
  {m : β₀ ⊕ₗ β₁ → Type} [∀ c, Fintype (m c)] [∀ c, DecidableEq (m c)]
end Lex
end GlobalTheory.SmGL.StagesTwo
namespace GlobalTheory.SmGL.StagesTwo
open GlobalTheory.SmGL.MultiIrr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {β₀ β₁ : Type} [Fintype β₀] [LinearOrder β₀] [Fintype β₁] [LinearOrder β₁]
  {m : β₀ ⊕ₗ β₁ → Type} [∀ c, Fintype (m c)] [∀ c, DecidableEq (m c)]
  {a b n V W U : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
variable (E : (Σ c, m c) ≃ n) (h : a ⊕ b ≃ n) (ψ₀ : (Σ i, m (toLex (Sum.inl i))) ≃ a)
  (ψ₁ : (Σ j, m (toLex (Sum.inr j))) ≃ b)
end GlobalTheory.SmGL.StagesTwo
namespace GlobalTheory.SmGL.StagesTwo
open GlobalTheory.SmGL.MultiIrr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {β₀ β₁ : Type} [Fintype β₀] [LinearOrder β₀] [Fintype β₁] [LinearOrder β₁]
  {m : β₀ ⊕ₗ β₁ → Type} [∀ c, Fintype (m c)] [∀ c, DecidableEq (m c)]
  {a b n V W U : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
end GlobalTheory.SmGL.StagesTwo
namespace GlobalTheory.SmGL.StagesTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {β₀ β₁ : Type} [Fintype β₀] [LinearOrder β₀] [Fintype β₁] [LinearOrder β₁]
  {m : β₀ ⊕ₗ β₁ → Type} [∀ c, Fintype (m c)] [∀ c, DecidableEq (m c)]
  {a b n V W U : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
end GlobalTheory.SmGL.StagesTwo


