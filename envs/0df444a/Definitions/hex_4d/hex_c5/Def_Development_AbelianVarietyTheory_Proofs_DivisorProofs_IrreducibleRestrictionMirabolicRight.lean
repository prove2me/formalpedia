-- Prove2me | Definitions.hex_4d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicRight
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicRight
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T05:33:34.06015+00:00
-- url     : https://prove2.me/theorems/4dc5cb5b-ad16-5522-9548-1e034cffbb13
-- title:
--   Irreducible Restriction Mirabolic Right
-- statement:
--   Definitions and structural lemmas for Irreducible Restriction Mirabolic Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolicRight.lean

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
namespace GlobalTheory.RightEnd
open Polynomial
section Abstract
variable {G V Y : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
end Abstract
section Blocks
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {β n : Type} [Fintype β] [LinearOrder β] [Fintype n] [DecidableEq n]
  {X X' : β → Type} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
  [∀ j, Fintype (X' j)] [∀ j, DecidableEq (X' j)]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def sigmaSingle {β : Type} [DecidableEq β] {X : β → Type} (a₀ : β) (h0 : ∀ j, j ≠ a₀ → IsEmpty (X j)) :
    (Σ j, X j) ≃ X a₀ :=
  (Equiv.ofBijective (Sigma.mk a₀) ⟨sigma_mk_injective, by
    rintro ⟨a, i⟩
    by_cases ha : a = a₀
    · subst ha; exact ⟨i, rfl⟩
    · exact (h0 a ha).elim i⟩).symm
def scalars (X : β → Type) [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)] (s : β → kˣ) : Levi k X :=
  fun j => GeneralLinearGroup.scalar (X j) (s j)
end Blocks
section Cells
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {M : Bool → Type} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
  {c : Bool → Bool → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]
  {W : Type} [AddCommGroup W] [Module ℂ W]
def lineRep (τ : Representation ℂ (GL (M false) k) W) (ψ : GL (M true) k →* ℂˣ) :
    Representation ℂ (Levi k M) W :=
  twist (τ.comp (Pi.evalMonoidHom (fun j => GL (M j) k) false))
    (ψ.comp (Pi.evalMonoidHom (fun j => GL (M j) k) true))
end Cells
section Main
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Main
end GlobalTheory.RightEnd


