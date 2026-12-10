-- Prove2me | Definitions.hex_87.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_FinPart
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_FinPart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T16:17:45.951715+00:00
-- url     : https://prove2.me/theorems/87ba0ec1-83a9-54d2-aed2-0ccd3c9daea8
-- title:
--   Fin Part
-- statement:
--   Definitions and structural lemmas for Fin Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/FinPart.lean

import Mathlib
import Definitions.hex_09.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterInvariantAdelicFormEqMulEvalZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
namespace PositivityTheory.SiegelWeilFormula.Ald.PCI
def FinPart : Prop := ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ →
  ∀ (κ' κ'' : Type) [Fintype κ'] [Fintype κ''] (a : ((κ' ⊕ κ'' → Af F) → ℂ) →ₗ[ℂ] ℂ),
    (∀ (y : κ'' → Af F), ∀ g ∈ SB (κ' ⊕ κ'' → Af F),
      a (fun x => ψ (pairA F 0 ((x ∘ Sum.inr) ⬝ᵥ y)) * g x) = a g) →
    ∀ g ∈ SB (κ' ⊕ κ'' → Af F), (∀ x' : κ' → Af F, g (Sum.elim x' 0) = 0) → a g = 0
end PositivityTheory.SiegelWeilFormula.Ald.PCI
end


