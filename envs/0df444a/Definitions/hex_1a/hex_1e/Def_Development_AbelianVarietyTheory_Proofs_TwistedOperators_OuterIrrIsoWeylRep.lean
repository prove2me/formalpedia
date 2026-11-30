-- Prove2me | Definitions.hex_1a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterIrrIsoWeylRep
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterIrrIsoWeylRep
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:13:53.740499+00:00
-- url     : https://prove2.me/theorems/1a1e529d-ba8a-439c-9588-1a9cdc9c7dab
-- title:
--   Outer Irr Iso Weyl Rep
-- statement:
--   Definitions and structural lemmas for Outer Irr Iso Weyl Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OuterIrrIsoWeylRep.lean

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_e3.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPiTensorMvPolynomialProdEquivStatement
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Matrix GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
namespace GlobalTheory.OneFunctional.WeylTensor
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem domWeight_natW_antitone {n : ℕ} (μ : DomWeight n) : Antitone μ.natW := by
  intro i k hik
  have := μ.anti hik
  exact Int.toNat_le_toNat (by linarith)
theorem extremal_mem_nablaSq (n : ℕ) (μ : DomWeight n) : extremal ℂ n μ ∈ nablaSq ℂ n μ :=
  Formalism.GradedWeylDivisibility.hwMem ℂ n n le_rfl μ.natW (domWeight_natW_antitone μ)
end GlobalTheory.OneFunctional.WeylTensor


