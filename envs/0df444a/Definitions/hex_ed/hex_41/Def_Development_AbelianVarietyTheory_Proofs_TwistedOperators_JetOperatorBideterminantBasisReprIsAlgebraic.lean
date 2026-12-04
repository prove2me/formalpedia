-- Prove2me | Definitions.hex_ed.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetOperatorBideterminantBasisReprIsAlgebraic
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetOperatorBideterminantBasisReprIsAlgebraic
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:17:59.198753+00:00
-- url     : https://prove2.me/theorems/ed41d7a0-16a4-53a5-9fe6-1fc2f8a042ad
-- title:
--   Jet Operator Bideterminant Basis Repr Is Algebraic
-- statement:
--   Definitions and structural lemmas for Jet Operator Bideterminant Basis Repr Is Algebraic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JetOperatorBideterminantBasisReprIsAlgebraic.lean

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Ker MvPolynomial
noncomputable section
namespace GlobalTheory.JetAlg
open Formalism.L2.DIV Formalism.BasicNotions
abbrev algPol (σ : Type) : Subring (MvPolynomial σ ℂ) :=
  (MvPolynomial.map (algebraMap (algebraicClosure ℚ ℂ) ℂ)).range
variable {ι : Type} [Fintype ι] {a b : ℕ}
end GlobalTheory.JetAlg


