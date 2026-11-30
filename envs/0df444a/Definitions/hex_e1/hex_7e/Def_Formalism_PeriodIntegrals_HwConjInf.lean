-- Prove2me | Definitions.hex_e1.hex_7e.Def_Formalism_PeriodIntegrals_HwConjInf
-- name    : Formalism_PeriodIntegrals_HwConjInf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T17:09:09.614248+00:00
-- url     : https://prove2.me/theorems/e17ee2c7-9f33-499e-8be7-5f93198bbff1
-- title:
--   Hw Conj Inf
-- statement:
--   Definitions and structural lemmas for Hw Conj Inf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/HwConjInf.lean

import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
namespace PI.HwConjInf
open Formalism.L2.NG
def Stmt : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : AlgWt L n) (τ : L →+* ℂ) (lam lam' : Fin n → ℤ),
    a.HWAt τ lam → a.HWAt (ComplexEmbedding.conjugate τ) lam' → infOf lam' = (infOf lam).map Neg.neg
end PI.HwConjInf


