-- Prove2me | Definitions.hex_b4.hex_d1.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LetterLogIntegrality
-- name    : Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LetterLogIntegrality
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T08:01:13.709047+00:00
-- url     : https://prove2.me/theorems/b4d14494-d974-510e-9c29-42cd5ff10bcb
-- title:
--   Letter Log Integrality
-- statement:
--   Definitions and structural lemmas for Letter Log Integrality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_44.hex_64.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffEvenDerivativeEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
def eV (d : ℕ) : Bool × ZMod d ≃ ZMod d × Fin 2 where
  toFun u := (u.2, if u.1 then 1 else 0)
  invFun w := (decide (w.2 = 1), w.1)
  left_inv u := by rcases u with ⟨c, s⟩; cases c <;> rfl
  right_inv w := by rcases w with ⟨s, i⟩; fin_cases i <;> rfl
section Subst
variable {σ τ K : Type} [Field K]
end Subst
end Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality


