-- Prove2me | Definitions.hex_9e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedShiftFixedRatioConstDomain
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedShiftFixedRatioConstDomain
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:00:20.809206+00:00
-- url     : https://prove2.me/theorems/9e3fa9be-95b6-5fa2-bf2c-e08a00df8189
-- title:
--   Twisted Shift Fixed Ratio Const Domain
-- statement:
--   Definitions and structural lemmas for Twisted Shift Fixed Ratio Const Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedShiftFixedRatioConstDomain.lean

import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
namespace GlobalTheory.InvRatFun
variable {F : Type} [Field F]
noncomputable def shift (s : F ≃+* F) (t : F) : F[X] →+* F[X] :=
  (Polynomial.compRingHom (X + C t)).comp (Polynomial.mapRingHom (s : F →+* F))
variable [CharZero F]
end GlobalTheory.InvRatFun
namespace GlobalTheory.InvRatFun
variable {F : Type} [Field F] [CharZero F]
end GlobalTheory.InvRatFun
namespace GlobalTheory.InvRatFun
end GlobalTheory.InvRatFun


