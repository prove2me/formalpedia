-- Prove2me | Definitions.hex_7d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleModuleInfId
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleModuleInfId
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T16:20:09.320926+00:00
-- url     : https://prove2.me/theorems/7ddd2e9c-83da-5e74-bbe6-573f2037565e
-- title:
--   Idele Module Inf Id
-- statement:
--   Definitions and structural lemmas for Idele Module Inf Id, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleModuleInfId.lean

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Polynomial GroundTheory.Automorphic UpperTheory.V
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin)
open UpperTheory.V.TR (Rinf Lie chart infGL pInf toL rmul invSet CuspSub)
open scoped ContDiff
open GlobalTheory.HenQ
namespace GlobalTheory.HenQ.DetSplit
variable {K : Type} [Field K] [NumberField K] [IsTotallyReal K] {n : ℕ}
end GlobalTheory.HenQ.DetSplit


