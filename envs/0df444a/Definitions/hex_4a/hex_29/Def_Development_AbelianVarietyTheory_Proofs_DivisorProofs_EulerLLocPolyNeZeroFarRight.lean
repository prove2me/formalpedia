-- Prove2me | Definitions.hex_4a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EulerLLocPolyNeZeroFarRight
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EulerLLocPolyNeZeroFarRight
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T16:20:33.524132+00:00
-- url     : https://prove2.me/theorems/4a29acde-1ad0-57ad-b854-f9b2a0a3f6ca
-- title:
--   Euler LLoc Poly Ne Zero Far Right
-- statement:
--   Definitions and structural lemmas for Euler LLoc Poly Ne Zero Far Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EulerLLocPolyNeZeroFarRight.lean

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableAbsNormRpowHeightOneSpectrum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Polynomial GroundTheory.Automorphic UpperTheory.V
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin)
open UpperTheory.V.TR (Rinf Lie chart infGL pInf toL rmul invSet CuspSub)
open scoped ContDiff
open GlobalTheory.HenQ
namespace GlobalTheory.HenQ
end GlobalTheory.HenQ


