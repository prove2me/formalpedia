-- Prove2me | Definitions.hex_51.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityLaurentShiftEqSumSen
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityLaurentShiftEqSumSen
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:12.829536+00:00
-- url     : https://prove2.me/theorems/5177f3c0-241b-4a85-9ca7-bdcacdd56961
-- title:
--   Gen Eigen Multiplicity Laurent Shift Eq Sum Sen
-- statement:
--   Definitions and structural lemmas for Gen Eigen Multiplicity Laurent Shift Eq Sum Sen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GenEigenMultiplicityLaurentShiftEqSumSen.lean

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Definitions.hex_14.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityQuotientAdditiveChainStatement
import Definitions.hex_56.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultiplicityShiftLatticeVariablePowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PhiGam.Range
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
end GlobalTheory.PhiGam.Range


