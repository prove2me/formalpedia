-- Prove2me | Definitions.hex_14.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusSeriesOntoAndIndependentZeros
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusSeriesOntoAndIndependentZeros
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T04:43:20.738524+00:00
-- url     : https://prove2.me/theorems/147af967-e3c1-5b97-9d98-aeb255cbd3c9
-- title:
--   Untilt Frobenius Series Onto And Independent Zeros
-- statement:
--   Definitions and structural lemmas for Untilt Frobenius Series Onto And Independent Zeros, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UntiltFrobeniusSeriesOntoAndIndependentZeros.lean

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_11.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltAddEstimateLeStatement
import Definitions.hex_d1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIndependentModPrimeOfPowLeCardStatement
import Definitions.hex_56.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeparatedRootsAdditivePolyStatement
import Definitions.hex_bc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OntoOCAdditivePolyStatement
import Definitions.hex_49.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesEqPolynomialModPrimeStatement
import Definitions.hex_83.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltToComplexPAdicBasicLawsStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per


