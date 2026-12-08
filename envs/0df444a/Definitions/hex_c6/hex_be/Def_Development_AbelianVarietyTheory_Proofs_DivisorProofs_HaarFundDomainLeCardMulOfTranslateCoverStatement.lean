-- Prove2me | Definitions.hex_c6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarFundDomainLeCardMulOfTranslateCoverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarFundDomainLeCardMulOfTranslateCoverStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T05:53:11.778722+00:00
-- url     : https://prove2.me/theorems/c6beaa08-2a80-5458-8b70-1483ce309e17
-- title:
--   Haar Fund Domain Le Card Mul Of Translate Cover Statement
-- statement:
--   Definitions and structural lemmas for Haar Fund Domain Le Card Mul Of Translate Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarFundDomainLeCardMulOfTranslateCoverStatement.lean

import Mathlib
import Definitions.hex_d2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarFundDomainLeCardMulOfTranslateCover
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)


