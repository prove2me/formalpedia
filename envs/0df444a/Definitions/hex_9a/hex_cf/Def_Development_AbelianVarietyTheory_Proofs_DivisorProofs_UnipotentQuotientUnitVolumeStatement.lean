-- Prove2me | Definitions.hex_9a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentQuotientUnitVolumeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentQuotientUnitVolumeStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:26:39.493742+00:00
-- url     : https://prove2.me/theorems/9acf0338-e968-5bee-9be3-bec47c19cd20
-- title:
--   Unipotent Quotient Unit Volume Statement
-- statement:
--   Definitions and structural lemmas for Unipotent Quotient Unit Volume Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentQuotientUnitVolumeStatement.lean

import Mathlib
import Definitions.hex_ad.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentQuotientUnitVolume
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)


