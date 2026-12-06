-- Prove2me | Definitions.hex_a6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseDifferentLocalUnitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseDifferentLocalUnitStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:00:33.274485+00:00
-- url     : https://prove2.me/theorems/a6f4f4f6-607f-5ac4-afa2-f1132050cdf0
-- title:
--   Exists Inverse Different Local Unit Statement
-- statement:
--   Definitions and structural lemmas for Exists Inverse Different Local Unit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInverseDifferentLocalUnitStatement.lean

import Mathlib
import Definitions.hex_9d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseDifferentLocalUnit
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer


