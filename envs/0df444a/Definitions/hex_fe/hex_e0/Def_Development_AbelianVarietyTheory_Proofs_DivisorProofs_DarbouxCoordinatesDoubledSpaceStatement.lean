-- Prove2me | Definitions.hex_fe.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesDoubledSpaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesDoubledSpaceStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:00:32.00742+00:00
-- url     : https://prove2.me/theorems/fee00ca2-3dea-54e2-be82-f68f0b92cfa8
-- title:
--   Darboux Coordinates Doubled Space Statement
-- statement:
--   Definitions and structural lemmas for Darboux Coordinates Doubled Space Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxCoordinatesDoubledSpaceStatement.lean

import Mathlib
import Definitions.hex_ab.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesDoubledSpace
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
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


