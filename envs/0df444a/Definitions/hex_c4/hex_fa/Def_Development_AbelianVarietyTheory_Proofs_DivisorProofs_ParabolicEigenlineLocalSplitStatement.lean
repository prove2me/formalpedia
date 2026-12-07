-- Prove2me | Definitions.hex_c4.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicEigenlineLocalSplitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicEigenlineLocalSplitStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:50:24.52748+00:00
-- url     : https://prove2.me/theorems/c4fa5ca5-2ebf-5c24-978d-ad18e0c86a38
-- title:
--   Parabolic Eigenline Local Split Statement
-- statement:
--   Definitions and structural lemmas for Parabolic Eigenline Local Split Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicEigenlineLocalSplitStatement.lean

import Mathlib
import Definitions.hex_ca.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicEigenlineLocalSplit
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)


