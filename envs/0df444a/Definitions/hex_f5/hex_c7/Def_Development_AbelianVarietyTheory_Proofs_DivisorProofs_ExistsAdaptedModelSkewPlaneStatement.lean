-- Prove2me | Definitions.hex_f5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedModelSkewPlaneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedModelSkewPlaneStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:24:47.505214+00:00
-- url     : https://prove2.me/theorems/f5c71d99-3741-5973-854f-b04753a4da0d
-- title:
--   Exists Adapted Model Skew Plane Statement
-- statement:
--   Definitions and structural lemmas for Exists Adapted Model Skew Plane Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdaptedModelSkewPlaneStatement.lean

import Mathlib
import Definitions.hex_8f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedModelSkewPlane
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK


