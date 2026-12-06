-- Prove2me | Definitions.hex_d7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianNormAdaptedPosStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianNormAdaptedPosStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T23:43:08.072974+00:00
-- url     : https://prove2.me/theorems/d7bd77a2-886e-5fbc-9dac-dd4ceb267300
-- title:
--   Skew Hermitian Norm Adapted Pos Statement
-- statement:
--   Definitions and structural lemmas for Skew Hermitian Norm Adapted Pos Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianNormAdaptedPosStatement.lean

import Mathlib
import Definitions.hex_1f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianNormAdaptedPos
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLeviLeviElt
import Definitions.hex_e5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesInf
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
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
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThKCtFin GlobalTheory.TorFin


