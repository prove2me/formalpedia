-- Prove2me | Definitions.hex_83.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanMaximalCompactIsCompactStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanMaximalCompactIsCompactStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:59:03.074613+00:00
-- url     : https://prove2.me/theorems/83afd2ff-0943-5afd-88c7-90c0fa6e6411
-- title:
--   Archimedean Maximal Compact Is Compact Statement
-- statement:
--   Definitions and structural lemmas for Archimedean Maximal Compact Is Compact Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanMaximalCompactIsCompactStatement.lean

import Mathlib
import Definitions.hex_df.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanMaximalCompactIsCompact
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_e6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BridgeSIsBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open Matrix
open scoped TensorProduct


