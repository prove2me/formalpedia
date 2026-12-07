-- Prove2me | Definitions.hex_c6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBCompactSupportStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBCompactSupportStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:29:47.357794+00:00
-- url     : https://prove2.me/theorems/c6b1aa52-79a7-5751-9721-95fd01068b30
-- title:
--   Configuration BCompact Support Statement
-- statement:
--   Definitions and structural lemmas for Configuration BCompact Support Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigurationBCompactSupportStatement.lean

import Mathlib
import Definitions.hex_58.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBCompactSupport
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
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
open GlobalTheory.ConeSmallUnf


