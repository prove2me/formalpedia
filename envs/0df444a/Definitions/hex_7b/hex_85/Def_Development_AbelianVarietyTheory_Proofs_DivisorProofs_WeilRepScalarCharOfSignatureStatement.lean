-- Prove2me | Definitions.hex_7b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepScalarCharOfSignatureStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepScalarCharOfSignatureStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:57:17.655001+00:00
-- url     : https://prove2.me/theorems/7b85ec35-adc3-50d2-9f81-4d541a988e80
-- title:
--   Weil Rep Scalar Char Of Signature Statement
-- statement:
--   Definitions and structural lemmas for Weil Rep Scalar Char Of Signature Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepScalarCharOfSignatureStatement.lean

import Mathlib
import Definitions.hex_aa.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepScalarCharOfSignature
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical


