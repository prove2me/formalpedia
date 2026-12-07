-- Prove2me | Definitions.hex_66.hex_e7.Def_Development_AutomorphicArithmetic_CyclotomicBounds_NormSums_AbsConvPair
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_NormSums_AbsConvPair
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:24:43.092224+00:00
-- url     : https://prove2.me/theorems/66e72f5b-3a23-5dcf-94ed-a9a6308bad0e
-- title:
--   Abs Conv Pair
-- statement:
--   Definitions and structural lemmas for Abs Conv Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/NormSums/AbsConvPair.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_86.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicHeightBlockDiagonalEmbeddingLeMul
import Definitions.hex_f3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTopSmul
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalEmbeddingPreservesRationalPoints
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_2a.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactStabDbl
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
open GlobalTheory.Doubling
noncomputable section
namespace UpperTheory.KDiv
end UpperTheory.KDiv
end


