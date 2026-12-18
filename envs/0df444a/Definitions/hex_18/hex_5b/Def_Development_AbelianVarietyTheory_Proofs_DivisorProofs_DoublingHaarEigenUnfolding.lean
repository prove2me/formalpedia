-- Prove2me | Definitions.hex_18.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingHaarEigenUnfolding
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingHaarEigenUnfolding
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T11:42:34.15683+00:00
-- url     : https://prove2.me/theorems/185b31f7-b567-5753-91f1-1dc6c5ac41b1
-- title:
--   Doubling Haar Eigen Unfolding
-- statement:
--   Definitions and structural lemmas for Doubling Haar Eigen Unfolding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingHaarEigenUnfolding.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_c6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingLeviTranslationIdentity
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationStabiliserMeasureStatement
import Definitions.hex_56.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationStabiliserIntegralStatement
import Definitions.hex_c8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerEvalConfigFirstStatement
import Definitions.hex_77.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzEqOfIntegralsEqStatement
import Definitions.hex_c4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPreservesInnerProductStatement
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
noncomputable section
namespace GlobalTheory.ConeComm
end GlobalTheory.ConeComm


