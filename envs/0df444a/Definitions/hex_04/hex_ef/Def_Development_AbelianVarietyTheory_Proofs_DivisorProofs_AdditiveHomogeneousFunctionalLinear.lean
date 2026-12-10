-- Prove2me | Definitions.hex_04.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveHomogeneousFunctionalLinear
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveHomogeneousFunctionalLinear
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T10:31:21.7201+00:00
-- url     : https://prove2.me/theorems/04ef217b-b147-543f-ac37-01db88bbdf90
-- title:
--   Additive Homogeneous Functional Linear
-- statement:
--   Definitions and structural lemmas for Additive Homogeneous Functional Linear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveHomogeneousFunctionalLinear.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_63.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelCoordinatesRationalSurjectiveStatement
import Definitions.hex_33.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFunctionalSchwartzStatement
import Definitions.hex_c9.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFunctionalArchimedeanFactorAltBis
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
open scoped Classical
namespace GlobalTheory.ThetaUniq
end GlobalTheory.ThetaUniq


