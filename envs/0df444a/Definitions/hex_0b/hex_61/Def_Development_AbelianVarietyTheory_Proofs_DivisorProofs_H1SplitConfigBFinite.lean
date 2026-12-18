-- Prove2me | Definitions.hex_0b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigBFinite
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigBFinite
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:07:18.310478+00:00
-- url     : https://prove2.me/theorems/0b61c99a-c88d-5ed9-af13-dff122adde56
-- title:
--   H1 Split Config BFinite
-- statement:
--   Definitions and structural lemmas for H1 Split Config BFinite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/H1SplitConfigBFinite.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_d5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaIntegrabilityStatement
import Definitions.hex_02.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLineLeviEigenvalueStatement
import Definitions.hex_b3.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaUnfoldingStatement
import Definitions.hex_2a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaNonvanishingStatement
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
noncomputable section
namespace GlobalTheory.IndLine
end GlobalTheory.IndLine


