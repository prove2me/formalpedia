-- Prove2me | Definitions.hex_7c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaLiftRestriction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaLiftRestriction
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:10:26.304826+00:00
-- url     : https://prove2.me/theorems/7cca7d9b-92a3-54bb-8579-260547c8935d
-- title:
--   Anisotropic Theta Lift Restriction
-- statement:
--   Definitions and structural lemmas for Anisotropic Theta Lift Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicThetaLiftRestriction.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicGoodModelDescent
import Definitions.hex_1d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchimedeanMatricesTriple
import Definitions.hex_4f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOneParameterInUnitaryArchimedeanMaxCompact
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionVanishingStatement
import Definitions.hex_53.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPlaceActionInjectiveStatement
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
noncomputable section
namespace GlobalTheory.NoFixedFock
open Formalism.BasicNotions.TH GlobalTheory.RealLift
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.NoFixedFock
namespace GlobalTheory.NoFixedFock
open Formalism.BasicNotions.TH GlobalTheory.RealLift
end GlobalTheory.NoFixedFock


