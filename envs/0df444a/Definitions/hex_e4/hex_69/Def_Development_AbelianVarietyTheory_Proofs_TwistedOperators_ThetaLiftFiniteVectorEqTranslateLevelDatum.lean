-- Prove2me | Definitions.hex_e4.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftFiniteVectorEqTranslateLevelDatum
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftFiniteVectorEqTranslateLevelDatum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:55:33.594481+00:00
-- url     : https://prove2.me/theorems/e469198a-5894-5a5e-be46-431a09857d34
-- title:
--   Theta Lift Finite Vector Eq Translate Level Datum
-- statement:
--   Definitions and structural lemmas for Theta Lift Finite Vector Eq Translate Level Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaLiftFiniteVectorEqTranslateLevelDatum.lean

import Mathlib
import Definitions.hex_73.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThPDatumEq
import Definitions.hex_b6.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftLevelDatumSumOfTranslatesStatement
import Definitions.hex_dd.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceModelIndicatorThetaFockLatticeVacuumStatement
import Definitions.hex_84.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelFiniteVectorNeZeroStatement
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianThetaLevelGroupStabilizesSelfDualLatticStatement
import Definitions.hex_7d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeLatticeVacuumTransport
import Definitions.hex_63.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StronglyMeasurableIntegral
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_50.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeakWeilRepCarriesDerivativesVacuaFockVectors
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LiftLevel
end GlobalTheory.LiftLevel
end


