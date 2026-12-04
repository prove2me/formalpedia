-- Prove2me | Definitions.hex_c9.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalisedMeasureEqProdBesselRootMeasures
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalisedMeasureEqProdBesselRootMeasures
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:57:49.102258+00:00
-- url     : https://prove2.me/theorems/c92aa144-8de4-59d4-8b73-282f667de53d
-- title:
--   Normalised Measure Eq Prod Bessel Root Measures
-- statement:
--   Definitions and structural lemmas for Normalised Measure Eq Prod Bessel Root Measures, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalisedMeasureEqProdBesselRootMeasures.lean

import Mathlib
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_50.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RootPatterns
import Definitions.hex_b3.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RootHaarLoc
import Definitions.hex_f5.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGPinLoc
import Definitions.hex_1d.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorAll
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Definitions.hex_c5.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilQuotientHaar_HaarMeasureUniqueness
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.LocWSOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Amp.PinRoot
open Formalism.QuantumDeterminants Formalism.L2.SG.RealObj
section Loc
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Loc
end GlobalTheory.Amp.PinRoot
noncomputable section
namespace GlobalTheory.Amp.PinRoot
open Formalism.QuantumDeterminants Formalism.L2.SG.RealObj
section Gen
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
end Gen
section Loc
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Loc
end GlobalTheory.Amp.PinRoot
noncomputable section
namespace GlobalTheory.Amp.PinRoot
open Formalism.QuantumDeterminants Formalism.L2.SG.RealObj
section Glob
variable {D : D7} (X : HidaSetting D)
def kst : ℝ≥0∞ := ENNReal.ofReal (D.host.ka / (X.B.g : ℝ) / Real.pi)
end Glob
end GlobalTheory.Amp.PinRoot
noncomputable section
namespace GlobalTheory.Amp.PinRoot
open Formalism.QuantumDeterminants Formalism.L2.SG.RealObj
section Base
variable {D : D7} (X : HidaSetting D)
end Base
end GlobalTheory.Amp.PinRoot
noncomputable section
namespace GlobalTheory.Amp.PinRoot
open Formalism.QuantumDeterminants Formalism.L2.SG.RealObj
section Main
variable {D : D7} (X : HidaSetting D)
variable {θ : ℝ} (C : Choice X θ) (τ : D.what₂.Tau)
end Main
end GlobalTheory.Amp.PinRoot


