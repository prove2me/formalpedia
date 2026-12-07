-- Prove2me | Definitions.hex_8c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalUnitaryActionPreserves
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalUnitaryActionPreserves
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:06:22.792485+00:00
-- url     : https://prove2.me/theorems/8cb7acf5-8b0e-5391-9c75-e448da5d6504
-- title:
--   Triple Local Unitary Action Preserves
-- statement:
--   Definitions and structural lemmas for Triple Local Unitary Action Preserves, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleLocalUnitaryActionPreserves.lean

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralPointsIndicatorIsVacuum
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodinger
import Definitions.hex_81.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2Statement
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun MeasureTheory Topology
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.LocalUnitaryL2
open Filter
open scoped ENNReal NNReal
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
local instance mA : MeasurableSpace (κ → AF F) := borel _
local instance bA : BorelSpace (κ → AF F) := ⟨rfl⟩
local instance mV (v : Pl F) : MeasurableSpace (κ → Fv F v) := borel _
local instance bV (v : Pl F) : BorelSpace (κ → Fv F v) := ⟨rfl⟩
def prj (v : Pl F) (x : κ → AF F) : κ → Fv F v := fun i => evFin F v (x i)
def lift (v : Pl F) (y : κ → Fv F v) : κ → AF F := fun i => GlobalTheory.EmbChart.atPlace v (y i)
def box (v : Pl F) (y₀ : κ → Fv F v) : Set (κ → Fv F v) := {y | ∀ k, y k - y₀ k ∈ v.adicCompletionIntegers F}
end GlobalTheory.LocalUnitaryL2
namespace GlobalTheory.LocalUnitaryL2
open Filter
open scoped ENNReal NNReal
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
local instance mA' : MeasurableSpace (κ → AF F) := borel _
local instance bA' : BorelSpace (κ → AF F) := ⟨rfl⟩
local instance mV' (v : Pl F) : MeasurableSpace (κ → Fv F v) := borel _
local instance bV' (v : Pl F) : BorelSpace (κ → Fv F v) := ⟨rfl⟩
section Meas
variable (v : Pl F) (r : (κ → AF F) → ℂ)
  (hr : ∀ x z, At (evFin F v) z → r (x + z) = r x)
  (hS : ∀ ψ ∈ SB (κ → Fv F v), tens (evFin F v) ψ r ∈ schA F κ)
def nu (μA : Measure (κ → AF F)) : Measure (κ → Fv F v) :=
  (μA.withDensity fun x => ‖r x‖ₑ ^ 2).map (prj v)
end Meas
end GlobalTheory.LocalUnitaryL2
namespace GlobalTheory.LocalUnitaryL2
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
end GlobalTheory.LocalUnitaryL2


