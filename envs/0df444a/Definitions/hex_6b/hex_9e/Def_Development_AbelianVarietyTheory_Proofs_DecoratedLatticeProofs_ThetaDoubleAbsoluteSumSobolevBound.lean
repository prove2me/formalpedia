-- Prove2me | Definitions.hex_6b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaDoubleAbsoluteSumSobolevBound
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaDoubleAbsoluteSumSobolevBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T03:24:27.572026+00:00
-- url     : https://prove2.me/theorems/6b9eb174-2859-5756-b288-12b5e5367215
-- title:
--   Theta Double Absolute Sum Sobolev Bound
-- statement:
--   Definitions and structural lemmas for Theta Double Absolute Sum Sobolev Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaDoubleAbsoluteSumSobolevBound.lean

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_d8.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinateDecayRealEntriesStatement
import Definitions.hex_48.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TsumAdelicMatrixSchwartzMajorantRationalNeTopStatement
import Definitions.hex_0b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorThetaFunctionalMixedSourceModeStatement
import Definitions.hex_85.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergThetaMixedModelTargetOfMixedModelStatement
import Definitions.hex_c9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinatesOfThetaFunctionAreThetaFunctionsStatement
import Definitions.hex_64.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BoundedFunctionalThetaEstimateStatement
import Definitions.hex_2e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharacterAnnihilatorCompactBoxStatement
import Definitions.hex_f2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleSumWeightedBoundStatement
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_26.hex_4c.Thm_GlobalTheory_TowerForm_adj_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_add
attribute [local simp] GlobalTheory.MixModel.adj_zero


set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open scoped ComplexOrder ENNReal NNReal ContDiff
noncomputable section
namespace GlobalTheory.Unf.DoubleSum
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
section Source
variable {S S₀ T : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (v : VolM D T.rank ρ)
variable (T) in

def dualPt (ρ : ℕ) : Mx D ρ T.rank →+ Mx D T.rank ρ where
  toFun b := adj (incA D D.host.xi0⁻¹ • (b ⬝ giA T))
  map_zero' := by rw [Matrix.zero_mul, smul_zero, adj_zero]
  map_add' _ _ := by rw [Matrix.add_mul, smul_add, adj_add]
end Source
section Target
variable {S T T₀ : HSp D} {σ : ℕ} (d : HypDec T T₀ σ) (v : VolM D σ S.rank)
end Target
section Double
variable {S S₀ T T₀ : HSp D} {ρ σ : ℕ} (d : HypDec S S₀ ρ) (d' : HypDec T T₀ σ) (v : VolM D T.rank ρ)
  (v' : VolM D σ S₀.rank)
variable (ψ) in

def val (x : Mx D T.rank ρ) (y : Mx D S₀.rank σ) (f : WO S T → ℂ) : ℂ :=
  d'.mixT S₀ ψ v'.μ v'.𝓕 (d.mixS T ψ v.μ v.𝓕 f x) y 0
end Double
end GlobalTheory.Unf.DoubleSum
end


