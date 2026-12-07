-- Prove2me | solution 1 for GlobalTheory.SiegelWeilMiddle.Model.integrable_of_weil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:22:05.433527+00:00
-- url     : https://prove2.me/submissions/66036c50-faa3-4198-b449-c7eaa3084890

import Mathlib
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
import Definitions.hex_20.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfIsotropicSignature
import Definitions.hex_cc.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumOfSplittingCharacters
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLattice
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledCartanInvolutionCommuteMaximalCompact
import Definitions.hex_d0.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdelicMajorantFrameForCartanInvolutions
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_ef.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_BoundedCommutantVacua
import Definitions.hex_09.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AllHypothesesInhabited_2cb8bcb89ae81f05
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_47.hex_1a.Thm_GlobalTheory_Published_one_le_of_range
import Theorems.hex_68.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_descend
import Theorems.hex_37.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_descend


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero GlobalTheory.ThetaMean GlobalTheory.SiegelFormula.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SiegelWeilMiddle GlobalTheory.SiegelWeilMiddle.Model
variable {D : D7}
namespace GlobalTheory.SiegelWeilMiddle.Model
theorem _root_.solution (H : GlobalTheory.Published.WeilSiegelFormulaUnitary) {ψ : AddChar (AF D.host.F) ℂ} {A B : HSp D}
    (h1 : A.rank < B.rank) (h2 : B.rank ≤ 2 * A.rank) (h3 : A.rank + Formalism.MainNotions.SchurIrreducible.wittIdx B < B.rank) {χ ω f}
    (hω : IsWeilDatumO ψ (dblSp A) B 1 χ ω) (hf : IsThetaFunO ψ (dblSp A) B f) (ν : Measure (GA D B)) [ν.IsHaarMeasure]
    (g : GA D (dblSp A)) : Integrable (AutomorphicL2Unitary.descend (GQ B) fun h => thetaKO ω g h f) (autMeasure B ν) :=
  ((H D A B ν inferInstance (GlobalTheory.Published.one_le_of_range h1 h2) (.inr h3)).2 ψ χ ω hω f hf).1 g
end GlobalTheory.SiegelWeilMiddle.Model
