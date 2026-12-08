-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LWMaj.sobK_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:01:37.34102+00:00
-- url     : https://prove2.me/submissions/7cafaed1-e6f7-420c-b9d3-83c07503b7cf

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_24.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergSupSobolevSeminormThetaLaws
import Definitions.hex_5d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCommonLevelSobolevBoundWeilCompact
import Definitions.hex_f0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumThetaJointlyContinuous
import Definitions.hex_91.hex_bc.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LWMajC
import Theorems.hex_06.hex_ac.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_supK_add
import Theorems.hex_47.hex_c7.Thm_GlobalTheory_Size_dRho_add
import Theorems.hex_e1.hex_e1.Thm_GlobalTheory_Size_theta_word
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_Size_wordSum_le_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LWMaj
open GlobalTheory.Size GlobalTheory.OrientedHeis GlobalTheory.ThetaDens.WeilCompact
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
  {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
variable (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (K : Set (GA D S × GA D T))
include hψ hθ
namespace PositivityTheory.Rg.Rsw.L.LWMaj
theorem _root_.solution {f f' : WO S T → ℂ} (h : IsThetaFunO ψ S T f) (h' : IsThetaFunO ψ S T f') (d : ℕ) :
    wordSum (heisDer ψ θ) (supK om K) d (f + f') ≤
      wordSum (heisDer ψ θ) (supK om K) d f + wordSum (heisDer ψ θ) (supK om K) d f' := by
  refine wordSum_le_add fun l => le_of_eq_of_le (congrArg _ ?_) (supK_add om K _ _)
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [wordAct_cons, ih]
    exact dRho_add hψ hθ a.1 _ (theta_word hψ hθ l h) (theta_word hψ hθ l h')
end PositivityTheory.Rg.Rsw.L.LWMaj
