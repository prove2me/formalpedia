-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.DerOneCH.comp_oneP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T17:39:44.807535+00:00
-- url     : https://prove2.me/submissions/e265e3f0-0e65-46c1-9838-ee49a22be9a1

import Definitions.hex_2c.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DerOneSt
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_80.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatDoubledPairSchrodingerFunction
import Definitions.hex_f5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsAtTauChart
import Definitions.hex_dc.hex_c5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DerOneC
import Theorems.hex_ad.hex_e3.Thm_GlobalTheory_AutFunCompare_isAtTau_iff
import Theorems.hex_dd.hex_cc.Thm_GlobalTheory_Mem_Lift_isAtTau_oneP
import Theorems.hex_d9.hex_74.Thm_GlobalTheory_RegSch_ChartDer_isAtTau_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DerOneCH
open PositivityTheory.Rg.Sw.Glob.DerOneH
variable {D : D7} {n : ℕ} {V : HSp D} {θ : InfFam D} {τ : D.what₂.Tau}
open Classical
namespace PositivityTheory.Rg.Sw.Glob.DerOneCH
theorem _root_.solution (hθ : IsInfFam θ) {Y : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hY : Y ∈ lieAt V τ) (t : ℝ)
    (τ' : D.what₂.Tau) :
    compAt θ τ' (mt V (oneP θ V τ Y t)) = if τ' = τ then NormedSpace.exp (t • Y) else 1 := by
  have h := (GlobalTheory.RegSch.ChartDer.isAtTau_iff θ V τ _ _).1 (GlobalTheory.Mem.Lift.isAtTau_oneP hθ hY t)
  split_ifs with e
  · subst e; exact h.1
  · exact h.2.1 τ' e
end PositivityTheory.Rg.Sw.Glob.DerOneCH
