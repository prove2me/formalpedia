-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.DerOneCH.compAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T17:39:41.622616+00:00
-- url     : https://prove2.me/submissions/b5879874-7511-4d4c-a738-86353106a807

import Definitions.hex_2c.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DerOneSt
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_80.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatDoubledPairSchrodingerFunction
import Definitions.hex_f5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsAtTauChart
import Definitions.hex_dc.hex_c5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DerOneC
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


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
namespace PositivityTheory.Rg.Sw.Glob.DerOneCH
theorem _root_.solution {r : ℕ} (τ' : D.what₂.Tau) (A : Matrix (Fin r) (Fin r) (AE D)) (z : Mx D r n) :
    compAt θ τ' (HMul.hMul A z) = HMul.hMul (compAt θ τ' A) (compAt θ τ' z) := by
  show Matrix.map (HMul.hMul A z) ⇑((θ τ').comp (infPart D)) =
    HMul.hMul (Matrix.map A ⇑((θ τ').comp (infPart D))) (Matrix.map z ⇑((θ τ').comp (infPart D)))
  exact Matrix.map_mul
end PositivityTheory.Rg.Sw.Glob.DerOneCH
