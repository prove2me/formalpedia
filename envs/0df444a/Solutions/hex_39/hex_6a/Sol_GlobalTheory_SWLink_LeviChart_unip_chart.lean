-- Prove2me | solution 1 for GlobalTheory.SWLink.LeviChart.unip_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:20:41.87005+00:00
-- url     : https://prove2.me/submissions/b225123b-5560-4b24-b2b4-df7358395ead

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_33.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviChartBlockDiagonalAdjoint
import Theorems.hex_a0.hex_e4.Thm_GlobalTheory_SWLink_LeviChart_siegel_blocks
import Theorems.hex_e2.hex_72.Thm_GlobalTheory_Doubling_mem_siegelOf
import Theorems.hex_38.hex_5d.Thm_GlobalTheory_Doubling_mem_unipOf
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_6d.hex_72.Thm_GlobalTheory_RatEqui_adj_one
import Theorems.hex_2b.hex_9c.Thm_GlobalTheory_SplitOnto_adj_one
import Theorems.hex_16.hex_c3.Thm_GlobalTheory_UnitarySplit_adj_one
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_one



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SWLink
open GlobalTheory GlobalTheory.SWLink GlobalTheory.SWLink.LeviChart
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model
variable {D : D7} {n : ℕ}
variable {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) D.host.E} {T : GL (Fin (n + n)) D.host.E} {κ : UD D J₂ ≃* G D n}
  {J : Matrix (Fin n) (Fin n) D.host.E}
namespace GlobalTheory.SWLink.LeviChart
theorem _root_.solution (hκ : IsChartW T κ) (hT : IsWittBasis D.sp.cm.sig J 1 T) {g : UD D J₂}
    (hg : g ∈ unipOf finSumFinEquiv (uinc D J₂)) : ∃ β : Mx D n n, mat (κ g) = blk4 1 β 0 1 := by
  obtain ⟨hg1, hg2⟩ := mem_unipOf.1 hg
  obtain ⟨b, d, h, hd, -⟩ := siegel_blocks hκ hT (g := g) (mem_siegelOf.1 hg1)
  have e : leviMat finSumFinEquiv (umat g) = 1 := hg2
  rw [e] at h hd
  rw [adj_one, one_mul] at hd
  exact ⟨b, by rw [h, hd]⟩
end GlobalTheory.SWLink.LeviChart
