-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LPartFT.second_block_weyl_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:05:34.908341+00:00
-- url     : https://prove2.me/submissions/0fe71cb2-195d-4915-b9f5-354bc5d6d692

import Definitions.hex_19.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_LPartFTB
import Definitions.hex_03.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_LPartFTC
import Theorems.hex_9c.hex_ce.Thm_PositivityTheory_Rg_Rsw_L_LPartFT_second_block_hermitian_idempotent
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_c6.hex_4a.Thm_PositivityTheory_Rg_Rsw_L_LPartFT_wE_unit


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
open PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisCovar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LPartFT
variable {n r t : ℕ}
namespace PositivityTheory.Rg.Rsw.L.LPartFT
theorem _root_.solution {K : Type} [Field K] (σ : K →+* K) (hn : r + t = n) :
    IsUnit (wE (bl hn (0 : Matrix (Fin r) (Fin r) K) 0 0 1)).det ∧
      IsUnitary σ (PositivityTheory.GramSchwartzFunctions.EC.Jm K n) (wE (bl hn (0 : Matrix (Fin r) (Fin r) K) 0 0 1)) :=
  wE_unit σ _ (second_block_hermitian_idempotent σ hn).1 (second_block_hermitian_idempotent σ hn).2
end PositivityTheory.Rg.Rsw.L.LPartFT
