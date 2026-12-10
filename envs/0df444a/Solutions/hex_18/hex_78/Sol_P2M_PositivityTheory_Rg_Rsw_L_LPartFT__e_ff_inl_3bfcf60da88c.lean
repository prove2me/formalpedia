-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_Rsw_L_LPartFT__e_ff_inl_3bfcf60da88c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T12:48:53.600744+00:00
-- url     : https://prove2.me/submissions/f7a5179b-b252-4e17-bb61-a629f6e20fc4

import Definitions.hex_76.hex_da.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_LPartFTA
import Definitions.hex_19.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_LPartFTB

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
theorem _root_.solution (hn : r + t = n) (k : Fin t) : πe hn (ff hn (Sum.inl k)) = ee hn (Sum.inr k) := by
  rw [πe, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
end PositivityTheory.Rg.Rsw.L.LPartFT
