-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.PlaceFactsH.nb_mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:47:19.81593+00:00
-- url     : https://prove2.me/submissions/6a2f5166-d2a9-4bde-a40b-ca0c3a9c4cd9

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FourierZeroN
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_a8.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_PlaceFacts
import Theorems.hex_7f.hex_84.Thm_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_mat_inj
import Theorems.hex_a1.hex_ec.Thm_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_nb_mat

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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC Formalism.MainNotions.StandardLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
variable {D : D7} {n : ℕ}
open PlaceFactsH
open PositivityTheory.Rg.Sw.Glob.PlaceFactsH
namespace PositivityTheory.Rg.Sw.Glob.PlaceFactsH
theorem _root_.solution (nb : hermA D n → G D n) (hnb : PositivityTheory.PfSWUS.IsNMap nb) (b b' : hermA D n) :
    nb b * nb b' = nb b' * nb b := by
  apply mat_inj
  rw [nb_mat nb hnb, nb_mat nb hnb, add_comm (b.1 : Mx D n n)]
end PositivityTheory.Rg.Sw.Glob.PlaceFactsH
