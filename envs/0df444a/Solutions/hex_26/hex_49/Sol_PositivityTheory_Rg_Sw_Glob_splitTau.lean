-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.splitTau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:14:02.216477+00:00
-- url     : https://prove2.me/submissions/375d69df-8579-4e66-9266-10454e22d891

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FourierZeroN
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_a8.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_PlaceFacts
import Theorems.hex_55.hex_16.Thm_P2M_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_mat_mul__5ceda580ba0d
import Theorems.hex_5c.hex_b4.Thm_P2M_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_mat_one__9a008c39fdce
import Theorems.hex_b2.hex_1b.Thm_P2M_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_compAt_mul__5f124fd42843
import Theorems.hex_88.hex_ee.Thm_P2M_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_compAt_one__29fedf51b8b5
import Theorems.hex_3f.hex_9c.Thm_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_commute_of_tau
import Theorems.hex_c4.hex_ea.Thm_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_tauComp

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
namespace PositivityTheory.Rg.Sw.Glob
theorem _root_.solution {θ : InfFam D} (hθ : IsInfFam θ) {τ : D.what₂.Tau} {ι : GR n →* G D n} (hι : IsPlaceEmb θ τ ι)
    (g : G D n) : ∃ (y : GR n) (x : G D n), g = ι y * x ∧ ∀ y' : GR n, x * ι y' = ι y' * x := by
  obtain ⟨y, hy⟩ := tauComp hθ τ g
  have h1 : compAt θ τ (mat (ι y)) = compAt θ τ (mat g) := by
    obtain ⟨-, hι'⟩ := hι
    rw [(hι' y).1, hy]
  refine ⟨y, (ι y)⁻¹ * g, (mul_inv_cancel_left _ _).symm, ?_⟩
  apply commute_of_tau hθ hι
  rw [mat_mul', compAt_mul' hθ, ← h1, ← compAt_mul' hθ, ← mat_mul', inv_mul_cancel, mat_one',
    compAt_one' hθ]
end PositivityTheory.Rg.Sw.Glob
