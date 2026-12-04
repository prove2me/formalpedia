-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.PlaceFactsH.commute_of_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:20:25.117122+00:00
-- url     : https://prove2.me/submissions/17aafe3c-5a02-4a72-ad85-ef9e1e9da2e6

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FourierZeroN
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_a8.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_PlaceFacts
import Theorems.hex_8d.hex_bb.Thm_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_compAt_eq_psiT
import Theorems.hex_55.hex_16.Thm_P2M_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_mat_mul__5ceda580ba0d
import Theorems.hex_7f.hex_84.Thm_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_mat_inj
import Theorems.hex_28.hex_7a.Thm_GlobalTheory_UnitarySplit_mat_ext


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
open PositivityTheory.Rg.Sw.Glob.PlaceFactsH
namespace PositivityTheory.Rg.Sw.Glob.PlaceFactsH
theorem _root_.solution {θ : InfFam D} (hθ : IsInfFam θ) {τ : D.what₂.Tau} {ι : GR n →* G D n} (hι : IsPlaceEmb θ τ ι)
    (z : G D n) (hz : compAt θ τ (mat z) = 1) (y' : GR n) : z * ι y' = ι y' * z := by
  obtain ⟨-, hι'⟩ := hι
  obtain ⟨-, h2, h3⟩ := hι' y'
  apply mat_inj
  rw [mat_mul', mat_mul']
  apply Formalism.IndefR.Eqv.mat_ext
  · intro τ'
    rw [Matrix.map_mul, Matrix.map_mul]
    by_cases ht : τ' = τ
    · subst ht
      rw [← compAt_eq_psiT hθ τ' (mat z), hz, one_mul, mul_one]
    · rw [← compAt_eq_psiT hθ τ' (mat (ι y')), h2 τ' ht, one_mul, mul_one]
  · rw [Matrix.map_mul, Matrix.map_mul, h3, one_mul, mul_one]
end PositivityTheory.Rg.Sw.Glob.PlaceFactsH
