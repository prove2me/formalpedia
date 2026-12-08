-- Prove2me | solution 1 for GlobalTheory.T.centre_character_continuous_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T17:07:42.90138+00:00
-- url     : https://prove2.me/submissions/4e4c681e-c16d-4c9f-ac3d-09d1c536164d

import Mathlib
import Definitions.hex_43.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentreCharacterContinuousUnit
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_b3.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentreCharacterContinuousUnitStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_b3.hex_5d.Thm_GlobalTheory_CompanionTheory_CentreChar_continuous_and_norm_chz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (ρ : ℕ) (ψ : AddChar (AF D.host.F) ℂ), IsCharAF D.host.F ψ → ∀ b₀ : HermE D ρ,
  Continuous (chz ψ b₀) ∧ ∀ z, ‖chz ψ b₀ z‖ = 1 := by
  first | exact @GlobalTheory.CompanionTheory.CentreChar.continuous_and_norm_chz | exact GlobalTheory.CompanionTheory.CentreChar.continuous_and_norm_chz | (intros; apply GlobalTheory.CompanionTheory.CentreChar.continuous_and_norm_chz <;> assumption)
end _root_.GlobalTheory.T
