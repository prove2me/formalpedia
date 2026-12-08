-- Prove2me | Definitions.hex_cb.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_LFibExC
-- name    : Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_LFibExC
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T07:00:35.730059+00:00
-- url     : https://prove2.me/theorems/cb7615e1-2c09-564e-94a6-be4a1f321c48
-- title:
--   LFib Ex C
-- statement:
--   Definitions and structural lemmas for LFib Ex C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ThetaIdempotents/ThetaCoefficients/LFibExC.lean

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Mathlib
import Definitions.hex_64.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameIntegralEqThetaPartNondegenerateStatement
import Definitions.hex_61.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSelfDualSiegelWeilMeasuresStatement
import Definitions.hex_89.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFunctionSchwartzBruhatStatement
import Definitions.hex_36.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_SiegelWeilHermitianFormulaStatement
import Definitions.hex_2d.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSelfDualSiegelWeilMeasures
import Definitions.hex_c3.hex_4d.Def_Development_WeilBound_CoreStatements_ThetaDilations_ThetaLint
import Theorems.hex_a3.hex_50.Thm_GlobalTheory_CompanionTheory_SW_Fact_borel_tup
import Theorems.hex_59.hex_6c.Thm_GlobalTheory_CompanionTheory_SiegelND_borel_tup
import Theorems.hex_05.hex_37.Thm_GlobalTheory_CompanionTheory_SiegelND_continuous_tupInv
import Theorems.hex_34.hex_5f.Thm_GlobalTheory_CompanionTheory_SiegelND_continuous_tupOf
import Theorems.hex_ea.hex_2f.Thm_GlobalTheory_CompanionTheory_SiegelND_tupInv_tupOf
import Theorems.hex_5b.hex_05.Thm_GlobalTheory_CompanionTheory_SiegelND_tupOf_tupInv
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv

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
open IsDedekindDomain NumberField
namespace PositivityTheory.Rg.Rsw.L.LFibEx
variable {D : D7} {r : ℕ}
open GlobalTheory.CompanionTheory.SiegelND in

def tupE (D : D7) (m r : ℕ) : (Fin r → Fin m → AE D) ≃ᵐ Mx D m r where
  toFun := tupOf
  invFun := tupInv
  left_inv := tupInv_tupOf
  right_inv := tupOf_tupInv
  measurable_toFun := by
    have := borel_tup (D := D) (m := m) (r := r)
    have : BorelSpace (Mx D m r) := ⟨rfl⟩
    exact continuous_tupOf.measurable
  measurable_invFun := by
    have := borel_tup (D := D) (m := m) (r := r)
    have : BorelSpace (Mx D m r) := ⟨rfl⟩
    exact continuous_tupInv.measurable
end PositivityTheory.Rg.Rsw.L.LFibEx
end


