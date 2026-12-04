-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OrbUniq.mx_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T17:00:58.169218+00:00
-- url     : https://prove2.me/submissions/9a1d7e14-cad2-4f61-83fa-feb5e059f95e

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_3f.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEqSmulOfInvariant
import Theorems.hex_14.hex_2d.Thm_GlobalTheory_CompanionTheory_OrbUniq_ae_facts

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
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbUniq
variable {D : D7} {r t : ℕ}
namespace GlobalTheory.CompanionTheory.OrbUniq
theorem _root_.solution (D : D7) (a b : ℕ) : LocallyCompactSpace (Mx D a b) ∧ SecondCountableTopology (Mx D a b) ∧
    T2Space (Mx D a b) ∧ IsTopologicalAddGroup (Mx D a b) ∧ BorelSpace (Mx D a b) := by
  obtain ⟨h1, h2, h3⟩ := ae_facts D
  exact ⟨inferInstanceAs (LocallyCompactSpace (Fin a → Fin b → AE D)),
    inferInstanceAs (SecondCountableTopology (Fin a → Fin b → AE D)),
    inferInstanceAs (T2Space (Fin a → Fin b → AE D)),
    inferInstanceAs (IsTopologicalAddGroup (Fin a → Fin b → AE D)), ⟨rfl⟩⟩
end GlobalTheory.CompanionTheory.OrbUniq
