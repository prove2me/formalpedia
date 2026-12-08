-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PcB.cont_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T05:41:35.431098+00:00
-- url     : https://prove2.me/submissions/2ebcd844-9159-4c0c-8ee0-3ab7b177995c

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_53.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierZeroHolds
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBound
import Theorems.hex_56.hex_86.Thm_GlobalTheory_CompanionTheory_FourierN_blk4_map_alt
import Theorems.hex_79.hex_88.Thm_GlobalTheory_CompanionTheory_FourierN_continuous_halfTr
import Theorems.hex_ee.hex_bb.Thm_GlobalTheory_CompanionTheory_FourierN_exists_compact_cover
import Theorems.hex_39.hex_3d.Thm_GlobalTheory_CompanionTheory_FourierN_mat_injective
import Theorems.hex_79.hex_29.Thm_GlobalTheory_SatakeWeyl_mat_injective
import Theorems.hex_e4.hex_09.Thm_GlobalTheory_VolPairExists_mat_injective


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
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PcB
open GlobalTheory.CompanionTheory.FourierN (mat_injective continuous_halfTr blk4_map_alt exists_compact_cover)
variable {D : D7} {n ρ p : ℕ} {hn : ρ + p = n}
namespace GlobalTheory.CompanionTheory.PcB
theorem _root_.solution {X Y : Type} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    [MeasurableSpace Y] (ν : Measure Y) (hν : ν Set.univ < ⊤) (f : X → Y → ℂ)
    (h1 : ∀ x, AEStronglyMeasurable (f x) ν) (h2 : ∀ y, Continuous fun x => f x y)
    (hb : ∀ Q : Set X, IsCompact Q → ∃ B : ℝ, ∀ y, ∀ x ∈ Q, ‖f x y‖ ≤ B) :
    Continuous fun x => ∫ y, f x y ∂ν := by
  haveI : IsFiniteMeasure ν := ⟨hν⟩
  refine continuous_iff_continuousAt.2 fun g => ?_
  obtain ⟨Q, hQ, hgQ⟩ := exists_compact_mem_nhds g
  obtain ⟨B, hB⟩ := hb Q hQ
  refine continuousAt_of_dominated (bound := fun _ => B) (Eventually.of_forall h1) ?_ (integrable_const B)
    (ae_of_all _ fun y => (h2 y).continuousAt)
  filter_upwards [hgQ] with h hh
  exact ae_of_all _ fun y => hB y h hh
end GlobalTheory.CompanionTheory.PcB
