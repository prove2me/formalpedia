-- Prove2me | solution 1 for Formalism.IndefR.Tow.fd_measure_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:29:53.734674+00:00
-- url     : https://prove2.me/submissions/75fecdff-c065-4a48-8744-084be138600d

import Definitions.hex_fa.hex_2e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FuncSt
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_00.hex_ed.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_FdSetIntegralCharEqZero
import Theorems.hex_7e.hex_ce.Thm_Formalism_IndefR_Tow_fd_measure_le_of_cover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise
open Formalism Formalism.IndefR Formalism.IndefR.Tow
namespace Formalism.IndefR.Tow
theorem _root_.solution {V : Type*} [AddCommGroup V] [TopologicalSpace V] [MeasurableSpace V] {μ : Measure V}
    [IsFiniteMeasureOnCompacts μ] {Λ : AddSubgroup V} [Countable Λ] [MeasurableConstVAdd Λ V]
    [VAddInvariantMeasure Λ V μ] {𝓕 : Set V} (h𝓕 : IsAddFundamentalDomain Λ 𝓕 μ) {K : Set V} (hKc : IsCompact K)
    (hK : ∀ y, ∃ g ∈ Λ, g + y ∈ K) : μ 𝓕 < ⊤ :=
  (fd_measure_le_of_cover h𝓕 hK).trans_lt hKc.measure_lt_top
end Formalism.IndefR.Tow
