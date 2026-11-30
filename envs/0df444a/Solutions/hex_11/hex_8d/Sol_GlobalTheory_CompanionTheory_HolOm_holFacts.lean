-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HolOm.holFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:44:48.695848+00:00
-- url     : https://prove2.me/submissions/1acb354d-e58b-4e81-ac74-e2c6b6068661

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_bc.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicFunctionFacts
import Theorems.hex_8e.hex_cd.Thm_GlobalTheory_CompanionTheory_HolOm_lop_mem
import Theorems.hex_05.hex_27.Thm_GlobalTheory_CompanionTheory_HolOm_lop_rel
import Theorems.hex_68.hex_24.Thm_GlobalTheory_CompanionTheory_HolOm_PhiO_mem
import Theorems.hex_79.hex_55.Thm_GlobalTheory_CompanionTheory_HolOm_PhiO_weight
import Theorems.hex_17.hex_e7.Thm_GlobalTheory_CompanionTheory_HolOm_PhiO_lower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix ReciprocityTheory.ChartRestriction.DS.S7
namespace GlobalTheory.CompanionTheory.HolOm
theorem _root_.solution : PositivityTheory.RgDs.K.HolFacts := fun _ μ =>
  ⟨fun _ _ hF => GlobalTheory.CompanionTheory.HolOm.lop_mem hF, fun _ a b c d hF => GlobalTheory.CompanionTheory.HolOm.lop_rel a b c d hF,
    GlobalTheory.CompanionTheory.HolOm.PhiO_mem μ, GlobalTheory.CompanionTheory.HolOm.PhiO_weight μ, fun _ _ hab => GlobalTheory.CompanionTheory.HolOm.PhiO_lower μ hab⟩
end GlobalTheory.CompanionTheory.HolOm
