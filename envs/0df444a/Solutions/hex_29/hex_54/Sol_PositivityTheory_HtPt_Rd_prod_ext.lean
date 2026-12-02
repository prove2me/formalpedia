-- Prove2me | solution 1 for PositivityTheory.HtPt.Rd.prod_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:25:09.147364+00:00
-- url     : https://prove2.me/submissions/cf9046de-4089-4cd4-865b-89932e44200e

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_65.hex_8b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RdChain
import Definitions.hex_ae.hex_23.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RdFlag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rd
namespace PositivityTheory.HtPt.Rd
theorem _root_.solution {n : ℕ} (s : Fin n → NNReal) :
    ∏ i ∈ Finset.range n, (fun i => if h : i < n then s ⟨i, h⟩ else 1) i = ∏ i, s i := by
  rw [Finset.prod_range]
  simp
end PositivityTheory.HtPt.Rd
