-- Prove2me | solution 1 for PositivityTheory.Xgn.GoodLatticeBaseChange.linMap_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:41:37.470927+00:00
-- url     : https://prove2.me/submissions/05a82c2e-e6c1-45f7-8a65-cf450bed5df4

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_a4.hex_c3.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandBc
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_b0.hex_4c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FirstLatticeBaseChange
import Theorems.hex_ad.hex_a7.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_linMap_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GoodLatticeBaseChange
open PositivityTheory.Xgn.A_graph_restrict_bc PositivityTheory.Xgn.A_summand_of_quot
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
variable {F : Type} [Zero F] {n : ℕ}
namespace PositivityTheory.Xgn.GoodLatticeBaseChange
theorem _root_.solution [One F] (χ : F → Ω) (h0 : χ 0 = 0) (h1 : χ 1 = 1) (l : Fin n → Ω) (j : Fin n) :
    linMap n χ l (Pi.single j 1) = l j := by
  rw [linMap_apply, Finset.sum_eq_single j]
  · simp [h1]
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb, h0]
  · simp
end PositivityTheory.Xgn.GoodLatticeBaseChange
