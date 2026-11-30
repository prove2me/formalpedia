-- Prove2me | solution 1 for PositivityTheory.Xgn.A_pt_seq_lin.mem_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:42:32.930869+00:00
-- url     : https://prove2.me/submissions/4555f9c1-7bc2-423c-94bf-0b95ac9c6deb

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_01.hex_9e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPtSeqLin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_pt_seq_lin
variable {o C : Type} [CommRing o] [Field C] [Algebra o C]
namespace PositivityTheory.Xgn.A_pt_seq_lin
theorem _root_.solution (R : Subalgebra o C) {m : ℕ} (L : AddSubgroup (Fin m → C)) (v : Fin m → C) :
    v ∈ dotDual R L ↔ ∀ l ∈ L, l ⬝ᵥ v ∈ R := by
  simp [dotDual, AddSubgroup.mem_iInf]
end PositivityTheory.Xgn.A_pt_seq_lin
