-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwapRoot.step_uR_mem_KU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:11:59.86194+00:00
-- url     : https://prove2.me/submissions/4efddd74-65a8-40f9-86f8-a03918a0859f

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_94.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryBorelSplitting
import Definitions.hex_9e.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdmissibleLinearFunctionalStatement
import Definitions.hex_fb.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousUnitaryRootMapStatement
import Definitions.hex_7f.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleReflectionRootBorelDecompStatement
import Definitions.hex_f1.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleReflectionMemMaximalCompactStatement
import Definitions.hex_14.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootMapMemCompactOfIntegralStatement
import Definitions.hex_6c.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionRootUnipotentShiftStatement
import Definitions.hex_0d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionRootDiagonalConjStatement
import Definitions.hex_09.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitarySwapReduction
import Theorems.hex_58.hex_b0.Thm_GlobalTheory_T_root_map_mem_compact_of_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ} {ϖ : L} {σ : L →+* L} {q : ℕ}
namespace GlobalTheory.CompanionTheory.SwapRoot
theorem _root_.solution (hU : IsUnramInv ϖ σ q) (a : ℕ) (h : 2 * (a + 2) ≤ n) (x : L) (hx : Valued.v x ≤ 1) :
    uR σ hU.1 a h x ∈ KU σ n :=
  GlobalTheory.T.root_map_mem_compact_of_integral L ϖ σ q n hU a h x hx
end GlobalTheory.CompanionTheory.SwapRoot
