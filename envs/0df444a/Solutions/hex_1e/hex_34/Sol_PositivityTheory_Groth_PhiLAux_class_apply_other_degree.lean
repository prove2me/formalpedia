-- Prove2me | solution 1 for PositivityTheory.Groth.PhiLAux.class_apply_other_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:00:36.236853+00:00
-- url     : https://prove2.me/submissions/166830a4-d3ee-4630-83f0-8a465e531069

import Mathlib
import Definitions.hex_7a.hex_fb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_SingleEqSmulSingle
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_87.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsClassificationOrderFreeEquivStatement
import Definitions.hex_9a.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedFormsInterleaveSumStatement
import Definitions.hex_b9.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsInjectiveOfSocleStatement
import Definitions.hex_33.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLengthStatement
import Definitions.hex_4e.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ClassProductIrreducibleApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M Zc.Cos
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open PositivityTheory.Groth.PhiLAux
omit [ValuativeRel k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Groth.PhiLAux
theorem _root_.solution {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
    (y : IrrGL k) (hy : y.1 ≠ N) : cl0 π y = 0 := by
  unfold cl0
  split_ifs with hl
  · rw [clsGL]
    exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨c, rfl⟩; exact hy rfl)
  · rfl
end PositivityTheory.Groth.PhiLAux
