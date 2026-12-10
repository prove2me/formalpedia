-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwUnfold.unfold2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:49:03.411971+00:00
-- url     : https://prove2.me/submissions/1a4b6618-1fb0-4423-a5fa-0f574a7b0563

import Mathlib
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_39.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwConjOfIsTest
import Definitions.hex_44.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFundamentalDomainRangeProdMap
import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelNeTop
import Definitions.hex_50.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMahlerBound
import Definitions.hex_d8.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiscreteTopologyProdMap
import Theorems.hex_07.hex_04.Thm_GlobalTheory_CompanionTheory_TwUnfold_unfold2_of
import Theorems.hex_67.hex_5d.Thm_GlobalTheory_CompanionTheory_MahlerAdelic_mahler


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Function
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwUnfold
namespace GlobalTheory.CompanionTheory.TwUnfold
theorem _root_.solution : Unfold2 := unfold2_of GlobalTheory.CompanionTheory.MahlerAdelic.mahler
end GlobalTheory.CompanionTheory.TwUnfold
