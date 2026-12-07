-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Fok.sphStarU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:56:02.919183+00:00
-- url     : https://prove2.me/submissions/f3c0b6b2-a55a-42bd-b963-3abc35523682

import Definitions.hex_11.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FixedSpaceRankOne_SphStar
import Definitions.hex_6e.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHoldsStatement
import Definitions.hex_ba.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_QuadraticCharacterNorms_SphStarUPlug
import Theorems.hex_3d.hex_84.Thm_GlobalTheory_T_local_algebra_holds
import Theorems.hex_7e.hex_35.Thm_PositivityTheory_Rg_BcB_F_EigA_sphStar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Fok
namespace PositivityTheory.Rg.BcB.F.Fok
theorem _root_.solution : PositivityTheory.Rg.BcB.F.Eig.SphStarU := PositivityTheory.Rg.BcB.F.EigA.sphStar GlobalTheory.T.local_algebra_holds
end PositivityTheory.Rg.BcB.F.Fok
