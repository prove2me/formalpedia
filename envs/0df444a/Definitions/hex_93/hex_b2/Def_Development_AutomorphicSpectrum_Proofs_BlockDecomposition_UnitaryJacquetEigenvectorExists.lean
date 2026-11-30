-- Prove2me | Definitions.hex_93.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryJacquetEigenvectorExists
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryJacquetEigenvectorExists
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:00:32.534561+00:00
-- url     : https://prove2.me/theorems/93b22678-2864-5dbd-aaa1-5360ce554501
-- title:
--   Unitary Jacquet Eigenvector Exists
-- statement:
--   Definitions and structural lemmas for Unitary Jacquet Eigenvector Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryJacquetEigenvectorExists.lean

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_87.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwGLOfDiag
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_0c.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetLemmaHoldsStatement
import Definitions.hex_f6.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatumStatement
import Definitions.hex_97.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantUnipotentContractionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
namespace GlobalTheory.CompanionTheory.EigTorus
end GlobalTheory.CompanionTheory.EigTorus


