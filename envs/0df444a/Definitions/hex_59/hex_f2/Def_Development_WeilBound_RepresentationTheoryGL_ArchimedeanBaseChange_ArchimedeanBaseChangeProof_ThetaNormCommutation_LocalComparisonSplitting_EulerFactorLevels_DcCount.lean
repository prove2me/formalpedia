-- Prove2me | Definitions.hex_59.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_DcCount
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_DcCount
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T18:33:01.69541+00:00
-- url     : https://prove2.me/theorems/59f286c4-d789-5a4d-a4b6-fccca98003f3
-- title:
--   Dc Count
-- statement:
--   Definitions and structural lemmas for Dc Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaNormCommutation/LocalComparisonSplitting/EulerFactorLevels/DcCount.lean

import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_41.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetRegroupCommutativeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
namespace PositivityTheory.Rg.BcB.G8.Fin.DoubleCosetCounting
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin
end PositivityTheory.Rg.BcB.G8.Fin.DoubleCosetCounting
namespace PositivityTheory.Rg.BcB.G8.Fin
open PositivityTheory.Rg.BcB.G8
end PositivityTheory.Rg.BcB.G8.Fin
end


