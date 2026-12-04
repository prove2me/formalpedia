-- Prove2me | Definitions.hex_a5.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_IsSubquotientJacOfLe
-- name    : Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_IsSubquotientJacOfLe
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T18:36:18.341555+00:00
-- url     : https://prove2.me/theorems/a5a25cbb-82f9-52ed-bb03-2b11a5545af5
-- title:
--   Is Subquotient Jac Of Le
-- statement:
--   Definitions and structural lemmas for Is Subquotient Jac Of Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/SegmentJacquetSubquotients/IsSubquotientJacOfLe.lean

import Mathlib
import Definitions.hex_59.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegTwo
import Definitions.hex_b2.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EquivOfMultiplicityOneUniqueFactor
import Definitions.hex_d4.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetQuotientEigenvector
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLength
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_53.hex_5d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SegmentRepresentations_IsIrreduciblePiTensorSegTerm
import Definitions.hex_43.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SocleOfMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult GlobalTheory.Published GlobalTheory.SegmentRepModel
namespace PositivityTheory.Pf1.SegRepC.PiLocalization₂
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end PositivityTheory.Pf1.SegRepC.PiLocalization₂
end


