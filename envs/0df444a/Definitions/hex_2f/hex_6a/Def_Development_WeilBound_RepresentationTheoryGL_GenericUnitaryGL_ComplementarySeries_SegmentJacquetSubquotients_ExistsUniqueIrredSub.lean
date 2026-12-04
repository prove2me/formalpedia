-- Prove2me | Definitions.hex_2f.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_ExistsUniqueIrredSub
-- name    : Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_ExistsUniqueIrredSub
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T18:37:53.033584+00:00
-- url     : https://prove2.me/theorems/2f6acf9d-526a-5ae7-99a7-32a5d90834a8
-- title:
--   Exists Unique Irred Sub
-- statement:
--   Definitions and structural lemmas for Exists Unique Irred Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/SegmentJacquetSubquotients/ExistsUniqueIrredSub.lean

import Mathlib
import Definitions.hex_59.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegTwo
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
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult GlobalTheory.LocGL GlobalTheory.Published
namespace PositivityTheory.Pf1.SegRepC.Uniq
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end PositivityTheory.Pf1.SegRepC.Uniq
end


