-- Prove2me | Definitions.hex_ab.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_Realize
-- name    : Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_Realize
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:02:37.404946+00:00
-- url     : https://prove2.me/theorems/ab79fe69-25fc-56bf-b0aa-44feefddc3f6
-- title:
--   Realize
-- statement:
--   Definitions and structural lemmas for Realize, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/GenericUnlinkedGL/Realize.lean

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_c7.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_UnlinkedIrreducibility_LUnlinkedIrrOfHeredity
import Definitions.hex_f5.hex_9f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GeometricSplitting_Imports
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_96.hex_20.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerHeredity_Replay
import Definitions.hex_59.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedLayersHoldStatement
import Definitions.hex_c9.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSegmentRepresentationStatement
import Definitions.hex_a6.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentGenericOfJacquetNuPairStatement
import Definitions.hex_0c.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerHeredityGenericProductStatement
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
namespace GlobalTheory.RgGu
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.RgGu
end


