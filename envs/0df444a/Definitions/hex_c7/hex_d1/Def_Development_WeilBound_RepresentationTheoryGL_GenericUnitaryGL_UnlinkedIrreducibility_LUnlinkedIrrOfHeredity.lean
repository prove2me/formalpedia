-- Prove2me | Definitions.hex_c7.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_UnlinkedIrreducibility_LUnlinkedIrrOfHeredity
-- name    : Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_UnlinkedIrreducibility_LUnlinkedIrrOfHeredity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:42:11.120284+00:00
-- url     : https://prove2.me/theorems/c7d1cf30-59cd-5818-99ed-c410b37c7671
-- title:
--   LUnlinked Irr Of Heredity
-- statement:
--   Definitions and structural lemmas for LUnlinked Irr Of Heredity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/UnlinkedIrreducibility/LUnlinkedIrrOfHeredity.lean

import Mathlib
import Definitions.hex_d7.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_UnlinkedIrreducibility_StdIrrQuotGeneric
import Definitions.hex_e7.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerRankHeredity_ProdFL
import Definitions.hex_c8.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StdQuotGenericOfStdSubGeneric
import Definitions.hex_d7.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalPairIrreducibleUnlinked
import Definitions.hex_6f.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducibleStatement
import Definitions.hex_ab.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRankStandardOfHeredityStatement
import Definitions.hex_e6.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerHeredityStatement
import Definitions.hex_c9.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductReverseContragredientHolds
import Definitions.hex_91.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientSegmentProductEquiv
import Definitions.hex_8b.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedProductIrreducibleAltBis
import Definitions.hex_9b.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_WhitCuspOfSegCuspGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RgGu.Unl
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.RgGu.Unl
end


