-- Prove2me | Definitions.hex_bc.hex_eb.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_MultiIrr
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_MultiIrr
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:34:33.648512+00:00
-- url     : https://prove2.me/theorems/bceb2c19-104b-521a-abe5-f438858526ad
-- title:
--   Multi Irr
-- statement:
--   Definitions and structural lemmas for Multi Irr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/MultiIrr.lean

import Definitions.hex_82.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_GenericUnlinkedGLOfSegRep2
import Definitions.hex_c7.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_UnlinkedIrreducibility_LUnlinkedIrrOfHeredity
import Definitions.hex_8c.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegmentRepresentation
import Definitions.hex_f5.hex_9f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GeometricSplitting_Imports
import Definitions.hex_c8.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductRepresentationReorderEquivStatement
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands Matrix
namespace UpperTheory.Lit.Dz
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
end UpperTheory.Lit.Dz


