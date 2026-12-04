-- Prove2me | Definitions.hex_4b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenericUnitaryDualGl
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenericUnitaryDualGl
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:38:35.9358+00:00
-- url     : https://prove2.me/theorems/4bfc2974-bf10-53f0-87f2-31c78048eab9
-- title:
--   Generic Unitary Dual Gl
-- statement:
--   Definitions and structural lemmas for Generic Unitary Dual Gl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GenericUnitaryDualGl.lean

import Mathlib
import Definitions.hex_48.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__SquareIntegrableSegment_bbefeb6d10c2f3c2
import Definitions.hex_b3.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GenericUnlinkedGL_7c69bd7ad8e4964f
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLe
import Definitions.hex_cc.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LanglandsClassificationUnitaryStatement
import Definitions.hex_b5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StandardModulePropertiesStatement
import Definitions.hex_bc.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehLanglandsQuotientStatement
import Definitions.hex_c2.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SegmentLinkedShiftStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel GlobalTheory.UnitaryDual GlobalTheory.GenericUnitary
namespace GlobalTheory.GenericUnitaryBridge
end GlobalTheory.GenericUnitaryBridge


