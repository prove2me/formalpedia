-- Prove2me | Definitions.hex_cb.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldLinearIndependentClosedFibreGenericP
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldLinearIndependentClosedFibreGenericP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:30:09.464226+00:00
-- url     : https://prove2.me/theorems/cb73596f-fe5f-5fa4-996a-3b68ad766317
-- title:
--   Residue Field Linear Independent Closed Fibre Generic P
-- statement:
--   Definitions and structural lemmas for Residue Field Linear Independent Closed Fibre Generic P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResidueFieldLinearIndependentClosedFibreGenericP.lean

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_ae.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeSendsClosedFibreGenericPointDvrStatement
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_56.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFunctionAppOfPreservesGenericPoint
import Definitions.hex_1b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushoutResidueLinearIndependentStatement
import Definitions.hex_4e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDomainSectionsQuotMaximalIdealSmoothConnectedStatement
import Definitions.hex_50.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqMapMaximalIdealOfRingKrullDimEqOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
noncomputable section
namespace GlobalTheory.Desc.ResInj
end GlobalTheory.Desc.ResInj


