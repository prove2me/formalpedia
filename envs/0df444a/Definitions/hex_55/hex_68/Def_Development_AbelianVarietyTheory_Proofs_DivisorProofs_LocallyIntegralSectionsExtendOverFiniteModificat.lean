-- Prove2me | Definitions.hex_55.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyIntegralSectionsExtendOverFiniteModificat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyIntegralSectionsExtendOverFiniteModificat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:19:39.837997+00:00
-- url     : https://prove2.me/theorems/5568f58c-3e0e-56fb-9245-bbb17b9e30e5
-- title:
--   Locally Integral Sections Extend Over Finite Modificat
-- statement:
--   Definitions and structural lemmas for Locally Integral Sections Extend Over Finite Modificat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyIntegralSectionsExtendOverFiniteModificat.lean

import Mathlib
import Definitions.hex_5f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LePreimageOfCompEq
import Definitions.hex_9d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteModificationIntegralElementsRegularStatement
import Definitions.hex_dd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtLIPreimageMono
import Definitions.hex_88.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorizationThroughFiniteModificationStatement
import Definitions.hex_db.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreSectionsInjectiveFlatIntegralStatement
import Definitions.hex_f4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreimageOfLocalPreimagesInjectiveStatement
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAffineChartCoverOverModificationStatement
import Definitions.hex_1d.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPulledBackPowerSectionOfLocalLiftsStatement
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumMulPulledBackFunctionsGenericFibreEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum


