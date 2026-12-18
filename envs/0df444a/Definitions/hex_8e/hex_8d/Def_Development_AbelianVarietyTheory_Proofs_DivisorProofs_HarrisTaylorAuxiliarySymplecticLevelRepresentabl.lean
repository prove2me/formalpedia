-- Prove2me | Definitions.hex_8e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorAuxiliarySymplecticLevelRepresentabl
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorAuxiliarySymplecticLevelRepresentabl
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T06:59:20.474794+00:00
-- url     : https://prove2.me/theorems/8e8d7e9f-ab01-5cd8-bdfe-c8d26f66f5c9
-- title:
--   Harris Taylor Auxiliary Symplectic Level Representabl
-- statement:
--   Definitions and structural lemmas for Harris Taylor Auxiliary Symplectic Level Representabl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorAuxiliarySymplecticLevelRepresentabl.lean

import Mathlib
import Definitions.hex_e2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToSiegAmple
import Definitions.hex_9a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorSiegelObjectPolarisationKernelKilledStatement
import Definitions.hex_ab.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQuasiProjectiveOfFiniteOverCyclotomicAwayPullbStatement
import Definitions.hex_7f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyNoetherianOfIsQProjOverNoethStatement
import Definitions.hex_bf.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorStructuresRepresentableSiegelBaseChaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UPel.HT
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.SiegelTor
end GlobalTheory.UPel.HT


