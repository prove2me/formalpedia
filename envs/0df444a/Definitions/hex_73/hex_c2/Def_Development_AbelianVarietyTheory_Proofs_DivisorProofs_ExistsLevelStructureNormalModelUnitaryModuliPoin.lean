-- Prove2me | Definitions.hex_73.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelStructureNormalModelUnitaryModuliPoin
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelStructureNormalModelUnitaryModuliPoin
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T00:29:42.124129+00:00
-- url     : https://prove2.me/theorems/73c21275-42ee-56c4-896c-452140e28992
-- title:
--   Exists Level Structure Normal Model Unitary Moduli Poin
-- statement:
--   Definitions and structural lemmas for Exists Level Structure Normal Model Unitary Moduli Poin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelStructureNormalModelUnitaryModuliPoin.lean

import Mathlib
import Definitions.hex_c8.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UOver
import Definitions.hex_18.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftGenericFibre
import Definitions.hex_79.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProjOverOfIsFiniteOverProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.ZH GlobalTheory.UPoinc GlobalTheory.UCovSep
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc GlobalTheory.TorRef
noncomputable section
namespace GlobalTheory.UCovSep.GenModel
end GlobalTheory.UCovSep.GenModel


