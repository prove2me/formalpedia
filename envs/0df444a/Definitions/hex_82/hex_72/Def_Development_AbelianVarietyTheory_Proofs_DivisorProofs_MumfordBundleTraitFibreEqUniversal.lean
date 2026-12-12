-- Prove2me | Definitions.hex_82.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleTraitFibreEqUniversal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleTraitFibreEqUniversal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:40:31.478653+00:00
-- url     : https://prove2.me/theorems/8272198f-a330-5403-94a7-0bd9a53582ba
-- title:
--   Mumford Bundle Trait Fibre Eq Universal
-- statement:
--   Definitions and structural lemmas for Mumford Bundle Trait Fibre Eq Universal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordBundleTraitFibreEqUniversal.lean

import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_ab.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegenerationDataNormalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
namespace GlobalTheory.Poinc
end GlobalTheory.Poinc


