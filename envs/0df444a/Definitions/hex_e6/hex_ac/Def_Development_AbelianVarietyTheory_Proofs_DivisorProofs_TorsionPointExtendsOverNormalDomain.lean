-- Prove2me | Definitions.hex_e6.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointExtendsOverNormalDomain
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointExtendsOverNormalDomain
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:21:22.777906+00:00
-- url     : https://prove2.me/theorems/e6ac1d8d-249a-5d9d-9457-5794f4c3d4e2
-- title:
--   Torsion Point Extends Over Normal Domain
-- statement:
--   Definitions and structural lemmas for Torsion Point Extends Over Normal Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointExtendsOverNormalDomain.lean

import Mathlib
import Definitions.hex_b5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefTwistPull
import Definitions.hex_3f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkLiftFiniteCoverNormalLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.ZH
open GlobalTheory.Poinc.Tors
noncomputable section
namespace GlobalTheory.Poinc.Tors
end GlobalTheory.Poinc.Tors


