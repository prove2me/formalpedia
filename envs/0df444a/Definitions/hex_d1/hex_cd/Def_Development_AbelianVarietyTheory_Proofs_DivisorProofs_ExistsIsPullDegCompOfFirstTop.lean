-- Prove2me | Definitions.hex_d1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegCompOfFirstTop
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegCompOfFirstTop
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T00:05:09.867876+00:00
-- url     : https://prove2.me/theorems/d1cdd256-0495-5553-b0d9-f4b8e3eedce2
-- title:
--   Exists Is Pull Deg Comp Of First Top
-- statement:
--   Definitions and structural lemmas for Exists Is Pull Deg Comp Of First Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPullDegCompOfFirstTop.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_c9.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegCompData
import Definitions.hex_04.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegOfValWOpen
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Theorems.hex_65.hex_d8.Thm_ReciprocityTheory_PGsh_Up_FrobeniusGroupField_proj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.PullDegCompTop
open GlobalTheory.ArcPull GlobalTheory.ArcQ
open GlobalTheory.PsiEvenPull (proj)
end GlobalTheory.PullDegCompTop


