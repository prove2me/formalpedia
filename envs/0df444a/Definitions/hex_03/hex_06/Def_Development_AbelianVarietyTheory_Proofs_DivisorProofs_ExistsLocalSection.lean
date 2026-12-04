-- Prove2me | Definitions.hex_03.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSection
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T09:53:52.522115+00:00
-- url     : https://prove2.me/theorems/03069a87-09ef-533e-bf37-015958d6b3fd
-- title:
--   Exists Local Section
-- statement:
--   Definitions and structural lemmas for Exists Local Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalSection.lean

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM germ_resM)
open GlobalTheory.QCoh (appLinear appLinear_apply)
namespace GlobalTheory.DualExact
variable {X : Scheme.{0}}
end GlobalTheory.DualExact


