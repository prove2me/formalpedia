-- Prove2me | Definitions.hex_c2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleFrameExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleFrameExists
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T10:24:00.224093+00:00
-- url     : https://prove2.me/theorems/c29d660c-d7fd-5d0c-a061-a390714d286a
-- title:
--   Quotient Bundle Frame Exists
-- statement:
--   Definitions and structural lemmas for Quotient Bundle Frame Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientBundleFrameExists.lean

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open GlobalTheory.QCoh (freeModule)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM sec_ext_of_cover)
open GlobalTheory.LB (exists_fun_of_cover)
namespace GlobalTheory.VB.CokerFrame
variable {X : Scheme.{0}} {F : X.Modules} {U : X.Opens} {ι : Type} [Fintype ι]
end GlobalTheory.VB.CokerFrame


