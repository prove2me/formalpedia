-- Prove2me | Definitions.hex_0d.hex_0b.Def_SzpiroConjectureSharp_Corollaries_naiveCurveHeight_v2
-- name    : SzpiroConjectureSharp_Corollaries_naiveCurveHeight_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:25.150634+00:00
-- url     : https://prove2.me/theorems/0d0b580d-b17d-5087-ac02-d6d04798317e
-- title:
--   Naive curve height
-- statement:
--   The log minimal discriminant plus the average over embeddings into $\mathbb{C}$ of $\log\max(1,\|c_4^3/\Delta\|)$, divided by the field degree.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:101

import Mathlib
import Definitions.hex_e4.hex_a6.Def_Common_Corollaries_logMinDisc
import Definitions.hex_8b.hex_d9.Def_SzpiroConjectureSharp_Corollaries_jInv_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjectureSharp
namespace Corollaries
open IsDedekindDomain NumberField Real Module MeasureTheory
section NumberField
variable {F : Type} [Field F] [NumberField F]

noncomputable def naiveCurveHeight (W : WeierstrassCurve F) : ℝ :=
  Common.Corollaries.logMinDisc W + (∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv W)‖)) / finrank ℚ F


