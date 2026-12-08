-- Prove2me | Definitions.hex_06.hex_f4.Def_BombieriLangHeights_Arithmetic_DivisorialModels_LangVojtaWith
-- name    : BombieriLangHeights_Arithmetic_DivisorialModels_LangVojtaWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:03.561586+00:00
-- url     : https://prove2.me/theorems/06f43a26-f792-59aa-8a34-edbba98fdaea
-- title:
--   Lang Vojta with explicit bound
-- statement:
--   The effective Lang bound with divisorial form conditions and constants given by a function $G$.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:163

import Mathlib
import Definitions.hex_bf.hex_6f.Def_BombieriLangHeights_Arithmetic_DivisorialModels_IsDivisorialForm
import Definitions.hex_8f.hex_df.Def_BombieriLangHeights_Arithmetic_ExplicitHeights_LangBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.DivisorialModels
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.VojtaInequality Arithmetic.VojtaInequality.EffectiveForm Arithmetic.ExplicitHeights
variable (G : ℕ → ℕ)

def LangVojtaWith : Prop :=
  LangBound (fun _ P m f => ∀ i, IsDivisorialForm P m 0 (f i)) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)


