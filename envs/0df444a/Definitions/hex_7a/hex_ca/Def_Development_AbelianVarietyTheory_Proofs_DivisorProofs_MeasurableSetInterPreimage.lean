-- Prove2me | Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:12:35.744599+00:00
-- url     : https://prove2.me/theorems/7aca2b8a-b184-40f5-b40c-708f065fd3b0
-- title:
--   Measurable Set Inter Preimage
-- statement:
--   Definitions and structural lemmas for Measurable Set Inter Preimage, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableSetInterPreimage.lean

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.TruncCoord
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
noncomputable section
def truncCoord (n d : ℕ) : (Fin d → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun k : Fin n =>
    if h : (k : ℕ) < d then ContinuousLinearMap.proj (⟨k, h⟩ : Fin d) else 0
end
end GlobalTheory.TruncCoord
namespace GlobalTheory.RegToResolution
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.TruncCoord
open scoped ENNReal
noncomputable section
end
end GlobalTheory.RegToResolution


