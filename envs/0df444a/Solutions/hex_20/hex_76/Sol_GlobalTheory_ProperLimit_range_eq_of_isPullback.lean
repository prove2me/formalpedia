-- Prove2me | solution 1 for GlobalTheory.ProperLimit.range_eq_of_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:15:32.477693+00:00
-- url     : https://prove2.me/submissions/f76e5dd0-2fd1-4c7e-9d38-ea10303bc15b

import Mathlib
import Definitions.hex_d2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFgIsSeparated
import Definitions.hex_20.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfPowerSeriesArcsOverAlgClosed
import Definitions.hex_51.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversallyClosedOfIsClosedRange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.ProperLimit
namespace GlobalTheory.ProperLimit
theorem _root_.solution {Y P Y' P' : Scheme.{0}} {q : Y ⟶ P} {q' : Y' ⟶ P'} {a : Y' ⟶ Y} {g : P' ⟶ P}
    (h : IsPullback a q' q g) : Set.range q' = g ⁻¹' Set.range q := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨a y, by rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]⟩
  · rintro ⟨y, hy⟩
    obtain ⟨w, -, hw⟩ := Scheme.exists_preimage_of_isPullback h y z hy
    exact ⟨w, hw⟩
end GlobalTheory.ProperLimit
