-- Prove2me | solution 1 for GlobalTheory.LatticeIndex.HasMax.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:02:30.973177+00:00
-- url     : https://prove2.me/submissions/e1fc4a53-8e95-4ef7-bcd0-a310833727d4

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix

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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.LatticeIndex
variable {R K Γ : Type} [CommRing R] [Field K] [Algebra R K] [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
variable {w}
namespace GlobalTheory.LatticeIndex
namespace HasMax
theorem _root_.solution {I : Submodule R K} {x y : Γ} (h : HasMax w I x) (h' : HasMax w I y) : x = y := by
  obtain ⟨a, ha, hax⟩ := h.2
  obtain ⟨b, hb, hby⟩ := h'.2
  exact le_antisymm (hax ▸ h'.1 a ha) (hby ▸ h.1 b hb)
end HasMax
end GlobalTheory.LatticeIndex
