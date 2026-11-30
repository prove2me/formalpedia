-- Prove2me | solution 1 for GlobalTheory.CM.Test.existsUnique_isKForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:57:01.071759+00:00
-- url     : https://prove2.me/submissions/a2efe42d-8cea-4b62-af74-897ccfed476d

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_43.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_CmHostBarHalfIntegerGenerator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.Test
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CM.Test
theorem _root_.solution (D : Datum H) (ε : ℤˣ) : ∃! h, IsKForm D ε h := by
  refine ⟨fun x y => ((((ε : ℤ) * (D.EF (H.w0 • x) y - D.EF x y) : ℤ) : OK H) +
    (((ε : ℤ) * D.EF x y : ℤ) : OK H) * wK H), ?_, ?_⟩
  · intro x y
    have hw : ((wK H : OK H) : 𝓞 E) = H.w0 := rfl
    push_cast [hw]
    rfl
  · intro h' hh'
    funext x y
    apply Subtype.ext
    have hw : ((wK H : OK H) : 𝓞 E) = H.w0 := rfl
    rw [hh' x y]
    push_cast [hw]
    rfl
end GlobalTheory.CM.Test
