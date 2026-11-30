-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.secScal_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:38:23.971354+00:00
-- url     : https://prove2.me/submissions/86348fe7-3b7e-44d8-9aaa-80ae1e21b758

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_f0.hex_c2.Thm_GlobalTheory_AmpleSpan_secScal_iff_sval
import Theorems.hex_ef.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_sval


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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}
variable {L : LB X} {K K' : Type} [Fintype K] [Fintype K'] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
  {φ' : K' → (Y' ⟶ X)} {ε' : K' → ℤ} {h : Y' ⟶ Y}
namespace GlobalTheory.AmpleSpan
theorem _root_.solution (hL : L.IsLB) {s' : LB.Sec (LB.LinComb L φ' ε')}
    {s : LB.Sec (LB.LinComb L φ ε)} (H : GeneratorPullback.SecScal L φ' ε' s' φ ε s h 1) {h' : Y ⟶ Y'}
    (e : h' ≫ h = 𝟙 Y) : GeneratorPullback.SecScal L φ ε s φ' ε' s' h' 1 :=
  (secScal_iff_sval hL).2 fun _ r z _ hJ => by
    rw [← SectionScalarValuation.secScal_sval H (r ≫ h') z hJ, Category.assoc, e, Category.comp_id]
end GlobalTheory.AmpleSpan
