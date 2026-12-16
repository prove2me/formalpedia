-- Prove2me | solution 1 for GlobalTheory.TwFam.Witness.finite_of_expandsAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:22:18.609875+00:00
-- url     : https://prove2.me/submissions/cf475ab8-51eb-465b-b6b0-03ce04fb35b0

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Theorems.hex_83.hex_eb.Thm_GlobalTheory_TwFam_Van_iff_chart
import Theorems.hex_29.hex_cb.Thm_GlobalTheory_TwFam_Van_iff_pull
import Theorems.hex_d6.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_expandsAt_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TwFam
variable {R : Type} [CommRing R] [IsDomain R]
variable {I : Ideal R} {D : DegData R I} {A : PolAV (Sp (FractionRing R))} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
open GlobalTheory.TwFam.Witness
namespace GlobalTheory.TwFam.Witness
theorem _root_.solution (U : UnifPre I D A G) {e k : ℕ} {σ : H0 U.LG.L k} {g : ∀ α, D.toPre.SecB k α}
    (x : U.ExpandsAt e k σ g) : {α | ¬ Mum.VanMod I (g α) e}.Finite := by
  obtain ⟨S, hS⟩ := DVR.expandsAt_val U e k σ g x
  exact S.finite_toSet.subset fun α hα => by_contra fun h => hα ((Van.iff_chart _ _ e).1
    ((Van.iff_pull U _ e).2 fun Z r z J hJ => (hS Z r z J hJ).1 α h))
end GlobalTheory.TwFam.Witness
