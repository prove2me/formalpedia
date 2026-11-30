-- Prove2me | solution 1 for GlobalTheory.TorusTangent.exists_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:56:11.654447+00:00
-- url     : https://prove2.me/submissions/9ecd2460-fb53-43a8-9155-e545b2ab6958

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Theorems.hex_fd.hex_25.Thm_GlobalTheory_TorusTangent_formEq_zero
import Theorems.hex_84.hex_74.Thm_GlobalTheory_TorusTangent_val_cubAtT
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_46.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_of_gm
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusTangent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
variable {R : Type} [CommRing R] [IsDomain R] {D : Out.DegPre R} {T : Over (Spec (CommRingCat.of R))}
namespace GlobalTheory.TorusTangent
theorem _root_.solution (c : D.X → Γ(T.left, ⊤)ˣ) (hc : ∀ χ χ', c (χ + χ') = c χ * c χ') :
    ∃ g : Out.GtPt D T, g.b = Out.DegPre.zeroT D T ∧ ∀ χ, HasVal (g.s χ) (c χ) := by
  have c0 : c 0 = 1 := mul_eq_left.1 ((hc 0 0).symm.trans (by rw [add_zero]))
  have ex : ∀ χ, ∃ t : LB.Gen (LB.LinComb D.P.L (Out.DegPre.gtφT D T (Out.DegPre.zeroT D T) χ) Out.DegPre.gtε),
      t.IsGen ∧ HasVal t (c χ) := fun χ => by
    obtain ⟨t, ht, hv⟩ := exists_gen D.P.isLB (K := PEmpty) (φ := PEmpty.elim) (ε := PEmpty.elim)
      (fun U _ h => (formEq_zero χ U h).symm) ⟨fun j => res le_top (c χ)⟩ (isGen_of_gm _ fun y i j hi hj =>
        (gm_res _ y _ hi _).trans (Eq.symm ((congrArg₂ (· * ·) (Fintype.prod_empty _) (gm_res _ y _ hj _)).trans
          (_root_.one_mul _))))
    exact ⟨t, ht, fun Z r z J hJ => (hv Z r z J hJ).trans (gm_res r z le_top (hJ.mem _ r) _)⟩
  choose s hs hv using ex
  refine ⟨⟨_, s, hs, corr_of_val D.P.isLB fun y J hJ => ?_, fun χ χ' => corr_of_val D.P.isLB fun y J hJ => ?_⟩, rfl, hv⟩
  · rw [hv 0 _ _ y J hJ, c0, map_one, val_one]
  · refine (val_mul hJ _ _ _).trans (Eq.trans ?_ (val_mul hJ _ _ _).symm)
    refine (congrArg₂ (· * ·) (hv _ _ _ y J hJ) (val_cubAtT hJ _ _)).trans ?_
    rw [hv _ _ _ y J hJ, hv _ _ _ y J hJ, hc, map_mul, _root_.mul_one]
end GlobalTheory.TorusTangent
