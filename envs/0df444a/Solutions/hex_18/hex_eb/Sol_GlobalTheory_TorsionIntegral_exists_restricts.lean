-- Prove2me | solution 1 for GlobalTheory.TorsionIntegral.exists_restricts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:12:05.658651+00:00
-- url     : https://prove2.me/submissions/e221961f-35a1-4770-8c2b-64632e03bf2d

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_88.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointsIntegral
import Theorems.hex_27.hex_ae.Thm_GlobalTheory_TorsionIntegral_corr_of_val_generic
import Theorems.hex_a1.hex_6d.Thm_GlobalTheory_TorsionIntegral_exists_gen_extend
import Theorems.hex_14.hex_25.Thm_P2M_GlobalTheory_TorsionIntegral_gt__comp_44a8eff960f5
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub
import Theorems.hex_31.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cubAt
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory
open GlobalTheory.TorsionIntegral
open ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {T : Over (Spec (CommRingCat.of R))} (φ : TF (R := R) F ⟶ T) (z : (TF (R := R) F).left)
variable (hd : ∀ (U : T.left.Opens) (y : T.left), y ∈ U → φ.left z ∈ U)
  (hi : ∀ (U : T.left.Opens), φ.left z ∈ U → Function.Injective (gm φ.left z U))
  (he : ∀ ψ ψ' : T.left ⟶ D.P.A.left, φ.left ≫ ψ = φ.left ≫ ψ' → ψ = ψ')
include hd hi he
variable {J₀ : ((TF (R := R) F).left ⟶ D.P.A.left) → D.P.L.ι} (hJ₀ : Good D.P.L z J₀)
  (h₀ : ∀ (q : T.left ⟶ D.P.A.left) (y : T.left), q y ∈ D.P.L.U (J₀ (φ.left ≫ q)))
include hJ₀ h₀
namespace GlobalTheory.TorsionIntegral
theorem _root_.solution (g : GtPtF D F) (b' : T ⟶ D.P.A) (hb : φ ≫ b' = g.b)
    (hv : ∀ χ, val (g.s χ) (𝟙 _) z J₀ ∈ (gm φ.left z ⊤).range) : ∃ g' : GtPt D T, Restricts φ z g' g := by
  choose s hs vs using fun χ => exists_gen_extend D.P.isLB φ.left z (DegPre.gtφT D T b' χ) DegPre.gtε
    (gtφ_comp φ hb χ) hJ₀ h₀ (g.s χ) (g.isGen χ) (hv χ)
  refine ⟨⟨b', s, hs, corr_of_val_generic D.P.isLB φ.left z hd hi he fun J hJ => ?_,
    fun χ χ' => corr_of_val_generic D.P.isLB φ.left z hd hi he fun J hJ => ?_⟩, hb, vs⟩
  · exact (vs 0 J hJ).trans (((val_corr hJ g.s_zero _).trans (val_one _)).trans (val_one _).symm)
  · refine (val_mul hJ _ _ _).trans (Eq.trans ?_ (val_mul hJ _ _ _).symm)
    have e := ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) rfl (val_cubAt hJ _ _ _))).symm.trans
      ((val_corr hJ (g.mult χ χ') (𝟙 _)).trans (val_mul hJ _ _ _))
    rw [vs χ J hJ, vs χ' J hJ, vs _ J hJ, ← e]
    refine congrArg _ ((val_cub D.cub φ hJ (cP D T χ) (cP D T χ') _).trans ?_)
    rw [comp_cP, comp_cP, hb]
    rfl
end GlobalTheory.TorsionIntegral
