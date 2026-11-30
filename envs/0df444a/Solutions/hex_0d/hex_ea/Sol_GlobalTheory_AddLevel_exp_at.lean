-- Prove2me | solution 1 for GlobalTheory.AddLevel.exp_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:34:21.7458+00:00
-- url     : https://prove2.me/submissions/fcbcf82f-e199-45d5-8fe3-a22ab3ab91fd

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_bc.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PsiScal
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordAdd
import Definitions.hex_31.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdditionFactorThroughCubicalEvenIso
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubCoordMulMulInv
import Definitions.hex_72.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordinateSumDifferenceAdditionFactor
import Theorems.hex_12.hex_3f.Thm_GlobalTheory_AddLevel_lift_snd_left
import Theorems.hex_10.hex_41.Thm_GlobalTheory_AddLevel_lift_fst_left
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.AddLevel
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  {e : ℕ}
namespace GlobalTheory.AddLevel
theorem _root_.solution (U : PreU I D A G) {k : ℕ} {σ : U.SecGT (𝟙_ _) k} {f : ∀ α, SecBT D (𝟙_ _) k α}
    (h : U.ExpT (𝟙_ _) k σ f) (e : ℕ) : ∃ s : Finset D.X,
      ∀ (T : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) (x : T ⟶ thickObj R I e G) (z : T.left) (JG) (J),
      Good U.P.L.L z JG → Good D.P.L z J →
      (∀ α ∉ s, sval (Z := T.left) (f α) (lift (toUnit _) (toB (U.gt e) T x)).left z J = 0) ∧ ∀ s', s ⊆ s' →
      (gw (U.w e) x.left z (J (x.left ≫ (U.gt e).pG.left)) (fun _ => JG (x.left ≫ (fstG I e G).left))).val ^ k *
          sval (Z := T.left) σ (lift (toUnit _) (toG G T x)).left z JG =
        ∑ α ∈ s', sval (Z := T.left) (f α) (lift (toUnit _) (toB (U.gt e) T x)).left z J *
          (val ((U.gt e).t α) x.left z J).val := by
  obtain ⟨s, hs⟩ := h e
  refine ⟨s, fun T x z JG J hG hJ => ?_⟩
  obtain ⟨h₁, h₂⟩ := hs T.left x.left (lift (toUnit _) (toG G T x)).left (lift (toUnit _) (toB (U.gt e) T x)).left
    (lift_snd_left _) (lift_snd_left _) ((lift_fst_left _).trans (lift_fst_left _).symm) z JG J hG hJ
  refine ⟨h₁, fun s' hs' => h₂.trans (Finset.sum_subset hs' fun α _ hα => ?_)⟩
  rw [h₁ α hα, zero_mul]
end GlobalTheory.AddLevel
