-- Prove2me | Definitions.hex_d7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinrankSectionsPullbackMulByNTwists
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinrankSectionsPullbackMulByNTwists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T07:06:40.843617+00:00
-- url     : https://prove2.me/theorems/d795ee0f-d24d-587f-9080-48850fa6b8a2
-- title:
--   Finrank Sections Pullback Mul By NTwists
-- statement:
--   Definitions and structural lemmas for Finrank Sections Pullback Mul By NTwists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FinrankSectionsPullbackMulByNTwists.lean

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphism
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_9f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyEquivPiOfWeights
import Definitions.hex_1a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenTranslEqPairing
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
noncomputable section
namespace GlobalTheory.TwistSplit
open GlobalTheory.MulSplit GlobalTheory.SecDim
section General
variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {M N : LB X} {q : Y ⟶ X}
theorem gm_pull_g (r : Z ⟶ Y) (z : Z) (j j' : PUnit → M.ι) (hj : r z ∈ (M.pull q).U j)
    (hj' : r z ∈ (M.pull q).U j') :
    gm r z ((M.pull q).U j ⊓ (M.pull q).U j') ((M.pull q).g j j') =
      gm (r ≫ q) z (M.U (j .unit) ⊓ M.U (j' .unit)) (M.g (j .unit) (j' .unit)) :=
  (gm_linComb M _ _ r z j j' hj hj').trans ((Fintype.prod_unique _).trans (zpow_one _))
theorem chart_le {τ : Y ⟶ Y} (h : τ ≫ q = q) (j : PUnit → M.ι) : (M.pull q).U j ≤ τ ⁻¹ᵁ (M.pull q).U j :=
  fun y hy => mem_pull.2 ((congrArg (fun t => t y ∈ M.U (j .unit)) h).mpr (mem_pull.1 hy))
def pv (s : (M.pull q).Sec) (r : Z ⟶ Y) (z : Z) (i : M.ι) : Z.presheaf.stalk z :=
  gs r z ((M.pull q).U fun _ => i) (s.f fun _ => i)
def tr {τ : Y ⟶ Y} (h : τ ≫ q = q) (s : (M.pull q).Sec) : (M.pull q).Sec where
  f j := (τ.appLE _ _ (chart_le h j)).hom (s.f j)
  compat j j' := fn_ext fun y hy => by
    have h1 : (𝟙 Y ≫ τ) y ∈ (M.pull q).U j := chart_le h j hy.1
    have h2 : (𝟙 Y ≫ τ) y ∈ (M.pull q).U j' := chart_le h j' hy.2
    rw [gs_res _ y _ hy, gs_mul _ y _ hy, gs_res _ y _ hy, gs_unit _ y _ hy, gs_appLE _ _ _ _ _ y hy.1,
      gs_appLE _ _ _ _ _ y hy.2, gm_pull_g (𝟙 Y) y j j' hy.1 hy.2, gs_compat s (𝟙 Y ≫ τ) y h1 h2,
      gm_pull_g (𝟙 Y ≫ τ) y j j' h1 h2, Category.assoc, h]
def qv (s : (LB.div M N).Sec) (r : Z ⟶ X) (z : Z) (i : M.ι) (l : N.ι) : Z.presheaf.stalk z :=
  gs r z (M.U i ⊓ N.U l) (s.f (i, l))
end General
section Weight
variable {K : Type} [Field K] {Y : Scheme.{0}} {M N : LB Y} {q : Y ⟶ Y} {G : Type} {τ : G → (Y ⟶ Y)}
end Weight
section Group
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.CommutatorPairing GlobalTheory.DescentPairing
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A]
end Group
end GlobalTheory.TwistSplit


