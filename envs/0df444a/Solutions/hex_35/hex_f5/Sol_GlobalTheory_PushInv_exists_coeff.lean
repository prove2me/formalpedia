-- Prove2me | solution 1 for GlobalTheory.PushInv.exists_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:45:07.734558+00:00
-- url     : https://prove2.me/submissions/38f615db-c48e-4b04-804d-5352dce5182a

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_06.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsNonvanishing
import Theorems.hex_84.hex_3f.Thm_GlobalTheory_PushInv_eq_of_mul
import Theorems.hex_b8.hex_3e.Thm_GlobalTheory_PushInv_exists_affine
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
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.PushInv
open LBGerm
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] (L : LB A.left)
variable {A L} {V : S.Opens} {θ : ∀ i, Γ(A.left, A.hom ⁻¹ᵁ V ⊓ L.U i)}
namespace GlobalTheory.PushInv
theorem _root_.solution (H : IsBasisOn A L V θ) {W : S.Opens} (hWV : W ≤ V)
    {s : ∀ i, Γ(A.left, A.hom ⁻¹ᵁ W ⊓ L.U i)} (hs : s ∈ secOn L (A.hom ⁻¹ᵁ W)) :
    ∃ a : Γ(S, W), ∀ (g : A.left) i, A.hom g ∈ W → g ∈ L.U i →
      gs (𝟙 _) g _ (s i) = gs A.hom g W a * gs (𝟙 _) g _ (θ i) := by
  choose U hU hx hle using fun x : W => exists_isAffineOpen_mem_and_subset (X := S) x.2
  have hle' : ∀ x, U x ≤ W := hle
  choose u hu using fun x => exists_affine H (hU x) ((hle' x).trans hWV) (hle' x) hs
  have hc : W ≤ iSup U := fun x h => Opens.mem_iSup.2 ⟨⟨x, h⟩, hx _⟩
  obtain ⟨a, ha, -⟩ := S.sheaf.existsUnique_gluing' U W (fun x => homOfLE (hle' x)) hc u fun x y =>
    eq_of_mul H (W := U x ⊓ U y) (inf_le_left.trans ((hle' x).trans hWV)) _ _ fun g i hg hi =>
      ((congrArg (· * _) (gs_res A.hom g inf_le_left hg (u x))).trans (hu x g i hg.1 hi).symm).trans
        ((hu y g i hg.2 hi).trans (congrArg (· * _) (gs_res A.hom g inf_le_right hg (u y)).symm))
  refine ⟨a, fun g i hg hi => (hu ⟨_, hg⟩ g i (hx _) hi).trans (congrArg (· * _) ?_)⟩
  exact (congrArg (gs A.hom g _) (ha ⟨_, hg⟩)).symm.trans (gs_res A.hom g (hle' ⟨_, hg⟩) (hx ⟨_, hg⟩) a)
end GlobalTheory.PushInv
