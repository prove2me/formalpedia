-- Prove2me | solution 1 for GlobalTheory.HomComb.isPullCubical_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:56:30.034837+00:00
-- url     : https://prove2.me/submissions/04b27bbc-1aee-4b7a-92a3-0b29b572f120

import Mathlib
import Definitions.hex_57.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PullRigIsSymmetric
import Definitions.hex_c2.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemUnitaryGroupIffIsIsometry
import Definitions.hex_17.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KTrivOfUnimodular
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLeftInverse
import Definitions.hex_bf.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaCubIsPullCubical
import Theorems.hex_5b.hex_b6.Thm_GlobalTheory_HomComb_pGen_combIso
import Theorems.hex_a9.hex_2c.Thm_GlobalTheory_HomComb_pMaps_combIso
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_79.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cubeMap_comp_proj_three
import Theorems.hex_11.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_hom_ext_triple
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Serre GlobalTheory.CechPic GlobalTheory.HermTensorLB GlobalTheory.HomComb
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.HomComb
open ReciprocityTheory.ChartRestriction.G.Out
variable {S S' : Scheme.{0}} {G A : Over S} {G' A' : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj A] [IsCommMonObj A]
  [GrpObj G'] [IsCommMonObj G'] [GrpObj A'] [IsCommMonObj A'] {J : Type} [Fintype J]
namespace GlobalTheory.HomComb
theorem _root_.solution (m : CubeMap G' G) (n : CubeMap A' A) (he : n.e = m.e) (u : J → (A ⟶ G))
    [∀ i, IsMonHom (u i)] (u' : J → (A' ⟶ G')) [∀ i, IsMonHom (u' i)] (δ : J → ℤ)
    (hu : ∀ i, (u' i).left ≫ m.F = n.F ≫ (u i).left) {L : RigLB G} {L' : RigLB G'} {c : CubicalStr G L}
    {c' : CubicalStr G' L'} (H : m.IsPullCubical c' c) : n.IsPullCubical (combCub u' δ c') (combCub u δ c) := by
  obtain ⟨w, hw, hr, ht⟩ := H
  refine ⟨combIso hu δ w, (isGen_iff _).2 (pGen_combIso hu δ ((isGen_iff _).1 hw)), ?_, ?_⟩
  · refine (maps_iff _ _ (fun _ => eSec A) _ _ (combRig u δ L).rig n.e _ (rigPull_le _ _ n.e_comm _) (fun _ => rfl)).2 ?_
    exact pMaps_combIso hu δ
      ((maps_iff _ _ (fun _ => eSec G) _ _ L.rig m.e _ (rigPull_le _ _ m.e_comm _) (fun _ => rfl)).1 hr)
      (fun _ => n.e_comm) (fun i _ => (CubeMap.ofHom (u' i)).e_comm) (fun i _ => (CubeMap.ofHom (u i)).e_comm)
      (fun i => (Category.comp_id _).trans (he.trans (Category.id_comp _).symm))
  · refine (maps_iff _ _ (thφ A (x3 A)) _ _ (combCub u δ c).t n.F3 _ (n.theta_le _) (fun _ => rfl)).2 ?_
    refine pMaps_combIso hu δ
      ((maps_iff _ _ (thφ G (x3 G)) _ _ c.t m.F3 _ (m.theta_le _) (fun _ => rfl)).1 ht)
      (fun I => n.psum_comm I.down) (fun i I => (CubeMap.ofHom (u' i)).psum_comm I.down)
      (fun i I => (CubeMap.ofHom (u i)).psum_comm I.down) (fun i => hom_ext_triple _ fun l => ?_)
    rw [Category.assoc, cubeMap_comp_proj_three, ← Category.assoc, cubeMap_comp_proj_three, Category.assoc, Category.assoc, cubeMap_comp_proj_three,
      ← Category.assoc (CubeMap.ofHom (u' i)).F3, cubeMap_comp_proj_three, Category.assoc]
    exact congrArg _ (hu i).symm
end GlobalTheory.HomComb
