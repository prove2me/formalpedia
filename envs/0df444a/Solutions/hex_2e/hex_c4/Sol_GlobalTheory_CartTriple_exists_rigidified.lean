-- Prove2me | solution 1 for GlobalTheory.CartTriple.exists_rigidified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:36:29.266471+00:00
-- url     : https://prove2.me/submissions/f1b94227-0e90-4595-b69c-0628e14d7848

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_82.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianSchemeCubicalBundleExistsAndMaps
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_0d.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsPullCubicalOfIso
import Theorems.hex_58.hex_6a.Thm_GlobalTheory_CartTriple_chart_of_val
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_AbPackage_exists_unit_ratio
import Theorems.hex_93.hex_56.Thm_GlobalTheory_CubTransport_exists_pmaps
import Theorems.hex_0e.hex_07.Thm_GlobalTheory_DegPull_exists_pmaps
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
open GlobalTheory GlobalTheory.CM
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CartTriple
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {G' : Over S'} [GrpObj G'] [IsCommMonObj G']
  {f : S' ⟶ S} {F : G'.left ⟶ G.left}
omit [IsCommMonObj G] [IsCommMonObj G']
namespace GlobalTheory.CartTriple
theorem _root_.solution (he : eSec G' ≫ F = f ≫ eSec G) (L : RigLB G) (L' : RigLB G')
    (h : LBIso L'.L (L.L.pull F)) : ∃ w : LB.Iso L'.L (L.L.pull F), PGen w ∧
      PMaps w (K := PUnit) (fun _ => eSec G') (fun _ => eSec G) (fun _ => 1) L'.rig L.rig f := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨ρ, hρ, H⟩ := GlobalTheory.DegPull.exists_pmaps ((isGen_iff w).1 hw) L.isLB L'.isLB (K := PUnit)
    (φ' := fun _ => eSec G') (φ := fun _ => eSec G) (ε := fun _ => 1) f (fun _ => he) L.rig L.rigGen
  obtain ⟨a, ha⟩ := GlobalTheory.AbPackage.exists_unit_ratio L'.isLB (φ := fun _ : PUnit => eSec G') (ε := fun _ => 1)
    hρ L'.rigGen
  let b : Γ(G'.left, ⊤)ˣ := pullU G'.hom ⊤ a
  refine ⟨GlobalTheory.UU.scaleGen b w, (isGen_iff _).1 (GlobalTheory.UU.scaleGen_isGen b hw), fun Z r z p q hp hq => ?_⟩
  have hs : eSec G' ≫ G'.hom = 𝟙 _ := Over.w η[G']
  have e : gw (GlobalTheory.UU.scaleGen b w) (r ≫ eSec G') z (p PUnit.unit) (q PUnit.unit) =
      gm r z ⊤ a * gw w (r ≫ eSec G') z (p PUnit.unit) (q PUnit.unit) := by
    have hm : (r ≫ eSec G') z ∈ (L.L.pull F).U (fun _ => p PUnit.unit) ⊓ L'.L.U (q PUnit.unit) :=
      ⟨mem_pull.2 (hp PUnit.unit), hq PUnit.unit⟩
    refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ((gm_res _ z le_top hm b).trans
      ((gm_pull (r ≫ eSec G') G'.hom z ⊤ trivial a).trans ?_)) rfl)
    rw [Category.assoc, hs]
    exact congrArg (fun g => gm g z ⊤ a) (Category.comp_id r)
  have e₂ := chart_of_val L'.isLB (φ := fun _ : PUnit => eSec G') (ε := fun _ => 1) hρ L'.rigGen r z _
    (ha Z r z) q (Set.mem_iInter.2 hq)
  refine (H Z r z p q hp hq).trans ((congrArg (_ * ·) e₂).trans ?_)
  rw [Fintype.prod_unique, Fintype.prod_unique, zpow_one, zpow_one, ← _root_.mul_assoc]
  exact congrArg (· * _) ((mul_comm _ _).trans e.symm)
end GlobalTheory.CartTriple
