-- Prove2me | solution 1 for GlobalTheory.TorusInvariance.exists_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:16:34.219542+00:00
-- url     : https://prove2.me/submissions/a2daed17-44a9-4c23-a268-45a582c83a95

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TripleProductPointCompProjection
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.TorusInvariance
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.TorusInvariance
theorem _root_.solution {E B B' P : Scheme.{0}} {M : LB B} {M' : LB B'} (hM : M.IsLB) (hM' : M'.IsLB)
    {F : E ⟶ B} {F' : E ⟶ B'} (u : LB.Iso (M'.pull F') (M.pull F)) (hu : u.IsGen) (m s : P ⟶ E)
    (h : m ≫ F = s ≫ F) (h' : m ≫ F' = s ≫ F') :
    ∃ ρ : Γ(P, ⊤)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ P) (z : Z) (j : M.ι) (j' : M'.ι),
      F (s (r z)) ∈ M.U j → F' (s (r z)) ∈ M'.U j' →
      gw u (r ≫ m) z j (fun _ => j') = gm r z ⊤ ρ * gw u (r ≫ s) z j (fun _ => j') := by
  have pg := (isGen_iff u).1 hu
  have pt : ∀ x : P, F (m x) = F (s x) := fun x => congrArg (fun g => g x) h
  have pt' : ∀ x : P, F' (m x) = F' (s x) := fun x => congrArg (fun g => g x) h'
  have gp : ∀ {Z : Scheme.{0}} (f : Z ⟶ E) (z : Z) (k k' : M'.ι), F' (f z) ∈ M'.U k → F' (f z) ∈ M'.U k' →
      gm f z ((M'.pull F').U (fun _ => k) ⊓ (M'.pull F').U (fun _ => k'))
        ((M'.pull F').g (fun _ => k) (fun _ => k')) = gm (f ≫ F') z _ (M'.g k k') := by
    intro Z f z k k' hk hk'
    have hp : f z ∈ (M'.pull F').U (fun _ => k) ⊓ (M'.pull F').U (fun _ => k') :=
      ⟨mem_pull.2 hk, mem_pull.2 hk'⟩
    show gm f z _ (∏ _k : PUnit, (res _ (pullU F' _ (M'.g k k'))) ^ (1 : ℤ)) = _
    rw [Fintype.prod_unique, zpow_one]
    exact (gm_res f z _ hp _).trans (gm_pull f F' z (M'.U k ⊓ M'.U k') ⟨hk, hk'⟩ _)
  obtain ⟨W, hW⟩ : ∃ W : M.ι × M'.ι → P.Opens, ∀ p x, x ∈ W p ↔ F (s x) ∈ M.U p.1 ∧ F' (s x) ∈ M'.U p.2 :=
    ⟨fun p => s ⁻¹ᵁ (F ⁻¹ᵁ M.U p.1) ⊓ s ⁻¹ᵁ (F' ⁻¹ᵁ M'.U p.2), fun _ _ => Iff.rfl⟩
  have l₁ : ∀ p, W p ≤ m ⁻¹ᵁ ((M.pull F).U (fun _ => p.1) ⊓ (M'.pull F').U (fun _ => p.2)) := fun p x hx =>
    ⟨mem_pull.2 ((pt x).symm ▸ ((hW p x).1 hx).1), mem_pull.2 ((pt' x).symm ▸ ((hW p x).1 hx).2)⟩
  have l₂ : ∀ p, W p ≤ s ⁻¹ᵁ ((M.pull F).U (fun _ => p.1) ⊓ (M'.pull F').U (fun _ => p.2)) := fun p x hx =>
    ⟨mem_pull.2 ((hW p x).1 hx).1, mem_pull.2 ((hW p x).1 hx).2⟩
  obtain ⟨a, ha⟩ : ∃ a : ∀ p, Γ(P, W p)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ P) (z : Z) p, r z ∈ W p →
      gm r z (W p) (a p) = gw u (r ≫ m) z p.1 (fun _ => p.2) * (gw u (r ≫ s) z p.1 (fun _ => p.2))⁻¹ :=
    ⟨fun p => res (l₁ p) (pullU m _ (u.s (fun _ => p.1, fun _ => p.2))) *
      (res (l₂ p) (pullU s _ (u.s (fun _ => p.1, fun _ => p.2))))⁻¹, fun Z r z p hz =>
      (map_mul _ _ _).trans (congrArg₂ (· * ·)
        ((gm_res r z (l₁ p) hz _).trans (gm_pull r m z _ (l₁ p hz) _)) ((map_inv _ _).trans (congrArg (·⁻¹)
          ((gm_res r z (l₂ p) hz _).trans (gm_pull r s z _ (l₂ p hz) _)))))⟩
  obtain ⟨ρ, hρ⟩ := glue_unit ⊤ W (fun _ => le_top) (fun x _ => by
      obtain ⟨j, hj⟩ := exists_chart hM (F (s x))
      obtain ⟨j', hj'⟩ := exists_chart hM' (F' (s x))
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨(j, j'), (hW _ x).2 ⟨hj, hj'⟩⟩) a (fun p q x hx => by
      have k₁ := (hW p x).1 hx.1
      have k₂ := (hW q x).1 hx.2
      rw [ha _ _ x p hx.1, ha _ _ x q hx.2, Category.id_comp, Category.id_comp,
        pg _ m x p.1 q.1 (fun _ => p.2) (fun _ => q.2) ((pt x).symm ▸ k₁.1) ((pt x).symm ▸ k₂.1)
          (mem_pull.2 ((pt' x).symm ▸ k₁.2)) (mem_pull.2 ((pt' x).symm ▸ k₂.2)),
        pg _ s x p.1 q.1 (fun _ => p.2) (fun _ => q.2) k₁.1 k₂.1 (mem_pull.2 k₁.2) (mem_pull.2 k₂.2),
        gp m x _ _ ((pt' x).symm ▸ k₁.2) ((pt' x).symm ▸ k₂.2), gp s x _ _ k₁.2 k₂.2, h, h', mul_inv,
        _root_.mul_mul_mul_comm, mul_inv_cancel, _root_.one_mul])
  refine ⟨ρ, fun Z r z j j' hj hj' => ?_⟩
  have hz : r z ∈ W (j, j') := (hW _ _).2 ⟨hj, hj'⟩
  have := (gm_res r z le_top hz ρ).symm.trans ((congrArg (gm r z (W (j, j'))) (hρ (j, j'))).trans (ha Z r z _ hz))
  rw [this, inv_mul_cancel_right]
end GlobalTheory.TorusInvariance
