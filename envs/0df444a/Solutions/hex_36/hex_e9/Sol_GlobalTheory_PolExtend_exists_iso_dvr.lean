-- Prove2me | solution 1 for GlobalTheory.PolExtend.exists_iso_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:53:43.649298+00:00
-- url     : https://prove2.me/submissions/d9cc4d42-322a-4bc4-991b-f9adac35443e

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_dd.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldIntegralClosurePadicInt
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolAVIsoExtendsOfIsIntegrallyClosed
import Theorems.hex_f0.hex_95.Thm_GlobalTheory_Algebraise_gm_pull_g
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_f3.hex_48.Thm_GlobalTheory_DvrModel_existsUnique_isUnit_appLE_eq
import Theorems.hex_05.hex_59.Thm_GlobalTheory_GenericExtend_gm_res_pullU
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_b8.hex_93.Thm_GlobalTheory_isIntegral_of_geometricallyIntegral
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_b2.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div_g
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.PolExtend
open GlobalTheory.Algebraise GlobalTheory.SectionRingIso GlobalTheory.GenericExtend TopologicalSpace
namespace GlobalTheory.PolExtend
theorem _root_.solution {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K] {X X' Q H Z : Scheme.{0}}
    {f : H ⟶ Spec (.of V)} [Smooth f] [GeometricallyIntegral f] {k : Z ⟶ H} {fK : Z ⟶ Spec (.of K)}
    (hK : IsPullback k fK f (Spec.map (CommRingCat.ofHom (algebraMap V K))))
    {L : LB X} {L' : LB X'} (hL : L.IsLB) (hL' : L'.IsLB) {G : H ⟶ X} {φ : H ⟶ X'} {g : Q ⟶ X} {J : Q ⟶ X'}
    (v : LB.Iso (L'.pull J) (L.pull g)) (hv : v.IsGen) {ψ : Z ⟶ Q} (hg : ψ ≫ g = k ≫ G) (hJ : ψ ≫ J = k ≫ φ)
    {eV : Spec (.of V) ⟶ H} (heV : eV ≫ f = 𝟙 _) {eK : Spec (.of K) ⟶ Z}
    (heK : eK ≫ k = Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ eV)
    {j₀ : L.ι} {j₀' : L'.ι} (h₀ : ∀ t, G (eV t) ∈ L.U j₀) (h₀' : ∀ t, φ (eV t) ∈ L'.U j₀')
    (hn : ∀ z, gw v (eK ≫ ψ) z j₀ (fun _ => j₀') = 1) :
    ∃ u : LB.Iso (L'.pull φ) (L.pull G), u.IsGen ∧ ∀ (T : Scheme.{0}) (r : T ⟶ Z) (z : T) (j : L.ι) (j' : L'.ι),
      G (k (r z)) ∈ L.U j → φ (k (r z)) ∈ L'.U j' →
        gw u (r ≫ k) z j (fun _ => j') = gw v (r ≫ ψ) z j (fun _ => j') := by
  have hs := IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue V)))
  have := DvrModel.isIntegral_of_geometricallyIntegral hK
  have := DvrModel.isIntegral_of_geometricallyIntegral hs
  let N : LB H := LB.div (L.pull G) (L'.pull φ)
  have hN : N.IsLB := LB.isLB_div (LB.isLB_pull hL G) (LB.isLB_pull hL' φ)
  have e₁ : ∀ z, g (ψ z) = G (k z) := fun z => by
    rw [← Scheme.Hom.comp_apply, hg, Scheme.Hom.comp_apply]
  have e₂ : ∀ z, J (ψ z) = φ (k z) := fun z => by
    rw [← Scheme.Hom.comp_apply, hJ, Scheme.Hom.comp_apply]
  have hW : ∀ a : N.ι, k ⁻¹ᵁ N.U a ≤ ψ ⁻¹ᵁ ((L.pull g).U a.1 ⊓ (L'.pull J).U a.2) := fun a z hz =>
    ⟨mem_pull.2 (e₁ z ▸ mem_pull.1 hz.1), mem_pull.2 (e₂ z ▸ mem_pull.1 hz.2)⟩
  let τ : ∀ a : N.ι, Γ(Z, k ⁻¹ᵁ N.U a)ˣ := fun a => res (hW a) (pullU ψ _ (v.s a))
  have hτ : ∀ (T : Scheme.{0}) (r : T ⟶ Z) (z : T) (a : N.ι), k (r z) ∈ N.U a →
      gm r z _ (τ a) = gw v (r ≫ ψ) z (a.1 PUnit.unit) (fun _ => a.2 PUnit.unit) := fun T r z a ha =>
    gm_res_pullU r ψ z (hW a) ha _
  have hc : ∀ a b : N.ι, res (inf_le_left : k ⁻¹ᵁ N.U a ⊓ k ⁻¹ᵁ N.U b ≤ _) (τ a) =
      res (le_rfl : k ⁻¹ᵁ N.U a ⊓ k ⁻¹ᵁ N.U b ≤ k ⁻¹ᵁ (N.U a ⊓ N.U b)) (pullU k _ (N.g a b)) *
        res (inf_le_right : k ⁻¹ᵁ N.U a ⊓ k ⁻¹ᵁ N.U b ≤ _) (τ b) := fun a b => unit_ext fun z hz => by
    have a₁ := mem_pull.1 hz.1.1
    have a₂ := mem_pull.1 hz.1.2
    have b₁ := mem_pull.1 hz.2.1
    have b₂ := mem_pull.1 hz.2.2
    have h₁ := gm_div_g (L' := L'.pull φ) (F := G) (𝟙 Z ≫ k) z _ _ (fun _ => a.2 PUnit.unit)
      (fun _ => b.2 PUnit.unit) a₁ b₁ hz.1.2 hz.2.2
    have h₂ := (isGen_iff v).1 hv Z (𝟙 Z ≫ ψ) z (a.1 PUnit.unit) (b.1 PUnit.unit) (fun _ => a.2 PUnit.unit)
      (fun _ => b.2 PUnit.unit) ((e₁ z).symm ▸ a₁) ((e₁ z).symm ▸ b₁) (mem_pull.2 ((e₂ z).symm ▸ a₂))
      (mem_pull.2 ((e₂ z).symm ▸ b₂))
    rw [gm_pull_g φ (𝟙 Z ≫ k) z a₂ b₂] at h₁
    rw [gm_pull_g J (𝟙 Z ≫ ψ) z ((e₂ z).symm ▸ a₂) ((e₂ z).symm ▸ b₂), Category.assoc, Category.assoc, hg, hJ,
      ← Category.assoc, ← Category.assoc, ← h₁] at h₂
    rw [map_mul, gm_res _ z inf_le_left hz, gm_res _ z inf_le_right hz, hτ _ (𝟙 Z) z a hz.1, hτ _ (𝟙 Z) z b hz.2]
    exact h₂.trans (congrArg (· * _) (gm_res_pullU (𝟙 Z) k z (V := N.U a ⊓ N.U b)
      (A := k ⁻¹ᵁ N.U a ⊓ k ⁻¹ᵁ N.U b) le_rfl hz _).symm)
  have hA : (⊤ : (Spec (.of V)).Opens) ≤ eV ⁻¹ᵁ N.U (fun _ => j₀, fun _ => j₀') :=
    fun t _ => ⟨mem_pull.2 (h₀ t), mem_pull.2 (h₀' t)⟩
  have hA' : Spec.map (CommRingCat.ofHom (algebraMap V K)) ⁻¹ᵁ ⊤ ≤
      eK ⁻¹ᵁ k ⁻¹ᵁ N.U (fun _ => j₀, fun _ => j₀') := by
    rw [← Scheme.Hom.comp_preimage eK, heK]
    exact (Spec.map (CommRingCat.ofHom (algebraMap V K))).preimage_mono hA
  have hu : res le_rfl (pullU (Spec.map (CommRingCat.ofHom (algebraMap V K))) ⊤ 1) =
      res hA' (pullU eK _ (τ (fun _ => j₀, fun _ => j₀'))) := by
    refine unit_ext fun z hz => ?_
    rw [map_one, map_one, map_one, gm_res_pullU (𝟙 _) eK z hA' hz, Category.id_comp, hτ _ eK z _ (hA' hz)]
    exact (hn z).symm
  obtain ⟨s, ⟨hsu, hsc, hsr⟩, -⟩ := DvrModel.existsUnique_isUnit_appLE_eq hK hs
    (U := N.U) (g := fun a b => (N.g a b).val) (W := fun a => k ⁻¹ᵁ N.U a) (fun _ => rfl)
    (fun x => exists_chart hN x) (fun a b => Units.isUnit _) (r := fun a => (τ a).val)
    (fun a b => congrArg Units.val (hc a b)) (fun a => Units.isUnit _) heV heK
    (a₀ := (fun _ => j₀, fun _ => j₀')) (A := ⊤) trivial hA rfl hA' isUnit_one (congrArg Units.val hu)
  refine ⟨⟨fun a => (hsu a).unit⟩, fun a b => Units.ext (hsc a b), fun T r z j j' hj hj' => ?_⟩
  have hm : k (r z) ∈ N.U (fun _ => j, fun _ => j') := ⟨mem_pull.2 hj, mem_pull.2 hj'⟩
  have : res le_rfl (pullU k _ (hsu (fun _ => j, fun _ => j')).unit) = τ (fun _ => j, fun _ => j') :=
    Units.ext (hsr _)
  rw [← hτ T r z _ hm, ← this]
  exact (gm_res_pullU r k z (V := N.U (fun _ => j, fun _ => j')) le_rfl hm _).symm
end GlobalTheory.PolExtend
