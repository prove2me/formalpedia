-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.pack_of_relAmple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:53:44.219053+00:00
-- url     : https://prove2.me/submissions/781b50c0-529a-4c46-9dcc-a178542893b7

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Theorems.hex_be.hex_9e.Thm_GlobalTheory_AmpleLocal_pb_apply
import Theorems.hex_2e.hex_81.Thm_GlobalTheory_AmpleLocal_pb_unit
import Theorems.hex_d5.hex_74.Thm_GlobalTheory_AmpleLocal_stalkMap_gs
import Theorems.hex_64.hex_88.Thm_GlobalTheory_AmpleLocal_cst_apply
import Theorems.hex_ca.hex_26.Thm_GlobalTheory_AmpleLocal_pb_cst
import Theorems.hex_c1.hex_da.Thm_GlobalTheory_AmpleLocal_loc_cst
import Theorems.hex_2d.hex_f2.Thm_GlobalTheory_AmpleLocal_pack_push
import Theorems.hex_5d.hex_99.Thm_GlobalTheory_AmpleLocal_gen_iff
import Theorems.hex_24.hex_64.Thm_GlobalTheory_AmpleLocal_loc_sv
import Theorems.hex_5e.hex_e3.Thm_GlobalTheory_AmpleLocal_ratio_iff
import Theorems.hex_47.hex_ca.Thm_GlobalTheory_AmpleLocal_sc_sv
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_77.hex_3e.Thm_GlobalTheory_AmpleLocal_cst_mem
import Theorems.hex_22.hex_3e.Thm_GlobalTheory_AmpleLocal_gm_const
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AmpleLocal
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.AmpleLocal
theorem _root_.solution {S : Scheme.{0}} (A : Over S) (L : LB A.left) (U : S.Opens) (hU : IsAffineOpen U)
    (U₀ : S.Opens) (H : RelAmple (Over.mk (A.hom ∣_ U₀)) (L.pull (A.hom ⁻¹ᵁ U₀).ι)) (a : Γ(U.toScheme, ⊤))
    (ha : U.toScheme.basicOpen a ≤ U.ι ⁻¹ᵁ U₀) (c : (A.hom ⁻¹ᵁ U).toScheme → L.ι)
    (hc : ∀ z, (A.hom ⁻¹ᵁ U).ι z ∈ L.U (c z)) :
    ∃ W, IsLoc W ⊤ (cst (A.hom ∣_ U) a) ∧ Pack (fun i => (A.hom ⁻¹ᵁ U).ι ⁻¹ᵁ L.U i)
      (fun i z => (gm (A.hom ⁻¹ᵁ U).ι z _ (L.g i (c z))).val) W
      (insert (inv (cst (A.hom ∣_ U) a)) (Set.range (cst (A.hom ∣_ U)))) := by
  have : IsAffine U := hU
  have hle : U.ι ''ᵁ U.toScheme.basicOpen a ≤ U₀ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ha hx
  let V : U₀.toScheme.Opens := U₀.ι ⁻¹ᵁ (U.ι ''ᵁ U.toScheme.basicOpen a)
  have hV : IsAffineOpen V := (((isAffineOpen_top U.toScheme).basicOpen a).image_of_isOpenImmersion
    U.ι).preimage_of_isOpenImmersion U₀.ι (by rwa [Scheme.Opens.opensRange_ι])
  obtain ⟨b, hb⟩ : ∃ b : V.toScheme ⟶ U.toScheme, b ≫ U.ι = V.ι ≫ U₀.ι :=
    ⟨IsOpenImmersion.lift U.ι (V.ι ≫ U₀.ι) (by
      rintro _ ⟨y, rfl⟩
      obtain ⟨x, -, hx⟩ := y.2
      exact ⟨x, hx⟩), IsOpenImmersion.lift_fac _ _ _⟩
  have : IsOpenImmersion (b ≫ U.ι) := by rw [hb]; infer_instance
  have : IsOpenImmersion b := IsOpenImmersion.of_comp b U.ι
  have hb' : b ''ᵁ ⊤ = U.toScheme.basicOpen a := by
    apply U.ι.image_injective
    show U.ι ''ᵁ b ''ᵁ ⊤ = U.ι ''ᵁ _
    rw [← Scheme.Hom.comp_image]
    simp only [hb]
    rw [Scheme.Hom.comp_image, Scheme.Opens.ι_image_top, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_eq_right.2 hle]
  let p₀ := A.hom ∣_ U₀
  let j := (p₀ ⁻¹ᵁ V).ι ≫ (A.hom ⁻¹ᵁ U₀).ι
  have hj : j ≫ A.hom = (p₀ ∣_ V) ≫ b ≫ U.ι := by
    rw [hb, ← Category.assoc, morphismRestrict_ι, Category.assoc, Category.assoc, morphismRestrict_ι]
  obtain ⟨h, hh⟩ : ∃ h : (p₀ ⁻¹ᵁ V).toScheme ⟶ (A.hom ⁻¹ᵁ U).toScheme, h ≫ (A.hom ⁻¹ᵁ U).ι = j :=
    ⟨IsOpenImmersion.lift _ j (by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact (congrArg (fun q => q y ∈ U) hj).mpr (b ((p₀ ∣_ V) y)).2), IsOpenImmersion.lift_fac _ _ _⟩
  have : IsOpenImmersion (h ≫ (A.hom ⁻¹ᵁ U).ι) := by rw [hh]; infer_instance
  have : IsOpenImmersion h := IsOpenImmersion.of_comp h (A.hom ⁻¹ᵁ U).ι
  have e : h ≫ (A.hom ∣_ U) = (p₀ ∣_ V) ≫ b := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hh, hj, Category.assoc]
  have hu : ∀ z, IsUnit (cst (A.hom ∣_ U) a z) ↔ (A.hom ∣_ U) z ∈ U.toScheme.basicOpen a := fun z => by
    rw [← Category.comp_id (A.hom ∣_ U), ← pb_cst, pb_unit, Category.comp_id]
    exact ⟨fun hz => (loc_cst a _).2 ⟨trivial, hz⟩, fun hz => (loc_cst a).unit hz⟩
  refine ⟨h ''ᵁ ⊤, fun z => ⟨?_, fun hz => ?_⟩, pack_push h ?_⟩
  · rintro ⟨y, -, rfl⟩
    refine ⟨trivial, (hu _).2 ?_⟩
    rw [← hb']
    exact ⟨(p₀ ∣_ V) y, trivial, (congrArg (fun q => q y) e).symm⟩
  · have hz := (hu z).1 hz.2
    have e₁ : U.ι ((A.hom ∣_ U) z) = A.hom z.1 := morphismRestrict_base_coe A.hom U z
    have m₀ : z.1 ∈ A.hom ⁻¹ᵁ U₀ := by
      show A.hom z.1 ∈ U₀
      rw [← e₁]; exact ha hz
    have m₁ : (⟨z.1, m₀⟩ : (A.hom ⁻¹ᵁ U₀).toScheme) ∈ p₀ ⁻¹ᵁ V :=
      ⟨_, hz, e₁.trans (morphismRestrict_base_coe A.hom U₀ ⟨z.1, m₀⟩).symm⟩
    exact ⟨⟨_, m₁⟩, trivial, Subtype.ext (congrArg (fun q => q ⟨_, m₁⟩) hh)⟩
  obtain ⟨N, hN, M, s, cov, hs⟩ := H V hV
  choose aff r hr surj using hs
  let P := powOver (Over.mk p₀) (L.pull (A.hom ⁻¹ᵁ U₀).ι) V N
  let κ : L.ι → P.ι := fun i _ _ => i
  have pt : ∀ y, (A.hom ⁻¹ᵁ U).ι (h y) = (A.hom ⁻¹ᵁ U₀).ι ((p₀ ⁻¹ᵁ V).ι y) := fun y => congrArg (fun q => q y) hh
  have hκ : ∀ i, h ⁻¹ᵁ ((A.hom ⁻¹ᵁ U).ι ⁻¹ᵁ L.U i) ≤ P.U (κ i) := fun i y hy =>
    Set.mem_iInter.2 fun _ => mem_pull.2 (show (A.hom ⁻¹ᵁ U₀).ι ((p₀ ⁻¹ᵁ V).ι y) ∈ L.U i from pt y ▸ hy)
  have hγ : ∀ y, y ∈ P.U (κ (c (h y))) := fun y => hκ _ (hc (h y))
  refine Pack.mono (S := Set.range (cst (p₀ ∣_ V))) ⟨N, hN, M, fun i => sv (fun y => κ (c (h y))) (s i),
    fun i => nonzeroLocus (s i), fun i => sc_sv hκ (fun y => hc (h y)) (fun i y hy => ?_) (s i),
    fun i => loc_sv hγ (s i), fun y _ => Opens.mem_iSup.1 (cov.ge trivial), aff, fun i => ?_⟩ ?_
  · have hm : (A.hom ⁻¹ᵁ U).ι (h y) ∈ L.U i ⊓ L.U (c (h y)) := ⟨hy, hc (h y)⟩
    have m₁ : (p₀ ⁻¹ᵁ V).ι y ∈ (L.pull (A.hom ⁻¹ᵁ U₀).ι).U (fun _ => i) :=
      mem_pull.2 ((pt y) ▸ hm.1)
    have m₂ : (p₀ ⁻¹ᵁ V).ι y ∈ (L.pull (A.hom ⁻¹ᵁ U₀).ι).U (fun _ => c (h y)) :=
      mem_pull.2 ((pt y) ▸ hm.2)
    refine (gm_const _ _ N y _ _ m₁ m₂).trans ?_
    refine congrArg (· ^ N) ((congrArg Units.val (gm_pull_g L _ _ y _ _ m₁ m₂)).trans ?_)
    rw [pb_apply, ← gs_unit _ _ _ hm, stalkMap_gs h _ y _ hm, gs_unit _ y _ hm, hh]
  · exact (gen_iff _ (r i) _ _ (fun x y hy => (gs_appLE _ _ _ _ (𝟙 _) y hy x).trans
      (by rw [Category.id_comp, cst_apply]; rfl))
      (fun m => (ratio_iff hγ (s i) (s m) (r i m)).1 (hr i m))).2 (surj i)
  · rintro _ ⟨x, rfl⟩
    exact cst_mem a b hb' _ h _ e x
end GlobalTheory.AmpleLocal
