-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FreeQuotProof.Nbhd.exists_stable_affine_nbhd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:33:04.669228+00:00
-- url     : https://prove2.me/submissions/7ec6947b-bf33-4176-8ce5-795835b5d059

import Mathlib
import Definitions.hex_a9.hex_d1.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__RegularHypothesesAndConclusion_0659ccbe52365dd5
import Definitions.hex_0c.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HasAffineChartId
import Definitions.hex_70.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FiniteFreeHom
import Definitions.hex_93.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShearIsoActionProjectionStatement
import Definitions.hex_64.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemOrbitSelfStatement
import Definitions.hex_47.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_OrbitTransStatement
import Definitions.hex_0e.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FiniteSetBasicOpenAffineStatement
import Definitions.hex_70.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FiniteFlatLocallyFreeAffineStatement
import Definitions.hex_98.hex_16.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FiniteFreePullbackAffineStatement
import Definitions.hex_b8.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PullbackRestrictOpenStatement
import Definitions.hex_fa.hex_64.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormNotMemPrimeIffStatement
import Definitions.hex_a2.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BasicOpenNormFibreIffStatement
import Definitions.hex_1f.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_OrbitAffineNeighbourhood
import Theorems.hex_29.hex_00.Thm_GlobalTheory_CompanionTheory_FreeQuotProof_Nbhd_mem_orbit_iff
import Theorems.hex_c1.hex_a4.Thm_GlobalTheory_CompanionTheory_FreeQuotProof_Nbhd_orbit_hom
import Theorems.hex_72.hex_a3.Thm_GlobalTheory_CompanionTheory_FreeQuotProof_Nbhd_stable_of_forall
import Theorems.hex_2b.hex_79.Thm_GlobalTheory_CompanionTheory_FreeQuotProof_Nbhd_isFinite_snd
import Theorems.hex_69.hex_e6.Thm_GlobalTheory_CompanionTheory_FreeQuotProof_Nbhd_orbit_finite
import Theorems.hex_d0.hex_b4.Thm_GlobalTheory_CompanionTheory_FreeQuotProof_Nbhd_isOpen_saturated
import Theorems.hex_33.hex_6e.Thm_P2M_GlobalTheory_CompanionTheory_FreeQuotProof_Nbhd_mem_basicOpen_appLE__4248575e4e0d
import Theorems.hex_8e.hex_88.Thm_GlobalTheory_CompanionTheory_FreeQuotProof_Nbhd_exists_norm
import Theorems.hex_b1.hex_d8.Thm_GlobalTheory_T_finite_flat_locally_free_affine
import Theorems.hex_b2.hex_b7.Thm_GlobalTheory_T_finite_free_pullback_affine
import Theorems.hex_1d.hex_39.Thm_GlobalTheory_T_finite_set_basic_open_affine
import Theorems.hex_0b.hex_b1.Thm_GlobalTheory_T_mem_orbit_trans
import Theorems.hex_1b.hex_b4.Thm_GlobalTheory_T_pullback_restrict_open
import Theorems.hex_2f.hex_14.Thm_P2M_GlobalTheory_T_mem_orbit_self__314db35a22a4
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.FreeQuotProof GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.FreeQuot
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FreeQuotProof GlobalTheory.CompanionTheory.FreeQuotProof.Nbhd
variable {S : Scheme.{0}} (G X : Over S) [GrpObj G] [ModObj G X]
namespace GlobalTheory.CompanionTheory.FreeQuotProof.Nbhd
theorem _root_.solution : ∀ {S : Scheme.{0}} (G X : Over S) [GrpObj G] [ModObj G X], IsFiniteLocallyFree G.hom → ∀ (x : X.left) (U : X.left.Opens), IsAffineOpen U → orbit G X x ⊆ U → ∃ (V : X.left.Opens) (W : S.Opens), x ∈ V ∧ IsAffineOpen V ∧ IsAffineOpen W ∧ V ≤ X.hom ⁻¹ᵁ W ∧ (γ[G, X] : G ⊗ X ⟶ X).left ⁻¹ᵁ V = (snd G X).left ⁻¹ᵁ V := by
  intro S G X _ _ hG x U hU hxU
  have hfl := hG.1
  have hfl2 := hG.2.1
  have hfl3 := hG.2.2
  obtain ⟨W, hsW, hW, hfree⟩ := GlobalTheory.T.finite_flat_locally_free_affine G.hom (X.hom x)
  have htrans : ∀ {y w : X.left}, y ∈ orbit G X x → w ∈ orbit G X y → w ∈ orbit G X x :=
    fun {y w} => GlobalTheory.T.mem_orbit_trans G X x y w
  let O : X.left.Opens := U ⊓ X.hom ⁻¹ᵁ W
  have hxO : orbit G X x ⊆ O := fun y hy => ⟨hxU hy, by
    show X.hom y ∈ W
    rw [orbit_hom G X hy]; exact hsW⟩
  let V₀ : X.left.Opens := ⟨{y | orbit G X y ⊆ O}, isOpen_saturated hG O⟩
  have hV₀O : V₀ ≤ O := fun y hy => hy (GlobalTheory.T.mem_orbit_self' G X y)
  have hV₀U : V₀ ≤ U := hV₀O.trans inf_le_left
  have hxV₀ : orbit G X x ⊆ V₀ := fun y hy w hw => hxO (htrans hy hw)
  obtain ⟨f, hKf, hfV⟩ := GlobalTheory.T.finite_set_basic_open_affine U V₀ hU hV₀U _ (orbit_finite hG x) hxV₀
  let D : X.left.Opens := X.left.basicOpen f
  have hD : IsAffineOpen D := hU.basicOpen f
  have hDW : D ≤ X.hom ⁻¹ᵁ W := (hfV.trans hV₀O).trans inf_le_right
  have hsq : IsPullback (fst G X).left (snd G X).left G.hom X.hom :=
    IsPullback.of_hasPullback G.hom X.hom
  obtain ⟨h, u, hpb⟩ := GlobalTheory.T.pullback_restrict_open hsq W D hDW
  have := isFinite_snd (X := X) hG
  haveI : IsAffine D.toScheme := hD
  haveI : IsAffine W.toScheme := hW
  haveI : IsAffine (G.hom ⁻¹ᵁ W).toScheme := hW.preimage G.hom
  haveI : IsAffine ((snd G X).left ⁻¹ᵁ D).toScheme := hD.preimage (snd G X).left
  have hfree' := GlobalTheory.T.finite_free_pullback_affine hpb hfree
  let P' : (G ⊗ X).left.Opens := (snd G X).left ⁻¹ᵁ D
  let c : P'.toScheme ⟶ X.left := P'.ι ≫ (γ[G, X] : G ⊗ X ⟶ X).left
  have hc : ⊤ ≤ c ⁻¹ᵁ U := by
    rintro z -
    have hz : (snd G X).left z.1 ∈ D := z.2
    have h1 : (γ[G, X] : G ⊗ X ⟶ X).left z.1 ∈ orbit G X ((snd G X).left z.1) :=
      (mem_orbit_iff G X).2 ⟨z.1, rfl, rfl⟩
    exact (hfV hz h1).1
  obtain ⟨N, hN⟩ := exists_norm ((snd G X).left ∣_ D) hfree' ((c.appLE U ⊤ hc).hom f)
  let V : X.left.Opens := D.ι ''ᵁ (D.toScheme.basicOpen N)
  have hVmem : ∀ y, y ∈ V ↔ y ∈ D ∧ orbit G X y ⊆ D := by
    intro y
    show y ∈ D.ι '' (D.toScheme.basicOpen N : Set D.toScheme) ↔ _
    constructor
    · rintro ⟨y', hy', rfl⟩
      refine ⟨y'.2, fun w hw => ?_⟩
      obtain ⟨z, hz, rfl⟩ := (mem_orbit_iff G X).1 hw
      have hzP : z ∈ P' := by
        show (snd G X).left z ∈ D
        rw [hz]; exact y'.2
      have h1 := (hN y').1 hy' ⟨z, hzP⟩ (Subtype.ext ((morphismRestrict_base_coe _ _ _).trans hz))
      exact (mem_basicOpen_appLE' c U hc f _).1 h1
    · rintro ⟨hyD, ho⟩
      refine ⟨⟨y, hyD⟩, (hN ⟨y, hyD⟩).2 fun z hz => ?_, rfl⟩
      refine (mem_basicOpen_appLE' c U hc f _).2 ?_
      have h2 : (snd G X).left z.1 = y :=
        (morphismRestrict_base_coe _ _ z).symm.trans (congrArg Subtype.val hz)
      exact ho ((mem_orbit_iff G X).2 ⟨z.1, h2, rfl⟩)
  refine ⟨V, W, (hVmem x).2 ⟨hKf (GlobalTheory.T.mem_orbit_self' G X x), fun y hy => hKf hy⟩, ?_, hW, ?_, ?_⟩
  · exact ((isAffineOpen_top D.toScheme).basicOpen N).image_of_isOpenImmersion D.ι
  · exact fun y hy => hDW ((hVmem y).1 hy).1
  · refine stable_of_forall G X V fun y hy w hw => (hVmem w).2 ⟨((hVmem y).1 hy).2 hw, fun t ht => ?_⟩
    exact ((hVmem y).1 hy).2 (GlobalTheory.T.mem_orbit_trans G X y w t hw ht)
end GlobalTheory.CompanionTheory.FreeQuotProof.Nbhd
