-- Prove2me | Definitions.hex_8a.hex_46.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStab
-- name    : Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStab
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:57:24.174148+00:00
-- url     : https://prove2.me/theorems/8a463c98-3320-585c-bc1b-2beabc724dca
-- title:
--   Class Count Stab
-- statement:
--   Definitions and structural lemmas for Class Count Stab, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountStab.lean

import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_40.hex_22.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralClass
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_7d.Thm_Formalism_UG_P_UG_inclusion_injective
import Theorems.hex_63.hex_17.Thm_Formalism_UG_P_global_lattice_equiv_holds
import Theorems.hex_74.hex_fe.Thm_Formalism_UG_P_hermitian_correspondence_surjective_holds
import Theorems.hex_33.hex_ec.Thm_Formalism_UG_P_hermitian_lattice_correspondence_holds
import Theorems.hex_25.hex_5a.Thm_Formalism_UG_P_integral_adele_approximation_holds
import Theorems.hex_f1.hex_44.Thm_Formalism_UG_P_rational_points_le_holds
import Theorems.hex_cc.hex_32.Thm_Formalism_UG_P_span_recovery_of_integral_adelic_approx
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_3d.hex_e0.Thm_P2M_Formalism_UG_P_glEquiv_apply__d9aedd7a5d31
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
namespace Formalism.MainNotions.Gaps.CC.Stab
open Formalism.UG Formalism.UG.CS
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
abbrev GamA (σ : E →ₐ[F] E) (J : Matrix n n E) : Subgroup (UPts σ J (FiniteAdeleRing (𝓞 F) F)) :=
  (ratPts σ J (FiniteAdeleRing (𝓞 F) F)).subgroupOf (UPts σ J (FiniteAdeleRing (𝓞 F) F))
abbrev KA (σ : E →ₐ[F] E) (J : Matrix n n E) (Λ : Submodule (𝓞 E) (n → E)) :
    Subgroup (UPts σ J (FiniteAdeleRing (𝓞 F) F)) :=
  (levelAfL σ J Λ).subgroupOf (UPts σ J (FiniteAdeleRing (𝓞 F) F))
abbrev bcA (γ : GL n E) : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F) :=
  bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ
abbrev latA (Λ : Submodule (𝓞 E) (n → E)) :
    Submodule (tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F))
      (n → E ⊗[F] FiniteAdeleRing (𝓞 F) F) :=
  latS (F := F) (FiniteAdeleRing (𝓞 F) F)
    (tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) Λ
theorem exists_place_two : ∃ v : HeightOneSpectrum (𝓞 F), ((2 : ℕ) : 𝓞 F) ∈ v.asIdeal := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have hpZ : Prime ((2 : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 hp
  obtain ⟨Q, hQ, hov⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F)
    (Ideal.span {((2 : ℕ) : ℤ)})
  have hmem : ((2 : ℕ) : 𝓞 F) ∈ Q := by
    have : ((2 : ℕ) : ℤ) ∈ Q.under ℤ := by rw [← hov.over]; exact Ideal.mem_span_singleton_self _
    simpa using this
  refine ⟨⟨Q, hQ.isPrime, ?_⟩, hmem⟩
  rintro rfl
  have : ((2 : ℕ) : 𝓞 F) = 0 := by simpa using hmem
  exact hp.ne_zero (by exact_mod_cast this)
instance finiteAdeleRing_nontrivial : Nontrivial (FiniteAdeleRing (𝓞 F) F) := by
  obtain ⟨v, -⟩ := exists_place_two (F := F)
  exact (evalV F v).toRingHom.domain_nontrivial
theorem glEquiv_one : glEquiv (1 : GL n E) = LinearEquiv.refl E (n → E) := by
  ext x i
  rw [Formalism.UG.P.glEquiv_apply']
  simp
theorem gmap_refl (M : Submodule (𝓞 E) (n → E)) :
    Formalism.HermitianLatticesTheory.gmap (LinearEquiv.refl E (n → E)) M = M := by
  ext x
  simp [Formalism.HermitianLatticesTheory.gmap]
theorem glEquiv_injective : Function.Injective (glEquiv (K := E) (n := n)) := by
  intro a b hab
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Formalism.UG.P.glEquiv_apply', ← Formalism.UG.P.glEquiv_apply', hab]
theorem globLat_left (Λ : Submodule (𝓞 E) (n → E)) (γ : GL n E)
    (g : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) :
    globLat (bcA γ * g) Λ = Formalism.HermitianLatticesTheory.gmap (glEquiv γ) (globLat g Λ) := by
  have := Formalism.UG.P.global_lattice_equiv_holds F E n Λ γ g 1 (one_mem _)
  rwa [mul_one] at this
theorem globLat_right (Λ : Submodule (𝓞 E) (n → E))
    (g k : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (hk : k ∈ stabGL (latA (F := F) Λ)) :
    globLat (g * k) Λ = globLat g Λ := by
  have := Formalism.UG.P.global_lattice_equiv_holds F E n Λ 1 g k hk
  rwa [map_one, one_mul, glEquiv_one, gmap_refl] at this
theorem stab_of_globLat_eq (Λ : Submodule (𝓞 E) (n → E)) (hΛ : Submodule.IsLattice E Λ)
    (g g' : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (h : globLat g Λ = globLat g' Λ) :
    g'⁻¹ * g ∈ stabGL (latA (F := F) Λ) := by
  have hfin : Module.Finite (𝓞 E) Λ := Module.Finite.iff_fg.2 hΛ.fg
  have hSR := Formalism.UG.P.span_recovery_of_integral_adelic_approx Formalism.UG.P.integral_adele_approximation_holds F E n Λ hfin hΛ.span_eq_top
  intro x
  have h1 := hSR g ((g : Matrix n n _) *ᵥ x)
  have h2 := hSR g' ((g : Matrix n n _) *ᵥ x)
  rw [h] at h1
  have h3 := h1.symm.trans h2
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, Matrix.one_mulVec] at h3
  exact h3
theorem stab_iff (Λ : Submodule (𝓞 E) (n → E)) (hΛ : Submodule.IsLattice E Λ) (γ : GL n E)
    (g : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) :
    g⁻¹ * bcA γ * g ∈ stabGL (latA (F := F) Λ) ↔
      Formalism.HermitianLatticesTheory.gmap (glEquiv γ) (globLat g Λ) = globLat g Λ := by
  constructor
  · intro hk
    rw [← globLat_left, ← globLat_right Λ g _ hk]
    congr 1
    group
  · intro hM
    rw [← globLat_left] at hM
    have := inv_mem (stab_of_globLat_eq Λ hΛ _ _ hM.symm)
    convert this using 1
    group
section Herm
variable [StarRing E] (σ : E →ₐ[F] E) (hσ : ∀ e, σ e = star e)
  (h : (n → E) →ₗ⋆[E] (n → E) →ₗ[E] E)
include hσ in
theorem sig_eq : (σ : E →+* E) = starRingEnd E := by
  ext e
  exact hσ e
include hσ in
theorem mem_UJ_iff (γ : GL n E) : γ ∈ UJ (σ : E →+* E) (Formalism.UG.gram h) ↔ glEquiv γ ∈ Formalism.HermitianLatticesTheory.isom h := by
  rw [sig_eq σ hσ]
  exact Formalism.UG.P.hermitian_lattice_correspondence_holds E n h γ
def autMat (M : Submodule (𝓞 E) (n → E)) : Set (GL n E) :=
  {γ | γ ∈ UJ (σ : E →+* E) (Formalism.UG.gram h) ∧ Formalism.HermitianLatticesTheory.gmap (glEquiv γ) M = M}
include hσ in
theorem autMat_bij (M : Submodule (𝓞 E) (n → E)) :
    Function.Bijective (fun γ : autMat σ h M =>
      (⟨glEquiv γ.1, (mem_UJ_iff σ hσ h γ.1).1 γ.2.1, γ.2.2⟩ : Formalism.ThetaLiftIndependence.autL h M)) := by
  constructor
  · intro a b hab
    exact Subtype.ext (glEquiv_injective (congrArg Subtype.val hab))
  · rintro ⟨u, hu, huM⟩
    obtain ⟨γ, rfl⟩ := Formalism.UG.P.hermitian_correspondence_surjective_holds E n h u hu
    exact ⟨⟨γ, (mem_UJ_iff σ hσ h γ).2 hu, huM⟩, rfl⟩
theorem bcA_mem_UPts (J : Matrix n n E) (γ : GL n E) (hγ : γ ∈ UJ (σ : E →+* E) J) :
    bcA γ ∈ UPts σ J (FiniteAdeleRing (𝓞 F) F) :=
  Formalism.UG.P.rational_points_le_holds F E n σ J (FiniteAdeleRing (𝓞 F) F) ⟨γ, hγ, rfl⟩
def ratPt (J : Matrix n n E) (γ : GL n E) (hγ : γ ∈ UJ (σ : E →+* E) J) : GamA (F := F) σ J :=
  ⟨⟨bcA γ, bcA_mem_UPts σ J γ hγ⟩, Subgroup.mem_subgroupOf.2 ⟨γ, hγ, rfl⟩⟩
theorem ratPt_mem_stabAt (J : Matrix n n E) (Λ : Submodule (𝓞 E) (n → E))
    (hΛ : Submodule.IsLattice E Λ) (g : UPts σ J (FiniteAdeleRing (𝓞 F) F)) (γ : GL n E)
    (hγ : γ ∈ UJ (σ : E →+* E) J) :
    ratPt σ J γ hγ ∈ stabAt (GamA σ J) (KA σ J Λ) g ↔
      Formalism.HermitianLatticesTheory.gmap (glEquiv γ) (globLat (g : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) Λ) =
        globLat (g : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) Λ := by
  rw [← stab_iff Λ hΛ]
  constructor
  · intro hm
    have hm' : (g⁻¹ * ((ratPt σ J γ hγ : GamA σ J) : UPts σ J (FiniteAdeleRing (𝓞 F) F)) * g) ∈ KA σ J Λ := hm
    have hm2 : ((g⁻¹ * ((ratPt σ J γ hγ : GamA σ J) : UPts σ J (FiniteAdeleRing (𝓞 F) F)) * g :
        UPts σ J (FiniteAdeleRing (𝓞 F) F)) : GL n _) ∈ levelAfL σ J Λ := Subgroup.mem_subgroupOf.1 hm'
    exact hm2.2
  · intro hm
    show (g⁻¹ * ((ratPt σ J γ hγ : GamA σ J) : UPts σ J (FiniteAdeleRing (𝓞 F) F)) * g) ∈ KA σ J Λ
    refine Subgroup.mem_subgroupOf.2 ?_
    exact Subgroup.mem_inf.2 ⟨(g⁻¹ * ((ratPt σ J γ hγ : GamA σ J) : UPts σ J (FiniteAdeleRing (𝓞 F) F)) * g).2, hm⟩
theorem stabMat_bij (Λ : Submodule (𝓞 E) (n → E)) (hΛ : Submodule.IsLattice E Λ)
    (g : UPts σ (Formalism.UG.gram h) (FiniteAdeleRing (𝓞 F) F)) :
    Function.Bijective (fun γ : autMat σ h (globLat (g : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) Λ) =>
      (⟨ratPt σ (Formalism.UG.gram h) γ.1 γ.2.1, (ratPt_mem_stabAt σ (Formalism.UG.gram h) Λ hΛ g γ.1 γ.2.1).2 γ.2.2⟩ :
        stabAt (GamA σ (Formalism.UG.gram h)) (KA σ (Formalism.UG.gram h) Λ) g)) := by
  constructor
  · intro a b hab
    have h1 : bcA (F := F) a.1 = bcA b.1 :=
      congrArg (fun x : stabAt (GamA σ (Formalism.UG.gram h)) (KA σ (Formalism.UG.gram h) Λ) g =>
        ((x.1.1 : UPts σ (Formalism.UG.gram h) (FiniteAdeleRing (𝓞 F) F)) :
          GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F))) hab
    exact Subtype.ext (Formalism.UG.P.UG_inclusion_injective F E n (FiniteAdeleRing (𝓞 F) F) inferInstance h1)
  · rintro ⟨⟨⟨x, hxU⟩, hxΓ⟩, hx⟩
    obtain ⟨γ, hγ, hγx⟩ := Subgroup.mem_subgroupOf.1 hxΓ
    have hγx' : bcA γ = x := hγx
    subst hγx'
    exact ⟨⟨γ, hγ, (ratPt_mem_stabAt σ (Formalism.UG.gram h) Λ hΛ g γ hγ).1 hx⟩, rfl⟩
def stabEquiv (Λ : Submodule (𝓞 E) (n → E)) (hΛ : Submodule.IsLattice E Λ)
    (g : UPts σ (Formalism.UG.gram h) (FiniteAdeleRing (𝓞 F) F)) :
    stabAt (GamA σ (Formalism.UG.gram h)) (KA σ (Formalism.UG.gram h) Λ) g ≃
      Formalism.ThetaLiftIndependence.autL h (globLat (g : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) Λ) :=
  (Equiv.ofBijective _ (stabMat_bij σ h Λ hΛ g)).symm.trans (Equiv.ofBijective _ (autMat_bij σ hσ h _))
section Mass
variable (hsymm : h.IsSymm) (hpos : ∀ x : n → E, x ≠ 0 → 0 < Algebra.trace ℚ E (h x x))
  (Λ : Submodule (𝓞 E) (n → E)) (hΛ : Submodule.IsLattice E Λ)
  (hIn : ∀ g ∈ UPts σ (Formalism.UG.gram h) (FiniteAdeleRing (𝓞 F) F), globLat g Λ ∈ Formalism.HermitianLatticesTheory.genus h Λ)
  (hSurj : ∀ M ∈ Formalism.HermitianLatticesTheory.genus h Λ, ∃ g ∈ UPts σ (Formalism.UG.gram h) (FiniteAdeleRing (𝓞 F) F), globLat g Λ = M)
end Mass
end Herm
section Std
open Formalism.MainNotions.StandardLattice
variable {k : ℕ} [StarRing E] (σ : E →ₐ[F] E) (hσ : ∀ e, σ e = star e)
variable (hc : ∀ (φ : E →+* ℂ) (a : E), φ (star a) = starRingEnd ℂ (φ a))
end Std
end Formalism.MainNotions.Gaps.CC.Stab


