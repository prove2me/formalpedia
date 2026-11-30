-- Prove2me | Definitions.hex_93.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_SgMemUnipB
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_SgMemUnipB
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:13:29.293962+00:00
-- url     : https://prove2.me/theorems/938edc3f-6993-5522-b252-917e2cf3b5bd
-- title:
--   Sg Mem Unip B
-- statement:
--   Definitions and structural lemmas for Sg Mem Unip B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalDoubleCosets/SgMemUnipB.lean

import Mathlib
import Definitions.hex_3b.hex_3a.Def_GroundTheory_AutomorphicForms_WhittakerOrbit
import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL ValuativeRel Matrix MeasureTheory UpperTheory.ConvolutionTheory.Loc
namespace UpperTheory.Gal.LocD
section General
variable {G : Type} [Group G] [TopologicalSpace G]
abbrev Cc (X : Type) [TopologicalSpace X] : Submodule ℂ (X → ℂ) := GroundTheory.Automorphic.locallyConstantCompactSupport X ℂ ℂ
def indF (B : Subgroup G) (χ : B →* ℂˣ) : Submodule ℂ (G → ℂ) where
  carrier := {f | (∀ (b : B) (g : G), f (b * g) = (χ b : ℂ) * f g) ∧
    ∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ k ∈ K, ∀ g : G, f (g * k) = f g}
  add_mem' := by
    rintro f₁ f₂ ⟨h₁, K₁, hK₁, hf₁⟩ ⟨h₂, K₂, hK₂, hf₂⟩
    refine ⟨fun b g => by simp [h₁ b g, h₂ b g, mul_add], K₁ ⊓ K₂, hK₁.inter hK₂, fun k hk g => ?_⟩
    simp [hf₁ k hk.1 g, hf₂ k hk.2 g]
  zero_mem' := ⟨fun b g => by simp, ⊤, by simp, fun k _ g => rfl⟩
  smul_mem' := by
    rintro c f ⟨h, K, hK, hf⟩
    exact ⟨fun b g => by simp [h b g, mul_left_comm], K, hK, fun k hk g => by simp [hf k hk g]⟩
example : (fun _ => 1 : G → ℂ) ∈ indF ⊤ 1 := ⟨fun _ _ => by simp, ⊤, by simp, fun _ _ _ => rfl⟩
def pr {G : Type} [Group G] (B : Subgroup G) [MeasurableSpace B] (μ : Measure B) (χ : B →* ℂˣ) (f : G → ℂ) : G → ℂ :=
  fun g => ∫ b : B, (χ b : ℂ) * f ((b : G)⁻¹ * g) ∂μ
def cell {G : Type} [Group G] (B N : Subgroup G) (w : G) : Set G := {g | ∃ b ∈ B, ∃ u ∈ N, g = b * w * u}
end General
section GeneralLinearIntegers
variable {E : Type} [Field E] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
theorem sg_val (σ : E ≃+* E) (g : GL (Fin n) E) (i j : Fin n) :
    (sg σ g : Matrix (Fin n) (Fin n) E) i j = σ ((g : Matrix (Fin n) (Fin n) E) i j) := rfl
theorem sg_mem_unipB (σ : E ≃+* E) {g : GL (Fin n) E} (hg : g ∈ unipB E (Fin n)) : sg σ g ∈ unipB E (Fin n) := by
  rw [mem_unipB] at hg ⊢
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [sg_val, hg.1 i j hij, map_zero]
  · rw [sg_val, hg.2 i, map_one]
def Semi (σ : E ≃+* E) (π : Representation ℂ (GL (Fin n) E) V) (A : V →ₗ[ℂ] V) : Prop :=
  ∀ g v, A (π g v) = π (sg σ g) (A v)
example (π : Representation ℂ (GL (Fin n) E) V) : Semi (RingEquiv.refl E) π LinearMap.id := fun _ _ => rfl
def jacA {σ : E ≃+* E} {π : Representation ℂ (GL (Fin n) E) V} {A : V →ₗ[ℂ] V} (hA : Semi σ π A) :
    Jacquet π (unipB E (Fin n)) →ₗ[ℂ] Jacquet π (unipB E (Fin n)) :=
  (twKer π (unipB E (Fin n)) 1).mapQ (twKer π (unipB E (Fin n)) 1) A (by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, v, rfl⟩
    refine Submodule.subset_span ⟨⟨_, sg_mem_unipB σ u.2⟩, A v, ?_⟩
    simp [hA u v])
def Inv (σ : E ≃+* E) (ω : Eˣ →* ℂˣ) : Prop := ∀ x : Eˣ, ω (Units.map (σ : E →* E) x) = ω x
example (σ : E ≃+* E) : Inv σ 1 := fun _ => rfl
end GeneralLinearIntegers
def Scalar : Prop :=
  ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ)
    (σ : E ≃+* E) (q : ℕ), Cyc σ q → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) E) V),
    π.IsIrreducible → ∀ ω : Fin n → Eˣ →* ℂˣ, (∀ i, IsSmoothChar (ω i)) → (∀ i, Inv σ (ω i)) →
    IsSubquotient π (prinSeries ω) → ∀ A : V →ₗ[ℂ] V, Semi σ π A →
      ∃ c : ℂ, (A ≠ 0 → c ≠ 0) ∧ ∀ ψ : AddChar E Circle, Continuous ψ → (∀ x, ψ (σ x) = ψ x) →
        ∀ v, A v - c • v ∈ twKer π (unipB E (Fin n)) (whitChar ψ n)
def LocDesc : Prop :=
  ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ)
    (σ : E ≃+* E) (q : ℕ), Cyc σ q → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) E) V),
    π.IsIrreducible → ∀ ω : Fin n → Eˣ →* ℂˣ, (∀ i, IsSmoothChar (ω i)) → (∀ i, Inv σ (ω i)) →
    IsSubquotient π (prinSeries ω) → ∀ (A : V →ₗ[ℂ] V) (hA : Semi σ π A), A ≠ 0 →
      Nontrivial (Jacquet π (unipB E (Fin n))) ∧ FiniteDimensional ℂ (Jacquet π (unipB E (Fin n))) ∧
      (∀ μ : (Fin n → Eˣ) →* ℂˣ,
        (⨅ t, Module.End.maxGenEigenspace (jacB π t) (μ t : ℂ) : Submodule ℂ (Jacquet π (unipB E (Fin n)))) ≠ ⊥ →
          ∃ w : Equiv.Perm (Fin n), μ = torusChar (ω ∘ w)) ∧
      ∃ c : ℂ, c ≠ 0 ∧ jacA hA = c • LinearMap.id ∧
        (∀ ψ : AddChar E Circle, Continuous ψ → (∀ x, ψ (σ x) = ψ x) → ∀ (l : V →ₗ[ℂ] ℂ) (a : ℂ), l ≠ 0 →
          (∀ (u : unipB E (Fin n)) (v : V), l (π u v) = (whitChar ψ n u : ℂ) * l v) → (∀ v, l (A v) = a * l v) → c = a) ∧
        ∀ U : Submodule ℂ (Jacquet π (unipB E (Fin n))), U ≠ ⊥ → (∀ t, ∀ y ∈ U, jacB π t y ∈ U) →
          ∀ (t : Fin n → Eˣ) (k₀ : ℕ), ∃ k ≥ k₀, ∃ h : ∀ y ∈ U, (jacB π (t ^ k) ∘ₗ jacA hA) y ∈ U,
            LinearMap.trace ℂ U ((jacB π (t ^ k) ∘ₗ jacA hA).restrict h) ≠ 0
def OfSupport : Prop :=
  ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ)
    (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) E) V)
    (ω : Fin n → Eˣ →* ℂˣ) (hω : ∀ i, IsSmoothChar (ω i)),
    HasSupport π (Finset.univ.val.map fun i => IrrGL.ofChar (ω i) (hω i)) ↔
      π.IsIrreducible ∧ IsSubquotient π (prinSeries ω)
def InvOfNorm : Prop :=
  ∀ (F E : Type) [Field F] [Field E] [Algebra F E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (σ : E ≃ₐ[F] E), Isom (σ : E ≃+* E) → ∀ (ω : Eˣ →* ℂˣ) (χ : Fˣ →* ℂˣ),
    (∀ u : Eˣ, valuation E (u : E) = 1 → ω u = χ (Units.map (Algebra.norm F : E →* F) u)) → Inv (σ : E ≃+* E) ω
def InvOfProd : Prop :=
  ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (σ : E ≃+* E) (q : ℕ), Cyc σ q → ∀ ω : Eˣ →* ℂˣ,
    (∀ u : Eˣ, valuation E (u : E) = 1 → ∏ i ∈ Finset.range q, σ^[i] (u : E) = 1 → ω u = 1) → Inv σ ω
end UpperTheory.Gal.LocD
end


