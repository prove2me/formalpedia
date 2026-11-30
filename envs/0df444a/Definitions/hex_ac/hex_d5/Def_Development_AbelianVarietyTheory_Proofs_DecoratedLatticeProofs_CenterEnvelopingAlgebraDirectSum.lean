-- Prove2me | Definitions.hex_ac.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterEnvelopingAlgebraDirectSum
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterEnvelopingAlgebraDirectSum
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T05:27:52.687976+00:00
-- url     : https://prove2.me/theorems/acd52a0e-864e-5110-b152-5854c432b6ad
-- title:
--   Center Enveloping Algebra Direct Sum
-- statement:
--   Definitions and structural lemmas for Center Enveloping Algebra Direct Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CenterEnvelopingAlgebraDirectSum.lean

import Mathlib
import Definitions.hex_b5.hex_5d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AutomorphicFormsFiniteIdeal_b0faf62f09419ac0
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_19.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterTensorProductMemRange
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory GlobalTheory.AutFinLit GlobalTheory.Published.AutFin
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies (LieAt LieInf atPlace IsExpFam IsSmoothInf wordDer)
open scoped TensorProduct DirectSum Classical
namespace GlobalTheory.EnvCentre
open UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
theorem adjoin_range_ι_eq_top (L : Type) [LieRing L] [LieAlgebra ℂ L] :
    Algebra.adjoin ℂ (Set.range (ι ℂ : L → UniversalEnvelopingAlgebra ℂ L)) = ⊤ := by
  have hs : Function.Surjective (mkAlgHom ℂ L) := by
    intro z
    obtain ⟨t, rfl⟩ := Quot.exists_rep z
    exact ⟨t, rfl⟩
  rw [← (AlgHom.range_eq_top _).mpr hs, ← Algebra.map_top, ← TensorAlgebra.adjoin_range_ι,
    AlgHom.map_adjoin, ← Set.range_comp]
  rfl
theorem mem_of_ι_mem {L C : Type} [LieRing L] [LieAlgebra ℂ L] [Ring C] [Algebra ℂ C]
    (f : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] C) (S : Subalgebra ℂ C)
    (h : ∀ x, f (ι ℂ x) ∈ S) (a : UniversalEnvelopingAlgebra ℂ L) : f a ∈ S := by
  have : Algebra.adjoin ℂ (Set.range (ι ℂ : L → UniversalEnvelopingAlgebra ℂ L)) ≤ S.comap f :=
    Algebra.adjoin_le (by rintro _ ⟨x, rfl⟩; exact h x)
  rw [adjoin_range_ι_eq_top] at this
  exact this Algebra.mem_top
theorem commute_of_ι {L₁ L₂ C : Type} [LieRing L₁] [LieAlgebra ℂ L₁] [LieRing L₂]
    [LieAlgebra ℂ L₂] [Ring C] [Algebra ℂ C]
    (f : UniversalEnvelopingAlgebra ℂ L₁ →ₐ[ℂ] C) (g : UniversalEnvelopingAlgebra ℂ L₂ →ₐ[ℂ] C)
    (h : ∀ x y, Commute (f (ι ℂ x)) (g (ι ℂ y))) (a : UniversalEnvelopingAlgebra ℂ L₁)
    (b : UniversalEnvelopingAlgebra ℂ L₂) : Commute (f a) (g b) := by
  have h1 : ∀ y, f a ∈ Subalgebra.centralizer ℂ {g (ι ℂ y)} := fun y =>
    mem_of_ι_mem f _ (fun x => by
      rw [Subalgebra.mem_centralizer_iff]; rintro _ rfl; exact ((h x y).eq).symm) a
  have h2 : g b ∈ Subalgebra.centralizer ℂ {f a} :=
    mem_of_ι_mem g _ (fun y => by
      rw [Subalgebra.mem_centralizer_iff]; rintro _ rfl
      have := h1 y; rw [Subalgebra.mem_centralizer_iff] at this
      exact (this _ rfl).symm) b
  rw [Subalgebra.mem_centralizer_iff] at h2
  exact h2 _ rfl
section Decomp
variable {M L₁ L₂ : Type} [LieRing M] [LieAlgebra ℂ M] [LieRing L₁] [LieAlgebra ℂ L₁]
  [LieRing L₂] [LieAlgebra ℂ L₂]
noncomputable def fwd (j₁ : L₁ →ₗ⁅ℂ⁆ M) (j₂ : L₂ →ₗ⁅ℂ⁆ M) (hc : ∀ x y, ⁅j₁ x, j₂ y⁆ = 0) :
    UniversalEnvelopingAlgebra ℂ L₁ ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L₂ →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ M :=
  Algebra.TensorProduct.lift (lift ℂ ((ι ℂ).comp j₁)) (lift ℂ ((ι ℂ).comp j₂))
    (commute_of_ι _ _ (fun x y => by
      rw [lift_ι_apply, lift_ι_apply, commute_iff_lie_eq, LieHom.comp_apply, LieHom.comp_apply,
        ← LieHom.map_lie, hc, map_zero]))
noncomputable def bwdLie (p₁ : M →ₗ⁅ℂ⁆ L₁) (p₂ : M →ₗ⁅ℂ⁆ L₂) :
    M →ₗ⁅ℂ⁆ UniversalEnvelopingAlgebra ℂ L₁ ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L₂ :=
  { toLinearMap :=
      ((Algebra.TensorProduct.includeLeft : UniversalEnvelopingAlgebra ℂ L₁ →ₐ[ℂ] _).toLinearMap ∘ₗ
          ((ι ℂ : L₁ →ₗ⁅ℂ⁆ _) : L₁ →ₗ[ℂ] _) ∘ₗ (p₁ : M →ₗ[ℂ] L₁)) +
        ((Algebra.TensorProduct.includeRight :
            UniversalEnvelopingAlgebra ℂ L₂ →ₐ[ℂ] _).toLinearMap ∘ₗ
          ((ι ℂ : L₂ →ₗ⁅ℂ⁆ _) : L₂ →ₗ[ℂ] _) ∘ₗ (p₂ : M →ₗ[ℂ] L₂))
    map_lie' := by
      intro x y
      change ι ℂ (p₁ ⁅x, y⁆) ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] ι ℂ (p₂ ⁅x, y⁆) =
        ⁅ι ℂ (p₁ x) ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] ι ℂ (p₂ x), ι ℂ (p₁ y) ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] ι ℂ (p₂ y)⁆
      simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket]
      generalize ι ℂ (p₁ x) = a
      generalize ι ℂ (p₁ y) = c
      generalize ι ℂ (p₂ x) = b
      generalize ι ℂ (p₂ y) = d
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel }
theorem bwdLie_apply (p₁ : M →ₗ⁅ℂ⁆ L₁) (p₂ : M →ₗ⁅ℂ⁆ L₂) (x : M) :
    bwdLie p₁ p₂ x = ι ℂ (p₁ x) ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] ι ℂ (p₂ x) := rfl
theorem fwd_tmul (j₁ : L₁ →ₗ⁅ℂ⁆ M) (j₂ : L₂ →ₗ⁅ℂ⁆ M) (hc : ∀ x y, ⁅j₁ x, j₂ y⁆ = 0) (a b) :
    fwd j₁ j₂ hc (a ⊗ₜ b) = lift ℂ ((ι ℂ).comp j₁) a * lift ℂ ((ι ℂ).comp j₂) b :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _
noncomputable def decomp (j₁ : L₁ →ₗ⁅ℂ⁆ M) (j₂ : L₂ →ₗ⁅ℂ⁆ M) (p₁ : M →ₗ⁅ℂ⁆ L₁)
    (p₂ : M →ₗ⁅ℂ⁆ L₂) (hc : ∀ x y, ⁅j₁ x, j₂ y⁆ = 0) (h11 : ∀ x, p₁ (j₁ x) = x)
    (h21 : ∀ x, p₂ (j₁ x) = 0) (h12 : ∀ y, p₁ (j₂ y) = 0) (h22 : ∀ y, p₂ (j₂ y) = y)
    (hs : ∀ z, j₁ (p₁ z) + j₂ (p₂ z) = z) :
    (UniversalEnvelopingAlgebra ℂ L₁ ⊗[ℂ] UniversalEnvelopingAlgebra ℂ L₂) ≃ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ M :=
  AlgEquiv.ofAlgHom (fwd j₁ j₂ hc) (lift ℂ (bwdLie p₁ p₂))
    (by
      ext z
      simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply, lift_ι_apply,
        bwdLie_apply, map_add, fwd_tmul, map_one, mul_one, one_mul, AlgHom.id_apply]
      rw [← map_add, hs])
    (by
      apply Algebra.TensorProduct.ext
      · ext x
        simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
          Algebra.TensorProduct.includeLeft_apply, fwd_tmul, map_one, mul_one, lift_ι_apply,
          AlgHom.id_apply]
        rw [bwdLie_apply, h11, h21, map_zero,
          TensorProduct.tmul_zero, add_zero]
      · ext y
        change lift ℂ (bwdLie p₁ p₂) (fwd j₁ j₂ hc (1 ⊗ₜ[ℂ] ι ℂ y)) = 1 ⊗ₜ[ℂ] ι ℂ y
        rw [fwd_tmul, map_one, one_mul, lift_ι_apply, LieHom.comp_apply, lift_ι_apply,
          bwdLie_apply, h12, h22, map_zero,
          TensorProduct.zero_tmul, zero_add])
end Decomp
section Sum
open DirectSum
variable {σ : Type} [DecidableEq σ] (L : σ → Type) [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℂ (L i)]
theorem toLieAlgebra_of {N : Type} [LieRing N] [LieAlgebra ℂ N] (f : ∀ i, L i →ₗ⁅ℂ⁆ N) (hf)
    (i : σ) (x : L i) : toLieAlgebra N f hf (of L i x) = f i x :=
  toModule_lof ℂ (φ := fun i => (f i : L i →ₗ[ℂ] N)) i x
noncomputable def inclRest (a : σ) : (⨁ k : {i // i ≠ a}, L k.1) →ₗ⁅ℂ⁆ ⨁ i, L i :=
  toLieAlgebra _ (fun k : {i // i ≠ a} => lieAlgebraOf ℂ σ L k.1)
    (fun _ _ hkl x y => lie_of_of_ne L (fun h => hkl (Subtype.ext h)) x y)
noncomputable def projRestAt (a i : σ) : L i →ₗ⁅ℂ⁆ ⨁ k : {i // i ≠ a}, L k.1 :=
  if h : i = a then 0 else lieAlgebraOf ℂ {i // i ≠ a} (fun k => L k.1) ⟨i, h⟩
theorem projRestAt_self (a : σ) (x : L a) : projRestAt L a a x = 0 := by
  rw [projRestAt, dif_pos rfl]; rfl
theorem projRestAt_ne (a i : σ) (h : i ≠ a) (x : L i) :
    projRestAt L a i x = of (fun k : {i // i ≠ a} => L k.1) ⟨i, h⟩ x := by
  rw [projRestAt, dif_neg h]; rfl
noncomputable def projRest (a : σ) : (⨁ i, L i) →ₗ⁅ℂ⁆ ⨁ k : {i // i ≠ a}, L k.1 :=
  toLieAlgebra _ (projRestAt L a) (fun i j hij x y => by
    by_cases hi : i = a
    · subst hi; rw [projRestAt_self, zero_lie]
    by_cases hj : j = a
    · subst hj; rw [projRestAt_self, lie_zero]
    rw [projRestAt_ne L a i hi, projRestAt_ne L a j hj]
    exact lie_of_of_ne (fun k : {i // i ≠ a} => L k.1) (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
      (fun h => hij (congrArg Subtype.val h)) x y)
theorem inclRest_of (a : σ) (k : {i // i ≠ a}) (x : L k.1) :
    inclRest L a (of (fun k : {i // i ≠ a} => L k.1) k x) = of L k.1 x :=
  toLieAlgebra_of (fun k : {i // i ≠ a} => L k.1) _ _ k x
theorem projRest_of (a i : σ) (x : L i) : projRest L a (of L i x) = projRestAt L a i x :=
  toLieAlgebra_of L _ _ i x
theorem comp_of_same (a : σ) (x : L a) : lieAlgebraComponent ℂ σ L a (of L a x) = x :=
  of_eq_same a x
theorem comp_of_ne (a i : σ) (h : i ≠ a) (x : L i) :
    lieAlgebraComponent ℂ σ L a (of L i x) = 0 :=
  of_eq_of_ne i a x h.symm
noncomputable def splitOff (a : σ) :
    (UniversalEnvelopingAlgebra ℂ (L a) ⊗[ℂ]
      UniversalEnvelopingAlgebra ℂ (⨁ k : {i // i ≠ a}, L k.1)) ≃ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (⨁ i, L i) :=
  decomp (lieAlgebraOf ℂ σ L a) (inclRest L a) (lieAlgebraComponent ℂ σ L a) (projRest L a)
    (fun x y => by
      induction y using DirectSum.induction_on with
      | zero => rw [map_zero, lie_zero]
      | of k y => rw [inclRest_of]; exact lie_of_of_ne L k.2.symm x y
      | add y z hy hz => rw [map_add, lie_add, hy, hz, add_zero])
    (fun x => comp_of_same L a x)
    (fun x => (projRest_of L a a x).trans (projRestAt_self L a x))
    (fun y => by
      induction y using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero]
      | of k y => rw [inclRest_of]; exact comp_of_ne L a k.1 k.2 y
      | add y z hy hz => rw [map_add, map_add, hy, hz, add_zero])
    (fun y => by
      induction y using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero]
      | of k y => rw [inclRest_of, projRest_of, projRestAt_ne L a k.1 k.2]
      | add y z hy hz => rw [map_add, map_add, hy, hz])
    (fun z => by
      induction z using DirectSum.induction_on with
      | zero => simp only [map_zero, add_zero]
      | of i y =>
        by_cases h : i = a
        · subst h
          rw [comp_of_same, projRest_of, projRestAt_self, map_zero, add_zero]; rfl
        · rw [comp_of_ne L a i h, projRest_of, projRestAt_ne L a i h, map_zero, zero_add]
          exact inclRest_of L a ⟨i, h⟩ y
      | add y z hy hz =>
        simp only [map_add]
        rw [add_add_add_comm, hy, hz])
end Sum
end GlobalTheory.EnvCentre


