-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LatticeLemmas_LocalChange_proof_d3c6489a0939
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:49:28.490486+00:00
-- url     : https://prove2.me/submissions/4b0a1ce8-e324-41dc-b31b-3b159f3e2cba

import Mathlib
import Definitions.hex_9e.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsIndex
import Definitions.hex_d9.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalChange
import Theorems.hex_01.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_deg_bundle_eq_deg_sub_b1b8aabe0ebf
import Theorems.hex_73.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_exists_smulSub_le_b0a4c2df638b
import Theorems.hex_5e.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_finrank_submodule_eq_1be2d015868a
import Theorems.hex_26.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_det_localSmul_602b2b0716f0
import Theorems.hex_70.hex_31.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_norm_localScalar_eq_one_50c7d51bd0c9
import Theorems.hex_e4.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_finite_mem_asIdeal_2187e53e05da

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LatticeLemmas
open NumberField IsDedekindDomain TensorProduct ComplexAt
open GroundTheory.Heights₂.Heights
universe u v
noncomputable section
namespace GroundTheory.Heights₂.Heights.LatticeLemmas
namespace LocalChange
theorem _root_.solution (h1 : Sublattice.Statement.{u, v}) (h2 : LocalIndex.Statement.{u, v}) :
    LocalChange.Statement.{u, v} := by
  intro K _ _ V _ _ _ _ Nm M₁ M₂ g hg hloc
  obtain ⟨b, hb, hbM⟩ := exists_smulSub_le M₁ M₂
  obtain ⟨c, hc, hcM⟩ := exists_smulSub_le M₂ M₁
  set L := scaledLattice M₂ hb with hLdef
  have hL2 : L.carrier ≤ M₂.carrier := smulSub_le b _
  have hL1 : L.carrier ≤ M₁.carrier := hbM
  have hloc2 : ∀ v, (localLattice v L.carrier : Set (v.adicCompletion K ⊗[K] V)) =
      localSmul v hb '' localLattice v M₂.carrier := fun v ↦ localLattice_smulSub v hb _
  have hloc1 : ∀ v, (localLattice v L.carrier : Set (v.adicCompletion K ⊗[K] V)) =
      ((g v).trans (localSmul v hb)) '' localLattice v M₁.carrier := by
    intro v
    rw [hloc2, hloc v, Set.image_image]
    rfl
  have i2 := h2 K V M₂ L (fun v ↦ localSmul v hb) hL2 hloc2
  have i1 := h2 K V M₁ L (fun v ↦ (g v).trans (localSmul v hb)) hL1 hloc1
  have f2 : Module.finrank (𝓞 K) (L.carrier.comap M₂.carrier.subtype) =
      Module.finrank (𝓞 K) M₂.carrier :=
    finrank_submodule_eq _ fun x ↦ ⟨b, hb, mem_smulSub_of_mem b x.2⟩
  have f1 : Module.finrank (𝓞 K) (L.carrier.comap M₁.carrier.subtype) =
      Module.finrank (𝓞 K) M₁.carrier := by
    refine finrank_submodule_eq _ fun x ↦ ⟨b * c, mul_ne_zero hb hc, ?_⟩
    show (b * c) • (x : V) ∈ smulSub b M₂.carrier
    rw [mul_smul]
    exact mem_smulSub_of_mem b (hcM (mem_smulSub_of_mem c x.2))
  have s2 := (h1 K (Nm.bundle M₂) (L.carrier.comap M₂.carrier.subtype) f2).1
  have s1 := (h1 K (Nm.bundle M₁) (L.carrier.comap M₁.carrier.subtype) f1).1
  rw [← deg_bundle_eq_deg_sub Nm M₂ L hL2] at s2
  rw [← deg_bundle_eq_deg_sub Nm M₁ L hL1] at s1

  have hA : ({v | b ∈ v.asIdeal} ∪ {v | g v ≠ 1} : Set (HeightOneSpectrum (𝓞 K))).Finite :=
    (finite_mem_asIdeal hb).union hg
  set T := hA.toFinset with hT
  have hout : ∀ v, v ∉ T → b ∉ v.asIdeal ∧ g v = 1 := by
    intro v hv
    simp only [hT, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or,
      not_not] at hv
    exact hv
  have hS1 : ∀ v, v ∉ T → ‖LinearMap.det ((localSmul v hb : (v.adicCompletion K ⊗[K] V) ≃ₗ[v.adicCompletion K] _) :
      (v.adicCompletion K ⊗[K] V) →ₗ[v.adicCompletion K] (v.adicCompletion K ⊗[K] V))‖ = 1 := by
    intro v hv
    rw [det_localSmul, norm_pow, norm_localScalar_eq_one v (hout v hv).1, one_pow]
  have hD1 : ∀ v, v ∉ T → LinearMap.det ((g v : (v.adicCompletion K ⊗[K] V) →ₗ[v.adicCompletion K]
      (v.adicCompletion K ⊗[K] V))) = 1 := by
    intro v hv
    rw [(hout v hv).2]
    exact LinearMap.det_id
  have hSne : ∀ v, LinearMap.det ((localSmul v hb : (v.adicCompletion K ⊗[K] V) ≃ₗ[v.adicCompletion K] _) :
      (v.adicCompletion K ⊗[K] V) →ₗ[v.adicCompletion K] (v.adicCompletion K ⊗[K] V)) ≠ 0 :=
    fun v ↦ (localSmul v hb).isUnit_det'.ne_zero
  have hDne : ∀ v, LinearMap.det ((g v : (v.adicCompletion K ⊗[K] V) →ₗ[v.adicCompletion K]
      (v.adicCompletion K ⊗[K] V))) ≠ 0 :=
    fun v ↦ (g v).isUnit_det'.ne_zero
  have hcomp : ∀ v, LinearMap.det (((g v).trans (localSmul v hb) : (v.adicCompletion K ⊗[K] V) ≃ₗ[v.adicCompletion K] _) :
      (v.adicCompletion K ⊗[K] V) →ₗ[v.adicCompletion K] (v.adicCompletion K ⊗[K] V)) =
      LinearMap.det ((localSmul v hb : (v.adicCompletion K ⊗[K] V) ≃ₗ[v.adicCompletion K] _) :
        (v.adicCompletion K ⊗[K] V) →ₗ[v.adicCompletion K] (v.adicCompletion K ⊗[K] V)) *
      LinearMap.det ((g v : (v.adicCompletion K ⊗[K] V) →ₗ[v.adicCompletion K]
        (v.adicCompletion K ⊗[K] V))) := by
    intro v
    rw [LinearEquiv.coe_trans, LinearMap.det_comp]

  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T) (fun v hv ↦ by
    by_contra hvT
    exact hv (by simp only [hS1 v hvT, inv_one]))] at i2
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T) (fun v hv ↦ by
    by_contra hvT
    exact hv (by simp only [hcomp, hS1 v hvT, hD1 v hvT, mul_one, inv_one]))] at i1
  simp only [hcomp, norm_mul, mul_inv, Finset.prod_mul_distrib] at i1
  rw [finsum_eq_sum_of_support_subset _ (s := T) (fun v hv ↦ by
    by_contra hvT
    exact hv (by simp only [hD1 v hvT, norm_one, Real.log_one]))]
  have hPS : 0 < ∏ v ∈ T, ‖LinearMap.det ((localSmul v hb : (v.adicCompletion K ⊗[K] V) ≃ₗ[v.adicCompletion K] _) :
      (v.adicCompletion K ⊗[K] V) →ₗ[v.adicCompletion K] (v.adicCompletion K ⊗[K] V))‖⁻¹ :=
    Finset.prod_pos fun v _ ↦ inv_pos.mpr (norm_pos_iff.mpr (hSne v))
  have hPD : 0 < ∏ v ∈ T, ‖LinearMap.det ((g v : (v.adicCompletion K ⊗[K] V) →ₗ[v.adicCompletion K]
      (v.adicCompletion K ⊗[K] V)))‖⁻¹ :=
    Finset.prod_pos fun v _ ↦ inv_pos.mpr (norm_pos_iff.mpr (hDne v))
  have hlogD : Real.log (∏ v ∈ T, ‖LinearMap.det ((g v : (v.adicCompletion K ⊗[K] V) →ₗ[v.adicCompletion K]
      (v.adicCompletion K ⊗[K] V)))‖⁻¹) = -∑ v ∈ T, Real.log ‖LinearMap.det
        ((g v : (v.adicCompletion K ⊗[K] V) →ₗ[v.adicCompletion K] (v.adicCompletion K ⊗[K] V)))‖ := by
    rw [Real.log_prod (fun v _ ↦ (inv_pos.mpr (norm_pos_iff.mpr (hDne v))).ne'), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ Real.log_inv _
  rw [s2, s1]
  erw [i2, i1]
  rw [Real.log_mul hPS.ne' hPD.ne', hlogD]
  ring
end LocalChange
end GroundTheory.Heights₂.Heights.LatticeLemmas
