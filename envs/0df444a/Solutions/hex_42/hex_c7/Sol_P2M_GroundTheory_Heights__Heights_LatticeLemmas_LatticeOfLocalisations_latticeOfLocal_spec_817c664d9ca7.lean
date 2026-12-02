-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_latticeOfLocal_spec_817c664d9ca7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:05:39.660917+00:00
-- url     : https://prove2.me/submissions/ffb47ac3-253d-44bb-a6ec-9e7a93afe9a4

import Mathlib
import Definitions.hex_8c.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_Statements
import Definitions.hex_a0.hex_c8.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_AlgebraMapFMemLocIntegers
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_ad.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLatticeOfLocalisations
import Theorems.hex_0f.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_toLocal_smul__f62ff8089984
import Theorems.hex_f1.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_smul_mem_of_mem_span_33c87f8b13a3
import Theorems.hex_61.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_mem_span_of_forall_toLocal_mem_80940ed8efbf
import Theorems.hex_e8.hex_52.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_exists_smul_mem_span_basis_fedea65f8757
import Theorems.hex_4e.hex_30.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_exists_common_scale_e96acd5695aa
import Theorems.hex_43.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_mem_localLattice_latticeOfLocal_7c2d86619db5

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
open NumberField TensorProduct IsDedekindDomain Submodule
open GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.LatticeLemmas.LatticeOfLocalisations
variable {K : Type*} [Field K] [NumberField K]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
set_option linter.unusedSectionVars false
namespace GroundTheory.Heights₂.Heights.LatticeLemmas.LatticeOfLocalisations
theorem _root_.solution (M₁ : FullLattice K V)
    (N : ∀ v : HeightOneSpectrum (𝓞 K),
      Submodule (v.adicCompletionIntegers K) (v.adicCompletion K ⊗[K] V))
    (hN : ∀ v, IsLocalLattice v (N v)) (hfin : {v | N v ≠ localLattice v M₁.carrier}.Finite) :
    (latticeOfLocal N).FG ∧ span K (latticeOfLocal N : Set V) = ⊤ ∧
      ∀ v, localLattice v (latticeOfLocal N) = N v := by
  classical
  obtain ⟨D, hD, hDNM⟩ := exists_common_scale M₁ N hN hfin
  have hDN := fun v => (hDNM v).1
  have hDM := fun v => (hDNM v).2
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp M₁.fg
  have hP3 : ∀ m ∈ M₁.carrier, D • m ∈ latticeOfLocal N := fun m hm u => by
    rw [toLocal_smul']
    exact hDM u _ (subset_span ⟨m, hm, rfl⟩)

  have hgK : span K (Set.range g) = ⊤ := by
    rw [eq_top_iff, ← M₁.span_eq, span_le, ← hg]
    exact fun x hx => span_le_restrictScalars (𝓞 K) K (Set.range g) hx
  have : Module.Finite K V :=
    ⟨⟨Finset.univ.image g, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hgK]⟩⟩
  let e := Module.finBasis K V
  obtain ⟨c, hc, hcF⟩ := exists_smul_mem_span_basis e g
  have hM'F : ∀ x ∈ latticeOfLocal N, (c * D) • x ∈ span (𝓞 K) (Set.range e) := by
    intro x hx
    refine mem_span_of_forall_toLocal_mem e fun u => ?_
    rw [mul_smul, toLocal_smul', toLocal_smul']
    refine smul_mem_of_mem_span u _ _ ?_ (hDN u _ (hx u))
    rintro _ ⟨m, hm, rfl⟩
    rw [← toLocal_smul']
    exact subset_span ⟨_, hcF m (by rw [hg]; exact hm), rfl⟩
  refine ⟨?_, ?_, fun v => le_antisymm ?_ fun y hy =>
    mem_localLattice_latticeOfLocal M₁ N hfin hD hDN hDM v hy⟩
  · let f : V →ₗ[𝓞 K] V := (c * D) • LinearMap.id
    have hf : Function.Injective f := by
      intro x z h
      change (c * D) • x = (c * D) • z at h
      rw [← algebraMap_smul K (c * D) x, ← algebraMap_smul K (c * D) z] at h
      exact smul_right_injective V ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr
        (mul_ne_zero hc hD)) h
    refine fg_of_fg_map_injective f hf (FG.of_le (fg_span (Set.finite_range e)) ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact hM'F x hx
  · rw [eq_top_iff, ← M₁.span_eq, span_le]
    intro m hm
    have e' : m = (D : K)⁻¹ • (D • m) := by
      rw [← algebraMap_smul K D m, smul_smul, ← RingOfIntegers.coe_eq_algebraMap,
        inv_mul_cancel₀ (by exact_mod_cast hD), one_smul]
    rw [e']
    exact smul_mem _ _ (subset_span (hP3 m hm))
  · rw [localLattice, span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact hx v
end GroundTheory.Heights₂.Heights.LatticeLemmas.LatticeOfLocalisations
