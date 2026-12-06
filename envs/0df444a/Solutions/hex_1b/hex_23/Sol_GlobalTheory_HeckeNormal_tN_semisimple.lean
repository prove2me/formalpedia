-- Prove2me | solution 1 for GlobalTheory.HeckeNormal.tN_semisimple
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:59:39.661869+00:00
-- url     : https://prove2.me/submissions/a6f3ab3a-1497-47c6-8c3f-ccbdd5c77f20

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_6f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantHermitianWeightForm
import Definitions.hex_3c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumEqConstMulPetersson
import Definitions.hex_fd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceDoubleCosetOperatorSemisimpleTypeSpace
import Theorems.hex_b9.hex_a2.Thm_GlobalTheory_ClassPet_classSum_eq_pet
import Theorems.hex_53.hex_2c.Thm_GlobalTheory_HeckeNormal_IsReps_card_ne_zero
import Theorems.hex_29.hex_1f.Thm_GlobalTheory_HeckeNormal_eq_smul_of_normal
import Theorems.hex_b1.hex_91.Thm_GlobalTheory_HeckeNormal_form_sum
import Theorems.hex_d0.hex_91.Thm_GlobalTheory_HeckeNormal_form_sum_left
import Theorems.hex_6e.hex_ac.Thm_GlobalTheory_HeckeNormal_sum_mem_sph
import Theorems.hex_76.hex_58.Thm_GlobalTheory_HeckeStdFacts_exists_repsU
import Theorems.hex_a9.hex_cb.Thm_GlobalTheory_HeckeStdFacts_exists_tSet_eq
import Theorems.hex_59.hex_73.Thm_GlobalTheory_HeckeStdFacts_fixed_of_type
import Theorems.hex_09.hex_7a.Thm_GlobalTheory_HeckeStdFacts_heckeD_mem
import Theorems.hex_7a.hex_a1.Thm_GlobalTheory_HeckeStdFacts_heckeD_type
import Theorems.hex_d9.hex_47.Thm_GlobalTheory_HeckeStdFacts_hyp_at
import Theorems.hex_49.hex_ae.Thm_GlobalTheory_InvFormBdd_exists_isInvForm
import Theorems.hex_5d.hex_b8.Thm_GlobalTheory_SplitHeckeComm_doubleCoset_comm
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.HeckeStdFacts
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
local notation3 "L⁺" => maximalRealSubfield L
end GlobalTheory.HeckeStdFacts
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
noncomputable section
namespace GlobalTheory.HeckeNormal
open GlobalTheory.HeckeStdFacts GlobalTheory.CoefDuty
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
local notation3 "L⁺" => maximalRealSubfield L
theorem sum_semisimple (a : NG.AlgWt L n) (s : SplitPlace L) {α : GAf L n} (hα : TrivOutside {s.v} α)
    {R : Finset (GAf L n)} (h : IsReps s.v α R) (c : ℂ) {f : GAf L n → a.W} (hf : f ∈ sph a s.v) (μ : ℂ)
    (hμ : c • ∑ γ ∈ R, NG.rt L n γ (c • ∑ γ ∈ R, NG.rt L n γ f - μ • f) = μ • (c • ∑ γ ∈ R, NG.rt L n γ f - μ • f)) :
    c • ∑ γ ∈ R, NG.rt L n γ f = μ • f := by
  obtain ⟨β, hβ⟩ := GlobalTheory.InvFormBdd.exists_isInvForm L n a
  obtain ⟨B, hB, -⟩ := GlobalTheory.ClassPet.classSum_eq_pet L n a β hβ
  obtain ⟨R', h'⟩ : ∃ R', IsReps s.v α⁻¹ R' := exists_repsU s.v α⁻¹
  have key := eq_smul_of_normal B (sph a s.v) (c • ∑ γ ∈ R, NG.rt L n γ)
    ((starRingEnd ℂ c * R.card / R'.card) • ∑ γ ∈ R', NG.rt L n γ)
    (fun x hx h0 => by
      by_contra hne
      have := (hB x hx.1 x hx.1).2.1 hne
      rw [h0] at this
      simp at this)
    (fun x hx => by
      rw [LinearMap.smul_apply, LinearMap.sum_apply]
      exact Submodule.smul_mem _ _ (sum_mem_sph hα h hx))
    (fun x hx => by
      rw [LinearMap.smul_apply, LinearMap.sum_apply]
      exact Submodule.smul_mem _ _ (sum_mem_sph (triv_inv hα) h' hx))
    (fun x hx y hy => by
      rw [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smulₛₗ,
        LinearMap.smul_apply, map_smul, form_sum_left hB h hx hy, form_sum hB h' hx hy, smul_eq_mul, smul_eq_mul]
      have := h'.card_ne_zero
      field_simp)
    (fun x hx => by
      have conv : ∀ (δ x : GAf L n), (∃ k₁ ∈ Umax L n, ∃ k₂ ∈ Umax L n, TrivOutside {s.v} k₁ ∧ TrivOutside {s.v} k₂ ∧
          x = k₁ * δ * k₂) ↔ ∃ k₁ ∈ locK n s.v, ∃ k₂ ∈ locK n s.v, x = k₁ * δ * k₂ := fun δ x =>
        ⟨fun ⟨k₁, h₁, k₂, h₂, t₁, t₂, e⟩ => ⟨k₁, ⟨h₁, t₁⟩, k₂, ⟨h₂, t₂⟩, e⟩,
          fun ⟨k₁, h₁, k₂, h₂, e⟩ => ⟨k₁, h₁.1, k₂, h₂.1, h₁.2, h₂.2, e⟩⟩
      have e := GlobalTheory.SplitHeckeComm.doubleCoset_comm L n a.W s α α⁻¹ R R' hα (triv_inv hα)
        (fun y hy => h.2 y ((conv _ _).1 hy)) (fun y hy => (conv _ _).2 (h.1 y hy))
        (fun y hy => h'.2 y ((conv _ _).1 hy)) (fun y hy => (conv _ _).2 (h'.1 y hy)) x
        (fun κ h1 h2 => hx.2 κ ⟨h1, h2⟩)
      rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul,
        smul_comm]
      simp only [LinearMap.sum_apply]
      rw [e]) hf μ
  simp only [LinearMap.smul_apply, LinearMap.sum_apply] at key
  exact key hμ
end GlobalTheory.HeckeNormal
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
noncomputable section
open GlobalTheory GlobalTheory.HeckeNormal
open GlobalTheory.HeckeStdFacts GlobalTheory.CoefDuty
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
local notation3 "L⁺" => maximalRealSubfield L
theorem solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : NG.AlgWt L n) (J : Subgroup (GAf L n)) (χ : J →* ℂˣ) (B : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield L)))), (∃ N : ℕ, 0 < N ∧ ∀ κ, NG.Cong L n N κ → ∃ h : κ ∈ J, χ ⟨κ, h⟩ = 1) → NG.HypOutside J χ B → ∀ (s : SplitPlace L) (ϖ : s.v.adicCompletion (maximalRealSubfield L)) (k : ℕ), s.v ∉ B → IsUnif L s.v ϖ → 1 ≤ k → k ≤ n → ∀ f ∈ NG.TypeSp a.ρ J χ, ∀ μ : ℂ, NG.tN J s ϖ k (NG.tN J s ϖ k f - μ • f) = μ • (NG.tN J s ϖ k f - μ • f) → NG.tN J s ϖ k f = μ • f := by
  intro L _ _ _ n a J χ B hN hB s ϖ k hv hϖ _ _ f hf μ hμ
  obtain ⟨α, hα, hset⟩ := exists_tSet_eq (n := n) s ϖ k hϖ
  obtain ⟨R, h⟩ : ∃ R, IsReps s.v α R := exists_repsU s.v α
  have hT : ∀ g ∈ NG.TypeSp a.ρ J χ, NG.tN J s ϖ k g = ((s.q : ℂ) ^ (k * (n - 1)))⁻¹ • ∑ γ ∈ R, NG.rt L n γ g := by
    intro g hg
    unfold NG.tN
    rw [heckeD_type hB hv (fun γ hγ => (hset γ).2 (h.1 γ hγ)) (fun x hx => h.2 x ((hset x).1 hx)) hg]
  have hg : NG.tN J s ϖ k f - μ • f ∈ NG.TypeSp a.ρ J χ :=
    sub_mem (Submodule.smul_mem _ _ (heckeD_mem hN hB hv hϖ k hf)) (Submodule.smul_mem _ _ hf)
  rw [hT _ hg, hT f hf] at hμ
  rw [hT f hf]
  exact sum_semisimple a s hα h _
    ⟨hf.1, fun κ hκ => fixed_of_type hB hv hf κ ((hyp_at hB hv κ hκ.2).1.2 hκ.1) hκ.2⟩ μ hμ
