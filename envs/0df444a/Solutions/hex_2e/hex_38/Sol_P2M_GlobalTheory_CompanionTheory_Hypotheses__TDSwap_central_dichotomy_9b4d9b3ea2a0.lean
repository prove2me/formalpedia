-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__TDSwap_central_dichotomy_9b4d9b3ea2a0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:21:05.48052+00:00
-- url     : https://prove2.me/submissions/86279d26-7149-404b-96a3-7aaa72468b2e

import Mathlib
import Definitions.hex_bc.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TotallyDisjointProductIrreducible_1cc3625b64e61d10
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_ff.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCuspidalSupportIrreducibleSmoothGL
import Definitions.hex_58.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GeometricLemmaCellOneBlockSwapEquiv
import Definitions.hex_a9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalJacquetSubquotientAtMostOneNonemptyBlock
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalPairIrreducibleProduct
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_e5.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiExteriorTensorSmoothIrreducibleIsIrreducible
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_5a.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EqOfSubsingletonStep
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.TDSwap
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL.SupportUnique
variable {G H V Y Y' W₀ W₁ : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Y'] [Module ℂ Y'] [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁]
namespace GlobalTheory.CompanionTheory.Hypotheses₂.TDSwap
theorem _root_.solution {μ : Representation ℂ G V} {τ : Representation ℂ G Y} {ρ : Representation ℂ G Y'}
    (X : Subrepresentation μ) (a : X.toRepresentation.Equiv τ) (q : μ.IntertwiningMap ρ)
    (hq : ∀ v, q v = 0 ↔ v ∈ X.toSubmodule) (z : G) (hz : ∀ g, g * z = z * g) (c : ℂ)
    (hc : ∀ y, ρ z y = c • y) :
    (∃ (φ : μ.IntertwiningMap τ) (v : V), φ v ≠ 0) ∨ ∀ v, μ z v = c • v := by
  have hcomm : ∀ (g : G) (v : V), μ z (μ g v) = μ g (μ z v) := by
    intro g v
    rw [← Module.End.mul_apply, ← map_mul, ← hz g, map_mul, Module.End.mul_apply]
  have hD : ∀ v : V, μ z v - c • v ∈ X.toSubmodule := by
    intro v
    rw [← hq, map_sub, map_smul, Representation.IntertwiningMap.isIntertwining _ _ q, hc, sub_self]
  let P : V →ₗ[ℂ] X.toSubmodule :=
    LinearMap.codRestrict X.toSubmodule (μ z - c • LinearMap.id) (fun v => hD v)
  have hP : ∀ v, (P v : V) = μ z v - c • v := fun v => rfl
  have hPg : ∀ (g : G) (v : V), P (μ g v) = X.toRepresentation g (P v) := by
    intro g v
    apply Subtype.ext
    rw [hP]
    show μ z (μ g v) - c • μ g v = μ g (P v : V)
    rw [hP, map_sub, map_smul, hcomm]
  let φL : V →ₗ[ℂ] Y := a.toIntertwiningMap.toLinearMap ∘ₗ P
  have hφ : ∀ (g : G) (v : V), φL (μ g v) = τ g (φL v) := by
    intro g v
    show a.toIntertwiningMap (P (μ g v)) = τ g (a.toIntertwiningMap (P v))
    rw [hPg]
    exact Representation.IntertwiningMap.isIntertwining _ _ a.toIntertwiningMap g (P v)
  by_cases hex : ∃ v, φL v ≠ 0
  · obtain ⟨v, hv⟩ := hex
    exact Or.inl ⟨φL.intertwiningMap_of_isIntertwiningMap μ τ hφ, v, hv⟩
  · push_neg at hex
    right
    intro v
    have h1 : P v = 0 := by
      rw [← a.symm_apply_apply (P v)]
      change a.symm (φL v) = 0
      rw [hex v]
      exact map_zero a.symm.toIntertwiningMap
    have h2 : (P v : V) = 0 := by rw [h1]; rfl
    rw [hP] at h2
    exact sub_eq_zero.1 h2
end GlobalTheory.CompanionTheory.Hypotheses₂.TDSwap
