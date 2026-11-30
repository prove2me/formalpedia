-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.exists_pairing_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:08:49.397922+00:00
-- url     : https://prove2.me/submissions/c477d81f-b0a2-48b5-bcdf-b6b747f31485

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_1e.hex_f1.Thm_GroundTheory_Automorphic_SchurOrthogonality_isInvInvariant_of_isMulRightInvariant
import Theorems.hex_ea.hex_6f.Thm_GroundTheory_Automorphic_SchurOrthogonality_sameCentralCharacter_self
import Theorems.hex_4a.hex_af.Thm_GroundTheory_Automorphic_SchurOrthogonality_pairing_add_left
import Theorems.hex_87.hex_dc.Thm_GroundTheory_Automorphic_SchurOrthogonality_pairing_smul_left
import Theorems.hex_30.hex_cb.Thm_GroundTheory_Automorphic_SchurOrthogonality_pairing_add_right
import Theorems.hex_8e.hex_42.Thm_GroundTheory_Automorphic_SchurOrthogonality_pairing_smul_right
import Theorems.hex_7e.hex_bf.Thm_GroundTheory_Automorphic_SchurOrthogonality_pairing_add_w
import Theorems.hex_87.hex_31.Thm_GroundTheory_Automorphic_SchurOrthogonality_pairing_smul_w
import Theorems.hex_d8.hex_33.Thm_P2M_GroundTheory_Automorphic_SchurOrthogonality_pairing_add___3c087a757980
import Theorems.hex_af.hex_29.Thm_P2M_GroundTheory_Automorphic_SchurOrthogonality_pairing_smul___de6758777803
import Theorems.hex_91.hex_82.Thm_GroundTheory_Automorphic_SchurOrthogonality_pairing_apply_left
import Theorems.hex_8a.hex_d2.Thm_GroundTheory_Automorphic_SchurOrthogonality_pairing_apply_w
import Theorems.hex_f1.hex_24.Thm_GroundTheory_Automorphic_SchurOrthogonality_exists_smul_of_intertwining
import Theorems.hex_92.hex_1d.Thm_GroundTheory_Automorphic_SchurOrthogonality_exists_dual_apply_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  {Z : Subgroup G} [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution (hπ : IsAdmissible π) [π.IsIrreducible]
    (hπ2 : IsSquareIntegrable Z ν π) :
    ∃ k : ℂ, ∀ (v : V) (φ : smoothVectors (Representation.dual π)) (w : V)
      (ψ : smoothVectors (Representation.dual π)),
      pairing Z ν π π v φ w ψ = k * ((φ : Module.Dual ℂ V) w * (ψ : Module.Dual ℂ V) v) := by
  have := isInvInvariant_of_isMulRightInvariant Z ν
  have hc := sameCentralCharacter_self hπ2
  have h1 : ∀ (φ : smoothVectors (Representation.dual π)) (w : V), ∃ c : ℂ, ∀ (v : V) (ψ : smoothVectors (Representation.dual π)),
      pairing Z ν π π v φ w ψ = c * (ψ : Module.Dual ℂ V) v := by
    intro φ w
    let T : V →ₗ[ℂ] Module.Dual ℂ (smoothVectors (Representation.dual π)) :=
      LinearMap.mk₂ ℂ (fun v ψ => pairing Z ν π π v φ w ψ)
        (fun v₁ v₂ ψ => pairing_add_left hπ2 hπ2 hc hπ.1 hπ.1 v₁ v₂ φ w ψ)
        (fun c v ψ => by rw [smul_eq_mul]; exact pairing_smul_left c v φ w ψ)
        (fun v ψ₁ ψ₂ => pairing_add_right hπ2 hπ2 hc hπ.1 hπ.1 v φ w ψ₁ ψ₂)
        (fun c v ψ => by rw [smul_eq_mul]; exact pairing_smul_right c v φ w ψ)
    exact exists_smul_of_intertwining hπ T fun h v ψ => pairing_apply_left hc h v φ w ψ
  have h2 : ∀ (v : V) (ψ : smoothVectors (Representation.dual π)), ∃ c : ℂ, ∀ (w : V) (φ : smoothVectors (Representation.dual π)),
      pairing Z ν π π v φ w ψ = c * (φ : Module.Dual ℂ V) w := by
    intro v ψ
    let T : V →ₗ[ℂ] Module.Dual ℂ (smoothVectors (Representation.dual π)) :=
      LinearMap.mk₂ ℂ (fun w φ => pairing Z ν π π v φ w ψ)
        (fun w₁ w₂ φ => pairing_add_w hπ2 hπ2 hc hπ.1 hπ.1 v φ w₁ w₂ ψ)
        (fun c w φ => by rw [smul_eq_mul]; exact pairing_smul_w c v φ w ψ)
        (fun w φ₁ φ₂ => pairing_add_φ hπ2 hπ2 hc hπ.1 hπ.1 v φ₁ φ₂ w ψ)
        (fun c w φ => by rw [smul_eq_mul]; exact pairing_smul_φ c v φ w ψ)
    exact exists_smul_of_intertwining hπ T fun h w φ => pairing_apply_w hc h v φ w ψ
  obtain ⟨v₀, ψ₀, h₀⟩ := exists_dual_apply_eq_one hπ.1
  obtain ⟨k, hk⟩ := h2 v₀ ψ₀
  refine ⟨k, fun v φ w ψ => ?_⟩
  obtain ⟨c, hcφw⟩ := h1 φ w
  have hck : c = k * (φ : Module.Dual ℂ V) w := by
    have := hcφw v₀ ψ₀
    rw [h₀, mul_one] at this
    rw [← this, hk]
  rw [hcφw, hck]
  ring
end GroundTheory.Automorphic.SchurOrthogonality
