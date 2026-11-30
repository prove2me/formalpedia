-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.Bf_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:32:29.423132+00:00
-- url     : https://prove2.me/submissions/9ccf7b1b-2441-45b6-b190-229c4cf11443

import Definitions.hex_e3.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsPsi
import Definitions.hex_39.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_IsUnimodularCliffordLatticeStabilizer
import Theorems.hex_13.hex_e3.Thm_UpperTheory_V_Z_Sym_Loc_CP_coord_uniq
import Theorems.hex_fc.hex_8e.Thm_UpperTheory_V_Z_Sym_Loc_CP_psi_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
variable {c t s : K} {ε : Oˣ} {β : Etau K τ}
omit [IsDomain O] [IsDiscreteValuationRing O]
namespace UpperTheory.V.Z.Sym.Loc.CP
theorem _root_.solution (L2 : IsUnit (2 : O)) (hc : c = (τ ^ 2 - 4) * algebraMap O K ε * s ^ 2) (hβ : QuadraticAlgebra.norm β * algebraMap O K ε * s ^ 2 = 2 * t)
    {y₁ y₂ : Etau K τ} (hg : (y₂ * star y₁).im ≠ 0) {Λ : Set (Etau K τ)}
    (h : ∀ b, b ∈ Λ ↔ ∃ p q : O, b = algebraMap O K p • y₁ + algebraMap O K q • y₂) {v w : K × Etau K τ} (hv : v ∈ S0 s β Λ) (hw : w ∈ S0 s β Λ) :
    Bf τ c t v w ∈ (algebraMap O K).range := by
  have hadd : ∀ a b, a ∈ Λ → b ∈ Λ → a + b ∈ Λ := by
    intro a b ha hb
    obtain ⟨p, q, rfl⟩ := (h _).1 ha
    obtain ⟨p', q', rfl⟩ := (h _).1 hb
    refine (h _).2 ⟨p + p', q + q', ?_⟩
    simp only [map_add, add_smul]
    abel
  have hsm : ∀ (r : O) a, a ∈ Λ → algebraMap O K r • a ∈ Λ := by
    intro r a ha
    obtain ⟨p, q, rfl⟩ := (h _).1 ha
    refine (h _).2 ⟨r * p, r * q, ?_⟩
    simp only [map_mul, smul_add, smul_smul]
  have h1 : y₁ ∈ Λ := (h _).2 ⟨1, 0, by simp⟩
  have key : (2 * Bf τ c t v w) • y₁ ∈ Λ := by
    rw [← psi_anti hc hβ v w y₁]
    exact hsm ε _ (hadd _ _ (hv _ (hw _ h1)) (hw _ (hv _ h1)))
  obtain ⟨p, q, e⟩ := (h _).1 key
  have e' : (2 * Bf τ c t v w) • y₁ + (0 : K) • y₂ = algebraMap O K p • y₁ + algebraMap O K q • y₂ := by
    rw [zero_smul, add_zero]
    exact e
  obtain ⟨e1, -⟩ := coord_uniq hg e'
  refine ⟨((L2.unit⁻¹ : Oˣ) : O) * p, ?_⟩
  have h2 : algebraMap O K ((L2.unit⁻¹ : Oˣ) : O) * 2 = 1 := by
    rw [← map_ofNat (algebraMap O K) 2, ← map_mul, IsUnit.val_inv_mul, map_one]
  rw [map_mul, ← e1, ← mul_assoc, h2, one_mul]
end UpperTheory.V.Z.Sym.Loc.CP
