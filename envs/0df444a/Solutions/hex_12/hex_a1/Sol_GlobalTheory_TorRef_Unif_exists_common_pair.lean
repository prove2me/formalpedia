-- Prove2me | solution 1 for GlobalTheory.TorRef.Unif.exists_common_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:17:50.820204+00:00
-- url     : https://prove2.me/submissions/f79ad231-c91b-4e36-95b9-98ffcab261f1

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_3a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMapHolds
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_ad.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPhiDivNsmul
import Definitions.hex_43.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsSide
import Definitions.hex_34.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SurjectiveOfFiniteLift
import Definitions.hex_b2.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolPull
import Definitions.hex_2e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolOfFiniteSurjective
import Definitions.hex_68.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformHolds
import Theorems.hex_88.hex_1e.Thm_Formalism_L2_FormalSeriesBounds_Cart_Good_comb
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_c2.hex_cd.Thm_GlobalTheory_PolScale_isPol_scale
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.Unif
namespace GlobalTheory.TorRef.Unif
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
    {l₁ l₂ : Level H} {Xo₁ : Moduli D l₁} {Xo₂ : Moduli D l₂} {c₁ : Coeff l₁} {c₂ : Coeff l₂}
    (Z₁ : GMod Xo₁ c₁) (Z₂ : GMod Xo₂ c₂) {ψ φ : InvFun (𝓞 E)} {k : ℕ} (hψ : IsTwInv H ψ) (hφ : IsTwInv H φ)
    (h₁ : PolRay ψ φ k Z₁) (d₁ : ∀ a b, ∃ BD, IsPhiDiv (comb a ψ b φ) Z₁ BD)
    (h₂ : PolRay ψ φ k Z₂) (d₂ : ∀ a b, ∃ BD, IsPhiDiv (comb a ψ b φ) Z₂ BD) :
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ (∃ BD, IsPol (comb A ψ B φ) (A * k) Z₁ BD) ∧
      (∃ BD, IsPol (comb A ψ B φ) (A * k) Z₂ BD) := by
  obtain ⟨b₁, N₁, T₁, hb₁, hN₁, r₁⟩ := h₁
  obtain ⟨b₂, N₂, T₂, hb₂, hN₂, r₂⟩ := h₂
  set s := T₁ + T₂ + 1 with hs
  have hT₁ : T₁ ≤ N₂ * b₁ * s := le_trans (by omega) (Nat.le_mul_of_pos_left s (Nat.mul_pos hN₂ hb₁))
  have hT₂ : T₂ ≤ N₁ * b₂ * s := le_trans (by omega) (Nat.le_mul_of_pos_left s (Nat.mul_pos hN₁ hb₂))
  obtain ⟨P₁, hP₁⟩ := r₁ _ hT₁
  obtain ⟨P₂, hP₂⟩ := r₂ _ hT₂
  obtain ⟨Q₁, hQ₁⟩ := d₁ (b₂ * (N₁ * (N₂ * b₁ * s))) (b₂ * b₁)
  obtain ⟨Q₂, hQ₂⟩ := d₂ (b₁ * (N₂ * (N₁ * b₂ * s))) (b₁ * b₂)
  have k₁ := GlobalTheory.PolScale.isPol_scale _ H D _ Xo₁ c₁ Z₁ ψ φ _ _ b₂ _ P₁ Q₁ hψ hφ hb₂ hP₁ hQ₁
  have k₂ := GlobalTheory.PolScale.isPol_scale _ H D _ Xo₂ c₂ Z₂ ψ φ _ _ b₁ _ P₂ Q₂ hψ hφ hb₁ hP₂ hQ₂
  have e₁ : b₁ * (N₂ * (N₁ * b₂ * s)) = b₂ * (N₁ * (N₂ * b₁ * s)) := by ring
  have e₂ : b₁ * b₂ = b₂ * b₁ := by ring
  have e₃ : b₂ * (N₁ * (N₂ * b₁ * s) * k) = b₂ * (N₁ * (N₂ * b₁ * s)) * k := by ring
  have e₄ : b₁ * (N₂ * (N₁ * b₂ * s) * k) = b₂ * (N₁ * (N₂ * b₁ * s)) * k := by ring
  rw [e₃] at k₁
  rw [e₄, e₁, e₂] at k₂
  exact ⟨_, _, Nat.mul_pos hb₂ (Nat.mul_pos hN₁ (Nat.mul_pos (Nat.mul_pos hN₂ hb₁) (by omega))), Nat.mul_pos hb₂ hb₁,
    ⟨Q₁, k₁⟩, ⟨Q₂, k₂⟩⟩
end GlobalTheory.TorRef.Unif
