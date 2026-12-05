-- Prove2me | solution 1 for GlobalTheory.IntTate.small_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:49:37.317712+00:00
-- url     : https://prove2.me/submissions/3943eb15-4864-42b5-b117-512fa904487a

import Mathlib
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_d7.hex_81.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_Inertia
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
import Definitions.hex_ae.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralTateInertiaCyclotomicTwistTorsion
import Theorems.hex_31.hex_dc.Thm_GlobalTheory_IntTate_norm_gal
import Theorems.hex_d7.hex_d1.Thm_GlobalTheory_IntTate_exists_gamma
import Theorems.hex_40.hex_e6.Thm_GlobalTheory_IntTate_estimate
import Theorems.hex_be.hex_5e.Thm_GlobalTheory_IntTate_ax
import Theorems.hex_ec.hex_01.Thm_GlobalTheory_IntTate_norm_chi_pow
import Theorems.hex_30.hex_84.Thm_GlobalTheory_IntTate_move_le
import Theorems.hex_3c.hex_75.Thm_GaloisNormAlt_Bridge_RingBasics_norm_gal
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_aa.hex_e8.Thm_GroundTheory_PAdicHodge_one_le_axConstant
import Theorems.hex_1c.hex_41.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnramifiedExtensions_exists_primitiveRoot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.KZ GlobalTheory.Glue
noncomputable section
open GlobalTheory GlobalTheory.IntTate
open Polynomial GlobalTheory.CycTrace
variable {l : ℕ} [hl : Fact l.Prime] {W : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace GlobalTheory.IntTate
theorem _root_.solution (hW : IntVal W) (j : ℕ) (hj : 1 ≤ j) : Small (W := W) j ⊤ := by
  have hp := hl.out
  have : NeZero ((l : ℕ) : PadicAlgCl l) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hp.one_lt
  have hq0 : (0 : ℝ) < (l : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hq1 : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl1
  have hA : 1 ≤ GroundTheory.PAdicHodge.axConstant l := GroundTheory.PAdicHodge.one_le_axConstant
  set A := GroundTheory.PAdicHodge.axConstant l
  set D : ℝ := 3 * (l * A) with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (4 * D) by positivity) hq1
  obtain ⟨γ, hγ, hγ1⟩ := exists_gamma hW n j hj
  set δ := ‖1 - chi W γ ^ j‖ with hδ
  have hδ0 : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 hγ1.symm)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (4 * D) by positivity) hq1
  have : NeZero (l ^ (n + m + 1)) := ⟨(pow_pos hp.pos _).ne'⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl l) (l ^ (n + m + 1))
  have hw : IsPrimitiveRoot (z ^ (l ^ m)) (l ^ (n + 1)) := hz.pow (pow_pos hp.pos _) (by ring)
  refine ⟨2 * (D / δ + D), fun x ε H => ?_⟩
  have hε : 0 ≤ ε := (norm_nonneg _).trans (H 1 trivial)
  obtain ⟨y₀, hy₀, h₀⟩ := ax (W := W) (z ^ l ^ m) x _ fun σ h => move_le j n _ hw x ε σ h (H σ trivial)
  obtain ⟨y, hy, h₁⟩ := ax (W := W) z x _ fun σ h => move_le j (n + m) _ hz x ε σ h (H σ trivial)
  obtain ⟨b, hb1, hb2⟩ := estimate hW n m z hz γ (hγ _ hw.pow_eq_one) (chi W γ ^ j) y₀ y hy₀ hy
  have ha1 : ((l : ℝ)⁻¹) ^ (n + 1) ≤ 1 / (4 * D) := (pow_le_pow_of_le_one hq0.le hq1.le (by omega)).trans hn.le
  have ha2 : ((l : ℝ)⁻¹) ^ (n + m + 1) ≤ 1 / (4 * D) := (pow_le_pow_of_le_one hq0.le hq1.le (by omega)).trans hn.le
  have ha3 : ((l : ℝ)⁻¹) ^ (n + m + 1) ≤ δ / (4 * D) := (pow_le_pow_of_le_one hq0.le hq1.le (by omega)).trans hm.le
  have hX := norm_nonneg x
  set u := ε + 1 / (4 * D) * ‖x‖ with hu
  set v := ε + δ / (4 * D) * ‖x‖ with hv
  have hu0 : 0 ≤ u := by positivity
  have hv0 : ε ≤ v := le_add_of_nonneg_right (by positivity)
  have k0 : ‖x - y₀‖ ≤ A * u := h₀.trans (by rw [hu]; gcongr)
  have k1 : ‖x - y‖ ≤ A * u := h₁.trans (by rw [hu]; gcongr)
  have k2 : ‖x - y‖ ≤ A * v := h₁.trans (by rw [hv]; gcongr)
  have k3 : ‖y - y₀‖ ≤ 2 * (A * u) := by
    have e : y - y₀ = (x - y₀) - (x - y) := by ring
    rw [e]; refine (norm_sub_le _ _).trans ?_; linarith
  have k4 : ‖γ y - emb l (chi W γ ^ j) * y‖ ≤ 3 * (A * v) := by
    have e : γ y - emb l (chi W γ ^ j) * y =
        (γ x - emb l (chi W γ ^ j) * x) - γ (x - y) + emb l (chi W γ ^ j) * (x - y) := by
      rw [map_sub]; ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    rw [norm_gal, norm_mul, norm_chi_pow, one_mul]
    have := H γ trivial
    nlinarith
  have k5 : ‖x‖ ≤ ‖b‖ + D * u := by
    have e : x = b - (b - y₀) + (x - y₀) := by ring
    have h1 : ‖x‖ ≤ ‖b‖ + ‖b - y₀‖ + ‖x - y₀‖ := by
      conv_lhs => rw [e]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    have h2 : ‖b - y₀‖ ≤ l * (2 * (A * u)) := hb1.trans (by gcongr)
    have h3 : A * u ≤ l * (A * u) := le_mul_of_one_le_left (by positivity) hl1.le
    rw [hD]; linarith
  have k6 : ‖b‖ ≤ D * v / δ := by
    rw [le_div_iff₀ hδ0, mul_comm]
    refine hb2.trans ((mul_le_mul_of_nonneg_left k4 (by positivity)).trans (le_of_eq ?_))
    rw [hD]; ring
  have e1 : D * u = D * ε + ‖x‖ / 4 := by rw [hu]; field_simp
  have e2 : D * v / δ = D / δ * ε + ‖x‖ / 4 := by rw [hv]; field_simp
  linarith
end GlobalTheory.IntTate
