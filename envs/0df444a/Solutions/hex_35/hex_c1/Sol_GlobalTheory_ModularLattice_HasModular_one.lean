-- Prove2me | solution 1 for GlobalTheory.ModularLattice.HasModular.one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:09:46.013287+00:00
-- url     : https://prove2.me/submissions/aca9fdae-c4f0-42b3-8a57-10d57f218d3f

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul
import Theorems.hex_d7.hex_0e.Thm_GlobalTheory_ModularLattice_map_algebraMap
import Theorems.hex_b3.hex_e1.Thm_GlobalTheory_ModularLattice_int_mul_mem
import Theorems.hex_f3.hex_d7.Thm_P2M_GlobalTheory_ModularLattice_add_mem__f2c84bc6e1e5
import Theorems.hex_86.hex_72.Thm_GlobalTheory_ModularLattice_conj_mul_mem
import Theorems.hex_8c.hex_01.Thm_GlobalTheory_ModularLattice_conj_inv_mem
import Theorems.hex_b3.hex_32.Thm_GlobalTheory_ModularLattice_HasModular_scale
import Theorems.hex_c7.hex_5c.Thm_GlobalTheory_ModularLattice_HasModular_mul_ideal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.ModularLattice
variable {E : Type} [Field E] [NumberField E]
variable {d : ℕ}
variable {σ : E →+* E} {h : (Fin d → E) → (Fin d → E) → E}
namespace GlobalTheory.ModularLattice
namespace HasModular
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (hadd : ∀ y x x', h y (x + x') = h y x + h y x')
    (hsm : ∀ y (a : E) x, h y (a • x) = a * h y x) (hsy : ∀ x y, h y x = σ (h x y)) (hd : Even d)
    (hun : ∀ p : Ideal (𝓞 E), p.IsMaximal → ∃ θ, conjO σ θ - θ ∉ p) {A : FractionalIdeal (𝓞 E)⁰ E} (hA0 : A ≠ 0)
    (hAσ : ∀ z ∈ A, σ z ∈ A) (hA : HasModular h A) : HasModular h 1 := by
  obtain ⟨a, ha0, haA⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger hA0
  set e := algebraMap (𝓞 E) E a with he
  have he0 : e ≠ 0 := fun h => ha0 (RingOfIntegers.ext h)
  have hσe0 : σ e ≠ 0 := fun h => he0 (by rw [← hσ e, h, map_zero])
  let b := FractionalIdeal.spanSingleton (𝓞 E)⁰ e⁻¹
  let b' := FractionalIdeal.spanSingleton (𝓞 E)⁰ (σ e)⁻¹
  have hb : b ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.2 (inv_ne_zero he0)
  have hb' : b' ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.2 (inv_ne_zero hσe0)
  have h1 : ∀ z ∈ b, σ z ∈ b' := by
    intro z hz
    obtain ⟨o, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hz
    rw [Algebra.smul_def, map_mul, map_algebraMap, map_inv₀]
    exact int_mul_mem _ _ (FractionalIdeal.mem_spanSingleton_self _ _)
  have h2 : ∀ z ∈ b', σ z ∈ b := by
    intro z hz
    obtain ⟨o, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hz
    rw [Algebra.smul_def, map_mul, map_algebraMap, map_inv₀, hσ]
    exact int_mul_mem _ _ (FractionalIdeal.mem_spanSingleton_self _ _)
  have hB := hA.scale hσ hadd hsm hsy hb (b' := b') fun z => ⟨h2 z, fun hz => hσ z ▸ h1 _ hz⟩
  have hbb : ∀ z ∈ b * b', σ z ∈ b * b' := by
    intro z hz
    refine FractionalIdeal.mul_induction_on (C := fun z => σ z ∈ b * b') hz (fun t ht u hu => ?_) (fun x y hx hy => ?_)
    · rw [map_mul, mul_comm (σ t)]; exact FractionalIdeal.mul_mem_mul (h2 u hu) (h1 t ht)
    · rw [map_add]; exact add_mem' _ hx hy
  have hB0 : A * b * b' ≠ 0 := mul_ne_zero (mul_ne_zero hA0 hb) hb'
  have hBσ : ∀ z ∈ A * b * b', σ z ∈ A * b * b' := by
    rw [mul_assoc]; exact conj_mul_mem hAσ hbb
  have hB1 : (1 : E) ∈ A * b * b' := by
    have := FractionalIdeal.mul_mem_mul (FractionalIdeal.mul_mem_mul (int_mul_mem A (conjO σ a) haA)
      (FractionalIdeal.mem_spanSingleton_self (𝓞 E)⁰ e⁻¹)) (FractionalIdeal.mem_spanSingleton_self (𝓞 E)⁰ (σ e)⁻¹)
    rwa [← map_algebraMap, ← he, show σ e * e * e⁻¹ * (σ e)⁻¹ = 1 by field_simp] at this
  have hle : (A * b * b')⁻¹ ≤ 1 := by
    intro z hz
    simpa using (FractionalIdeal.mem_inv_iff hB0).1 hz 1 hB1
  obtain ⟨I, hI⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hle
  have := HasModular.mul_ideal hσ hadd hsm hsy hd hun I
    (FractionalIdeal.coeIdeal_ne_zero.1 (hI ▸ inv_ne_zero hB0)) (by
      intro o ho
      have h3 := FractionalIdeal.mem_coeIdeal_of_mem (𝓞 E)⁰ (P := E) ho
      rw [hI] at h3
      have h4 := conj_inv_mem hσ hB0 hBσ _ h3
      rw [← hI] at h4
      obtain ⟨c, hc, e⟩ := (FractionalIdeal.mem_coeIdeal _).1 h4
      rw [map_algebraMap] at e
      rwa [← IsFractionRing.injective (𝓞 E) E e]) _ hB0 hBσ hB
  rwa [hI, mul_inv_cancel₀ hB0] at this
end HasModular
end GlobalTheory.ModularLattice
