-- Prove2me | solution 1 for GlobalTheory.UCls.Det.exists_herm_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:46:31.008795+00:00
-- url     : https://prove2.me/submissions/2f400128-9fc0-4cd5-9409-bdb872cbd787

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_fa.hex_54.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_SmulBasisMemHatIff
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_dc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisAutMemAdelicCompletionIntegral
import Theorems.hex_c6.hex_e3.Thm_GlobalTheory_UCls_Det_herm_smul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Det
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.UCls.Det
theorem _root_.solution (hr : 1 ≤ r) {G : Matrix (Fin r) (Fin r) E} {Λ : Submodule (𝓞 E) (Fin r → E)}
    (h : SelfDualLat G Λ) (P : Ideal (𝓞 E)) (hP : P ≠ ⊤) :
    ¬ ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ p ∈ P, (p : E) = herm G x y := by
  intro hcon
  obtain ⟨-, -, hfg, hsp, hsd⟩ := h
  have key : ∀ a : E, (∀ p ∈ P, IsIntegral ℤ (a * p)) → IsIntegral ℤ a := by
    intro a ha
    have hne : Λ ≠ ⊥ := by
      rintro rfl
      have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
      simp at hsp
    have h1 : ∀ x ∈ Λ, a • x ∈ Λ := by
      intro x hx
      refine (hsd _).1 fun y hy => ?_
      obtain ⟨p, hp, e⟩ := hcon x hx y hy
      rw [herm_smul_left, ← e]
      exact ha p hp
    have := isIntegral_of_smul_mem_submodule Λ hne hfg a h1
    exact isIntegral_trans (A := 𝓞 E) a this
  by_cases h0 : P = ⊥
  · subst h0
    have := key (2 : E)⁻¹ (fun p hp => by
      rw [Ideal.mem_bot] at hp
      subst hp
      simpa using isIntegral_zero)
    have h2 : IsIntegral ℤ (algebraMap ℚ E (2 : ℚ)⁻¹) := by simpa using this
    rw [isIntegral_algebraMap_iff (algebraMap ℚ E).injective] at h2
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
    have h3 : (2 * n : ℤ) = 1 := by
      have : ((2 * n : ℤ) : ℚ) = (1 : ℤ) := by
        simp only [eq_intCast] at hn
        push_cast
        rw [hn]; norm_num
      exact_mod_cast this
    omega
  · obtain ⟨a, ha, ha1⟩ := FractionalIdeal.exists_notMem_one_of_ne_bot (K := E) h0 hP
    apply ha1
    have hP0 : (P : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 := by simpa using h0
    have := key a fun p hp => by
      have hm : a * (p : E) ∈ (P : FractionalIdeal (𝓞 E)⁰ E)⁻¹ * P :=
        FractionalIdeal.mul_mem_mul ha (FractionalIdeal.mem_coeIdeal_of_mem _ hp)
      rw [inv_mul_cancel₀ hP0, FractionalIdeal.mem_one_iff] at hm
      obtain ⟨q, hq⟩ := hm
      rw [← hq]
      exact q.isIntegral_coe
    exact (FractionalIdeal.mem_one_iff _).2 ⟨⟨a, this⟩, rfl⟩
end GlobalTheory.UCls.Det
