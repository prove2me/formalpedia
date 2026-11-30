-- Prove2me | solution 1 for GlobalTheory.Harm.integral_harmonic_on_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:48:23.220287+00:00
-- url     : https://prove2.me/submissions/014814f5-9064-48b5-8249-4978c1bb292a

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_6e.hex_8f.Thm_GlobalTheory_Harm_minorProd_mem_Ha
import Theorems.hex_66.hex_a1.Thm_GlobalTheory_Harm_pushLetters_xForm
import Theorems.hex_95.hex_d2.Thm_GlobalTheory_Harm_pushLetters_yForm
import Theorems.hex_af.hex_75.Thm_GlobalTheory_Harm_pow_zsmul_mem_Ha
import Theorems.hex_68.hex_bd.Thm_GlobalTheory_Harm_pushLetters_eq_colAct
import Theorems.hex_91.hex_8e.Thm_GlobalTheory_Harm_pushLetters_mem_rowHighest_iff
import Theorems.hex_17.hex_d4.Thm_GlobalTheory_Harm_map_pushLetters_Ha
import Theorems.hex_68.hex_25.Thm_GlobalTheory_Harm_mem_symO_pi_one_iff
import Theorems.hex_d5.hex_d9.Thm_GlobalTheory_Harm_Ha_pi_one_eq_span
import Theorems.hex_a1.hex_45.Thm_GlobalTheory_Harm_fg_Ha
import Theorems.hex_9a.hex_5d.Thm_GlobalTheory_Harm_span_Ha

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix NumberField
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open GlobalTheory GlobalTheory.Harm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {K : Type*} [Field K]
  {T : Type*} {p q n : ℕ}
variable (τ : T → E →+* K) {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ}
  {Λ Λ' : Submodule (𝓞 E) (Fin n → E)} {P : Poly K T p q (Fin n)}
variable [NumberField K]
variable [Fintype T]
variable (c c' Λ)
namespace GlobalTheory.Harm
theorem _root_.solution (hfg : Λ.FG)
    (hspan : Submodule.span E (Λ : Set (Fin n → E)) = ⊤) :
    (∀ (e : T → Fin p → Fin n → E) (f : T → Fin q → Fin n → E), (∀ t a, e t a ∈ Λ) →
      (∀ t b, f t b ∈ Λ) → (∀ t a b, herm 1 (e t a) (f t b) = 0) →
      minorProd c c' (fun t a k => τ t (e t a k)) (fun t b k => τ t (cc (f t b k))) ∈
        Ha τ c c' Λ) ∧
    ((Ha τ c c' Λ).FG ∧
      Submodule.span K (Ha τ c c' Λ : Set (Poly K T p q (Fin n))) = rowHighest K c c') ∧
    ((∀ P, P ∈ symO p q τ (Submodule.pi Set.univ fun _ : Fin n => (1 : Submodule (𝓞 E) E)) ↔
        ∀ m, IsIntegral ℤ (coeff m P)) ∧
      Ha τ c c' (Submodule.pi Set.univ fun _ : Fin n => (1 : Submodule (𝓞 E) E)) =
        Submodule.span (𝓞 K) (MvPolynomial.map (Int.castRingHom K) ''
          (rowHighest ℤ (κ := Fin n) c c' : Set (Poly ℤ T p q (Fin n))))) ∧
    (∀ γ : GL (Fin n) E, (∀ x y, herm 1 (γ.val *ᵥ x) (γ.val *ᵥ y) = herm 1 x y) →
      ∀ F, F = colAct K T p q (Fin n)
          (fun t => Matrix.GeneralLinearGroup.map ((τ t).comp (ccHom E)) γ) →
        (∀ t a (v : Fin n → E),
          F (xForm t a fun k => τ t (v k)) = xForm t a fun k => τ t ((γ.val *ᵥ v) k)) ∧
        (∀ t b (v : Fin n → E),
          F (yForm t b fun k => τ t (cc (v k))) = yForm t b fun k => τ t (cc ((γ.val *ᵥ v) k))) ∧
        (∀ P, F P ∈ rowHighest K c c' ↔ P ∈ rowHighest K c c') ∧
        F '' (Ha τ c c' Λ : Set (Poly K T p q (Fin n))) =
          Ha τ c c' (Λ.map (γ.val.mulVecLin.restrictScalars (𝓞 E)))) ∧
    ∀ (Λ' : Submodule (𝓞 E) (Fin n → E)) (M : ℤ), (∀ v ∈ Λ, M • v ∈ Λ') →
      ∀ P ∈ Ha τ c c' Λ, M ^ typeDegree c c' • P ∈ Ha τ c c' Λ' := by
  refine ⟨fun e f => minorProd_mem_Ha τ c c', ⟨fg_Ha τ c c' hfg, span_Ha τ c c' hspan⟩,
    ⟨fun P => mem_symO_pi_one_iff τ, Ha_pi_one_eq_span τ c c'⟩, ?_, fun Λ' M h P hP => ?_⟩
  · rintro γ hγ _ rfl
    simp only [← pushLetters_eq_colAct τ hγ, pushLetters_xForm, pushLetters_yForm,
      pushLetters_mem_rowHighest_iff τ hγ, implies_true, true_and]
    rw [← map_pushLetters_Ha τ c c' hγ]; rfl
  · exact pow_zsmul_mem_Ha τ h hP
end GlobalTheory.Harm
