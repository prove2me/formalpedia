-- Prove2me | solution 1 for GlobalTheory.GamFree.isOfFinOrder_of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T19:14:50.854801+00:00
-- url     : https://prove2.me/submissions/0fd3fb51-42a9-49b9-83a0-9398832c2271

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_72.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ProdCastLESucc
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_22.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BoundedPowOfTriangularIsometry
import Definitions.hex_32.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOfFinOrderOfBounded
import Theorems.hex_bd.hex_53.Thm_GlobalTheory_IntegralMultiples_exists_int_smul_mem
import Theorems.hex_77.hex_42.Thm_GlobalTheory_LatFin_exists_common_den
import Theorems.hex_4d.hex_34.Thm_GlobalTheory_LatFin_exists_int_smul_mem
import Theorems.hex_27.hex_19.Thm_GlobalTheory_LatFin_finite_bounded


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open scoped nonZeroDivisors ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.GamFree
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
omit [IsCMField E]
namespace GlobalTheory.GamFree
theorem _root_.solution (Ψ : Finset (E →+* ℂ))
    (hΨ : ∀ τ : E →+* ℂ, τ ∈ Ψ ↔ ComplexEmbedding.conjugate τ ∉ Ψ)
    (Λ : Submodule (𝓞 E) (Fin r → E)) (hfg : Λ.FG)
    (hsp : Submodule.span E (Λ : Set (Fin r → E)) = ⊤) (γ : GL (Fin r) E)
    (hγ : ∀ v ∈ Λ, (γ : Matrix (Fin r) (Fin r) E) *ᵥ v ∈ Λ) (R : ℝ)
    (hR : ∀ (τ : Ψ) (k : ℕ) (a b : Fin r), ‖τ.1 (((γ : Matrix (Fin r) (Fin r) E) ^ k) a b)‖ ≤ R) :
    IsOfFinOrder γ := by
  by_contra hfin
  have hinj := injective_pow_iff_not_isOfFinOrder.mpr hfin
  obtain ⟨k, hk, hi⟩ := LatFin.exists_common_den Λ hfg
  choose l hl hm using fun b : Fin r => LatFin.exists_int_smul_mem Λ hsp (Pi.single b 1)
  have hS := Set.Finite.pi' fun _ : Fin r => Set.Finite.pi' fun b : Fin r =>
    LatFin.finite_bounded Ψ hΨ (k * l b) (mul_ne_zero hk (hl b)) R
  have hpow : ∀ n : ℕ, ∀ v ∈ Λ, ((γ : Matrix (Fin r) (Fin r) E) ^ n) *ᵥ v ∈ Λ := by
    intro n
    induction n with
    | zero => intro v hv; simpa using hv
    | succ n ih => intro v hv; rw [pow_succ, ← Matrix.mulVec_mulVec]; exact ih _ (hγ v hv)
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => fun a b => ((γ : Matrix (Fin r) (Fin r) E) ^ n) a b) (fun m n h => ?_)
    (fun n => ?_) hS
  · apply hinj
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val]
    exact h
  · intro a b
    refine ⟨?_, fun τ => hR τ n a b⟩
    have := hi _ (hpow n _ (hm b)) a
    rw [Matrix.mulVec_smul, Matrix.mulVec_single_one] at this
    rw [Int.cast_mul, mul_assoc, ← zsmul_eq_mul _ (l b)]
    exact this
end GlobalTheory.GamFree
