-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.LTB.uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:42:31.853244+00:00
-- url     : https://prove2.me/submissions/95a80b2d-c9d2-4908-a42e-0ffd456f4102

import Mathlib
import Definitions.hex_e6.hex_1d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGLLatBasisOfIsSplitEquiv
import Definitions.hex_99.hex_d4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ThetaAtRootAlt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
theorem _root_.solution {x₀ : O} (hx : x₀ ∈ IsLocalRing.maximalIdeal O) {c : O}
    (hc : C c ∈ Ideal.span {X - C x₀}) : c = 0 := by
  obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.1 hc
  have hrec : ∀ n, coeff n f = x₀ * coeff (n + 1) f := by
    intro n
    have h := congrArg (fun g => coeff (n + 1) g) hf
    simp only [mul_sub, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C,
      PowerSeries.coeff_C, Nat.succ_ne_zero, if_false] at h
    linear_combination h
  have hpow : ∀ n, coeff 0 f = x₀ ^ n * coeff n f := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [ih, hrec n]; ring
  have hall : ∀ n : ℕ, coeff 0 f ≡ 0 [SMOD ((IsLocalRing.maximalIdeal O) ^ n • ⊤ : Submodule O O)] := by
    intro n
    rw [SModEq.zero]
    have hmem := Submodule.smul_mem_smul
      (Ideal.mul_mem_right (coeff n f) _ (Ideal.pow_mem_pow hx n)) (Submodule.mem_top : (1 : O) ∈ ⊤)
    rw [hpow n]
    simpa using hmem
  have hcoef0 : coeff 0 f = 0 := by
    first
    | exact IsHausdorff.haus inferInstance _ hall
    | exact IsHausdorff.haus' _ hall
  have h0 := congrArg (fun g => coeff 0 g) hf
  simp only [mul_sub, map_sub, PowerSeries.coeff_zero_mul_X, PowerSeries.coeff_mul_C, hcoef0,
    PowerSeries.coeff_zero_C] at h0
  linear_combination -h0
end Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
