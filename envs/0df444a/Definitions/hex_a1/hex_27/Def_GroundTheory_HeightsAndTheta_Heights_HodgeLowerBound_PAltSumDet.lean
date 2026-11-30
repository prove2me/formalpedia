-- Prove2me | Definitions.hex_a1.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PAltSumDet
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PAltSumDet
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:02:57.525868+00:00
-- url     : https://prove2.me/theorems/a127c216-ddf9-507b-aad6-d879b57cea95
-- title:
--   PAlt Sum Det
-- statement:
--   Definitions and structural lemmas for PAlt Sum Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PAltSumDet.lean

import Mathlib
import Definitions.hex_c4.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFibreSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
namespace AltSumDet
def form (N r : ℕ) (V : (Fin r → Fin N) → ℂ) : MultilinearMap ℂ (fun _ : Fin r => Fin N → ℂ) ℂ :=
  ∑ q : Fin r → Fin N, V q • (MultilinearMap.mkPiAlgebra ℂ (Fin r) ℂ).compLinearMap
    (fun a => LinearMap.proj (q a))
theorem form_apply (N r : ℕ) (V : (Fin r → Fin N) → ℂ) (w : Fin r → Fin N → ℂ) :
    form N r V w = ∑ q, (∏ a, w a (q a)) * V q := by
  simp [form, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, mul_comm]
theorem sum_eq_zero_of_eq (N r : ℕ) (V : (Fin r → Fin N) → ℂ)
    (hV : ∀ q (σ : Equiv.Perm (Fin r)), V (q ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * V q)
    (w : Fin r → Fin N → ℂ) (i j : Fin r) (hw : w i = w j) (hij : i ≠ j) :
    ∑ q, (∏ a, w a (q a)) * V q = 0 := by
  have hw' : ∀ a, w (Equiv.swap i j a) = w a := by
    intro a
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hw]
    · rw [h2, hw]
    · rfl
  have hterm : ∀ q : Fin r → Fin N,
      (∏ a, w a ((q ∘ Equiv.swap i j) a)) * V (q ∘ Equiv.swap i j) = -((∏ a, w a (q a)) * V q) := by
    intro q
    have hp : ∏ a, w a ((q ∘ Equiv.swap i j) a) = ∏ a, w a (q a) := by
      calc ∏ a, w a ((q ∘ Equiv.swap i j) a)
          = ∏ a, w (Equiv.swap i j a) (q (Equiv.swap i j a)) := by
            refine Finset.prod_congr rfl fun a _ => ?_
            rw [hw' a]; rfl
        _ = ∏ a, w a (q a) := Equiv.prod_comp (Equiv.swap i j) (fun a => w a (q a))
    rw [hp, hV, Equiv.Perm.sign_swap hij]
    simp
  let e : (Fin r → Fin N) ≃ (Fin r → Fin N) := (Equiv.swap i j).arrowCongr (Equiv.refl (Fin N))
  have he : ∀ q, e q = q ∘ Equiv.swap i j := by
    intro q
    ext a
    simp [e, Equiv.arrowCongr_apply, Equiv.symm_swap]
  have hS : ∑ q, (∏ a, w a (q a)) * V q = -∑ q, (∏ a, w a (q a)) * V q := by
    rw [← Finset.sum_neg_distrib]
    conv_lhs => rw [← Equiv.sum_comp e (fun q => (∏ a, w a (q a)) * V q)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [he q]
    exact hterm q
  linear_combination (1 / 2 : ℂ) * hS
def altForm (N r : ℕ) (V : (Fin r → Fin N) → ℂ)
    (hV : ∀ q (σ : Equiv.Perm (Fin r)), V (q ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * V q) :
    (Fin N → ℂ) [⋀^Fin r]→ₗ[ℂ] ℂ :=
  { form N r V with
    map_eq_zero_of_eq' := fun w i j hw hij => by
      change form N r V w = 0
      rw [form_apply]
      exact sum_eq_zero_of_eq N r V hV w i j hw hij }
end AltSumDet
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree


