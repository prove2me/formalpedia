-- Prove2me | Definitions.hex_7d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistIndexOfCoefficientFieldPlace
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistIndexOfCoefficientFieldPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:25:04.037686+00:00
-- url     : https://prove2.me/theorems/7d95a7e0-fa97-59f7-aa69-643ec70cc44c
-- title:
--   Exists Twist Index Of Coefficient Field Place
-- statement:
--   Definitions and structural lemmas for Exists Twist Index Of Coefficient Field Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTwistIndexOfCoefficientFieldPlace.lean

import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX
  GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
namespace GlobalTheory.HeightCounting.FormsStep.CoverPl
section SlopeTestRemainingChoices
variable {K : Type} [Field K]
def vRing (v : AddValuation K (WithTop ℤ)) : ValuationSubring K where
  carrier := {x | 0 ≤ v x}
  mul_mem' {a b} ha hb := by
    show 0 ≤ v (a * b)
    rw [v.map_mul]
    exact add_nonneg ha hb
  one_mem' := by
    show 0 ≤ v 1
    rw [v.map_one]
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (v.map_add a b)
  zero_mem' := by
    show 0 ≤ v 0
    rw [v.map_zero]
    exact le_top
  neg_mem' {a} ha := by
    show 0 ≤ v (-a)
    rw [v.map_neg]
    exact ha
  mem_or_inv_mem' x := by
    by_cases hx : 0 ≤ v x
    · exact Or.inl hx
    · right
      show 0 ≤ v x⁻¹
      by_contra hy
      push_neg at hx hy
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [v.map_zero] at hx
        exact absurd hx (not_lt.mpr le_top)
      have h1 : v x + v x⁻¹ = 0 := by
        rw [← v.map_mul, mul_inv_cancel₀ hx0, v.map_one]
      have h2 : v x + v x⁻¹ ≤ v x + 0 := add_le_add le_rfl hy.le
      rw [add_zero, h1] at h2
      exact absurd hx (not_lt.mpr h2)
theorem v_nonneg_int [NumberField K] (v : AddValuation K (WithTop ℤ)) (a : 𝓞 K) : 0 ≤ v (a : K) := by
  have h1 : IsIntegral ℤ (a : K) := NumberField.RingOfIntegers.isIntegral_coe a
  have h2 : IsIntegral (vRing v) (a : K) := h1.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
  have h3 : algebraMap (vRing v) K y ∈ vRing v := y.2
  rw [hy] at h3
  exact h3
end SlopeTestRemainingChoices
section Cen
variable {K : Type} [Field K] [NumberField K]
def cen (v : AddValuation K (WithTop ℤ)) : Ideal (𝓞 K) where
  carrier := {a | 0 < v (a : K)}
  add_mem' {a b} ha hb := by
    show 0 < v ((a : K) + (b : K))
    exact lt_of_lt_of_le (lt_min ha hb) (v.map_add _ _)
  zero_mem' := by
    show 0 < v (0 : K)
    rw [v.map_zero]
    exact WithTop.coe_lt_top 0
  smul_mem' c a ha := by
    show 0 < v ((c : K) * (a : K))
    rw [v.map_mul]
    exact lt_of_lt_of_le ha (le_add_of_nonneg_left (v_nonneg_int v c))
end Cen
section Main
end Main
end GlobalTheory.HeightCounting.FormsStep.CoverPl


