-- Prove2me | solution 1 for Auto.integrable_bigH_mul_bigVphase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:58:43.235973+00:00
-- url     : https://prove2.me/submissions/7e47cc2a-d31d-482c-b9e4-5d6a2a91577d

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_3a.hex_a9.Thm_Auto_integrable_bigH_mul
public import Theorems.hex_38.hex_f2.Thm_Auto_bigH_mul_bigVphase_eq

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
namespace Auto
theorem _root_.solution {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (θ : ℝ) :
    Integrable (fun x ↦ bigH f x * bigVphase f θ x) μ := by
  rw [funext fun x ↦ bigH_mul_bigVphase_eq f θ x]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((((integrable_bigH_mul hf i j).const_mul (eZ ((i : ℤ) - (j : ℤ)) θ))).im).const_mul _
end Auto
