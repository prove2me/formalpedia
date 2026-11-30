-- Prove2me | solution 1 for Complex.mvBeta_addNat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:24:49.986268+00:00
-- url     : https://prove2.me/submissions/a49b11f8-af1e-4d01-a7fd-8f75641eaf34

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_46.hex_29.Def_Dirichlet_Beta_Complex_Basic
public import Theorems.hex_58.hex_e4.Thm_Complex_mvBeta_addNat_of_ne_neg_nat

set_option autoImplicit true
@[expose] public section
open Fintype
public section
noncomputable section
open Complex
variable {ι : Type*} [Fintype ι]
namespace Complex
theorem _root_.solution {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) (m : ι → ℕ) :
    mvBeta (fun i : ι => b i + (m i : ℂ)) * (ascPochhammer ℂ (∑ i, m i)).eval (∑ i, b i) =
    mvBeta b * ∏ i, (ascPochhammer ℂ (m i)).eval (b i) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hι =>
      let _ := hι
      simp [mvBeta]
  | inr hι =>
      let _ := hι
      apply mvBeta_addNat_of_ne_neg_nat (m := m)
      intro i k hik
      have hi : 0 < (b i).re := hb i
      rw [hik] at hi
      norm_num at hi
      linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
end Complex
