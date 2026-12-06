-- Prove2me | Definitions.hex_d0.hex_28.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_E5
-- name    : RNotes_PartIII_Chapter02_Entry_2_1_2_E5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:36:37.4665+00:00
-- url     : https://prove2.me/theorems/d028e8e6-193c-5ba4-a00e-8ae4529ea8be
-- title:
--   Lost Notebook formalization support module PartIII.Chapter02.Entry_2_1_2_E5
-- statement:
--   Support module `RNotes.PartIII.Chapter02.Entry_2_1_2_E5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 43 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter02.Entry_2_1_2_E5 of the rnote repository at 10f18208.

import Definitions.hex_ea.hex_86.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_Appell
import Definitions.hex_92.hex_43.Def_RNotes_PartIII_Chapter06_Entry_6_3_1_Analytic
import Definitions.hex_e7.hex_4e.Def_RNotesQseries_Chapter14_Thm116
import Definitions.hex_e9.hex_69.Def_RNotesQseries_Pending_Chapter16_MBI_Proof
import Definitions.hex_6a.hex_2e.Def_RNotesQseries_Pending_RamanujanQuinticJTP
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 2.1.2: Euler's five-dissection in product form

This file proves the Euler five-dissection identity:

  qPochhammerInf q q = P0 q * (P2 q / P1 q - q - q^2 * P1 q / P2 q)

The proof route (formal -> analytic, reusing the 6.3.1 toolkit):
1. In ℂ⟦X⟧ with E = qPochInfPS ℂ, W = expand 25 E, A = section83A ℂ, B = section83B ℂ
2. The package gives:
   - E5_zero_mul_section83B_eq_expand_twentyfive_mul_section83A (E0*B = W*A)
   - E5_one_eq_neg_X_mul_expand_twentyfive_qPochInfPS (E1 = -X*W)
   - E5_zero_mul_two_eq_neg_one_sq_complex (E0*E2 = -E1^2)
   - qPochInfPS_five_dissection (E = E0+E1+E2)
3. Derive formally: E*A*B = W*(A^2 - X*A*B - X^2*B^2)
4. Evaluate analytically at q: E -> qPochhammerInf q q, W -> P0 q, A -> P2 q * P0 q, B -> P1 q * P0 q
5. Products via hasSum_coeff_mul lemmas, then field algebra (P0,P1,P2 ≠ 0)
-/

namespace RNotes.PartIII.Chapter02.Entry_2_1_2_E5

open PowerSeries
open Filter Topology
open scoped BigOperators
open RNotesQseries.PartIV.Ch19
open RNotesQseries.Pending.Ch16MBIProof
open RNotesQseries.Pending.RamanujanQuinticJTP
open RNotesQseries.Pending.JTPFormalPSPentagonal
open RNotesQseries.PartIII.Ch14Thm116
open RNotesQseries.PartI.Ch04 (eulerPentagonalInfiniteProduct eulerPentagonalProductFactor)
open RNotes.PartIII.Chapter02.Entry_2_1_2
open RNotes.Upstream
open RNotes.PartIII.Basic.QSeries
open RNotes.PartIII.Chapter06.Entry_6_3_1_Analytic

/-! ### Formal power series definitions -/

/-- E = qPochInfPS ℂ (the Euler product). -/
noncomputable abbrev E : ℂ⟦X⟧ := qPochInfPS ℂ

/-- W = expand 25 E (E(q^25) in compressed variable). -/
noncomputable abbrev W : ℂ⟦X⟧ := PowerSeries.expand 25 (by decide) E

/-- A = section83A ℂ = (q^10,q^15,q^25;q^25)_∞ in compressed variable. -/
noncomputable abbrev A : ℂ⟦X⟧ := section83A ℂ

/-- B = section83B ℂ = (q^5,q^20,q^25;q^25)_∞ in compressed variable. -/
noncomputable abbrev B : ℂ⟦X⟧ := section83B ℂ

/-! ### The five-dissection components -/

/-- E0 = E5 ℂ 0 = section5 ℂ 0 E (residue 0 mod 5 of Euler product). -/
noncomputable abbrev E0 : ℂ⟦X⟧ := E5 ℂ 0

/-- E1 = E5 ℂ 1 = section5 ℂ 1 E (residue 1 mod 5 of Euler product). -/
noncomputable abbrev E1 : ℂ⟦X⟧ := E5 ℂ 1

/-- E2 = E5 ℂ 2 = section5 ℂ 2 E (residue 2 mod 5 of Euler product). -/
noncomputable abbrev E2 : ℂ⟦X⟧ := E5 ℂ 2

/-! ### Key lemmas from the package -/

/-- E0 * B = W * A (from Chapter14_Thm116). -/
lemma E0B_eq_WA : E0 * B = W * A := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hζ : IsPrimitiveRoot ζ 5 := by
    simpa [ζ] using Complex.isPrimitiveRoot_exp 5 (by norm_num)
  rw [E0, B, W, A]
  exact E5_zero_mul_section83B_eq_expand_twentyfive_mul_section83A hζ

/-- E1 = -X * W (from Chapter16_MBI_Proof). -/
lemma E1_eq_neg_X_W : E1 = -PowerSeries.X * W := by
  rw [E1, W, E]
  exact E5_one_eq_neg_X_mul_expand_twentyfive_qPochInfPS ℂ

/-! ### Map lemmas for E5 -/

/-- map (section5 ℚ r φ) = section5 ℂ r (map φ). -/
private lemma map_section5_rat_complex (r : ℕ) (φ : ℚ⟦X⟧) :
    PowerSeries.map (algebraMap ℚ ℂ) (section5 ℚ r φ) =
      section5 ℂ r (PowerSeries.map (algebraMap ℚ ℂ) φ) := by
  ext n
  simp [section5, PowerSeries.coeff_mk, PowerSeries.coeff_map]
  split_ifs <;> norm_cast

/-- map (E5 ℚ r) = E5 ℂ r. -/
private lemma map_E5_rat_complex (r : ℕ) :
    PowerSeries.map (algebraMap ℚ ℂ) (E5 ℚ r) = E5 ℂ r := by
  rw [E5, E5, map_section5_rat_complex r (qPochInfPS ℚ), map_qPochInfPS (algebraMap ℚ ℂ)]

/-- E0 * E2 = -E1^2 (from Chapter16_MBI_Proof, mapped to ℂ). -/
lemma E0E2_eq_neg_E1_sq : E0 * E2 = -E1 ^ 2 := by
  rw [E0, E2, E1]
  have hmap := congrArg (PowerSeries.map (algebraMap ℚ ℂ))
    E5_zero_mul_two_eq_neg_one_sq_rat
  rw [map_mul, map_neg, map_pow, map_E5_rat_complex 0, map_E5_rat_complex 2,
    map_E5_rat_complex 1] at hmap
  exact hmap

/-- E = E0 + E1 + E2 (five-dissection of Euler product). -/
lemma E_dissection : E = E0 + E1 + E2 := by
  rw [E, E0, E1, E2]
  exact qPochInfPS_five_dissection ℂ

/-! ### The formal identity: E*A*B = W*(A^2 - X*A*B - X^2*B^2) -/

/-- The quadratic product identity: A^2 - X*A*B - X^2*B^2 = E * expand 5 E. -/
lemma quadratic_product :
    A ^ 2 - PowerSeries.X * A * B - PowerSeries.X ^ 2 * B ^ 2 =
      E * PowerSeries.expand 5 (by decide) E := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hζ : IsPrimitiveRoot ζ 5 := by
    simpa [ζ] using Complex.isPrimitiveRoot_exp 5 (by norm_num)
  rw [A, B, E]
  exact section83_quadratic_product hζ

/-- The main formal identity: E*A*B = W*(A^2 - X*A*B - X^2*B^2). -/
theorem euler_five_dissection_formal :
    E * A * B = W * (A ^ 2 - PowerSeries.X * A * B - PowerSeries.X ^ 2 * B ^ 2) := by
  have hE : E = E0 + E1 + E2 := E_dissection
  rw [hE]
  -- E*A*B = (E0+E1+E2)*A*B = E0*A*B + E1*A*B + E2*A*B
  have h1 : (E0 + E1 + E2) * A * B = E0 * A * B + E1 * A * B + E2 * A * B := by ring
  rw [h1]
  -- E0*A*B = A*(E0*B) = A*(W*A) = W*A^2
  have hE0AB : E0 * A * B = W * A ^ 2 := by
    calc
      E0 * A * B = A * (E0 * B) := by ring
      _ = A * (W * A) := by rw [E0B_eq_WA]
      _ = W * A ^ 2 := by ring
  rw [hE0AB]
  -- E1*A*B = (-X*W)*A*B = -X*W*A*B
  have hE1AB : E1 * A * B = -PowerSeries.X * W * A * B := by
    calc
      E1 * A * B = (-PowerSeries.X * W) * A * B := by rw [E1_eq_neg_X_W]
      _ = -PowerSeries.X * W * A * B := by ring
  rw [hE1AB]
  -- E2*A*B: from E0*E2 = -E1^2 = -X^2*W^2
  -- E0*E2*B = E2*(E0*B) = E2*(W*A) = W*E2*A
  -- Also E0*E2*B = -X^2*W^2*B
  -- So W*E2*A = -X^2*W^2*B, hence E2*A = -X^2*W*B (W is unit)
  -- Therefore E2*A*B = -X^2*W*B^2
  have hE2AB : E2 * A * B = -PowerSeries.X ^ 2 * W * B ^ 2 := by
    have hE0E2 : E0 * E2 = -E1 ^ 2 := E0E2_eq_neg_E1_sq
    have hE1sq : E1 ^ 2 = PowerSeries.X ^ 2 * W ^ 2 := by
      calc
        E1 ^ 2 = (-PowerSeries.X * W) ^ 2 := by rw [E1_eq_neg_X_W]
        _ = PowerSeries.X ^ 2 * W ^ 2 := by ring
    rw [hE1sq] at hE0E2
    -- E0*E2 = -X^2*W^2
    -- Multiply by B: E0*E2*B = -X^2*W^2*B
    -- E2*(E0*B) = E2*(W*A) = W*E2*A
    have h1 : E0 * E2 * B = -PowerSeries.X ^ 2 * W ^ 2 * B := by
      calc
        E0 * E2 * B = (E0 * E2) * B := by ring
        _ = -(PowerSeries.X ^ 2 * W ^ 2) * B := by
          rw [hE0E2, neg_mul]
        _ = -(PowerSeries.X ^ 2 * W ^ 2 * B) := by ring
        _ = -PowerSeries.X ^ 2 * W ^ 2 * B := by ring
    have h2 : E0 * E2 * B = W * E2 * A := by
      calc
        E0 * E2 * B = E2 * (E0 * B) := by ring
        _ = E2 * (W * A) := by rw [E0B_eq_WA]
        _ = W * E2 * A := by ring
    rw [h2] at h1
    -- W*E2*A = -X^2*W^2*B
    -- Since W is a unit (constant coeff 1), E2*A = -X^2*W*B
    have hWconst : W.constantCoeff = (1 : ℂ) := by
      rw [W, E, constantCoeff_expand, constantCoeff_qPochInfPS]
    have hWunit : IsUnit W := by
      rw [PowerSeries.isUnit_iff_constantCoeff, hWconst]
      exact isUnit_one
    have h3 : E2 * A = -PowerSeries.X ^ 2 * W * B := by
      -- From h1: W * E2 * A = -X^2 * W^2 * B
      -- We want: E2 * A = -X^2 * W * B
      -- Since W is a unit, we can cancel it
      have h1' : W * (E2 * A) = -PowerSeries.X ^ 2 * W ^ 2 * B := by
        calc
          W * (E2 * A) = W * E2 * A := by ring
          _ = -PowerSeries.X ^ 2 * W ^ 2 * B := h1
      have hRHS : W * (-PowerSeries.X ^ 2 * W * B) = -PowerSeries.X ^ 2 * W ^ 2 * B := by ring
      -- Use the inverse of W to cancel
      have ⟨u, hu⟩ := hWunit
      have h4 : W * (E2 * A) = W * (-PowerSeries.X ^ 2 * W * B) := by
        rw [h1', hRHS]
      -- Since W is a unit, we can cancel it from the left
      have h5 : E2 * A = -PowerSeries.X ^ 2 * W * B := by
        apply mul_left_cancel₀ hWunit.ne_zero
        exact h4
      exact h5
    -- E2*A*B = -X^2*W*B^2
    calc
      E2 * A * B = (E2 * A) * B := by ring
      _ = (-PowerSeries.X ^ 2 * W * B) * B := by rw [h3]
      _ = -PowerSeries.X ^ 2 * W * B ^ 2 := by ring
  rw [hE2AB]
  -- W*A^2 - X*W*A*B - X^2*W*B^2 = W*(A^2 - X*A*B - X^2*B^2)
  ring

/-! ### Analytic evaluation -/

/-- P0(q) = (q^25;q^25)_∞. -/
noncomputable def P0 (q : ℂ) : ℂ :=
  qPochhammerInf (q ^ 25) (q ^ 25)

/-- P1(q) = (q^5,q^20;q^25)_∞. -/
noncomputable def P1 (q : ℂ) : ℂ :=
  qPochhammerInf (q ^ 5) (q ^ 25) * qPochhammerInf (q ^ 20) (q ^ 25)

/-- P2(q) = (q^10,q^15;q^25)_∞. -/
noncomputable def P2 (q : ℂ) : ℂ :=
  qPochhammerInf (q ^ 10) (q ^ 25) * qPochhammerInf (q ^ 15) (q ^ 25)

/-! #### Evaluation of E = qPochInfPS ℂ -/

/-- The tsum of the power series coefficients equals qPochhammerInf. -/
lemma E_tsum (q : ℂ) (hq : ‖q‖ < 1) :
    ∑' n, (E).coeff n * q ^ n = qPochhammerInf q q := by
  -- Use the hasSum lemma from Entry_6_3_1_Analytic
  have h1 : HasSum (fun n => (qPochInfPS ℂ).coeff n * q ^ n) (eulerPentagonalInfiniteProduct q) :=
    hasSum_qPochInfPS q hq
  -- eulerPentagonalInfiniteProduct q = qPochhammerInf q q by definition
  have h2 : eulerPentagonalInfiniteProduct q = qPochhammerInf q q := by
    unfold eulerPentagonalInfiniteProduct eulerPentagonalProductFactor qPochhammerInf
    simp [pow_succ]
    <;> congr 1
    <;> funext n
    <;> ring
  -- The HasSum statement gives us that the tsum equals eulerPentagonalInfiniteProduct
  have h3 : ∑' n, (qPochInfPS ℂ).coeff n * q ^ n = eulerPentagonalInfiniteProduct q := by
    rw [h1.tsum_eq]
  -- Simplify using E = qPochInfPS ℂ
  simp [E] at h3 ⊢
  rw [h3, h2]

/-! #### Evaluation of W = expand 25 E -/

/-- W evaluates to P0 q = (q^25; q^25)_∞ at q. -/
lemma W_tsum (q : ℂ) (hq : ‖q‖ < 1) :
    ∑' n, (W).coeff n * q ^ n = P0 q := by
  rw [W]
  -- W = expand 25 E
  -- Use hasSum_expand_coeff_mul_pow to reindex the tsum
  have hq25 : ‖q ^ 25‖ < 1 := by
    calc
      ‖q ^ 25‖ = ‖q‖ ^ 25 := by simp [norm_pow]
      _ < 1 ^ 25 := by gcongr
      _ = 1 := by norm_num
  -- Use hasSum_qPochInfPS at q^25 to get HasSum directly
  have h1 : HasSum (fun n => E.coeff n * (q ^ 25) ^ n) (qPochhammerInf (q ^ 25) (q ^ 25)) := by
    -- hasSum_qPochInfPS gives HasSum for qPochInfPS with eulerPentagonalInfiniteProduct as limit
    have hsum := hasSum_qPochInfPS (q ^ 25) hq25
    -- eulerPentagonalInfiniteProduct (q^25) = qPochhammerInf (q^25) (q^25)
    have h2 : eulerPentagonalInfiniteProduct (q ^ 25) = qPochhammerInf (q ^ 25) (q ^ 25) := by
      unfold eulerPentagonalInfiniteProduct eulerPentagonalProductFactor qPochhammerInf
      simp [pow_succ]
      <;> congr 1
      <;> funext n
      <;> ring
    -- Convert hsum to use qPochhammerInf
    rw [h2] at hsum
    -- Convert to E
    simp [E] at hsum ⊢
    exact hsum
  -- hasSum_expand_coeff_mul_pow gives:
  -- HasSum (fun n => E.coeff n * (q^25)^n) (qPochhammerInf (q^25) (q^25))
  -- → HasSum (fun k => (expand 25 E).coeff k * q^k) (qPochhammerInf (q^25) (q^25))
  have h2 : HasSum (fun k => (PowerSeries.expand 25 (by decide) E).coeff k * q ^ k) (qPochhammerInf (q ^ 25) (q ^ 25)) := by
    apply hasSum_expand_coeff_mul_pow E 25 (by decide) q
    exact h1
  -- Convert HasSum to tsum
  have h3 : ∑' k, (PowerSeries.expand 25 (by decide) E).coeff k * q ^ k = qPochhammerInf (q ^ 25) (q ^ 25) := by
    rw [h2.tsum_eq]
  -- Simplify using P0 definition
  unfold P0 at *
  simp [E] at h3 ⊢
  rw [h3]

/-! #### Evaluation of A = section83A ℂ -/

/-- Helper: product of rrMod5Factor (q^5) k n equals qPochhammerInf (q^(5k)) (q^25). -/
private lemma tprod_rrMod5Factor_q5 (k : ℕ) (q : ℂ) (hq : ‖q‖ < 1) :
    (∏' n : ℕ, RNotesQseries.PartI.Ch04.rrMod5Factor (q ^ 5) k n) =
      qPochhammerInf (q ^ (5 * k)) (q ^ 25) := by
  unfold RNotesQseries.PartI.Ch04.rrMod5Factor qPochhammerInf
  -- rrMod5Factor (q^5) k n = 1 - (q^5)^(k + 5n) = 1 - q^(5k + 25n)
  -- qPochhammerInf (q^(5k)) (q^25) = ∏' n, (1 - q^(5k) * (q^25)^n) = ∏' n, (1 - q^(5k + 25n))
  -- Handle q = 0 case separately
  by_cases hq0 : q = 0
  · -- q = 0 case
    subst q
    simp [pow_add, pow_mul]
  · -- q ≠ 0 case
    congr 1
    ext n
    -- (q^5)^(k + 5n) = q^(5*(k + 5n)) = q^(5k + 25n)
    -- q^(5k) * (q^25)^n = q^(5k) * q^(25n) = q^(5k + 25n)
    simp only [pow_add, pow_mul]
    <;> ring_nf

/-- A evaluates to P2 q * P0 q at q. -/
lemma A_tsum (q : ℂ) (hq : ‖q‖ < 1) :
    ∑' n, (A).coeff n * q ^ n = P2 q * P0 q := by
  -- A = section83A ℂ = expand 5 (pentagonal023SeriesPS ℂ)
  rw [A, section83A]
  -- Step 1: Use hasSum_expand_coeff_mul_pow to reindex
  have hq5 : ‖q ^ 5‖ < 1 := by
    calc
      ‖q ^ 5‖ = ‖q‖ ^ 5 := by simp [norm_pow]
      _ < 1 ^ 5 := by gcongr
      _ = 1 := by norm_num
  -- hasSum_pentagonal023Coeff_mul_pow gives HasSum for pentagonal023Coeff
  have h1 : HasSum (fun n => pentagonal023Coeff ℂ n * (q ^ 5) ^ n) (pentagonal023ThetaNat (q ^ 5)) :=
    hasSum_pentagonal023Coeff_mul_pow (q ^ 5) hq5
  -- Convert pentagonal023Coeff to (pentagonal023SeriesPS ℂ).coeff using coeff_pentagonal023SeriesPS
  have h1' : HasSum (fun n => (pentagonal023SeriesPS ℂ).coeff n * (q ^ 5) ^ n) (pentagonal023ThetaNat (q ^ 5)) := by
    convert h1 using 1 <;> (try rfl)
    funext n
    rw [coeff_pentagonal023SeriesPS]
  -- Reindex using hasSum_expand_coeff_mul_pow
  have h2 : HasSum (fun n => (PowerSeries.expand 5 (by decide) (pentagonal023SeriesPS ℂ)).coeff n * q ^ n) (pentagonal023ThetaNat (q ^ 5)) := by
    apply hasSum_expand_coeff_mul_pow (pentagonal023SeriesPS ℂ) 5 (by decide) q
    exact h1'
  -- Convert HasSum to tsum
  have h3 : ∑' n, (PowerSeries.expand 5 (by decide) (pentagonal023SeriesPS ℂ)).coeff n * q ^ n = pentagonal023ThetaNat (q ^ 5) := by
    rw [h2.tsum_eq]
  -- pentagonal023ThetaNat = pentagonal023Analytic
  have h4 : pentagonal023ThetaNat (q ^ 5) = pentagonal023Analytic (q ^ 5) := by
    rw [pentagonal023Analytic_eq_thetaNat]
  -- pentagonal023Analytic = pentagonal023ProductAnalytic
  have h5 : pentagonal023Analytic (q ^ 5) = pentagonal023ProductAnalytic (q ^ 5) := by
    rw [pentagonal023ProductAnalytic_eq_pentagonal023Analytic (q ^ 5) hq5]
  -- pentagonal023ProductAnalytic (q^5) = (q^10, q^15, q^25; q^25)_∞ = P2 q * P0 q
  rw [h3, h4, h5]
  -- Now we need to show: pentagonal023ProductAnalytic (q^5) = P2 q * P0 q
  -- pentagonal023ProductAnalytic (q^5) = ∏' n, rrMod5Factor (q^5) 5 n * rrMod5Factor (q^5) 3 n * rrMod5Factor (q^5) 2 n
  unfold pentagonal023ProductAnalytic
  -- Use the helper lemma to convert each product
  have h5k : (∏' n : ℕ, RNotesQseries.PartI.Ch04.rrMod5Factor (q ^ 5) 5 n) = qPochhammerInf (q ^ 25) (q ^ 25) := by
    apply tprod_rrMod5Factor_q5 5 q hq
  have h3k : (∏' n : ℕ, RNotesQseries.PartI.Ch04.rrMod5Factor (q ^ 5) 3 n) = qPochhammerInf (q ^ 15) (q ^ 25) := by
    apply tprod_rrMod5Factor_q5 3 q hq
  have h2k : (∏' n : ℕ, RNotesQseries.PartI.Ch04.rrMod5Factor (q ^ 5) 2 n) = qPochhammerInf (q ^ 10) (q ^ 25) := by
    apply tprod_rrMod5Factor_q5 2 q hq
  rw [h5k, h3k, h2k]
  -- Now we have: qPochhammerInf (q^25) (q^25) * qPochhammerInf (q^15) (q^25) * qPochhammerInf (q^10) (q^25)
  -- And P2 q * P0 q = (q^10, q^15; q^25)_∞ * (q^25; q^25)_∞
  -- = qPochhammerInf (q^10) (q^25) * qPochhammerInf (q^15) (q^25) * qPochhammerInf (q^25) (q^25)
  -- Which matches by commutativity of multiplication
  unfold P2 P0
  ring

/-! #### Evaluation of B = section83B ℂ -/

/-- Helper: product of rrMod5Factor (q^5) k n equals qPochhammerInf (q^(5k)) (q^25) for B case. -/
private lemma tprod_rrMod5Factor_q5_B (k : ℕ) (q : ℂ) (hq : ‖q‖ < 1) :
    (∏' n : ℕ, RNotesQseries.PartI.Ch04.rrMod5Factor (q ^ 5) k n) =
      qPochhammerInf (q ^ (5 * k)) (q ^ 25) := by
  exact tprod_rrMod5Factor_q5 k q hq

/-- B evaluates to P1 q * P0 q at q. -/
lemma B_tsum (q : ℂ) (hq : ‖q‖ < 1) :
    ∑' n, (B).coeff n * q ^ n = P1 q * P0 q := by
  -- B = section83B ℂ = expand 5 (pentagonal014SeriesPS ℂ)
  rw [B, section83B]
  -- Step 1: Use hasSum_expand_coeff_mul_pow to reindex
  have hq5 : ‖q ^ 5‖ < 1 := by
    calc
      ‖q ^ 5‖ = ‖q‖ ^ 5 := by simp [norm_pow]
      _ < 1 ^ 5 := by gcongr
      _ = 1 := by norm_num
  -- hasSum_pentagonal014Coeff_mul_pow gives HasSum for pentagonal014Coeff
  have h1 : HasSum (fun n => pentagonal014Coeff ℂ n * (q ^ 5) ^ n) (pentagonal014ThetaNat (q ^ 5)) :=
    hasSum_pentagonal014Coeff_mul_pow (q ^ 5) hq5
  -- Convert pentagonal014Coeff to (pentagonal014SeriesPS ℂ).coeff using coeff_pentagonal014SeriesPS
  have h1' : HasSum (fun n => (pentagonal014SeriesPS ℂ).coeff n * (q ^ 5) ^ n) (pentagonal014ThetaNat (q ^ 5)) := by
    convert h1 using 1 <;> (try rfl)
    funext n
    rw [coeff_pentagonal014SeriesPS]
  -- Reindex using hasSum_expand_coeff_mul_pow
  have h2 : HasSum (fun n => (PowerSeries.expand 5 (by decide) (pentagonal014SeriesPS ℂ)).coeff n * q ^ n) (pentagonal014ThetaNat (q ^ 5)) := by
    apply hasSum_expand_coeff_mul_pow (pentagonal014SeriesPS ℂ) 5 (by decide) q
    exact h1'
  -- Convert HasSum to tsum
  have h3 : ∑' n, (PowerSeries.expand 5 (by decide) (pentagonal014SeriesPS ℂ)).coeff n * q ^ n = pentagonal014ThetaNat (q ^ 5) := by
    rw [h2.tsum_eq]
  -- pentagonal014ThetaNat = pentagonal014Analytic
  have h4 : pentagonal014ThetaNat (q ^ 5) = pentagonal014Analytic (q ^ 5) := by
    rw [pentagonal014Analytic_eq_thetaNat]
  -- pentagonal014Analytic = pentagonal014ProductAnalytic
  have h5 : pentagonal014Analytic (q ^ 5) = pentagonal014ProductAnalytic (q ^ 5) := by
    rw [pentagonal014ProductAnalytic_eq_pentagonal014Analytic (q ^ 5) hq5]
  -- pentagonal014ProductAnalytic (q^5) = (q^5, q^20, q^25; q^25)_∞ = P1 q * P0 q
  rw [h3, h4, h5]
  -- Now we need to show: pentagonal014ProductAnalytic (q^5) = P1 q * P0 q
  -- pentagonal014ProductAnalytic (q^5) = ∏' n, rrMod5Factor (q^5) 5 n * rrMod5Factor (q^5) 4 n * rrMod5Factor (q^5) 1 n
  unfold pentagonal014ProductAnalytic
  -- Use the helper lemma to convert each product
  have h5k : (∏' n : ℕ, RNotesQseries.PartI.Ch04.rrMod5Factor (q ^ 5) 5 n) = qPochhammerInf (q ^ 25) (q ^ 25) := by
    apply tprod_rrMod5Factor_q5 5 q hq
  have h4k : (∏' n : ℕ, RNotesQseries.PartI.Ch04.rrMod5Factor (q ^ 5) 4 n) = qPochhammerInf (q ^ 20) (q ^ 25) := by
    apply tprod_rrMod5Factor_q5 4 q hq
  have h1k : (∏' n : ℕ, RNotesQseries.PartI.Ch04.rrMod5Factor (q ^ 5) 1 n) = qPochhammerInf (q ^ 5) (q ^ 25) := by
    apply tprod_rrMod5Factor_q5 1 q hq
  rw [h5k, h4k, h1k]
  -- Now we have: qPochhammerInf (q^25) (q^25) * qPochhammerInf (q^20) (q^25) * qPochhammerInf (q^5) (q^25)
  -- And P1 q * P0 q = (q^5, q^20; q^25)_∞ * (q^25; q^25)_∞
  -- = qPochhammerInf (q^5) (q^25) * qPochhammerInf (q^20) (q^25) * qPochhammerInf (q^25) (q^25)
  -- Which matches by commutativity of multiplication
  unfold P1 P0
  ring

/-! ### Non-zero lemmas for P0, P1, P2 -/

/-- P0 q = (q^25; q^25)_∞ ≠ 0 for |q| < 1. -/
private lemma P0_ne_zero (q : ℂ) (hq : ‖q‖ < 1) : P0 q ≠ 0 := by
  unfold P0
  -- P0 q = qPochhammerInf (q^25) (q^25)
  -- For |q| < 1, we have |q^25| < 1, so qPochhammerInf (q^25) (q^25) ≠ 0
  have hq25 : ‖q ^ 25‖ < 1 := by
    calc
      ‖q ^ 25‖ = ‖q‖ ^ 25 := by simp [norm_pow]
      _ < 1 ^ 25 := by gcongr
      _ = 1 := by norm_num
  -- Use the lemma from Foundation
  apply RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
  · exact hq25
  · exact hq25

/-- P1 q = (q^5, q^20; q^25)_∞ ≠ 0 for |q| < 1. -/
private lemma P1_ne_zero (q : ℂ) (hq : ‖q‖ < 1) : P1 q ≠ 0 := by
  unfold P1
  -- P1 q = qPochhammerInf (q^5) (q^25) * qPochhammerInf (q^20) (q^25)
  -- Both factors are non-zero for |q| < 1
  have hq5 : ‖q ^ 5‖ < 1 := by
    calc
      ‖q ^ 5‖ = ‖q‖ ^ 5 := by simp [norm_pow]
      _ < 1 ^ 5 := by gcongr
      _ = 1 := by norm_num
  have hq20 : ‖q ^ 20‖ < 1 := by
    calc
      ‖q ^ 20‖ = ‖q‖ ^ 20 := by simp [norm_pow]
      _ < 1 ^ 20 := by gcongr
      _ = 1 := by norm_num
  have hq25 : ‖q ^ 25‖ < 1 := by
    calc
      ‖q ^ 25‖ = ‖q‖ ^ 25 := by simp [norm_pow]
      _ < 1 ^ 25 := by gcongr
      _ = 1 := by norm_num
  -- Both factors are non-zero
  -- qPochhammerInfinity_ne_zero_of_norm_lt_one (a q : ℂ) (ha : ‖a‖ < 1) (hq : ‖q‖ < 1)
  have h1 : qPochhammerInf (q ^ 5) (q ^ 25) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 5) (q ^ 25) hq5 hq25
  have h2 : qPochhammerInf (q ^ 20) (q ^ 25) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 20) (q ^ 25) hq20 hq25
  -- Product of non-zero elements is non-zero
  exact mul_ne_zero h1 h2

/-- P2 q = (q^10, q^15; q^25)_∞ ≠ 0 for |q| < 1. -/
private lemma P2_ne_zero (q : ℂ) (hq : ‖q‖ < 1) : P2 q ≠ 0 := by
  unfold P2
  -- P2 q = qPochhammerInf (q^10) (q^25) * qPochhammerInf (q^15) (q^25)
  -- Both factors are non-zero for |q| < 1
  have hq10 : ‖q ^ 10‖ < 1 := by
    calc
      ‖q ^ 10‖ = ‖q‖ ^ 10 := by simp [norm_pow]
      _ < 1 ^ 10 := by gcongr
      _ = 1 := by norm_num
  have hq15 : ‖q ^ 15‖ < 1 := by
    calc
      ‖q ^ 15‖ = ‖q‖ ^ 15 := by simp [norm_pow]
      _ < 1 ^ 15 := by gcongr
      _ = 1 := by norm_num
  have hq25 : ‖q ^ 25‖ < 1 := by
    calc
      ‖q ^ 25‖ = ‖q‖ ^ 25 := by simp [norm_pow]
      _ < 1 ^ 25 := by gcongr
      _ = 1 := by norm_num
  -- Both factors are non-zero
  have h1 : qPochhammerInf (q ^ 10) (q ^ 25) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 10) (q ^ 25) hq10 hq25
  have h2 : qPochhammerInf (q ^ 15) (q ^ 25) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 15) (q ^ 25) hq15 hq25
  -- Product of non-zero elements is non-zero
  exact mul_ne_zero h1 h2

/-! ### HasSum lemmas for E, W, A, B -/

/-- HasSum for E at q. -/
lemma hasSum_E (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n => E.coeff n * q ^ n) (qPochhammerInf q q) := by
  rw [E]
  -- hasSum_qPochInfPS gives HasSum with eulerPentagonalInfiniteProduct
  have hsum := hasSum_qPochInfPS q hq
  -- eulerPentagonalInfiniteProduct q = qPochhammerInf q q
  have heq : eulerPentagonalInfiniteProduct q = qPochhammerInf q q := by
    unfold eulerPentagonalInfiniteProduct eulerPentagonalProductFactor qPochhammerInf
    simp [pow_succ]
    <;> congr 1
    <;> funext n
    <;> ring
  rw [heq] at hsum
  exact hsum

/-- Summable norm for E at q. -/
lemma summable_norm_E (q : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n => ‖E.coeff n * q ^ n‖ := by
  exact (hasSum_E q hq).summable.norm

/-- HasSum for W at q. -/
lemma hasSum_W (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n => W.coeff n * q ^ n) (P0 q) := by
  rw [W]
  have hq25 : ‖q ^ 25‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  -- hasSum_qPochInfPS gives HasSum with eulerPentagonalInfiniteProduct
  have hsum := hasSum_qPochInfPS (q ^ 25) hq25
  -- eulerPentagonalInfiniteProduct (q^25) = qPochhammerInf (q^25) (q^25) = P0 q
  have heq : eulerPentagonalInfiniteProduct (q ^ 25) = qPochhammerInf (q ^ 25) (q ^ 25) := by
    unfold eulerPentagonalInfiniteProduct eulerPentagonalProductFactor qPochhammerInf
    simp [pow_succ]
    <;> congr 1
    <;> funext n
    <;> ring
  rw [heq] at hsum
  -- Now use hasSum_expand_coeff_mul_pow
  have hexpand := hasSum_expand_coeff_mul_pow (qPochInfPS ℂ) 25 (by decide) q
    (qPochhammerInf (q ^ 25) (q ^ 25)) hsum
  -- P0 q = qPochhammerInf (q^25) (q^25)
  unfold P0 at *
  exact hexpand

/-- Summable norm for W at q. -/
lemma summable_norm_W (q : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n => ‖W.coeff n * q ^ n‖ := by
  exact (hasSum_W q hq).summable.norm

/-- HasSum for A at q. -/
lemma hasSum_A (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n => A.coeff n * q ^ n) (P2 q * P0 q) := by
  rw [A, section83A]
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h1 := hasSum_pentagonal023Coeff_mul_pow (q ^ 5) hq5
  have h1' : HasSum (fun n => (pentagonal023SeriesPS ℂ).coeff n * (q ^ 5) ^ n) (pentagonal023ThetaNat (q ^ 5)) := by
    convert h1 using 1 <;> (try rfl)
    funext n
    rw [coeff_pentagonal023SeriesPS]
  have h2 := hasSum_expand_coeff_mul_pow (pentagonal023SeriesPS ℂ) 5 (by decide) q
    (pentagonal023ThetaNat (q ^ 5)) h1'
  -- Convert to P2 q * P0 q
  have h3 : pentagonal023ThetaNat (q ^ 5) = P2 q * P0 q := by
    have h4 : pentagonal023ThetaNat (q ^ 5) = pentagonal023Analytic (q ^ 5) := by
      rw [pentagonal023Analytic_eq_thetaNat]
    have h5 : pentagonal023Analytic (q ^ 5) = pentagonal023ProductAnalytic (q ^ 5) := by
      rw [pentagonal023ProductAnalytic_eq_pentagonal023Analytic (q ^ 5) hq5]
    rw [h4, h5]
    unfold pentagonal023ProductAnalytic
    have h5k : (∏' n : ℕ, RNotesQseries.PartI.Ch04.rrMod5Factor (q ^ 5) 5 n) = qPochhammerInf (q ^ 25) (q ^ 25) := by
      apply tprod_rrMod5Factor_q5 5 q hq
    have h3k : (∏' n : ℕ, RNotesQseries.PartI.Ch04.rrMod5Factor (q ^ 5) 3 n) = qPochhammerInf (q ^ 15) (q ^ 25) := by
      apply tprod_rrMod5Factor_q5 3 q hq
    have h2k : (∏' n : ℕ, RNotesQseries.PartI.Ch04.rrMod5Factor (q ^ 5) 2 n) = qPochhammerInf (q ^ 10) (q ^ 25) := by
      apply tprod_rrMod5Factor_q5 2 q hq
    rw [h5k, h3k, h2k]
    unfold P2 P0
    ring
  rw [h3] at h2
  exact h2

/-- Summable norm for A at q. -/
lemma summable_norm_A (q : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n => ‖A.coeff n * q ^ n‖ := by
  exact (hasSum_A q hq).summable.norm

/-- HasSum for B at q. -/
lemma hasSum_B (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n => B.coeff n * q ^ n) (P1 q * P0 q) := by
  rw [B, section83B]
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h1 := hasSum_pentagonal014Coeff_mul_pow (q ^ 5) hq5
  have h1' : HasSum (fun n => (pentagonal014SeriesPS ℂ).coeff n * (q ^ 5) ^ n) (pentagonal014ThetaNat (q ^ 5)) := by
    convert h1 using 1 <;> (try rfl)
    funext n
    rw [coeff_pentagonal014SeriesPS]
  have h2 := hasSum_expand_coeff_mul_pow (pentagonal014SeriesPS ℂ) 5 (by decide) q
    (pentagonal014ThetaNat (q ^ 5)) h1'
  -- Convert to P1 q * P0 q
  have h3 : pentagonal014ThetaNat (q ^ 5) = P1 q * P0 q := by
    have h4 : pentagonal014ThetaNat (q ^ 5) = pentagonal014Analytic (q ^ 5) := by
      rw [pentagonal014Analytic_eq_thetaNat]
    have h5 : pentagonal014Analytic (q ^ 5) = pentagonal014ProductAnalytic (q ^ 5) := by
      rw [pentagonal014ProductAnalytic_eq_pentagonal014Analytic (q ^ 5) hq5]
    rw [h4, h5]
    unfold pentagonal014ProductAnalytic
    have h5k : (∏' n : ℕ, RNotesQseries.PartI.Ch04.rrMod5Factor (q ^ 5) 5 n) = qPochhammerInf (q ^ 25) (q ^ 25) := by
      apply tprod_rrMod5Factor_q5 5 q hq
    have h4k : (∏' n : ℕ, RNotesQseries.PartI.Ch04.rrMod5Factor (q ^ 5) 4 n) = qPochhammerInf (q ^ 20) (q ^ 25) := by
      apply tprod_rrMod5Factor_q5 4 q hq
    have h1k : (∏' n : ℕ, RNotesQseries.PartI.Ch04.rrMod5Factor (q ^ 5) 1 n) = qPochhammerInf (q ^ 5) (q ^ 25) := by
      apply tprod_rrMod5Factor_q5 1 q hq
    rw [h5k, h4k, h1k]
    unfold P1 P0
    ring
  rw [h3] at h2
  exact h2

/-- Summable norm for B at q. -/
lemma summable_norm_B (q : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n => ‖B.coeff n * q ^ n‖ := by
  exact (hasSum_B q hq).summable.norm

/-! ### Helper lemmas for the main theorem -/

/-- Summable norm of product coefficients. -/
private lemma summable_norm_coeff_mul_of_summable_norm
    (P Q : PowerSeries ℂ) (z : ℂ)
    (hPnorm : Summable fun k : ℕ => ‖P.coeff k * z ^ k‖)
    (hQnorm : Summable fun k : ℕ => ‖Q.coeff k * z ^ k‖) :
    Summable fun n : ℕ => ‖(P * Q).coeff n * z ^ n‖ := by
  let f : ℕ → ℂ := fun k => P.coeff k * z ^ k
  let g : ℕ → ℂ := fun k => Q.coeff k * z ^ k
  have hconvnorm := summable_norm_sum_mul_range_of_summable_norm hPnorm hQnorm
  refine hconvnorm.congr ?_
  intro n
  try dsimp [f, g]
  congr 1
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b : ℕ => P.coeff a * Q.coeff b * z ^ n) n]
  apply Finset.sum_congr rfl
  intro k hk
  have hk_le : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hpow : z ^ n = z ^ k * z ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk_le]
  rw [hpow]
  ring

/--
If P has HasSum at q with sum p, then X * P has HasSum at q with sum q * p.
-/
private theorem hasSum_X_mul_coeff (P : PowerSeries ℂ) (q p : ℂ)
    (hP : HasSum (fun n : ℕ => P.coeff n * q ^ n) p) :
    HasSum (fun n : ℕ => (X * P).coeff n * q ^ n) (q * p) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, coeff_zero_X_mul, zero_mul, sub_zero]
  have : (fun n : ℕ => (X * P).coeff (n + 1) * q ^ (n + 1)) =
      fun n => q * (P.coeff n * q ^ n) := by
    funext n; rw [coeff_succ_X_mul, pow_succ]; ring
  rw [this]
  exact hP.mul_left q

/--
If P has summable norms at q, then X * P has summable norms at q.
-/
private theorem summable_norm_X_mul_coeff (P : PowerSeries ℂ) (q : ℂ)
    (hP : Summable (fun n : ℕ => ‖P.coeff n * q ^ n‖)) :
    Summable (fun n : ℕ => ‖(X * P).coeff n * q ^ n‖) := by
  rw [← summable_nat_add_iff 1]
  have : (fun n : ℕ => ‖(X * P).coeff (n + 1) * q ^ (n + 1)‖) =
      fun n => ‖q‖ * ‖P.coeff n * q ^ n‖ := by
    funext n; rw [coeff_succ_X_mul, pow_succ, ← norm_mul]; ring_nf
  rw [this]
  exact hP.mul_left _

/-! ### The main theorem -/

/-- Euler's five-dissection in product form.

  qPochhammerInf q q = P0 q * (P2 q / P1 q - q - q^2 * P1 q / P2 q)
-/
theorem euler_five_dissection_product (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInf q q = P0 q * (P2 q / P1 q - q - q ^ 2 * P1 q / P2 q) := by
  -- First, establish that P0, P1, P2 are non-zero for |q| < 1
  have hP0_ne_zero : P0 q ≠ 0 := P0_ne_zero q hq
  have hP1_ne_zero : P1 q ≠ 0 := P1_ne_zero q hq
  have hP2_ne_zero : P2 q ≠ 0 := P2_ne_zero q hq

  -- Get HasSum for E, W, A, B
  have hE := hasSum_E q hq
  have hW := hasSum_W q hq
  have hA := hasSum_A q hq
  have hB := hasSum_B q hq

  -- Get summable norms
  have hEnorm := summable_norm_E q hq
  have hWnorm := summable_norm_W q hq
  have hAnorm := summable_norm_A q hq
  have hBnorm := summable_norm_B q hq

  -- The formal identity is: E * A * B = W * (A^2 - X * A * B - X^2 * B^2)
  -- We need to evaluate this at q using the hasSum toolkit.

  -- First, get HasSum for E * A
  have hEA := hasSum_coeff_mul_of_hasSum E A q (qPochhammerInf q q) (P2 q * P0 q) hE hA hEnorm hAnorm
  have hEANorm : Summable fun n => ‖(E * A).coeff n * q ^ n‖ := by
    apply summable_norm_coeff_mul_of_summable_norm E A q hEnorm hAnorm
  -- Get HasSum for E * A * B
  have hEAB := hasSum_coeff_mul_of_hasSum (E * A) B q
    ((qPochhammerInf q q) * (P2 q * P0 q)) (P1 q * P0 q) hEA hB hEANorm hBnorm

  -- Get HasSum for A^2
  have hA2_full := hasSum_coeff_pow_of_hasSum_full A q (P2 q * P0 q) 2 hA hAnorm
  rcases hA2_full with ⟨hA2, hA2norm⟩

  -- Get HasSum for A * B
  have hAB := hasSum_coeff_mul_of_hasSum A B q (P2 q * P0 q) (P1 q * P0 q) hA hB hAnorm hBnorm
  have hABnorm : Summable fun n => ‖(A * B).coeff n * q ^ n‖ := by
    apply summable_norm_coeff_mul_of_summable_norm A B q hAnorm hBnorm

  -- Get HasSum for X * A * B
  have hXAB := hasSum_X_mul_coeff (A * B) q ((P2 q * P0 q) * (P1 q * P0 q)) hAB
  have hXABnorm := summable_norm_X_mul_coeff (A * B) q hABnorm

  -- Get HasSum for B^2
  have hB2_full := hasSum_coeff_pow_of_hasSum_full B q (P1 q * P0 q) 2 hB hBnorm
  rcases hB2_full with ⟨hB2, hB2norm⟩

  -- Get HasSum for X * B^2
  -- hasSum_X_mul_coeff takes (P : PowerSeries ℂ) (q p : ℂ) where p is the sum of P
  -- and returns HasSum for X*P with sum q*p
  have hXB2 := hasSum_X_mul_coeff (B ^ 2) q ((P1 q * P0 q) ^ 2) hB2
  have hXB2norm := summable_norm_X_mul_coeff (B ^ 2) q hB2norm

  -- Get HasSum for X^2 * B^2 = X * (X * B^2)
  have hX2B2 := hasSum_X_mul_coeff (X * (B ^ 2)) q (q * (P1 q * P0 q) ^ 2) hXB2
  have hX2B2norm := summable_norm_X_mul_coeff (X * (B ^ 2)) q hXB2norm

  -- Get HasSum for A^2 - X * A * B
  -- First show that (A^2 - X*AB).coeff n * q^n = A^2.coeff n * q^n - (X*AB).coeff n * q^n
  have hA2_sub_XAB_coeff : ∀ n, (A ^ 2 - X * (A * B)).coeff n * q ^ n =
      (A ^ 2).coeff n * q ^ n - (X * (A * B)).coeff n * q ^ n := by
    intro n
    -- PowerSeries subtraction is pointwise: (f - g).coeff n = f.coeff n - g.coeff n
    -- Use distributivity: (a - b) * c = a * c - b * c
    rw [← sub_mul]
    <;> simp [sub_eq_add_neg]
    <;> ring
  have hA2_sub_XAB : HasSum (fun n => (A ^ 2 - X * (A * B)).coeff n * q ^ n)
      ((P2 q * P0 q) ^ 2 - q * ((P2 q * P0 q) * (P1 q * P0 q))) := by
    -- Use HasSum.sub directly
    have h1 : HasSum (fun n => (A ^ 2).coeff n * q ^ n - (X * (A * B)).coeff n * q ^ n)
        ((P2 q * P0 q) ^ 2 - q * ((P2 q * P0 q) * (P1 q * P0 q))) := by
      apply HasSum.sub hA2 hXAB
    -- Show the terms are equal pointwise
    have h2 : (fun n => (A ^ 2 - X * (A * B)).coeff n * q ^ n) =
        (fun n => (A ^ 2).coeff n * q ^ n - (X * (A * B)).coeff n * q ^ n) := by
      funext n
      exact hA2_sub_XAB_coeff n
    rw [h2]
    exact h1
  have hA2_sub_XAB_norm : Summable fun n => ‖(A ^ 2 - X * (A * B)).coeff n * q ^ n‖ := by
    -- Show the norms are equal pointwise
    have h1 : (fun n => ‖(A ^ 2 - X * (A * B)).coeff n * q ^ n‖) =
        (fun n => ‖(A ^ 2).coeff n * q ^ n - (X * (A * B)).coeff n * q ^ n‖) := by
      funext n
      rw [hA2_sub_XAB_coeff n]
    rw [h1]
    -- The difference of two summable sequences is summable
    exact (HasSum.sub hA2 hXAB).summable.norm

  -- Get HasSum for A^2 - X * A * B - X^2 * B^2
  have hA2_sub_XAB_sub_X2B2_coeff : ∀ n,
      (A ^ 2 - X * (A * B) - X * (X * (B ^ 2))).coeff n * q ^ n =
      (A ^ 2 - X * (A * B)).coeff n * q ^ n - (X * (X * (B ^ 2))).coeff n * q ^ n := by
    intro n
    -- PowerSeries subtraction is pointwise
    rw [← sub_mul]
    <;> simp [sub_eq_add_neg]
    <;> ring
  have hA2_sub_XAB_sub_X2B2 : HasSum (fun n => (A ^ 2 - X * (A * B) - X * (X * (B ^ 2))).coeff n * q ^ n)
      ((P2 q * P0 q) ^ 2 - q * (P2 q * P0 q * (P1 q * P0 q)) - q * (q * (P1 q * P0 q) ^ 2)) := by
    have h1 : HasSum (fun n => (A ^ 2 - X * (A * B)).coeff n * q ^ n - (X * (X * (B ^ 2))).coeff n * q ^ n)
        ((P2 q * P0 q) ^ 2 - q * (P2 q * P0 q * (P1 q * P0 q)) - q * (q * (P1 q * P0 q) ^ 2)) := by
      apply HasSum.sub hA2_sub_XAB hX2B2
    have h2 : (fun n => (A ^ 2 - X * (A * B) - X * (X * (B ^ 2))).coeff n * q ^ n) =
        (fun n => (A ^ 2 - X * (A * B)).coeff n * q ^ n - (X * (X * (B ^ 2))).coeff n * q ^ n) := by
      funext n
      exact hA2_sub_XAB_sub_X2B2_coeff n
    rw [h2]
    exact h1
  have hA2_sub_XAB_sub_X2B2_norm : Summable fun n => ‖(A ^ 2 - X * (A * B) - X * (X * (B ^ 2))).coeff n * q ^ n‖ := by
    have h1 : (fun n => ‖(A ^ 2 - X * (A * B) - X * (X * (B ^ 2))).coeff n * q ^ n‖) =
        (fun n => ‖(A ^ 2 - X * (A * B)).coeff n * q ^ n - (X * (X * (B ^ 2))).coeff n * q ^ n‖) := by
      funext n
      rw [hA2_sub_XAB_sub_X2B2_coeff n]
    rw [h1]
    exact (HasSum.sub hA2_sub_XAB hX2B2).summable.norm

  -- Simplify: X^2 * B^2 = X * (X * B^2)
  have hX2B2_eq : X ^ 2 * B ^ 2 = X * (X * (B ^ 2)) := by ring
  have hRHS_inner : HasSum (fun n => (A ^ 2 - X * A * B - X ^ 2 * B ^ 2).coeff n * q ^ n)
      ((P2 q * P0 q) ^ 2 - q * (P2 q * P0 q) * (P1 q * P0 q) - q ^ 2 * (P1 q * P0 q) ^ 2) := by
    -- Rewrite using hX2B2_eq
    have h1 : A ^ 2 - X * A * B - X ^ 2 * B ^ 2 = A ^ 2 - X * (A * B) - X * (X * (B ^ 2)) := by
      ring
    rw [h1]
    -- Simplify the sum
    have h2 : (P2 q * P0 q) ^ 2 - q * (P2 q * P0 q * (P1 q * P0 q)) - q * (q * (P1 q * P0 q) ^ 2) =
        (P2 q * P0 q) ^ 2 - q * (P2 q * P0 q) * (P1 q * P0 q) - q ^ 2 * (P1 q * P0 q) ^ 2 := by ring
    rw [h2] at hA2_sub_XAB_sub_X2B2
    exact hA2_sub_XAB_sub_X2B2
  have hRHS_inner_norm : Summable fun n => ‖(A ^ 2 - X * A * B - X ^ 2 * B ^ 2).coeff n * q ^ n‖ := by
    have h1 : A ^ 2 - X * A * B - X ^ 2 * B ^ 2 = A ^ 2 - X * (A * B) - X * (X * (B ^ 2)) := by ring
    rw [h1]
    exact hA2_sub_XAB_sub_X2B2_norm

  -- Get HasSum for W * (A^2 - X * A * B - X^2 * B^2)
  have hRHS := hasSum_coeff_mul_of_hasSum W (A ^ 2 - X * A * B - X ^ 2 * B ^ 2) q
    (P0 q) ((P2 q * P0 q) ^ 2 - q * (P2 q * P0 q) * (P1 q * P0 q) - q ^ 2 * (P1 q * P0 q) ^ 2)
    hW hRHS_inner hWnorm hRHS_inner_norm

  -- The formal identity E * A * B = W * (A^2 - X * A * B - X^2 * B^2) implies
  -- the coefficients are equal, hence the HasSum limits are equal
  have hformal : E * A * B = W * (A ^ 2 - X * A * B - X ^ 2 * B ^ 2) := euler_five_dissection_formal
  have hcoeff : ∀ n, (E * A * B).coeff n * q ^ n = (W * (A ^ 2 - X * A * B - X ^ 2 * B ^ 2)).coeff n * q ^ n := by
    intro n
    rw [hformal]
  have hEAB_eq_RHS : HasSum (fun n => (E * A * B).coeff n * q ^ n)
      (P0 q * ((P2 q * P0 q) ^ 2 - q * (P2 q * P0 q) * (P1 q * P0 q) - q ^ 2 * (P1 q * P0 q) ^ 2)) := by
    apply HasSum.congr_fun hRHS
    exact hcoeff

  -- Now we have:
  -- HasSum (fun n => (E * A * B).coeff n * q ^ n) ((qPochhammerInf q q) * (P2 q * P0 q) * (P1 q * P0 q))
  -- HasSum (fun n => (E * A * B).coeff n * q ^ n) (P0 q * ((P2 q * P0 q) ^ 2 - q * (P2 q * P0 q) * (P1 q * P0 q) - q ^ 2 * (P1 q * P0 q) ^ 2))
  -- By uniqueness of HasSum, the limits are equal

  have hlimit_eq : (qPochhammerInf q q) * (P2 q * P0 q) * (P1 q * P0 q) =
      P0 q * ((P2 q * P0 q) ^ 2 - q * (P2 q * P0 q) * (P1 q * P0 q) - q ^ 2 * (P1 q * P0 q) ^ 2) := by
    apply HasSum.unique hEAB hEAB_eq_RHS

  -- Now simplify algebraically from hlimit_eq to get the final result:
  have hfinal : qPochhammerInf q q = P0 q * (P2 q / P1 q - q - q ^ 2 * P1 q / P2 q) := by
    -- From hlimit_eq:
    -- qPochhammerInf q q * (P2 q * P0 q) * (P1 q * P0 q)
    --   = P0 q * ((P2 q * P0 q)^2 - q * (P2 q * P0 q) * (P1 q * P0 q) - q^2 * (P1 q * P0 q)^2)

    -- We want to show: qPochhammerInf q q = P0 q * (P2 q / P1 q - q - q^2 * P1 q / P2 q)

    -- Use field_simp to directly compute:
    have h1 : qPochhammerInf q q =
        (P0 q * ((P2 q * P0 q) ^ 2 - q * (P2 q * P0 q) * (P1 q * P0 q) - q ^ 2 * (P1 q * P0 q) ^ 2)) /
        ((P2 q * P0 q) * (P1 q * P0 q)) := by
      -- From hlimit_eq, divide both sides by (P2 q * P0 q) * (P1 q * P0 q)
      have h1a : qPochhammerInf q q * (P2 q * P0 q) * (P1 q * P0 q) =
          P0 q * ((P2 q * P0 q) ^ 2 - q * (P2 q * P0 q) * (P1 q * P0 q) - q ^ 2 * (P1 q * P0 q) ^ 2) := hlimit_eq
      -- Use eq_div_iff
      rw [eq_div_iff (mul_ne_zero
        (mul_ne_zero hP2_ne_zero hP0_ne_zero)
        (mul_ne_zero hP1_ne_zero hP0_ne_zero))]
      -- Simplify both sides
      field_simp [hP0_ne_zero, hP1_ne_zero, hP2_ne_zero] at h1a ⊢
      <;> ring_nf at h1a ⊢ <;> rw [h1a]

    -- Simplify the RHS
    have h2 : (P0 q * ((P2 q * P0 q) ^ 2 - q * (P2 q * P0 q) * (P1 q * P0 q) - q ^ 2 * (P1 q * P0 q) ^ 2)) /
        ((P2 q * P0 q) * (P1 q * P0 q)) = P0 q * (P2 q / P1 q - q - q ^ 2 * P1 q / P2 q) := by
      field_simp [hP0_ne_zero, hP1_ne_zero, hP2_ne_zero]
      <;> ring_nf

    rw [h1, h2]

  exact hfinal

/-! ### Connection to Appell defs in Entry_2_1_2 -/

/-- The local P0 equals the Appell P0. -/
theorem P0_eq_Appell_P0 (q : ℂ) : P0 q = Entry_2_1_2.P0 q := by
  unfold P0 Entry_2_1_2.P0 Entry_2_1_2.P5
  norm_num
  <;> congr 1
  <;> norm_cast

/-- The local P1 equals the Appell P1. -/
theorem P1_eq_Appell_P1 (q : ℂ) : P1 q = Entry_2_1_2.P1 q := by
  unfold P1 Entry_2_1_2.P1 Entry_2_1_2.P5
  norm_num
  <;> congr 1
  <;> norm_cast

/-- The local P2 equals the Appell P2. -/
theorem P2_eq_Appell_P2 (q : ℂ) : P2 q = Entry_2_1_2.P2 q := by
  unfold P2 Entry_2_1_2.P2 Entry_2_1_2.P5
  norm_num
  <;> congr 1
  <;> norm_cast

/-- The Euler five-dissection identity using Appell defs. -/
theorem euler_five_dissection_product_Appell (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInf q q = Entry_2_1_2.P0 q *
      (Entry_2_1_2.P2 q / Entry_2_1_2.P1 q -
       q - q ^ 2 * Entry_2_1_2.P1 q / Entry_2_1_2.P2 q) := by
  rw [← P0_eq_Appell_P0 q, ← P1_eq_Appell_P1 q, ← P2_eq_Appell_P2 q]
  exact euler_five_dissection_product q hq

end RNotes.PartIII.Chapter02.Entry_2_1_2_E5


