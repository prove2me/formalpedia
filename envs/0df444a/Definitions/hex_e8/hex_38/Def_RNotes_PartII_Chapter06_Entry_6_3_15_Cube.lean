-- Prove2me | Definitions.hex_e8.hex_38.Def_RNotes_PartII_Chapter06_Entry_6_3_15_Cube
-- name    : RNotes_PartII_Chapter06_Entry_6_3_15_Cube
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:45:19.399459+00:00
-- url     : https://prove2.me/theorems/e8386687-6151-539c-9ace-bbe5123185a2
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_15_Cube
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_15_Cube` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_15_Cube of the rnote repository at ff7e780a.

import Definitions.hex_99.hex_ba.Def_RNotes_PartII_Chapter06_Entry_6_3_9_Proof
import Definitions.hex_42.hex_73.Def_RNotes_PartII_Chapter06_Entry_6_3_15
import Definitions.hex_24.hex_b9.Def_RNotes_PartII_Chapter01_Entry_1_7_6
import Mathlib.RingTheory.RootsOfUnity.Complex

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-! # Cubic product dissection for Entry 6.3.15
A fixed primitive cubic root is used algebraically; no real-part operation
or restriction to real q is involved.
-/
namespace RNotes.PartII.Chapter06.Entry_6_3_15_Cube
open RNotes Filter Entry_6_3_15_Analytic
open scoped BigOperators Topology

/-- A fixed primitive cubic root. -/
noncomputable def omega3 : ℂ := Complex.exp (2*Real.pi*Complex.I/3)

/-- The exponential root has exact order three. -/
theorem omega3_primitive : IsPrimitiveRoot omega3 3 :=
  Complex.isPrimitiveRoot_exp 3 (by norm_num)

/-- The cubic power is one. -/
theorem omega3_cube : omega3^3=1 := omega3_primitive.pow_eq_one

/-- The nontrivial cubic root satisfies its degree-two cyclotomic relation. -/
theorem omega3_poly : omega3^2+omega3+1=0 := by
  have h := omega3_primitive.geom_sum_eq_zero (by norm_num : 1<3)
  norm_num [Finset.sum_range_succ] at h
  linear_combination h

/-- This root lies on the unit circle, giving denominator regularity on the q-disk. -/
theorem omega3_norm : ‖omega3‖=1 := omega3_primitive.norm'_eq_one (by norm_num)

/-- The root is nonzero because its cubic power is one. -/
theorem omega3_ne_zero : omega3 ≠ 0 := by
  intro h
  simpa [h] using omega3_cube

/-- The complementary root is the multiplicative inverse. -/
theorem omega3_inv : omega3⁻¹=omega3^2 := by
  apply inv_eq_of_mul_eq_one_right
  simpa [pow_succ,mul_assoc] using omega3_cube

/-- A zero-compatible cubic factorization. -/
theorem cubic_factor (x : ℂ) :
    (1-x)*(1-omega3*x)*(1-omega3^2*x)=1-x^3 := by
  linear_combination (x^2-x)*omega3_poly+(x^2-x^3)*omega3_cube

/-- Finite cubic orbit products preserve every zero factor. -/
theorem finite_cubic_product (s : ℂ) (n : ℕ) :
    Upstream.finiteQPoch s s n*Upstream.finiteQPoch (omega3*s) s n*
      Upstream.finiteQPoch (omega3^2*s) s n=
      Upstream.finiteQPoch (s^3) (s^3) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Upstream.finiteQPoch_succ]
    have he : (s^3)*(s^3)^n=(s*s^n)^3 := by simp only [mul_pow]; ring
    rw [he]
    calc
      _ = (Upstream.finiteQPoch s s n*Upstream.finiteQPoch (omega3*s) s n*
          Upstream.finiteQPoch (omega3^2*s) s n)*
          ((1-s*s^n)*(1-omega3*(s*s^n))*(1-omega3^2*(s*s^n))) := by ring
      _ = _ := by rw [ih,cubic_factor]

/-- The infinite product identity is the limit of the finite orbit identity. -/
theorem infinite_cubic_product (s : ℂ) (hs : ‖s‖<1) :
    qPochhammerInfinity s s*qPochhammerInfinity (omega3*s) s*
      qPochhammerInfinity (omega3^2*s) s=qPochhammerInfinity (s^3) (s^3) := by
  have h3 : ‖s^3‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg s) hs (by norm_num)
  apply tendsto_nhds_unique (((tendsto_finiteQPoch_atTop s s hs).mul
    (tendsto_finiteQPoch_atTop (omega3*s) s hs)).mul
    (tendsto_finiteQPoch_atTop (omega3^2*s) s hs))
  exact (tendsto_finiteQPoch_atTop (s^3) (s^3) h3).congr'
    (Filter.Eventually.of_forall fun n => (finite_cubic_product s n).symm)

end RNotes.PartII.Chapter06.Entry_6_3_15_Cube


