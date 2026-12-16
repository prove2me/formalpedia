-- Prove2me | Definitions.hex_db.hex_61.Def_RNotes_PartII_Chapter06_Entry_6_5_3_Inner
-- name    : RNotes_PartII_Chapter06_Entry_6_5_3_Inner
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:00:56.139531+00:00
-- url     : https://prove2.me/theorems/db618e55-d06a-57e1-8a88-6433df94f7fc
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_5_3_Inner
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_5_3_Inner` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 13 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_5_3_Inner of the rnote repository at ff7e780a.

import Definitions.hex_d4.hex_79.Def_RNotes_PartII_Chapter06_Entry_6_5_3_Finite

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# The inner power-series evaluation in Entry 6.5.3

The evaluation used on printed p.141 / PDF149 follows from a denominator
recurrence and a telescoping base value. The argument works on the entire
open q-disk, including zero, without any parameter-product cancellation.
-/
namespace RNotes.PartII.Chapter06.Entry_6_5_3_Inner
open RNotes Filter Entry_6_5_3_Finite
open scoped BigOperators Topology

/-- The negative Euler prefix in the inner series. -/
noncomputable def E (q : ℂ) (n : ℕ) := Upstream.finiteQPoch (-q) q n
/-- The ordinary analytic power series to be evaluated at odd powers of q. -/
noncomputable def innerF (q x : ℂ) : ℂ := ∑' n : ℕ, x^n/E q n

/-- The negative Euler denominator has no zero factors inside the disk. -/
theorem E_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) : E q n ≠ 0 :=
  finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa using hq) hq n

/-- The next factor is one plus a positive power of the base. -/
theorem E_succ (q : ℂ) (n : ℕ) : E q (n+1)=E q n*(1+q^(n+1)) := by
  simp only [E, Upstream.finiteQPoch_succ, pow_succ]; ring

/-- The limiting denominator is nonzero because all its finite prefixes are nonzero. -/
theorem E_infinity_ne_zero (q : ℂ) (hq : ‖q‖ < 1) : qPochhammerInfinity (-q) q ≠ 0 :=
  qPochhammerInfinity_ne_zero_of_finiteQPoch (-q) q hq (E_ne_zero q hq)

/-- Bounded inverse prefixes and geometric decay prove absolute summability. -/
theorem innerF_summable (q x : ℂ) (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ => x^n/E q n) := by
  obtain ⟨C,hC⟩ := Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    (-q) q hq (E_infinity_ne_zero q hq)
  apply ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_right C).of_norm_bounded
  intro n
  rw [div_eq_mul_inv, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (hC n) (pow_nonneg (norm_nonneg x) n)

/-- The coefficient recurrence, with no negative natural index. -/
theorem inner_term_recurrence (q x : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    x^(n+1)/E q (n+1)+(q*x)^(n+1)/E q (n+1)=x*(x^n/E q n) := by
  have hn := E_ne_zero q hq n
  have hn' := E_ne_zero q hq (n+1)
  have hs := E_succ q n
  field_simp [hn,hn']
  rw [hs, mul_pow, pow_succ x]
  ring

/-- Summing the coefficient recurrence gives `(1-x)F(x)=2-F(qx)`. -/
theorem innerF_recurrence (q x : ℂ) (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    (1-x)*innerF q x = 2-innerF q (q*x) := by
  have hqx : ‖q*x‖ < 1 := by
    rw [norm_mul]
    calc ‖q‖*‖x‖ ≤ 1*‖x‖ := mul_le_mul_of_nonneg_right hq.le (norm_nonneg _)
         _ < 1 := by simpa using hx
  have hs := innerF_summable q x hq hx
  have ht := innerF_summable q (q*x) hq hqx
  have hs' := (summable_nat_add_iff 1).mpr hs
  have ht' := (summable_nat_add_iff 1).mpr ht
  have he : (∑' n : ℕ, x^(n+1)/E q (n+1))+
      (∑' n : ℕ, (q*x)^(n+1)/E q (n+1))=x*innerF q x := by
    rw [← hs'.tsum_add ht', innerF, ← tsum_mul_left]
    exact tsum_congr (inner_term_recurrence q x hq)
  have hxs := hs.tsum_eq_zero_add
  have hqs := ht.tsum_eq_zero_add
  simp only [pow_zero, show E q 0=1 by simp [E, Upstream.finiteQPoch], div_one] at hxs hqs
  change innerF q x = _ at hxs
  change innerF q (q*x) = _ at hqs
  linear_combination he + hxs + hqs

/-- The base partial sums telescope against reciprocal negative Euler prefixes. -/
theorem inner_base_finite (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    (∑ n ∈ Finset.range (N+1), q^n/E q n) = 2-(E q N)⁻¹ := by
  induction N with
  | zero => norm_num [E, Upstream.finiteQPoch]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hn := E_ne_zero q hq N
    have hn' := E_ne_zero q hq (N+1)
    have hs := E_succ q N
    field_simp [hn,hn']
    linear_combination -hs

/-- The telescoping base limit is valid because the limiting Euler product is nonzero. -/
theorem innerF_base (q : ℂ) (hq : ‖q‖ < 1) :
    innerF q q = 2-(qPochhammerInfinity (-q) q)⁻¹ := by
  have hs := (innerF_summable q q hq hq).hasSum.tendsto_sum_nat
  have hs' := hs.comp (tendsto_add_atTop_nat 1)
  have he := (tendsto_finiteQPoch_atTop (-q) q hq).inv₀ (E_infinity_ne_zero q hq)
  have ht := he.const_sub (2:ℂ)
  apply tendsto_nhds_unique hs'
  exact ht.congr' (Filter.Eventually.of_forall (fun N => (inner_base_finite q hq N).symm))

/-- A positive power of the base is still in the analytic power-series disk. -/
theorem norm_pow_succ_lt (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) : ‖q^(r+1)‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero r)

/-- Finite induction solves the functional recurrence at every positive power of q.
The alternating prefix is written with separate parity factors to avoid truncated subtraction. -/
theorem innerF_power (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) :
    innerF q (q^(r+1)) = (-1:ℂ)^(r+1)*P q r/(qPochhammerInfinity (-q) q) +
      2*(-1:ℂ)^r*P q r*(∑ j ∈ Finset.range (r+1), (-1:ℂ)^j/P q j) := by
  induction r with
  | zero => simpa [P, Upstream.finiteQPoch, div_eq_mul_inv, sub_eq_add_neg, add_comm] using innerF_base q hq
  | succ r ih =>
    have hr := innerF_recurrence q (q^(r+1)) hq (norm_pow_succ_lt q hq r)
    rw [← pow_succ', ih] at hr
    rw [Finset.sum_range_succ, P_succ]
    have hp := P_ne_zero q hq (r+1)
    have hcancel : 2*(-1:ℂ)^(r+1)*P q (r+1)*((-1:ℂ)^(r+1)/P q (r+1)) = 2 := by
      calc
        _ = 2*((-1:ℂ)^(r+1)*(-1:ℂ)^(r+1)) := by field_simp [hp]
        _ = 2 := by rw [← pow_add, show r+1+(r+1)=2*(r+1) by omega, pow_mul]; norm_num
    rw [P_succ] at hcancel
    simp only [pow_succ] at hr hcancel ⊢
    linear_combination hr - hcancel

/-- The odd-power specialization is exactly the inner evaluation printed on PDF149. -/
theorem innerF_odd (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    innerF q (q^(2*m+1)) = -P q (2*m)/(qPochhammerInfinity (-q) q) +
      2*P q (2*m)*(∑ j ∈ Finset.range (2*m+1), (-1:ℂ)^j/P q j) := by
  simpa [pow_add, pow_mul] using innerF_power q hq (2*m)

end RNotes.PartII.Chapter06.Entry_6_5_3_Inner


