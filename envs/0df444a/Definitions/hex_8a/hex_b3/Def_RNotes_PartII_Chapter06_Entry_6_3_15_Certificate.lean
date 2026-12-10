-- Prove2me | Definitions.hex_8a.hex_b3.Def_RNotes_PartII_Chapter06_Entry_6_3_15_Certificate
-- name    : RNotes_PartII_Chapter06_Entry_6_3_15_Certificate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:32:31.773591+00:00
-- url     : https://prove2.me/theorems/8ab3c9b2-303f-5db3-8d42-dc401c8f08dd
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_15_Certificate
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_15_Certificate` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 19 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_15_Certificate of the rnote repository at 968ff9e5.

import Definitions.hex_42.hex_73.Def_RNotes_PartII_Chapter06_Entry_6_3_15

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Finite window certificate for the parameter family behind Entry 6.3.15

The source is Andrews--Berndt Part II, printed pp.127--128 / PDF135--136.
This independent producer replaces the printed Sears route. It retains both
finite-window endpoint factors, so no parameter-product zeros are excluded.
-/
namespace RNotes.PartII.Chapter06.Entry_6_3_15_Certificate
open RNotes
open scoped BigOperators

/-- The product of factors `1+x*s^j` with `n<j≤N`. It is used only with `n≤N`. -/
noncomputable def window (x s : ℂ) (n N : ℕ) : ℂ :=
  Upstream.finiteQPoch (-x*s^(n+1)) s (N-n)

/-- Extracting the first factor of a finite q-product is a multiplication identity. -/
theorem finite_head (x s : ℂ) (k : ℕ) :
    Upstream.finiteQPoch x s (k+1)=(1-x)*Upstream.finiteQPoch (x*s) s k := by
  induction k with
  | zero => simp [Upstream.finiteQPoch]
  | succ k ih =>
    rw [Upstream.finiteQPoch_succ, ih, Upstream.finiteQPoch_succ]
    rw [pow_succ]
    ring

/-- Removing the bottom window factor leaves the next-index window. -/
theorem window_head (x s : ℂ) (n N : ℕ) (hn : n<N) :
    window x s n N=(1+x*s^(n+1))*window x s (n+1) N := by
  unfold window
  rw [show N-n=(N-(n+1))+1 by omega, finite_head]
  have he : (-x*s^(n+1))*s=-x*s^(n+1+1) := by rw [pow_succ]; ring
  rw [he]
  congr 1
  ring

/-- Appending the top factor extends the finite window without cancellation. -/
theorem window_extend (x s : ℂ) (n N : ℕ) (hn : n≤N) :
    window x s n (N+1)=window x s n N*(1+x*s^(N+1)) := by
  unfold window
  rw [show N+1-n=(N-n)+1 by omega, Upstream.finiteQPoch_succ]
  have he : (-x*s^(n+1))*s^(N-n)=-x*s^(N+1) := by
    rw [mul_assoc,← pow_add,show n+1+(N-n)=N+1 by omega]
  rw [he]
  congr 1
  ring

/-- Multiplying the parameter by the base shifts both window endpoints. -/
theorem window_shift (x s : ℂ) (n N : ℕ) :
    window (x*s) s n N=window x s (n+1) (N+1) := by
  unfold window
  rw [show N+1-(n+1)=N-n by omega]
  congr 1
  rw [pow_succ]
  ring

/-- The reverse parameter shift keeps both endpoint factors. -/
theorem window_reverse_shift (x s : ℂ) (hs : s ≠ 0) (n N : ℕ) (hn : n≤N) :
    (1+x*s^n)*window x s n N=(1+x*s^N)*window (x/s) s n N := by
  have hh := finite_head (-x*s^n) s (N-n)
  have ht := Upstream.finiteQPoch_succ (-x*s^n) s (N-n)
  have he : (-x*s^n)*s=-x*s^(n+1) := by rw [pow_succ]; ring
  have he' : (-x*s^n)*s^(N-n)=-x*s^N := by
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le hn]
  have hz : -(x/s)*s^(n+1)=-x*s^n := by rw [pow_succ]; field_simp
  unfold window
  rw [he] at hh
  rw [he'] at ht
  rw [hz]
  linear_combination -hh + ht

/-- The finite numerator over positive odd powers. -/
noncomputable def oddPrefix (q : ℂ) (n : ℕ) := Upstream.finiteQPoch q (q^2) n

/-- The source-family finite summand with two complementary windows. -/
noncomputable def windowTerm (a q : ℂ) (n N : ℕ) :=
  oddPrefix q n*(q^2)^n*window a (q^2) n N*window a⁻¹ (q^2) n N

/-- The finite-window approximation, excluding the terminal summand. -/
noncomputable def windowSeries (a q : ℂ) (N : ℕ) :=
  ∑ n ∈ Finset.range N,windowTerm a q n N

/-- The boundary in the local finite telescope. -/
noncomputable def boundary (a q : ℂ) (n N : ℕ) :=
  (a+(q^2)^n)*oddPrefix q n*window a (q^2) n N*window a⁻¹ (q^2) n N

/-- The companion term whose parameter shift retains two endpoint factors. -/
noncomputable def companion (a q : ℂ) (n N : ℕ) :=
  oddPrefix q n*(q^2)^n*window a (q^2) (n+1) N*
    ((1+a⁻¹*(q^2)^n)*window a⁻¹ (q^2) n N)

/-- The cubic polynomial identity controls the source-family parameter recurrence. -/
theorem polynomial_certificate {R : Type*} [CommRing R] (a q x : R) :
    (1-a*q)*((a+x)*(1+a*q^2*x)-a*(1-q*x))=
      x*(1+a*q^2*x)-a^2*q^3*x*(a+x) := by ring

/-- The odd numerator adds one factor at each summand index. -/
theorem oddPrefix_succ (q : ℂ) (n : ℕ) :
    oddPrefix q (n+1)=oddPrefix q n*(1-q*(q^2)^n) := by
  exact Upstream.finiteQPoch_succ _ _ _

/-- The local polynomial identity multiplied by the actual finite windows.
Only the nonzero scalar parameter is inverted; every window factor is retained. -/
theorem local_certificate (a q : ℂ) (ha : a ≠ 0) (n N : ℕ) (hn : n<N) :
    windowTerm a q n N-a^3*q^3*companion a q n N=
      (1-a*q)*(boundary a q n N-boundary a q (n+1) N) := by
  unfold windowTerm companion boundary
  rw [window_head a (q^2) n N hn, window_head a⁻¹ (q^2) n N hn,oddPrefix_succ]
  rw [pow_succ]
  field_simp [ha]
  ring

/-- The companion's forward parameter shift carries its exact two endpoints. -/
theorem companion_endpoint (a q : ℂ) (_ha : a ≠ 0) (hq0 : q ≠ 0)
    (n N : ℕ) (hn : n<N) :
    (1+a*(q^2)^(N+1))*companion a q n N=
      (1+a⁻¹*(q^2)^N)*windowTerm (a*q^2) q n N := by
  have hf := window_extend a (q^2) (n+1) N (by omega)
  have hr := window_reverse_shift a⁻¹ (q^2) (pow_ne_zero _ hq0) n N (by omega)
  unfold companion windowTerm
  rw [window_shift,show (a*q^2)⁻¹=a⁻¹/(q^2) by rw [mul_inv_rev]; ring]
  rw [hf]
  linear_combination oddPrefix q n*(q^2)^n*window a (q^2) (n+1) N*
    (1+a*(q^2)^(N+1))*hr

/-- The initial finite endpoint is the product multiplying the first theta row. -/
theorem boundary_zero (a q : ℂ) (N : ℕ) :
    boundary a q 0 N=(1+a)*window a (q^2) 0 N*window a⁻¹ (q^2) 0 N := by
  simp only [boundary,oddPrefix,Upstream.finiteQPoch_zero,pow_zero,mul_one]
  ring

/-- The terminal windows are empty, so the second endpoint is explicit. -/
theorem boundary_terminal (a q : ℂ) (N : ℕ) :
    boundary a q N N=(a+(q^2)^N)*oddPrefix q N := by
  simp [boundary,window,Upstream.finiteQPoch]

/-- Summing the genuine local certificate leaves precisely its endpoint difference. -/
theorem finite_telescope (a q : ℂ) (ha : a ≠ 0) (N : ℕ) :
    windowSeries a q N-a^3*q^3*(∑ n ∈ Finset.range N,companion a q n N)=
      (1-a*q)*((1+a)*window a (q^2) 0 N*window a⁻¹ (q^2) 0 N-
        (a+(q^2)^N)*oddPrefix q N) := by
  rw [windowSeries,Finset.mul_sum,← Finset.sum_sub_distrib]
  simp_rw [← boundary_zero,← boundary_terminal]
  calc
    _ = ∑ n ∈ Finset.range N,(1-a*q)*(boundary a q n N-boundary a q (n+1) N) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact local_certificate a q ha n N (Finset.mem_range.mp hn)
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_range_sub']

/-- The finite-window recurrence keeps both moving endpoint factors.
No division by an endpoint, finite product, or source coefficient occurs. -/
theorem finite_window_recurrence (a q : ℂ) (ha : a ≠ 0) (hq0 : q ≠ 0) (N : ℕ) :
    (1+a*(q^2)^(N+1))*windowSeries a q N-
      a^2*q^3*(a+(q^2)^N)*windowSeries (a*q^2) q N=
    (1+a*(q^2)^(N+1))*(1-a*q)*
      ((1+a)*window a (q^2) 0 N*window a⁻¹ (q^2) 0 N-
        (a+(q^2)^N)*oddPrefix q N) := by
  have ht := finite_telescope a q ha N
  have he : (1+a*(q^2)^(N+1))*(∑ n ∈ Finset.range N,companion a q n N)=
      (1+a⁻¹*(q^2)^N)*windowSeries (a*q^2) q N := by
    rw [windowSeries,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    exact companion_endpoint a q ha hq0 n N (Finset.mem_range.mp hn)
  have hs : a^3*q^3*(1+a⁻¹*(q^2)^N)=a^2*q^3*(a+(q^2)^N) := by field_simp [ha]
  linear_combination (1+a*(q^2)^(N+1))*ht + a^3*q^3*he + windowSeries (a*q^2) q N*hs

end RNotes.PartII.Chapter06.Entry_6_3_15_Certificate


