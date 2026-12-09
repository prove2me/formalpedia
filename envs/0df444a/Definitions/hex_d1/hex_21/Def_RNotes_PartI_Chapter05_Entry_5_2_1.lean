-- Prove2me | Definitions.hex_d1.hex_21.Def_RNotes_PartI_Chapter05_Entry_5_2_1
-- name    : RNotes_PartI_Chapter05_Entry_5_2_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:37:36.873741+00:00
-- url     : https://prove2.me/theorems/d121ac5d-8b2a-5697-afd3-e64aba7b8505
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.Entry_5_2_1
-- statement:
--   Support module `RNotes.PartI.Chapter05.Entry_5_2_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 32 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.Entry_5_2_1 of the rnote repository at 163a232e.

import Definitions.hex_0e.hex_55.Def_RNotes_PartI_Chapter05_ContinuedFractionDefs
import Definitions.hex_c8.hex_7c.Def_RNotes_PartI_Chapter05_StrictCF
import Definitions.hex_c8.hex_b1.Def_RNotes_PartI_Chapter05_PeriodAlgebra

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 5.2.1 (Lost Notebook p. 46)

Source: Andrews–Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 131,
one-based PDF page 139 (locator printed page 126 / PDF 134 is the section
start; the restated entry is on printed page 131).

Notation (Section 5.1, printed p. 125): `R(a) := a/(1 + aq/(1 + aq^2/(1 + ⋯)))`
(5.1.5), whose value is by convention the limit of the approximants
`P_n(a)/Q_n(a) = a/(1 + aq/(1 + ⋯ + aq^{n-1}/1))` (partial numerators
`a_n = a q^{n-1}`, recurrences (5.1.3)).


*Entry 5.2.1.* Let `q` be a primitive `m`th root of unity and `|a| < 1/4`.  Then
`R(a) = (P_{m-1}(a) + ½{-1 + √(1 + 4a^m)}) / Q_{m-1}(a)`, where
`P_{m-1}(a)/Q_{m-1}(a) = a/(1 + aq/(1 + ⋯ + aq^{m-2}/1))`.

Encoding: `R(a)` exists and equals the right side, i.e. the approximants tend
to it.  `√` is the principal square root `(·)^(1/2 : ℂ)`; since
`|4a^m| < 1`, `1 + 4a^m` lies in the right half plane, where this is the
unambiguous branch.

Numerical check (mpmath, 40 digits, 4000 approximants): `(h,m) ∈ {(1,1),(1,2),
(1,5),(2,7),(3,8),(5,12)}`, `q = e^{2πih/m}`, `a ∈ {0.1+0.15i, -0.2+0.05i, 0.24}`:
all residuals `< 3e-40`.  Verdict: TRUE.

Proof: Via StrictCF convergence and limit evaluation for primitive roots of unity.
-/

namespace RNotes.PartI.Chapter05.Entry_5_2_1

open Filter Topology RNotes.PartI.Chapter05.ContinuedFractionDefs
open RNotes.PartI.Chapter05.StrictCF

/-- Partial numerators of `R(a)`: `a_n = a q^{n-1}` for `n ≥ 1`. -/
def numer (a q : ℂ) (n : ℕ) : ℂ := a * q ^ (n - 1)

private lemma primitive_root_norm_eq_one (m : ℕ) (q : ℂ)
    (hq : IsPrimitiveRoot q m) (hm : 0 < m) : ‖q‖ = 1 := by
  have hpow : ‖q‖ ^ m = 1 := by
    calc
      ‖q‖ ^ m = ‖q ^ m‖ := by rw [norm_pow]
      _ = 1 := by rw [hq.pow_eq_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg q) (Nat.ne_of_gt hm)).mp hpow

/-! Auxiliary transfer algebra. All positions in this auxiliary run are zero-based. -/

-- Definitional projection rules, independent of the core simp-lemma names.
private lemma pair_fst_reduce {α β : Type*} (x : α) (y : β) :
    (x, y).1 = x := rfl

private lemma pair_snd_reduce {α β : Type*} (x : α) (y : β) :
    (x, y).2 = y := rfl

private def gStep {R : Type*} [CommRing R] (c : R) (v : R × R) : R × R :=
  (c * v.2, v.1 + v.2)

private def gRun {R : Type*} [CommRing R] (b : ℕ → R) (k : ℕ) :
    ℕ → (R × R) → (R × R)
  | 0, v => v
  | n + 1, v => gStep (b k) (gRun b (k + 1) n v)

private lemma gRun_snoc {R : Type*} [CommRing R] (b : ℕ → R) (k n : ℕ)
    (v : R × R) :
    gRun b k (n + 1) v = gRun b k n (gStep (b (k + n)) v) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    change gStep (b k) (gRun b (k + 1) (n + 1) v) =
      gStep (b k) (gRun b (k + 1) n (gStep (b (k + (n + 1))) v))
    rw [ih (k + 1), show k + 1 + n = k + (n + 1) by omega]

private lemma gRun_first {R : Type*} [CommRing R] (b : ℕ → R) (k n : ℕ) :
    gRun b k (n + 1) (1, 0) = gRun b k n (0, 1) := by
  rw [gRun_snoc]
  simp [gStep]

private lemma gRun_columns {R : Type*} [CommRing R] (b : ℕ → R)
    (k n : ℕ) (v : R × R) :
    gRun b k n v =
      (v.1 * (gRun b k n (1, 0)).1 + v.2 * (gRun b k n (0, 1)).1,
       v.1 * (gRun b k n (1, 0)).2 + v.2 * (gRun b k n (0, 1)).2) := by
  induction n generalizing k with
  | zero =>
    apply Prod.ext <;> simp [gRun]
  | succ n ih =>
    simp only [gRun]
    rw [ih (k + 1)]
    apply Prod.ext <;> simp only [gStep, pair_fst_reduce, pair_snd_reduce] <;> ring

private lemma gRun_translate {R : Type*} [CommRing R] (b : ℕ → R)
    (k n : ℕ) (v : R × R) :
    gRun b (k + 1) n v = gRun (fun j => b (j + 1)) k n v := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [gRun]
    rw [ih (k + 1)]

private lemma gRun_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (b : ℕ → R) (k n : ℕ) (v : R × R) :
    (f (gRun b k n v).1, f (gRun b k n v).2) =
      gRun (fun j => f (b j)) k n (f v.1, f v.2) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have h1 := congrArg Prod.fst (ih (k + 1))
    have h2 := congrArg Prod.snd (ih (k + 1))
    try simp only [pair_fst_reduce, pair_snd_reduce] at h1 h2
    simp only [gRun, gStep, pair_fst_reduce, pair_snd_reduce, map_mul, map_add]
    rw [h1, h2]

private def gTrace {R : Type*} [CommRing R] (b : ℕ → R) (k n : ℕ) : R :=
  (gRun b k n (1, 0)).1 + (gRun b k n (0, 1)).2

private lemma gTrace_translate {R : Type*} [CommRing R] (b : ℕ → R)
    (k n : ℕ) :
    gTrace b (k + 1) n = gTrace (fun j => b (j + 1)) k n := by
  unfold gTrace
  rw [gRun_translate b k n (1, 0), gRun_translate b k n (0, 1)]

private lemma gTrace_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (b : ℕ → R) (k n : ℕ) :
    f (gTrace b k n) = gTrace (fun j => f (b j)) k n := by
  unfold gTrace
  rw [map_add]
  have h1 := congrArg Prod.fst (gRun_map f b k n (1, 0))
  have h2 := congrArg Prod.snd (gRun_map f b k n (0, 1))
  simp only [pair_fst_reduce, pair_snd_reduce, map_one, map_zero] at h1 h2
  rw [h1, h2]

/-- Trace is unchanged by rotating a full period. -/
private lemma gTrace_rotate {R : Type*} [CommRing R] (b : ℕ → R)
    (k n : ℕ) (hp : b (k + (n + 1)) = b k) :
    gTrace b k (n + 1) = gTrace b (k + 1) (n + 1) := by
  unfold gTrace
  have h1 : gRun b k (n + 1) (1, 0) =
      gStep (b k) (gRun b (k + 1) n (1, 0)) := rfl
  have h2 : gRun b k (n + 1) (0, 1) =
      gStep (b k) (gRun b (k + 1) n (0, 1)) := rfl
  rw [h1, h2, gRun_first b (k + 1) n,
    gRun_snoc b (k + 1) n (0, 1)]
  rw [show k + 1 + n = k + (n + 1) by omega, hp]
  simp only [gStep, pair_fst_reduce, pair_snd_reduce, mul_one, zero_add]
  rw [gRun_columns b (k + 1) n (b k, 1)]
  simp only [pair_fst_reduce, pair_snd_reduce, one_mul]
  ring

private lemma zeroRun_e2 (k n : ℕ) :
    gRun (fun _ : ℕ => (0 : ℂ)) k n (0, 1) = (0, 1) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [gRun, ih (k + 1)]
    simp [gStep]

private lemma gTrace_zero (k n : ℕ) :
    gTrace (fun _ : ℕ => (0 : ℂ)) k (n + 1) = 1 := by
  unfold gTrace
  rw [gRun_first]
  simp [zeroRun_e2]

private lemma gRun_deg (b : ℕ → Polynomial ℂ)
    (hb : ∀ k, (b k).natDegree ≤ 1) (k n : ℕ) :
    (gRun b k n (0, 1)).1.natDegree ≤ n ∧
      (gRun b k n (0, 1)).2.natDegree ≤ n := by
  induction n generalizing k with
  | zero => simp [gRun]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (k + 1)
    change (b k * (gRun b (k + 1) n (0, 1)).2).natDegree ≤ n + 1 ∧
      ((gRun b (k + 1) n (0, 1)).1 +
        (gRun b (k + 1) n (0, 1)).2).natDegree ≤ n + 1
    constructor
    · simpa only [Nat.add_comm] using
        Polynomial.natDegree_mul_le_of_le (hb k) h2
    · exact (Polynomial.natDegree_add_le_of_degree_le h1 h2).trans
        (Nat.le_succ n)

private lemma gTrace_deg (b : ℕ → Polynomial ℂ)
    (hb : ∀ k, (b k).natDegree ≤ 1) (k n : ℕ) :
    (gTrace b k (n + 1)).natDegree ≤ n := by
  unfold gTrace
  rw [gRun_first]
  change ((gRun b k n (0, 1)).1 +
    ((gRun b (k + 1) n (0, 1)).1 +
      (gRun b (k + 1) n (0, 1)).2)).natDegree ≤ n
  exact Polynomial.natDegree_add_le_of_degree_le
    (gRun_deg b hb k n).1
    (Polynomial.natDegree_add_le_of_degree_le
      (gRun_deg b hb (k + 1) n).1 (gRun_deg b hb (k + 1) n).2)

private lemma coeff_comp_scale (p : Polynomial ℂ) (q : ℂ) (j : ℕ) :
    (p.comp (Polynomial.X * Polynomial.C q)).coeff j = p.coeff j * q ^ j := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hr]
    ring
  | monomial n a =>
    have he : Polynomial.C a * (Polynomial.X * Polynomial.C q) ^ n =
        Polynomial.C (a * q ^ n) * Polynomial.X ^ n := by
      rw [mul_pow, map_mul, map_pow]
      ring
    rw [Polynomial.monomial_comp, he, Polynomial.C_mul_X_pow_eq_monomial]
    by_cases h : n = j
    · subst j
      simp
    · simp [Polynomial.coeff_monomial, h]

/-- The trace polynomial has degree below the order and is invariant under
multiplying its variable by the primitive root. Thus only the constant
coefficient survives; the constant coefficient is one. -/
private lemma trace_root (m : ℕ) (q a : ℂ) (hq : IsPrimitiveRoot q m)
    (hm : 0 < m) : gTrace (fun j => a * q ^ j) 0 m = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  let b : ℕ → Polynomial ℂ := fun j => Polynomial.X * (Polynomial.C q) ^ j
  let p : Polynomial ℂ := gTrace b 0 (n + 1)
  have hbdeg : ∀ j, (b j).natDegree ≤ 1 := by
    intro j
    calc
      (b j).natDegree ≤ (Polynomial.X : Polynomial ℂ).natDegree +
          ((Polynomial.C q) ^ j).natDegree := Polynomial.natDegree_mul_le
      _ = 1 := by
        rw [← map_pow, Polynomial.natDegree_X, Polynomial.natDegree_C] <;> norm_num
  have hpdeg : p.natDegree ≤ n := gTrace_deg b hbdeg 0 n
  have hrot : gTrace b 0 (n + 1) = gTrace b 1 (n + 1) := by
    apply gTrace_rotate
    change Polynomial.X * (Polynomial.C q) ^ (0 + (n + 1)) =
      Polynomial.X * (Polynomial.C q) ^ 0
    simp only [Nat.zero_add, pow_zero, ← map_pow, hq.pow_eq_one, map_one]
  have hc : p.comp (Polynomial.X * Polynomial.C q) = p := by
    let f := Polynomial.compRingHom (Polynomial.X * Polynomial.C q)
    have hmap := gTrace_map f b 0 (n + 1)
    change p.comp (Polynomial.X * Polynomial.C q) =
      gTrace (fun j => f (b j)) 0 (n + 1) at hmap
    have hshift : (fun j => f (b j)) = fun j => b (j + 1) := by
      funext j
      change (Polynomial.X * (Polynomial.C q) ^ j).comp
        (Polynomial.X * Polynomial.C q) =
          Polynomial.X * (Polynomial.C q) ^ (j + 1)
      rw [Polynomial.mul_comp, Polynomial.X_comp, Polynomial.pow_comp,
        Polynomial.C_comp, pow_succ]
      ring
    rw [hshift, ← gTrace_translate b 0 (n + 1)] at hmap
    exact hmap.trans hrot.symm
  have heval0 : p.eval 0 = 1 := by
    have hmap := gTrace_map (Polynomial.evalRingHom (0 : ℂ)) b 0 (n + 1)
    have hb0 : (fun j => Polynomial.evalRingHom (0 : ℂ) (b j)) =
        fun _ : ℕ => (0 : ℂ) := by
      funext j
      simp [b]
    rw [hb0, gTrace_zero] at hmap
    exact hmap
  have hp1 : p = 1 := by
    apply Polynomial.ext
    intro j
    by_cases hj : j = 0
    · subst j
      rw [Polynomial.coeff_zero_eq_eval_zero, heval0]
      simp
    · have hcoeff1 : (1 : Polynomial ℂ).coeff j = 0 := by
        simp [Polynomial.coeff_one, hj, Ne.symm hj]
      rw [hcoeff1]
      by_cases hlarge : n < j
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hpdeg.trans_lt hlarge)
      · have hqj : q ^ j ≠ 1 := hq.pow_ne_one_of_pos_of_lt hj (by omega)
        have h := congrArg (fun r : Polynomial ℂ => r.coeff j) hc
        change (p.comp (Polynomial.X * Polynomial.C q)).coeff j = p.coeff j at h
        rw [coeff_comp_scale] at h
        have hzero : p.coeff j * (q ^ j - 1) = 0 := by
          linear_combination h
        exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hqj)
  have hmap := gTrace_map (Polynomial.evalRingHom a) b 0 (n + 1)
  have hba : (fun j => Polynomial.evalRingHom a (b j)) =
      fun j => a * q ^ j := by
    funext j
    simp [b]
  rw [hba] at hmap
  change p.eval a = gTrace (fun j => a * q ^ j) 0 (n + 1) at hmap
  rw [hp1, Polynomial.eval_one] at hmap
  exact hmap.symm

private def gDet {R : Type*} [CommRing R] (b : ℕ → R) (k n : ℕ) : R :=
  (gRun b k n (1, 0)).1 * (gRun b k n (0, 1)).2 -
    (gRun b k n (0, 1)).1 * (gRun b k n (1, 0)).2

private lemma gDet_snoc {R : Type*} [CommRing R] (b : ℕ → R) (k n : ℕ) :
    gDet b k (n + 1) = -(b (k + n)) * gDet b k n := by
  unfold gDet
  rw [gRun_first b k n, gRun_snoc b k n (0, 1)]
  simp only [gStep, pair_fst_reduce, pair_snd_reduce, mul_one, zero_add]
  rw [gRun_columns b k n (b (k + n), 1)]
  simp only [pair_fst_reduce, pair_snd_reduce, one_mul]
  ring

private lemma triangular_succ (n : ℕ) :
    (n + 1) * ((n + 1) - 1) / 2 = n * (n - 1) / 2 + n := by
  cases n with
  | zero => decide
  | succ n =>
    change (n + 1 + 1) * (n + 1) / 2 = (n + 1) * n / 2 + (n + 1)
    rw [show (n + 1 + 1) * (n + 1) =
      (n + 1) * n + 2 * (n + 1) by ring]
    rw [Nat.add_mul_div_left _ _ (by norm_num)]

private lemma gDet_geom (a q : ℂ) (n : ℕ) :
    gDet (fun j => a * q ^ j) 0 n = (-a) ^ n * q ^ (n * (n - 1) / 2) := by
  induction n with
  | zero => simp [gDet, gRun]
  | succ n ih =>
    rw [gDet_snoc, ih, triangular_succ, pow_succ (-a), pow_add] <;>
      (try simp only [Nat.zero_add]) <;> ring

private lemma root_tri (m : ℕ) (q : ℂ) (hq : IsPrimitiveRoot q m)
    (hm : 0 < m) :
    q ^ (m * (m - 1) / 2) = (-1 : ℂ) ^ (m - 1) := by
  by_cases he : m % 2 = 0
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, m = t * 2 := ⟨m / 2, by omega⟩
    have he' : m * (m - 1) = (t * (m - 1)) * 2 := by
      rw [ht]
      ring
    have htri : m * (m - 1) / 2 = t * (m - 1) := by omega
    have hneg : q ^ t = (-1 : ℂ) :=
      (hq.pow hm ht).eq_neg_one_of_two_right
    rw [htri, pow_mul, hneg]
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, m = 2 * t + 1 := ⟨m / 2, by omega⟩
    have e : m - 1 = 2 * t := by omega
    have he' : m * (m - 1) = (m * t) * 2 := by
      rw [e]
      ring
    have htri : m * (m - 1) / 2 = m * t := by omega
    rw [htri, pow_mul, hq.pow_eq_one, one_pow, e, pow_mul]
    norm_num

private lemma det_root (m : ℕ) (q a : ℂ) (hq : IsPrimitiveRoot q m)
    (hm : 0 < m) : gDet (fun j => a * q ^ j) 0 m = -(a ^ m) := by
  rw [gDet_geom, root_tri m q hq hm]
  have hpow (x : ℂ) : x ^ m = x ^ (m - 1) * x := by
    calc
      x ^ m = x ^ ((m - 1) + 1) := by congr 1 <;> omega
      _ = x ^ (m - 1) * x := pow_succ _ _
  rw [hpow (-a)]
  calc
    (-a) ^ (m - 1) * (-a) * (-1) ^ (m - 1) =
        ((-a) ^ (m - 1) * (-1) ^ (m - 1)) * (-a) := by ring
    _ = -(a ^ m) := by
      rw [← mul_pow, show (-a) * (-1 : ℂ) = a by ring, hpow a]
      ring

private lemma run_bridge (a q : ℂ) (k n : ℕ) (v : ℂ × ℂ) :
    run (numer a q) (k + 1) n v =
      gRun (fun j => a * q ^ j) k n v := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    change step (a * q ^ ((k + 1) - 1))
      (run (numer a q) (k + 1 + 1) n v) =
      gStep (a * q ^ k) (gRun (fun j => a * q ^ j) (k + 1) n v)
    rw [show k + 1 - 1 = k by omega, ih (k + 1)] <;> rfl

private lemma bp_period (b : ℕ → ℂ) (m : ℕ)
    (hp : ∀ k, 1 ≤ k → b (k + m) = b k) (n k : ℕ) (hk : 1 ≤ k) :
    bp b (k + m) n = bp b k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [bp_succ]
    rw [hp k hk, show k + m + 1 = k + 1 + m by omega,
      ih (k + 1) (by omega)]

/-- Apply a finite transfer to the actual terminal limit vector. The scalar
factor is a product of nonvanishing (1 + tail-limit) denominators. -/
private lemma run_limit_vector (b : ℕ → ℂ) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : r < 1 / 4) (hb : ∀ k, 1 ≤ k → ‖b k‖ ≤ r)
    (n k : ℕ) (hk : 1 ≤ k) :
    ∃ d : ℂ, run b k n (limit b (k + n), 1) = d • (limit b k, 1) ∧
      (1 / 2 : ℝ) ^ n ≤ ‖d‖ := by
  induction n generalizing k with
  | zero =>
    exact ⟨1, by simp [run], by norm_num⟩
  | succ n ih =>
    obtain ⟨d, hd, hnorm⟩ := ih (k + 1) (by omega)
    have hs := (limit_spec b r hr0 hr hb (k + 1) (by omega)).2
    have hl := limit_rec b r hr0 hr hb k hk
    have hstep : step (b k) (limit b (k + 1), 1) =
        (1 + limit b (k + 1)) • (limit b k, 1) := by
      apply Prod.ext
      · change b k * 1 = (1 + limit b (k + 1)) * limit b k
        rw [hl]
        field_simp [half_den_ne _ hs] <;> ring
      · change limit b (k + 1) + 1 = (1 + limit b (k + 1)) * 1
        ring
    refine ⟨d * (1 + limit b (k + 1)), ?_, ?_⟩
    · change step (b k) (run b (k + 1) n (limit b (k + (n + 1)), 1)) = _
      rw [show k + (n + 1) = k + 1 + n by omega, hd, step_smul,
        hstep, smul_smul]
    · rw [pow_succ, norm_mul]
      exact mul_le_mul hnorm (half_den _ hs) (by norm_num) (norm_nonneg d)

/-- Limit evaluation for primitive m-th root of unity. -/
theorem limit_eval (m : ℕ) (q a : ℂ) (hq : IsPrimitiveRoot q m) (hm : 0 < m)
    (ha : ‖a‖ < 1 / 4) :
    limit (numer a q) 1 =
      (P (numer a q) (m - 1) + (1 / 2) * (-1 + (1 + 4 * a ^ m) ^ (1 / 2 : ℂ))) /
        Q (numer a q) (m - 1) := by
  let b : ℕ → ℂ := numer a q
  let c : ℕ → ℂ := fun j => a * q ^ j
  let L : ℂ := limit b 1
  letI : NeZero m := ⟨ne_of_gt hm⟩
  have hqnorm : ‖q‖ = 1 := primitive_root_norm_eq_one m q hq hm
  have hb : ∀ k : ℕ, 1 ≤ k → ‖b k‖ ≤ ‖a‖ := by
    intro k hk
    simp [b, numer, norm_mul, norm_pow, hqnorm]
  have hperb : ∀ k : ℕ, 1 ≤ k → b (k + m) = b k := by
    intro k hk
    change a * q ^ (k + m - 1) = a * q ^ (k - 1)
    rw [show k + m - 1 = k - 1 + m by omega, pow_add,
      hq.pow_eq_one, mul_one]
  have hper : limit b (1 + m) = L := by
    have ht : tail b (1 + m) = tail b 1 := by
      funext n
      unfold tail
      rw [bp_period b m hperb n 1 (by decide)]
    change limUnder atTop (tail b (1 + m)) = limUnder atTop (tail b 1)
    rw [ht]
  obtain ⟨d, hd, hbound⟩ :=
    run_limit_vector b ‖a‖ (norm_nonneg a) ha hb m 1 (by decide)
  rw [hper] at hd
  let u : ℂ × ℂ := gRun c 0 m (1, 0)
  let v : ℂ × ℂ := gRun c 0 m (0, 1)
  have hu : u = (P b (m - 1), Q b (m - 1)) := by
    have h := gRun_first c 0 (m - 1)
    rw [show m - 1 + 1 = m by omega] at h
    change gRun c 0 m (1, 0) = _
    rw [h]
    change gRun (fun j => a * q ^ j) 0 (m - 1) (0, 1) = _
    rw [← run_bridge a q 0 (m - 1) (0, 1)]
    exact bp_eq_PQ b (m - 1)
  have htrace : u.1 + v.2 = 1 := trace_root m q a hq hm
  have hdet : u.1 * v.2 - v.1 * u.2 = -(a ^ m) :=
    det_root m q a hq hm
  have hrun : gRun c 0 m (L, 1) = d • (L, 1) := by
    change gRun (fun j => a * q ^ j) 0 m (L, 1) = _
    rw [← run_bridge a q 0 m (L, 1)]
    exact hd
  rw [gRun_columns c 0 m (L, 1)] at hrun
  have hfirst : L * u.1 + v.1 = d * L := by
    simpa only [pair_fst_reduce, pair_snd_reduce, Prod.smul_fst, smul_eq_mul,
      one_mul, u, v] using congrArg Prod.fst hrun
  have hsecond : L * u.2 + v.2 = d := by
    simpa only [pair_fst_reduce, pair_snd_reduce, Prod.smul_snd, smul_eq_mul,
      one_mul, mul_one, u, v] using congrArg Prod.snd hrun
  have hD : u.2 * L + v.2 = d := by
    linear_combination hsecond
  have hfix : u.1 * L + v.1 = (u.2 * L + v.2) * L := by
    rw [hD]
    linear_combination hfirst
  have hpow : ‖a‖ ^ m < (1 / 4 : ℝ) ^ m :=
    pow_lt_pow_left₀ ha (norm_nonneg a) (ne_of_gt hm)
  have hbig : ‖a ^ m‖ < ‖u.2 * L + v.2‖ ^ 2 := by
    rw [hD, norm_pow]
    calc
      ‖a‖ ^ m < (1 / 4 : ℝ) ^ m := hpow
      _ = ((1 / 2 : ℝ) ^ m) ^ 2 := by
        calc
          (1 / 4 : ℝ) ^ m = ((1 / 2 : ℝ) ^ 2) ^ m := by norm_num
          _ = ((1 / 2 : ℝ) ^ m) ^ 2 := by
            rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 m]
      _ ≤ ‖d‖ ^ 2 := pow_le_pow_left₀ (by positivity) hbound 2
  have hquarter : (1 / 4 : ℝ) ^ m ≤ 1 / 4 := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ]
    have hh : (1 / 4 : ℝ) ^ n ≤ (1 : ℝ) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    rw [one_pow] at hh
    linarith
  have hsmall : ‖a ^ m‖ < 1 / 4 := by
    rw [norm_pow]
    exact hpow.trans_le hquarter
  have hneg := Complex.re_le_norm (-(a ^ m))
  rw [Complex.neg_re, norm_neg] at hneg
  have hw : 0 < (1 + 4 * a ^ m).re := by
    norm_num [Complex.add_re, Complex.mul_re]
    linarith
  have hQ : u.2 ≠ 0 := by
    rw [hu]
    exact Q_ne_zero b ‖a‖ ha hb (m - 1)
  have hres := RNotes.PartI.Chapter05.PeriodAlgebra.period_value
    u.1 v.1 u.2 v.2 L (a ^ m) hQ htrace hdet hfix hbig hw
  rw [hu] at hres
  exact hres

/-- Entry 5.2.1. -/
theorem entry_5_2_1 (m : ℕ) (q a : ℂ) (hq : IsPrimitiveRoot q m) (hm : 0 < m)
    (ha : ‖a‖ < 1 / 4) :
    Tendsto (fun n => P (numer a q) n / Q (numer a q) n) atTop
      (𝓝 ((P (numer a q) (m - 1) + (1 / 2) * (-1 + (1 + 4 * a ^ m) ^ (1 / 2 : ℂ))) /
        Q (numer a q) (m - 1))) := by
  letI : NeZero m := ⟨ne_of_gt hm⟩
  have hqnorm : ‖q‖ = 1 := primitive_root_norm_eq_one m q hq hm
  have hb : ∀ k : ℕ, 1 ≤ k → ‖numer a q k‖ ≤ ‖a‖ := by
    intro k hk
    simp [numer, norm_mul, norm_pow, hqnorm]
  have hconv := PQ_tendsto (numer a q) ‖a‖ (norm_nonneg a) ha hb
  have heval := limit_eval m q a hq hm ha
  simpa only [heval] using hconv

end RNotes.PartI.Chapter05.Entry_5_2_1


