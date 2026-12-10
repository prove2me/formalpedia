-- Prove2me | Definitions.hex_90.hex_bd.Def_RNotes_PartI_Chapter05_Entry_5_2_1_d2
-- name    : RNotes_PartI_Chapter05_Entry_5_2_1_d2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T19:17:48.270595+00:00
-- url     : https://prove2.me/theorems/90bd7a37-cb3e-546b-8fb9-dbdb27a63d74
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.Entry_5_2_1
-- statement:
--   Support module `RNotes.PartI.Chapter05.Entry_5_2_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.Entry_5_2_1 of the rnote repository at 2f29395f.

import Definitions.hex_0e.hex_55.Def_RNotes_PartI_Chapter05_ContinuedFractionDefs
import Definitions.hex_c8.hex_7c.Def_RNotes_PartI_Chapter05_StrictCF
import Definitions.hex_c8.hex_b1.Def_RNotes_PartI_Chapter05_PeriodAlgebra
import Definitions.hex_d1.hex_21.Def_RNotes_PartI_Chapter05_Entry_5_2_1

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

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

/-- Trace identity expressed in canonical continuants. -/
theorem complementary_continuants (m : ℕ) (q a : ℂ)
    (hq : IsPrimitiveRoot q m) (hm : 0 < m) :
    P (numer a q) (m - 1) + Q (numer a q) m = 1 := by
  let c : ℕ → ℂ := fun j => a * q ^ j
  have hu : gRun c 0 m (1, 0) =
      (P (numer a q) (m - 1), Q (numer a q) (m - 1)) := by
    have h := gRun_first c 0 (m - 1)
    rw [show m - 1 + 1 = m by omega] at h
    rw [h]
    change gRun (fun j => a * q ^ j) 0 (m - 1) (0, 1) = _
    rw [← run_bridge a q 0 (m - 1) (0, 1)]
    exact bp_eq_PQ (numer a q) (m - 1)
  have hv : gRun c 0 m (0, 1) =
      (P (numer a q) m, Q (numer a q) m) := by
    change gRun (fun j => a * q ^ j) 0 m (0, 1) = _
    rw [← run_bridge a q 0 m (0, 1)]
    exact bp_eq_PQ (numer a q) m
  have h := trace_root m q a hq hm
  change (gRun c 0 m (1, 0)).1 + (gRun c 0 m (0, 1)).2 = 1 at h
  rw [hu, hv] at h
  exact h



end RNotes.PartI.Chapter05.Entry_5_2_1


