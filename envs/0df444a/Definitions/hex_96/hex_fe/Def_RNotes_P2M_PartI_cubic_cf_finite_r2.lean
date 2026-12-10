-- Prove2me | Definitions.hex_96.hex_fe.Def_RNotes_P2M_PartI_cubic_cf_finite_r2
-- name    : RNotes_P2M_PartI_cubic_cf_finite_r2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T01:24:03.84981+00:00
-- url     : https://prove2.me/theorems/96fe4b8f-680c-592f-9efd-c9c5bcb29245
-- title:
--   Lost Notebook formalization support module P2M.PartI.cubic_cf_finite
-- statement:
--   Support module `RNotes.P2M.PartI.cubic_cf_finite` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 42 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.cubic_cf_finite of the rnote repository at 702b352d.

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_9e.hex_10.Def_RNotes_P2M_PartI_cubic_cf_gauss_r2
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Cubic continued fraction: finite continuant infrastructure.

The state `ch03Continuants a n` is `((A_{n-1},A_n),(B_{n-1},B_n))` with
`A_{-1}=1, A_0=1, B_{-1}=0, B_0=1` and
`X_{n+1}=X_n+a(n+1)X_{n-1}`.  We write `D_n=A_n` (denominator) and
`N_n=B_n` (numerator).  This file proves the recurrence bridge and the
zero case.
-/
namespace RamanujanLostNotebook.PartI
open Filter Topology

noncomputable section

/-- Denominator continuant. -/
def ch03D (a : ℕ → ℂ) (n : ℕ) : ℂ := (ch03Continuants a n).1.2

/-- Numerator continuant. -/
def ch03N (a : ℕ → ℂ) (n : ℕ) : ℂ := (ch03Continuants a n).2.2

theorem ch03D_zero (a : ℕ → ℂ) : ch03D a 0 = 1 := rfl
theorem ch03N_zero (a : ℕ → ℂ) : ch03N a 0 = 1 := rfl

theorem ch03D_one (a : ℕ → ℂ) : ch03D a 1 = 1 + a 1 := by
  simp [ch03D, ch03Continuants]

theorem ch03N_one (a : ℕ → ℂ) : ch03N a 1 = 1 := by
  simp [ch03N, ch03Continuants]

theorem ch03D_rec (a : ℕ → ℂ) (n : ℕ) :
    ch03D a (n + 2) = ch03D a (n + 1) + a (n + 2) * ch03D a n := by
  simp [ch03D, ch03Continuants, Nat.add_assoc]

theorem ch03N_rec (a : ℕ → ℂ) (n : ℕ) :
    ch03N a (n + 2) = ch03N a (n + 1) + a (n + 2) * ch03N a n := by
  simp [ch03N, ch03Continuants, Nat.add_assoc]

theorem ch03Convergent_eq (a : ℕ → ℂ) (n : ℕ) :
    ch03Convergent a n = ch03N a n / ch03D a n := rfl

/-- The selector returns the limit of a convergent sequence. -/
theorem ch03SequenceValue_eq_of_tendsto (f : ℕ → ℂ) (L : ℂ)
    (h : Tendsto f atTop (nhds L)) : ch03SequenceValue f = L := by
  have hex : ∃ z : ℂ, Tendsto f atTop (nhds z) := ⟨L, h⟩
  rw [ch03SequenceValue]
  rw [dif_pos hex]
  exact tendsto_nhds_unique (Classical.choose_spec hex) h

/-- If `a 1 = 0` and `a (n+2) = 0` for all `n`, then both continuants are 1. -/
theorem ch03D_eq_one_of_zero (a : ℕ → ℂ) (h1 : a 1 = 0)
    (h2 : ∀ n : ℕ, a (n + 2) = 0) : ∀ n : ℕ, ch03D a n = 1 := by
  intro n
  induction n with
  | zero => exact ch03D_zero _
  | succ n ih =>
    cases n with
    | zero => rw [ch03D_one, h1]; ring
    | succ m =>
      rw [show m + 1 + 1 = m + 2 by omega, ch03D_rec, h2 m, ih]
      ring

theorem ch03N_eq_one_of_zero (a : ℕ → ℂ) (h1 : a 1 = 0)
    (h2 : ∀ n : ℕ, a (n + 2) = 0) : ∀ n : ℕ, ch03N a n = 1 := by
  intro n
  induction n with
  | zero => exact ch03N_zero _
  | succ n ih =>
    cases n with
    | zero => exact ch03N_one _
    | succ m =>
      rw [show m + 1 + 1 = m + 2 by omega, ch03N_rec, h2 m, ih]
      ring

/-- The zero case: both continuants are 1, the convergent tends to 1, and
`ch03Cubic 0 = 0`. -/
theorem cubic_zero_case :
    (∀ n : ℕ, ch03D (fun k : ℕ => (0:ℂ) ^ 3 + (0:ℂ) ^ (2*k)) n = 1) ∧
    (∀ n : ℕ, ch03N (fun k : ℕ => (0:ℂ) ^ 3 + (0:ℂ) ^ (2*k)) n = 1) ∧
    (Tendsto (ch03Convergent (fun k : ℕ => (0:ℂ) ^ 3 + (0:ℂ) ^ (2*k))) atTop (nhds 1)) ∧
    (ch03Cubic 0 = 0) := by
  have ha1 : (fun k : ℕ => (0:ℂ) ^ 3 + (0:ℂ) ^ (2*k)) 1 = 0 := by norm_num
  have ha2 : ∀ n : ℕ, (fun k : ℕ => (0:ℂ) ^ 3 + (0:ℂ) ^ (2*k)) (n + 2) = 0 := by
    intro n; norm_num
  have hD := ch03D_eq_one_of_zero (fun k : ℕ => (0:ℂ) ^ 3 + (0:ℂ) ^ (2*k)) ha1 ha2
  have hN := ch03N_eq_one_of_zero (fun k : ℕ => (0:ℂ) ^ 3 + (0:ℂ) ^ (2*k)) ha1 ha2
  have hconst : ch03Convergent (fun k : ℕ => (0:ℂ) ^ 3 + (0:ℂ) ^ (2*k)) = fun _ => 1 := by
    funext n
    rw [ch03Convergent_eq, hD n, hN n]
    norm_num
  constructor
  · exact hD
  constructor
  · exact hN
  constructor
  · rw [hconst]
    exact tendsto_const_nhds
  · unfold ch03Cubic
    have hval := ch03SequenceValue_eq_of_tendsto
      (ch03Convergent (fun k : ℕ => (0:ℂ) ^ 3 + (0:ℂ) ^ (2*k))) 1
      (by rw [hconst]; exact tendsto_const_nhds)
    simp [hval]

/-! ## Hirschhorn partial numerators and continuants -/

/-- The parameter triples in the recurrence for `P_N`:
`T_0=(a,b,λ)` and `T_{j+1}=(y_j,x_j Q,z_j Q)`. -/
def Tsch (a b lam Q : ℂ) : ℕ → ℂ × ℂ × ℂ
  | 0 => (a, b, lam)
  | j+1 => let t := Tsch a b lam Q j; (t.2.1, t.1 * Q, t.2.2 * Q)

/-- The partial numerators `h_{j+1}` of Hirschhorn's continued fraction. -/
def hsch (a b lam Q : ℂ) (j : ℕ) : ℂ :=
  ((Tsch a b lam Q j).1 + (Tsch a b lam Q j).2.2) * Q

/-- The continuant `K_n(g_0,…,g_{n-1})` with `K_0=1`, `K_1=1+g_0`,
`K_{n+2}=K_{n+1}+g_{n+1}K_n`. -/
def Ksch (g : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 1 + g 0
  | n+2 => Ksch g (n+1) + g (n+1) * Ksch g n

@[simp] theorem Ksch_zero (g : ℕ → ℂ) : Ksch g 0 = 1 := rfl
@[simp] theorem Ksch_one (g : ℕ → ℂ) : Ksch g 1 = 1 + g 0 := rfl
@[simp] theorem Ksch_add_two (g : ℕ → ℂ) (n : ℕ) :
    Ksch g (n+2) = Ksch g (n+1) + g (n+1) * Ksch g n := rfl

/-- The continuant recurrence from the left:
`K_{n+2}(g_0,…)=K_{n+1}(g_1,…)+g_0 K_n(g_2,…)`. -/
theorem Ksch_shift (g : ℕ → ℂ) (n : ℕ) :
    Ksch g (n+2) = Ksch (fun i => g (i+1)) (n+1) + g 0 * Ksch (fun i => g (i+2)) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simp [Ksch]; ring
    rcases n with _ | m
    · simp [Ksch]; ring
    · rw [Ksch_add_two]
      rw [ih (m+1) (by omega), ih m (by omega)]
      rw [Ksch_add_two (g := fun i => g (i+1)) (n := m+1)]
      rw [Ksch_add_two (g := fun i => g (i+2)) (n := m)]
      ring

@[simp] theorem Tsch_succ (a b lam Q : ℂ) (j : ℕ) :
    Tsch a b lam Q (j+1) =
      ((Tsch a b lam Q j).2.1, (Tsch a b lam Q j).1 * Q, (Tsch a b lam Q j).2.2 * Q) := rfl

/-- Closed form of the parameter triples. -/
theorem Tsch_even_odd (a b lam Q : ℂ) (k : ℕ) :
    Tsch a b lam Q (2*k) = (a * Q^k, b * Q^k, lam * Q^(2*k)) ∧
    Tsch a b lam Q (2*k+1) = (b * Q^k, a * Q^(k+1), lam * Q^(2*k+1)) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [Tsch]
    · rw [Tsch_succ]; simp [Tsch]
  | succ k ih =>
    have hev : Tsch a b lam Q (2*(k+1)) =
        (a * Q^(k+1), b * Q^(k+1), lam * Q^(2*(k+1))) := by
      rw [show 2*(k+1) = 2*k+1+1 by ring, Tsch_succ, ih.2]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
    refine ⟨hev, ?_⟩
    rw [Tsch_succ, hev]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

/-- Explicit form of the partial numerators. -/
theorem hsch_eq (a b lam Q : ℂ) (j : ℕ) :
    hsch a b lam Q j =
      (if j % 2 = 0 then a * Q^((j+2)/2) + lam * Q^(j+1)
       else b * Q^((j+1)/2) + lam * Q^(j+1)) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · have hk : (2*k) % 2 = 0 := by omega
    rw [if_pos hk, hsch, (Tsch_even_odd a b lam Q k).1,
      show (2*k+2)/2 = k+1 by omega]
    dsimp only
    ring
  · have hk : ¬ (2*k+1) % 2 = 0 := by omega
    rw [if_neg hk, hsch, (Tsch_even_odd a b lam Q k).2,
      show (2*k+1+1)/2 = k+1 by omega]
    dsimp only
    ring

/-- The recurrence for `P_N` with the shifted parameter triples. -/
theorem Pfin_Tsch_rec (a b lam Q : ℂ) (j n : ℕ) (hn : 2 ≤ n) :
    Pfin Q (Tsch a b lam Q j).1 (Tsch a b lam Q j).2.1 (Tsch a b lam Q j).2.2 n
      = Pfin Q (Tsch a b lam Q (j+1)).1 (Tsch a b lam Q (j+1)).2.1 (Tsch a b lam Q (j+1)).2.2 (n-1)
        + hsch a b lam Q j * Pfin Q (Tsch a b lam Q (j+2)).1 (Tsch a b lam Q (j+2)).2.1 (Tsch a b lam Q (j+2)).2.2 (n-2) := by
  rw [Pfin_recurrence Q _ _ _ n hn]
  have h2 : j + 2 = (j + 1) + 1 := by omega
  rw [h2]
  simp only [Tsch_succ]
  rw [show hsch a b lam Q j = ((Tsch a b lam Q j).1 + (Tsch a b lam Q j).2.2) * Q from rfl]
  ring_nf

/-- Hirschhorn's denominator identity: `P_n(a,b,λ;Q)` is the continuant of
the first `n` partial numerators. -/
theorem Pfin_Tsch (a b lam Q : ℂ) :
    ∀ n j, Pfin Q (Tsch a b lam Q j).1 (Tsch a b lam Q j).2.1 (Tsch a b lam Q j).2.2 n
      = Ksch (fun i => hsch a b lam Q (j+i)) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j
    rcases n with _ | n
    · simp [Pfin_zero, Ksch]
    rcases n with _ | m
    · simp [Pfin_one, Ksch, hsch]; ring
    · rw [Pfin_Tsch_rec a b lam Q j (m+2) (by omega)]
      rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      rw [ih (m+1) (by omega) (j+1), ih m (by omega) (j+2)]
      rw [Ksch_shift (fun i => hsch a b lam Q (j+i)) m]
      have h1 : (fun i => hsch a b lam Q (j+1+i)) = (fun i => hsch a b lam Q (j+i+1)) := by
        funext i; congr 1; omega
      have h2 : (fun i => hsch a b lam Q (j+2+i)) = (fun i => hsch a b lam Q (j+i+2)) := by
        funext i; congr 1; omega
      rw [h1, h2]
      simp only [Nat.add_assoc, Nat.add_zero]

/-- The specialized parameter triple `T_j = (q^{j-1}, q^j, q^{2j})`. -/
theorem Tsch_spec (q : ℂ) (hq : q ≠ 0) (j : ℕ) :
    Tsch (q⁻¹) 1 1 (q^2) j = (q^j * q⁻¹, q^j, q^(2*j)) := by
  induction j with
  | zero => simp [Tsch]
  | succ j ih =>
    rw [Tsch_succ, ih]
    have h2 : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [h2, pow_add, pow_succ, pow_succ]
    field_simp
    ring

/-- The specialized partial numerators `h_{j+1} = q^{j+1} + q^{2(j+1)}`. -/
theorem hsch_spec (q : ℂ) (hq : q ≠ 0) (j : ℕ) :
    hsch (q⁻¹) 1 1 (q^2) j = q^(j+1) + q^(2*(j+1)) := by
  rw [hsch, Tsch_spec q hq j]
  have h2 : 2 * (j + 1) = 2 * j + 2 := by omega
  rw [h2, pow_add, pow_succ]
  field_simp
  ring

/-- The specialized partial-numerator sequence. -/
def gq (q : ℂ) (i : ℕ) : ℂ := q^(i+1) + q^(2*(i+1))

theorem hsch_spec' (q : ℂ) (hq : q ≠ 0) (j : ℕ) :
    hsch (q⁻¹) 1 1 (q^2) j = gq q j := by
  rw [hsch_spec q hq j]; rfl

/-- The denominator continuant is the continuant of the specialized partial
numerators. -/
theorem ch03D_eq_Ksch (q : ℂ) (n : ℕ) :
    ch03D (fun k : ℕ => q^k + q^(2*k)) n = Ksch (gq q) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n1
    · simp [ch03D_zero, Ksch]
    rcases n1 with _ | m
    · simp [ch03D_one, Ksch, gq]
    · change ch03D (fun k : ℕ => q^k + q^(2*k)) (m+2) = Ksch (gq q) (m+2)
      rw [ch03D_rec]
      rw [ih (m+1) (by omega), ih m (by omega), Ksch_add_two]
      congr 1

/-- The numerator continuant is the continuant of the shifted specialized
partial numerators. -/
theorem ch03N_eq_Ksch (q : ℂ) (n : ℕ) :
    ch03N (fun k : ℕ => q^k + q^(2*k)) (n+1) = Ksch (fun i => gq q (i+1)) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n1
    · simp [ch03N_one, Ksch]
    rcases n1 with _ | m
    · simp [ch03N, ch03Continuants, Ksch, gq]
    · change ch03N (fun k : ℕ => q^k + q^(2*k)) (m+3) = Ksch (fun i => gq q (i+1)) (m+2)
      rw [show m + 3 = (m+1) + 2 by omega, ch03N_rec]
      rw [ih (m+1) (by omega), ih m (by omega), Ksch_add_two]
      congr 1

/-- The denominator equals `P_n(q^{-1},1,1;q^2)`. -/
theorem ch03D_eq_Pfin (q : ℂ) (hq : q ≠ 0) (n : ℕ) :
    ch03D (fun k : ℕ => q^k + q^(2*k)) n = Pfin (q^2) (q⁻¹) 1 1 n := by
  rw [ch03D_eq_Ksch]
  have hP := Pfin_Tsch (Q := q^2) (a := q⁻¹) (b := 1) (lam := 1) n 0
  simp only [Tsch, Nat.zero_add] at hP
  rw [hP]
  congr 1
  funext i
  rw [hsch_spec' q hq i]

/-- The numerator equals `P_{n-1}(1,q,q^2;q^2)`. -/
theorem ch03N_eq_Pfin (q : ℂ) (hq : q ≠ 0) (n : ℕ) :
    ch03N (fun k : ℕ => q^k + q^(2*k)) (n+1) = Pfin (q^2) 1 q (q^2) n := by
  rw [ch03N_eq_Ksch]
  have hP := Pfin_Tsch (Q := q^2) (a := q⁻¹) (b := 1) (lam := 1) n 1
  simp only [Tsch, Tsch_succ, Nat.zero_add] at hP
  have hq2 : q⁻¹ * q^2 = q := by field_simp
  have hq2' : (1:ℂ) * q^2 = q^2 := by ring
  rw [hq2, hq2'] at hP
  rw [hP]
  congr 1
  funext i
  rw [show 1 + i = i + 1 by omega]
  rw [hsch_spec' q hq (i+1)]

/-! ## Explicit polynomial forms -/

theorem two_Delta (v : ℕ) : 2 * Delta v = v * (v+1) := by
  unfold Delta
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self v))

/-- Lemma 25: the exponent `2E(s,t,u)-s` is nonnegative. -/
theorem E_lower (s t u : ℕ) : s ≤ 2 * E s t u := by
  have h : 2 * Delta (s+t) = (s+t)*(s+t+1) := two_Delta (s+t)
  unfold E
  nlinarith [h, Nat.zero_le s, Nat.zero_le t, Nat.zero_le u]

/-- The explicit denominator polynomial `mathcal D_n(q)`. -/
def cubicD (q : ℂ) (n : ℕ) : ℂ :=
  ∑ s ∈ Finset.range ((n+1)/2 + 1), ∑ t ∈ Finset.range ((n+1)/2 + 1), ∑ u ∈ Finset.range ((n+1)/2 + 1),
    if s + t + u ≤ (n+1)/2 then q^(2*E s t u - s) * cN (q^2) n s t u else 0

theorem cubicD_eq_Pfin (q : ℂ) (hq : q ≠ 0) (n : ℕ) :
    cubicD q n = Pfin (q^2) (q⁻¹) 1 1 n := by
  simp only [cubicD, Pfin]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro u hu
  by_cases h : s + t + u ≤ (n+1)/2
  · rw [if_pos h, if_pos h]
    have hpow : (q⁻¹)^s * 1^t * 1^u * (q^2)^(E s t u) = q^(2*E s t u - s) := by
      rw [one_pow, one_pow, mul_one, mul_one, inv_pow, ← pow_mul,
        pow_sub₀ q hq (E_lower s t u)]
      ring
    rw [hpow]
  · rw [if_neg h, if_neg h]

/-- Lemma 26: the explicit denominator polynomial equals the denominator continuant. -/
theorem cubicD_eq (q : ℂ) (hq : q ≠ 0) (n : ℕ) :
    ch03D (fun k : ℕ => q^k + q^(2*k)) n = cubicD q n := by
  rw [cubicD_eq_Pfin q hq n, ch03D_eq_Pfin q hq n]

/-- The explicit numerator polynomial `mathcal N_n(q)`. -/
def cubicN (q : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 1 else
  ∑ s ∈ Finset.range (n/2 + 1), ∑ t ∈ Finset.range (n/2 + 1), ∑ u ∈ Finset.range (n/2 + 1),
    if s + t + u ≤ n/2 then q^(2*E s t u + t + 2*u) * cN (q^2) (n-1) s t u else 0

theorem cubicN_zero (q : ℂ) : cubicN q 0 = 1 := by simp [cubicN]

theorem cubicN_eq_Pfin (q : ℂ) (hq : q ≠ 0) (n : ℕ) :
    cubicN q (n+1) = Pfin (q^2) 1 q (q^2) n := by
  simp only [cubicN]
  rw [if_neg (by omega : n+1 ≠ 0)]
  try simp only [Nat.add_sub_cancel]
  simp only [Pfin]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro u hu
  by_cases h : s + t + u ≤ (n+1)/2
  · rw [if_pos h, if_pos h]
    have hpow : 1^s * q^t * (q^2)^u * (q^2)^(E s t u) = q^(2*E s t u + t + 2*u) := by
      rw [one_pow, one_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring
    rw [hpow]
  · rw [if_neg h, if_neg h]

/-- Lemma 27: the explicit numerator polynomial equals the numerator continuant. -/
theorem cubicN_eq (q : ℂ) (hq : q ≠ 0) (n : ℕ) :
    ch03N (fun k : ℕ => q^k + q^(2*k)) (n+1) = cubicN q (n+1) := by
  rw [cubicN_eq_Pfin q hq n, ch03N_eq_Pfin q hq n]

end
end RamanujanLostNotebook.PartI


