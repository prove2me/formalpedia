-- Prove2me | Definitions.hex_28.hex_9a.Def_RNotes_PartI_Chapter05_Entry_5_3_2
-- name    : RNotes_PartI_Chapter05_Entry_5_3_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:42:18.699202+00:00
-- url     : https://prove2.me/theorems/289a13ff-35aa-5651-893d-3ac883814495
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.Entry_5_3_2
-- statement:
--   Support module `RNotes.PartI.Chapter05.Entry_5_3_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.Entry_5_3_2 of the rnote repository at 70aab5fc.

import Definitions.hex_0e.hex_55.Def_RNotes_PartI_Chapter05_ContinuedFractionDefs
import Definitions.hex_da.hex_c9.Def_RNotes_PartI_Chapter05_Entry_5_3_1
import Definitions.hex_c8.hex_7c.Def_RNotes_PartI_Chapter05_StrictCF

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 5.3.2 (Lost Notebook p. 57)

Source: Andrews–Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 135,
one-based PDF page 143.  Definition (5.3.1) on printed page 133 (PDF 141).

(5.3.1): `ε = 1/(1 + aq/(1 + aq^2/(1 + ⋯ + aq^n/(1 + λε))))`, `n` a fixed
positive integer.  `A_n(a)` is as in Entry 5.3.1.

*Entry 5.3.2.* Let `|a| < 1/4`, `|λ| < 1/4`, and `|q| ≤ 1`.  If `ε` is the
continued fraction defined in (5.3.1), then
`ε = (A_{n-2}(aq) + Z)/A_{n-1}(a)`, where `Z` is a root of
`λZ^2 + {A_n(a) + λA_{n-2}(aq)} Z = (-a)^n q^{n(n+1)/2}`   (5.3.5)
and the ambiguous sign in the solution of (5.3.5) is always positive.
(The sign claim is false; see the correction below.)

Encoding.
* Substituting (5.3.1) into itself, `ε` is the (periodic) infinite continued
  fraction `K(α_k/1)` with `α_1 = 1` and, for `k ≥ 2` with `j = k-1`,
  `α_k = λ` if `(n+1) ∣ j` and `α_k = a q^{j mod (n+1)}` otherwise; i.e.
  partial numerators `1, aq, …, aq^n, λ, aq, …, aq^n, λ, …`.  As in the book's
  proof (Lemma 5.2.2), `ε` is the limit of its approximants; the theorem
  asserts that the approximants converge to the stated value.
* With `Y = A_n(a) + λA_{n-2}(aq)` and `c = (-a)^n q^{n(n+1)/2}`, the "+" root
  (5.3.9) is `Z = (-Y + √(Y^2 + 4λc))/(2λ)` with the principal square root.
  For `λ = 0` (allowed by `|λ| < 1/4`) (5.3.5) is linear and its unique root is
  `Z = c/Y`; this is the case split in `Zplus`.
* `entry_5_3_2_root` records that `Zplus` is a root of (5.3.5) when `λ ≠ 0`.

Correction (2026-11-30).  The sign claim is false.  For `n = 30`, `q = 1`,
`a = (-1 + 10i)/100`, `λ = 1/10` the principal-root `Zplus` gives a value of modulus
above 2, while every approximant has modulus at most 2
(`RNotes/Refutations/Entry_5_3_2_Refutation.lean`, checked in Lean).  Over 3000 random
samples with `n ∈ [1,30]`, `|a|,|λ| < 1/4`, `|q| ≤ 1` (8000 approximants, renormalized
recurrence) the principal root misses the limit in 32 cases, while the root of least modulus
gives the limit in all 3000.  The earlier check (n ≤ 6, 300 samples) missed the failures.
Convergence holds by Worpitzky's theorem, since every partial numerator after the first has
modulus below 1/4.  `entry_5_3_2` states the entry with the root of least modulus.
-/

namespace RNotes.PartI.Chapter05.Entry_5_3_2

open Filter Topology RNotes.PartI.Chapter05.ContinuedFractionDefs
open RNotes.PartI.Chapter05.Entry_5_3_1

/-- Partial numerators of `ε` (see the module docstring). -/
def numer (n : ℕ) (a q lam : ℂ) (k : ℕ) : ℂ :=
  if k ≤ 1 then 1 else
    if (k - 1) % (n + 1) = 0 then lam else a * q ^ ((k - 1) % (n + 1))

/-- `Y = A_n(a) + λ A_{n-2}(aq)` (5.3.7). -/
def Y (n : ℕ) (a q lam : ℂ) : ℂ := Aint q a (n : ℤ) + lam * Aint q (a * q) ((n : ℤ) - 2)

/-- Right side `(-a)^n q^{n(n+1)/2}` of (5.3.5). -/
def c (n : ℕ) (a q : ℂ) : ℂ := (-a) ^ n * q ^ (n * (n + 1) / 2)

/-- The root of (5.3.5) with the positive sign (5.3.9); for `λ = 0` the unique root. -/
noncomputable def Zplus (n : ℕ) (a q lam : ℂ) : ℂ :=
  if lam = 0 then c n a q / Y n a q lam else
    (-Y n a q lam + (Y n a q lam ^ 2 + 4 * lam * c n a q) ^ (1 / 2 : ℂ)) / (2 * lam)

/-- `Zplus` solves (5.3.5) when `λ ≠ 0`. -/
theorem entry_5_3_2_root (n : ℕ) (a q lam : ℂ) (hlam : lam ≠ 0) :
    lam * Zplus n a q lam ^ 2 + Y n a q lam * Zplus n a q lam = c n a q := by
  set s := (Y n a q lam ^ 2 + 4 * lam * c n a q) ^ (1 / 2 : ℂ) with hsdef
  have hs : s ^ 2 = Y n a q lam ^ 2 + 4 * lam * c n a q := by
    have h2 : (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ := by norm_num
    rw [hsdef, h2]
    exact Complex.cpow_nat_inv_pow _ (by norm_num)
  simp only [Zplus, if_neg hlam]
  rw [← hsdef]
  field_simp
  linear_combination hs


open RNotes.PartI.Chapter05.StrictCF

-- Equality of finite pairs whenever the two coefficient streams agree from
-- their respective starting indices.
private lemma pair_congr_from (u v : ℕ → ℂ) (k l N : ℕ)
    (h : ∀ j : ℕ, u (k+j) = v (l+j)) :
    bp u k N = bp v l N := by
  induction N generalizing k l with
  | zero => rfl
  | succ N ih =>
    have h0 : u k = v l := by simpa only [Nat.add_zero] using h 0
    rw [bp_succ, bp_succ, h0]
    congr 1
    apply ih
    intro j
    simpa only [Nat.add_assoc] using h (1+j)

private lemma small_qmul (a q : ℂ) (ha : ‖a‖ ≤ 1/4) (hq : ‖q‖ ≤ 1) :
    ‖a*q‖ ≤ 1/4 := by
  rw [norm_mul]
  calc
    ‖a‖*‖q‖ ≤ ‖a‖*1 := mul_le_mul_of_nonneg_left hq (norm_nonneg _)
    _ = ‖a‖ := mul_one _
    _ ≤ 1/4 := ha

private lemma reciprocal_bound (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    ‖1/(1+z)‖ ≤ 2 := by
  have h := half_den z hz
  rw [norm_div, norm_one]
  apply (div_le_iff₀ (show 0 < ‖1+z‖ by linarith)).2
  linarith

-- A lower bound on the actual finite-block denominator, including the
-- terminal eta.  This uses the finite fraction theorem only on its domain.
private theorem block_good (q eta : ℂ) (hq : ‖q‖ ≤ 1)
    (he : ‖eta‖ ≤ 1/2) (m : ℕ) (a : ℂ) (ha : ‖a‖ ≤ 1/4) :
    cfDefined q eta m a ∧ ‖cf q eta m a‖ ≤ 2 ∧
      (1/2 : ℝ)^(m+1) ≤
        ‖Aint q a (m : ℤ) + eta*Aint q a ((m : ℤ)-1)‖ := by
  induction m generalizing a with
  | zero =>
    have hm1 : Aint q a (-1 : ℤ) = 1 := by norm_num [Aint]
    have hm2 : Aint q a (-2 : ℤ) = 0 := by norm_num [Aint]
    have h0 : Aint q a (0 : ℤ) = 1 := by
      have hh : Aint q a (0 : ℤ) =
          Aint q a (-1 : ℤ) + a*q^0*Aint q a (-2 : ℤ) :=
        entry_5_3_1_iii q a 0
      simpa only [hm1, hm2, mul_zero, add_zero] using hh
    refine ⟨half_den_ne eta he, reciprocal_bound eta he, ?_⟩
    change (1/2 : ℝ)^1 ≤ ‖Aint q a (0 : ℤ) + eta*Aint q a (-1 : ℤ)‖
    simpa only [h0, hm1, mul_one, pow_one] using half_den eta he
  | succ m ih =>
    have haq := small_qmul a q ha hq
    obtain ⟨hd, hx, hl⟩ := ih (a*q) haq
    have hs : ‖a*q*cf q eta m (a*q)‖ ≤ 1/2 := by
      rw [norm_mul]
      calc
        ‖a*q‖*‖cf q eta m (a*q)‖ ≤ (1/4 : ℝ)*2 :=
          mul_le_mul haq hx (norm_nonneg _) (by norm_num)
        _ = 1/2 := by norm_num
    have hd' : cfDefined q eta (m+1) a :=
      ⟨hd, half_den_ne _ hs⟩
    refine ⟨hd', reciprocal_bound _ hs, ?_⟩
    obtain ⟨hD, hcf⟩ := entry_5_3_1_iv q eta (a*q) m hd
    have hmult := (eq_div_iff hD).mp hcf
    have hcast1 : (((m+1 : ℕ) : ℤ)-1) = (m : ℤ) := by push_cast; ring
    have hcast2 : (((m+1 : ℕ) : ℤ)-2) = (m : ℤ)-1 := by push_cast; ring
    have hrec1 := entry_5_3_1_ii q a (m+1)
    have hrec2 := entry_5_3_1_ii q a m
    simp only [hcast1,hcast2] at hrec1
    have heq :
        Aint q a ((m+1 : ℕ) : ℤ) + eta*Aint q a (((m+1 : ℕ) : ℤ)-1) =
          (Aint q (a*q) (m : ℤ) + eta*Aint q (a*q) ((m : ℤ)-1)) *
            (1+a*q*cf q eta m (a*q)) := by
      rw [hcast1,hrec1,hrec2,show a*q^2 = a*q*q by ring]
      linear_combination -(a*q)*hmult
    rw [heq,norm_mul,pow_succ]
    exact mul_le_mul hl (half_den _ hs) (by positivity) (norm_nonneg _)

-- The periodic tail gives the limit of the original, exceptional-first-
-- numerator continued fraction.  No convergence assertion is made for a
-- stream containing 1 using the strict-disk hypothesis.
private theorem periodic_limit (n : ℕ) (a q lam : ℂ)
    (ha : ‖a‖ < 1/4) (hlam : ‖lam‖ < 1/4) (hq : ‖q‖ ≤ 1) :
    ∃ x : ℂ, ‖x‖ ≤ 2 ∧ x = cf q (lam*x) n a ∧
      Tendsto (fun N => P (numer n a q lam) N / Q (numer n a q lam) N)
        atTop (𝓝 x) := by
  let u : ℕ → ℂ := numer n a q lam
  let b : ℕ → ℂ := fun k =>
    if k % (n+1) = 0 then lam else a*q^(k % (n+1))
  let r : ℝ := max ‖a‖ ‖lam‖
  have hr0 : 0 ≤ r := (norm_nonneg a).trans (le_max_left _ _)
  have hr : r < 1/4 := max_lt ha hlam
  have hb : ∀ k : ℕ, 1 ≤ k → ‖b k‖ ≤ r := by
    intro k hk
    dsimp [b]
    split_ifs
    · exact le_max_right _ _
    · rw [norm_mul,norm_pow]
      calc
        ‖a‖*‖q‖^(k % (n+1)) ≤ ‖a‖*1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq) (norm_nonneg _)
        _ = ‖a‖ := mul_one _
        _ ≤ r := le_max_left _ _
  have hu (k : ℕ) (hk : 1 ≤ k) : u (k+1) = b k := by
    have hh : ¬ k+1 ≤ 1 := by omega
    simp [u,numer,b,hh]
  have hfirst : u 1 = 1 := by simp [u,numer]
  have hperiod (k : ℕ) : b (k+(n+1)) = b k := by
    simp [b, Nat.add_mod]
  have hbp (N : ℕ) : bp u 2 N = bp b 1 N := by
    apply pair_congr_from
    intro j
    rw [show 2+j = (1+j)+1 by omega]
    exact hu (1+j) (by omega)
  have ht (N : ℕ) : tail u 2 N = tail b 1 N := by
    unfold tail
    rw [hbp N]
  have hspec (k : ℕ) (hk : 1 ≤ k) :=
    limit_spec b r hr0 hr hb k hk
  let X : ℕ → ℂ := fun k => 1/(1+limit b k)
  have hXrec (k : ℕ) (hk : 1 ≤ k) :
      X k = 1/(1+b k*X (k+1)) := by
    change 1/(1+limit b k) = 1/(1+b k*(1/(1+limit b (k+1))))
    rw [limit_rec b r hr0 hr hb k hk]
    congr 2
    ring
  have hbpper (N : ℕ) : bp b (n+2) N = bp b 1 N := by
    apply pair_congr_from
    intro j
    rw [show n+2+j = (1+j)+(n+1) by omega,hperiod]
  have htailper : tail b (n+2) = tail b 1 := by
    funext N
    unfold tail
    rw [hbpper N]
  have hlimper : limit b (n+2) = limit b 1 := by
    unfold limit
    rw [htailper]
  have hXper : X (n+2) = X 1 := by
    simp only [X,hlimper]
  have hbn : b (n+1) = lam := by simp [b]
  have hbk (k : ℕ) (hk : 1 ≤ k) (hk' : k < n+1) :
      b k = a*q^k := by
    simp [b,Nat.mod_eq_of_lt hk',show k ≠ 0 by omega]
  have hblock : ∀ m k : ℕ, 1 ≤ k → k+m = n+1 →
      X k = cf q (lam*X 1) m (a*q^(k-1)) := by
    intro m
    induction m with
    | zero =>
      intro k hk heq
      have heq' : k = n+1 := by omega
      subst k
      rw [hXrec (n+1) (by omega),hbn,hXper]
      rfl
    | succ m ih =>
      intro k hk heq
      have hk' : k < n+1 := by omega
      have hh := ih (k+1) (by omega) (by omega)
      rw [hXrec k hk,hbk k hk hk',hh]
      have he1 : (k+1)-1 = k := by omega
      have he2 : a*q^(k-1)*q = a*q^k := by
        rw [mul_assoc,← pow_succ,show k-1+1=k by omega]
      simp only [cf,he1,he2]
  have hfix : X 1 = cf q (lam*X 1) n a := by
    simpa only [Nat.sub_self,pow_zero,mul_one] using
      hblock n 1 (by omega) (by omega)
  have hXsmall : ‖X 1‖ ≤ 2 :=
    reciprocal_bound _ (hspec 1 (by omega)).2
  have happ (N : ℕ) :
      P u (N+1)/Q u (N+1) = 1/(1+tail b 1 N) := by
    obtain ⟨hd,hs⟩ := tail_regular b r hr hb N 1 (by omega)
    have hd' : (bp u 2 N).2 ≠ 0 := by rw [hbp]; exact hd
    have hs' : ‖tail u 2 N‖ ≤ 1/2 := by rw [ht]; exact hs
    have hv := (tail_step_algebra u 1 N hd' (half_den_ne _ hs')).2
    rw [hfirst,ht] at hv
    calc
      _ = tail u 1 (N+1) := by unfold tail; rw [bp_eq_PQ]
      _ = _ := hv
  have hshift : Tendsto (fun N : ℕ => P u (N+1)/Q u (N+1))
      atTop (𝓝 (X 1)) := by
    have h := (hspec 1 (by omega)).1
    have hh : Tendsto (fun N : ℕ => (1 : ℂ)/(1+tail b 1 N))
        atTop (𝓝 (X 1)) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add h)
        (half_den_ne _ (hspec 1 (by omega)).2)
    exact hh.congr (fun N => (happ N).symm)
  have hall : Tendsto (fun N : ℕ => P u N/Q u N) atTop (𝓝 (X 1)) := by
    apply Metric.tendsto_atTop.2
    intro eps heps
    obtain ⟨M,hM⟩ := Metric.tendsto_atTop.1 hshift eps heps
    refine ⟨M+1,?_⟩
    intro N hN
    have h := hM (N-1) (by omega)
    simpa only [show N-1+1=N by omega] using h
  exact ⟨X 1,hXsmall,hfix,hall⟩


/-- Entry 5.3.2 with the root chosen correctly: the approximants of `ε` converge to
`(A_{n-2}(aq) + Z)/A_{n-1}(a)` where `Z` is a root of (5.3.5) of least modulus (the root that
tends to `c/Y` as `λ → 0`).  The book's reading "positive sign", taken as the principal
square root (`Zplus`), is false; see
`RNotes/Refutations/Entry_5_3_2_Refutation.lean`. -/
theorem entry_5_3_2 (n : ℕ) (hn : 0 < n) (a q lam : ℂ) (ha : ‖a‖ < 1 / 4)
    (hlam : ‖lam‖ < 1 / 4) (hq : ‖q‖ ≤ 1) :
    ∃ Z : ℂ, lam * Z ^ 2 + Y n a q lam * Z = c n a q ∧
      (∀ W : ℂ, lam * W ^ 2 + Y n a q lam * W = c n a q → ‖Z‖ ≤ ‖W‖) ∧
      Tendsto (fun N => P (numer n a q lam) N / Q (numer n a q lam) N) atTop
        (𝓝 ((Aint q (a * q) ((n : ℤ) - 2) + Z) / Aint q a ((n : ℤ) - 1))) := by
  obtain ⟨x,hx,hfix,hlim⟩ := periodic_limit n a q lam ha hlam hq
  let D : ℂ := Aint q a ((n : ℤ)-1)
  let B : ℂ := Aint q (a*q) ((n : ℤ)-2)
  let C : ℂ := Aint q a (n : ℤ)
  let E : ℂ := Aint q (a*q) ((n : ℤ)-1)
  let H : ℂ := C + lam*x*D
  let Z : ℂ := D*x-B
  have hD : D ≠ 0 := by
    obtain ⟨m,hm⟩ : ∃ m : ℕ, n = m+1 := ⟨n-1,by omega⟩
    have hh := block_good q 0 hq (by simp) m a ha.le
    have hpos : (0 : ℝ) < (1/2 : ℝ)^(m+1) := by positivity
    have hcast : (n : ℤ)-1 = (m : ℤ) := by omega
    have hbound : (1/2 : ℝ)^(m+1) ≤ ‖D‖ := by
      simpa only [D,hcast,zero_mul,add_zero] using hh.2.2
    exact norm_pos_iff.mp (lt_of_lt_of_le hpos hbound)
  have heta : ‖lam*x‖ ≤ 1/2 := by
    rw [norm_mul]
    calc
      ‖lam‖*‖x‖ ≤ (1/4 : ℝ)*2 :=
        mul_le_mul hlam.le hx (norm_nonneg _) (by norm_num)
      _ = 1/2 := by norm_num
  obtain ⟨hdef,_,hH⟩ := block_good q (lam*x) hq heta n a ha.le
  change (1/2 : ℝ)^(n+1) ≤ ‖H‖ at hH
  have hHpos : 0 < ‖H‖ := lt_of_lt_of_le (by positivity) hH
  have hH0 : H ≠ 0 := norm_pos_iff.mp hHpos
  have hformula := (entry_5_3_1_iv q (lam*x) a n hdef).2
  change cf q (lam*x) n a = (E+lam*x*B)/H at hformula
  rw [← hfix] at hformula
  have hfixmul := (eq_div_iff hH0).mp hformula
  have hdet : D*E-C*B = c n a q := entry_5_3_1_i q a n
  have hZH : Z*H = c n a q := by
    dsimp only [Z,H] at hfixmul ⊢
    linear_combination D*hfixmul+hdet
  have hY : Y n a q lam + lam*Z = H := by
    dsimp only [Y,Z,H,C,B,D]
    ring
  have hroot : lam*Z^2 + Y n a q lam*Z = c n a q := by
    calc
      _ = Z*(Y n a q lam+lam*Z) := by ring
      _ = _ := by rw [hY,hZH]
  have hc : ‖c n a q‖ ≤ (1/4 : ℝ)^n := by
    unfold c
    rw [norm_mul,norm_pow,norm_neg,norm_pow]
    calc
      ‖a‖^n * ‖q‖^(n*(n+1)/2) ≤ ‖a‖^n*1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq) (by positivity)
      _ = ‖a‖^n := mul_one _
      _ ≤ (1/4 : ℝ)^n := pow_le_pow_left₀ (norm_nonneg a) ha.le _
  have hcl : ‖lam*c n a q‖ ≤ (1/4 : ℝ)^(n+1) := by
    rw [norm_mul,pow_succ]
    calc
      ‖lam‖*‖c n a q‖ ≤ (1/4 : ℝ)*(1/4 : ℝ)^n :=
        mul_le_mul hlam.le hc (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hcompare : ‖lam*Z‖ ≤ ‖H‖ := by
    have hprod : ‖lam*Z‖*‖H‖ = ‖lam*c n a q‖ := by
      rw [← norm_mul,mul_assoc,hZH]
    have hsq : (1/4 : ℝ)^(n+1) ≤ ‖H‖*‖H‖ := by
      calc
        _ = (1/2 : ℝ)^(n+1)*(1/2 : ℝ)^(n+1) := by
          rw [← mul_pow]
          norm_num
        _ ≤ _ := mul_le_mul hH hH (by positivity) (norm_nonneg _)
    by_contra! hbad
    have hh := mul_lt_mul_of_pos_right hbad hHpos
    rw [hprod] at hh
    exact (not_lt_of_ge (hcl.trans hsq)) hh
  refine ⟨Z,hroot,?_,?_⟩
  · intro W hW
    by_cases hWZ : W = Z
    · rw [hWZ]
    · have hf : (W-Z)*(lam*(W+Z)+Y n a q lam) = 0 := by
        linear_combination hW-hroot
      have hv : lam*(W+Z)+Y n a q lam = 0 :=
        (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hWZ)
      have hw : lam*W = -H := by
        linear_combination hv-hY
      have hlam0 : lam ≠ 0 := by
        intro hzero
        rw [hzero,zero_mul] at hw
        exact hH0 (by linear_combination hw)
      have hh : ‖lam*Z‖ ≤ ‖lam*W‖ := by
        rw [hw,norm_neg]
        exact hcompare
      rw [norm_mul,norm_mul] at hh
      by_contra! hbad
      exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_left hbad (norm_pos_iff.mpr hlam0))
  · have heq : (B+Z)/D = x := by
      apply (div_eq_iff hD).2
      dsimp only [Z]
      ring
    change Tendsto (fun N => P (numer n a q lam) N / Q (numer n a q lam) N)
      atTop (𝓝 ((B+Z)/D))
    rw [heq]
    exact hlim

end RNotes.PartI.Chapter05.Entry_5_3_2


