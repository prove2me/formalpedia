-- Prove2me | solution 1 for inverse_hilbert_diagonal_binomial_prime_window
-- status  : ACCEPTED   (prove)
-- author  : @bueno_ricardo
-- created : 2026-12-02T10:13:49.891833+00:00
-- url     : https://prove2.me/submissions/b82e5698-f1da-4265-9cc3-2a223e3ba2f2

import Mathlib
import Theorems.hex_9f.hex_82.Thm_inverse_hilbert_lcm_square_iff_composite
import Theorems.hex_31.hex_60.Thm_inverse_hilbert_lcm_diagonal_and_gcd
import Theorems.hex_45.hex_c3.Thm_inverse_hilbert_normalized_row_lcm_valuation

namespace HilbertWindow
private def C (n : ℕ) := n * (Finset.range n).lcm (fun i => n*(n-1).choose i*(n+i).choose i)
private def D (n : ℕ) := (Finset.range n).lcm (fun i =>
  (i+i+1)*(n+i).choose (n-1-i)*(n+i).choose (n-1-i)*((i+i).choose i)^2)
private def K (n : ℕ) := if (2*n-1).Prime then 2*n-1 else 1
private theorem Cv {n p k : ℕ} (pp : p.Prime) (lo : p^k≤n) (hi : n<p^(k+1)) :
    (C n).factorization p=2*k+ if p^(k+1)<n+n/p^k*p^k then 1 else 0 := by
  cases n with
  | zero => have := pow_pos pp.pos k;omega
  | succ r => simpa only [C,Nat.succ_eq_add_one,Nat.add_sub_cancel] using
      inverse_hilbert_normalized_row_lcm_valuation r p k pp lo hi
private theorem Cpos {n : ℕ} (hn : 0<n) : 0<C n := by
  apply Nat.mul_pos hn
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro i hi
  have := Finset.mem_range.mp hi
  exact (Nat.mul_pos (Nat.mul_pos hn (Nat.choose_pos (by omega))) (Nat.choose_pos (by omega))).ne'
private theorem connection {n : ℕ} (hn : 2≤n) : (n^2*D n)*K n=(C n)^2 := by
  have d := (inverse_hilbert_lcm_diagonal_and_gcd n hn).1
  have s := (inverse_hilbert_lcm_square_iff_composite n hn).1
  dsimp only at d s
  unfold D K C
  rw [d,mul_assoc,s,mul_pow]
private def primes (a h : ℕ) := (Finset.Ioc a (a+h)).filter Nat.Prime
private theorem prodVal {s : Finset ℕ} (H : ∀ q∈s, Nat.Prime q) (p : ℕ) :
    (∏ q ∈ s, q).factorization p = if p∈s then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    have pq := H q (Finset.mem_insert_self ..)
    have sp : ∀ i∈s, Nat.Prime i := fun i hi => H i (Finset.mem_insert_of_mem hi)
    have nz : (∏ i ∈ s, i) ≠ 0 := (Finset.prod_ne_zero_iff.mpr fun i hi => (sp i hi).ne_zero)
    rw [Finset.prod_insert hq,Nat.factorization_mul pq.ne_zero nz,Finsupp.add_apply,ih sp]
    by_cases e : p=q
    · subst p;simp [pq.factorization_self,hq]
    · simp [pq.factorization,e,Ne.symm e]
private theorem small : ∀ a h : Fin 17, 3≤a.val → 1≤h.val → h.val≤a.val →
    (a.val+h.val).choose h.val / ((a.val+h.val).choose h.val).gcd (D ((a.val+1)/2)) =
      ∏ p ∈ primes a.val h.val,p := by decide
private theorem window (a h : ℕ) (ha : 3≤a) (hh : 1≤h) (hh' : h≤a) :
    (a+h).choose h / ((a+h).choose h).gcd (D ((a+1)/2)) = ∏ p ∈ primes a h,p := by
  classical
  by_cases sm : a<17
  · exact small ⟨a,sm⟩ ⟨h,by omega⟩ ha hh hh'
  let b := (a+1)/2
  have hb : 9≤b := by dsimp [b];omega
  have ab : 2*b-1≤a ∧ a≤2*b := by dsimp [b];omega
  let X := (a+h).choose h
  have xp : 0<X := Nat.choose_pos (by omega)
  have cp := Cpos (n:=b) (by omega)
  have kp : 0<K b := by unfold K;split_ifs <;> omega
  have conn := connection (n:=b) (by omega)
  have dp : D b ≠ 0 := by intro e;rw [e] at conn;simp only [Nat.mul_zero,Nat.zero_mul] at conn; exact (pow_ne_zero 2 cp.ne') conn.symm
  let G := X.gcd (D b)
  have gp : G≠0 := (Nat.gcd_pos_of_pos_left _ xp).ne'
  have ps : ∀ p∈primes a h, Nat.Prime p := fun _ hi => (Finset.mem_filter.mp hi).2
  have prodnz : (∏ p ∈ primes a h,p)≠0 := Finset.prod_ne_zero_iff.mpr fun p hi => (ps p hi).ne_zero
  suffices eq : X=(∏ p ∈ primes a h,p)*G by
    change X/G=_
    rw [eq,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero gp)]
  apply Nat.eq_of_factorization_eq xp.ne' (Nat.mul_ne_zero prodnz gp)
  intro p
  rw [Nat.factorization_mul prodnz gp,Finsupp.add_apply,prodVal ps]
  change X.factorization p = _ + (X.gcd (D b)).factorization p
  rw [Nat.factorization_gcd xp.ne' dp]
  change X.factorization p = (if p∈primes a h then 1 else 0) + min (X.factorization p) ((D b).factorization p)
  by_cases pp : Nat.Prime p
  · have pe := pp.two_le
    let k := Nat.log p b
    have lo : p^k≤b := Nat.pow_log_le_self _ (by omega)
    have hi : b<p^(k+1) := Nat.lt_pow_succ_log_self pp.one_lt _
    have val := congrArg (fun z : ℕ => z.factorization p) conn
    simp only [Nat.factorization_mul (Nat.mul_ne_zero (pow_ne_zero 2 (by omega : b≠0)) dp) kp.ne',
      Nat.factorization_mul (pow_ne_zero 2 (by omega : b≠0)) dp,Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at val
    have cv := Cv pp lo hi
    have mem : p∈primes a h ↔ a<p ∧ p≤a+h := by simp [primes,pp]
    have cap (t : ℕ) (bd : a+h<p^(t+1)) : X.factorization p≤t := by
      change ((a+h).choose h).factorization p≤t
      rw [Nat.factorization_choose pp (by omega) (Nat.log_lt_of_lt_pow (by omega) bd)]
      exact (Finset.card_filter_le ..).trans_eq (by simp)
    by_cases pb : p≤b
    · have kn : 1≤k := by
        by_contra! hk
        have e : k=0 := by omega
        rw [e,pow_one] at hi
        omega
      have kv : (K b).factorization p=0 := by
        unfold K;split_ifs with pr
        · have ne : 2*b-1≠p := by omega
          simp [pr.factorization,ne,Ne.symm ne]
        · simp
      have bv : b.factorization p≤k := by
        have v := Nat.ordProj_le p (by omega : b≠0)
        change p^(b.factorization p)≤b at v
        by_contra! bad
        have := Nat.pow_le_pow_right pp.pos (show k+1≤b.factorization p by omega)
        omega
      have bd : X.factorization p≤2*k := by
        by_cases big : 4≤p
        · have t := Nat.mul_le_mul_left (p^(k+1)) big
          have y := cap (k+1) (by rw [pow_succ p (k+1)];omega)
          omega
        · have kk : 2≤k := by
            by_contra! bad
            have e : k=1 := by omega
            rw [e] at hi
            interval_cases p <;> norm_num at hi <;> omega
          have t := Nat.mul_le_mul_left (p^(k+1)) (show 4≤p*p by nlinarith)
          have y := cap (k+2) (by rw [show k+2+1=(k+1)+2 by omega,pow_add,pow_two];omega)
          omega
      rw [if_neg (by rw [mem];omega),zero_add,min_eq_left]
      rw [kv] at val
      split_ifs at cv <;> omega
    · have bn : b.factorization p=0 := Nat.factorization_eq_zero_of_not_dvd (fun d=>pb (Nat.le_of_dvd (by omega) d))
      have cv0 := Cv (k:=0) pp (by simpa using (show 1≤b by omega) : p^0≤b) (by simpa using (show b<p by omega))
      simp only [pow_zero,pow_one,Nat.div_one,mul_one,mul_zero,zero_add] at cv0
      have bound : a+h<p^2 := by rw [pow_two];nlinarith
      have kum := Nat.factorization_choose pp (show h≤a+h by omega) (Nat.log_lt_of_lt_pow (by omega : a+h≠0) bound)
      have ico : Finset.Ico 1 2 = {1} := by decide
      rw [ico] at kum
      by_cases pa : a<p
      · have no : (K b).factorization p=0 := by
          unfold K;split_ifs with pr
          · have e : 2*b-1≠p := by omega
            simp [pr.factorization,e,Ne.symm e]
          · simp
        have dz : (D b).factorization p=0 := by rw [if_neg (by omega)] at cv0;omega
        rw [dz,min_zero,add_zero]
        change ((a+h).choose h).factorization p=_
        rw [kum]
        by_cases up : p≤a+h
        · simp [Finset.filter_singleton,pow_one,Nat.mod_eq_of_lt (show h<p by omega),Nat.mod_eq_of_lt pa,mem,pa,up,show p≤h+a by omega]
        · simp [Finset.filter_singleton,pow_one,Nat.mod_eq_of_lt (show h<p by omega),Nat.mod_eq_of_lt pa,mem,pa,up,show ¬p≤h+a by omega]
      · have odd := (Nat.Prime.mod_two_eq_one_iff_ne_two pp).mpr (show p≠2 by omega)
        have pk : (K b).factorization p≤1 := by
          unfold K;split_ifs with pr
          · by_cases e : p=2*b-1
            · subst p;simp [pr.factorization_self]
            · simp [pr.factorization,e,Ne.symm e]
          · simp
        rw [if_pos (by omega)] at cv0
        have cx := cap 1 bound
        rw [if_neg (by rw [mem];omega),zero_add,min_eq_left]
        omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ pp,primes,pp]
end HilbertWindow

theorem solution (a h : ℕ) (ha : 3≤a) (hh : 1≤h) (hw : h≤a) :
    let b := (a+1)/2
    let D := (Finset.range b).lcm (fun i =>
      (i+i+1)*(b+i).choose (b-1-i)*(b+i).choose (b-1-i)*((i+i).choose i)^2)
    (a+h).choose h / ((a+h).choose h).gcd D =
      ∏ p ∈ (Finset.Ioc a (a+h)).filter Nat.Prime,p :=
  HilbertWindow.window a h ha hh hw
