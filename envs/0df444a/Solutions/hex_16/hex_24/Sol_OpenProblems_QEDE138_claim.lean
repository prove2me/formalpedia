-- Prove2me | solution 1 for OpenProblems.QEDE138.claim
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-10T17:39:35.730808+00:00
-- url     : https://prove2.me/submissions/06976306-fc1e-48fe-a4ea-48f005ea6c89
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_49.hex_b9.Thm_ABC_Conjecture__49b98b
import Definitions.hex_8d.hex_87.Def_QED_E138

open scoped BigOperators
set_option maxHeartbeats 0

noncomputable section

namespace NW

private lemma rad_le_of_subset {m n : ℕ} (hsub : m.primeFactors ⊆ n.primeFactors) :
    radicalDM m ≤ radicalDM n := by
  unfold radicalDM
  exact Finset.prod_le_prod_of_subset_of_one_le hsub
    (by intro q hq; positivity)
    (by intro q hq hnot; exact (Nat.prime_of_mem_primeFactors hq).one_le)

private lemma rad_sq_le (n : ℕ) (Wf : Finset ℕ) (hn : n ≠ 0)
    (hWpos : ∀ q ∈ Wf, 0 < q)
    (hsmall : ∀ q ∈ n.primeFactors, q ∈ Wf ∨ 2 ≤ n.factorization q) :
    radicalDM n ^ 2 ≤ (Wf.prod id) ^ 2 * n := by
  let I : Finset ℕ := n.primeFactors
  let Iin : Finset ℕ := I.filter (fun q => q ∈ Wf)
  let Iout : Finset ℕ := I.filter (fun q => q ∉ Wf)
  have hpart : (∏ q ∈ Iin, q ^ 2) * (∏ q ∈ Iout, q ^ 2) = ∏ q ∈ I, q ^ 2 := by
    simpa [Iin, Iout] using (Finset.prod_filter_mul_prod_filter_not I (fun q => q ∈ Wf) (fun q => q ^ 2))
  have hin_sub : Iin ⊆ Wf := by
    intro q hq
    simp [Iin] at hq
    exact hq.2
  have hin_le : (∏ q ∈ Iin, q) ≤ Wf.prod id := by
    exact Finset.prod_le_prod_of_subset_of_one_le hin_sub
      (by intro q hq; positivity)
      (by intro q hq hnot; exact Nat.succ_le_of_lt (hWpos q hq))
  have hin_sq : (∏ q ∈ Iin, q ^ 2) ≤ (Wf.prod id) ^ 2 := by
    calc
      (∏ q ∈ Iin, q ^ 2) = (∏ q ∈ Iin, q) ^ 2 := by rw [Finset.prod_pow]
      _ ≤ (Wf.prod id) ^ 2 := pow_le_pow_left₀ (by positivity) hin_le 2
  have hout_sq : (∏ q ∈ Iout, q ^ 2) ≤ n := by
    have hle : (∏ q ∈ Iout, q ^ 2) ≤ ∏ q ∈ Iout, q ^ (n.factorization q) := by
      apply Finset.prod_le_prod
      · intro q hq; positivity
      · intro q hq
        have hqI : q ∈ I := (Finset.mem_filter.mp hq).1
        have hnot : q ∉ Wf := (Finset.mem_filter.mp hq).2
        rcases hsmall q hqI with hqW | hqexp
        · exact (hnot hqW).elim
        · exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hqI).pos hqexp
    have hsub : Iout ⊆ I := by intro q hq; exact (Finset.mem_filter.mp hq).1
    have hprodle : (∏ q ∈ Iout, q ^ (n.factorization q)) ≤ ∏ q ∈ I, q ^ (n.factorization q) := by
      exact Finset.prod_le_prod_of_subset_of_one_le hsub
        (by intro q hq; positivity)
        (by intro q hq hnot
            exact Nat.succ_le_of_lt (pow_pos (Nat.prime_of_mem_primeFactors hq).pos (n.factorization q)))
    have hfull : (∏ q ∈ I, q ^ (n.factorization q)) = n := by
      change n.factorization.prod (fun q e => q ^ e) = n
      exact Nat.factorization_prod_pow_eq_self hn
    rw [hfull] at hprodle
    exact le_trans hle hprodle
  unfold radicalDM
  change (∏ q ∈ n.primeFactors, q) ^ 2 ≤ (Wf.prod id) ^ 2 * n
  rw [show (∏ q ∈ n.primeFactors, q) ^ 2 = ∏ q ∈ I, q ^ 2 by
    rw [Finset.prod_pow]]
  rw [← hpart]
  exact Nat.mul_le_mul hin_sq hout_sq

end NW

namespace NW

private lemma not_dvd_two_pow_sub_one_of_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 ≤ p) :
    ¬ p ∣ 2 ^ p - 1 := by
  intro hd
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hzero : (((2 ^ p - 1 : ℕ) : ZMod p)) = 0 := (ZMod.natCast_eq_zero_iff (2 ^ p - 1) p).2 hd
  have hpne0 : p ≠ 0 := by omega
  have hle1 : 1 ≤ 2 ^ p := le_of_lt (Nat.one_lt_pow hpne0 (by norm_num))
  have hcast : ((2 ^ p - 1 : ℕ) : ZMod p) = (2 : ZMod p) ^ p - 1 := by
    rw [Nat.cast_sub hle1, Nat.cast_pow]
    norm_num
  rw [hcast, ZMod.pow_card] at hzero
  have hone : ((1 : ℕ) : ZMod p) = 0 := by
    calc
      ((1 : ℕ) : ZMod p) = (2 : ZMod p) - 1 := by norm_num
      _ = 0 := hzero
  have hpdvd1 : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).1 hone
  exact hp.not_dvd_one hpdvd1

private lemma nonwieferich_of_factorization_eq_one {q p : ℕ} (hq : Nat.Prime q)
    (hq2 : q ≠ 2) (hp3 : 3 ≤ p) (hqfac : (2 ^ p - 1).factorization q = 1) :
    ¬ ((q : ℤ) ^ 2 ∣ 2 ^ (q - 1) - 1) := by
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hqge3 : 3 ≤ q := by
    have hqpos : 2 ≤ q := hq.two_le
    omega
  have hpne0 : p ≠ 0 := by omega
  have hpowgt : 1 < 2 ^ p := Nat.one_lt_pow hpne0 (by norm_num)
  have hnpos : 2 ^ p - 1 ≠ 0 := by omega
  have hqdvd : q ∣ 2 ^ p - 1 := (hq.dvd_iff_one_le_factorization hnpos).2 (by rw [hqfac])
  intro hwie
  have hwienat : q ^ 2 ∣ 2 ^ (q - 1) - 1 := by
    have hcastq : ((q ^ 2 : ℕ) : ℤ) = (q : ℤ) ^ 2 := by norm_num
    have hle : 1 ≤ 2 ^ (q - 1) := le_of_lt (Nat.one_lt_pow (by omega : q - 1 ≠ 0) (by norm_num))
    have hcastn : ((2 ^ (q - 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (q - 1) - 1 := by
      rw [Nat.cast_sub hle]
      norm_num
    exact_mod_cast (show ((q ^ 2 : ℕ) : ℤ) ∣ ((2 ^ (q - 1) - 1 : ℕ) : ℤ) by
      simpa [hcastq, hcastn] using hwie)
  have hpoweq : (2 ^ p) ^ (q - 1) = (2 ^ (q - 1)) ^ p := by
    calc
      (2 ^ p) ^ (q - 1) = 2 ^ (p * (q - 1)) := by rw [pow_mul]
      _ = 2 ^ ((q - 1) * p) := by rw [Nat.mul_comm]
      _ = (2 ^ (q - 1)) ^ p := by rw [pow_mul]
  have hwienat' : q ^ 2 ∣ (2 ^ p) ^ (q - 1) - 1 := by
    rw [hpoweq]
    simpa [one_pow] using (dvd_trans hwienat (Nat.sub_dvd_pow_sub_pow (2 ^ (q - 1)) 1 p))
  have hbig : 2 ≤ ((2 ^ p) ^ (q - 1) - 1).factorization q :=
    (hq.pow_dvd_iff_le_factorization (by
      have : 1 < (2 ^ p) ^ (q - 1) := Nat.one_lt_pow (by omega : q - 1 ≠ 0) hpowgt
      omega)).1 hwienat'
  have hlte := padicValNat.pow_sub_pow (x := 2 ^ p) (y := 1) (p := q) hqodd
    (by omega : 1 < 2 ^ p) hqdvd (by
      intro hqdvd2
      have hqle2 : q ≤ 2 := Nat.le_of_dvd (by norm_num : 0 < 2) (hq.dvd_of_dvd_pow hqdvd2)
      omega) (by omega : q - 1 ≠ 0)
  simp only [one_pow, one_mul] at hlte
  have hpm1 : padicValNat q (q - 1) = 0 := by
    rw [← Nat.factorization_def (q - 1) hq]
    rw [Nat.factorization_eq_zero_iff]
    exact Or.inr (Or.inl (by
      intro hdiv
      have hqle : q ≤ q - 1 := Nat.le_of_dvd (by omega : 0 < q - 1) hdiv
      omega))
  have hfac_eq : ((2 ^ p) ^ (q - 1) - 1).factorization q = 1 := by
    rw [Nat.factorization_def _ hq, hlte]
    have hfac1 : (2 ^ p - 1).factorization q = padicValNat q (2 ^ p - 1) :=
      Nat.factorization_def (2 ^ p - 1) hq
    rw [← hfac1, hqfac, hpm1]
  omega

end NW

namespace Main

private lemma radicalDM_mul_two_of_odd {n : ℕ} (hnodd : Odd n) :
    radicalDM (n * 2) = radicalDM n * 2 := by
  have hn0 : n ≠ 0 := by
    intro h; subst n; norm_num at hnodd
  unfold radicalDM
  rw [Nat.primeFactors_mul hn0 (by norm_num : (2 : ℕ) ≠ 0)]
  have hdisj : Disjoint n.primeFactors ({2} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right]
    intro h2
    have h2dvd : 2 ∣ n := (Nat.mem_primeFactors.mp h2).2.1
    rcases hnodd with ⟨k, hk⟩
    omega
  have hpf2 : (2 : ℕ).primeFactors = {2} := by norm_num [Nat.primeFactors]
  rw [hpf2]
  rw [Finset.prod_union hdisj]
  simp

private lemma radicalDM_mul_pow_two_le {n p : ℕ} (hnodd : Odd n) (hp : 0 < p) :
    radicalDM (n * 2 ^ p) ≤ radicalDM n * 2 := by
  have hn0 : n ≠ 0 := by
    intro h; subst n; norm_num at hnodd
  have hsub : (n * 2 ^ p).primeFactors ⊆ (n * 2).primeFactors := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq ⊢
    refine ⟨hq.1, ?_, mul_ne_zero hn0 (by norm_num : (2 : ℕ) ≠ 0)⟩
    rcases hq.1.dvd_mul.mp hq.2.1 with hqn | hq2
    · exact dvd_mul_of_dvd_left hqn 2
    · have hqeq2 : q = 2 := by
        have hqle2 : q ≤ 2 := Nat.le_of_dvd (by norm_num : 0 < 2) (hq.1.dvd_of_dvd_pow hq2)
        have hqge2 : 2 ≤ q := hq.1.two_le
        omega
      subst q
      simpa [Nat.mul_comm] using (dvd_mul_right 2 n)
  have h1 := NW.rad_le_of_subset hsub
  rw [radicalDM_mul_two_of_odd hnodd] at h1
  exact h1


private lemma coprime_two_pow_sub_one_two_pow (m : ℕ) (hm : 1 ≤ m) :
    Nat.Coprime (2 ^ m - 1) (2 ^ m) := by
  have hle : 2 ^ m - 1 ≤ 2 ^ m := Nat.sub_le _ _
  have h := Nat.gcd_sub_self_right (m := 2 ^ m - 1) (n := 2 ^ m) hle
  have hdiff : 2 ^ m - (2 ^ m - 1) = 1 := by
    have : 1 ≤ 2 ^ m := le_of_lt (Nat.one_lt_pow (by omega : m ≠ 0) (by norm_num))
    omega
  rw [hdiff] at h
  rw [Nat.coprime_iff_gcd_eq_one]
  rw [← h]
  simp

private lemma rad4_lt_of_abcfail {rad C N : ℕ} (hNpos : 0 < N) (hC4 : C ^ 4 < N)
    (hrad2 : rad ^ 2 ≤ C ^ 2 * (N - 1)) : rad ^ 4 < N ^ 3 := by
  have h1 : rad ^ 4 ≤ C ^ 4 * N ^ 2 := by
    calc
      rad ^ 4 = (rad ^ 2) ^ 2 := by ring
      _ ≤ (C ^ 2 * (N - 1)) ^ 2 := by gcongr
      _ ≤ (C ^ 2 * N) ^ 2 := by gcongr; omega
      _ = C ^ 4 * N ^ 2 := by ring
  have h2 : C ^ 4 * N ^ 2 < N ^ 3 := by
    have hm := Nat.mul_lt_mul_of_pos_right hC4 (pow_pos hNpos 2)
    simpa [pow_succ, pow_add, mul_assoc, mul_comm, mul_left_comm] using hm
  exact lt_of_le_of_lt h1 h2

private lemma rpow_four_thirds_lt {rad N : ℕ} (h : rad ^ 4 < N ^ 3) :
    (rad : ℝ) ^ ((4 : ℝ) / 3) < (N : ℝ) := by
  have hpowNat : ((rad : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) < (N : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul (by positivity : 0 ≤ (rad : ℝ))]
    norm_num
    exact_mod_cast h
  have hpow := hpowNat
  rw [← Real.rpow_natCast (N : ℝ) 3] at hpow
  rw [← Real.rpow_natCast ((rad : ℝ) ^ ((4 : ℝ) / 3)) 3] at hpow
  exact (Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 3)).mp hpow

end Main

theorem nowiec_main :
    {p : ℕ | Nat.Prime p ∧ ¬((p : ℤ) ^ 2 ∣ 2 ^ (p - 1) - 1)}.Infinite := by
  classical
  by_contra hnot
  have hfin : {p : ℕ | Nat.Prime p ∧ ¬((p : ℤ) ^ 2 ∣ 2 ^ (p - 1) - 1)}.Finite := by
    exact not_not.mp hnot
  let Bad := {p : ℕ | Nat.Prime p ∧ ¬((p : ℤ) ^ 2 ∣ 2 ^ (p - 1) - 1)}
  let Wf := hfin.toFinset
  let C : ℕ := Wf.prod id
  have hWpos : ∀ q ∈ Wf, 0 < q := by
    intro q hq
    have hqB : q ∈ Bad := by simpa [Wf, Bad] using hq
    exact hqB.1.pos
  have hCpos : 0 < C := by
    dsimp [C]
    exact Finset.prod_pos hWpos
  let eps : ℝ := (1 : ℝ) / 3
  have heps : 0 < eps := by dsimp [eps]; norm_num
  let S := {abc : ℕ × ℕ × ℕ |
      0 < abc.1 ∧ 0 < abc.2.1 ∧ 0 < abc.2.2 ∧
      ({abc.1, abc.2.1, abc.2.2} : Set ℕ).Pairwise Nat.Coprime ∧
      abc.1 + abc.2.1 = abc.2.2 ∧
      (radicalDM (abc.1 * abc.2.1 * abc.2.2) : ℝ) ^ (1 + eps) < abc.2.2}
  have hSfinite : S.Finite := ABC_Conjecture eps heps
  let T3 : Set ℕ := {n | ∃ t ∈ S, n = t.2.2}
  have hT3finite : T3.Finite := by
    have himg := hSfinite.image (fun t : ℕ × ℕ × ℕ => t.2.2)
    convert himg using 1
    ext n; simp [T3]
  obtain ⟨NP, _, hNP⟩ := hT3finite.bddAbove.exists_ge 0
  let B0 := max (16 * C ^ 4 + 1) (max (NP + 1) 3)
  obtain ⟨p, hpge, hpprime⟩ := Nat.exists_infinite_primes B0
  have hp3 : 3 ≤ p := by dsimp [B0] at hpge; omega
  have hC4lt : 16 * C ^ 4 < 2 ^ p := by
    have h1 : 16 * C ^ 4 < p := by dsimp [B0] at hpge; omega
    have h2 : p < 2 ^ p := Nat.lt_two_pow_self
    omega
  have hNPp : NP < p := by dsimp [B0] at hpge; omega
  let n : ℕ := 2 ^ p - 1
  let rad : ℕ := radicalDM n * 2
  have hnpos : 0 < n := by
    dsimp [n]
    have : 1 < 2 ^ p := Nat.one_lt_pow (by omega : p ≠ 0) (by norm_num)
    omega
  have hcop : ({(1 : ℕ), n, 2 ^ p} : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals try contradiction
    · exact Nat.coprime_one_left n
    · exact Nat.coprime_one_left (2 ^ p)
    · exact (Nat.coprime_one_left n).symm
    · exact Main.coprime_two_pow_sub_one_two_pow p (by omega)
    · exact (Nat.coprime_one_left (2 ^ p)).symm
    · exact (Main.coprime_two_pow_sub_one_two_pow p (by omega)).symm
  have hsum : 1 + n = 2 ^ p := by
    dsimp [n]
    have : 1 ≤ 2 ^ p := by omega
    omega
  have htri_not : (1, n, 2 ^ p) ∉ S := by
    intro ht
    have ht3 : 2 ^ p ∈ T3 := by refine ⟨(1, n, 2 ^ p), ht, rfl⟩
    have hle : 2 ^ p ≤ NP := hNP (2 ^ p) ht3
    have hplt : p < 2 ^ p := Nat.lt_two_pow_self
    omega
  have hrad_ge : (2 ^ p : ℝ) ≤ (rad : ℝ) ^ ((4 : ℝ) / 3) := by
    by_contra hnotge
    have hradlt : (rad : ℝ) ^ ((4 : ℝ) / 3) < (2 ^ p : ℝ) := lt_of_not_ge hnotge
    have hmem : (1, n, 2 ^ p) ∈ S := by
      refine ⟨by norm_num, hnpos, pow_pos (by norm_num : 0 < 2) p, hcop, hsum, ?_⟩
      have hhnodd : Odd n := by
        have hpow : Even (2 ^ p) := (Nat.even_pow).2 ⟨by norm_num, (by omega : p ≠ 0)⟩
        have hle1 : 1 ≤ 2 ^ p := le_of_lt (Nat.one_lt_pow (by omega : p ≠ 0) (by norm_num))
        exact Nat.Even.sub_odd hle1 hpow (by norm_num : Odd 1)
      have hradDMle : radicalDM (1 * n * 2 ^ p) ≤ radicalDM n * 2 := by
        simpa [mul_assoc] using Main.radicalDM_mul_pow_two_le hhnodd (by omega : 0 < p)
      have hlast : (radicalDM (1 * n * 2 ^ p) : ℝ) ^ (1 + eps) < (2 ^ p : ℝ) := by
        calc
          (radicalDM (1 * n * 2 ^ p) : ℝ) ^ (1 + eps) ≤ (radicalDM n * 2 : ℝ) ^ (1 + eps) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hradDMle) (by norm_num)
          _ = (rad : ℝ) ^ ((4 : ℝ) / 3) := by
            dsimp [rad, eps]
            norm_num
          _ < (2 ^ p : ℝ) := hradlt
      simpa using hlast
    exact htri_not hmem
  by_contra hsmallall
  have hexists : ∃ q ∈ n.primeFactors, q ∉ Wf ∧ n.factorization q = 1 := by
    by_contra hno
    have hsmall : ∀ q ∈ n.primeFactors, q ∈ Wf ∨ 2 ≤ n.factorization q := by
      intro q hq
      by_cases hqW : q ∈ Wf
      · exact Or.inl hqW
      · right
        have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
        have hqdvd : q ∣ n := (Nat.mem_primeFactors.mp hq).2.1
        have hpos : 0 < n.factorization q := hqprime.factorization_pos_of_dvd (by omega) hqdvd
        have hne1 : n.factorization q ≠ 1 := by
          intro heq
          apply hno
          exact ⟨q, hq, hqW, heq⟩
        omega
    have hradN2 : (radicalDM n) ^ 2 ≤ C ^ 2 * (2 ^ p - 1) :=
      NW.rad_sq_le n Wf (by omega) hWpos hsmall
    have hrad2 : rad ^ 2 ≤ (2 * C) ^ 2 * (2 ^ p - 1) := by
      dsimp [rad]
      nlinarith [hradN2]
    have hrad4 : rad ^ 4 < (2 ^ p) ^ 3 := by
      apply Main.rad4_lt_of_abcfail (by positivity)
      · have hC4lt' : (2 * C) ^ 4 < 2 ^ p := by
          have heq : (2 * C) ^ 4 = 16 * C ^ 4 := by ring
          rwa [heq]
        simpa using hC4lt' 
      · simpa [n] using hrad2
    have hradlt' : (rad : ℝ) ^ ((4 : ℝ) / 3) < (2 : ℝ) ^ p := by
      simpa using (Main.rpow_four_thirds_lt hrad4)
    linarith
  rcases hexists with ⟨q, hqfac, hqnotW, hqone⟩
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hqfac
  have hq2 : q ≠ 2 := by
    intro hqeq
    subst q
    have h2dvd : 2 ∣ n := (Nat.mem_primeFactors.mp hqfac).2.1
    have h2pow : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega : p ≠ 0)
    have hsub : 2 ∣ 2 ^ p - n := Nat.dvd_sub h2pow h2dvd
    have hdiff : 2 ^ p - n = 1 := by
      dsimp [n]
      have : 1 < 2 ^ p := Nat.one_lt_pow (by omega : p ≠ 0) (by norm_num)
      omega
    rw [hdiff] at hsub
    norm_num at hsub
  have hqne_p : q ≠ p := by
    intro hqp
    subst q
    exact NW.not_dvd_two_pow_sub_one_of_prime hpprime (by omega) (Nat.mem_primeFactors.mp hqfac).2.1
  have hqnotwie : ¬ ((q : ℤ) ^ 2 ∣ 2 ^ (q - 1) - 1) :=
    NW.nonwieferich_of_factorization_eq_one hqprime hq2 hp3 (by simpa [n] using hqone)
  have hqW : q ∈ Wf := by
    have hqBad : q ∈ Bad := ⟨hqprime, hqnotwie⟩
    simpa [Wf, Bad] using hqBad
  exact hqnotW hqW

private lemma nat_not_wieferich_of_int {p : ℕ} (hp : p.Prime)
    (h : ¬ ((p : ℤ) ^ 2 ∣ (2 : ℤ) ^ (p - 1) - 1)) :
    ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1) := by
  intro hd
  apply h
  have hcastq : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) ^ 2 := by norm_num
  have hle : 1 ≤ 2 ^ (p - 1) :=
    Nat.succ_le_of_lt (pow_pos (by norm_num : (0 : ℕ) < 2) (p - 1))
  have hcastn : ((2 ^ (p - 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (p - 1) - 1 := by
    rw [Nat.cast_sub hle]
    norm_num
  have hdZ : ((p ^ 2 : ℕ) : ℤ) ∣ ((2 ^ (p - 1) - 1 : ℕ) : ℤ) := by
    exact_mod_cast hd
  simpa [hcastq, hcastn] using hdZ

theorem solution : OpenProblems.QEDE138.Claim := by
  unfold OpenProblems.QEDE138.Claim
  exact nowiec_main.mono (by
    intro p hp
    rcases hp with ⟨hpprime, hpnat⟩
    exact ⟨hpprime, nat_not_wieferich_of_int hpprime hpnat⟩)
