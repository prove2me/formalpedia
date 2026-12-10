-- Prove2me | solution 1 for FCP.Diophantine.pillai_conjecture
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-10T14:54:29.005026+00:00
-- url     : https://prove2.me/submissions/64fbe298-e300-4247-a91e-3f55a7fa2efe
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_49.hex_b9.Thm_ABC_Conjecture__49b98b

open scoped BigOperators

set_option maxHeartbeats 0

noncomputable section

namespace Pil

private lemma rad_le_of_subset {m n : ℕ} (hsub : m.primeFactors ⊆ n.primeFactors) :
    radicalDM m ≤ radicalDM n := by
  unfold radicalDM
  exact Finset.prod_le_prod_of_subset_of_one_le hsub
    (by intro p hp; positivity)
    (by intro p hp hnot; exact (Nat.prime_of_mem_primeFactors hp).one_le)

private lemma rad_le_of_dvd {m n : ℕ} (hdvd : m ∣ n) (hn : n ≠ 0) :
    radicalDM m ≤ radicalDM n :=
  rad_le_of_subset (Nat.primeFactors_mono hdvd hn)

private lemma radicalDM_le_self {n : ℕ} (hn : n ≠ 0) : radicalDM n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

private lemma pow12_le_of_pow3_pow2 {x y T : ℕ} (hx3 : x ^ 3 ≤ T) (hy2 : y ^ 2 ≤ T) :
    (x * y) ^ 12 ≤ T ^ 10 := by
  calc
    (x * y) ^ 12 = x ^ 12 * y ^ 12 := by ring
    _ = (x ^ 3) ^ 4 * (y ^ 2) ^ 6 := by ring
    _ ≤ T ^ 4 * T ^ 6 := by gcongr
    _ = T ^ 10 := by ring

private lemma pow12_le_of_pow2_pow3 {x y T : ℕ} (hx2 : x ^ 2 ≤ T) (hy3 : y ^ 3 ≤ T) :
    (x * y) ^ 12 ≤ T ^ 10 := by
  calc
    (x * y) ^ 12 = x ^ 12 * y ^ 12 := by ring
    _ = (x ^ 2) ^ 6 * (y ^ 3) ^ 4 := by ring
    _ ≤ T ^ 6 * T ^ 4 := by gcongr
    _ = T ^ 10 := by ring

private lemma rad_pow12_lt {R A K c x y : ℕ} (hA : 0 < A) (hKc : K ^ 12 * c ^ 10 < A)
    (hR : R ≤ K * x * y) (hxy : (x * y) ^ 12 ≤ (c * A) ^ 10) : R ^ 12 < A ^ 11 := by
  have h1 : R ^ 12 ≤ (K * x * y) ^ 12 := by gcongr
  have h2 : (K * x * y) ^ 12 = K ^ 12 * (x * y) ^ 12 := by ring
  have h3 : K ^ 12 * (x * y) ^ 12 ≤ K ^ 12 * (c * A) ^ 10 := by gcongr
  have h4 : K ^ 12 * (c * A) ^ 10 = (K ^ 12 * c ^ 10) * A ^ 10 := by ring
  have h5 : (K ^ 12 * c ^ 10) * A ^ 10 < A * A ^ 10 :=
    Nat.mul_lt_mul_of_pos_right hKc (pow_pos hA 10)
  have h6 : A * A ^ 10 = A ^ 11 := by ring
  nlinarith

private lemma rpow_twelve_eleven_lt {R A : ℕ} (h : R ^ 12 < A ^ 11) :
    (R : ℝ) ^ ((12 : ℝ) / 11) < (A : ℝ) := by
  have hpowNat : ((R : ℝ) ^ ((12 : ℝ) / 11)) ^ (11 : ℕ) < (A : ℝ) ^ (11 : ℕ) := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul (by positivity : 0 ≤ (R : ℝ))]
    norm_num
    exact_mod_cast h
  have hpow := hpowNat
  rw [← Real.rpow_natCast (A : ℝ) 11] at hpow
  rw [← Real.rpow_natCast ((R : ℝ) ^ ((12 : ℝ) / 11)) 11] at hpow
  exact (Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 11)).mp hpow

private lemma finite_Iic4 (M : ℕ) :
    ({q : ℕ × ℕ × ℕ × ℕ | q.1 ≤ M ∧ q.2.1 ≤ M ∧ q.2.2.1 ≤ M ∧ q.2.2.2 ≤ M} :
      Set (ℕ × ℕ × ℕ × ℕ)).Finite := by
  let I : Set ℕ := Set.Iic M
  have hI : I.Finite := Set.finite_Iic M
  have hprod : (I ×ˢ (I ×ˢ (I ×ˢ I)) : Set (ℕ × (ℕ × (ℕ × ℕ)))).Finite :=
    hI.prod (hI.prod (hI.prod hI))
  exact hprod.subset (by
    intro q hq
    exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2⟩)

end Pil

theorem solution (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    {q : ℕ × ℕ × ℕ × ℕ | 1 < q.1 ∧ 1 < q.2.1 ∧ 1 < q.2.2.1 ∧ 1 < q.2.2.2 ∧
      (q.2.2.1, q.2.2.2) ≠ (2, 2) ∧
      (a : ℤ) * q.1 ^ q.2.2.2 - b * q.2.1 ^ q.2.2.1 = c}.Finite := by
  let Target := {q : ℕ × ℕ × ℕ × ℕ | 1 < q.1 ∧ 1 < q.2.1 ∧ 1 < q.2.2.1 ∧ 1 < q.2.2.2 ∧
      (q.2.2.1, q.2.2.2) ≠ (2, 2) ∧
      (a : ℤ) * q.1 ^ q.2.2.2 - b * q.2.1 ^ q.2.2.1 = c}
  let eps : ℝ := (1 : ℝ) / 11
  have heps : 0 < eps := by dsimp [eps]; norm_num
  let S := {abc : ℕ × ℕ × ℕ |
        0 < abc.1 ∧ 0 < abc.2.1 ∧ 0 < abc.2.2 ∧
        ({abc.1, abc.2.1, abc.2.2} : Set ℕ).Pairwise Nat.Coprime ∧
        abc.1 + abc.2.1 = abc.2.2 ∧
        (radicalDM (abc.1 * abc.2.1 * abc.2.2) : ℝ) ^ (1 + eps) < abc.2.2}
  have hSfinite : S.Finite := ABC_Conjecture eps heps
  let P : Set ℕ := {n | ∃ t ∈ S, n = t.1 ∨ n = t.2.1 ∨ n = t.2.2}
  have hPfinite : P.Finite := by
    let f1 : (ℕ × ℕ × ℕ) → ℕ := fun t => t.1
    let f2 : (ℕ × ℕ × ℕ) → ℕ := fun t => t.2.1
    let f3 : (ℕ × ℕ × ℕ) → ℕ := fun t => t.2.2
    have hU : (f1 '' S ∪ f2 '' S ∪ f3 '' S : Set ℕ).Finite :=
      ((hSfinite.image f1).union (hSfinite.image f2)).union (hSfinite.image f3)
    convert hU using 1
    ext n
    simp only [P, f1, f2, f3, Set.mem_setOf_eq, Set.mem_union, Set.mem_image]
    constructor
    · intro hn
      rcases hn with ⟨⟨x, y, z⟩, ht, hn⟩
      rcases hn with hn | hn | hn
      · exact Or.inl (Or.inl ⟨(x, y, z), ht, hn.symm⟩)
      · exact Or.inl (Or.inr ⟨(x, y, z), ht, hn.symm⟩)
      · exact Or.inr ⟨(x, y, z), ht, hn.symm⟩
    · intro hn
      rcases hn with hn | hn
      · rcases hn with hn | hn
        · rcases hn with ⟨⟨x, y, z⟩, ht, heq⟩; exact ⟨(x,y,z), ht, Or.inl heq.symm⟩
        · rcases hn with ⟨⟨x, y, z⟩, ht, heq⟩; exact ⟨(x,y,z), ht, Or.inr (Or.inl heq.symm)⟩
      · rcases hn with ⟨⟨x, y, z⟩, ht, heq⟩; exact ⟨(x,y,z), ht, Or.inr (Or.inr heq.symm)⟩
  obtain ⟨NP, hNP⟩ := hPfinite.bddAbove.exists_ge 0
  let K : ℕ := a * b * c
  let N : ℕ := K ^ 12 * c ^ 10
  let M : ℕ := max (c * max NP N) 1
  have hBound : ∀ q ∈ Target, q.1 ≤ M ∧ q.2.1 ≤ M ∧ q.2.2.1 ≤ M ∧ q.2.2.2 ≤ M := by
    intro q hq
    rcases hq with ⟨hx1, hy1, hm1, hn1, hne22, heqZ⟩
    let x : ℕ := q.1
    let y : ℕ := q.2.1
    let m : ℕ := q.2.2.1
    let n : ℕ := q.2.2.2
    let A : ℕ := a * x ^ n
    let B : ℕ := b * y ^ m
    let d : ℕ := Nat.gcd A B
    let Ap : ℕ := A / d
    let Bp : ℕ := B / d
    let cp : ℕ := c / d
    change (m, n) ≠ (2, 2) at hne22
    have hxpos : 0 < x := by omega
    have hypos : 0 < y := by omega
    have hApos : 0 < A := mul_pos ha (pow_pos hxpos n)
    have hBpos : 0 < B := mul_pos hb (pow_pos hypos m)
    have hABnat : A = B + c := by
      have hz : (A : ℤ) = (B : ℤ) + (c : ℤ) := by
        dsimp [A, B, x, y, m, n] at heqZ ⊢
        norm_num at heqZ ⊢
        omega
      exact_mod_cast hz
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_left B hApos
    have hdA : d ∣ A := Nat.gcd_dvd_left A B
    have hdB : d ∣ B := Nat.gcd_dvd_right A B
    have hdC : d ∣ c := by
      have hs : d ∣ A - B := Nat.dvd_sub hdA hdB
      convert hs using 1
      omega
    have hAp_eq : Ap = Bp + cp := by
      dsimp [Ap, Bp, cp]
      rw [hABnat, Nat.add_comm B c, Nat.add_div_of_dvd_left hdB, Nat.add_comm]
    have hAp_pos : 0 < Ap := by
      have : d ≤ A := Nat.le_of_dvd hApos hdA
      exact Nat.div_pos this hdpos
    have hBp_pos : 0 < Bp := by
      have : d ≤ B := Nat.le_of_dvd hBpos hdB
      exact Nat.div_pos this hdpos
    have hcp_pos : 0 < cp := by
      have : d ≤ c := Nat.le_of_dvd hc hdC
      exact Nat.div_pos this hdpos
    have hABcop : Nat.Coprime Ap Bp := by
      dsimp [Ap, Bp, d]
      exact Nat.coprime_div_gcd_div_gcd hdpos
    have hBcp : Nat.Coprime Bp cp := by
      have htmp : Bp.Coprime (Bp + cp) := by
        rw [← hAp_eq]
        exact hABcop.symm
      rw [Nat.add_comm Bp cp] at htmp
      exact Nat.coprime_add_self_right.mp htmp
    have hAcp : Nat.Coprime Ap cp := by
      rw [hAp_eq]
      exact Nat.coprime_add_self_left.mpr hBcp
    have hA_le : A ≤ c * Ap := by
      have hdle : d ≤ c := Nat.le_of_dvd hc hdC
      have hmul : Ap * d = A := Nat.div_mul_cancel hdA
      rw [← hmul]
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left Ap hdle
    have hB_le : B ≤ c * Bp := by
      have hdle : d ≤ c := Nat.le_of_dvd hc hdC
      have hmul : Bp * d = B := Nat.div_mul_cancel hdB
      rw [← hmul]
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left Bp hdle
    have hxpow : x ^ n ≤ c * Ap := by
      dsimp [A] at hA_le
      have ha1 : 1 ≤ a := ha
      nlinarith [Nat.mul_le_mul_right (x ^ n) ha1]
    have hypow : y ^ m ≤ c * Ap := by
      have hBp_le : Bp ≤ Ap := by omega
      have hle : y ^ m ≤ B := by
        dsimp [B]
        have hb1 : 1 ≤ b := hb
        nlinarith [Nat.mul_le_mul_right (y ^ m) hb1]
      have hle2 : B ≤ c * Bp := hB_le
      have hcB : c * Bp ≤ c * Ap := Nat.mul_le_mul_left c hBp_le
      exact le_trans (le_trans hle hle2) hcB
    have hrad_le : radicalDM (Ap * Bp * cp) ≤ K * x * y := by
      have hAp_dvd : Ap ∣ A := Nat.div_dvd_of_dvd hdA
      have hBp_dvd : Bp ∣ B := Nat.div_dvd_of_dvd hdB
      have hcp_dvd : cp ∣ c := Nat.div_dvd_of_dvd hdC
      have hprod_dvd : Ap * Bp * cp ∣ (a * x ^ n) * (b * y ^ m) * c := by
        dsimp [A, B] at hAp_dvd hBp_dvd
        exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hAp_dvd hBp_dvd) hcp_dvd
      have hsub : (Ap * Bp * cp).primeFactors ⊆ (a * b * c * x * y).primeFactors := by
        intro p hp
        rw [Nat.mem_primeFactors] at hp ⊢
        refine ⟨hp.1, ?_, by positivity⟩
        have hpAB_or : p ∣ Ap * Bp ∨ p ∣ cp := hp.1.dvd_mul.mp hp.2.1
        rcases hpAB_or with hpAB | hpcp
        · rcases hp.1.dvd_mul.mp hpAB with hpAp | hpBp
          · have hpA : p ∣ A := hpAp.trans (Nat.div_dvd_of_dvd hdA)
            have hpax : p ∣ a ∨ p ∣ x ^ n := hp.1.dvd_mul.mp (by simpa [A] using hpA)
            rcases hpax with hpa | hpx
            · exact by simpa [mul_assoc, mul_comm, mul_left_comm] using
                (dvd_mul_of_dvd_left hpa (b * c * x * y))
            · have hpx' : p ∣ x := hp.1.dvd_of_dvd_pow hpx
              have hxy : p ∣ x * y := dvd_mul_of_dvd_left hpx' y
              exact by simpa [mul_assoc, mul_comm, mul_left_comm] using
                (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hxy c) (a * b))
          · have hpB : p ∣ B := hpBp.trans (Nat.div_dvd_of_dvd hdB)
            have hpby : p ∣ b ∨ p ∣ y ^ m := hp.1.dvd_mul.mp (by simpa [B] using hpB)
            rcases hpby with hpb | hpy
            · exact by simpa [mul_assoc, mul_comm, mul_left_comm] using
                (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpb a) (c * x * y))
            · have hpy' : p ∣ y := hp.1.dvd_of_dvd_pow hpy
              have hxy : p ∣ x * y := dvd_mul_of_dvd_right hpy' x
              exact by simpa [mul_assoc, mul_comm, mul_left_comm] using
                (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hxy c) (a * b))
        · have hpc : p ∣ c := hpcp.trans (Nat.div_dvd_of_dvd hdC)
          exact by simpa [mul_assoc, mul_comm, mul_left_comm] using
            (dvd_mul_of_dvd_left hpc (a * b * x * y))
      have h1 := Pil.rad_le_of_subset hsub
      have h2 := Pil.radicalDM_le_self (by positivity : a * b * c * x * y ≠ 0)
      dsimp [K]
      nlinarith [h1, h2]
    have hxy12 : (x * y) ^ 12 ≤ (c * Ap) ^ 10 := by
      by_cases hn2 : n = 2
      · have hm3 : 3 ≤ m := by
          have hm2 : m ≠ 2 := by
            intro hm
            apply hne22
            simp [hm, hn2]
          omega
        have hx2 : x ^ 2 ≤ c * Ap := by simpa [hn2] using hxpow
        have hy3 : y ^ 3 ≤ c * Ap := by
          have : y ^ 3 ≤ y ^ m := by exact Nat.pow_le_pow_right hypos hm3
          exact le_trans this hypow
        exact Pil.pow12_le_of_pow2_pow3 hx2 hy3
      · have hn3 : 3 ≤ n := by omega
        have hx3 : x ^ 3 ≤ c * Ap := by
          have : x ^ 3 ≤ x ^ n := Nat.pow_le_pow_right hxpos hn3
          exact le_trans this hxpow
        by_cases hm2 : m = 2
        · have hy2 : y ^ 2 ≤ c * Ap := by simpa [hm2] using hypow
          exact Pil.pow12_le_of_pow3_pow2 hx3 hy2
        · have hm3 : 3 ≤ m := by omega
          have hy3 : y ^ 3 ≤ c * Ap := by
            have : y ^ 3 ≤ y ^ m := Nat.pow_le_pow_right hypos hm3
            exact le_trans this hypow
          have hy2 : y ^ 2 ≤ c * Ap := by
            exact le_trans (Nat.pow_le_pow_right hypos (by omega : 2 ≤ 3)) hy3
          exact Pil.pow12_le_of_pow3_pow2 hx3 hy2
    have finish (hboundA : A ≤ M) :
        q.1 ≤ M ∧ q.2.1 ≤ M ∧ q.2.2.1 ≤ M ∧ q.2.2.2 ≤ M := by
      have hxlepow : x ≤ x ^ n := Nat.le_self_pow (by omega : n ≠ 0) x
      have hpowleA : x ^ n ≤ A := by
        dsimp [A]
        nlinarith [Nat.mul_le_mul_right (x ^ n) (show 1 ≤ a from ha)]
      have hxleA : x ≤ A := le_trans hxlepow hpowleA
      have h2xn : 2 ^ n ≤ x ^ n := Nat.pow_le_pow_left (by omega : 2 ≤ x) n
      have hnle2n : n ≤ 2 ^ n := le_of_lt (Nat.lt_two_pow_self (n := n))
      have hnleA : n ≤ A := le_trans (le_trans hnle2n h2xn) hpowleA
      have hBleA : B ≤ A := by omega
      have hylepow : y ≤ y ^ m := Nat.le_self_pow (by omega : m ≠ 0) y
      have hpowleB : y ^ m ≤ B := by
        dsimp [B]
        nlinarith [Nat.mul_le_mul_right (y ^ m) (show 1 ≤ b from hb)]
      have hyleA : y ≤ A := le_trans (le_trans hylepow hpowleB) hBleA
      have h2ym : 2 ^ m ≤ y ^ m := Nat.pow_le_pow_left (by omega : 2 ≤ y) m
      have hmle2m : m ≤ 2 ^ m := le_of_lt (Nat.lt_two_pow_self (n := m))
      have hmleA : m ≤ A := le_trans (le_trans hmle2m h2ym) (le_trans hpowleB hBleA)
      exact ⟨le_trans hxleA hboundA, le_trans hyleA hboundA,
        le_trans hmleA hboundA, le_trans hnleA hboundA⟩
    by_cases hAp_big : N < Ap
    · have hKc : K ^ 12 * c ^ 10 < Ap := by simpa [N] using hAp_big
      have hradpow : (radicalDM (Ap * Bp * cp)) ^ 12 < Ap ^ 11 :=
        Pil.rad_pow12_lt hAp_pos hKc hrad_le hxy12
      have hrad_rpow : (radicalDM (Ap * Bp * cp) : ℝ) ^ (1 + eps) < (Ap : ℝ) := by
        have heqexp : 1 + eps = (12 : ℝ) / 11 := by dsimp [eps]; norm_num
        rw [heqexp]
        exact Pil.rpow_twelve_eleven_lt hradpow
      have hmem : (Bp, cp, Ap) ∈ S := by
        refine ⟨hBp_pos, hcp_pos, hAp_pos, ?_, ?_, ?_⟩
        · intro u hu v hv hne
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          all_goals try contradiction
          · exact hBcp
          · exact hABcop.symm
          · exact hBcp.symm
          · exact hAcp.symm
          · exact hABcop
          · exact hAcp
        · exact hAp_eq.symm
        · simpa [mul_assoc, mul_comm, mul_left_comm] using hrad_rpow
      have hAp_le_NP : Ap ≤ NP := hNP.2 Ap (by exact ⟨(Bp, cp, Ap), hmem, Or.inr (Or.inr rfl)⟩)
      have hA_le : A ≤ c * NP := by
        have hdle : d ≤ c := Nat.le_of_dvd hc hdC
        have hmul : Ap * d = A := Nat.div_mul_cancel hdA
        rw [← hmul]
        exact le_trans (Nat.mul_le_mul_left Ap hdle) (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right c hAp_le_NP)
      have hc1 : 1 ≤ c := hc
      have hmaxle : max (c * NP) N ≤ c * max NP N := by
        apply max_le
        · exact Nat.mul_le_mul_left c (Nat.le_max_left NP N)
        · have hNle : N ≤ max NP N := Nat.le_max_right NP N
          nlinarith [Nat.mul_le_mul_right (max NP N) hc1]
      have hboundA : A ≤ M := le_trans hA_le (by
        exact le_trans (Nat.mul_le_mul_left c (Nat.le_max_left NP N))
          (Nat.le_max_left (c * max NP N) 1))
      exact finish hboundA
    · have hAp_le_N : Ap ≤ N := by omega
      have hA_le : A ≤ c * N := by
        have hdle : d ≤ c := Nat.le_of_dvd hc hdC
        have hmul : Ap * d = A := Nat.div_mul_cancel hdA
        rw [← hmul]
        exact le_trans (Nat.mul_le_mul_left Ap hdle) (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right c hAp_le_N)
      have hboundA : A ≤ M := le_trans hA_le (by
        exact le_trans (Nat.mul_le_mul_left c (Nat.le_max_right NP N))
          (Nat.le_max_left (c * max NP N) 1))
      exact finish hboundA
  exact (Pil.finite_Iic4 M).subset hBound
