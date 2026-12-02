-- Prove2me | solution 1 for BispelsEtAl2026.corollary_3_12
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T16:12:09.841689+00:00
-- url     : https://prove2.me/submissions/6a000093-553e-4197-aacd-9dd28c38b8ee

import Definitions.hex_ee.hex_d6.Def_BispelsEtAl2026_Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

open BispelsEtAl2026 Finset

namespace BE

/-- `S x t = 1 + x + ⋯ + x^{t-1}`. -/
def S (x t : ℕ) : ℕ := ∑ i ∈ range t, x ^ i

theorem S_add (x t w : ℕ) : S x (t + w) = S x t + x ^ t * S x w := by
  unfold S
  rw [sum_range_add, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_add]

theorem S_mod_base {x x0 p : ℕ} (h : x % p = x0 % p) (t : ℕ) : S x t % p = S x0 t % p := by
  unfold S
  rw [sum_nat_mod, eq_comm, sum_nat_mod, eq_comm]
  congr 1
  exact sum_congr rfl fun i _ => by rw [Nat.pow_mod, h, ← Nat.pow_mod]

theorem S_period {x w p : ℕ} (hp : p ∣ x * S x w) (t : ℕ) (ht : 1 ≤ t) :
    S x (t + w) ≡ S x t [MOD p] := by
  rw [S_add]
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have : p ∣ x ^ (u + 1) * S x w := by
    rw [pow_succ, mul_assoc]; exact Dvd.dvd.mul_left hp _
  have h0 : x ^ (u + 1) * S x w ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 this
  simpa using (Nat.ModEq.add_left (S x (u + 1)) h0)

theorem S_reduce {x w p r : ℕ} (hp : p ∣ x * S x w) (hr : 1 ≤ r) (t : ℕ) (_hw : 0 < w)
    (ht : t % w = r % w) (hrt : r ≤ t) : S x t ≡ S x r [MOD p] := by
  obtain ⟨j, hj⟩ : ∃ j, t = r + w * j := by
    refine ⟨(t - r) / w, ?_⟩
    have : w ∣ t - r := (Nat.modEq_iff_dvd' hrt).1 ht.symm
    rw [Nat.mul_div_cancel' this]; omega
  subst hj
  clear ht hrt
  induction j with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ j ih =>
    rw [show r + w * (j + 1) = (r + w * j) + w by ring]
    exact (S_period hp _ (by omega)).trans ih

theorem S_ge (x t : ℕ) (ht : 2 ≤ t) : 1 + x ≤ S x t := by
  unfold S
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
  rw [sum_range_succ', sum_range_succ']
  simp only [pow_zero, zero_add, pow_one]
  omega

theorem pow_period24 {m : ℕ} (h : 2 ^ 24 % m = 1 % m) (n : ℕ) : 2 ^ n ≡ 2 ^ (n % 24) [MOD m] := by
  have h' : (2 ^ 24) ^ (n / 24) ≡ 1 ^ (n / 24) [MOD m] := Nat.ModEq.pow _ h
  rw [one_pow] at h'
  have := h'.mul_right (2 ^ (n % 24))
  rwa [one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at this

def chkS (k0 : ℕ) (Ps : List ℕ) : Bool :=
  (List.range 24).all fun s => Ps.any fun p => (k0 * 2 ^ s + 1) % p == 0

def chkR (k0 : ℕ) (Ps : List ℕ) : Bool :=
  (List.range 24).all fun s => Ps.any fun p => (k0 * 2 ^ s) % p == 1 % p

theorem composite_of_dvd {N p : ℕ} (hp : 2 ≤ p) (hpN : p < N) (hd : p ∣ N) : IsComposite N :=
  ⟨by omega, Nat.not_prime_of_dvd_of_lt hd hp hpN⟩

/-- Data shared by the Sierpiński and Riesel arguments. -/
structure Setup (x x0 c w r : ℕ) (Ps : List ℕ) : Prop where
  hr : 2 ≤ r
  hw : 0 < w
  hP : ∀ p ∈ Ps, 2 ≤ p ∧ p + 1 < c * (1 + x) ∧ x % p = x0 % p ∧ p ∣ x0 * S x0 w ∧
    2 ^ 24 % p = 1 % p
  h2 : x % 2 = x0 % 2 ∧ 2 ∣ x0 * S x0 w
  hodd : (c * S x0 r) % 2 = 1

theorem k_mod {x x0 c w r : ℕ} {Ps : List ℕ} (hs : Setup x x0 c w r Ps) {p : ℕ}
    (hxp : x % p = x0 % p) (hpd : p ∣ x0 * S x0 w) (t : ℕ) (ht : t % w = r % w)
    (hrt : r ≤ t) : c * S x t ≡ c * S x0 r [MOD p] := by
  have h1 : S x t ≡ S x0 t [MOD p] := S_mod_base hxp t
  have h2 : S x0 t ≡ S x0 r [MOD p] := S_reduce hpd (by have := hs.hr; omega) t hs.hw ht hrt
  exact (h1.trans h2).mul_left c

theorem odd_k {x x0 c w r : ℕ} {Ps : List ℕ} (hs : Setup x x0 c w r Ps) (t : ℕ)
    (ht : t % w = r % w) (hrt : r ≤ t) : Odd (c * S x t) := by
  have h := k_mod hs hs.h2.1 hs.h2.2 t ht hrt
  unfold Nat.ModEq at h
  rw [Nat.odd_iff, h]; exact hs.hodd

theorem sier_gen {x x0 c w r : ℕ} {Ps : List ℕ} (hs : Setup x x0 c w r Ps)
    (htab : chkS (c * S x0 r) Ps = true) (t : ℕ) (ht : t % w = r % w) (hrt : r ≤ t) :
    IsSierpinski (c * S x t) := by
  refine ⟨odd_k hs t ht hrt, fun n _ => ?_⟩
  have hcheck := List.all_eq_true.1 htab (n % 24) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  simp only [List.any_eq_true, beq_iff_eq] at hcheck
  obtain ⟨p, hp, hp0⟩ := hcheck
  obtain ⟨hp2, hpc, hxp, hpd, hper⟩ := hs.hP p hp
  have hk : c * (1 + x) ≤ c * S x t := Nat.mul_le_mul_left c (S_ge x t (by have := hs.hr; omega))
  have hbig : p < c * S x t * 2 ^ n + 1 := by
    have : c * S x t ≤ c * S x t * 2 ^ n := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  refine composite_of_dvd hp2 hbig ?_
  have h1 : c * S x t * 2 ^ n + 1 ≡ c * S x0 r * 2 ^ (n % 24) + 1 [MOD p] :=
    ((k_mod hs hxp hpd t ht hrt).mul (pow_period24 hper n)).add_right 1
  exact Nat.modEq_zero_iff_dvd.1 (h1.trans (Nat.modEq_zero_iff_dvd.2 (Nat.dvd_of_mod_eq_zero hp0)))

theorem ries_gen {x x0 c w r : ℕ} {Ps : List ℕ} (hs : Setup x x0 c w r Ps)
    (htab : chkR (c * S x0 r) Ps = true) (t : ℕ) (ht : t % w = r % w) (hrt : r ≤ t) :
    IsRiesel (c * S x t) := by
  refine ⟨odd_k hs t ht hrt, fun n _ => ?_⟩
  have hcheck := List.all_eq_true.1 htab (n % 24) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  simp only [List.any_eq_true, beq_iff_eq] at hcheck
  obtain ⟨p, hp, hp0⟩ := hcheck
  obtain ⟨hp2, hpc, hxp, hpd, hper⟩ := hs.hP p hp
  have hk : c * (1 + x) ≤ c * S x t := Nat.mul_le_mul_left c (S_ge x t (by have := hs.hr; omega))
  have hge : c * S x t ≤ c * S x t * 2 ^ n := Nat.le_mul_of_pos_right _ (by positivity)
  refine composite_of_dvd hp2 (by omega) ?_
  have h1 : c * S x t * 2 ^ n ≡ c * S x0 r * 2 ^ (n % 24) [MOD p] :=
    (k_mod hs hxp hpd t ht hrt).mul (pow_period24 hper n)
  have h2 : c * S x t * 2 ^ n - 1 + 1 ≡ 0 + 1 [MOD p] := by
    rw [Nat.sub_add_cancel (by omega), zero_add]; exact h1.trans hp0
  exact Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_right_cancel' 1 h2)

/-- The repinteger in terms of `S`. -/
theorem repinteger_eq (b k t : ℕ) (hb : 2 ≤ b ^ digitLength b k) :
    repinteger b k t = k * S (b ^ digitLength b k) t := by
  unfold repinteger S
  rw [Nat.geomSum_eq hb, pow_mul]

theorem repstring_eq (b k z t : ℕ) (hb : 2 ≤ b ^ (z + digitLength b k)) :
    repstring b k z t = k * S (b ^ (z + digitLength b k)) t := by
  unfold repstring S
  rw [Nat.geomSum_eq hb, pow_mul]

theorem S_eq (x t : ℕ) (hx : 2 ≤ x) : S x t = (x ^ t - 1) / (x - 1) := Nat.geomSum_eq hx t

theorem log2_18107 : digitLength 2 18107 = 15 := by
  unfold digitLength; rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 14) (by norm_num) (by norm_num)]

theorem log2_659 : digitLength 2 659 = 10 := by
  unfold digitLength; rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 9) (by norm_num) (by norm_num)]

theorem log_small {b k : ℕ} (h : k < b) : digitLength b k = 1 := by
  unfold digitLength; rw [Nat.log_eq_zero_iff.2 (Or.inl h)]


/-! ### The covering-system method -/

/-- Fermat-type lemma: if `p` is prime, `p ∣ M` and `p - 1 ∣ M`, then `p ∣ x · S x (M s)`. -/
theorem dvd_x_S (p x M s : ℕ) (hp : p.Prime) (h1 : p ∣ M) (h2 : p - 1 ∣ M) :
    p ∣ x * S x (M * s) := by
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast [S]
  by_cases hx0 : (x : ZMod p) = 0
  · rw [hx0, zero_mul]
  by_cases hx1 : (x : ZMod p) = 1
  · rw [hx1]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, one_mul]
    have : (M : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h1
    rw [Nat.cast_mul, this, zero_mul]
  · have hsub : (x : ZMod p) - 1 ≠ 0 := sub_ne_zero.2 hx1
    have hgeom := geom_sum_mul (x : ZMod p) (M * s)
    have hpow : (x : ZMod p) ^ (M * s) = 1 := by
      obtain ⟨q, hq⟩ := h2
      rw [hq, mul_assoc, pow_mul, ZMod.pow_card_sub_one_eq_one hx0, one_pow]
    rw [hpow, sub_self] at hgeom
    have hsum : ∑ i ∈ range (M * s), (x : ZMod p) ^ i = 0 :=
      (mul_eq_zero.1 hgeom).resolve_right hsub
    rw [hsum, mul_zero]

theorem S_one_mod (p x M s : ℕ) (hp : p.Prime) (h1 : p ∣ M) (h2 : p - 1 ∣ M) :
    S x (1 + M * s) ≡ 1 [MOD p] := by
  rw [S_add, show S x 1 = 1 by simp [S], pow_one]
  have := Nat.modEq_zero_iff_dvd.2 (dvd_x_S p x M s hp h1 h2)
  simpa using this.add_left 1

/-- The product of the moduli is a multiple of each modulus. -/
theorem mod_dvd_prod (C : List (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ) (hc : c ∈ C) :
    c.2.1 ∣ (C.map fun c => c.2.1).prod :=
  List.dvd_prod (List.mem_map.2 ⟨c, hc, rfl⟩)

/-- From the covering: every `n` lies in a class `r (mod m)` of the system. -/
theorem cover_nat (C : List (ℕ × ℕ × ℕ)) (hcov : IsCoveringSystem (C.map fun c => (c.1, c.2.1)))
    (n : ℕ) : ∃ c ∈ C, n ≡ c.1 [MOD c.2.1] := by
  obtain ⟨c', hc', hmod⟩ := hcov n
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
  exact ⟨c, hc, Int.natCast_modEq_iff.1 hmod⟩

/-- `2^n ≡ 2^r (mod p)` when `n ≡ r (mod m)` and `p ∣ 2^m − 1`. -/
theorem two_pow_mod {p m n r : ℕ} (_hm : 0 < m) (hpm : p ∣ 2 ^ m - 1) (hnr : n ≡ r [MOD m]) :
    2 ^ n ≡ 2 ^ r [MOD p] := by
  have h1 : 2 ^ m ≡ 1 [MOD p] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).2 hpm).symm
  have hn : 2 ^ n = 2 ^ (n % m) * (2 ^ m) ^ (n / m) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have hr : 2 ^ r = 2 ^ (r % m) * (2 ^ m) ^ (r / m) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have hnr' : n % m = r % m := hnr
  rw [hn, hr, hnr']
  exact ((Nat.ModEq.refl _).mul ((h1.pow _).trans (by rw [one_pow]))).trans
    ((Nat.ModEq.refl _).mul ((h1.pow _).trans (by rw [one_pow]))).symm

end BE

open BE

namespace BE

/-- If `p` is prime, `p - 1 ∣ w` and `x ≢ 1 (mod p)`, then `p ∣ x · S x w`. -/
theorem dvd_x_S_ne_one (p x w : ℕ) (hp : p.Prime) (h2 : p - 1 ∣ w) (hx : x % p ≠ 1) :
    p ∣ x * S x w := by
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast [S]
  by_cases hx0 : (x : ZMod p) = 0
  · rw [hx0, zero_mul]
  have hx1 : (x : ZMod p) ≠ 1 := by
    intro h
    apply hx
    have h' : ((x : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by rw [h, Nat.cast_one]
    rw [ZMod.natCast_eq_natCast_iff'] at h'
    rw [h', Nat.mod_eq_of_lt hp.one_lt]
  have hsub : (x : ZMod p) - 1 ≠ 0 := sub_ne_zero.2 hx1
  have hgeom := geom_sum_mul (x : ZMod p) w
  have hpow : (x : ZMod p) ^ w = 1 := by
    obtain ⟨q, hq⟩ := h2
    rw [hq, pow_mul, ZMod.pow_card_sub_one_eq_one hx0, one_pow]
  rw [hpow, sub_self] at hgeom
  have hsum : ∑ i ∈ range w, (x : ZMod p) ^ i = 0 := (mul_eq_zero.1 hgeom).resolve_right hsub
  rw [hsum, mul_zero]

theorem S_ge_t {x : ℕ} (hx : 1 ≤ x) (t : ℕ) : t ≤ S x t := by
  unfold S
  calc t = ∑ _i ∈ range t, 1 := by simp
    _ ≤ ∑ i ∈ range t, x ^ i := sum_le_sum fun i _ => Nat.one_le_pow i x hx

theorem S_strictMono {x : ℕ} (hx : 1 ≤ x) : StrictMono (S x) := by
  apply strictMono_nat_of_lt_succ
  intro t
  unfold S
  rw [sum_range_succ]
  have := Nat.one_le_pow t x hx
  omega

theorem S_one (t : ℕ) : S 1 t = t := by simp [S]

theorem pow_period64 {m : ℕ} (h : 2 ^ 64 % m = 1 % m) (n : ℕ) : 2 ^ n ≡ 2 ^ (n % 64) [MOD m] := by
  have h' : (2 ^ 64) ^ (n / 64) ≡ 1 ^ (n / 64) [MOD m] := Nat.ModEq.pow _ h
  rw [one_pow] at h'
  have := h'.mul_right (2 ^ (n % 64))
  rwa [one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at this

/-- `W = 2 · 4 · ∏ p (p - 1)` over `p ∈ {3, 17, 257, 65537, 6700417}`. -/
def W : ℕ := 165635459519868017414167024631808

theorem W_eq : W = 2 * 4 * (3 * 2) * (17 * 16) * (257 * 256) * (65537 * 65536) *
    (6700417 * 6700416) := by norm_num [W]

/-- The covering of Corollary 3.12: pairs `(p, k mod p)`; `n ≡ 2^{j-1} (mod 2^j)` uses
`F_{j-1}`'s prime with `k ≡ 1`, and `n ≡ 0 (mod 64)` uses `641` with `k ≡ -1`. -/
def tab312 : List (ℕ × ℕ) :=
  [(3, 1), (5, 1), (17, 1), (257, 1), (65537, 1), (6700417, 1), (641, 640)]

theorem tab312_cover : ∀ r < 64, ∃ e ∈ tab312, (e.2 * 2 ^ r + 1) % e.1 = 0 := by decide

theorem tab312_prop : ∀ e ∈ tab312, 2 ≤ e.1 ∧ e.1 ≤ 6700417 ∧ 2 ^ 64 % e.1 = 1 % e.1 := by decide

/-- Every prime of the covering except `641` (and also `2`) divides `b · S b W`. -/
theorem dvd_bSW (b : ℕ) (h5 : b % 5 ≠ 1) :
    ∀ p ∈ ([2, 3, 5, 17, 257, 65537, 6700417] : List ℕ), p ∣ b * S b W := by
  have hgen : ∀ p, p.Prime → p ∣ W → p - 1 ∣ W → p ∣ b * S b W := by
    intro p hp h1 h2
    simpa using dvd_x_S p b W 1 hp h1 h2
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hgen 2 Nat.prime_two (by rw [W_eq]; norm_num) (by norm_num)
  · exact hgen 3 (by norm_num) (by rw [W_eq]; norm_num) (by rw [W_eq]; norm_num)
  · exact dvd_x_S_ne_one 5 b W (by norm_num) (by rw [W_eq]; norm_num) h5
  · exact hgen 17 (by norm_num) (by rw [W_eq]; norm_num) (by rw [W_eq]; norm_num)
  · exact hgen 257 (by norm_num) (by rw [W_eq]; norm_num) (by rw [W_eq]; norm_num)
  · exact hgen 65537 (by norm_num) (by rw [W_eq]; norm_num) (by rw [W_eq]; norm_num)
  · exact hgen 6700417 (by norm_num) (by rw [W_eq]; norm_num) (by rw [W_eq]; norm_num)

/-- Core: if `t ≡ 1 (mod W)`, `t > W` and `S b t ≡ -1 (mod 641)`, the repunit is Sierpiński. -/
theorem sier_from (b t : ℕ) (hb : 2 < b) (h5 : b % 5 ≠ 1) (htW : t % W = 1) (ht : W < t)
    (hq : S b t % 641 = 640) : IsSierpinski (S b t) := by
  have hWpos : 0 < W := by norm_num [W]
  have hred : ∀ p ∈ ([2, 3, 5, 17, 257, 65537, 6700417] : List ℕ), S b t % p = 1 % p := by
    intro p hp
    have h := S_reduce (dvd_bSW b h5 p hp) (r := 1) le_rfl t hWpos
      (by rw [htW, Nat.mod_eq_of_lt (by norm_num [W])]) (by omega)
    have h1 : S b 1 = 1 := by simp [S]
    rw [h1] at h
    exact h
  have hk : ∀ e ∈ tab312, S b t % e.1 = e.2 % e.1 := by
    intro e he
    simp only [tab312, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hred 3 (by simp)
    · exact hred 5 (by simp)
    · exact hred 17 (by simp)
    · exact hred 257 (by simp)
    · exact hred 65537 (by simp)
    · exact hred 6700417 (by simp)
    · exact hq
  refine ⟨?_, fun n _ => ?_⟩
  · rw [Nat.odd_iff]; exact hred 2 (by simp)
  obtain ⟨e, he, he0⟩ := tab312_cover (n % 64) (Nat.mod_lt _ (by norm_num))
  obtain ⟨he2, heb, hper⟩ := tab312_prop e he
  have hcong : S b t * 2 ^ n + 1 ≡ e.2 * 2 ^ (n % 64) + 1 [MOD e.1] :=
    ((show S b t ≡ e.2 [MOD e.1] from hk e he).mul (pow_period64 hper n)).add_right 1
  have hdvd : e.1 ∣ S b t * 2 ^ n + 1 :=
    Nat.modEq_zero_iff_dvd.1 (hcong.trans (Nat.modEq_zero_iff_dvd.2 (Nat.dvd_of_mod_eq_zero he0)))
  have hSt := S_ge_t (x := b) (by omega) t
  have hW : 6700417 < W := by norm_num [W]
  have : S b t ≤ S b t * 2 ^ n := Nat.le_mul_of_pos_right _ (by positivity)
  exact composite_of_dvd he2 (by omega) hdvd

/-- The common modulus of the arithmetic progressions of exponents. -/
def P : ℕ := 67950290913430655463987880184952913920

theorem P_eq : P = W * 640 * 641 := by norm_num [P, W]

theorem PW (s : ℕ) : P * s = W * (640 * 641 * s) := by rw [P_eq]; ring
theorem P640 (s : ℕ) : P * s = 640 * (W * 641 * s) := by rw [P_eq]; ring
theorem P641 (s : ℕ) : P * s = 641 * (W * 640 * s) := by rw [P_eq]; ring

theorem infinite_of_progression (b t0 : ℕ) (hb : 2 < b)
    (hall : ∀ s, IsSierpinski (S b (t0 + P * s))) :
    {N : ℕ | ∃ t : ℕ, 0 < t ∧ N = repinteger b 1 t ∧ IsSierpinski N}.Infinite := by
  have hrep : ∀ t, repinteger b 1 t = S b t := by
    intro t
    have h := log_small (show 1 < b by omega)
    rw [repinteger_eq _ _ _ (by rw [h, pow_one]; omega), h, pow_one, one_mul]
  have hP : 0 < P := by norm_num [P]
  have hmono : StrictMono fun s => S b (t0 + P * s) := by
    intro s₁ s₂ h
    have : t0 + P * s₁ < t0 + P * s₂ := by
      have := Nat.mul_lt_mul_of_pos_left h hP; omega
    exact S_strictMono (x := b) (by omega) this
  refine Set.infinite_of_injective_forall_mem hmono.injective fun s => ?_
  refine ⟨t0 + P * s, ?_, (hrep _).symm, hall s⟩
  have := hall s
  by_contra h0
  have h0' : t0 + P * s = 0 := by omega
  rw [h0'] at this
  exact absurd this.1 (by simp [S])

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000 in
theorem case_b0 (b b0 c t0 : ℕ) (hb : 2 < b) (h5 : b % 5 ≠ 1) (hbb : b % 641 = b0 % 641)
    (hc : 1 ≤ c) (hdiv : 641 ∣ b0 * S b0 640) (hSc : S b0 c % 641 = 640)
    (ht0W : t0 % W = 1) (ht0 : W < t0) (hct0 : c ≤ t0) (ht0c : t0 % 640 = c % 640) :
    ∀ s, IsSierpinski (S b (t0 + P * s)) := by
  intro s
  refine sier_from b _ hb h5 ?_ ?_ ?_
  · rw [PW, Nat.add_mul_mod_self_left, ht0W]
  · exact Nat.lt_of_lt_of_le ht0 (Nat.le_add_right _ _)
  · rw [S_mod_base hbb]
    have h := S_reduce hdiv hc (t0 + P * s) (by norm_num)
      (by rw [P640, Nat.add_mul_mod_self_left, ht0c]) (Nat.le_trans hct0 (Nat.le_add_right _ _))
    unfold Nat.ModEq at h
    rw [h, hSc]

end BE

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000 in
theorem solution (b : ℕ) (hb : 2 < b)
    (h641 : b % 641 = 1 ∨ b % 641 = 147 ∨ b % 641 = 265 ∨ b % 641 = 378) (h5 : b % 5 ≠ 1) :
    {N : ℕ | ∃ t : ℕ, 0 < t ∧ N = repinteger b 1 t ∧ IsSierpinski N}.Infinite := by
  rcases h641 with h | h | h | h
  · refine infinite_of_progression b 54825337101076313764089285153128449 hb fun s => ?_
    refine sier_from b _ hb h5 ?_ ?_ ?_
    · rw [PW, Nat.add_mul_mod_self_left]; norm_num [W]
    · exact Nat.lt_of_lt_of_le (by norm_num [W]) (Nat.le_add_right _ _)
    · rw [S_mod_base (x0 := 1) (by rw [h]), S_one, P641, Nat.add_mul_mod_self_left]
  · exact infinite_of_progression b _ hb (case_b0 b 147 385 496906378559604052242501073895425
      hb h5 (by rw [h]) (by norm_num) (by rw [S_eq _ _ (by norm_num)]; decide)
      (by rw [S_eq _ _ (by norm_num)]; decide) (by norm_num [W]) (by norm_num [W])
      (by norm_num) (by norm_num))
  · exact infinite_of_progression b _ hb (case_b0 b 265 513 662541838079472069656668098527233
      hb h5 (by rw [h]) (by norm_num) (by rw [S_eq _ _ (by norm_num)]; decide)
      (by rw [S_eq _ _ (by norm_num)]; decide) (by norm_num [W]) (by norm_num [W])
      (by norm_num) (by norm_num))
  · exact infinite_of_progression b _ hb (case_b0 b 378 257 331270919039736034828334049263617
      hb h5 (by rw [h]) (by norm_num) (by rw [S_eq _ _ (by norm_num)]; decide)
      (by rw [S_eq _ _ (by norm_num)]; decide) (by norm_num [W]) (by norm_num [W])
      (by norm_num) (by norm_num))
