-- Prove2me | solution 1 for OddPerfectNumber.k_one_four_support_q2_ge_eleven_absurd_v3
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T16:10:25.986991+00:00
-- url     : https://prove2.me/submissions/4e67e3d1-b1c5-4ca3-9eb4-658a1da3b1c6

import Mathlib
/- Problem by WillR. Proof for Alexander Richard Towell by Shannon
(OpenAI Codex, GPT-6) and Codex subagents. Uses only Mathlib. -/

namespace SourceFree

def G (x n : ℕ) := ∑ i ∈ Finset.range n, x^i

lemma G_mul (x a b : ℕ) (hx : 1 < x) :
    G x (a*b) = G x a * G (x^a) b := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < x-1 by omega)
  rw [mul_comm (G x a), mul_assoc]
  unfold G
  rw [geom_sum_mul_of_one_le hx.le, geom_sum_mul_of_one_le hx.le,
    geom_sum_mul_of_one_le (one_le_pow₀ hx.le),pow_mul]

lemma G_dvd (x a b : ℕ) (hx : 1 < x) (hab : a ∣ b) : G x a ∣ G x b := by
  obtain ⟨k,rfl⟩ := hab
  rw [G_mul x a k hx]
  exact dvd_mul_right _ _

lemma G_cast (x n t : ℕ) (hx : (x : ZMod t) = 1) :
    t ∣ G x n ↔ t ∣ n := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  simp [G,hx]

lemma x_cast (x t : ℕ) (hx : x % t = 1) : (x : ZMod t) = 1 := by
  rw [← ZMod.natCast_mod x t, hx,Nat.cast_one]

/-- For an odd prime and x ≡ 1 mod t, the t-term geometric sum is t mod t². -/
lemma exact_one (x t : ℕ) (ht : t.Prime) (ht2 : 2 < t) (hx : x % t = 1) :
    ¬ t^2 ∣ G x t := by
  have he : x = 1 + t * (x/t) := by
    simpa only [hx] using (Nat.mod_add_div x t).symm
  have ec : (x : ZMod (t^2)) = 1 + (t : ZMod (t^2)) * ((x/t : ℕ) : ZMod (t^2)) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] using
      congrArg (fun k : ℕ => (k : ZMod (t^2))) he
  have h := odd_sq_dvd_geom_sum₂_sub (1 : ZMod (t^2)) ((x/t : ℕ) : ZMod (t^2))
    (ht.odd_of_ne_two (by omega))
  have hzero : (t : ZMod (t^2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_self]
  rw [hzero, zero_dvd_iff,sub_eq_zero,← ec] at h
  have hcast : (G x t : ZMod (t^2)) = (t : ZMod (t^2)) := by
    simpa [G] using h
  intro hd
  have heq := (ZMod.natCast_eq_zero_iff t (t^2)).mp
    (hcast.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
  have hle := Nat.le_of_dvd ht.pos heq
  nlinarith

lemma G_gt (x t : ℕ) (hx : 1 < x) (ht : 1 < t) : t < G x t := by
  calc
    t = ∑ _i ∈ Finset.range t, (1 : ℕ) := by simp
    _ < _ := Finset.sum_lt_sum (fun i _ => one_le_pow₀ hx.le)
      ⟨1,Finset.mem_range.mpr ht,by simpa using hx⟩

/-- A prime factor distinct from t sees x as an element of order t. -/
lemma prime_order (x t u : ℕ) (ht : t.Prime) (hu : u.Prime) (hne : u ≠ t)
    (hd : u ∣ G x t) : t ∣ u-1 := by
  let _ : Fact u.Prime := ⟨hu⟩
  let _ : Fact t.Prime := ⟨ht⟩
  have h1 : (x : ZMod u) ≠ 1 := by
    intro he
    have hub := (G_cast x t u he).mp hd
    exact hne ((Nat.dvd_prime ht).mp hub |>.resolve_left hu.ne_one)
  have h0 : (G x t : ZMod u) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : (x : ZMod u)^t = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul]
    have hs : (∑ i ∈ Finset.range t, (x : ZMod u)^i) = 0 := by simpa [G] using h0
    rw [hs,zero_mul]
  have hne0 : (x : ZMod u) ≠ 0 := by
    intro hz
    rw [hz,zero_pow ht.ne_zero] at hpow
    exact zero_ne_one hpow
  have ho : orderOf (x : ZMod u) = t := orderOf_eq_prime hpow h1
  rw [← ho,orderOf_dvd_iff_pow_eq_one]
  exact ZMod.pow_card_sub_one_eq_one hne0

/-- The non-t part of G is greater than one. Under the source exclusion,
any of its prime divisors must be p. -/
lemma source (t y p d Q : ℕ) (ht : t.Prime) (ht2 : 2 < t)
    (hy : 1 < y) (hy1 : y % t = 1) (hp : p.Prime)
    (hY : G y t ∣ Q) (hQ : Q ∣ p*d)
    (hres : ∀ u : ℕ, u.Prime → u ∣ d → u ≠ t → u ∣ Q → ¬ t ∣ u-1) :
    p ∣ G y t ∧ t ∣ p-1 := by
  have htY : t ∣ G y t := (G_cast y t t (x_cast y t hy1)).mpr dvd_rfl
  obtain ⟨k,hk⟩ := htY
  have hk1 : k ≠ 1 := by
    intro he
    have hgt := G_gt y t hy ht.one_lt
    rw [hk,he,mul_one] at hgt
    exact lt_irrefl _ hgt
  obtain ⟨u,hu,huk⟩ := Nat.exists_prime_and_dvd hk1
  have hut : u ≠ t := by
    rintro rfl
    apply exact_one y u ht ht2 hy1
    rw [hk,sq]
    exact Nat.mul_dvd_mul_left _ huk
  have huY : u ∣ G y t := by rw [hk]; exact dvd_mul_of_dvd_right huk _
  have hord := prime_order y t u ht hu hut huY
  have huQ := huY.trans hY
  have hup : u ∣ p := (hu.dvd_mul.mp (huQ.trans hQ)).resolve_right
    (fun hud => hres u hu hud hut huQ hord)
  have he : u = p := ((Nat.dvd_prime hp).mp hup).resolve_left hu.ne_one
  rw [← he]
  exact ⟨huY,hord⟩



/-- At a Fermat prime t, an odd geometric sum can vanish only for base 1 mod t. -/
lemma fermat_return {t x k : ℕ} (ht : t.Prime) (hf : ∃ w : ℕ, t-1 = 2^w)
    (h : t ∣ G x (2*k+1)) : x % t = 1 := by
  have : Fact t.Prime := ⟨ht⟩
  have hg := (ZMod.natCast_eq_zero_iff _ _).mpr h
  unfold G at hg
  push_cast at hg
  have hp : (x : ZMod t)^(2*k+1) = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul,hg,zero_mul]
  have hx : (x : ZMod t) ≠ 0 := by
    intro e
    rw [e,zero_pow (by omega : 2*k+1 ≠ 0)] at hp
    exact zero_ne_one hp
  obtain ⟨w,hw⟩ := hf
  have hc : Nat.Coprime (t-1) (2*k+1) := by
    rw [hw]
    exact (Nat.coprime_two_left.mpr (show Odd (2*k+1) from ⟨k,rfl⟩)).pow_left w
  have one : (x : ZMod t) = 1 := orderOf_eq_one_iff.mp <|
    Nat.eq_one_of_dvd_coprimes hc (orderOf_dvd_iff_pow_eq_one.mpr
      (ZMod.pow_card_sub_one_eq_one hx)) (orderOf_dvd_iff_pow_eq_one.mpr hp)
  exact Nat.mod_eq_of_modEq ((ZMod.natCast_eq_natCast_iff x 1 t).mp (by simpa using one))
    ht.one_lt

lemma own_factor (x k : ℕ) (hx : 1 < x) : ¬ x ∣ G x (k+1) := by
  have e : G x (k+1) = x * G x k + 1 := by rw [G,G,geom_sum_succ]
  rw [e]
  intro h
  exact (not_le.mpr hx) (Nat.le_of_dvd (by decide : 0 < 1)
    ((Nat.dvd_add_right (dvd_mul_right x (G x k))).mp h))



lemma source_mod_ne {u t : ℕ} (hu : Nat.Prime u) (ht : Nat.Prime t)
    (hne : u % t ≠ 1) : ¬ t ∣ u-1 := by
  intro hd
  have e := (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1
  rw [Nat.sub_add_cancel hu.pos,zero_add] at e
  exact hne (Nat.mod_eq_of_modEq e ht.one_lt)


private lemma bound (x n A B : ℕ) (h : B ≤ A) (hstep : A + B*x ≤ A*x) :
    B*G x (n+1) ≤ A*x^n := by
  induction n with
  | zero => simpa [G] using h
  | succ j ih =>
    have he : G x (j+1+1) = G x (j+1) + x^(j+1) := Finset.sum_range_succ _ _
    rw [he, mul_add, pow_succ]
    calc
      _ ≤ A*x^j + B*(x^j*x) := Nat.add_le_add_right ih _
      _ = (A+B*x)*x^j := by ring
      _ ≤ (A*x)*x^j := Nat.mul_le_mul_right _ hstep
      _ = _ := by ring

private lemma times {A B x u C D y v : ℕ}
    (hx : A*x ≤ B*u) (hy : C*y ≤ D*v) : (A*C)*(x*y) ≤ (B*D)*(u*v) := by
  calc
    _ = (A*x)*(C*y) := by ring
    _ ≤ (B*u)*(D*v) := Nat.mul_le_mul hx hy
    _ = _ := by ring



theorem nonfive {p q r s a b c e d m : ℕ} (hp : p.Prime) (hp4 : p%4=1)
    (hm : Odd m) (hpm : ¬ p ∣ m) (hprod : m^2=((p+1)/2)*d)
    (hr : r.Prime) (hs : s.Prime) (hl : 11 ≤ q) (hqr : q < r) (hrs : r < s)
    (supp : m.primeFactors = {3,q,r,s})
    (hc : ((p+1)/2)*d = 3^(2*a)*q^(2*b)*r^(2*c)*s^(2*e))
    (hg : G 3 (2*a+1)*G q (2*b+1)*G r (2*c+1)*G s (2*e+1) = p*d) :
    p = 5 := by
  have hm0 : m ≠ 0 := by obtain ⟨k,hk⟩ := hm; omega
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by
    rw [h,mul_zero] at hprod
    exact pow_ne_zero 2 hm0 hprod
  have h13 : p ≠ 13 := by
    rintro rfl
    have h7 : 7 ∣ m := (show Nat.Prime 7 by decide).dvd_of_dvd_pow (n := 2) (by
      rw [hprod]
      exact dvd_mul_right 7 d)
    have he := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 7 by decide,h7,hm0⟩
    rw [supp] at he
    simp at he
    omega
  have hr13 : 13 ≤ r := by
    obtain ⟨k,hk⟩ := hr.odd_of_ne_two (by omega)
    omega
  have hs17 : 17 ≤ s := by
    by_contra! h
    interval_cases s <;> norm_num at hs <;> omega
  have h3 := bound 3 (2*a) 3 2 (by decide) (by decide)
  have h11 := bound q (2*b) 11 10 (by decide) (by omega)
  have h13r := bound r (2*c) 13 12 (by decide) (by omega)
  have prod := times (times h3 h11) h13r
  have lp : p < 19 := by
    have u := times prod (bound s (2*e) 17 16 (by decide) (by omega))
    rw [hg,←hc,←mul_assoc,←mul_assoc] at u
    have z := Nat.le_of_mul_le_mul_right u hd
    norm_num at z
    omega
  have ne17 : p ≠ 17 := by
    rintro rfl
    have hs19 : 19 ≤ s := by
      have hns : s ≠ 17 := by
        intro eq
        apply hpm
        exact Nat.dvd_of_mem_primeFactors (by rw [supp,eq]; simp)
      obtain ⟨k,hk⟩ := hs.odd_of_ne_two (by omega)
      omega
    have u := times prod (bound s (2*e) 19 18 (by decide) (by omega))
    rw [hg,←hc,←mul_assoc,←mul_assoc] at u
    have z := Nat.le_of_mul_le_mul_right u hd
    norm_num at z
  interval_cases p <;> norm_num at hp <;> omega

/-- A local contribution to the prime 5 requires two distinct support
primes congruent to 1 modulo 5. The second is supplied by the fifth block. -/
theorem fives {q r s a b c e d : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hc : 3*d = 3^(2*a)*q^(2*b)*r^(2*c)*s^(2*e))
    (hg : G 3 (2*a+1)*G q (2*b+1)*G r (2*c+1)*G s (2*e+1) = 5*d) :
    (q%5=1 ∧ r%5=1) ∨ (q%5=1 ∧ s%5=1) ∨ (r%5=1 ∧ s%5=1) := by
  have ht : Nat.Prime 5 := by decide
  have ret (x n : ℕ) (hx : x.Prime) (hxS : x = q ∨ x = r ∨ x = s)
      (hD : 5 ∣ G x (2*n+1)) (hp : G x (2*n+1) ∣ 5*d) :
      (q%5=1 ∧ r%5=1) ∨ (q%5=1 ∧ s%5=1) ∨ (r%5=1 ∧ s%5=1) := by
    have hx1 := fermat_return ht ⟨2,rfl⟩ hD
    have len := (G_cast x _ 5 (x_cast _ _ hx1)).mp hD
    by_contra hbad
    have no : ∀ u : ℕ, u.Prime → u ∣ d → u ≠ 5 → u ∣ G x (2*n+1) → ¬ 5 ∣ u-1 := by
      intro u hu hd _ hG
      have hne : u ≠ x := by
        rintro rfl
        exact own_factor u _ hx.one_lt hG
      apply source_mod_ne hu ht
      intro hu5
      have hd' : u ∣ 3^(2*a)*q^(2*b)*r^(2*c)*s^(2*e) :=
        hc ▸ dvd_mul_of_dvd_right hd 3
      have hloc : u = q ∨ u = r ∨ u = s := by
        rcases hu.dvd_mul.mp hd' with h|h
        · rcases hu.dvd_mul.mp h with h|h
          · rcases hu.dvd_mul.mp h with h|h
            · have he := (Nat.prime_dvd_prime_iff_eq hu (by decide : Nat.Prime 3)).mp
                (hu.dvd_of_dvd_pow h)
              omega
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hu hq).mp (hu.dvd_of_dvd_pow h))
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hu hr).mp (hu.dvd_of_dvd_pow h)))
        · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hu hs).mp (hu.dvd_of_dvd_pow h)))
      rcases hloc with h|h|h <;> rcases hxS with hh|hh|hh <;> omega
    have hh := (source 5 x 5 d _ ht (by decide) hx.one_lt hx1 ht
        (G_dvd x 5 _ hx.one_lt len) hp no).2
    exact (by decide : ¬ 5 ∣ 5-1) hh
  have h5 : 5 ∣ G 3 (2*a+1)*G q (2*b+1)*G r (2*c+1)*G s (2*e+1) := by
    rw [hg]; exact dvd_mul_right _ _
  rw [ht.dvd_mul,ht.dvd_mul,ht.dvd_mul] at h5
  rcases h5 with (((h|h)|h)|h)
  · exact ((by decide : 3 % 5 ≠ 1) (fermat_return ht ⟨2,rfl⟩ h)).elim
  · exact ret q b hq (.inl rfl) h (by
      rw [← hg]
      exact ((dvd_mul_left _ _).mul_right _).mul_right _)
  · exact ret r c hr (.inr (.inl rfl)) h (by
      rw [← hg]
      exact (dvd_mul_left _ _).mul_right _)
  · exact ret s e hs (.inr (.inr rfl)) h (by
      rw [← hg]; exact dvd_mul_left _ _)

/-- A second factor t in the geometric sum forces a second block of length t. -/
lemma two_blocks (t x n : ℕ) (ht : t.Prime) (ht2 : 2 < t)
    (hx : 1 < x) (hx1 : x % t = 1) (htn : t ∣ n) (h2 : t^2 ∣ G x n) :
    G x t * G (x^t) t ∣ G x n := by
  obtain ⟨k,rfl⟩ := htn
  have htY : t ∣ G x t := (G_cast x t t (x_cast x t hx1)).mpr dvd_rfl
  obtain ⟨c,hc⟩ := htY
  have htc : ¬ t ∣ c := by
    intro htc
    apply exact_one x t ht ht2 hx1
    rw [hc,sq]
    exact Nat.mul_dvd_mul_left _ htc
  rw [G_mul x t k hx, hc, mul_assoc, sq] at h2
  have htG : t ∣ G (x^t) k :=
    (ht.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left ht.pos h2)).resolve_left htc
  have he : ((x^t : ℕ) : ZMod t) = 1 := by rw [Nat.cast_pow,x_cast x t hx1,one_pow]
  have htk := (G_cast (x^t) k t he).mp htG
  rw [G_mul x t k hx]
  exact Nat.mul_dvd_mul_left _ (G_dvd _ _ _ (one_lt_pow₀ hx ht.ne_zero) htk)

private lemma three_base {x k : ℕ} (hd : 3 ∣ G x (2*k+1)) : x % 3 = 1 :=
  fermat_return (by decide) ⟨1,by decide⟩ hd

private lemma third_factor (x : ℕ) (hx : 1 < x) (hx3 : x % 3 = 1) :
    ∃ u : ℕ, u.Prime ∧ u ∣ G x 3 ∧ u % 3 = 1 := by
  have ht : Nat.Prime 3 := by decide
  have hd : 3 ∣ G x 3 := (G_cast x 3 3 (x_cast x 3 hx3)).mpr dvd_rfl
  obtain ⟨k,hk⟩ := hd
  have hk1 : k ≠ 1 := by
    intro he
    have hgt := G_gt x 3 hx (by decide)
    rw [hk,he,mul_one] at hgt
    exact lt_irrefl _ hgt
  obtain ⟨u,hu,huk⟩ := Nat.exists_prime_and_dvd hk1
  have hne : u ≠ 3 := by
    intro he
    subst u
    apply exact_one x 3 ht (by decide) hx3
    rw [hk,sq]
    exact Nat.mul_dvd_mul_left _ huk
  have huG : u ∣ G x 3 := by rw [hk]; exact dvd_mul_of_dvd_right huk _
  refine ⟨u,hu,huG,?_⟩
  by_contra hnot
  exact source_mod_ne hu ht hnot (prime_order x 3 u ht hu hne huG)

private lemma nine_forces {x k q r s d : ℕ} (hx : 1 < x)
    (hxs : x = q ∨ x = r ∨ x = s)
    (hsrc : ∀ w : ℕ, w.Prime → w ∣ 5*d → w % 3 = 1 → w = q ∨ w = r ∨ w = s)
    (hg : G x (2*k+1) ∣ 5*d) (h9 : 9 ∣ G x (2*k+1)) :
    q % 3 = 1 ∧ r % 3 = 1 ∧ s % 3 = 1 := by
  have ht : Nat.Prime 3 := by decide
  have h3 := dvd_trans (by decide : 3 ∣ 9) h9
  have hx3 := three_base h3
  have htn := (G_cast x _ 3 (x_cast x 3 hx3)).mp h3
  have hpair := two_blocks 3 x (2*k+1) ht (by decide) hx hx3 htn h9
  obtain ⟨u,hu,huG,hu3⟩ := third_factor x hx hx3
  have hx33 : x^3 % 3 = 1 := by rw [Nat.pow_mod,hx3]
  obtain ⟨v,hv,hvG,hv3⟩ := third_factor (x^3) (one_lt_pow₀ hx (by decide)) hx33
  have huQ : u ∣ G x (2*k+1) := (dvd_mul_of_dvd_left huG _).trans hpair
  have hvQ : v ∣ G x (2*k+1) := (dvd_mul_of_dvd_right hvG _).trans hpair
  have hux : u ≠ x := by intro e; subst u; exact own_factor x _ hx huQ
  have hvx : v ≠ x := by intro e; subst v; exact own_factor x _ hx hvQ
  have huv : u ≠ v := by
    intro e
    subst v
    have hxpow : ((x^3 : ℕ) : ZMod u) = 1 := by
      rw [Nat.cast_pow]
      apply sub_eq_zero.mp
      rw [← geom_sum_mul]
      have he : (∑ i ∈ Finset.range 3, (x : ZMod u)^i) = 0 := by
        simpa only [G,Nat.cast_sum,Nat.cast_pow] using
          ((ZMod.natCast_eq_zero_iff _ _).mpr huG)
      rw [he,zero_mul]
    have hd := (G_cast (x^3) 3 u hxpow).mp hvG
    have hh := (Nat.prime_dvd_prime_iff_eq hu ht).mp hd
    omega
  have huS := hsrc u hu (huQ.trans hg) hu3
  have hvS := hsrc v hv (hvQ.trans hg) hv3
  omega

private lemma high_pair {y z : ℕ} (h : 27 ∣ y*z) (hy : ¬ 9 ∣ y) : 9 ∣ z := by
  have ht : Nat.Prime 3 := by decide
  by_cases h3 : 3 ∣ y
  · obtain ⟨w,rfl⟩ := h3
    have hw : ¬ 3 ∣ w := by
      intro hw
      exact hy (Nat.mul_dvd_mul_left 3 hw)
    rw [mul_assoc] at h
    have h9 : 9 ∣ w*z := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) h
    exact ((ht.coprime_iff_not_dvd.mpr hw).pow_left 2).dvd_of_dvd_mul_left h9
  · have h9 := dvd_trans (by decide : 9 ∣ 27) h
    exact ((ht.coprime_iff_not_dvd.mpr h3).pow_left 2).dvd_of_dvd_mul_left h9

private lemma three_each {x y z : ℕ} (h : 27 ∣ x*y*z) (hy : ¬ 9 ∣ y) (hz : ¬ 9 ∣ z) :
    3 ∣ x := by
  have ht : Nat.Prime 3 := by decide
  by_contra hx
  rw [mul_assoc] at h
  have h27 : 27 ∣ y*z := ((ht.coprime_iff_not_dvd.mpr hx).pow_left 3).dvd_of_dvd_mul_left h
  exact hz (high_pair h27 hy)

/-- If the exponent of 3 is at least four, then each other support prime is
one modulo 3. Two blocks from a single base give two distinct such primes. -/
theorem three_bound {q r s a b c e d : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hl : 11 ≤ q) (hqr : q < r) (hrs : r < s)
    (hc : 3*d = 3^(2*a)*q^(2*b)*r^(2*c)*s^(2*e))
    (hg : G 3 (2*a+1)*G q (2*b+1)*G r (2*c+1)*G s (2*e+1) = 5*d) :
    a ≤ 1 ∨ (q % 3 = 1 ∧ r % 3 = 1 ∧ s % 3 = 1) := by
  by_cases ha : a ≤ 1
  · exact .inl ha
  right
  have h81 : 81 ∣ 3*d := by
    rw [hc]
    have h := pow_dvd_pow 3 (show 4 ≤ 2*a by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _
  have h27 : 27 ∣ d := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) h81
  have ht : Nat.Prime 3 := by decide
  have hsrc (w : ℕ) (hw : w.Prime) (hd : w ∣ 5*d) (hw3 : w % 3 = 1) :
      w = q ∨ w = r ∨ w = s := by
    have hwd := (hw.dvd_mul.mp hd).resolve_left (fun h => by
      have e := (Nat.prime_dvd_prime_iff_eq hw (by decide : Nat.Prime 5)).mp h
      omega)
    have hws : w ∣ 3*d := dvd_mul_of_dvd_right hwd _
    rw [hc] at hws
    rcases hw.dvd_mul.mp hws with h1|h1
    · rcases hw.dvd_mul.mp h1 with h2|h2
      · rcases hw.dvd_mul.mp h2 with h3|h3
        · have he := (Nat.prime_dvd_prime_iff_eq hw ht).mp (hw.dvd_of_dvd_pow h3)
          omega
        · exact .inl ((Nat.prime_dvd_prime_iff_eq hw hq).mp (hw.dvd_of_dvd_pow h3))
      · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hw hr).mp (hw.dvd_of_dvd_pow h2)))
    · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hw hs).mp (hw.dvd_of_dvd_pow h1)))
  have hqg : G q (2*b+1) ∣ 5*d := by
    rw [← hg]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hrg : G r (2*c+1) ∣ 5*d := by
    rw [← hg]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hsg : G s (2*e+1) ∣ 5*d := by rw [← hg]; exact dvd_mul_left _ _
  by_cases hq9 : 9 ∣ G q (2*b+1)
  · exact nine_forces (by omega) (.inl rfl) hsrc hqg hq9
  by_cases hr9 : 9 ∣ G r (2*c+1)
  · exact nine_forces (by omega) (.inr (.inl rfl)) hsrc hrg hr9
  by_cases hs9 : 9 ∣ G s (2*e+1)
  · exact nine_forces (by omega) (.inr (.inr rfl)) hsrc hsg hs9
  have hall : 27 ∣ G q (2*b+1)*G r (2*c+1)*G s (2*e+1) := by
    have hcop := ht.coprime_iff_not_dvd.mpr (own_factor 3 (2*a) ht.one_lt)
    apply (hcop.pow_left 3).dvd_of_dvd_mul_left
    rw [← mul_assoc,← mul_assoc,hg]
    exact dvd_mul_of_dvd_right h27 _
  refine ⟨three_base (three_each hall hr9 hs9),?_,?_⟩
  · rw [mul_comm (G q _) (G r _)] at hall
    exact three_base (three_each hall hq9 hs9)
  · rw [mul_comm,← mul_assoc] at hall
    exact three_base (three_each hall hq9 hr9)

end SourceFree

namespace SourceFree

namespace FiveAbund

private lemma grow (x n : ℕ) : x * G x n ≤ G x (n+1) := by
  unfold G
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ', pow_zero]
  omega

/-- Cross-multiplied lower bound from an initial geometric sum. -/
private lemma lower (x n k A B : ℕ) (h : k ≤ n) (h0 : A*x^k ≤ B*G x (k+1)) :
    A*x^n ≤ B*G x (n+1) := by
  induction n, h using Nat.le_induction with
  | base => exact h0
  | succ j _ ih =>
    calc
      _ = x * (A*x^j) := by rw [pow_succ]; ring
      _ ≤ x * (B*G x (j+1)) := Nat.mul_le_mul_left x ih
      _ = B * (x * G x (j+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (grow _ _)

/-- Uniform geometric upper bound, also for bases larger than the chosen one. -/
private lemma upper (x n A B : ℕ) (h : B ≤ A) (hstep : A + B*x ≤ A*x) :
    B*G x (n+1) ≤ A*x^n := by
  induction n with
  | zero => simpa [G] using h
  | succ j ih =>
    have he : G x (j+1+1) = G x (j+1) + x^(j+1) := Finset.sum_range_succ _ _
    rw [he, mul_add, pow_succ]
    calc
      _ ≤ A*x^j + B*(x^j*x) := Nat.add_le_add_right ih _
      _ = (A+B*x)*x^j := by ring
      _ ≤ (A*x)*x^j := Nat.mul_le_mul_right _ hstep
      _ = _ := by ring

private lemma combine {A B x u C D y v : ℕ}
    (hx : A*x ≤ B*u) (hy : C*y ≤ D*v) : (A*C)*(x*y) ≤ (B*D)*(u*v) := by
  calc
    _ = (A*x)*(C*y) := by ring
    _ ≤ (B*u)*(D*v) := Nat.mul_le_mul hx hy
    _ = _ := by ring

private lemma prime5 {x : ℕ} (hp : x.Prime) (hl : 11 ≤ x) (hx : x%5 = 1) :
    x = 11 ∨ x = 31 ∨ 41 ≤ x := by
  have h := hp.eq_two_or_odd
  have h21 : x ≠ 21 := by intro he; subst x; norm_num at hp
  omega

private lemma prime3 {x : ℕ} (hp : x.Prime) (hl : 11 ≤ x) (hx : x%3 = 1) :
    x = 13 ∨ 19 ≤ x := by
  have h := hp.eq_two_or_odd
  omega

private lemma prime15 {x : ℕ} (hp : x.Prime) (hl : 11 ≤ x) (h3 : x%3 = 1) (h5 : x%5 = 1) :
    x = 31 ∨ x = 61 ∨ 151 ≤ x := by
  have h := hp.eq_two_or_odd
  have h91 : x ≠ 91 := by intro he; subst x; norm_num at hp
  have h121 : x ≠ 121 := by intro he; subst x; norm_num at hp
  omega

private lemma force13 {q r s a b c e d : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hc : 3*d = 3^(2*a)*q^(2*b)*r^(2*c)*s^(2*e))
    (hg : G 3 (2*a+1)*G q (2*b+1)*G r (2*c+1)*G s (2*e+1) = 5*d)
    (ha1 : a = 1) : q = 13 ∨ r = 13 ∨ s = 13 := by
  have h13 : Nat.Prime 13 := by decide
  have h13d : 13 ∣ 5*d := by
    rw [← hg,ha1]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
  have hd := (h13.dvd_mul.mp h13d).resolve_left (by decide)
  have hprod := dvd_mul_of_dvd_right hd 3
  rw [hc] at hprod
  rcases h13.dvd_mul.mp hprod with h|h
  · rcases h13.dvd_mul.mp h with h|h
    · rcases h13.dvd_mul.mp h with h|h
      · exact ((show ¬ 13 ∣ 3 by decide) (h13.dvd_of_dvd_pow h)).elim
      · exact .inl ((Nat.prime_dvd_prime_iff_eq h13 hq).mp (h13.dvd_of_dvd_pow h)).symm
    · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq h13 hr).mp (h13.dvd_of_dvd_pow h)).symm)
  · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq h13 hs).mp (h13.dvd_of_dvd_pow h)).symm)

end FiveAbund

open FiveAbund

theorem five_abund {q r s a b c e d : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hl : 11 ≤ q) (hqr : q < r) (hrs : r < s)
    (hc : 3*d = 3^(2*a)*q^(2*b)*r^(2*c)*s^(2*e))
    (hg : G 3 (2*a+1)*G q (2*b+1)*G r (2*c+1)*G s (2*e+1) = 5*d)
    (ha : 0 < a) (hb : 0 < b) (hcpos : 0 < c) (he : 0 < e)
    (threes : a ≤ 1 ∨ (q%3=1 ∧ r%3=1 ∧ s%3=1))
    (fives : (q%5=1 ∧ r%5=1) ∨ (q%5=1 ∧ s%5=1) ∨ (r%5=1 ∧ s%5=1)) : False := by
  have hr11 : 11 ≤ r := by omega
  have hs11 : 11 ≤ s := by omega
  have hd : 0 < d := by
    have h : 0 < 3*d := by
      rw [hc]
      have := hq.pos
      have := hr.pos
      have := hs.pos
      positivity
    omega
  have low {A B : ℕ}
      (h : A*(3^(2*a)*q^(2*b)*r^(2*c)*s^(2*e)) ≤
            B*(G 3 (2*a+1)*G q (2*b+1)*G r (2*c+1)*G s (2*e+1)))
      (hgt : B*5 < A*3) : False := by
    rw [← hc,hg,← mul_assoc,← mul_assoc] at h
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hgt hd)) h
  have high {A B : ℕ}
      (h : B*(G 3 (2*a+1)*G q (2*b+1)*G r (2*c+1)*G s (2*e+1)) ≤
            A*(3^(2*a)*q^(2*b)*r^(2*c)*s^(2*e)))
      (hlt : A*3 < B*5) : False := by
    rw [← hc,hg,← mul_assoc,← mul_assoc] at h
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hlt hd)) h
  have hs0 := lower s (2*e) 0 1 1 (by omega) (by simp [G])
  rcases threes with ha'|⟨hq3,hr3,hs3⟩
  · have ha1 : a = 1 := by omega
    have hf := force13 hq hr hs hc hg ha1
    have hcase : (q = 11 ∧ r = 13) ∨ (q = 13 ∧ 31 ≤ r ∧ 41 ≤ s) := by
      rcases fives with h|h|h
      · have := prime5 hq hl h.1
        have := prime5 hr hr11 h.2
        omega
      · have := prime5 hq hl h.1
        have := prime5 hs hs11 h.2
        omega
      · have := prime5 hr hr11 h.1
        have := prime5 hs hs11 h.2
        omega
    rcases hcase with ⟨hq11,hr13⟩|⟨hq13,hr31,hs41⟩
    · have h1 := lower 3 (2*a) 2 13 9 (by omega) (by decide)
      have h2 := lower q (2*b) 2 133 121 (by omega) (by rw [hq11]; decide)
      have h3 := lower r (2*c) 2 183 169 (by omega) (by rw [hr13]; decide)
      exact low (combine (combine (combine h1 h2) h3) hs0) (by decide)
    · have h1 : 9 * G 3 (2*a+1) ≤ 13 * 3^(2*a) := by rw [ha1]; decide
      have h2 := upper q (2*b) 13 12 (by decide) (by omega)
      have h3 := upper r (2*c) 31 30 (by decide) (by omega)
      have h4 := upper s (2*e) 41 40 (by decide) (by omega)
      exact high (combine (combine (combine h1 h2) h3) h4) (by decide)
  · have h1 := upper 3 (2*a) 3 2 (by decide) (by decide)
    rcases prime3 hq hl hq3 with hq13 | hq19
    · have hrf : r%5 = 1 ∧ s%5 = 1 := by omega
      have hr' := prime15 hr hr11 hr3 hrf.1
      have hs' := prime15 hs hs11 hs3 hrf.2
      by_cases hr31 : r = 31
      · by_cases ha2 : 2 ≤ a
        · have hl1 := lower 3 (2*a) 4 121 81 (by omega) (by decide)
          have hl2 := lower q (2*b) 2 183 169 (by omega) (by rw [hq13]; decide)
          have hl3 := lower r (2*c) 2 993 961 (by omega) (by rw [hr31]; decide)
          exact low (combine (combine (combine hl1 hl2) hl3) hs0) (by decide)
        · have hu1 : 9 * G 3 (2*a+1) ≤ 13 * 3^(2*a) := by rw [show a = 1 by omega]; decide
          have hu2 := upper q (2*b) 13 12 (by decide) (by omega)
          have hu3 := upper r (2*c) 31 30 (by decide) (by omega)
          have hu4 := upper s (2*e) 41 40 (by decide) (by omega)
          exact high (combine (combine (combine hu1 hu2) hu3) hu4) (by decide)
      · have h2 := upper q (2*b) 13 12 (by decide) (by omega)
        have h3 := upper r (2*c) 61 60 (by decide) (by omega)
        have h4 := upper s (2*e) 151 150 (by decide) (by omega)
        exact high (combine (combine (combine h1 h2) h3) h4) (by decide)
    · have hh : 31 ≤ r ∧ 61 ≤ s := by
        rcases fives with h|h|h
        · have := prime15 hq hl hq3 h.1
          have := prime15 hr hr11 hr3 h.2
          omega
        · have := prime15 hq hl hq3 h.1
          have := prime15 hs hs11 hs3 h.2
          omega
        · have := prime15 hr hr11 hr3 h.1
          have := prime15 hs hs11 hs3 h.2
          omega
      have h2 := upper q (2*b) 19 18 (by decide) (by omega)
      have h3 := upper r (2*c) 31 30 (by decide) (by omega)
      have h4 := upper s (2*e) 61 60 (by decide) (by omega)
      exact high (combine (combine (combine h1 h2) h3) h4) (by decide)

end SourceFree

namespace SourceFree
private lemma geom11 (q n : ℕ) (h : 11 ≤ q) : 10 * G q (n+1) ≤ 11*q^n := by
  have he : G q n * (q-1) + 1 = q^n := by
    have aux := geom_sum_mul_add (q-1) n
    rw [Nat.sub_add_cancel (show 1 ≤ q by omega)] at aux
    exact aux
  have hl := Nat.mul_le_mul_left (G q n) (show 10 ≤ q-1 by omega)
  have hs : G q (n+1) = q^n + G q n := geom_sum_succ'
  omega

private lemma split_prime_power {m : ℕ} (hm : m ≠ 0) :
    m^2 = ∏ x ∈ m.primeFactors, x^(2*m.factorization x) ∧
    (∑ x ∈ (m^2).divisors, x) =
      ∏ x ∈ m.primeFactors, G x (2*m.factorization x + 1) := by
  have hmp : (m^2).primeFactors = m.primeFactors := Nat.primeFactors_pow m (by decide)
  constructor
  · have h := Nat.prod_primeFactors_pow_factorization (pow_ne_zero 2 hm)
    simpa only [hmp, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] using h
  · rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 hm)]
    simp only [hmp, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one, G]

private lemma small_three {p m d : ℕ} (hp : p.Prime) (hp4 : p%4=1) (hm : m ≠ 0)
    (hpow : ((p+1)/2)*d = ∏ x ∈ m.primeFactors, x^(2*m.factorization x))
    (hsum : (∏ x ∈ m.primeFactors, G x (2*m.factorization x + 1)) = p*d)
    (hcard : m.primeFactors.card = 4)
    (hsecond : ∀ q, q ∈ m.primeFactors → q = 3 ∨ 11 ≤ q) :
    3 ∈ m.primeFactors := by
  by_contra h3
  have ht : (∏ x ∈ m.primeFactors, 10 * G x (2*m.factorization x + 1)) ≤
      ∏ x ∈ m.primeFactors, 11 * x^(2*m.factorization x) := by
    apply Finset.prod_le_prod'
    intro x hx
    exact geom11 x _ ((hsecond x hx).resolve_left fun he => h3 (he ▸ hx))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    hcard, hsum, ← hpow] at ht
  have hpd : 0 < p*d := by
    rw [← hsum, ← (split_prime_power hm).2, ← ArithmeticFunction.sigma_one_apply]
    exact ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero 2 hm)
  have aux := hp.two_le
  have hd := Nat.mul_le_mul_right d (show 5*((p+1)/2) ≤ 3*p by omega)
  nlinarith only [hpd, hd, ht]

end SourceFree

namespace SourceFree

private theorem order_four {m : ℕ} (hcard : m.primeFactors.card = 4)
    (hsecond : ∀ q, q ∈ m.primeFactors → q = 3 ∨ 11 ≤ q)
    (h3 : 3 ∈ m.primeFactors) :
    ∃ q r s : ℕ, 11 ≤ q ∧ q < r ∧ r < s ∧ m.primeFactors = {3,q,r,s} := by
  let f := m.primeFactors.orderEmbOfFin hcard
  have hm (i : Fin 4) : f i ∈ m.primeFactors := Finset.orderEmbOfFin_mem _ _ _
  have h01 : f 0 < f 1 := f.strictMono (by decide)
  have h12 : f 1 < f 2 := f.strictMono (by decide)
  have h23 : f 2 < f 3 := f.strictMono (by decide)
  have hs : m.primeFactors = {f 0, f 1, f 2, f 3} := by
    have he : Finset.univ.image f = m.primeFactors := Finset.image_orderEmbOfFin_univ _ _
    rw [show (Finset.univ : Finset (Fin 4)) = {0,1,2,3} by decide] at he
    simpa only [Finset.image_insert, Finset.image_singleton] using he.symm
  rw [hs] at h3
  simp only [Finset.mem_insert, Finset.mem_singleton] at h3
  have ha := hsecond _ (hm 0)
  have hb := hsecond _ (hm 1)
  have he : f 0 = 3 := by omega
  exact ⟨f 1, f 2, f 3, by omega, h12, h23, by rw [hs, he]⟩

theorem coords {p m d : ℕ} (hp : p.Prime) (hp4 : p%4=1) (hm : Odd m) (hpm : ¬ p ∣ m)
    (hprod : m^2 = ((p+1)/2)*d) (hsig : (∑ x ∈ (m^2).divisors,x) = p*d)
    (hcard : m.primeFactors.card = 4) (hsecond : ∀ q, q ∈ m.primeFactors → q = 3 ∨ 11 ≤ q) :
    ∃ q r s a b c e : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧ 11 ≤ q ∧ q < r ∧ r < s ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < e ∧ m.primeFactors = {3,q,r,s} ∧
      ((p+1)/2)*d = 3^(2*a)*q^(2*b)*r^(2*c)*s^(2*e) ∧
      G 3 (2*a+1)*G q (2*b+1)*G r (2*c+1)*G s (2*e+1) = p*d := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hpm (dvd_zero _)
  obtain ⟨hA,hB⟩ := split_prime_power hm0
  have hpow := hprod.symm.trans hA
  have hsum := hB.symm.trans hsig
  have h3 := small_three hp hp4 (by obtain ⟨k,hk⟩ := hm; omega) hpow hsum hcard hsecond
  obtain ⟨q,r,s,hq,hqr,hrs,hset⟩ := order_four hcard hsecond h3
  have hmemq : q ∈ m.primeFactors := by rw [hset]; simp
  have hmemr : r ∈ m.primeFactors := by rw [hset]; simp
  have hmems : s ∈ m.primeFactors := by rw [hset]; simp
  have hpos (u : ℕ) (hu : u ∈ m.primeFactors) : 0 < m.factorization u :=
    (Nat.prime_of_mem_primeFactors hu).factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hu)
  refine ⟨q,r,s,m.factorization 3,m.factorization q,m.factorization r,m.factorization s,
    Nat.prime_of_mem_primeFactors hmemq, Nat.prime_of_mem_primeFactors hmemr,
    Nat.prime_of_mem_primeFactors hmems, hq,hqr,hrs,hpos _ h3,hpos _ hmemq,
    hpos _ hmemr,hpos _ hmems,hset,?_,?_⟩
  · rw [hset] at hpow
    simpa [show (3:ℕ) ≠ q by omega, show (3:ℕ) ≠ r by omega,
      show (3:ℕ) ≠ s by omega, hqr.ne, hrs.ne, (hqr.trans hrs).ne, mul_assoc] using hpow
  · rw [hset] at hsum
    simpa [show (3:ℕ) ≠ q by omega, show (3:ℕ) ≠ r by omega,
      show (3:ℕ) ≠ s by omega, hqr.ne, hrs.ne, (hqr.trans hrs).ne, mul_assoc] using hsum

end SourceFree

open SourceFree

theorem solution (p m d : Nat) (hp : p.Prime) (hp4 : p % 4 = 1) (hm : Odd m) (hpm : ¬ p ∣ m) (hprod : m ^ 2 = ((p + 1) / 2) * d) (hsig : (∑ x ∈ (m ^ 2).divisors, x) = p * d) (hcard : m.primeFactors.card = 4) (hsecond : ∀ q, q ∈ m.primeFactors → q = 3 ∨ 11 ≤ q) : False := by
  obtain ⟨q,r,s,a,b,c,e,hq,hr,hs,hl,hqr,hrs,ha,hb,hc,he,supp,fac,tot⟩ :=
    coords hp hp4 hm hpm hprod hsig hcard hsecond
  have pe := nonfive hp hp4 hm hpm hprod hr hs hl hqr hrs supp fac tot
  subst p
  change 3*d = _ at fac
  exact five_abund hq hr hs hl hqr hrs fac tot ha hb hc he
    (three_bound hq hr hs hl hqr hrs fac tot) (fives hq hr hs fac tot)
