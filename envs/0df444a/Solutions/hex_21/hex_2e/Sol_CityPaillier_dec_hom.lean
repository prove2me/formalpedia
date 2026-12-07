-- Prove2me | solution 1 for CityPaillier.dec_hom
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T17:04:41.103483+00:00
-- url     : https://prove2.me/submissions/478f5e6b-ac64-4608-93d5-bdf78c66bafb

import Mathlib
import Definitions.hex_d0.hex_8c.Def_CityPaillier

-- ===== Basic =====
namespace CityPaillier

variable (N : Modulus)

lemma Modulus.p_odd : N.p ≠ 2 := by
  intro h
  have h1 := N.hgcd
  have hq2 : N.q ≠ 2 := fun h' => N.hpq (h.trans h'.symm)
  have hqodd : Odd N.q := N.hq.odd_of_ne_two hq2
  have : 2 ∣ Nat.gcd (N.p * N.q) ((N.p - 1) * (N.q - 1)) := by
    apply Nat.dvd_gcd
    · rw [h]; exact dvd_mul_right _ _
    · apply dvd_mul_of_dvd_right
      obtain ⟨k, hk⟩ := hqodd
      exact ⟨k, by omega⟩
  rw [h1] at this; omega

lemma Modulus.q_odd : N.q ≠ 2 := by
  intro h
  have h1 := N.hgcd
  have hp2 : N.p ≠ 2 := N.p_odd
  have hpodd : Odd N.p := N.hp.odd_of_ne_two hp2
  have : 2 ∣ Nat.gcd (N.p * N.q) ((N.p - 1) * (N.q - 1)) := by
    apply Nat.dvd_gcd
    · rw [h]; exact dvd_mul_left _ _
    · apply dvd_mul_of_dvd_left
      obtain ⟨k, hk⟩ := hpodd
      exact ⟨k, by omega⟩
  rw [h1] at this; omega

lemma Modulus.n_def : N.n = N.p * N.q := rfl

lemma Modulus.two_le_p : 2 ≤ N.p := N.hp.two_le
lemma Modulus.two_le_q : 2 ≤ N.q := N.hq.two_le

lemma Modulus.n_ge : 2 ≤ N.n := by
  rw [N.n_def]; nlinarith [N.two_le_p, N.two_le_q]

lemma Modulus.n_pos : 0 < N.n := by have := N.n_ge; omega

lemma Modulus.pq_coprime : Nat.Coprime N.p N.q :=
  (Nat.coprime_primes N.hp N.hq).2 N.hpq

lemma Modulus.lam_pos : 0 < N.lam := by
  unfold Modulus.lam carmichael
  apply Nat.lcm_pos <;> [have := N.two_le_p; have := N.two_le_q] <;> omega

lemma Modulus.lam_dvd : N.lam ∣ (N.p - 1) * (N.q - 1) := by
  unfold Modulus.lam carmichael
  exact Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)

lemma Modulus.coprime_lam : Nat.Coprime N.n N.lam :=
  Nat.Coprime.coprime_dvd_right N.lam_dvd N.hgcd

lemma Modulus.n_coprime_phi : Nat.Coprime N.n (N.n.totient) := by
  rw [N.n_def, Nat.totient_mul N.pq_coprime, Nat.totient_prime N.hp, Nat.totient_prime N.hq]
  exact N.hgcd

/-- Carmichael: `a ^ λ ≡ 1 (mod n)` for `a` prime to `n`. -/
lemma Modulus.pow_lam {a : ℕ} (ha : Nat.Coprime a N.n) : a ^ N.lam ≡ 1 [MOD N.n] := by
  have hap : Nat.Coprime a N.p := Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) ha
  have haq : Nat.Coprime a N.q := Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) ha
  have h1 : a ^ (N.p - 1) ≡ 1 [MOD N.p] := by
    have := Nat.ModEq.pow_totient hap; rwa [Nat.totient_prime N.hp] at this
  have h2 : a ^ (N.q - 1) ≡ 1 [MOD N.q] := by
    have := Nat.ModEq.pow_totient haq; rwa [Nat.totient_prime N.hq] at this
  have e1 : N.p - 1 ∣ N.lam := Nat.dvd_lcm_left _ _
  have e2 : N.q - 1 ∣ N.lam := Nat.dvd_lcm_right _ _
  obtain ⟨k1, hk1⟩ := e1
  obtain ⟨k2, hk2⟩ := e2
  have g1 : a ^ N.lam ≡ 1 [MOD N.p] := by
    rw [hk1, pow_mul]; simpa using h1.pow k1
  have g2 : a ^ N.lam ≡ 1 [MOD N.q] := by
    rw [hk2, pow_mul]; simpa using h2.pow k2
  exact (Nat.modEq_and_modEq_iff_modEq_mul N.pq_coprime).1 ⟨g1, g2⟩

/-! ## Elements `≡ 1 (mod n)` of `ZMod (n ^ (k + 1))` -/

/-- Reduction modulo `n`. -/
def toModN (n k : ℕ) : ZMod (n ^ (k + 1)) →+* ZMod n :=
  ZMod.castHom (dvd_pow_self n (Nat.succ_ne_zero k)) (ZMod n)

lemma toModN_natCast (n k a : ℕ) : toModN n k (a : ZMod (n ^ (k + 1))) = (a : ZMod n) := by
  simp [toModN]

/-- An element `≡ 1 (mod n)` equals `1 + n * L(u)`. -/
lemma eq_one_add_L (k : ℕ) (u : ZMod (N.n ^ (k + 1))) (hu : toModN N.n k u = 1) :
    u = 1 + (N.n : ZMod (N.n ^ (k + 1))) * (Lfun N.n u.val : ℕ) := by
  have hn := N.n_ge
  have h1 : (u.val : ZMod N.n) = 1 := by
    rw [← toModN_natCast, ZMod.natCast_zmod_val]; exact hu
  have h2 : u.val % N.n = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' u.val 1 N.n).1 (by simpa using h1)
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have h3 : u.val = 1 + N.n * Lfun N.n u.val := by
    unfold Lfun
    have := Nat.div_add_mod u.val N.n
    have h4 : (u.val - 1) / N.n = u.val / N.n := by
      conv_lhs => rw [← this, h2]
      simp [Nat.mul_div_cancel_left _ N.n_pos]
    rw [h4]; omega
  conv_lhs => rw [← ZMod.natCast_zmod_val u, h3]
  push_cast; ring

/-- Uniqueness of the `L`-value. -/
lemma one_add_mul_inj (k a b : ℕ)
    (h : (1 + (N.n : ZMod (N.n ^ (k + 1))) * a) = 1 + (N.n : ZMod (N.n ^ (k + 1))) * b) :
    (a : ZMod (N.n ^ k)) = b := by
  have h' : ((N.n * a : ℕ) : ZMod (N.n ^ (k + 1))) = ((N.n * b : ℕ) : ZMod (N.n ^ (k + 1))) := by
    push_cast; exact add_left_cancel h
  rw [ZMod.natCast_eq_natCast_iff] at h' ⊢
  rw [pow_succ', ] at h'
  exact Nat.ModEq.mul_left_cancel' (by have := N.n_pos; omega) h'

/-- `L(1 + n S) = S` modulo `n ^ k`. -/
lemma L_one_add (k S : ℕ) :
    ((Lfun N.n ((1 + (N.n : ZMod (N.n ^ (k + 1))) * S : ZMod (N.n ^ (k + 1)))).val : ℕ) :
      ZMod (N.n ^ k)) = S := by
  set u : ZMod (N.n ^ (k + 1)) := 1 + (N.n : ZMod (N.n ^ (k + 1))) * S
  have hu : toModN N.n k u = 1 := by
    simp [u, map_add, map_mul]
  have := eq_one_add_L N k u hu
  exact one_add_mul_inj N k _ _ this.symm

/-- A unit modulo `n ^ (k + 1)` raised to `λ` is `≡ 1 (mod n)`. -/
lemma toModN_pow_lam (k : ℕ) (u : ZMod (N.n ^ (k + 1))) (hu : IsUnit u) :
    toModN N.n k (u ^ N.lam) = 1 := by
  have hc : Nat.Coprime u.val (N.n ^ (k + 1)) := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hu
  have hc' : Nat.Coprime u.val N.n := Nat.Coprime.coprime_dvd_right (dvd_pow_self _ (by omega)) hc
  have := N.pow_lam hc'
  rw [← ZMod.natCast_zmod_val u, ← Nat.cast_pow, toModN_natCast]
  rw [← Nat.cast_one (R := ZMod N.n), ZMod.natCast_eq_natCast_iff]; exact this

/-- Lifts of units are units. -/
lemma liftU_isUnit (k : ℕ) (r : (ZMod N.n)ˣ) : IsUnit (liftU k r : ZMod (N.n ^ k)) := by
  unfold liftU
  rw [ZMod.isUnit_iff_coprime]
  have : Nat.Coprime (r : ZMod N.n).val N.n := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact r.isUnit
  exact Nat.Coprime.pow_right _ this

lemma toModN_liftU (k : ℕ) (r : (ZMod N.n)ˣ) : toModN N.n k (liftU (k + 1) r) = r := by
  unfold liftU; rw [toModN_natCast, ZMod.natCast_zmod_val]

/-- `a ≡ b (mod n)` implies `a ^ (n ^ k) ≡ b ^ (n ^ k) (mod n ^ (k + 1))`. -/
lemma pow_n_pow_congr (k : ℕ) (a b : ZMod (N.n ^ (k + 1))) (h : toModN N.n k a = toModN N.n k b) :
    a ^ (N.n ^ k) = b ^ (N.n ^ k) := by
  have hd : (N.n : ZMod (N.n ^ (k + 1))) ∣ a - b := by
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b] at h ⊢
    rw [toModN_natCast, toModN_natCast, ZMod.natCast_eq_natCast_iff'] at h
    have h1 := Nat.div_add_mod a.val N.n
    have h2 := Nat.div_add_mod b.val N.n
    refine ⟨((a.val / N.n : ℕ) : ZMod _) - ((b.val / N.n : ℕ) : ZMod _), ?_⟩
    conv_lhs => rw [← h1, ← h2]
    push_cast; rw [h]; ring
  have := dvd_sub_pow_of_dvd_sub hd k
  rw [← Nat.cast_pow, ZMod.natCast_self, zero_dvd_iff, sub_eq_zero] at this
  exact this

end CityPaillier

-- ===== Enc =====
namespace CityPaillier

variable (N : Modulus)

/-- The `L`-value of `c ^ λ`, as an element of `ZMod n`. -/
def ell (c : ZMod (N.n ^ 2)) : ZMod N.n := (Lfun N.n (c ^ N.lam).val : ZMod N.n)

lemma inj2 (a b : ℕ)
    (h : (1 + (N.n : ZMod (N.n ^ 2)) * a) = 1 + (N.n : ZMod (N.n ^ 2)) * b) :
    (a : ZMod N.n) = b := by
  have := one_add_mul_inj N 1 a b h
  rw [ZMod.natCast_eq_natCast_iff, pow_one] at this
  rwa [ZMod.natCast_eq_natCast_iff]

lemma ell_spec (c : ZMod (N.n ^ 2)) (hc : IsUnit c) :
    c ^ N.lam = 1 + (N.n : ZMod (N.n ^ 2)) * ((Lfun N.n (c ^ N.lam).val : ℕ) : ZMod (N.n ^ 2)) :=
  eq_one_add_L N 1 _ (toModN_pow_lam N 1 c hc)

/-- If `c ^ λ = 1 + n a` then `ell c = a`. -/
lemma ell_eq (c : ZMod (N.n ^ 2)) (hc : IsUnit c) (a : ℕ)
    (h : c ^ N.lam = 1 + (N.n : ZMod (N.n ^ 2)) * (a : ZMod (N.n ^ 2))) : ell N c = a := by
  unfold ell
  apply inj2
  rw [← ell_spec N c hc, h]

lemma ell_mul (c₁ c₂ : ZMod (N.n ^ 2)) (h₁ : IsUnit c₁) (h₂ : IsUnit c₂) :
    ell N (c₁ * c₂) = ell N c₁ + ell N c₂ := by
  have e1 := ell_spec N c₁ h₁
  have e2 := ell_spec N c₂ h₂
  have hn2 : ((N.n : ZMod (N.n ^ 2))) * N.n = 0 := by
    rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
  unfold ell
  set a := Lfun N.n (c₁ ^ N.lam).val
  set b := Lfun N.n (c₂ ^ N.lam).val
  have e := ell_eq N (c₁ * c₂) (h₁.mul h₂) (a + b) (by
      rw [mul_pow, e1, e2]
      push_cast
      linear_combination ((a : ZMod (N.n ^ 2)) * (b : ZMod (N.n ^ 2))) * hn2)
  unfold ell at e
  rw [e]; push_cast; rfl

lemma ell_pow (c : ZMod (N.n ^ 2)) (hc : IsUnit c) (k : ℕ) :
    ell N (c ^ k) = k * ell N c := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    have := ell_eq N 1 isUnit_one 0 (by simp)
    simpa using this
  | succ k ih =>
    rw [pow_succ c k, ell_mul N _ _ (hc.pow k) hc, ih]; push_cast; ring

lemma one_add_pow (x : ℕ) :
    (1 + (N.n : ZMod (N.n ^ 2))) ^ x = 1 + (x : ZMod (N.n ^ 2)) * N.n := by
  have hn2 : ((N.n : ZMod (N.n ^ 2))) * N.n = 0 := by
    rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
  induction x with
  | zero => simp
  | succ x ih =>
    rw [pow_succ (1 + (N.n : ZMod (N.n ^ 2))) x, ih]; push_cast
    linear_combination (x : ZMod (N.n ^ 2)) * hn2

lemma one_add_isUnit : IsUnit (1 + (N.n : ZMod (N.n ^ 2))) := by
  have hn2 : ((N.n : ZMod (N.n ^ 2))) * N.n = 0 := by
    rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
  refine IsUnit.of_mul_eq_one (1 - (N.n : ZMod (N.n ^ 2))) ?_
  linear_combination -hn2

lemma ell_one_add : ell N (1 + (N.n : ZMod (N.n ^ 2))) = N.lam := by
  apply ell_eq N _ (one_add_isUnit N)
  rw [one_add_pow]; ring

lemma ell_liftU (r : (ZMod N.n)ˣ) : ell N (liftU 2 r ^ N.n) = 0 := by
  have hu : IsUnit (liftU 2 r : ZMod (N.n ^ 2)) := liftU_isUnit N 2 r
  have := ell_eq N _ (hu.pow _) 0 (by
    rw [← pow_mul, mul_comm, pow_mul]
    have h1 := toModN_pow_lam N 1 _ hu
    have h2 := pow_n_pow_congr N 1 ((liftU 2 r : ZMod (N.n ^ 2)) ^ N.lam) 1
      (by rw [h1, map_one])
    rw [pow_one] at h2
    rw [h2]; simp)
  simpa using this

lemma enc_isUnit (g : ZMod (N.n ^ 2)) (hg : IsUnit g) (m : ZMod N.n) (r : (ZMod N.n)ˣ) :
    IsUnit (enc N g m r) :=
  (hg.pow _).mul ((liftU_isUnit N 2 r).pow _)

lemma ell_enc (g : ZMod (N.n ^ 2)) (hg : IsUnit g) (m : ZMod N.n) (r : (ZMod N.n)ˣ) :
    ell N (enc N g m r) = m * ell N g := by
  unfold enc
  rw [ell_mul N _ _ (hg.pow _) ((liftU_isUnit N 2 r).pow _), ell_pow N g hg, ell_liftU,
    ZMod.natCast_zmod_val, add_zero]

lemma dec_eq (g c : ZMod (N.n ^ 2)) : dec N g c = ell N c * (ell N g)⁻¹ := rfl

lemma ell_inv (g : ZMod (N.n ^ 2)) (hg : ValidBase N g) : ell N g * (ell N g)⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one _ hg.2

theorem correct' (g : ZMod (N.n ^ 2)) (hg : ValidBase N g) (m : ZMod N.n)
    (r : (ZMod N.n)ˣ) : dec N g (enc N g m r) = m := by
  rw [dec_eq, ell_enc N g hg.1, mul_assoc, ell_inv N g hg, mul_one]

theorem dec_hom' (g : ZMod (N.n ^ 2)) (hg : ValidBase N g) :
    (∀ c₁ c₂ : (ZMod (N.n ^ 2))ˣ,
      dec N g ((c₁ : ZMod (N.n ^ 2)) * (c₂ : ZMod (N.n ^ 2))) = dec N g c₁ + dec N g c₂) ∧
    (∀ (c : (ZMod (N.n ^ 2))ˣ) (k : ℕ), dec N g ((c : ZMod (N.n ^ 2)) ^ k) = k * dec N g c) ∧
    (∀ (c : (ZMod (N.n ^ 2))ˣ) (r : (ZMod N.n)ˣ),
      dec N g ((c : ZMod (N.n ^ 2)) * liftU 2 r ^ N.n) = dec N g c) ∧
    (∀ g' : ZMod (N.n ^ 2), ValidBase N g' → ∀ c : (ZMod (N.n ^ 2))ˣ,
      dec N g c = dec N g' c * dec N g g') := by
  refine ⟨fun c₁ c₂ => ?_, fun c k => ?_, fun c r => ?_, fun g' hg' c => ?_⟩
  · rw [dec_eq, dec_eq, dec_eq, ell_mul N _ _ c₁.isUnit c₂.isUnit]; ring
  · rw [dec_eq, dec_eq, ell_pow N _ c.isUnit]; ring
  · rw [dec_eq, dec_eq, ell_mul N _ _ c.isUnit ((liftU_isUnit N 2 r).pow _), ell_liftU, add_zero]
  · rw [dec_eq, dec_eq, dec_eq]
    have := ell_inv N g' hg'
    linear_combination (-(ell N c * (ell N g)⁻¹)) * this

lemma lam_isUnit : IsUnit (N.lam : ZMod N.n) :=
  (ZMod.isUnit_iff_coprime _ _).2 N.coprime_lam.symm

lemma validBase_one_add : ValidBase N (1 + (N.n : ZMod (N.n ^ 2))) := by
  refine ⟨one_add_isUnit N, ?_⟩
  rw [← ZMod.isUnit_iff_coprime]
  have := ell_one_add N
  unfold ell at this
  rw [this]; exact lam_isUnit N

lemma card_units_sq :
    Fintype.card (ZMod (N.n ^ 2))ˣ = N.n * Nat.totient N.n := by
  rw [ZMod.card_units_eq_totient, N.n_def, mul_pow,
    Nat.totient_mul (Nat.Coprime.pow 2 2 N.pq_coprime),
    Nat.totient_mul N.pq_coprime, Nat.totient_prime_pow N.hp (by norm_num),
    Nat.totient_prime_pow N.hq (by norm_num), Nat.totient_prime N.hp, Nat.totient_prime N.hq]
  ring

/-- `x ↦ x ^ n` is injective on `(ZMod n)ˣ`. -/
lemma pow_n_injective : Function.Injective (fun x : (ZMod N.n)ˣ => x ^ N.n) := by
  have h : (Nat.card (ZMod N.n)ˣ).Coprime N.n := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    exact N.n_coprime_phi.symm
  exact (powCoprime h).injective

lemma toModN_one_add : toModN N.n 1 (1 + (N.n : ZMod (N.n ^ (1 + 1)))) = 1 := by
  simp [map_add, toModN_natCast]

theorem enc_bijective_iff' (g : ZMod (N.n ^ 2)) (hg : IsUnit g) :
    (∀ (m : ZMod N.n) (r : (ZMod N.n)ˣ), IsUnit (enc N g m r)) ∧
    ((∀ c : (ZMod (N.n ^ 2))ˣ, ∃! x : ZMod N.n × (ZMod N.n)ˣ, enc N g x.1 x.2 = c) ↔
      ValidBase N g) := by
  refine ⟨enc_isUnit N g hg, ?_, ?_⟩
  · intro h
    refine ⟨hg, ?_⟩
    obtain ⟨x, hx, -⟩ := h (one_add_isUnit N).unit
    have e := congrArg (ell N) hx
    rw [ell_enc N g hg, IsUnit.unit_spec, ell_one_add] at e
    have hu : IsUnit (x.1 * ell N g) := by rw [e]; exact lam_isUnit N
    have : IsUnit (ell N g) := isUnit_of_mul_isUnit_right hu
    unfold ell at this
    exact (ZMod.isUnit_iff_coprime _ _).1 this
  · intro hv
    let F : ZMod N.n × (ZMod N.n)ˣ → (ZMod (N.n ^ 2))ˣ :=
      fun x => (enc_isUnit N g hg x.1 x.2).unit
    have hF : ∀ x, (F x : ZMod (N.n ^ 2)) = enc N g x.1 x.2 := fun x => IsUnit.unit_spec _
    have hinj : Function.Injective F := by
      rintro ⟨m₁, r₁⟩ ⟨m₂, r₂⟩ h
      have h' : enc N g m₁ r₁ = enc N g m₂ r₂ := by
        have := congrArg Units.val h
        rwa [hF, hF] at this
      have hm : m₁ = m₂ := by
        have e := congrArg (ell N) h'
        rw [ell_enc N g hg, ell_enc N g hg] at e
        have := congrArg (· * (ell N g)⁻¹) e
        simp only [mul_assoc, ell_inv N g hv, mul_one] at this
        exact this
      subst hm
      have hr : liftU 2 r₁ ^ N.n = (liftU 2 r₂ ^ N.n : ZMod (N.n ^ 2)) := by
        unfold enc at h'
        exact (hg.pow _).mul_left_cancel h'
      have hr' := congrArg (toModN N.n 1) hr
      simp only [map_pow] at hr'
      rw [toModN_liftU, toModN_liftU] at hr'
      have : r₁ ^ N.n = r₂ ^ N.n := Units.ext (by push_cast; exact hr')
      rw [pow_n_injective N this]
    have hbij : Function.Bijective F := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨hinj, ?_⟩
      rw [card_units_sq, Fintype.card_prod, ZMod.card, ZMod.card_units_eq_totient]
    intro c
    obtain ⟨x, hx⟩ := hbij.2 c
    have hx' : enc N g x.1 x.2 = c := by rw [← hF, hx]
    refine ⟨x, hx', fun y hy => hbij.1 ?_⟩
    apply Units.ext; rw [hF, hF, hx']; exact hy

end CityPaillier

-- ===== DJ =====
namespace CityPaillier

variable (N : Modulus)

lemma Modulus.vp_n : padicValNat N.p N.n = 1 := by
  have := Fact.mk N.hp
  rw [N.n_def, padicValNat.mul N.hp.ne_zero N.hq.ne_zero, padicValNat_self,
    padicValNat.eq_zero_of_not_dvd]
  intro h; exact N.hpq ((Nat.prime_dvd_prime_iff_eq N.hp N.hq).1 h)

lemma Modulus.vq_n : padicValNat N.q N.n = 1 := by
  have := Fact.mk N.hq
  rw [N.n_def, padicValNat.mul N.hp.ne_zero N.hq.ne_zero, padicValNat_self,
    padicValNat.eq_zero_of_not_dvd]
  · intro h; exact N.hpq ((Nat.prime_dvd_prime_iff_eq N.hq N.hp).1 h).symm

/-- LTE for one prime factor. -/
lemma lte_prime (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ N.n)
    (hv : padicValNat r N.n = 1) (s x : ℕ) (hx : x ≠ 0) :
    r ^ (s + 1) ∣ (1 + N.n) ^ x - 1 ↔ r ^ s ∣ x := by
  have := Fact.mk hr
  have hn := N.n_ge
  have hA : (1 + N.n) ^ x - 1 ≠ 0 := by
    have : 1 + N.n ≤ (1 + N.n) ^ x := Nat.le_self_pow hx _
    omega
  have hv' : padicValNat r ((1 + N.n) ^ x - 1 ^ x) = padicValNat r (1 + N.n - 1) + padicValNat r x :=
    padicValNat.pow_sub_pow (hr.odd_of_ne_two hr2) (by omega) (by simpa using hrn)
      (by
        intro h
        have : r ∣ 1 := (Nat.dvd_add_right hrn).1 (by rwa [add_comm] at h)
        exact hr.one_lt.ne' (Nat.dvd_one.1 this)) hx
  rw [one_pow, Nat.add_sub_cancel_left, hv] at hv'
  rw [padicValNat_dvd_iff_le hA, padicValNat_dvd_iff_le hx, hv']
  omega

lemma coprime_dvd_iff (a b k : ℕ) (h : Nat.Coprime a b) : a * b ∣ k ↔ a ∣ k ∧ b ∣ k :=
  ⟨fun hd => ⟨dvd_trans (dvd_mul_right _ _) hd, dvd_trans (dvd_mul_left _ _) hd⟩,
   fun ⟨h1, h2⟩ => h.mul_dvd_of_dvd_of_dvd h1 h2⟩

lemma one_add_pow_eq_one_iff (s x : ℕ) :
    (1 + (N.n : ZMod (N.n ^ (s + 1)))) ^ x = 1 ↔ N.n ^ s ∣ x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have hx0 : x ≠ 0 := hx.ne'
  have h1 : 1 ≤ (1 + N.n) ^ x := Nat.one_le_pow _ _ (by omega)
  have e : (1 + (N.n : ZMod (N.n ^ (s + 1)))) ^ x = (((1 + N.n) ^ x - 1 : ℕ) : ZMod _) + 1 := by
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [e, add_eq_right, ZMod.natCast_eq_zero_iff]
  rw [N.n_def, mul_pow, mul_pow, coprime_dvd_iff _ _ _ (Nat.Coprime.pow _ _ N.pq_coprime),
    coprime_dvd_iff _ _ _ (Nat.Coprime.pow _ _ N.pq_coprime)]
  rw [← N.n_def, lte_prime N N.p N.hp N.p_odd (dvd_mul_right _ _) N.vp_n s x hx0,
    lte_prime N N.q N.hq N.q_odd (dvd_mul_left _ _) N.vq_n s x hx0]

lemma orderOf_one_add (s : ℕ) : orderOf (1 + (N.n : ZMod (N.n ^ (s + 1)))) = N.n ^ s := by
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one ((one_add_pow_eq_one_iff N s _).2 dvd_rfl)
  · exact (one_add_pow_eq_one_iff N s _).1 (pow_orderOf_eq_one _)

theorem one_add_n' :
    (∀ x : ℕ, (1 + (N.n : ZMod (N.n ^ 2))) ^ x = 1 + (x : ZMod (N.n ^ 2)) * N.n) ∧
    (∀ s : ℕ, orderOf (1 + (N.n : ZMod (N.n ^ (s + 1)))) = N.n ^ s) ∧
    ValidBase N (1 + (N.n : ZMod (N.n ^ 2))) :=
  ⟨one_add_pow N, orderOf_one_add N, validBase_one_add N⟩

lemma one_add_isUnit' (s : ℕ) : IsUnit (1 + (N.n : ZMod (N.n ^ (s + 1)))) :=
  IsUnit.of_pow_eq_one ((one_add_pow_eq_one_iff N s _).2 dvd_rfl)
    (pow_ne_zero _ N.n_pos.ne')

lemma one_add_pow_mod (s a : ℕ) :
    (1 + (N.n : ZMod (N.n ^ (s + 1)))) ^ (a % N.n ^ s) = (1 + (N.n : ZMod (N.n ^ (s + 1)))) ^ a := by
  rw [← orderOf_one_add N s, pow_mod_orderOf]

lemma djEnc_isUnit (s : ℕ) (m : ZMod (N.n ^ s)) (r : (ZMod N.n)ˣ) : IsUnit (djEnc N s m r) :=
  ((one_add_isUnit' N s).pow _).mul ((liftU_isUnit N (s + 1) r).pow _)

lemma card_units_pow (s : ℕ) :
    Fintype.card (ZMod (N.n ^ (s + 1)))ˣ = N.n ^ s * Nat.totient N.n := by
  rw [ZMod.card_units_eq_totient, N.n_def, mul_pow,
    Nat.totient_mul (Nat.Coprime.pow _ _ N.pq_coprime),
    Nat.totient_mul N.pq_coprime, Nat.totient_prime_pow N.hp (by omega),
    Nat.totient_prime_pow N.hq (by omega), Nat.totient_prime N.hp, Nat.totient_prime N.hq]
  simp only [Nat.add_sub_cancel]
  ring

lemma pow_n_pow_injective (s : ℕ) : Function.Injective (fun x : (ZMod N.n)ˣ => x ^ (N.n ^ s)) := by
  have h : (Nat.card (ZMod N.n)ˣ).Coprime (N.n ^ s) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    exact (Nat.Coprime.pow_left s N.n_coprime_phi).symm
  exact (powCoprime h).injective

lemma toModN_one_add' (s : ℕ) : toModN N.n s (1 + (N.n : ZMod (N.n ^ (s + 1)))) = 1 := by
  rw [map_add, map_one, toModN_natCast, ZMod.natCast_self, add_zero]

theorem dj_bijective' (s : ℕ) :
    (∀ (m : ZMod (N.n ^ s)) (r : (ZMod N.n)ˣ), IsUnit (djEnc N s m r)) ∧
    (∀ c : (ZMod (N.n ^ (s + 1)))ˣ,
      ∃! x : ZMod (N.n ^ s) × (ZMod N.n)ˣ, djEnc N s x.1 x.2 = c) ∧
    (∀ (m₁ m₂ : ZMod (N.n ^ s)) (r₁ r₂ : (ZMod N.n)ˣ),
      djEnc N s (m₁ + m₂) (r₁ * r₂) = djEnc N s m₁ r₁ * djEnc N s m₂ r₂) := by
  refine ⟨djEnc_isUnit N s, ?_, ?_⟩
  · let F : ZMod (N.n ^ s) × (ZMod N.n)ˣ → (ZMod (N.n ^ (s + 1)))ˣ :=
      fun x => (djEnc_isUnit N s x.1 x.2).unit
    have hF : ∀ x, (F x : ZMod (N.n ^ (s + 1))) = djEnc N s x.1 x.2 := fun x => IsUnit.unit_spec _
    have hinj : Function.Injective F := by
      rintro ⟨m₁, r₁⟩ ⟨m₂, r₂⟩ h
      have h' : djEnc N s m₁ r₁ = djEnc N s m₂ r₂ := by
        have := congrArg Units.val h
        rwa [hF, hF] at this
      have hr : r₁ = r₂ := by
        have h2 := congrArg (toModN N.n s) h'
        unfold djEnc at h2
        simp only [map_mul, map_pow, toModN_one_add', one_pow, one_mul, toModN_liftU] at h2
        exact pow_n_pow_injective N s (Units.ext (by push_cast; exact h2))
      subst hr
      unfold djEnc at h'
      have h3 := ((liftU_isUnit N (s + 1) r₁).pow (N.n ^ s)).mul_right_cancel h'
      have hm : m₁.val = m₂.val := by
        rw [← one_add_pow_mod N s m₁.val, ← one_add_pow_mod N s m₂.val] at h3
        have u := (one_add_isUnit' N s)
        have h4 : (u.unit) ^ (m₁.val % N.n ^ s) = u.unit ^ (m₂.val % N.n ^ s) := by
          apply Units.ext; push_cast; rw [IsUnit.unit_spec]; exact h3
        rw [pow_eq_pow_iff_modEq, ← orderOf_units, IsUnit.unit_spec, orderOf_one_add] at h4
        have := Nat.mod_mod_of_dvd m₁.val (dvd_refl (N.n ^ s))
        rw [Nat.ModEq, Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt (ZMod.val_lt m₁),
          Nat.mod_eq_of_lt (ZMod.val_lt m₂)] at h4
        exact h4
      rw [ZMod.val_injective _ hm]
    have hbij : Function.Bijective F := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨hinj, ?_⟩
      rw [card_units_pow, Fintype.card_prod, ZMod.card, ZMod.card_units_eq_totient]
    intro c
    obtain ⟨x, hx⟩ := hbij.2 c
    have hx' : djEnc N s x.1 x.2 = c := by rw [← hF, hx]
    refine ⟨x, hx', fun y hy => hbij.1 ?_⟩
    apply Units.ext; rw [hF, hF, hx']; exact hy
  · intro m₁ m₂ r₁ r₂
    unfold djEnc
    have e1 : (1 + (N.n : ZMod (N.n ^ (s + 1)))) ^ (m₁ + m₂).val =
        (1 + (N.n : ZMod (N.n ^ (s + 1)))) ^ m₁.val * (1 + (N.n : ZMod (N.n ^ (s + 1)))) ^ m₂.val := by
      rw [ZMod.val_add, one_add_pow_mod, pow_add (1 + (N.n : ZMod (N.n ^ (s + 1))))]
    have e2 : liftU (s + 1) (r₁ * r₂) ^ N.n ^ s =
        (liftU (s + 1) r₁ * liftU (s + 1) r₂ : ZMod (N.n ^ (s + 1))) ^ N.n ^ s := by
      apply pow_n_pow_congr
      rw [map_mul, toModN_liftU, toModN_liftU, toModN_liftU]; push_cast; rfl
    rw [e1, e2, mul_pow]; ring

end CityPaillier

-- ===== Class =====
namespace CityPaillier

variable (N : Modulus)

lemma L_one_add2 (S : ℕ) :
    ((Lfun N.n ((1 + (N.n : ZMod (N.n ^ 2)) * S : ZMod (N.n ^ 2))).val : ℕ) : ZMod N.n) = S := by
  have := L_one_add N 1 S
  rw [ZMod.natCast_eq_natCast_iff, pow_one] at this
  rwa [ZMod.natCast_eq_natCast_iff]

lemma toModN_val (k : ℕ) (w : ZMod (N.n ^ (k + 1))) : ((w.val : ℕ) : ZMod N.n) = toModN N.n k w := by
  rw [← toModN_natCast, ZMod.natCast_zmod_val]

lemma classRed_ok (I : RootAdv N.n) (ω : I.Ω) (m : ZMod N.n) (r : (ZMod N.n)ˣ)
    (h : (I.run ω ((r : ZMod N.n) ^ N.n)) ^ N.n = (r : ZMod N.n) ^ N.n) :
    (classRed I).run ω (enc N (1 + (N.n : ZMod (N.n ^ 2))) m r) = m := by
  have hw : ((enc N (1 + (N.n : ZMod (N.n ^ 2))) m r).val : ZMod N.n) = (r : ZMod N.n) ^ N.n := by
    rw [toModN_val N 1]
    unfold enc
    rw [map_mul, map_pow, map_pow, toModN_one_add, one_pow, one_mul, toModN_liftU]
  set y := I.run ω ((r : ZMod N.n) ^ N.n) with hy
  have hyu : IsUnit y := by
    have : IsUnit (y ^ N.n) := by rw [h]; exact r.isUnit.pow _
    exact (isUnit_pow_iff N.n_pos.ne').1 this
  have hyr : y = r := by
    have : hyu.unit ^ N.n = r ^ N.n := Units.ext (by push_cast; rw [IsUnit.unit_spec]; exact h)
    have := pow_n_injective N this
    rw [← IsUnit.unit_spec hyu, this]
  show (Lfun N.n (enc N (1 + (N.n : ZMod (N.n ^ 2))) m r *
      (((I.run ω (((enc N (1 + (N.n : ZMod (N.n ^ 2))) m r).val : ℕ) : ZMod N.n)).val : ZMod (N.n ^ 2)) ^ N.n)⁻¹).val : ZMod N.n) = m
  rw [hw, ← hy, hyr]
  have hl : ((((r : ZMod N.n)).val : ZMod (N.n ^ 2))) = liftU 2 r := rfl
  rw [hl]
  unfold enc
  have hu : IsUnit (liftU 2 r ^ N.n : ZMod (N.n ^ 2)) := (liftU_isUnit N 2 r).pow _
  rw [mul_assoc, ZMod.mul_inv_of_unit _ hu, mul_one, one_add_pow, mul_comm]
  rw [L_one_add2, ZMod.natCast_zmod_val]

theorem class_rsa' (I : RootAdv N.n) :
    advRoot N I ≤ advClass N (1 + (N.n : ZMod (N.n ^ 2))) (classRed I) := by
  classical
  unfold advRoot advClass prob
  set SR := Finset.univ.filter (fun w : I.Ω × (ZMod N.n)ˣ =>
    (I.run w.1 ((w.2 : ZMod N.n) ^ N.n)) ^ N.n = (w.2 : ZMod N.n) ^ N.n)
  set SC := Finset.univ.filter (fun w : (classRed I).Ω × ZMod N.n × (ZMod N.n)ˣ =>
    (classRed I).run w.1 (enc N (1 + (N.n : ZMod (N.n ^ 2))) w.2.1 w.2.2) = w.2.1)
  have hcard : SR.card * N.n ≤ SC.card := by
    have : (SR ×ˢ (Finset.univ : Finset (ZMod N.n))).card ≤ SC.card := by
      apply Finset.card_le_card_of_injOn (fun x => (x.1.1, x.2, x.1.2))
      · intro x hx
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, SR, Finset.mem_filter] at hx
        simp only [Finset.mem_coe, SC, Finset.mem_filter, Finset.mem_univ, true_and]
        exact classRed_ok N I x.1.1 x.2 x.1.2 hx.1.2
      · rintro ⟨⟨a, b⟩, c⟩ _ ⟨⟨a', b'⟩, c'⟩ _ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rfl
    simpa [Finset.card_product, ZMod.card] using this
  have hΩ : (Fintype.card (classRed I).Ω) = Fintype.card I.Ω := rfl
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, hΩ]
  have h1 : (0 : ℝ) < Fintype.card I.Ω := by exact_mod_cast Fintype.card_pos
  have h2 : (0 : ℝ) < Fintype.card (ZMod N.n)ˣ := by exact_mod_cast Fintype.card_pos
  have h3 : (0 : ℝ) < N.n := by exact_mod_cast N.n_pos
  have key : ∀ a b : ℝ, a * N.n ≤ b →
      a / ((Fintype.card I.Ω * Fintype.card (ZMod N.n)ˣ : ℕ) : ℝ) ≤
        b / ((Fintype.card I.Ω * (N.n * Fintype.card (ZMod N.n)ˣ) : ℕ) : ℝ) := by
    intro a b hab
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hab (le_of_lt (mul_pos h1 h2))
    nlinarith
  apply key
  have : (SR.card : ℝ) * N.n ≤ SC.card := by exact_mod_cast hcard
  convert this using 3
  all_goals (simp only [SR, SC]; congr!)

end CityPaillier

-- ===== CPA =====
namespace CityPaillier

variable (N : Modulus)

lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = (∑ x, if E x then (1 : ℝ) else 0) / Fintype.card Ω := by
  unfold prob
  congr 1
  rw [Finset.card_filter]; push_cast
  congr 1

lemma sum_bool_split {U : Type*} [Fintype U] (G : U → Bool) :
    (∑ b : Bool, ∑ u : U, if G u = b then (1 : ℝ) else 0) = Fintype.card U := by
  rw [Finset.sum_comm]
  simp only [Fintype.sum_bool]
  rw [← Finset.card_univ, Finset.card_eq_sum_ones]; push_cast
  apply Finset.sum_congr rfl
  intro u _
  cases G u <;> simp

lemma sum_red {U : Type*} [Fintype U] (g : ZMod (N.n ^ 2)) (A : CPAAdv N.n)
    (f : (cpaRed g A).Ω × U → ℝ) :
    (∑ x, f x) = ∑ ω : A.Ω, ∑ b : Bool, ∑ u : U, f ((ω, b), u) := by
  rw [Fintype.sum_prod_type]
  exact Fintype.sum_prod_type (fun x : A.Ω × Bool => ∑ u : U, f (x, u))

lemma card_red {U : Type*} [Fintype U] (g : ZMod (N.n ^ 2)) (A : CPAAdv N.n) :
    Fintype.card ((cpaRed g A).Ω × U) = Fintype.card A.Ω * 2 * Fintype.card U := by
  show Fintype.card ((A.Ω × Bool) × U) = _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]

theorem dcr_cpa' (g : ZMod (N.n ^ 2)) (hg : IsUnit g) (A : CPAAdv N.n) :
    advCPA N g A = 2 * advDCR N (cpaRed g A) := by
  classical
  have h1 : (0 : ℝ) < Fintype.card A.Ω := by exact_mod_cast Fintype.card_pos
  -- real side
  have hreal : prob (fun w : (cpaRed g A).Ω × (ZMod N.n)ˣ =>
      (cpaRed g A).guess w.1 (liftU 2 w.2 ^ N.n) = true) = prob (cpaWins N g A) := by
    rw [prob_eq_sum, prob_eq_sum, sum_red N g A, card_red N g A, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_bool, Fintype.sum_prod_type]
    congr 1
    · apply Finset.sum_congr rfl; intro ω _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro r _
      simp only [cpaRed, cpaWins, enc, decide_eq_true_eq]
    · push_cast; ring
  -- random side
  have hrand : prob (fun w : (cpaRed g A).Ω × (ZMod (N.n ^ 2))ˣ =>
      (cpaRed g A).guess w.1 (w.2 : ZMod (N.n ^ 2)) = true) = 1 / 2 := by
    rw [prob_eq_sum, sum_red N g A, card_red N g A]
    have h2 : (0 : ℝ) < Fintype.card (ZMod (N.n ^ 2))ˣ := by exact_mod_cast Fintype.card_pos
    have hsum : (∑ ω : A.Ω, ∑ b : Bool, ∑ u : (ZMod (N.n ^ 2))ˣ,
        if (cpaRed g A).guess (ω, b) (u : ZMod (N.n ^ 2)) = true then (1 : ℝ) else 0) =
        ∑ ω : A.Ω, (Fintype.card (ZMod (N.n ^ 2))ˣ : ℝ) := by
      apply Finset.sum_congr rfl; intro ω _
      let G : (ZMod (N.n ^ 2))ˣ → Bool := fun u => A.guess ω g (u : ZMod (N.n ^ 2))
      have hb : ∀ b : Bool, (∑ u : (ZMod (N.n ^ 2))ˣ,
          if (cpaRed g A).guess (ω, b) (u : ZMod (N.n ^ 2)) = true then (1 : ℝ) else 0) =
          ∑ u : (ZMod (N.n ^ 2))ˣ, if G u = b then (1 : ℝ) else 0 := by
        intro b
        let c : (ZMod (N.n ^ 2))ˣ :=
          (hg.pow (if b then (A.choose ω g).2 else (A.choose ω g).1).val).unit
        rw [← Equiv.sum_comp (Equiv.mulLeft c⁻¹)]
        apply Finset.sum_congr rfl; intro u _
        have hc : (g ^ (if b then (A.choose ω g).2 else (A.choose ω g).1).val : ZMod (N.n ^ 2)) *
            ((c⁻¹ * u : (ZMod (N.n ^ 2))ˣ) : ZMod (N.n ^ 2)) = u := by
          rw [show (g ^ (if b then (A.choose ω g).2 else (A.choose ω g).1).val : ZMod (N.n ^ 2))
            = (c : ZMod (N.n ^ 2)) from (IsUnit.unit_spec _).symm, ← Units.val_mul, ← mul_assoc,
            mul_inv_cancel, one_mul]
        simp only [cpaRed, G, decide_eq_true_eq, Equiv.coe_mulLeft]
        rw [hc]
      simp only [hb]
      exact sum_bool_split G
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    rw [div_eq_iff (by positivity)]; ring
  unfold advCPA advDCR
  rw [hreal, hrand]
  rw [show 2 * prob (cpaWins N g A) - 1 = 2 * (prob (cpaWins N g A) - 1 / 2) by ring, abs_mul]
  norm_num

end CityPaillier

-- ===== Extract =====
namespace CityPaillier

open Polynomial

variable (N : Modulus)

/-- Falling product `i (i - 1) ⋯ (i - k + 1)`. -/
noncomputable def P (k : ℕ) (i : ℤ) : ℤ := (descPochhammer ℤ k).eval i

lemma P_succ (k : ℕ) (i : ℤ) : P (k + 1) i = P k i * (i - k) := by
  simp [P, descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast]

lemma P_one (i : ℤ) : P 1 i = i := by simp [P, descPochhammer_one]

lemma P_nat (k x : ℕ) : P k x = (x.descFactorial k : ℤ) := by
  simp [P, descPochhammer_eval_eq_descFactorial]

lemma P_modEq (k : ℕ) (i x M : ℤ) (h : i ≡ x [ZMOD M]) : P k i ≡ P k x [ZMOD M] := by
  induction k with
  | zero => simp [P]
  | succ k ih => rw [P_succ, P_succ]; exact ih.mul (h.sub (Int.ModEq.refl _))

lemma fact_coprime (j k : ℕ) (hk : k < N.p ∧ k < N.q) : Nat.Coprime k.factorial (N.n ^ j) := by
  apply Nat.Coprime.pow_right
  rw [N.n_def]
  apply Nat.Coprime.mul_right
  · exact ((Nat.Prime.coprime_iff_not_dvd N.hp).2 (by rw [N.hp.dvd_factorial]; omega)).symm
  · exact ((Nat.Prime.coprime_iff_not_dvd N.hq).2 (by rw [N.hq.dvd_factorial]; omega)).symm

/-- The correction term of the inner loop equals `C(x, k) n ^ (k - 1)`. -/
lemma term_eq (j k x : ℕ) (i : ℤ) (hk2 : 2 ≤ k) (hk : k < N.p ∧ k < N.q)
    (hi : i ≡ x [ZMOD ((N.n ^ (j - 1) : ℕ) : ℤ)]) :
    (P k i : ZMod (N.n ^ j)) * (N.n : ZMod (N.n ^ j)) ^ (k - 1) *
      ((k.factorial : ZMod (N.n ^ j)))⁻¹ = (x.choose k : ZMod (N.n ^ j)) * (N.n : ZMod (N.n ^ j)) ^ (k - 1) := by
  have h1 : (P k i : ZMod (N.n ^ j)) * (N.n : ZMod (N.n ^ j)) ^ (k - 1) =
      (P k x : ZMod (N.n ^ j)) * (N.n : ZMod (N.n ^ j)) ^ (k - 1) := by
    rw [← sub_eq_zero, ← sub_mul]
    have hd := (P_modEq k i x _ hi).symm.dvd
    have : (((P k i - P k x) * (N.n : ℤ) ^ (k - 1) : ℤ) : ZMod (N.n ^ j)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      rcases j with _ | j
      · simp
      · have e : ((N.n ^ (j + 1) : ℕ) : ℤ) = ((N.n ^ j : ℕ) : ℤ) * (N.n : ℤ) := by push_cast; ring
        rw [e]
        apply mul_dvd_mul
        · have : ((N.n ^ (j + 1 - 1) : ℕ) : ℤ) ∣ P k i - P k x := by
            exact hd
          simpa using this
        · exact dvd_pow_self _ (by omega)
    push_cast at this; exact this
  rw [h1, P_nat, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have := ZMod.coe_mul_inv_eq_one _ (fact_coprime N j k hk)
  linear_combination ((x.choose k : ZMod (N.n ^ j)) * (N.n : ZMod (N.n ^ j)) ^ (k - 1)) * this

/-- Invariant of the inner loop. -/
lemma inner_inv (j : ℕ) (i L0 : ℤ) (K : ℕ) :
    let st := ((List.range K).map (· + 2)).foldl (fun st k => djStep N.n j k st) (i, L0, i)
    st.1 = i - K ∧ (st.2.2 : ZMod (N.n ^ j)) = P (K + 1) i ∧
      (st.2.1 : ZMod (N.n ^ j)) = L0 - ∑ t ∈ Finset.range K,
        (P (t + 2) i : ZMod (N.n ^ j)) * (N.n : ZMod (N.n ^ j)) ^ (t + 1) *
          (((t + 2).factorial : ZMod (N.n ^ j)))⁻¹ := by
  induction K with
  | zero => simp [P_one]
  | succ K ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]
    set st := ((List.range K).map (· + 2)).foldl (fun st k => djStep N.n j k st) (i, L0, i)
    unfold djStep
    simp only
    refine ⟨by rw [h1]; push_cast; ring, ?_, ?_⟩
    · rw [ZMod.intCast_mod, Int.cast_mul, h2, h1,
        show P (K + 1 + 1) i = P (K + 1) i * (i - ((K + 1 : ℕ) : ℤ)) from P_succ (K + 1) i]
      push_cast; ring
    · rw [ZMod.intCast_mod, Int.cast_sub, h3, Int.cast_mul, Int.cast_mul, ZMod.intCast_mod,
        Int.cast_mul, h2, h1, Finset.sum_range_succ,
        show P (K + 2) i = P (K + 1) i * (i - ((K + 1 : ℕ) : ℤ)) from P_succ (K + 1) i]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring

lemma one_add_pow_nat (x : ℕ) :
    (1 + N.n) ^ x = 1 + N.n * ∑ t ∈ Finset.range x, x.choose (t + 1) * N.n ^ t := by
  rw [add_comm, add_pow, Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl; intro t _
  simp only [Nat.cast_id]; ring

lemma S_mod (x j : ℕ) :
    ((∑ t ∈ Finset.range x, x.choose (t + 1) * N.n ^ t : ℕ) : ZMod (N.n ^ j)) =
      ∑ t ∈ Finset.range j, (x.choose (t + 1) : ZMod (N.n ^ j)) * (N.n : ZMod (N.n ^ j)) ^ t := by
  have hA : (∑ t ∈ Finset.range (x + j), x.choose (t + 1) * N.n ^ t) =
      ∑ t ∈ Finset.range x, x.choose (t + 1) * N.n ^ t := by
    rw [Finset.sum_range_add]
    have : ∑ t ∈ Finset.range j, x.choose (x + t + 1) * N.n ^ (x + t) = 0 := by
      apply Finset.sum_eq_zero; intro t _
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    rw [this, add_zero]
  have hB : (∑ t ∈ Finset.range (j + x), (x.choose (t + 1) : ZMod (N.n ^ j)) * (N.n : ZMod (N.n ^ j)) ^ t) =
      ∑ t ∈ Finset.range j, (x.choose (t + 1) : ZMod (N.n ^ j)) * (N.n : ZMod (N.n ^ j)) ^ t := by
    rw [Finset.sum_range_add]
    have : ∑ t ∈ Finset.range x, (x.choose (j + t + 1) : ZMod (N.n ^ j)) *
        (N.n : ZMod (N.n ^ j)) ^ (j + t) = 0 := by
      apply Finset.sum_eq_zero; intro t _
      rw [pow_add, ← Nat.cast_pow, ZMod.natCast_self]; ring
    rw [this, add_zero]
  rw [← hA, ← hB, add_comm j x]; push_cast; rfl

lemma L0_eq (s j x : ℕ) (hj : j ≤ s) :
    ((Lfun N.n (((1 + (N.n : ZMod (N.n ^ (s + 1)))) ^ x).val % N.n ^ (j + 1)) : ℕ) : ZMod (N.n ^ j)) =
      ∑ t ∈ Finset.range j, (x.choose (t + 1) : ZMod (N.n ^ j)) * (N.n : ZMod (N.n ^ j)) ^ t := by
  have e1 : ((1 + (N.n : ZMod (N.n ^ (s + 1)))) ^ x) = (((1 + N.n) ^ x : ℕ) : ZMod _) := by
    push_cast; rfl
  rw [e1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega)), one_add_pow_nat]
  set S := ∑ t ∈ Finset.range x, x.choose (t + 1) * N.n ^ t
  have e2 : (1 + N.n * S) % N.n ^ (j + 1) =
      ((1 + (N.n : ZMod (N.n ^ (j + 1))) * (S : ZMod (N.n ^ (j + 1))) : ZMod (N.n ^ (j + 1)))).val := by
    rw [← ZMod.val_natCast]; push_cast; rfl
  rw [e2, L_one_add N j S, S_mod]

lemma level_eq (s j x : ℕ) (hs : s < N.p ∧ s < N.q) (hj1 : 1 ≤ j) (hj : j ≤ s) (i : ℤ)
    (hi : i ≡ x [ZMOD ((N.n ^ (j - 1) : ℕ) : ℤ)]) :
    (djLevel N.n (((1 + (N.n : ZMod (N.n ^ (s + 1)))) ^ x).val) j i : ZMod (N.n ^ j)) = x := by
  unfold djLevel
  obtain ⟨-, -, h3⟩ := inner_inv N j i
    (Lfun N.n (((1 + (N.n : ZMod (N.n ^ (s + 1)))) ^ x).val % N.n ^ (j + 1)) : ℤ) (j - 1)
  rw [h3, Int.cast_natCast, L0_eq N s j x hj]
  have hterm : ∀ t ∈ Finset.range (j - 1),
      (P (t + 2) i : ZMod (N.n ^ j)) * (N.n : ZMod (N.n ^ j)) ^ (t + 1) *
        (((t + 2).factorial : ZMod (N.n ^ j)))⁻¹ =
      (x.choose (t + 2) : ZMod (N.n ^ j)) * (N.n : ZMod (N.n ^ j)) ^ (t + 1) := by
    intro t ht
    rw [Finset.mem_range] at ht
    have := term_eq N j (t + 2) x i (by omega) (by omega) hi
    simpa using this
  rw [Finset.sum_congr rfl hterm]
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp

lemma outer_eq (s x : ℕ) (hs : s < N.p ∧ s < N.q) (J : ℕ) (hJ : J ≤ s) :
    ((List.range J).map (· + 1)).foldl
      (fun i j => djLevel N.n (((1 + (N.n : ZMod (N.n ^ (s + 1)))) ^ x).val) j i) (0 : ℤ)
      ≡ x [ZMOD ((N.n ^ J : ℕ) : ℤ)] := by
  induction J with
  | zero => simp [Int.modEq_one]
  | succ J ih =>
    simp only [List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]
    have := level_eq N s (J + 1) x hs (by omega) hJ _ (by simpa using ih (by omega))
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa using this

lemma extract_eq (s x : ℕ) (hs : s < N.p ∧ s < N.q) :
    djExtract N.n s (((1 + (N.n : ZMod (N.n ^ (s + 1)))) ^ x).val) = x := by
  unfold djExtract
  have := outer_eq N s x hs s le_rfl
  rw [← ZMod.intCast_eq_intCast_iff] at this
  simpa using this

theorem dj_correct' (s : ℕ) (hs : s < N.p ∧ s < N.q) (m : ZMod (N.n ^ s))
    (r : (ZMod N.n)ˣ) : djDec N s (djEnc N s m r) = m := by
  have hd : djD N s % N.n ^ s = 1 % N.n ^ s := by
    have hc : Nat.Coprime N.lam (N.n ^ s) := Nat.Coprime.pow_right _ N.coprime_lam.symm
    have : ((djD N s : ℕ) : ZMod (N.n ^ s)) = ((1 : ℕ) : ZMod (N.n ^ s)) := by
      unfold djD; push_cast; rw [ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one _ hc]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this
  have e : (djEnc N s m r) ^ djD N s = (1 + (N.n : ZMod (N.n ^ (s + 1)))) ^ m.val := by
    unfold djEnc
    rw [mul_pow, ← pow_mul, ← pow_mul]
    have h1 : liftU (s + 1) r ^ (N.n ^ s * djD N s) = (1 : ZMod (N.n ^ (s + 1))) := by
      have hl := toModN_pow_lam N s _ (liftU_isUnit N (s + 1) r)
      have h2 := pow_n_pow_congr N s ((liftU (s + 1) r : ZMod (N.n ^ (s + 1))) ^ N.lam) 1
        (by rw [hl, map_one])
      unfold djD
      rw [show N.n ^ s * (N.lam * ((N.lam : ZMod (N.n ^ s))⁻¹).val) =
        N.lam * N.n ^ s * ((N.lam : ZMod (N.n ^ s))⁻¹).val by ring, pow_mul, pow_mul, h2]
      simp
    rw [h1, mul_one, ← one_add_pow_mod N s (m.val * djD N s), ← one_add_pow_mod N s m.val]
    congr 1
    rw [Nat.mul_mod, hd, ← Nat.mul_mod, mul_one]
  unfold djDec
  rw [e, extract_eq N s m.val hs, ZMod.natCast_zmod_val]

end CityPaillier

open CityPaillier in
/-- Solution for `CityPaillier.dec_hom`. -/
theorem solution (N : Modulus) (g : ZMod (N.n ^ 2)) (hg : ValidBase N g) :
    (∀ c₁ c₂ : (ZMod (N.n ^ 2))ˣ,
      dec N g ((c₁ : ZMod (N.n ^ 2)) * (c₂ : ZMod (N.n ^ 2))) = dec N g c₁ + dec N g c₂) ∧
    (∀ (c : (ZMod (N.n ^ 2))ˣ) (k : ℕ), dec N g ((c : ZMod (N.n ^ 2)) ^ k) = k * dec N g c) ∧
    (∀ (c : (ZMod (N.n ^ 2))ˣ) (r : (ZMod N.n)ˣ),
      dec N g ((c : ZMod (N.n ^ 2)) * liftU 2 r ^ N.n) = dec N g c) ∧
    (∀ g' : ZMod (N.n ^ 2), ValidBase N g' → ∀ c : (ZMod (N.n ^ 2))ˣ,
      dec N g c = dec N g' c * dec N g g') := by
  first
  | exact CityPaillier.dec_hom' ..
  | (apply CityPaillier.dec_hom' <;> assumption)
