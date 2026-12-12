-- Prove2me | solution 1 for QuadraticSpectrum.binary_quadratic_sum_squarefree
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T10:57:06.338821+00:00
-- url     : https://prove2.me/submissions/4ce94b9a-e049-4a58-af5b-51081056632c

import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace QuadraticSpectrum

section FieldSums

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem card_square_fiber (hF : ringChar F ≠ 2) (y : F) :
    (Fintype.card {x : F // x ^ 2 = y} : ℤ) = quadraticChar F y + 1 := by
  rw [Fintype.card_subtype]
  simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts hF y

private noncomputable def complexQuadraticChar (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

private theorem square_add_sum_eq_gauss (hF : ringChar F ≠ 2) (ψ : AddChar F ℂ)
    (hψ : ψ ≠ 1) :
    (∑ x : F, ψ (x ^ 2)) = gaussSum (complexQuadraticChar F) ψ := by
  let χ := complexQuadraticChar F
  have hcard (y : F) : (Fintype.card {x : F // x ^ 2 = y} : ℂ) = χ y + 1 := by
    simpa [χ, complexQuadraticChar] using congrArg (Int.castRingHom ℂ)
      (card_square_fiber hF y)
  calc
    (∑ x : F, ψ (x ^ 2)) = ∑ y : F, ∑ x : {x : F // x ^ 2 = y}, ψ y := by
      rw [← Fintype.sum_fiberwise (fun x : F => x ^ 2) (fun x => ψ (x ^ 2))]
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_congr rfl (fun x _ => congrArg ψ x.2)
    _ = ∑ y : F, (χ y + 1) * ψ y := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    _ = gaussSum χ ψ := by
      simp only [add_mul, one_mul, Finset.sum_add_distrib, gaussSum,
        AddChar.sum_eq_zero_of_ne_one hψ, add_zero]

/-- A diagonal binary quadratic sum over an odd finite field. Its value depends
on the quadratic character of the negative determinant. -/
theorem diagonal_binary_add_sum (hF : ringChar F ≠ 2) (d : F) (hd : d ≠ 0)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) :
    (∑ z : F × F, ψ (z.1 ^ 2 + d * z.2 ^ 2)) =
      (quadraticChar F (-d) : ℂ) * Fintype.card F := by
  let χ := complexQuadraticChar F
  have hχQ : χ.IsQuadratic := (quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)
  have hχ₁ : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hF)
  let u := Units.mk0 d hd
  have hψ' : ψ.mulShift d ≠ 1 := hψ hd
  have hψ₁ : ψ ≠ 1 := by simpa using hψ (one_ne_zero : (1 : F) ≠ 0)
  calc
    _ = (∑ x : F, ψ (x ^ 2)) * ∑ y : F, (ψ.mulShift d) (y ^ 2) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      simp only [Finset.mul_sum, AddChar.mulShift_apply, AddChar.map_add_eq_mul]
    _ = gaussSum χ ψ * gaussSum χ (ψ.mulShift u) := by
      rw [square_add_sum_eq_gauss hF ψ hψ₁, square_add_sum_eq_gauss hF _ hψ']
      rfl
    _ = χ d * gaussSum χ ψ ^ 2 := by
      rw [gaussSum_mulShift_eq, hχQ.inv]
      change gaussSum χ ψ * (χ d * gaussSum χ ψ) = _
      ring
    _ = _ := by
      rw [gaussSum_sq hχ₁ hχQ hψ, ← mul_assoc, ← map_mul, mul_neg_one]
      rfl

/-- The zero count of a diagonal binary quadratic over a finite field of odd characteristic. -/
theorem diagonal_binary_zero_count (hF : ringChar F ≠ 2) (d : F) :
    (Fintype.card {z : F × F // z.1 ^ 2 + d * z.2 ^ 2 = 0} : ℤ) =
      (Fintype.card F : ℤ) + ((Fintype.card F : ℤ) - 1) * quadraticChar F (-d) := by
  classical
  let e : {z : F × F // z.1 ^ 2 + d * z.2 ^ 2 = 0} ≃
      Σ y : F, {x : F // x ^ 2 = -d * y ^ 2} :=
    ⟨fun z => ⟨z.1.2, ⟨z.1.1, by
      rw [neg_mul]; exact eq_neg_of_add_eq_zero_left z.2⟩⟩,
      fun ⟨y,x⟩ => ⟨(x.1,y), by simp [x.2, neg_mul]⟩, fun _ => rfl, fun _ => rfl⟩
  have hunit (y : F) : quadraticChar F (y ^ 2) = 1 - if y = 0 then 1 else 0 := by
    by_cases hy : y = 0
    · subst y; simp
    · simp [hy, quadraticChar_sq_one' hy]
  have hsum : ∑ y : F, quadraticChar F (y ^ 2) = (Fintype.card F : ℤ) - 1 := by
    simp_rw [hunit]
    rw [Finset.sum_sub_distrib]
    simp
  calc
    _ = ∑ y : F, (quadraticChar F (-d * y ^ 2) + 1) := by
      rw [Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum]
      exact Finset.sum_congr rfl (fun y _ => card_square_fiber hF _)
    _ = quadraticChar F (-d) * (∑ y : F, quadraticChar F (y ^ 2)) + Fintype.card F := by
      simp only [map_mul, Finset.sum_const, Finset.card_univ, Finset.sum_add_distrib,
        Finset.mul_sum, nsmul_eq_mul, mul_one]
    _ = _ := by rw [hsum]; ring

end FieldSums

section BinaryForm

/-- The binary quadratic form associated with the Eisenstein norm. -/
def form {F : Type*} [CommRing F] (z : F × F) : F :=
  z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2

private def squareCoordinates {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    F × F ≃ F × F where
  toFun z := (2 * z.1 - z.2, z.2)
  invFun z := ((z.1 + z.2) / 2, z.2)
  left_inv := by
    intro z
    refine Prod.ext ?_ rfl
    change (2 * z.1 - z.2 + z.2) / 2 = z.1
    field_simp
    ring
  right_inv := by
    intro z
    refine Prod.ext ?_ rfl
    change 2 * ((z.1 + z.2) / 2) - z.2 = z.1
    field_simp
    ring

private theorem four_mul_form {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (z : F × F) :
    4 * form z = (squareCoordinates h2 z).1 ^ 2 + 3 * (squareCoordinates h2 z).2 ^ 2 := by
  simp only [form, squareCoordinates, Equiv.coe_fn_mk]
  ring

private theorem prime_cast_ne_zero {p r : ℕ} [Fact p.Prime] (hr : r.Prime) (h : p ≠ r) :
    (r : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  intro hd
  rcases (Nat.dvd_prime hr).mp hd with he | he
  · exact (Fact.out : p.Prime).ne_one he
  · exact h he

/-- The quadratic wave of `x²-xy+y²` at a nonzero frequency over an odd prime field. -/
theorem binary_add_sum_prime (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (t : ZMod p) (ht : t ≠ 0) :
    (∑ z : ZMod p × ZMod p, ZMod.stdAddChar (t * form z)) =
      (p : ℂ) * (legendreSym p (-3) : ℂ) := by
  have h2 : (2 : ZMod p) ≠ 0 := prime_cast_ne_zero Nat.prime_two hp2
  have h3 : (3 : ZMod p) ≠ 0 := prime_cast_ne_zero Nat.prime_three hp3
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hc : ringChar (ZMod p) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hp2
  let ψ := ZMod.stdAddChar.mulShift (t / (4 : ZMod p))
  have hψ : ψ.IsPrimitive :=
    AddChar.IsPrimitive.of_ne_one ((ZMod.isPrimitive_stdAddChar p) (div_ne_zero ht h4))
  let e := squareCoordinates h2
  calc
    _ = ∑ z : ZMod p × ZMod p, ψ ((e z).1 ^ 2 + 3 * (e z).2 ^ 2) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [← four_mul_form h2]
      simp only [ψ, AddChar.mulShift_apply]
      congr 1
      field_simp
    _ = ∑ z : ZMod p × ZMod p, ψ (z.1 ^ 2 + 3 * z.2 ^ 2) :=
      e.sum_comp (fun z => ψ (z.1 ^ 2 + 3 * z.2 ^ 2))
    _ = _ := by
      rw [diagonal_binary_add_sum hc 3 h3 ψ hψ, ZMod.card, mul_comm]
      simp only [legendreSym, Int.cast_neg, Int.cast_ofNat]

/-- The number of zero pairs of the Eisenstein norm over an odd prime field. -/
theorem binary_zero_count_prime (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (Fintype.card {z : ZMod p × ZMod p // form z = 0} : ℤ) =
      (p : ℤ) + ((p : ℤ) - 1) * legendreSym p (-3) := by
  classical
  have h2 : (2 : ZMod p) ≠ 0 := prime_cast_ne_zero Nat.prime_two hp2
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hc : ringChar (ZMod p) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hp2
  let e : {z : ZMod p × ZMod p // form z = 0} ≃
      {z : ZMod p × ZMod p // z.1 ^ 2 + 3 * z.2 ^ 2 = 0} :=
    (squareCoordinates h2).subtypeEquiv fun z => by rw [← four_mul_form h2, mul_eq_zero]; simp [h4]
  rw [Fintype.card_congr e, diagonal_binary_zero_count hc, ZMod.card]
  simp only [legendreSym, Int.cast_neg, Int.cast_ofNat]

end BinaryForm

section CRT

private theorem stdAddChar_natCast {n : ℕ} [NeZero n] (k : ℕ) :
    ZMod.stdAddChar (k : ZMod n) =
      Complex.exp (2 * Real.pi * Complex.I * k / n) := by
  exact_mod_cast ZMod.stdAddChar_coe (N := n) (k : ℤ)

private theorem stdAddChar_mul_val {p q : ℕ} [NeZero p] [NeZero q] [NeZero (p * q)]
    (x : ZMod p) :
    ZMod.stdAddChar ((q : ZMod (p * q)) * (x.val : ZMod (p * q))) = ZMod.stdAddChar x := by
  have hx := stdAddChar_natCast (n := p) x.val
  rw [ZMod.natCast_zmod_val x] at hx
  rw [← Nat.cast_mul, stdAddChar_natCast, hx]
  push_cast
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  congr 1
  field_simp

private theorem stdAddChar_mul_val_right {p q : ℕ} [NeZero p] [NeZero q]
    [NeZero (p * q)] (x : ZMod q) :
    ZMod.stdAddChar ((p : ZMod (p * q)) * (x.val : ZMod (p * q))) = ZMod.stdAddChar x := by
  have hx := stdAddChar_natCast (n := q) x.val
  rw [ZMod.natCast_zmod_val x] at hx
  rw [← Nat.cast_mul, stdAddChar_natCast, hx]
  push_cast
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  congr 1
  field_simp

/-- The standard additive character in coprime CRT coordinates. -/
theorem stdAddChar_crt_coprime {p q : ℕ} [NeZero p] [NeZero q] [NeZero (p * q)]
    (h : p.Coprime q) (z : ZMod (p * q)) :
    ZMod.stdAddChar z =
      ZMod.stdAddChar ((ZMod.chineseRemainder h z).1 * (q : ZMod p)⁻¹) *
      ZMod.stdAddChar ((ZMod.chineseRemainder h z).2 * (p : ZMod q)⁻¹) := by
  let e := ZMod.chineseRemainder h
  let u := (e z).1 * (q : ZMod p)⁻¹
  let v := (e z).2 * (p : ZMod q)⁻¹
  change ZMod.stdAddChar z = ZMod.stdAddChar u * ZMod.stdAddChar v
  have hu : (q : ZMod p) * u = (e z).1 := by
    dsimp only [u]
    rw [mul_left_comm, ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime q p).mpr h.symm), mul_one]
  have hv : (p : ZMod q) * v = (e z).2 := by
    dsimp only [v]
    rw [mul_left_comm, ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime p q).mpr h), mul_one]
  have split : (q : ZMod (p * q)) * (u.val : ZMod (p * q)) +
      (p : ZMod (p * q)) * (v.val : ZMod (p * q)) = z := by
    apply e.injective
    simp only [map_add, map_mul, map_natCast]
    apply Prod.ext
    · simp [hu]
    · simp [hv]
  rw [← split, AddChar.map_add_eq_mul, stdAddChar_mul_val, stdAddChar_mul_val_right]

/-- The complete binary quadratic sum at frequency `t` modulo `n`. -/
noncomputable def wave (n : ℕ) [NeZero n] (t : ZMod n) : ℂ :=
  ∑ z : ZMod n × ZMod n, ZMod.stdAddChar (t * form z)

private def pairCRT {p q : ℕ} (h : p.Coprime q) :
    (ZMod (p * q) × ZMod (p * q)) ≃ (ZMod p × ZMod p) × (ZMod q × ZMod q) :=
  ((ZMod.chineseRemainder h).toEquiv.prodCongr (ZMod.chineseRemainder h).toEquiv).trans
    (Equiv.prodProdProdComm _ _ _ _)

private theorem form_pairCRT {p q : ℕ} (h : p.Coprime q) (z : ZMod (p * q) × ZMod (p * q)) :
    (ZMod.chineseRemainder h) (form z) = (form (pairCRT h z).1, form (pairCRT h z).2) := by
  apply Prod.ext <;> simp [form, pairCRT, Equiv.prodProdProdComm, pow_two]

/-- The binary quadratic wave factors over coprime moduli, with the additive
characters rescaled by the inverse of the opposite CRT component. -/
theorem wave_crt {p q : ℕ} [NeZero p] [NeZero q] [NeZero (p * q)]
    (h : p.Coprime q) (a : ZMod (p * q)) :
    wave (p*q) a =
      wave p ((ZMod.chineseRemainder h a).1 * (q : ZMod p)⁻¹) *
      wave q ((ZMod.chineseRemainder h a).2 * (p : ZMod q)⁻¹) := by
  let b := (ZMod.chineseRemainder h a).1 * (q : ZMod p)⁻¹
  let c := (ZMod.chineseRemainder h a).2 * (p : ZMod q)⁻¹
  change wave (p * q) a = wave p b * wave q c
  calc
    _ = ∑ z, (ZMod.stdAddChar (b * form (pairCRT h z).1) *
        ZMod.stdAddChar (c * form (pairCRT h z).2)) := by
      unfold wave
      apply Finset.sum_congr rfl
      intro z _
      rw [stdAddChar_crt_coprime h, map_mul (ZMod.chineseRemainder h), form_pairCRT h]
      simp only [b, c, Prod.fst_mul, Prod.snd_mul]
      congr 2 <;> ring
    _ = ∑ z : (ZMod p × ZMod p) × (ZMod q × ZMod q),
        ZMod.stdAddChar (b * form z.1) * ZMod.stdAddChar (c * form z.2) :=
      (pairCRT h).sum_comp (fun z => ZMod.stdAddChar (b * form z.1) * ZMod.stdAddChar (c * form z.2))
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold wave
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z _
      symm
      apply Finset.mul_sum

end CRT

section Squarefree

private theorem frequency_left_isUnit {p q : ℕ} (h : p.Coprime q)
    {a : ZMod (p * q)} (ha : IsUnit a) :
    IsUnit ((ZMod.chineseRemainder h a).1 * (q : ZMod p)⁻¹) := by
  apply IsUnit.mul
  · exact ha.map ((RingHom.fst (ZMod p) (ZMod q)).comp (ZMod.chineseRemainder h).toRingHom)
  · rw [← ZMod.coe_unitOfCoprime q h.symm, ZMod.inv_coe_unit]
    exact ((ZMod.unitOfCoprime q h.symm)⁻¹).isUnit

private theorem frequency_right_isUnit {p q : ℕ} (h : p.Coprime q)
    {a : ZMod (p * q)} (ha : IsUnit a) :
    IsUnit ((ZMod.chineseRemainder h a).2 * (p : ZMod q)⁻¹) := by
  apply IsUnit.mul
  · exact ha.map ((RingHom.snd (ZMod p) (ZMod q)).comp (ZMod.chineseRemainder h).toRingHom)
  · rw [← ZMod.coe_unitOfCoprime p h, ZMod.inv_coe_unit]
    exact ((ZMod.unitOfCoprime p h)⁻¹).isUnit

/-- At every unit frequency over an odd squarefree modulus coprime to three,
the binary quadratic sum is the modulus times the Jacobi symbol of minus three. -/
theorem wave_eq_jacobi_of_squarefree (n : ℕ) :
    ∀ [NeZero n], Squarefree n → Odd n → (¬ 3 ∣ n) → ∀ t : ZMod n, IsUnit t →
      wave n t = (n : ℂ) * (jacobiSym (-3) n : ℂ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro inst hn hodd h3 t ht
    by_cases h1 : n = 1
    · subst n
      have hz : t = 0 := Subsingleton.elim _ _
      simp [wave, hz, jacobiSym.one_right, AddChar.map_zero_eq_one]
    · obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd h1
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨hpm, _, hm⟩ := Nat.squarefree_mul_iff.mp hn
      have : NeZero m := ⟨hm.ne_zero⟩
      have hml : m < p * m := by
        have hh := Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hm.ne_zero)
        simpa using hh
      have hm3 : ¬3 ∣ m := fun h => h3 (dvd_mul_of_dvd_right h p)
      rw [Nat.odd_mul] at hodd
      have hp2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd (2 : ℕ)) hodd.1
      have hp3 : p ≠ 3 := by rintro rfl; exact h3 (dvd_mul_right _ _)
      have hleft := frequency_left_isUnit hpm ht
      have hright := frequency_right_isUnit hpm ht
      rw [wave_crt hpm]
      rw [ih m hml hm hodd.2 hm3 _ hright]
      rw [wave, binary_add_sum_prime p hp2 hp3 _ hleft.ne_zero,
        jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mul_right, Nat.cast_mul, Int.cast_mul]
      ring

end Squarefree

end QuadraticSpectrum

theorem solution (n : ℕ) [NeZero n] (hn : Squarefree n) (hodd : Odd n)
    (h3 : ¬ 3 ∣ n) (t : ZMod n) (ht : IsUnit t) :
    (∑ z : ZMod n × ZMod n, ZMod.stdAddChar (t * (z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2))) =
      (n : ℂ) * (jacobiSym (-3) n : ℂ) :=
  QuadraticSpectrum.wave_eq_jacobi_of_squarefree n hn hodd h3 t ht
