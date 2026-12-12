-- Prove2me | solution 1 for QuadraticTorusTorsion.card_quadratic_norm_torsion
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T12:54:25.158253+00:00
-- url     : https://prove2.me/submissions/46bdcee9-134b-4ad8-81f0-63022f1218fe

import Mathlib

namespace QuadraticTorusTorsion

private theorem gcd_prime_pow {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (k : ℕ) :
    n.gcd (p ^ k) = p ^ min k (n.factorization p) := by
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right n (p ^ k))
  have hfactor := congrArg (fun a : ℕ => a.factorization p) hj
  change (n.gcd (p ^ k)).factorization p = (p ^ j).factorization p at hfactor
  rw [Nat.factorization_gcd hn (pow_ne_zero k hp.ne_zero), Finsupp.inf_apply,
    Nat.factorization_pow_self hp, Nat.factorization_pow_self hp] at hfactor
  rw [hj, ← hfactor, inf_comm]

/-- A prime-power map on a finite cyclic group has an explicit kernel size. -/
private theorem card_prime_power_torsion (G : Type*) [CommGroup G] [Finite G] [IsCyclic G]
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.card {x : G // x ^ (p ^ k) = 1} =
      p ^ min k ((Nat.card G).factorization p) := by
  change Nat.card (powMonoidHom (p ^ k) : G →* G).ker = _
  rw [IsCyclic.card_powMonoidHom_ker, gcd_prime_pow Nat.card_pos.ne' hp]

private theorem card_ker_mul_card_of_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) :
    Nat.card f.ker * Nat.card H = Nat.card G := by
  rw [← f.ker.card_mul_index, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr hf, Nat.card_congr Subgroup.topEquiv.toEquiv]

/-- The norm-one group of a quadratic finite-field extension has order `|K| + 1`. -/
private theorem card_field_norm_one (K L : Type*) [Field K] [Field L] [Fintype K] [Fintype L]
    [Algebra K L] (hdim : Module.finrank K L = 2) :
    Nat.card (Units.map (Algebra.norm K (S := L))).ker = Nat.card K + 1 := by
  have hnorm := card_ker_mul_card_of_surjective _
    (FiniteField.unitsMap_norm_surjective K L)
  rw [Nat.card_units, Nat.card_units] at hnorm
  have hcard : Nat.card L = (Nat.card K) ^ 2 := by
    simp only [Nat.card_eq_fintype_card]
    rw [Module.card_eq_pow_finrank (K := K), hdim]
  rw [hcard] at hnorm
  have hq : 0 < Nat.card K - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  exact Nat.mul_right_cancel hq (hnorm.trans (by
    simpa using Nat.pow_two_sub_pow_two (Nat.card K) 1))

/-- Exact prime-power torsion in the quadratic-extension norm-one group. -/
private theorem card_field_norm_one_torsion (K L : Type*) [Field K] [Field L] [Fintype K]
    [Fintype L] [Algebra K L] (hdim : Module.finrank K L = 2)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    let U := (Units.map (Algebra.norm K (S := L))).ker
    Nat.card {x : U // x ^ (p ^ k) = 1} =
      p ^ min k ((Nat.card K + 1).factorization p) := by
  dsimp only
  rw [card_prime_power_torsion _ hp, card_field_norm_one K L hdim]

private def splitEquiv {K : Type*} [Field K] (s : K) (hs : s ≠ 0) (hTwo : (2 : K) ≠ 0) :
    QuadraticAlgebra K (s ^ 2) 0 ≃+* K × K where
  toFun z := (z.re + s * z.im, z.re - s * z.im)
  invFun z := ⟨(z.1 + z.2) / 2, (z.1 - z.2) / (2 * s)⟩
  left_inv z := by
    apply QuadraticAlgebra.ext <;> dsimp <;> field_simp <;> ring
  right_inv z := by
    apply Prod.ext <;> dsimp <;> field_simp <;> ring
  map_mul' x y := by
    apply Prod.ext <;>
      simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
  map_add' x y := by
    apply Prod.ext <;> simp <;> ring

private theorem norm_eq_split_prod {K : Type*} [Field K] (s : K) (hs : s ≠ 0)
    (hTwo : (2 : K) ≠ 0) (z : QuadraticAlgebra K (s ^ 2) 0) :
    z.norm = (splitEquiv s hs hTwo z).1 * (splitEquiv s hs hTwo z).2 := by
  simp [splitEquiv, QuadraticAlgebra.norm_def]
  ring

/-- Exact prime-power torsion for a split nondegenerate quadratic norm. -/
private theorem card_split_quadratic_norm_torsion (K : Type*) [Field K] [Fintype K]
    (s : K) (hs : s ≠ 0) (hTwo : (2 : K) ≠ 0) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.card {z : QuadraticAlgebra K (s ^ 2) 0 // z.norm = 1 ∧ z ^ (p ^ k) = 1} =
      p ^ min k ((Nat.card K - 1).factorization p) := by
  let E := splitEquiv s hs hTwo
  have hNorm := norm_eq_split_prod s hs hTwo
  have hFirst {z : QuadraticAlgebra K (s ^ 2) 0} (hz : z.norm = 1) : (E z).1 ≠ 0 := by
    intro h0
    rw [hNorm, h0, zero_mul] at hz
    exact zero_ne_one hz
  let e : {z : QuadraticAlgebra K (s ^ 2) 0 // z.norm = 1 ∧ z ^ (p ^ k) = 1} ≃
      {x : Kˣ // x ^ (p ^ k) = 1} :=
    { toFun z := ⟨Units.mk0 (E z.1).1 (hFirst z.2.1), by
        apply Units.ext
        change (E z.1).1 ^ (p ^ k) = 1
        have hz := congrArg (fun w => (E w).1) z.2.2
        simp only [map_pow, map_one] at hz
        exact hz⟩
      invFun u := ⟨E.symm (u.1, (u.1⁻¹ : Kˣ)), by
        constructor
        · rw [hNorm]
          change (E (E.symm (_, _))).1 * (E (E.symm (_, _))).2 = 1
          simp
        · apply E.injective
          simp only [map_pow, RingEquiv.apply_symm_apply, map_one]
          apply Prod.ext
          · simpa using congrArg Units.val u.2
          · simp [inv_pow, ← Units.val_pow_eq_pow_val, u.2]⟩
      left_inv z := by
        apply Subtype.ext
        apply E.injective
        simp only [RingEquiv.apply_symm_apply, Units.val_mk0, Units.val_inv_eq_inv_val]
        apply Prod.ext
        · rfl
        · exact inv_eq_of_mul_eq_one_right ((hNorm z.1).symm.trans z.2.1)
      right_inv u := by
        apply Subtype.ext
        apply Units.ext
        simp }
  rw [Nat.card_congr e, card_prime_power_torsion _ hp, Nat.card_units]

private noncomputable def normTorsionUnitsEquiv {A F : Type*} [Monoid A] [Monoid F]
    (norm : A →* F) (h : ∀ {x : A}, norm x = 1 → IsUnit x) (m : ℕ) :
    {x : A // norm x = 1 ∧ x ^ m = 1} ≃ {x : (Units.map norm).ker // x ^ m = 1} where
  toFun x :=
    let u := (h x.2.1).unit
    have hu : (u : A) = x.1 := (h x.2.1).unit_spec
    ⟨⟨u, by
      apply Units.ext
      change norm (u : A) = 1
      rw [hu, x.2.1]⟩, by
      apply Subtype.ext
      apply Units.ext
      change (u : A) ^ m = 1
      rw [hu, x.2.2]⟩
  invFun u := ⟨((u.1 : Aˣ) : A),
    (congrArg Units.val (show Units.map norm (u.1 : Aˣ) = 1 from u.1.2)),
    (congrArg (fun x : (Units.map norm).ker => ((x : Aˣ) : A)) u.2)⟩
  left_inv x := by
    apply Subtype.ext
    exact (h x.2.1).unit_spec
  right_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    apply IsUnit.unit_spec

/-- Exact prime-power torsion for a nonsplit quadratic norm. -/
private theorem card_nonsplit_quadratic_norm_torsion (K : Type*) [Field K] [Fintype K]
    (d : K) (hd : ∀ s : K, s ^ 2 ≠ d) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.card {z : QuadraticAlgebra K d 0 // z.norm = 1 ∧ z ^ (p ^ k) = 1} =
      p ^ min k ((Nat.card K + 1).factorization p) := by
  let A := QuadraticAlgebra K d 0
  let _ : Fact (∀ s : K, s ^ 2 ≠ d + 0 * s) := ⟨by simpa using hd⟩
  let _ : Finite A := Finite.of_injective (fun z : A => (z.re, z.im))
    (fun z w h => QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  let _ := Fintype.ofFinite A
  have hNorm : Algebra.norm K (S := A) = QuadraticAlgebra.norm := by
    ext z
    rw [Algebra.norm_apply]
    exact QuadraticAlgebra.det_toLinearMap_eq_norm z
  let E := normTorsionUnitsEquiv (A := A) QuadraticAlgebra.norm
    (fun h => QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (h ▸ isUnit_one)) (p ^ k)
  rw [Nat.card_congr E, ← hNorm]
  exact card_field_norm_one_torsion K A (QuadraticAlgebra.finrank_eq_two _ _) hp k

end QuadraticTorusTorsion

open scoped Classical in
theorem solution (K : Type*) [Field K] [Fintype K]
    (d : K) (hd : d ≠ 0) (hTwo : (2 : K) ≠ 0) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.card {z : QuadraticAlgebra K d 0 // z.norm = 1 ∧ z ^ (p ^ k) = 1} =
      p ^ min k ((if IsSquare d then Nat.card K - 1 else Nat.card K + 1).factorization p) := by
  by_cases h : IsSquare d
  · rw [if_pos h]
    obtain ⟨s, hs⟩ := h
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact hd (by simpa using hs)
    have heq : d = s ^ 2 := by simpa [pow_two] using hs
    rw [heq]
    exact QuadraticTorusTorsion.card_split_quadratic_norm_torsion K s hs0 hTwo hp k
  · rw [if_neg h]
    exact QuadraticTorusTorsion.card_nonsplit_quadratic_norm_torsion K d
      (fun s hs => h ⟨s, by simpa [pow_two] using hs.symm⟩) hp k
