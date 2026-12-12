-- Prove2me | solution 1 for HalleyGeometry.card_poles_odd_prime
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T13:14:34.641786+00:00
-- url     : https://prove2.me/submissions/5c5aaf88-f230-4cf0-a0df-564c756cadde

import Mathlib

/-!
# Homogeneous Halley iteration

The Halley map for the quadratic polynomial `X² + 1` becomes coordinatewise
cubing after a change to Cayley coordinates.
-/

namespace HalleyGeometry

variable {F : Type*} [Field F]

/-- Homogeneous coordinates for Halley iteration on `X² + 1`. -/
private def halley (x : F × F) : F × F :=
  (x.1 * (x.1 ^ 2 - 3 * x.2 ^ 2), x.2 * (3 * x.1 ^ 2 - x.2 ^ 2))

/-- The change of homogeneous coordinates over a field with a square root of `-1`. -/
private def cayley (i : F) (x : F × F) : F × F := (x.1 - i * x.2, x.1 + i * x.2)

/-- This Cayley change of coordinates intertwines Halley iteration with cubing. -/
private theorem cayley_halley (i : F) (hi : i ^ 2 = -1) (x : F × F) :
    cayley i (halley x) = ((cayley i x).1 ^ 3, (cayley i x).2 ^ 3) := by
  apply Prod.ext
  · change x.1 * (x.1 ^ 2 - 3 * x.2 ^ 2) - i * (x.2 * (3 * x.1 ^ 2 - x.2 ^ 2)) =
      (x.1 - i * x.2) ^ 3
    linear_combination
      (-(3 : F) * x.1 * x.2 ^ 2 + i * x.2 ^ 3) * hi
  · change x.1 * (x.1 ^ 2 - 3 * x.2 ^ 2) + i * (x.2 * (3 * x.1 ^ 2 - x.2 ^ 2)) =
      (x.1 + i * x.2) ^ 3
    linear_combination (-(3 : F) * x.1 * x.2 ^ 2 - i * x.2 ^ 3) * hi

/-- At depth `k`, the two Cayley coordinates have each been raised to `3 ^ k`. -/
private theorem cayley_halley_iterate (i : F) (hi : i ^ 2 = -1) (k : ℕ) (x : F × F) :
    cayley i (halley^[k] x) =
      ((cayley i x).1 ^ (3 ^ k), (cayley i x).2 ^ (3 ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', cayley_halley i hi, ih]
    apply Prod.ext <;> simp only [pow_succ (3 : ℕ), pow_mul]

private theorem cayley_eq_zero (i : F) (hi : i ^ 2 = -1) (h₂ : (2 : F) ≠ 0)
    (x : F × F) (hminus : x.1 - i * x.2 = 0) (hplus : x.1 + i * x.2 = 0) :
    x = (0, 0) := by
  have hi₀ : i ≠ 0 := by
    intro h
    simp [h] at hi
  have hy : (2 : F) * i * x.2 = 0 := by linear_combination hplus - hminus
  have hy₀ : x.2 = 0 := (mul_eq_zero.mp hy).resolve_left (mul_ne_zero h₂ hi₀)
  exact Prod.ext (by simpa [hy₀] using hminus) hy₀

/-- All iterates preserve the nonzero homogeneous representatives. -/
private theorem halley_iterate_ne_zero (i : F) (hi : i ^ 2 = -1) (h₂ : (2 : F) ≠ 0)
    (k : ℕ) (x : F × F) (hx : x ≠ (0, 0)) :
    halley^[k] x ≠ (0, 0) := by
  intro h
  have hp := cayley_halley_iterate i hi k x
  rw [h] at hp
  have hminus : (x.1 - i * x.2) ^ (3 ^ k) = 0 := by
    simpa [cayley] using (congrArg Prod.fst hp).symm
  have hplus : (x.1 + i * x.2) ^ (3 ^ k) = 0 := by
    simpa [cayley] using (congrArg Prod.snd hp).symm
  exact hx (cayley_eq_zero i hi h₂ x (eq_zero_of_pow_eq_zero hminus) (eq_zero_of_pow_eq_zero hplus))

/-- The pole equation for the `k`th projective iterate in the original coordinates. -/
private theorem halley_iterate_snd_eq_zero_iff (i : F) (hi : i ^ 2 = -1) (h₂ : (2 : F) ≠ 0)
    (k : ℕ) (x : F × F) :
    (halley^[k] x).2 = 0 ↔ (x.1 - i * x.2) ^ (3 ^ k) = (x.1 + i * x.2) ^ (3 ^ k) := by
  have hi₀ : i ≠ 0 := by
    intro h
    simp [h] at hi
  have hp := cayley_halley_iterate i hi k x
  have hminus := congrArg Prod.fst hp
  have hplus := congrArg Prod.snd hp
  simp only [cayley] at hminus hplus
  rw [← hminus, ← hplus]
  constructor
  · intro h
    simp [h]
  · intro h
    have hy : (2 : F) * i * (halley^[k] x).2 = 0 := by linear_combination -h
    exact (mul_eq_zero.mp hy).resolve_left (mul_ne_zero h₂ hi₀)

/-- The standard projective-line representative, with `none` for infinity. -/
private def representative : Option F → F × F
  | none => (1, 0)
  | some a => (a, 1)

private theorem representative_ne_zero (x : Option F) : representative x ≠ (0, 0) := by
  cases x <;> simp [representative]

/-- The pole set of the projective map at depth `k`. -/
private def Poles (F : Type*) [Field F] (k : ℕ) :=
  {x : Option F // (halley^[k] (representative x)).2 = 0}

private theorem unique_projective_coordinate
    (i : F) (hi : i ^ 2 = -1) (h₂ : (2 : F) ≠ 0) (t : F) :
    ∃! x : Option F, (cayley i (representative x)).1 = t * (cayley i (representative x)).2 := by
  have hi₀ : i ≠ 0 := by
    intro h
    simp [h] at hi
  by_cases ht : t = 1
  · subst t
    refine ⟨none, by simp [cayley, representative], ?_⟩
    intro x hx
    cases x with
    | none => rfl
    | some a =>
      simp only [cayley, representative, mul_one, one_mul] at hx
      have hi₂ : (2 : F) * i = 0 := by linear_combination -hx
      exact ((mul_ne_zero h₂ hi₀) hi₂).elim
  · have hdiv : 1 - t ≠ 0 := sub_ne_zero.mpr (fun h => ht h.symm)
    refine ⟨some (i * (1 + t) / (1 - t)), ?_, ?_⟩
    · simp only [cayley, representative, mul_one]
      field_simp
      ring
    · intro x hx
      cases x with
      | none =>
        simp only [cayley, representative, mul_zero, sub_zero, add_zero, mul_one] at hx
        exact (ht hx.symm).elim
      | some a =>
        simp only [cayley, representative, mul_one] at hx
        congr 1
        apply (eq_div_iff hdiv).mpr
        linear_combination hx

private theorem cayley_pole_snd_ne_zero (i : F) (hi : i ^ 2 = -1)
    (h₂ : (2 : F) ≠ 0) (k : ℕ) (x : Poles F k) :
    (cayley i (representative x.val)).2 ≠ 0 := by
  have hp := (halley_iterate_snd_eq_zero_iff i hi h₂ k (representative x.val)).mp x.property
  change (cayley i (representative x.val)).1 ^ (3 ^ k) =
    (cayley i (representative x.val)).2 ^ (3 ^ k) at hp
  intro hzero
  rw [hzero, zero_pow (by positivity : (3 ^ k : ℕ) ≠ 0)] at hp
  exact representative_ne_zero x.val
    (cayley_eq_zero i hi h₂ _ (eq_zero_of_pow_eq_zero hp) hzero)

private theorem pow_div_eq_one_at_pole (i : F) (hi : i ^ 2 = -1)
    (h₂ : (2 : F) ≠ 0) (k : ℕ) (x : Poles F k) :
    ((cayley i (representative x.val)).1 / (cayley i (representative x.val)).2) ^ (3 ^ k) = 1 := by
  have hp := (halley_iterate_snd_eq_zero_iff i hi h₂ k (representative x.val)).mp x.property
  change (cayley i (representative x.val)).1 ^ (3 ^ k) =
    (cayley i (representative x.val)).2 ^ (3 ^ k) at hp
  rw [div_pow, hp, div_self (pow_ne_zero _ (cayley_pole_snd_ne_zero i hi h₂ k x))]

/-- The Cayley ratio identifies projective poles with the corresponding torsion subgroup. -/
private noncomputable def poleEquivTorsion (i : F) (hi : i ^ 2 = -1)
    (h₂ : (2 : F) ≠ 0) (k : ℕ) :
    Poles F k ≃ (powMonoidHom (3 ^ k) : Fˣ →* Fˣ).ker := by
  classical
  let ratio (x : Poles F k) : F :=
    (cayley i (representative x.val)).1 / (cayley i (representative x.val)).2
  let f (x : Poles F k) : (powMonoidHom (3 ^ k) : Fˣ →* Fˣ).ker :=
    ⟨Units.mk0 (ratio x) (by
      intro hz
      have h := pow_div_eq_one_at_pole i hi h₂ k x
      change ratio x ^ (3 ^ k) = 1 at h
      rw [hz, zero_pow (by positivity : (3 ^ k : ℕ) ≠ 0)] at h
      exact zero_ne_one h),
      by
        change (Units.mk0 (ratio x) _) ^ (3 ^ k) = 1
        apply Units.ext
        simpa using pow_div_eq_one_at_pole i hi h₂ k x⟩
  have hf (x : Poles F k) : ((f x).val : F) = ratio x := rfl
  have hline (x : Poles F k) :
      (cayley i (representative x.val)).1 =
        ratio x * (cayley i (representative x.val)).2 :=
    (div_eq_iff (cayley_pole_snd_ne_zero i hi h₂ k x)).mp rfl
  apply Equiv.ofBijective f
  constructor
  · intro x y hxy
    have hratio : ratio x = ratio y := by rw [← hf, ← hf, hxy]
    obtain ⟨z, _, hz⟩ := unique_projective_coordinate i hi h₂ (ratio y)
    apply Subtype.ext
    exact (hz _ (hratio ▸ hline x)).trans (hz _ (hline y)).symm
  · intro t
    obtain ⟨x, hx, _⟩ := unique_projective_coordinate i hi h₂ (t.val : F)
    have ht : (t.val : F) ^ (3 ^ k) = 1 := by
      simpa using congrArg (fun a : Fˣ => (a : F)) (show t.val ^ (3 ^ k) = 1 from t.property)
    have hpow : (cayley i (representative x)).1 ^ (3 ^ k) =
        (cayley i (representative x)).2 ^ (3 ^ k) := by
      rw [hx, mul_pow, ht, one_mul]
    let xp : Poles F k :=
      ⟨x, (halley_iterate_snd_eq_zero_iff i hi h₂ k (representative x)).mpr hpow⟩
    refine ⟨xp, Subtype.ext (Units.ext ?_)⟩
    rw [hf]
    exact (div_eq_iff (cayley_pole_snd_ne_zero i hi h₂ k xp)).mpr hx

/-- Over a finite field containing a square root of `-1`, there are exactly
`gcd (3 ^ k) (card F - 1)` projective poles at depth `k`. -/
private theorem card_poles_split [Finite F] (i : F) (hi : i ^ 2 = -1) (h₂ : (2 : F) ≠ 0) (k : ℕ) :
    Nat.card (Poles F k) = Nat.gcd (3 ^ k) (Nat.card F - 1) := by
  rw [Nat.card_congr (poleEquivTorsion i hi h₂ k), IsCyclic.card_powMonoidHom_ker, Nat.gcd_comm]
  rw [Nat.card_units]

end HalleyGeometry

/-!
# Descent of Halley poles from a quadratic extension
-/

namespace HalleyGeometry

variable {E : Type*} [Field E]

section Maps

private def mapPair {F : Type*} [Field F] (f : F →+* E) (x : F × F) : E × E :=
  (f x.1, f x.2)

private theorem mapPair_halley {F : Type*} [Field F] (f : F →+* E) (x : F × F) :
    mapPair f (halley x) = halley (mapPair f x) := by
  have h3 : f (3 : F) = (3 : E) := map_ofNat f 3
  simp [mapPair, halley, h3]

private theorem mapPair_representative {F : Type*} [Field F] (f : F →+* E) (x : Option F) :
    mapPair f (representative x) = representative (x.map f) := by
  cases x <;> simp [mapPair, representative]

private theorem mapPair_halley_iterate {F : Type*} [Field F]
    (f : F →+* E) (k : ℕ) (x : F × F) :
    mapPair f (halley^[k] x) = halley^[k] (mapPair f x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mapPair_halley, ih]

private theorem map_pole_iff {F : Type*} [Field F] (f : F →+* E) (k : ℕ) (x : Option F) :
    (halley^[k] (representative (x.map f))).2 = 0 ↔
      (halley^[k] (representative x)).2 = 0 := by
  rw [← mapPair_representative, ← mapPair_halley_iterate]
  change f _ = 0 ↔ _
  exact map_eq_zero_iff f f.injective

private def mapPole {F : Type*} [Field F] (f : F →+* E) (k : ℕ) (x : Poles F k) :
    Poles E k := ⟨x.val.map f, (map_pole_iff f k x.val).mpr x.property⟩

private theorem mapPole_injective {F : Type*} [Field F] (f : F →+* E) (k : ℕ) :
    Function.Injective (mapPole f k) := by
  intro x y h
  apply Subtype.ext
  have hp := congrArg Subtype.val h
  change x.val.map f = y.val.map f at hp
  exact Option.map_injective f.injective hp

end Maps

variable (p : ℕ) [Fact p.Prime] [CharP E p]

private abbrev primeMap : ZMod p →+* E := ZMod.castHom (m := p) dvd_rfl E

private theorem pow_eq_self_iff_prime_range (x : E) :
    x ^ p = x ↔ x ∈ Set.range (primeMap (E := E) p) := by
  rw [← Subfield.mem_bot_iff_pow_eq_self E p, ← ZMod.fieldRange_castHom_eq_bot p]
  rfl

private theorem primeMap_pow (a : ZMod p) :
    (primeMap (E := E) p a) ^ p = primeMap p a :=
  (pow_eq_self_iff_prime_range p _).2 ⟨a, rfl⟩

private theorem cayley_pow_pair (i : E) (hiFrob : i ^ p = -i) (x : Option (ZMod p)) :
    ((cayley i (representative (x.map (primeMap p)))).1) ^ p =
      (cayley i (representative (x.map (primeMap p)))).2 ∧
    ((cayley i (representative (x.map (primeMap p)))).2) ^ p =
      (cayley i (representative (x.map (primeMap p)))).1 := by
  cases x with
  | none => simp [cayley, representative]
  | some a =>
    simp only [Option.map_some, representative, cayley, mul_one]
    constructor
    · rw [← frobenius_def, map_sub, frobenius_def, frobenius_def, primeMap_pow, hiFrob, sub_neg_eq_add]
    · rw [← frobenius_def, map_add, frobenius_def, frobenius_def, primeMap_pow, hiFrob, ← sub_eq_add_neg]

private theorem poleEquivTorsion_val (i : E) (hi : i ^ 2 = -1)
    (h₂ : (2 : E) ≠ 0) (k : ℕ) (x : Poles E k) :
    ((poleEquivTorsion i hi h₂ k x).val : E) =
      (cayley i (representative x.val)).1 / (cayley i (representative x.val)).2 := rfl

/-- The norm-one subgroup, viewed as the kernel of the `(p + 1)`-power map. -/
private def NormOne := (powMonoidHom (p + 1) : Eˣ →* Eˣ).ker

private theorem cayley_pole_unit_norm (i : E) (hi : i ^ 2 = -1)
    (h₂ : (2 : E) ≠ 0) (hiFrob : i ^ p = -i) (k : ℕ) (x : Poles (ZMod p) k) :
    (poleEquivTorsion i hi h₂ k (mapPole (primeMap p) k x)).val ∈ NormOne (E := E) p := by
  let t := (poleEquivTorsion i hi h₂ k (mapPole (primeMap p) k x)).val
  change t ^ (p + 1) = 1
  have ht : (t : E) = (cayley i (representative (x.val.map (primeMap p)))).1 /
      (cayley i (representative (x.val.map (primeMap p)))).2 := poleEquivTorsion_val ..
  have hc := cayley_pow_pair p i hiFrob x.val
  have hflip : (t : E) ^ p = (t : E)⁻¹ := by
    rw [ht, div_pow, hc.1, hc.2, inv_div]
  apply Units.ext
  change (t : E) ^ (p + 1) = 1
  rw [pow_succ, hflip, inv_mul_cancel₀ (Units.ne_zero t)]

omit [Fact p.Prime] [CharP E p] in
private theorem norm_one_frobenius (t : NormOne (E := E) p) :
    (t.val : E) ^ p = (t.val : E)⁻¹ := by
  rw [inv_eq_one_div]
  apply (eq_div_iff (Units.ne_zero t.val)).2
  rw [← pow_succ]
  exact congrArg (fun x : Eˣ => (x : E)) (show t.val ^ (p + 1) = 1 from t.property)

private theorem inverse_cayley_prime_range (i : E) (hiFrob : i ^ p = -i)
    (t : NormOne (E := E) p) (ht : (t.val : E) ≠ 1) :
    i * (1 + (t.val : E)) / (1 - (t.val : E)) ∈ Set.range (primeMap p) := by
  apply (pow_eq_self_iff_prime_range p _).1
  have hf := norm_one_frobenius p t
  rw [← frobenius_def, map_div₀, map_mul, map_add, map_sub, map_one]
  simp only [frobenius_def, hiFrob, hf]
  have hn := Units.ne_zero t.val
  have h₁ : 1 - (t.val : E) ≠ 0 := sub_ne_zero.mpr fun h => ht h.symm
  have h₂ : 1 - (t.val : E)⁻¹ ≠ 0 := by
    intro h
    exact ht (by simpa using congrArg Inv.inv (sub_eq_zero.mp h).symm)
  field_simp
  ring

private theorem norm_one_lifts_to_line (i : E) (hiFrob : i ^ p = -i)
    (t : NormOne (E := E) p) :
    ∃ x : Option (ZMod p),
      (cayley i (representative (x.map (primeMap p)))).1 =
        (t.val : E) * (cayley i (representative (x.map (primeMap p)))).2 := by
  by_cases ht : (t.val : E) = 1
  · exact ⟨none, by simp [cayley, representative, ht]⟩
  · obtain ⟨x, hx⟩ := inverse_cayley_prime_range p i hiFrob t ht
    refine ⟨some x, ?_⟩
    simp only [Option.map_some, representative, cayley, mul_one, hx]
    have hd : 1 - (t.val : E) ≠ 0 := sub_ne_zero.mpr fun h => ht h.symm
    field_simp
    ring

/-- Over the prime field, the Cayley ratio identifies iterated poles with
the `3 ^ k` torsion of the quadratic norm-one group. -/
private noncomputable def poleEquivNormOne (i : E) (hi : i ^ 2 = -1)
    (h₂ : (2 : E) ≠ 0) (hiFrob : i ^ p = -i) (k : ℕ) :
    Poles (ZMod p) k ≃ (powMonoidHom (3 ^ k) : NormOne (E := E) p →* NormOne p).ker := by
  let f (x : Poles (ZMod p) k) : (powMonoidHom (3 ^ k) : Eˣ →* Eˣ).ker :=
    poleEquivTorsion i hi h₂ k (mapPole (primeMap p) k x)
  have hf : Function.Injective f :=
    (poleEquivTorsion i hi h₂ k).injective.comp (mapPole_injective (primeMap p) k)
  let g (x : Poles (ZMod p) k) : (powMonoidHom (3 ^ k) : NormOne (E := E) p →* NormOne p).ker :=
    ⟨⟨(f x).val, cayley_pole_unit_norm p i hi h₂ hiFrob k x⟩, by
      change (⟨(f x).val, _⟩ : NormOne (E := E) p) ^ (3 ^ k) = 1
      exact Subtype.ext ((f x).property)⟩
  apply Equiv.ofBijective g
  constructor
  · intro x y h
    apply hf
    exact Subtype.ext (congrArg (fun a => a.val.val) h)
  · intro t
    obtain ⟨x, hx⟩ := norm_one_lifts_to_line p i hiFrob t.val
    have ht : (t.val.val : E) ^ (3 ^ k) = 1 := by
      change (t.val.val : E) ^ (3 ^ k) = ((1 : NormOne (E := E) p).val : E)
      exact congrArg (fun u : NormOne (E := E) p => (u.val : E))
        (show t.val ^ (3 ^ k) = 1 from t.property)
    have hp : (cayley i (representative (x.map (primeMap p)))).1 ^ (3 ^ k) =
        (cayley i (representative (x.map (primeMap p)))).2 ^ (3 ^ k) := by
      rw [hx, mul_pow, ht, one_mul]
    let xp : Poles (ZMod p) k := ⟨x, (map_pole_iff (primeMap p) k x).mp
      ((halley_iterate_snd_eq_zero_iff i hi h₂ k (representative (x.map (primeMap p)))).mpr hp)⟩
    refine ⟨xp, Subtype.ext (Subtype.ext (Units.ext ?_))⟩
    change ((f xp).val : E) = (t.val.val : E)
    have he : ((f xp).val : E) = (cayley i (representative (x.map (primeMap p)))).1 /
        (cayley i (representative (x.map (primeMap p)))).2 := poleEquivTorsion_val ..
    have hd : (cayley i (representative (x.map (primeMap p)))).2 ≠ 0 := by
      intro hz
      rw [hz, div_zero] at he
      exact Units.ne_zero _ he
    rw [he]
    exact (div_eq_iff hd).mpr hx

/-- If the two quadratic roots are interchanged by Frobenius, the projective pole
count is `gcd (3 ^ k) (p + 1)`. -/
private theorem card_poles_inert [Finite E] (hE : Nat.card E = p ^ 2)
    (i : E) (hi : i ^ 2 = -1) (h₂ : (2 : E) ≠ 0) (hiFrob : i ^ p = -i) (k : ℕ) :
    Nat.card (Poles (ZMod p) k) = Nat.gcd (3 ^ k) (p + 1) := by
  rw [Nat.card_congr (poleEquivNormOne p i hi h₂ hiFrob k),
    IsCyclic.card_powMonoidHom_ker, Nat.gcd_comm]
  have hp := (Fact.out : p.Prime).pos
  have hprod : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    rw [Nat.sub_mul, one_mul, Nat.mul_add, pow_two, mul_one]
    omega
  have hnorm : Nat.card (NormOne (E := E) p) = p + 1 := by
    rw [NormOne, IsCyclic.card_powMonoidHom_ker, Nat.card_units, hE, hprod,
      Nat.gcd_eq_right (dvd_mul_left _ _)]
  rw [hnorm]

private theorem two_ne_zero_of_prime (hp₂ : p ≠ 2) : (2 : E) ≠ 0 := by
  intro he
  have hd : p ∣ 2 := (CharP.cast_eq_zero_iff E p 2).1 he
  exact hp₂ (le_antisymm (Nat.le_of_dvd (by decide) hd) (Fact.out : p.Prime).two_le)

private theorem frobenius_neg_of_nonsquare (i : E) (hi : i ^ 2 = -1)
    (hnsq : ¬ IsSquare (-1 : ZMod p)) : i ^ p = -i := by
  have hnotfix : i ^ p ≠ i := by
    intro hf
    obtain ⟨a, ha⟩ := (pow_eq_self_iff_prime_range p i).1 hf
    apply hnsq
    refine ⟨a, (primeMap (E := E) p).injective ?_⟩
    rw [map_neg, map_one, map_mul, ha, ← pow_two, hi]
  have hsquare : (i ^ p) ^ 2 = -1 := by
    change (frobenius E p i) ^ 2 = -1
    rw [← map_pow, hi, map_neg, map_one]
  have hprod : (i ^ p - i) * (i ^ p + i) = 0 := by linear_combination hsquare - hi
  rcases mul_eq_zero.mp hprod with hd | hs
  · exact (hnotfix (sub_eq_zero.mp hd)).elim
  · exact eq_neg_of_add_eq_zero_left hs

/-- The exact number of iterated projective poles of the homogeneous Halley map
over any odd prime field, in both the split and nonsplit cases. -/
private theorem card_poles_prime {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2) (k : ℕ) :
    Nat.card (Poles (ZMod p) k) =
      Nat.gcd (3 ^ k) (if p % 4 = 3 then p + 1 else p - 1) := by
  by_cases hp₄ : p % 4 = 3
  · rw [if_pos hp₄]
    let Eₚ := GaloisField p 2
    have hcard : Nat.card Eₚ = p ^ 2 := GaloisField.card p 2 (by decide)
    let _ := Fintype.ofFinite Eₚ
    have hcard₄ : Fintype.card Eₚ % 4 ≠ 3 := by
      rw [Fintype.card_eq_nat_card, hcard, pow_two, Nat.mul_mod, hp₄]
      decide
    obtain ⟨i, hi⟩ := (FiniteField.isSquare_neg_one_iff (F := Eₚ)).2 hcard₄
    have hi' : i ^ 2 = -1 := by simpa [pow_two] using hi.symm
    have hnsq : ¬IsSquare (-1 : ZMod p) :=
      fun hh => ((ZMod.exists_sq_eq_neg_one_iff (p := p)).1 hh) hp₄
    exact card_poles_inert p hcard i hi' (two_ne_zero_of_prime (E := Eₚ) p hp₂)
      (frobenius_neg_of_nonsquare p i hi' hnsq) k
  · rw [if_neg hp₄]
    obtain ⟨i, hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).2 hp₄
    simpa using card_poles_split i (by simpa [pow_two] using hi.symm)
      (two_ne_zero_of_prime p hp₂) k

end HalleyGeometry

theorem solution (p : ℕ) [Fact p.Prime] (hp₂ : p ≠ 2) (k : ℕ) :
    let halley : ZMod p × ZMod p → ZMod p × ZMod p := fun x =>
      (x.1 * (x.1 ^ 2 - 3 * x.2 ^ 2), x.2 * (3 * x.1 ^ 2 - x.2 ^ 2))
    let representative : Option (ZMod p) → ZMod p × ZMod p := fun x =>
      match x with | none => (1, 0) | some a => (a, 1)
    Nat.card {x : Option (ZMod p) // (halley^[k] (representative x)).2 = 0} =
      Nat.gcd (3 ^ k) (if p % 4 = 3 then p + 1 else p - 1) := by
  dsimp only
  convert HalleyGeometry.card_poles_prime hp₂ k using 1
  unfold HalleyGeometry.Poles
  apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
  intro x
  cases x <;> rfl
