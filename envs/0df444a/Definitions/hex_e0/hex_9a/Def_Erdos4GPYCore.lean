-- Prove2me | Definitions.hex_e0.hex_9a.Def_Erdos4GPYCore
-- name    : Erdos4GPYCore
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:18:00.77079+00:00
-- url     : https://prove2.me/theorems/e09a6fd9-ef00-584c-bb63-486c805b58f1
-- title:
--   Maynard GPY residue and singular-factor definitions
-- statement:
--   Defines the residue-class exclusion counts $\omega_{m,q}$ and their complementary factors for Maynard's GPY construction, the scaled primorial shifts, and the finite singular product
--
--   $$
--   \mathfrak S_{m,q}(y)=\prod_{p\le y}
--    \left(1-\frac{\omega_{m,q}(p)}p\right)\left(1-\frac1p\right)^{-2k}.
--   $$
--
--   These are the definitions used by the strictly positive singular-product theorem.
-- source:
--   James Maynard, Large gaps between primes, https://arxiv.org/pdf/1408.5110v2, Section 4 and the nonvanishing statement after equation (5.2)

import Mathlib

/-!
# Combinatorial input for Maynard's GPY weights

This module develops the finite residue-class part of Section 5 of Maynard's
*Large gaps between primes*. Shifts are indexed by `Fin k`. At a prime `p`,
`omega` counts precisely the residue classes excluded by one of the two GPY
congruences. The numerical bounds below are bounds for the cardinality of the
union, not sums which count intersections twice.
-/

namespace Erdos4.GPY

open scoped BigOperators

variable {k : ℕ}

/-- The residue classes occupied by a finite family of shifts modulo `p`. -/
noncomputable def occupiedShifts (h : Fin k → ℕ) (p : ℕ) [NeZero p] : Finset (ZMod p) := by
  classical
  exact Finset.univ.image fun i => -(h i : ZMod p)

/-- Admissibility at one modulus: some residue avoids every shifted class. -/
def AdmissibleAt (h : Fin k → ℕ) (p : ℕ) : Prop :=
  ∃ a : ZMod p, ∀ i, a + (h i : ZMod p) ≠ 0

/-- The standard admissibility condition for a finite family of shifts. -/
def Admissible (h : Fin k → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → AdmissibleAt h p

/-- The missing-residue formulation of `AdmissibleAt`. -/
theorem admissibleAt_iff_notMem_occupiedShifts (h : Fin k → ℕ) (p : ℕ) [NeZero p] :
    AdmissibleAt h p ↔ ∃ a : ZMod p, a ∉ occupiedShifts h p := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    intro ha_mem
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp ha_mem
    apply ha i
    rw [← hi]
    simp
  · rintro ⟨a, ha⟩
    refine ⟨a, fun i hi => ha ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_univ i, (eq_neg_of_add_eq_zero_left hi).symm⟩

/-- If the shifts occupy fewer than `p` distinct residue classes, they omit a
residue class. Injectivity is kept as a separate precise hypothesis. -/
theorem admissibleAt_of_injective_mod {h : Fin k → ℕ} {p : ℕ}
    (hk : k < p) (hh : Function.Injective fun i => (h i : ZMod p)) :
    AdmissibleAt h p := by
  letI : NeZero p := ⟨by omega⟩
  classical
  rw [admissibleAt_iff_notMem_occupiedShifts]
  have hneg : Function.Injective (fun i => -(h i : ZMod p)) :=
    fun _ _ hij => hh (neg_inj.mp hij)
  have hcard : (occupiedShifts h p).card = k := by
    rw [occupiedShifts, Finset.card_image_of_injective Finset.univ hneg,
      Finset.card_univ, Fintype.card_fin]
  have hlt : (occupiedShifts h p).card < (Finset.univ : Finset (ZMod p)).card := by
    rw [hcard, Finset.card_univ, ZMod.card]
    exact hk
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨a, ha⟩

/-- A family all of whose shifts vanish modulo a prime is admissible at that
prime: residue `1` is always available. -/
theorem admissibleAt_of_forall_dvd {h : Fin k → ℕ} {p : ℕ}
    (hp : p.Prime) (hh : ∀ i, p ∣ h i) : AdmissibleAt h p := by
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨1, fun i => ?_⟩
  have hi : (h i : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (h i) p).2 (hh i)
  rw [hi, add_zero]
  exact one_ne_zero

/-- Maynard's shifts are a fixed multiplier `P` times small prime indices. -/
def scaledShifts (P : ℕ) (r : Fin k → ℕ) : Fin k → ℕ :=
  fun i => r i * P

/-- At primes dividing `P_w`, all scaled shifts are zero modulo the prime. -/
theorem admissibleAt_scaledShifts_of_dvd {P : ℕ} {r : Fin k → ℕ} {p : ℕ}
    (hp : p.Prime) (hpP : p ∣ P) : AdmissibleAt (scaledShifts P r) p := by
  apply admissibleAt_of_forall_dvd hp
  intro i
  exact dvd_mul_of_dvd_right hpP (r i)

/-- At primes not dividing `P`, small distinct indices stay distinct modulo
`p`; this gives the complementary large-prime admissibility case. -/
theorem admissibleAt_scaledShifts_of_lt {P : ℕ} {r : Fin k → ℕ} {p : ℕ}
    (hp : p.Prime) (hk : k < p) (hpP : ¬p ∣ P) (hr : Function.Injective r)
    (hrp : ∀ i, r i < p) : AdmissibleAt (scaledShifts P r) p := by
  letI : Fact p.Prime := ⟨hp⟩
  classical
  apply admissibleAt_of_injective_mod hk
  have hP : (P : ZMod p) ≠ 0 := fun hz => hpP ((ZMod.natCast_eq_zero_iff P p).1 hz)
  have hrmod : Function.Injective fun i => (r i : ZMod p) := by
    intro i j hij
    apply hr
    have hmods := (ZMod.natCast_eq_natCast_iff' (r i) (r j) p).1 hij
    simpa only [Nat.mod_eq_of_lt (hrp i), Nat.mod_eq_of_lt (hrp j)] using hmods
  intro i j hij
  apply hrmod
  exact mul_right_cancel₀ hP (by simpa only [scaledShifts, Nat.cast_mul] using hij)

/-- The predicate defining the excluded GPY residue classes modulo `p`. -/
def IsBadResidue (m q : ℕ) (h : Fin k → ℕ) (p : ℕ) (a : ZMod p) : Prop :=
  ∃ i, a + (h i * q : ℕ) = 0 ∨
    (m : ZMod p) * (a + (h i * q : ℕ)) - 1 = 0

/-- All excluded GPY residue classes modulo a nonzero `p`. -/
noncomputable def badResidues (m q : ℕ) (h : Fin k → ℕ) (p : ℕ) [NeZero p] : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter (IsBadResidue m q h p)

/-- Maynard's `omega_{m,q}(p)`, as a cardinality in `ZMod p` rather than a
count of integer representatives. -/
noncomputable def omega (m q : ℕ) (h : Fin k → ℕ) (p : ℕ) [NeZero p] : ℕ :=
  (badResidues m q h p).card

@[simp]
theorem mem_badResidues {m q p : ℕ} [NeZero p] {h : Fin k → ℕ} {a : ZMod p} :
    a ∈ badResidues m q h p ↔ IsBadResidue m q h p a := by
  classical
  simp [badResidues]

/-- The solution set of one inhomogeneous linear equation. -/
noncomputable def linearSolutions {K : Type*} [Ring K] [Fintype K]
    (a b : K) : Finset K := by
  classical
  exact Finset.univ.filter fun x => a * x + b = 0

/-- A nonzero linear equation in a field has at most one solution. -/
theorem card_linearSolutions_le_one {K : Type*} [Field K] [Fintype K]
    (a b : K) (hab : a ≠ 0 ∨ b ≠ 0) : (linearSolutions a b).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [linearSolutions, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  by_cases ha : a = 0
  · subst a
    simp only [zero_mul, zero_add] at hx
    have hb : b ≠ 0 := hab.resolve_left (fun h => h rfl)
    exact (hb hx).elim
  · apply mul_left_cancel₀ ha
    linear_combination hx - hy

private noncomputable def firstSolutions (q : ℕ) (h : Fin k → ℕ) (p : ℕ) [NeZero p]
    (i : Fin k) : Finset (ZMod p) :=
  linearSolutions 1 (h i * q : ℕ)

private noncomputable def secondSolutions (m q : ℕ) (h : Fin k → ℕ) (p : ℕ) [NeZero p]
    (i : Fin k) : Finset (ZMod p) :=
  linearSolutions (m : ZMod p) ((m : ZMod p) * (h i * q : ℕ) - 1)

private lemma card_firstSolutions_le_one {q p : ℕ} [Fact p.Prime] {h : Fin k → ℕ} (i : Fin k) :
    (firstSolutions q h p i).card ≤ 1 := by
  classical
  exact card_linearSolutions_le_one _ _ (Or.inl one_ne_zero)

private lemma card_secondSolutions_le_one {m q p : ℕ} [Fact p.Prime] {h : Fin k → ℕ} (i : Fin k) :
    (secondSolutions m q h p i).card ≤ 1 := by
  classical
  apply card_linearSolutions_le_one
  by_cases hm : (m : ZMod p) = 0
  · exact Or.inr (by simp [hm])
  · exact Or.inl hm

/-- The full GPY residue count is at most `2*k`. This counts a union of
singleton candidate sets, so intersections are never counted twice. -/
theorem omega_le_two_mul (m q : ℕ) (h : Fin k → ℕ) {p : ℕ} [NeZero p] (hp : p.Prime) :
    omega m q h p ≤ 2 * k := by
  letI : Fact p.Prime := ⟨hp⟩
  classical
  let cover : Finset (ZMod p) := Finset.univ.biUnion fun i =>
    firstSolutions q h p i ∪ secondSolutions m q h p i
  have hsub : badResidues m q h p ⊆ cover := by
    intro a ha
    obtain ⟨i, hi⟩ := mem_badResidues.1 ha
    apply Finset.mem_biUnion.2
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rcases hi with hi | hi
    · apply Finset.mem_union_left
      simp only [firstSolutions, linearSolutions, Finset.mem_filter, Finset.mem_univ,
        true_and, one_mul, Nat.cast_mul]
      simpa only [Nat.cast_mul] using hi
    · apply Finset.mem_union_right
      simp only [secondSolutions, linearSolutions, Finset.mem_filter, Finset.mem_univ,
        true_and, Nat.cast_mul]
      simp only [Nat.cast_mul] at hi
      linear_combination hi
  calc
    omega m q h p ≤ cover.card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin k, (firstSolutions q h p i ∪ secondSolutions m q h p i).card := by
      simpa only [cover] using
        (Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin k)))
          (t := fun i => firstSolutions q h p i ∪ secondSolutions m q h p i))
    _ ≤ ∑ _i : Fin k, 2 := by
      apply Finset.sum_le_sum
      intro i _
      calc
        (firstSolutions q h p i ∪ secondSolutions m q h p i).card ≤
            (firstSolutions q h p i).card + (secondSolutions m q h p i).card :=
          Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (card_firstSolutions_le_one i) (card_secondSolutions_le_one i)
        _ = 2 := by norm_num
    _ = 2 * k := by simp [mul_comm]

/-- The complementary multiplicative factor `p - omega_{m,q}(p)`. -/
noncomputable def phi (m q : ℕ) (h : Fin k → ℕ) (p : ℕ) [NeZero p] : ℕ :=
  p - omega m q h p

/-- A strict bound `omega < p` makes the complementary factor positive. -/
theorem phi_pos_of_omega_lt {m q p : ℕ} [NeZero p] {h : Fin k → ℕ}
    (hω : omega m q h p < p) : 0 < phi m q h p := by
  exact Nat.sub_pos_of_lt hω

/-- The real-valued cast of `phi` agrees with ordinary subtraction whenever
`omega ≤ p`. -/
theorem cast_phi {m q p : ℕ} [NeZero p] {h : Fin k → ℕ}
    (hω : omega m q h p ≤ p) : (phi m q h p : ℝ) = p - omega m q h p := by
  exact Nat.cast_sub hω

/-- If every shift is divisible by `p`, all first congruences have the same
solution and all second congruences have the same solution. -/
theorem omega_le_two_of_forall_dvd {m q p : ℕ} [NeZero p] {h : Fin k → ℕ}
    (hp : p.Prime) (hh : ∀ i, p ∣ h i) : omega m q h p ≤ 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  classical
  let cover : Finset (ZMod p) := linearSolutions 1 0 ∪ linearSolutions (m : ZMod p) (-1)
  have hsub : badResidues m q h p ⊆ cover := by
    intro a ha
    obtain ⟨i, hi⟩ := mem_badResidues.1 ha
    have hhi : (h i : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (h i) p).2 (hh i)
    have hprod : ((h i * q : ℕ) : ZMod p) = 0 := by simp [hhi]
    rcases hi with hi | hi
    · apply Finset.mem_union_left
      simp only [linearSolutions, Finset.mem_filter, Finset.mem_univ, true_and,
        one_mul, add_zero]
      simpa only [hprod, add_zero] using hi
    · apply Finset.mem_union_right
      simp only [linearSolutions, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa only [hprod, add_zero, sub_eq_add_neg] using hi
  calc
    omega m q h p ≤ cover.card := Finset.card_le_card hsub
    _ ≤ (linearSolutions (1 : ZMod p) 0).card +
        (linearSolutions (m : ZMod p) (-1)).card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := by
      apply Nat.add_le_add
      · exact card_linearSolutions_le_one _ _ (Or.inl one_ne_zero)
      · apply card_linearSolutions_le_one
        by_cases hm : (m : ZMod p) = 0
        · exact Or.inr (by simp)
        · exact Or.inl hm
    _ = 2 := by norm_num

/-- Maynard's exact small-prime calculation: for even `m` and all shifts even,
the only excluded residue modulo `2` is zero. -/
theorem omega_two_of_even {m q : ℕ} {h : Fin k → ℕ}
    (hk : 0 < k) (hm : Even m) (hh : ∀ i, 2 ∣ h i) : omega m q h 2 = 1 := by
  letI : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  classical
  have hm0 : (m : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff m 2).2 (even_iff_two_dvd.1 hm)
  have hbad : badResidues m q h 2 = {0} := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, hi⟩ := mem_badResidues.1 ha
      have hhi : (h i : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff (h i) 2).2 (hh i)
      have hprod : ((h i * q : ℕ) : ZMod 2) = 0 := by simp [hhi]
      have hfirst : a + ((h i * q : ℕ) : ZMod 2) = 0 := hi.resolve_right (by
        intro hsecond
        have hneg : (-1 : ZMod 2) = 0 := by
          simpa only [hm0, hprod, add_zero, zero_mul, zero_sub] using hsecond
        exact (neg_ne_zero.mpr one_ne_zero) hneg)
      have ha0 : a = 0 := by simpa only [hprod, add_zero] using hfirst
      simp [ha0]
    · intro ha
      have ha0 : a = 0 := by simpa using ha
      subst a
      apply mem_badResidues.2
      let i : Fin k := ⟨0, hk⟩
      have hhi : (h i : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff (h i) 2).2 (hh i)
      have hprod : ((h i * q : ℕ) : ZMod 2) = 0 := by simp [hhi]
      exact ⟨i, Or.inl (by simp only [hprod, add_zero])⟩
  simp [omega, hbad]

/-- One Euler factor in Maynard's singular series (5.2). -/
noncomputable def singularFactor (m q : ℕ) (h : Fin k → ℕ) (p : ℕ) [NeZero p] : ℝ :=
  (1 - (omega m q h p : ℝ) / p) * (1 - 1 / (p : ℝ)) ^ (-(2 * (k : ℤ)))

/-- The first part of an Euler factor is positive when `omega < p`. -/
theorem one_sub_omega_div_pos {m q p : ℕ} [NeZero p] {h : Fin k → ℕ}
    (hp : p.Prime) (hω : omega m q h p < p) :
    0 < 1 - (omega m q h p : ℝ) / p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hωR : (omega m q h p : ℝ) < p := by exact_mod_cast hω
  have : (omega m q h p : ℝ) / p < 1 := (div_lt_one hp0).2 hωR
  linarith

/-- Nonvanishing of a singular-series factor requires only `omega < p`. -/
theorem singularFactor_ne_zero_of_omega_lt {m q p : ℕ} [NeZero p] {h : Fin k → ℕ}
    (hp : p.Prime) (hω : omega m q h p < p) : singularFactor m q h p ≠ 0 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hfirst : 1 - (omega m q h p : ℝ) / p ≠ 0 :=
    ne_of_gt (one_sub_omega_div_pos hp hω)
  have hrecip : (1 : ℝ) / p < 1 := (div_lt_one hp0).2 hp1
  have hsecond : 1 - 1 / (p : ℝ) ≠ 0 := by linarith
  exact mul_ne_zero hfirst (zpow_ne_zero _ hsecond)

/-- A finite product of nonzero Euler factors is nonzero. This product form is
kept independent of a cutoff, so it can be instantiated with the primes `p ≤ y`
once the pointwise `omega < p` hypotheses are available. -/
theorem finite_singular_product_ne_zero {ι : Type*} {m q : ℕ} {h : Fin k → ℕ}
    {s : Finset ι} {p : ι → ℕ} [∀ i, NeZero (p i)]
    (hs : ∀ i ∈ s, (p i).Prime) (hω : ∀ i ∈ s, omega m q h (p i) < p i) :
    (∏ i ∈ s, singularFactor m q h (p i)) ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.2
  intro i hi
  exact singularFactor_ne_zero_of_omega_lt (hs i hi) (hω i hi)

/-- Every prime at most `w` divides the shifts used by Maynard. -/
theorem scaledShifts_primorial_dvd {w p : ℕ} {r : Fin k → ℕ}
    (hp : p.Prime) (hpw : p ≤ w) (i : Fin k) : p ∣ scaledShifts (primorial w) r i := by
  exact dvd_mul_of_dvd_right (hp.dvd_primorial_iff.2 hpw) (r i)

/-- The scaled prime-index shifts are admissible at every prime factor of the
small-prime product, with residue one as an explicit witness. -/
theorem admissibleAt_scaledShifts_primorial {w p : ℕ} {r : Fin k → ℕ}
    (hp : p.Prime) (hpw : p ≤ w) : AdmissibleAt (scaledShifts (primorial w) r) p := by
  exact admissibleAt_scaledShifts_of_dvd hp (hp.dvd_primorial_iff.2 hpw)

/-- The upper bound `omega ≤ 2` at every prime in the small-prime product. -/
theorem omega_le_two_scaledShifts_primorial {m q w p : ℕ} [NeZero p] {r : Fin k → ℕ}
    (hp : p.Prime) (hpw : p ≤ w) : omega m q (scaledShifts (primorial w) r) p ≤ 2 := by
  exact omega_le_two_of_forall_dvd hp (scaledShifts_primorial_dvd hp hpw)

/-- The exact binary Euler factor for Maynard's scaled shifts. -/
theorem omega_two_scaledShifts_primorial {m q w : ℕ} {r : Fin k → ℕ}
    (hk : 0 < k) (hm : Even m) (hw : 2 ≤ w) :
    omega m q (scaledShifts (primorial w) r) 2 = 1 := by
  exact omega_two_of_even hk hm (scaledShifts_primorial_dvd Nat.prime_two hw)

/-- All singular-series factors at primes `p ≤ w` are nonzero for Maynard's
scaled shifts and even `m`. At `p = 2` this uses `omega = 1`; at odd primes it
uses `omega ≤ 2 < p`. This is precisely the nonvanishing input stated after
(5.2), kept separate from the later asymptotic evaluation of the product. -/
theorem singularFactor_scaledShifts_primorial_ne_zero {m q w p : ℕ} [NeZero p]
    {r : Fin k → ℕ} (hk : 0 < k) (hm : Even m) (hp : p.Prime) (hpw : p ≤ w) :
    singularFactor m q (scaledShifts (primorial w) r) p ≠ 0 := by
  apply singularFactor_ne_zero_of_omega_lt hp
  by_cases hp2 : p = 2
  · subst p
    rw [omega_two_scaledShifts_primorial hk hm hpw]
    norm_num
  · have hp3 : 2 < p := by
      have := hp.two_le
      omega
    exact lt_of_le_of_lt (omega_le_two_scaledShifts_primorial hp hpw) hp3

end Erdos4.GPY


set_option autoImplicit false

namespace Erdos4.GPY

open scoped BigOperators

variable {k : ℕ}

/-- The finite singular product through `y`, indexed by the primes in
`Nat.primesLE y`. The subtype carries exactly the nonzero-prime instance
needed by `singularFactor`. -/
noncomputable def singularSeriesUpTo (y : ℝ) (m q : ℕ) (h : Fin k → ℕ) : ℝ :=
  ∏ p : {p // p ∈ Nat.primesLE ⌊y⌋₊},
    @singularFactor k m q h p.1 ⟨(Nat.prime_of_mem_primesLE p.2).ne_zero⟩

end Erdos4.GPY


