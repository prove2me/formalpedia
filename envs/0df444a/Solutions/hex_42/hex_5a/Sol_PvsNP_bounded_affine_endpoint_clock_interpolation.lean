-- Prove2me | solution 1 for PvsNP.bounded_affine_endpoint_clock_interpolation
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T02:34:44.873955+00:00
-- url     : https://prove2.me/submissions/c19420ce-f1f0-4309-a946-22b26331e4e1

import Mathlib

set_option autoImplicit false

set_option autoImplicit false

namespace PvsNP.BoundedAffineSLP

/-- An affine specification on the inputs allowed by the guards. -/
def AffineOn (domain : Set ℤ) (value : ℤ → ℤ) : Prop :=
  ∃ slope offset : ℚ, ∀ x ∈ domain, (value x : ℚ) = slope * (x : ℚ) + offset

structure AnchoredAffine where
  origin : ℤ
  originValue : ℤ
  numerator : ℤ
  denominator : ℤ

def AnchoredAffine.eval (s : AnchoredAffine) (x : ℤ) : ℚ :=
  (s.originValue : ℚ) + ((s.numerator : ℚ) / (s.denominator : ℚ)) *
    ((x : ℚ) - (s.origin : ℚ))

def AnchoredAffine.Bounded (s : AnchoredAffine) (inputCap outputCap : ℤ) : Prop :=
  0 ≤ s.origin ∧ s.origin ≤ inputCap ∧
  0 ≤ s.originValue ∧ s.originValue ≤ outputCap ∧
  |s.numerator| ≤ outputCap ∧ 0 < s.denominator ∧ s.denominator ≤ inputCap

/-- Two distinct legal inputs recover the entire affine graph on its domain. -/
theorem interpolate_exact {domain : Set ℤ} {value : ℤ → ℤ}
    (affine : AffineOn domain value) {x₀ x₁ : ℤ}
    (in₀ : x₀ ∈ domain) (in₁ : x₁ ∈ domain) (distinct : x₀ ≠ x₁) :
    ∀ x ∈ domain,
      (⟨x₀, value x₀, value x₁ - value x₀, x₁ - x₀⟩ : AnchoredAffine).eval x = value x := by
  obtain ⟨slope, offset, exactValue⟩ := affine
  have denominator_ne : (x₁ : ℚ) - (x₀ : ℚ) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast distinct.symm)
  have recoveredSlope :
      ((value x₁ : ℚ) - (value x₀ : ℚ)) / ((x₁ : ℚ) - (x₀ : ℚ)) = slope := by
    apply (div_eq_iff denominator_ne).2
    rw [exactValue x₁ in₁, exactValue x₀ in₀]
    ring
  intro x inDomain
  simp only [AnchoredAffine.eval, Int.cast_sub]
  rw [recoveredSlope, exactValue x₀ in₀, exactValue x inDomain]
  ring

/-- Reconstructing an affine graph requires only integers bounded by the
input and output caps. This also bounds the unreduced slope data. -/
theorem interpolate_bounded {domain : Set ℤ} {value : ℤ → ℤ}
    (affine : AffineOn domain value) (inputCap outputCap : ℤ)
    (inputs : ∀ x ∈ domain, 0 ≤ x ∧ x ≤ inputCap)
    (outputs : ∀ x ∈ domain, 0 ≤ value x ∧ value x ≤ outputCap)
    {x₀ x₁ : ℤ} (in₀ : x₀ ∈ domain) (in₁ : x₁ ∈ domain) (ordered : x₀ < x₁) :
    ∃ s : AnchoredAffine, s.origin = x₀ ∧ s.denominator = x₁ - x₀ ∧
      s.Bounded inputCap outputCap ∧ ∀ x ∈ domain, s.eval x = value x := by
  obtain ⟨nonneg₀, le₀⟩ := inputs x₀ in₀
  obtain ⟨_, le₁⟩ := inputs x₁ in₁
  obtain ⟨valueNonneg₀, valueLe₀⟩ := outputs x₀ in₀
  obtain ⟨valueNonneg₁, valueLe₁⟩ := outputs x₁ in₁
  refine ⟨⟨x₀, value x₀, value x₁ - value x₀, x₁ - x₀⟩, rfl, rfl, ?_, ?_⟩
  · have numeratorLe : |value x₁ - value x₀| ≤ outputCap :=
      abs_le.2 ⟨by omega, by omega⟩
    have denominatorLe : x₁ - x₀ ≤ inputCap := by omega
    exact ⟨nonneg₀, le₀, valueNonneg₀, valueLe₀, numeratorLe,
      sub_pos.mpr ordered, denominatorLe⟩
  · exact interpolate_exact affine in₀ in₁ (ne_of_lt ordered)

/-- A singleton has an exact constant extension with denominator one,
regardless of the coefficients of the formula before normalization. -/
theorem singleton_constant {value : ℤ → ℤ} (x₀ : ℤ) :
    ∀ x ∈ ({x₀} : Set ℤ), (⟨x₀, value x₀, 0, 1⟩ : AnchoredAffine).eval x = value x := by
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  simp [AnchoredAffine.eval]

/-- The final position and the elapsed time can share the same two domain
points. Their slope numerators are controlled by their respective caps. -/
theorem joint_bounded_interpolation {domain : Set ℤ} {endpoint duration : ℤ → ℤ}
    (endpointAffine : AffineOn domain endpoint) (durationAffine : AffineOn domain duration)
    (positionCap timeCap : ℤ)
    (inputs : ∀ x ∈ domain, 0 ≤ x ∧ x ≤ positionCap)
    (endpoints : ∀ x ∈ domain, 0 ≤ endpoint x ∧ endpoint x ≤ positionCap)
    (durations : ∀ x ∈ domain, 0 ≤ duration x ∧ duration x ≤ timeCap)
    {x₀ x₁ : ℤ} (in₀ : x₀ ∈ domain) (in₁ : x₁ ∈ domain) (ordered : x₀ < x₁) :
    ∃ position clock : AnchoredAffine,
      position.origin = clock.origin ∧ position.denominator = clock.denominator ∧
      position.Bounded positionCap positionCap ∧ clock.Bounded positionCap timeCap ∧
      ∀ x ∈ domain, position.eval x = endpoint x ∧ clock.eval x = duration x := by
  obtain ⟨position, posOrigin, posDenom, posBound, posExact⟩ :=
    interpolate_bounded endpointAffine positionCap positionCap inputs endpoints in₀ in₁ ordered
  obtain ⟨clock, clockOrigin, clockDenom, clockBound, clockExact⟩ :=
    interpolate_bounded durationAffine positionCap timeCap inputs durations in₀ in₁ ordered
  exact ⟨position, clock, posOrigin.trans clockOrigin.symm, posDenom.trans clockDenom.symm,
    posBound, clockBound, fun x hx => ⟨posExact x hx, clockExact x hx⟩⟩


/-- Pull back an integrality requirement and a residue guard through
the same affine graph equation. -/
theorem rational_residue_pullback (a b d modulus residue x : ℤ) :
    (∃ y : ℤ, d * y = a * x + b ∧ y ≡ residue [ZMOD modulus]) ↔
      a * x + b ≡ d * residue [ZMOD d * modulus] := by
  constructor
  · rintro ⟨y, hy, residueGuard⟩
    rw [← hy]
    exact residueGuard.mul_left'
  · intro guard
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp guard
    refine ⟨residue - modulus * k, ?_, ?_⟩
    · calc
        d * (residue - modulus * k) = d * residue - d * modulus * k := by ring
        _ = a * x + b := by linarith only [hk]
    · exact Int.modEq_iff_dvd.mpr ⟨k, by ring⟩

/-- Once an affine congruence has a solution, all its solutions form one
progression, with the common factor removed from its modulus. -/
theorem anchored_residue_pullback {a b modulus residue origin : ℤ}
    (positive : 0 < modulus) (anchor : a * origin + b ≡ residue [ZMOD modulus]) (x : ℤ) :
    a * x + b ≡ residue [ZMOD modulus] ↔
      x ≡ origin [ZMOD modulus / (modulus.gcd a : ℤ)] := by
  let divisor : ℤ := modulus.gcd a
  have divisorModulus : divisor ∣ modulus := Int.gcd_dvd_left _ _
  have divisorSlope : divisor ∣ a := Int.gcd_dvd_right _ _
  constructor
  · intro guard
    have same : a * x ≡ a * origin [ZMOD modulus] := by
      convert (guard.trans anchor.symm).sub_right b using 1 <;> ring
    exact Int.ModEq.cancel_left_div_gcd positive same
  · intro guard
    have reduced : x ≡ origin [ZMOD modulus / divisor] := guard
    have restored : divisor * x ≡ divisor * origin [ZMOD modulus] := by
      have scaled : divisor * x ≡ divisor * origin [ZMOD divisor * (modulus / divisor)] :=
        reduced.mul_left'
      rwa [Int.mul_ediv_cancel' divisorModulus] at scaled
    have scaled := restored.mul_left (a / divisor)
    rw [← mul_assoc, ← mul_assoc, Int.ediv_mul_cancel divisorSlope] at scaled
    exact (scaled.add_right b).trans anchor

/-- Bézout's identity decides whether the first guarded domain is empty
before any interval caps are applied. -/
theorem affine_residue_solvable (a b modulus residue : ℤ) :
    (∃ x : ℤ, a * x + b ≡ residue [ZMOD modulus]) ↔
      (modulus.gcd a : ℤ) ∣ residue - b := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hx
    have rewrite : residue - b = modulus * k + a * x := by linarith only [hk]
    rw [rewrite]
    exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
  · rintro ⟨k, hk⟩
    refine ⟨Int.gcdB modulus a * k, Int.modEq_iff_dvd.mpr ⟨Int.gcdA modulus a * k, ?_⟩⟩
    calc
      residue - (a * (Int.gcdB modulus a * k) + b) =
          (residue - b) - a * (Int.gcdB modulus a * k) := by ring
      _ = modulus * (Int.gcdA modulus a * k) := by
        rw [hk, Int.gcd_eq_gcd_ab]
        ring


/-- Two compatible residues can be merged using a common anchor and the
least common multiple of their moduli. -/
theorem intersect_residue_classes {m n r s origin : ℤ}
    (anchorLeft : origin ≡ r [ZMOD m]) (anchorRight : origin ≡ s [ZMOD n]) (x : ℤ) :
    (x ≡ r [ZMOD m] ∧ x ≡ s [ZMOD n]) ↔ x ≡ origin [ZMOD m.lcm n] := by
  rw [← Int.modEq_and_modEq_iff_modEq_lcm]
  exact and_congr
    ⟨fun h => h.trans anchorLeft.symm, fun h => h.trans anchorLeft⟩
    ⟨fun h => h.trans anchorRight.symm, fun h => h.trans anchorRight⟩


/-- The compatibility condition for two residue guards does not require
enumerating a period of their common refinement. -/
theorem residue_intersection_solvable (m n r s : ℤ) :
    (∃ x : ℤ, x ≡ r [ZMOD m] ∧ x ≡ s [ZMOD n]) ↔ (n.gcd m : ℤ) ∣ s - r := by
  rw [← affine_residue_solvable m r n s]
  constructor
  · rintro ⟨x, left, right⟩
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp left
    refine ⟨-k, ?_⟩
    have same : m * (-k) + r = x := by
      calc
        m * (-k) + r = r - m * k := by ring
        _ = x := by rw [← hk]; ring
    rwa [same]
  · rintro ⟨k, right⟩
    exact ⟨m * k + r, Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩, right⟩

/-- An affine position or cost guard cuts out an interval of integer starts,
including the case where the cost slope is negative. -/
theorem affine_interval_pullback (slope offset lo hi : ℚ) :
    Set.OrdConnected {x : ℤ | slope * (x : ℚ) + offset ∈ Set.Icc lo hi} := by
  let f (x : ℤ) : ℚ := slope * (x : ℚ) + offset
  change Set.OrdConnected (f ⁻¹' Set.Icc lo hi)
  by_cases positive : 0 ≤ slope
  · refine Set.ordConnected_Icc.preimage_mono ?_
    intro x y hxy
    have castOrder : (x : ℚ) ≤ (y : ℚ) := by exact_mod_cast hxy
    exact add_le_add (mul_le_mul_of_nonneg_left castOrder positive) (le_rfl (a := offset))
  · refine Set.ordConnected_Icc.preimage_anti ?_
    intro x y hxy
    have castOrder : (x : ℚ) ≤ (y : ℚ) := by exact_mod_cast hxy
    exact add_le_add (mul_le_mul_of_nonpos_left castOrder (le_of_not_ge positive))
      (le_rfl (a := offset))

/-- On the exact merge domain, the composed endpoint and the additive
elapsed time are again affine graphs. -/
theorem merge_affine_on {domainLeft domainRight : Set ℤ}
    {endLeft endRight costLeft costRight : ℤ → ℤ} (cap : ℤ)
    (leftEndpoint : AffineOn domainLeft endLeft) (rightEndpoint : AffineOn domainRight endRight)
    (leftCost : AffineOn domainLeft costLeft) (rightCost : AffineOn domainRight costRight) :
    let merged := {x | x ∈ domainLeft ∧ endLeft x ∈ domainRight ∧
      costLeft x + costRight (endLeft x) ≤ cap}
    AffineOn merged (fun x => endRight (endLeft x)) ∧
      AffineOn merged (fun x => costLeft x + costRight (endLeft x)) := by
  obtain ⟨p, q, exactLeft⟩ := leftEndpoint
  obtain ⟨r, s, exactRight⟩ := rightEndpoint
  obtain ⟨u, v, exactLeftCost⟩ := leftCost
  obtain ⟨w, z, exactRightCost⟩ := rightCost
  refine ⟨⟨r * p, r * q + s, ?_⟩, ⟨u + w * p, v + w * q + z, ?_⟩⟩
  · rintro x ⟨inLeft, inRight, _⟩
    rw [exactRight _ inRight, exactLeft _ inLeft]
    ring
  · rintro x ⟨inLeft, inRight, _⟩
    rw [Int.cast_add, exactRightCost _ inRight, exactLeftCost _ inLeft, exactLeft _ inLeft]
    ring

end PvsNP.BoundedAffineSLP

theorem solution (domain : Set ℤ) (endpoint duration : ℤ → ℤ) (positionCap timeCap x₀ x₁ : ℤ)
    (endpointAffine : ∃ a b : ℚ, ∀ x ∈ domain, (endpoint x : ℚ) = a * (x : ℚ) + b)
    (durationAffine : ∃ a b : ℚ, ∀ x ∈ domain, (duration x : ℚ) = a * (x : ℚ) + b)
    (inside : ∀ x ∈ domain, 0 ≤ x ∧ x ≤ positionCap)
    (endpointBounds : ∀ x ∈ domain, 0 ≤ endpoint x ∧ endpoint x ≤ positionCap)
    (timeBounds : ∀ x ∈ domain, 0 ≤ duration x ∧ duration x ≤ timeCap)
    (first : x₀ ∈ domain) (second : x₁ ∈ domain) (ordered : x₀ < x₁) :
    let stride := x₁ - x₀
    let endpointDiff := endpoint x₁ - endpoint x₀
    let timeDiff := duration x₁ - duration x₀
    0 < stride ∧ stride ≤ positionCap ∧ |endpointDiff| ≤ positionCap ∧ |timeDiff| ≤ timeCap ∧
      ∀ x ∈ domain,
        (endpoint x₀ : ℚ) + ((endpointDiff : ℚ) / (stride : ℚ)) * ((x : ℚ) - (x₀ : ℚ)) =
          (endpoint x : ℚ) ∧
        (duration x₀ : ℚ) + ((timeDiff : ℚ) / (stride : ℚ)) * ((x : ℚ) - (x₀ : ℚ)) =
          (duration x : ℚ) := by
  have separation : 0 < x₁ - x₀ := sub_pos.mpr ordered
  have strideBound : x₁ - x₀ ≤ positionCap := by
    have start := (inside x₀ first).1
    have stop := (inside x₁ second).2
    omega
  have positionBound : |endpoint x₁ - endpoint x₀| ≤ positionCap := by
    have h₀ := endpointBounds x₀ first
    have h₁ := endpointBounds x₁ second
    exact abs_le.mpr ⟨by omega, by omega⟩
  have clockBound : |duration x₁ - duration x₀| ≤ timeCap := by
    have h₀ := timeBounds x₀ first
    have h₁ := timeBounds x₁ second
    exact abs_le.mpr ⟨by omega, by omega⟩
  refine ⟨separation, strideBound, positionBound, clockBound, ?_⟩
  intro x mem
  exact ⟨PvsNP.BoundedAffineSLP.interpolate_exact endpointAffine first second (ne_of_lt ordered) x mem,
    PvsNP.BoundedAffineSLP.interpolate_exact durationAffine first second (ne_of_lt ordered) x mem⟩
