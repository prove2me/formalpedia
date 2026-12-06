-- Prove2me | Definitions.hex_0a.hex_4e.Def_RNotes_PartIII_Chapter06_EtaQuotientModularity
-- name    : RNotes_PartIII_Chapter06_EtaQuotientModularity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:43:36.472556+00:00
-- url     : https://prove2.me/theorems/0a4e4072-5ebc-547c-bdc8-2ca940c90038
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.EtaQuotientModularity
-- statement:
--   Support module `RNotes.PartIII.Chapter06.EtaQuotientModularity` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 80 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.EtaQuotientModularity of the rnote repository at 10f18208.

import Mathlib
import Definitions.hex_37.hex_bf.Def_RNotes_PartIII_Chapter06_EtaModularTransformations
import Definitions.hex_ed.hex_a9.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EulerAnalytic
import Definitions.hex_cb.hex_78.Def_RNotes_Upstream_Gamma0Index
import Definitions.hex_c6.hex_99.Def_RNotes_Upstream_SturmGamma0
import Definitions.hex_07.hex_dc.Def_RNotes_Upstream_EtaQuotientSlash

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Eta quotients of level Gamma0(N) and the characteristic-zero Sturm bound

All numerical invariants are computed over the correct finite divisor set.
The index formula and the Sturm bound are proved in `RNotes.Upstream.Gamma0Index`
and `RNotes.Upstream.SturmGamma0`; slash invariance (Newman's criterion) is proved in
`RNotes.Upstream.EtaQuotientSlash`.
-/

namespace RNotes.PartIII.Chapter06.EtaQuotientModularity

open Filter Set UpperHalfPlane
open Matrix Matrix.SpecialLinearGroup
open scoped BigOperators MatrixGroups ModularForm Manifold Topology

/-- The actual subgroup used by Mathlib's bundled modular forms. -/
abbrev Gamma0Real (N : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ))

/-- Signed exponents; exponents outside the divisors of N are ignored. -/
noncomputable def etaQuotient (N : ℕ) (r : ℕ → ℤ) (z : ℂ) : ℂ :=
  ∏ d ∈ N.divisors, ModularForm.eta ((d : ℂ) * z) ^ (r d)

noncomputable def etaQuotientH (N : ℕ) (r : ℕ → ℤ) (τ : ℍ) : ℂ :=
  etaQuotient N r (τ : ℂ)

/-- Exact half-sum, without integer truncation. -/
def etaQuotientWeight (N : ℕ) (r : ℕ → ℤ) : ℚ :=
  ((∑ d ∈ N.divisors, r d : ℤ) : ℚ) / 2

def etaInfinityNumerator (N : ℕ) (r : ℕ → ℤ) : ℤ :=
  ∑ d ∈ N.divisors, (d : ℤ) * r d

def etaZeroNumerator (N : ℕ) (r : ℕ → ℤ) : ℤ :=
  ∑ d ∈ N.divisors, ((N / d : ℕ) : ℤ) * r d

/-- Positive rational character argument. For even integral weight,
a rational square gives trivial character on Gamma0(N). -/
def etaCharacterArgument (N : ℕ) (r : ℕ → ℤ) : ℚ :=
  ∏ d ∈ N.divisors, (d : ℚ) ^ (r d)

/-- Width at a reduced cusp a/c. In this formula c=0 is infinity. -/
def etaQuotientCuspWidth (N c : ℕ) : ℚ :=
  (N : ℚ) / (Nat.gcd (c * c) N : ℚ)

/-- Ligozat order in the local parameter exp(2*pi*i*tau / width).
Valid for N > 0. For the finite cusp test it suffices to use c | N. -/
def etaQuotientCuspOrder (N c : ℕ) (r : ℕ → ℤ) : ℚ :=
  etaQuotientCuspWidth N c / 24 *
    ∑ d ∈ N.divisors, (Nat.gcd c d : ℚ)^2 * (r d : ℚ) / (d : ℚ)

lemma etaQuotientWeight_eq_iff (N : ℕ) (r : ℕ → ℤ) (k : ℤ) :
    etaQuotientWeight N r = (k : ℚ) ↔
      (∑ d ∈ N.divisors, r d) = k * 2 := by
  unfold etaQuotientWeight
  rw [div_eq_iff (by norm_num : (2 : ℚ) ≠ 0)]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

lemma divisor_cast_ne_zero {N d : ℕ} (hd : d ∈ N.divisors) :
    (d : ℚ) ≠ 0 := by
  exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'

private lemma divisor_nonzero_of_multiple_nonzero {m n : ℕ}
    (hn : n ≠ 0) (h : m ∣ n) : m ≠ 0 := by
  intro hm
  obtain ⟨t, ht⟩ := h
  exact hn (by simpa [hm] using ht)

lemma etaQuotientCuspWidth_pos (N c : ℕ) (hN : 0 < N) :
    0 < etaQuotientCuspWidth N c := by
  unfold etaQuotientCuspWidth
  have hg : Nat.gcd (c*c) N ≠ 0 :=
    divisor_nonzero_of_multiple_nonzero hN.ne' (Nat.gcd_dvd_right _ _)
  apply div_pos
  · exact_mod_cast hN
  · exact_mod_cast Nat.pos_of_ne_zero hg

/-- Equality with the usual c*gcd(c,N/c) denominator for c dividing N. -/
lemma etaQuotientCuspWidth_of_dvd (N c : ℕ) (hc : c ∣ N) :
    etaQuotientCuspWidth N c =
      (N : ℚ) / ((c : ℚ) * (Nat.gcd c (N/c) : ℚ)) := by
  have he : c * (N / c) = N := Nat.mul_div_cancel' hc
  have hg : Nat.gcd (c*c) N = c * Nat.gcd c (N/c) := by
    calc
      _ = Nat.gcd (c*c) (c*(N/c)) :=
        congrArg (Nat.gcd (c*c)) he.symm
      _ = _ := by rw [Nat.gcd_mul_left]
  rw [etaQuotientCuspWidth, hg, Nat.cast_mul]

lemma etaQuotientCuspWidth_integral (N c : ℕ) :
    etaQuotientCuspWidth N c =
      ((N / Nat.gcd (c*c) N : ℕ) : ℚ) := by
  unfold etaQuotientCuspWidth
  exact (Nat.cast_div_charZero (Nat.gcd_dvd_right (c*c) N)).symm

lemma etaQuotientCuspWidth_infty (N : ℕ) (hN : N ≠ 0) :
    etaQuotientCuspWidth N 0 = 1 := by
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  simp [etaQuotientCuspWidth, hNq]

lemma etaQuotientCuspWidth_at_level (N : ℕ) (hN : N ≠ 0) :
    etaQuotientCuspWidth N N = 1 := by
  have hg : Nat.gcd (N*N) N = N :=
    Nat.gcd_eq_right ⟨N, rfl⟩
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  simp [etaQuotientCuspWidth, hg, hNq]

lemma etaQuotientCuspWidth_at_zero (N : ℕ) :
    etaQuotientCuspWidth N 1 = N := by
  simp [etaQuotientCuspWidth]

/-- Order at infinity is the first congruence numerator divided by 24. -/
lemma etaQuotientCuspOrder_infty (N : ℕ) (r : ℕ → ℤ)
    (hN : N ≠ 0) :
    etaQuotientCuspOrder N 0 r = (etaInfinityNumerator N r : ℚ)/24 := by
  unfold etaQuotientCuspOrder
  rw [etaQuotientCuspWidth_infty N hN]
  have hsum :
      (∑ d ∈ N.divisors,
          (Nat.gcd 0 d : ℚ)^2 * (r d : ℚ) / (d : ℚ)) =
        (etaInfinityNumerator N r : ℚ) := by
    unfold etaInfinityNumerator
    push_cast
    apply Finset.sum_congr rfl
    intro d hd
    simp only [Nat.gcd_zero_left]
    field_simp [divisor_cast_ne_zero hd] <;> ring
  rw [hsum]
  ring

/-- c=N represents the cusp infinity in the divisor-indexed test. -/
lemma etaQuotientCuspOrder_at_level (N : ℕ) (r : ℕ → ℤ)
    (hN : N ≠ 0) :
    etaQuotientCuspOrder N N r = (etaInfinityNumerator N r : ℚ)/24 := by
  unfold etaQuotientCuspOrder
  rw [etaQuotientCuspWidth_at_level N hN]
  have hsum :
      (∑ d ∈ N.divisors,
          (Nat.gcd N d : ℚ)^2 * (r d : ℚ) / (d : ℚ)) =
        (etaInfinityNumerator N r : ℚ) := by
    unfold etaInfinityNumerator
    push_cast
    apply Finset.sum_congr rfl
    intro d hd
    rw [Nat.gcd_eq_right (Nat.dvd_of_mem_divisors hd)]
    field_simp [divisor_cast_ne_zero hd] <;> ring
  rw [hsum]
  ring

/-- Order at the cusp 0 is the second congruence numerator divided by 24. -/
lemma etaQuotientCuspOrder_at_zero (N : ℕ) (r : ℕ → ℤ) :
    etaQuotientCuspOrder N 1 r = (etaZeroNumerator N r : ℚ)/24 := by
  unfold etaQuotientCuspOrder
  rw [etaQuotientCuspWidth_at_zero]
  unfold etaZeroNumerator
  simp only [Nat.gcd_one_left, Nat.cast_one, one_pow, one_mul,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd)]
  ring

/-- Useful for holomorphic eta PRODUCTS: no separate cusp table needed. -/
lemma etaQuotientCuspOrder_nonneg_of_nonneg (N c : ℕ) (r : ℕ → ℤ)
    (hr : ∀ d ∈ N.divisors, 0 ≤ r d) :
    0 ≤ etaQuotientCuspOrder N c r := by
  unfold etaQuotientCuspOrder
  apply mul_nonneg
  · unfold etaQuotientCuspWidth
    positivity
  · apply Finset.sum_nonneg
    intro d hd
    have hrq : 0 ≤ (r d : ℚ) := by exact_mod_cast hr d hd
    positivity

/-- The exact arithmetic hypotheses for the TRIVIAL-character version
of the eta quotient modularity criterion. No analytic conclusion is
hidden in these hypotheses. -/
structure EtaQuotientCriterion (N : ℕ) (r : ℕ → ℤ) (k : ℤ) : Prop where
  level_pos : 0 < N
  weight_nonneg : 0 ≤ k
  weight_eq : etaQuotientWeight N r = (k : ℚ)
  even_weight : Even k
  infinity_congruence : (24 : ℤ) ∣ etaInfinityNumerator N r
  zero_congruence : (24 : ℤ) ∣ etaZeroNumerator N r
  square_character : ∃ s : ℚ, etaCharacterArgument N r = s^2
  cusp_nonneg : ∀ c ∈ N.divisors, 0 ≤ etaQuotientCuspOrder N c r

/-! ## Actual upper-half-plane function -/

lemma eta_scaled_mem_upper {N d : ℕ} (hd : d ∈ N.divisors)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    (d : ℂ)*z ∈ upperHalfPlaneSet := by
  have hdR : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast Nat.pos_of_mem_divisors hd
  change 0 < z.im at hz
  change 0 < ((d : ℂ)*z).im
  simpa [Complex.mul_im] using mul_pos hdR hz

theorem etaQuotient_ne_zero (N : ℕ) (r : ℕ → ℤ)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    etaQuotient N r z ≠ 0 := by
  unfold etaQuotient
  apply Finset.prod_ne_zero_iff.mpr
  intro d hd
  exact zpow_ne_zero _ (ModularForm.eta_ne_zero (eta_scaled_mem_upper hd hz))

/-- Negative exponents cause no poles in the upper half-plane:
eta itself is nonzero there. -/
theorem etaQuotient_differentiableOn (N : ℕ) (r : ℕ → ℤ) :
    DifferentiableOn ℂ (etaQuotient N r) upperHalfPlaneSet := by
  intro z hz
  have hfactor : ∀ d ∈ N.divisors,
      DifferentiableAt ℂ
        (fun w : ℂ => ModularForm.eta ((d : ℂ)*w) ^ (r d)) z := by
    intro d hd
    have hdz := eta_scaled_mem_upper hd hz
    have hscale : DifferentiableAt ℂ (fun w : ℂ => (d : ℂ)*w) z := by
      fun_prop
    have hη : DifferentiableAt ℂ
        (fun w : ℂ => ModularForm.eta ((d : ℂ)*w)) z :=
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hdz).comp z hscale
    exact hη.zpow (Or.inl (ModularForm.eta_ne_zero hdz))
  classical
  have go : ∀ s : Finset ℕ, s ⊆ N.divisors →
      DifferentiableAt ℂ
        (fun w : ℂ => ∏ d ∈ s, ModularForm.eta ((d : ℂ)*w) ^ (r d)) z := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro hs
        simp
    | @insert a s ha ih =>
        intro hs
        have hfa := hfactor a (hs (Finset.mem_insert_self _ _))
        have hrest := ih (fun d hd => hs (Finset.mem_insert_of_mem hd))
        simpa only [Finset.prod_insert ha] using hfa.fun_mul hrest
  exact (go N.divisors (fun _ h => h)).differentiableWithinAt

lemma etaQuotient_holo (N : ℕ) (r : ℕ → ℤ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (etaQuotientH N r) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine (etaQuotient_differentiableOn N r).congr ?_
  intro z hz
  change 0 < z.im at hz
  simp [Function.comp_def, etaQuotientH,
    UpperHalfPlane.ofComplex_apply_of_im_pos hz]

/-! ## Analytic producers

The first is the Newman/Gordon-Hughes eta multiplier calculation; the second is the
actual leading term at a rational cusp. The following construction
does not assume modularity of a formal q-series.
-/

theorem etaQuotient_slash_invariant
    (N : ℕ) (r : ℕ → ℤ) (k : ℤ)
    (hN : 0 < N)
    (hw : etaQuotientWeight N r = (k : ℚ))
    (heven : Even k)
    (hI : (24 : ℤ) ∣ etaInfinityNumerator N r)
    (h0 : (24 : ℤ) ∣ etaZeroNumerator N r)
    (hsq : ∃ s : ℚ, etaCharacterArgument N r = s^2) :
    ∀ γ ∈ Gamma0Real N, (etaQuotientH N r ∣[k] γ) = etaQuotientH N r := by
  exact RNotes.Upstream.EtaQuotientSlash.etaProd_slash_invariant N r k hN
    ((etaQuotientWeight_eq_iff N r k).mp hw) heven hI h0 hsq

/-- Multiply a cusp translate by the inverse leading exponential.
rho is the order divided by the cusp width, not the order itself. -/
noncomputable def cuspNormalize (ρ : ℚ) (τ : ℍ) : ℂ :=
  Complex.exp (-((2 * Real.pi * (ρ : ℝ) : ℝ) : ℂ) *
    Complex.I * (τ : ℂ))


-- Only the exact individual eta multiplier is used here; its product
-- character need not be trivial to obtain the leading term at a cusp.
noncomputable section
private abbrev rawDen (c d : ℤ) (z : ℂ) : ℂ := (c : ℂ)*z+(d : ℂ)
private abbrev rawMob (a b c d : ℤ) (z : ℂ) : ℂ :=
  ((a : ℂ)*z+(b : ℂ))/rawDen c d z
end

private lemma rawDen_pos_ne {c d : ℤ} (hc : 0 < c) {z : ℂ}
    (hz : 0 < z.im) : rawDen c d z ≠ 0 := by
  intro h
  have hi : 0 < (rawDen c d z).im := by
    have hc' : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    simpa [rawDen, Complex.add_im, Complex.mul_im] using mul_pos hc' hz
  rw [h,Complex.zero_im] at hi
  exact (lt_irrefl 0) hi

-- Extend the already proved normalized positive-c matrix transformation
-- by an integral translation of its image.
private theorem eta_positive_c (a b c d : ℤ) (hc : 0 < c)
    (hdet : a*d-b*c=1) :
    ∃ K : ℂ, K ≠ 0 ∧ ∀ z : ℂ, 0 < z.im →
      ModularForm.eta (rawMob a b c d z) =
        K*EtaSPhase.sFactor (rawDen c d z)*ModularForm.eta z := by
  let m : ℤ := a/c
  let A : ℕ := (a%c).toNat
  let C : ℕ := c.toNat
  let B : ℤ := b-m*d
  have hAc : (A : ℤ) = a%c :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hc.ne')
  have hCc : (C : ℤ) = c := Int.toNat_of_nonneg hc.le
  have hC : 0 < C := by omega
  have hAC : A < C := by
    have hh := Int.emod_lt_of_pos a hc
    omega
  have ha : a = (A : ℤ)+m*c := by
    rw [hAc]
    dsimp [m]
    have hh := Int.emod_add_ediv_mul a c
    omega
  have hdet' : (A : ℤ)*d-B*(C : ℤ)=1 := by
    rw [hCc]
    dsimp only [B]
    linear_combination hdet-d*ha
  let K := EtaTranslations.tPower m * EtaEuclideanArithmetic.phaseFactor A C d
  refine ⟨K,mul_ne_zero (Complex.exp_ne_zero _)
    (EtaModularTransformations.eta_phase_ne_zero A C d),?_⟩
  intro z hz
  have hden := rawDen_pos_ne (d := d) hc hz
  have hAc' : (a : ℂ) = (A : ℂ)+(m : ℂ)*(c : ℂ) := by exact_mod_cast ha
  have hCc' : (C : ℂ) = (c : ℂ) := by exact_mod_cast hCc
  have hB' : (B : ℂ) = (b : ℂ)-(m : ℂ)*(d : ℂ) := by
    dsimp [B]
    push_cast <;> rfl
  have hmob : rawMob a b c d z =
      EtaSCocycle.mobius A B C d z + (m : ℂ) := by
    unfold EtaSCocycle.mobius
    push_cast
    change ((a : ℂ)*z+(b : ℂ))/rawDen c d z =
      ((A : ℂ)*z+(B : ℂ))/((C : ℂ)*z+(d : ℂ))+(m : ℂ)
    rw [hCc',hAc',hB']
    change _ = ((A : ℂ)*z+((b : ℂ)-(m : ℂ)*(d : ℂ)))/rawDen c d z+(m : ℂ)
    field_simp [hden] <;> ring
  rw [hmob]
  have hT :
      ModularForm.eta (EtaSCocycle.mobius A B C d z + (m : ℂ)) =
        EtaTranslations.tPower m * ModularForm.eta (EtaSCocycle.mobius A B C d z) :=
    EtaModularTransformations.eta_T_int m (EtaSCocycle.mobius A B C d z)
  rw [hT]
  have h : ModularForm.eta (EtaSCocycle.mobius A B C d z) =
      EtaEuclideanArithmetic.phaseFactor A C d *
        EtaSPhase.sFactor ((C : ℂ)*z+(d : ℂ)) * ModularForm.eta z :=
    EtaModularTransformations.eta_modular_group_normalized
      hC hAC hdet' (show z ∈ upperHalfPlaneSet from hz)
  rw [h,hCc']
  dsimp only [K,rawDen]
  ring

private lemma sFactor_scale (u : ℝ) (hu : 0 < u) (z : ℂ) (hz : z ≠ 0) :
    EtaSPhase.sFactor ((u : ℂ)*z) =
      Complex.exp ((Real.log u : ℂ)*(1/2 : ℂ))*EtaSPhase.sFactor z := by
  have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hw : -Complex.I*z ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz
  unfold EtaSPhase.sFactor
  rw [show -Complex.I*((u : ℂ)*z)=(-Complex.I*z)*(u : ℂ) by ring,
    Complex.cpow_def_of_ne_zero (mul_ne_zero hw hu0),
    Complex.log_mul_ofReal u hu _ hw,add_mul,Complex.exp_add,
    Complex.cpow_def_of_ne_zero hw]

private noncomputable def cuspJ (c d : ℤ) (z : ℂ) : ℂ :=
  if c=0 then 1 else EtaSPhase.sFactor (rawDen c d z)

private def slope (c : ℤ) (e : ℕ) : ℚ :=
  (Nat.gcd c.natAbs e : ℚ)^2/(e : ℚ)

private lemma slope_pos (c : ℤ) (e : ℕ) (he : 0 < e) : 0 < slope c e := by
  have hg : 0 < Nat.gcd c.natAbs e :=
    Nat.pos_of_ne_zero (divisor_nonzero_of_multiple_nonzero he.ne' (Nat.gcd_dvd_right _ _))
  unfold slope
  exact div_pos (pow_pos (by exact_mod_cast hg) _) (by exact_mod_cast he)

private lemma gcd_scaled_column (a b c d : ℤ) (hdet : a*d-b*c=1) (e : ℕ) :
    Int.gcd ((e : ℤ)*a) c = Nat.gcd c.natAbs e := by
  have hg : Int.gcd (e : ℤ) c = Nat.gcd c.natAbs e := by
    simp [Int.gcd_def,Nat.gcd_comm]
  rw [← hg]
  apply Nat.dvd_antisymm <;> rw [← Int.natCast_dvd_natCast]
  · let g := Int.gcd ((e : ℤ)*a) c
    have ha : (g : ℤ) ∣ (e : ℤ)*a := Int.gcd_dvd_left _ _
    have hc : (g : ℤ) ∣ c := Int.gcd_dvd_right _ _
    have heq : (e : ℤ) = ((e : ℤ)*a)*d-((e : ℤ)*b)*c := by
      linear_combination -(e : ℤ)*hdet
    apply Int.dvd_coe_gcd
    · have hdvd : (g : ℤ) ∣ ((e : ℤ)*a)*d-((e : ℤ)*b)*c :=
        dvd_sub (ha.mul_right d) (hc.mul_left ((e : ℤ)*b))
      rw [← heq] at hdvd
      exact hdvd
    · exact hc
  · exact Int.dvd_coe_gcd ((Int.gcd_dvd_left (e : ℤ) c).mul_right a)
      (Int.gcd_dvd_right _ _)

-- Hermite reduction of the determinant-e matrix with first row scaled by e.
-- The two integer matrices are constructed, not inferred from a cusp-order theorem.
private theorem scaled_eta_factor (a b c d : ℤ) (hc : 0 ≤ c)
    (hdet : a*d-b*c=1) (e : ℕ) (he : 0 < e) :
    ∃ K : ℂ, ∃ t : ℚ, K ≠ 0 ∧ ∀ τ : ℍ,
      ModularForm.eta ((e : ℂ)*rawMob a b c d (τ : ℂ)) =
        K*cuspJ c d (τ : ℂ)*
          ModularForm.eta ((slope c e : ℂ)*(τ : ℂ)+(t : ℂ)) := by
  have heC : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  by_cases hc0 : c=0
  · subst c
    have had : a*d=1 := by simpa using hdet
    have hsl : slope 0 e = (e : ℚ) := by
      unfold slope
      simp only [Int.natAbs_zero,Nat.gcd_zero_left]
      have hn : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
      field_simp [hn]
    have hmob (z : ℂ) : rawMob a b 0 d z = z+((b*d : ℤ) : ℂ) := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp had with ⟨ha,hd⟩ | ⟨ha,hd⟩
      · simp [rawMob,rawDen,ha,hd]
      · simp [rawMob,rawDen,ha,hd] <;> ring
    refine ⟨1,(((e : ℤ)*b*d : ℤ) : ℚ),one_ne_zero,?_⟩
    intro τ
    rw [hmob,hsl,cuspJ,if_pos rfl]
    simp only [one_mul]
    push_cast
    congr 1 <;> ring
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    let g : ℕ := Int.gcd ((e : ℤ)*a) c
    have hg : 0 < g := Int.gcd_pos_of_ne_zero_right _ hc0
    have hgEq : g = Nat.gcd c.natAbs e := gcd_scaled_column a b c d hdet e
    obtain ⟨A,C,hAC,hA,hC⟩ := Int.exists_gcd_one
      (show 0 < Int.gcd ((e : ℤ)*a) c from hg)
    change (e : ℤ)*a=A*(g : ℤ) at hA
    change c=C*(g : ℤ) at hC
    have hCpos : 0 < C := by
      by_contra! h
      have hh : C*(g : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    let B : ℤ := -Int.gcdB A C
    let D : ℤ := Int.gcdA A C
    have hAD : A*D-B*C=1 := by
      have hh := Int.gcd_eq_gcd_ab A C
      rw [hAC] at hh
      dsimp [B,D]
      push_cast at hh
      linear_combination -hh
    let H : ℤ := A*d-C*((e : ℤ)*b)
    let T : ℤ := D*((e : ℤ)*b)-B*d
    have hgh : (g : ℤ)*H=(e : ℤ) := by
      calc
        _ = (A*(g : ℤ))*d-((e : ℤ)*b)*(C*(g : ℤ)) := by dsimp [H]; ring
        _ = _ := by rw [← hA,← hC]; linear_combination (e : ℤ)*hdet
    have hH : 0 < H := by
      by_contra! h
      have hh : (g : ℤ)*H ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
      have he' : (0 : ℤ) < e := by exact_mod_cast he
      linarith
    have hbcol : A*T+B*H=(e : ℤ)*b := by
      dsimp [T,H]
      linear_combination ((e : ℤ)*b)*hAD
    have hdcol : C*T+D*H=d := by
      dsimp [T,H]
      linear_combination d*hAD
    have hH0 : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
    have hA' : (e : ℂ)*(a : ℂ)=(A : ℂ)*(g : ℂ) := by exact_mod_cast hA
    have hC' : (c : ℂ)=(C : ℂ)*(g : ℂ) := by exact_mod_cast hC
    have hgh' : (g : ℂ)*(H : ℂ)=(e : ℂ) := by exact_mod_cast hgh
    have hbcol' : (A : ℂ)*(T : ℂ)+(B : ℂ)*(H : ℂ)=(e : ℂ)*(b : ℂ) := by
      exact_mod_cast hbcol
    have hdcol' : (C : ℂ)*(T : ℂ)+(D : ℂ)*(H : ℂ)=(d : ℂ) := by
      exact_mod_cast hdcol
    have hs : (slope c e : ℂ) = (g : ℂ)/(H : ℂ) := by
      unfold slope
      rw [← hgEq]
      push_cast
      field_simp [heC,hH0]
      linear_combination (g : ℂ)*hgh'
    obtain ⟨K,hK,htrans⟩ := eta_positive_c A B C D hCpos hAD
    let u : ℝ := 1/(H : ℝ)
    have hu : 0 < u := by
      dsimp [u]
      exact one_div_pos.mpr (by exact_mod_cast hH)
    have huC : (u : ℂ)=1/(H : ℂ) := by
      dsimp [u]
      push_cast <;> rfl
    refine ⟨K*Complex.exp ((Real.log u : ℂ)*(1/2 : ℂ)),
      (T : ℚ)/(H : ℚ),mul_ne_zero hK (Complex.exp_ne_zero _),?_⟩
    intro τ
    let z : ℂ := (τ : ℂ)
    let w : ℂ := (slope c e : ℂ)*z+(((T : ℚ)/(H : ℚ) : ℚ) : ℂ)
    have hw : w=((g : ℂ)*z+(T : ℂ))/(H : ℂ) := by
      dsimp only [w]
      rw [hs]
      push_cast
      ring
    have hz : 0 < z.im := τ.im_pos
    have hwpos : 0 < w.im := by
      have hsr : (0 : ℝ) < (slope c e : ℝ) := by exact_mod_cast (slope_pos c e he)
      change 0 < ((slope c e : ℂ)*z+
        (((T : ℚ)/(H : ℚ) : ℚ) : ℂ)).im
      simpa [Complex.mul_im,Complex.add_im] using mul_pos hsr hz
    have hden := rawDen_pos_ne (d := d) hcpos hz
    have hdenw : rawDen C D w=(u : ℂ)*rawDen c d z := by
      rw [hw,huC]
      change (C : ℂ)*(((g : ℂ)*z+(T : ℂ))/(H : ℂ))+(D : ℂ) =
        (1/(H : ℂ))*((c : ℂ)*z+(d : ℂ))
      field_simp [hH0]
      linear_combination -z*hC'+hdcol'
    have hnumw : (A : ℂ)*w+(B : ℂ) =
        ((e : ℂ)*((a : ℂ)*z+(b : ℂ)))/(H : ℂ) := by
      rw [hw]
      field_simp [hH0]
      linear_combination -z*hA'+hbcol'
    have hmob : rawMob A B C D w=(e : ℂ)*rawMob a b c d z := by
      change ((A : ℂ)*w+(B : ℂ))/rawDen C D w =
        (e : ℂ)*(((a : ℂ)*z+(b : ℂ))/rawDen c d z)
      rw [hnumw,hdenw,huC]
      field_simp [hH0,hden] <;> ring
    change ModularForm.eta ((e : ℂ)*rawMob a b c d z) =
      (K*Complex.exp ((Real.log u : ℂ)*(1/2 : ℂ)))*cuspJ c d z*ModularForm.eta w
    rw [← hmob,htrans w hwpos,hdenw,sFactor_scale u hu _ hden,cuspJ,if_neg hc0]
    ring

private lemma gcd_divisor_reduce (c N e : ℕ) (he : e ∣ N) :
    Nat.gcd (Nat.gcd c N) e=Nat.gcd c e := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd
      (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) he))
      (Nat.gcd_dvd_right _ _)

private lemma rho_eq_sum (N : ℕ) (hN : 0 < N) (c : ℤ) (r : ℕ → ℤ) :
    etaQuotientCuspOrder N (Nat.gcd c.natAbs N) r /
      etaQuotientCuspWidth N (Nat.gcd c.natAbs N) =
        (∑ e ∈ N.divisors, slope c e*(r e : ℚ))/24 := by
  have hw := (etaQuotientCuspWidth_pos N (Nat.gcd c.natAbs N) hN).ne'
  unfold etaQuotientCuspOrder
  have hsum : (∑ e ∈ N.divisors,
      (Nat.gcd (Nat.gcd c.natAbs N) e : ℚ)^2*(r e : ℚ)/(e : ℚ)) =
      ∑ e ∈ N.divisors, slope c e*(r e : ℚ) := by
    apply Finset.sum_congr rfl
    intro e he
    rw [gcd_divisor_reduce _ _ _ (Nat.dvd_of_mem_divisors he)]
    unfold slope
    ring
  rw [hsum]
  field_simp [hw] <;> ring

private noncomputable def eulerAffine (s t : ℚ) (τ : ℍ) : ℂ :=
  Entry_6_4_3_Period.eulerDisk643
    (Entry_6_4_3_Period.q643 ((s : ℂ)*(τ : ℂ)+(t : ℂ)))

private theorem eulerAffine_tendsto (s t : ℚ) (hs : 0 < s) :
    Tendsto (eulerAffine s t) atImInfty (nhds 1) := by
  let q := fun τ : ℍ => Entry_6_4_3_Period.q643 ((s : ℂ)*(τ : ℂ)+(t : ℂ))
  have hq : Tendsto q atImInfty (nhds 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    apply (UpperHalfPlane.atImInfty_mem _).2
    let a : ℝ := 2*Real.pi*(s : ℝ)
    have hsr : (0 : ℝ) < s := by exact_mod_cast hs
    have ha : 0 < a := by dsimp [a]; positivity
    refine ⟨-Real.log ε/a+1,?_⟩
    intro τ hτ
    have hn : ‖q τ‖=Real.exp (-a*τ.im) := by
      dsimp [q,Entry_6_4_3_Period.q643,a]
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] <;> ring
    change dist (q τ) 0 < ε
    rw [dist_zero_right,hn,← Real.exp_log hε]
    apply Real.exp_lt_exp.mpr
    have hm := mul_le_mul_of_nonneg_left hτ ha.le
    have heq : a*(-Real.log ε/a+1)=-Real.log ε+a := by
      field_simp [ha.ne'] <;> ring
    rw [heq] at hm
    linarith
  have hcont : ContinuousAt Entry_6_4_3_Period.eulerDisk643 0 :=
    (Entry_6_4_3_Period.eulerDisk_differentiableOn643.differentiableAt
      (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).continuousAt
  have hlim := hcont.tendsto.comp hq
  first | exact hlim | (have hsimpa_aux := hlim; simp only [eulerAffine,Function.comp_def,q,Entry_6_4_3_Period.eulerDisk_zero643] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hlim; simp only [eulerAffine,Function.comp_def,q,Entry_6_4_3_Period.eulerDisk_zero643] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa only [eulerAffine,Function.comp_def,q,Entry_6_4_3_Period.eulerDisk_zero643] using hlim

private noncomputable def phase (s : ℚ) (z : ℂ) : ℂ :=
  Complex.exp ((2*(Real.pi : ℂ)*Complex.I)*(s : ℂ)*z/24)

private lemma eta_affine_product (s t : ℚ) (τ : ℍ) :
    ModularForm.eta ((s : ℂ)*(τ : ℂ)+(t : ℂ)) =
      Complex.exp ((Real.pi : ℂ)*Complex.I*(t : ℂ)/12)*
        phase s (τ : ℂ)*eulerAffine s t τ := by
  rw [EtaSTTransform.eta_eq_etaProduct]
  unfold EtaProductPhase.etaProduct phase eulerAffine
  change Complex.exp ((Real.pi : ℂ)*Complex.I*
    ((s : ℂ)*(τ : ℂ)+(t : ℂ))/12)*_ =
      Complex.exp ((Real.pi : ℂ)*Complex.I*(t : ℂ)/12)*
      Complex.exp ((2*(Real.pi : ℂ)*Complex.I)*(s : ℂ)*(τ : ℂ)/24)*_
  rw [← Complex.exp_add]
  congr 1
  congr 1
  ring

private lemma const_prod_zpow (S : Finset ℕ) (r : ℕ → ℤ) (x : ℂ)
    (hx : x ≠ 0) :
    (∏ e ∈ S, x^(r e))=x^(∑ e ∈ S, r e) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [Finset.prod_insert he,Finset.sum_insert he,zpow_add₀ hx,ih]

private lemma phase_prod (S : Finset ℕ) (r : ℕ → ℤ) (s : ℕ → ℚ) (z : ℂ) :
    (∏ e ∈ S, phase (s e) z^(r e))=phase (∑ e ∈ S,s e*(r e : ℚ)) z := by
  unfold phase
  simp_rw [← Complex.exp_int_mul]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e he
  ring

private lemma phase_normalize (v : ℚ) (τ : ℍ) :
    phase v (τ : ℂ)*cuspNormalize (v/24) τ=1 := by
  unfold phase cuspNormalize
  rw [← Complex.exp_add,← Complex.exp_zero]
  congr 1
  push_cast
  ring

private lemma rawDen_ne (a b c d : ℤ) (hc : 0 ≤ c) (hdet : a*d-b*c=1)
    (τ : ℍ) : rawDen c d (τ : ℂ) ≠ 0 := by
  by_cases h : c=0
  · have hd : d ≠ 0 := by intro hd; simp [h,hd] at hdet
    simpa [rawDen,h] using (show (d : ℂ) ≠ 0 by exact_mod_cast hd)
  · exact rawDen_pos_ne (lt_of_le_of_ne hc (Ne.symm h)) τ.im_pos

private lemma cuspJ_ne (c d : ℤ) (hc : 0 ≤ c) (τ : ℍ) :
    cuspJ c d (τ : ℂ) ≠ 0 := by
  by_cases h : c=0
  · simp [cuspJ,h]
  · rw [cuspJ,if_neg h]
    apply EtaSPhase.sFactor_ne_zero
    have hc' : (0 : ℝ) < c := by exact_mod_cast (lt_of_le_of_ne hc (Ne.symm h))
    simpa [rawDen,Complex.mul_im,Complex.add_im] using mul_pos hc' τ.im_pos

private lemma cuspJ_cancel (a b c d : ℤ) (hc : 0 ≤ c) (hdet : a*d-b*c=1)
    (k : ℤ) (τ : ℍ) :
    cuspJ c d (τ : ℂ)^(k*2)*rawDen c d (τ : ℂ)^(-k) =
      if c=0 then (d : ℂ)^(-k) else (-Complex.I)^k := by
  by_cases h : c=0
  · simp [cuspJ,h,rawDen]
  · have hd := rawDen_ne a b c d hc hdet τ
    rw [if_neg h,cuspJ,if_neg h,show k*2=2*k by ring,_root_.zpow_mul]
    have hpow :
        EtaSPhase.sFactor (rawDen c d (τ : ℂ)) ^ (2 : ℤ) =
          EtaSPhase.sFactor (rawDen c d (τ : ℂ)) ^ (2 : ℕ) := by
      exact zpow_natCast (EtaSPhase.sFactor (rawDen c d (τ : ℂ))) (2 : ℕ)
    rw [hpow, EtaSPhase.sFactor_sq, mul_zpow, mul_assoc, ← zpow_add₀ hd]
    have hcancel : k + -k = 0 := by omega
    rw [hcancel, zpow_zero, mul_one]

private theorem raw_cusp_leading_nonneg
    (N : ℕ) (r : ℕ → ℤ) (k a b c d : ℤ) (hN : 0 < N)
    (hw : etaQuotientWeight N r = (k : ℚ))
    (hc : 0 ≤ c) (hdet : a*d-b*c=1) :
    ∃ L : ℂ, L ≠ 0 ∧
      Tendsto (fun τ : ℍ =>
        etaQuotient N r (rawMob a b c d (τ : ℂ))*
          rawDen c d (τ : ℂ)^(-k)*
          cuspNormalize (etaQuotientCuspOrder N (Nat.gcd c.natAbs N) r /
            etaQuotientCuspWidth N (Nat.gcd c.natAbs N)) τ)
        atImInfty (nhds L) := by
  classical
  have hf (e : ℕ) : ∃ K : ℂ, ∃ t : ℚ, K ≠ 0 ∧
      (e ∈ N.divisors → ∀ τ : ℍ,
        ModularForm.eta ((e : ℂ)*rawMob a b c d (τ : ℂ)) =
          K*cuspJ c d (τ : ℂ)*
            ModularForm.eta ((slope c e : ℂ)*(τ : ℂ)+(t : ℂ))) := by
    by_cases he : e ∈ N.divisors
    · obtain ⟨K,t,hK,h⟩ := scaled_eta_factor a b c d hc hdet e (Nat.pos_of_mem_divisors he)
      exact ⟨K,t,hK,fun _ => h⟩
    · exact ⟨1,0,one_ne_zero,fun h => (he h).elim⟩
  choose K t hK hF using hf
  let V : ℂ := if c=0 then (d : ℂ)^(-k) else (-Complex.I)^k
  let K' : ℕ → ℂ := fun e => K e*Complex.exp ((Real.pi : ℂ)*Complex.I*(t e : ℂ)/12)
  let L : ℂ := (∏ e ∈ N.divisors,K' e^(r e))*V
  have hV : V ≠ 0 := by
    by_cases h : c=0
    · have hd : d ≠ 0 := by intro hd; simp [h,hd] at hdet
      simp only [V,h,if_pos]
      exact zpow_ne_zero _ (by exact_mod_cast hd)
    · simp only [V,h,if_neg]
      exact zpow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
  have hL : L ≠ 0 := by
    apply mul_ne_zero _ hV
    apply Finset.prod_ne_zero_iff.mpr
    intro e he
    exact zpow_ne_zero _ (mul_ne_zero (hK e) (Complex.exp_ne_zero _))
  let v : ℚ := ∑ e ∈ N.divisors,slope c e*(r e : ℚ)
  have hrho : etaQuotientCuspOrder N (Nat.gcd c.natAbs N) r /
      etaQuotientCuspWidth N (Nat.gcd c.natAbs N)=v/24 :=
    rho_eq_sum N hN c r
  have hweight := (etaQuotientWeight_eq_iff N r k).mp hw
  have hprod (τ : ℍ) : etaQuotient N r (rawMob a b c d (τ : ℂ)) =
      (∏ e ∈ N.divisors,K' e^(r e))*
        (cuspJ c d (τ : ℂ)^(k*2)*
          (phase v (τ : ℂ)*(∏ e ∈ N.divisors,eulerAffine (slope c e) (t e) τ^(r e)))) := by
    unfold etaQuotient
    calc
      _ = ∏ e ∈ N.divisors,
          (K' e*(cuspJ c d (τ : ℂ)*
            (phase (slope c e) (τ : ℂ)*eulerAffine (slope c e) (t e) τ)))^(r e) := by
        apply Finset.prod_congr rfl
        intro e he
        rw [hF e he τ,eta_affine_product]
        dsimp only [K']
        congr 1
        ring
      _ = _ := by
        simp only [mul_zpow,Finset.prod_mul_distrib]
        rw [const_prod_zpow _ _ _ (cuspJ_ne c d hc τ),hweight,
          phase_prod N.divisors r (slope c) (τ : ℂ)]
  have hlimProd : ∀ S : Finset ℕ, S ⊆ N.divisors →
      Tendsto (fun τ : ℍ => ∏ e ∈ S,eulerAffine (slope c e) (t e) τ^(r e))
        atImInfty (nhds 1) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro hs
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℍ => (1 : ℂ)) atImInfty (nhds 1))
    | @insert e S he ih =>
      intro hs
      have he' : e ∈ N.divisors := hs (Finset.mem_insert_self _ _)
      have ht := (eulerAffine_tendsto (slope c e) (t e)
        (slope_pos c e (Nat.pos_of_mem_divisors he'))).zpow₀ (r e) (Or.inl one_ne_zero)
      have hi := ih (fun x hx => hs (Finset.mem_insert_of_mem hx))
      simpa only [Finset.prod_insert he,_root_.one_zpow,one_mul] using ht.mul hi
  have hlim : Tendsto
      (fun τ : ℍ => L*(∏ e ∈ N.divisors,eulerAffine (slope c e) (t e) τ^(r e)))
      atImInfty (nhds L) := by
    simpa only [mul_one] using tendsto_const_nhds.mul (hlimProd N.divisors (fun _ h => h))
  refine ⟨L,hL,hlim.congr ?_⟩
  intro τ
  rw [hprod,hrho]
  symm
  calc
    _ = ((∏ e ∈ N.divisors,K' e^(r e))*
        (cuspJ c d (τ : ℂ)^(k*2)*rawDen c d (τ : ℂ)^(-k)))*
        (phase v (τ : ℂ)*cuspNormalize (v/24) τ)*
        (∏ e ∈ N.divisors,eulerAffine (slope c e) (t e) τ^(r e)) := by ring
    _ = _ := by
      rw [cuspJ_cancel a b c d hc hdet k τ,phase_normalize]
      dsimp only [L,V]
      ring

-- Negating a determinant-one matrix does not change its Möbius argument;
-- the integer-weight slash acquires the constant (-1)^(-k).
private theorem raw_cusp_leading
    (N : ℕ) (r : ℕ → ℤ) (k a b c d : ℤ) (hN : 0 < N)
    (hw : etaQuotientWeight N r = (k : ℚ)) (hdet : a*d-b*c=1) :
    ∃ L : ℂ, L ≠ 0 ∧
      Tendsto (fun τ : ℍ =>
        etaQuotient N r (rawMob a b c d (τ : ℂ))*
          rawDen c d (τ : ℂ)^(-k)*
          cuspNormalize (etaQuotientCuspOrder N (Nat.gcd c.natAbs N) r /
            etaQuotientCuspWidth N (Nat.gcd c.natAbs N)) τ)
        atImInfty (nhds L) := by
  by_cases hc : 0 ≤ c
  · exact raw_cusp_leading_nonneg N r k a b c d hN hw hc hdet
  · have hd' : (-a)*(-d)-(-b)*(-c)=1 := by linear_combination hdet
    obtain ⟨L,hL,ht⟩ := raw_cusp_leading_nonneg N r k (-a) (-b) (-c) (-d)
      hN hw (by omega) hd'
    simp only [Int.natAbs_neg] at ht
    refine ⟨(-1 : ℂ)^(-k)*L,mul_ne_zero (zpow_ne_zero _ (by norm_num)) hL,?_⟩
    refine (tendsto_const_nhds.mul ht).congr ?_
    intro τ
    have hden : rawDen (-c) (-d) (τ : ℂ)=-rawDen c d (τ : ℂ) := by
      simp only [rawDen, Int.cast_neg] <;> ring
    have hmob : rawMob (-a) (-b) (-c) (-d) (τ : ℂ)=rawMob a b c d (τ : ℂ) := by
      change (((-a : ℤ) : ℂ)*(τ : ℂ)+((-b : ℤ) : ℂ))/rawDen (-c) (-d) (τ : ℂ)=_
      rw [hden]
      push_cast
      rw [show -(a : ℂ)*(τ : ℂ)+ -(b : ℂ) = -((a : ℂ)*(τ : ℂ)+(b : ℂ)) by ring,neg_div_neg_eq]
    rw [hmob,hden,show -rawDen c d (τ : ℂ)=(-1 : ℂ)*rawDen c d (τ : ℂ) by ring,
      mul_zpow]
    have hsq : (-1 : ℂ)^(-k)*(-1 : ℂ)^(-k)=1 := by
      rw [← mul_zpow]
      norm_num
    calc
      _ = ((-1 : ℂ)^(-k)*(-1 : ℂ)^(-k))*
        (etaQuotient N r (rawMob a b c d (τ : ℂ))*
          rawDen c d (τ : ℂ)^(-k)*
          cuspNormalize (etaQuotientCuspOrder N (Nat.gcd c.natAbs N) r /
            etaQuotientCuspWidth N (Nat.gcd c.natAbs N)) τ) := by ring
      _ = _ := by rw [hsq,one_mul]


theorem etaQuotient_cusp_leading
    (N : ℕ) (r : ℕ → ℤ) (k : ℤ)
    (hN : 0 < N) (hw : etaQuotientWeight N r = (k : ℚ))
    (γ : SL(2, ℤ)) :
    let c := Nat.gcd (Int.natAbs (γ 1 0)) N
    let ρ := etaQuotientCuspOrder N c r / etaQuotientCuspWidth N c
    ∃ L : ℂ, L ≠ 0 ∧
      Tendsto
        (fun τ : ℍ => (etaQuotientH N r ∣[k] γ) τ * cuspNormalize ρ τ)
        atImInfty (nhds L) := by
  dsimp only
  let a : ℤ := γ 0 0
  let b : ℤ := γ 0 1
  let c : ℤ := γ 1 0
  let d : ℤ := γ 1 1
  have hdet : a*d-b*c=1 := by
    simpa only [a,b,c,d,Matrix.det_fin_two] using γ.property
  obtain ⟨L,hL,ht⟩ := raw_cusp_leading N r k a b c d hN hw hdet
  refine ⟨L,hL,ht.congr ?_⟩
  intro τ
  rw [ModularForm.SL_slash_apply,etaQuotientH,ModularGroup.denom_apply,
    UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [rawMob,rawDen,a,b,c,d]

lemma norm_cuspNormalize_ge_one {ρ : ℚ} (hρ : 0 ≤ ρ) (τ : ℍ) :
    1 ≤ ‖cuspNormalize ρ τ‖ := by
  have hρR : (0 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hre :
      (-((2 * Real.pi * (ρ : ℝ) : ℝ) : ℂ) *
          Complex.I * (τ : ℂ)).re =
        (2 * Real.pi * (ρ : ℝ)) * τ.im := by
    simp [Complex.mul_re, Complex.mul_im]
  unfold cuspNormalize
  rw [Complex.norm_exp, ← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  rw [hre]
  positivity

/-- The finite numerical cusp test implies actual boundedness at every
cusp, using the genuine leading-term producer above. -/
theorem etaQuotient_bdd_at_cusps
    (N : ℕ) (r : ℕ → ℤ) (k : ℤ)
    (hN : 0 < N) (hw : etaQuotientWeight N r = (k : ℚ))
    (hord : ∀ c ∈ N.divisors, 0 ≤ etaQuotientCuspOrder N c r)
    {c : OnePoint ℝ} (hc : IsCusp c (Gamma0Real N)) :
    c.IsBoundedAt (etaQuotientH N r) k := by
  have hle : Gamma0Real N ≤ 𝒮ℒ := by
    intro g hg
    rcases hg with ⟨γ, hγ, rfl⟩
    exact ⟨γ, rfl⟩
  have hcSL : IsCusp c 𝒮ℒ := hc.mono hle
  apply (OnePoint.isBoundedAt_iff_forall_SL2Z hcSL).mpr
  intro γ hγ
  let d : ℕ := Nat.gcd (Int.natAbs (γ 1 0)) N
  let ρ : ℚ := etaQuotientCuspOrder N d r / etaQuotientCuspWidth N d
  let g : ℍ → ℂ := etaQuotientH N r ∣[k] γ
  have hd : d ∈ N.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hN.ne'⟩
  have hρ : 0 ≤ ρ :=
    div_nonneg (hord d hd) (etaQuotientCuspWidth_pos N d hN).le
  have hlead : ∃ L : ℂ, L ≠ 0 ∧
      Tendsto (fun τ : ℍ => g τ * cuspNormalize ρ τ) atImInfty (nhds L) := by
    simpa only [g, ρ, d] using etaQuotient_cusp_leading N r k hN hw γ
  obtain ⟨L, hLne, hlim⟩ := hlead
  have hEv : ∀ᶠ τ : ℍ in atImInfty,
      ‖g τ * cuspNormalize ρ τ‖ ≤ ‖L‖ + 1 :=
    hlim.norm.eventually (Iic_mem_nhds (by linarith : ‖L‖ < ‖L‖ + 1))
  obtain ⟨A, hA⟩ :=
    (UpperHalfPlane.atImInfty_mem
      {τ : ℍ | ‖g τ * cuspNormalize ρ τ‖ ≤ ‖L‖ + 1}).mp hEv
  change IsBoundedAtImInfty g
  apply UpperHalfPlane.isBoundedAtImInfty_iff.mpr
  refine ⟨‖L‖ + 1, A, fun τ hτ => ?_⟩
  calc
    ‖g τ‖ = ‖g τ‖ * 1 := by ring
    _ ≤ ‖g τ‖ * ‖cuspNormalize ρ τ‖ :=
      mul_le_mul_of_nonneg_left (norm_cuspNormalize_ge_one hρ τ) (norm_nonneg _)
    _ = ‖g τ * cuspNormalize ρ τ‖ := by rw [norm_mul]
    _ ≤ ‖L‖ + 1 := hA τ hτ

/-- The requested criterion, with a concrete bundled modular form,
not a predicate whose definition is simply the numerical tests. -/
theorem etaQuotientModularCriterion
    (N : ℕ) (r : ℕ → ℤ) (k : ℤ)
    (h : EtaQuotientCriterion N r k) :
    ∃ F : ModularForm (Gamma0Real N) k,
      ∀ τ : ℍ, F τ = etaQuotient N r (τ : ℂ) := by
  let F : ModularForm (Gamma0Real N) k :=
    { toSlashInvariantForm :=
        { toFun := etaQuotientH N r
          slash_action_eq' := etaQuotient_slash_invariant N r k
            h.level_pos h.weight_eq h.even_weight
            h.infinity_congruence h.zero_congruence h.square_character }
      holo' := etaQuotient_holo N r
      bdd_at_cusps' := fun hc =>
        etaQuotient_bdd_at_cusps N r k h.level_pos h.weight_eq h.cusp_nonneg hc }
  exact ⟨F, fun τ => rfl⟩

/-! ## Arithmetic index and Sturm bound -/

/-- Product of the DISTINCT prime divisors, not the prime factors with
multiplicity. -/
def gamma0Rad (N : ℕ) : ℕ :=
  ∏ p ∈ N.primeFactors, p

/-- Executable form of N*prod_{p|N}(1+1/p).
Divide by the entire radical before multiplying by prod(p+1). -/
def Gamma0_index (N : ℕ) : ℕ :=
  (N / gamma0Rad N) * ∏ p ∈ N.primeFactors, (p+1)

lemma gamma0Rad_dvd (N : ℕ) : gamma0Rad N ∣ N :=
  Nat.prod_primeFactors_dvd N

lemma Gamma0_index_mul_rad (N : ℕ) :
    Gamma0_index N * gamma0Rad N =
      N * ∏ p ∈ N.primeFactors, (p+1) := by
  unfold Gamma0_index
  calc
    _ = (N / gamma0Rad N * gamma0Rad N) *
          (∏ p ∈ N.primeFactors, (p+1)) := by ac_rfl
    _ = _ := by rw [Nat.div_mul_cancel (gamma0Rad_dvd N)]

/-- Exact equality with the standard rational prime product, rather
than a rounded product of natural quotients (1+1/p). -/
theorem Gamma0_index_rational (N : ℕ) (hN : N ≠ 0) :
    (Gamma0_index N : ℚ) =
      (N : ℚ) * ∏ p ∈ N.primeFactors, (1+1/(p : ℚ)) := by
  have hRadN : gamma0Rad N ≠ 0 :=
    divisor_nonzero_of_multiple_nonzero hN (gamma0Rad_dvd N)
  have hRadQ : (gamma0Rad N : ℚ) ≠ 0 := by exact_mod_cast hRadN
  have hprod :
      (∏ p ∈ N.primeFactors, (1+1/(p : ℚ))) *
          (∏ p ∈ N.primeFactors, (p : ℚ)) =
        ∏ p ∈ N.primeFactors, ((p : ℚ)+1) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp0 : (p : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    field_simp [hp0] <;> ring
  have he : (gamma0Rad N : ℚ) = ∏ p ∈ N.primeFactors, (p : ℚ) := by
    simp [gamma0Rad]
  rw [Gamma0_index, Nat.cast_mul,
    Nat.cast_div_charZero (gamma0Rad_dvd N)]
  push_cast
  rw [← hprod, ← he]
  field_simp [hRadQ] <;> ring

/-- This connects the executable formula to the actual index.
It is a finite group-counting theorem, NOT an analytic theorem. -/
theorem Gamma0_index_eq_subgroup_index (N : ℕ) (hN : 0 < N) :
    Gamma0_index N = (CongruenceSubgroup.Gamma0 N).index := by
  have : NeZero N := ⟨hN.ne'⟩
  rw [RNotes.Upstream.Gamma0Index.index_Gamma0_eq_div_rad_mul_prod N]
  rfl

def SturmBound (N k : ℕ) : ℕ :=
  k * Gamma0_index N / 12

lemma SturmBound_floor (N k : ℕ) :
    12 * SturmBound N k ≤ k * Gamma0_index N ∧
    k * Gamma0_index N < 12 * (SturmBound N k + 1) := by
  unfold SturmBound
  omega

lemma SturmBound_eq_actual_index (N k : ℕ) (hN : 0 < N) :
    SturmBound N k = k * (CongruenceSubgroup.Gamma0 N).index / 12 := by
  rw [SturmBound, Gamma0_index_eq_subgroup_index N hN]

lemma gamma0_one_mem_strictPeriods (N : ℕ) :
    (1 : ℝ) ∈ (Gamma0Real N).strictPeriods := by
  change (1 : ℝ) ∈
    (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
  rw [CongruenceSubgroup.strictPeriods_Gamma0]
  simp

/-- Use the genuine analytic expansion at the width-one cusp infinity. -/
noncomputable def gamma0QExpansion {N k : ℕ}
    (F : ModularForm (Gamma0Real N) (k : ℤ)) : PowerSeries ℂ :=
  UpperHalfPlane.qExpansion (1 : ℝ) (F : ℍ → ℂ)

/-- Actual group-index version of the hard valence estimate.
A nonzero holomorphic modular form has a nonzero coefficient
at an index at most floor(k * [SL2Z:Gamma0(N)] / 12). -/
theorem gamma0_nonzero_has_small_coeff
    (N k : ℕ) (hN : 0 < N)
    (F : ModularForm (Gamma0Real N) (k : ℤ)) (hne : F ≠ 0) :
    ∃ n : ℕ, n ≤ k * (CongruenceSubgroup.Gamma0 N).index / 12 ∧
      (gamma0QExpansion F).coeff n ≠ 0 := by
  have : NeZero N := ⟨hN.ne'⟩
  have hcast : ((k : ℤ) * ((CongruenceSubgroup.Gamma0 N).index : ℤ)).toNat =
      k * (CongruenceSubgroup.Gamma0 N).index := by
    rw [← Nat.cast_mul, Int.toNat_natCast]
  by_contra hcon
  refine hne (RNotes.Upstream.SturmGamma0.sturm_bound_Gamma0 N F fun n hn => ?_)
  by_contra hc
  exact hcon ⟨n, by rwa [hcast] at hn, hc⟩

/-- Characteristic-zero Sturm theorem. Check n=0,...,bound inclusive. -/
theorem sturm_theorem (N k : ℕ) (hN : 0 < N)
    (F : ModularForm (Gamma0Real N) (k : ℤ))
    (hzero : ∀ n ≤ SturmBound N k, (gamma0QExpansion F).coeff n = 0) :
    F = 0 := by
  by_contra hne
  obtain ⟨n, hn, hnz⟩ := gamma0_nonzero_has_small_coeff N k hN F hne
  rw [← SturmBound_eq_actual_index N k hN] at hn
  exact hnz (hzero n hn)

/-- Two forms of the same level, weight and character can be compared
by their initial coefficients. -/
theorem sturm_eq_of_coeff_eq (N k : ℕ) (hN : 0 < N)
    (F G : ModularForm (Gamma0Real N) (k : ℤ))
    (h : ∀ n ≤ SturmBound N k,
      (gamma0QExpansion F).coeff n = (gamma0QExpansion G).coeff n) :
    F = G := by
  apply sub_eq_zero.mp
  apply sturm_theorem N k hN (F-G)
  intro n hn
  have he : gamma0QExpansion (F-G) =
      gamma0QExpansion F - gamma0QExpansion G := by
    unfold gamma0QExpansion
    simpa only [ModularForm.coe_sub] using
      (ModularFormClass.qExpansion_sub
        (by norm_num : (0 : ℝ) < 1) (gamma0_one_mem_strictPeriods N) F G)
  rw [he]
  simp [h n hn]

/-- A usable clean alternative when the entire q-expansion is known
to vanish: the existing Mathlib injectivity lemma suffices, without
the finite Sturm estimate. -/
theorem gamma0_eq_zero_of_qExpansion_zero {N k : ℕ}
    (F : ModularForm (Gamma0Real N) (k : ℤ))
    (h : gamma0QExpansion F = 0) : F = 0 := by
  exact (ModularForm.qExpansion_eq_zero_iff
    (by norm_num : (0 : ℝ) < 1) (gamma0_one_mem_strictPeriods N) F).mp h

/-! ## Small concrete arithmetic regressions

These have no dependency on the analytic or group-counting holes.
They are meant to be checked in the first build.
-/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Gamma0_index_15 : Gamma0_index 15 = 24 := by
  have hprimeFactors : Nat.primeFactors 15 = {3, 5} := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors (by norm_num),
      Nat.Prime.primeFactors (by norm_num)]
    rfl
  simp [Gamma0_index, gamma0Rad, hprimeFactors]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Gamma0_index_35 : Gamma0_index 35 = 48 := by
  have hprimeFactors : Nat.primeFactors 35 = {5, 7} := by
    rw [show (35 : ℕ) = 5 * 7 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors (by norm_num),
      Nat.Prime.primeFactors (by norm_num)]
    rfl
  simp [Gamma0_index, gamma0Rad, hprimeFactors]

theorem SturmBound_15_6 : SturmBound 15 6 = 12 := by
  rw [SturmBound, Gamma0_index_15] <;> norm_num

theorem SturmBound_35_6 : SturmBound 35 6 = 24 := by
  rw [SturmBound, Gamma0_index_35] <;> norm_num

/-- Two sample rows, corresponding to nonnegative-exponent products
at levels 15 and 35. The remaining rows use exactly the same API. -/
def sample15 (d : ℕ) : ℤ :=
  if d = 1 then 5 else if d = 3 then 1 else
    if d = 5 then 5 else if d = 15 then 1 else 0

def sample35 (d : ℕ) : ℤ :=
  if d = 1 then 5 else if d = 5 then 5 else
    if d = 7 then 1 else if d = 35 then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample15_criterion : EtaQuotientCriterion 15 sample15 6 := by
  have hdiv : (15 : ℕ).divisors = {1, 3, 5, 15} := by
    ext d
    by_cases h : d ≤ 15
    · interval_cases d <;> norm_num [Nat.mem_divisors]
    · have hn : d ∉ (15 : ℕ).divisors := fun hd => h (Nat.divisor_le hd)
      simp only [hn, Finset.mem_insert, Finset.mem_singleton, false_iff]
      omega
  refine ⟨by decide, by decide, ?_, ⟨3, by norm_num⟩,
    by decide, by decide, ⟨375, ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight, hdiv, sample15, Finset.sum_insert]
  · norm_num [etaCharacterArgument, hdiv, sample15, Finset.prod_insert]
  · intro c hc
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    unfold sample15
    split_ifs <;> norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample35_criterion : EtaQuotientCriterion 35 sample35 6 := by
  have hdiv : (35 : ℕ).divisors = {1, 5, 7, 35} := by
    ext d
    by_cases h : d ≤ 35
    · interval_cases d <;> norm_num [Nat.mem_divisors]
    · have hn : d ∉ (35 : ℕ).divisors := fun hd => h (Nat.divisor_le hd)
      simp only [hn, Finset.mem_insert, Finset.mem_singleton, false_iff]
      omega
  refine ⟨by decide, by decide, ?_, ⟨3, by norm_num⟩,
    by decide, by decide, ⟨875, ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight, hdiv, sample35, Finset.sum_insert]
  · norm_num [etaCharacterArgument, hdiv, sample35, Finset.prod_insert]
  · intro c hc
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    unfold sample35
    split_ifs <;> norm_num

end RNotes.PartIII.Chapter06.EtaQuotientModularity


