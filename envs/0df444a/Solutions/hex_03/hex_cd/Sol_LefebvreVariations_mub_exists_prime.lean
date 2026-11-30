-- Prove2me | solution 1 for LefebvreVariations.mub_exists_prime
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T21:24:38.98057+00:00
-- url     : https://prove2.me/submissions/0f48ff9f-e5cd-4111-9aa2-66e9038b19d2

import Mathlib
import Definitions.hex_a7.hex_2f.Def_DesignTest_IsMUBFamily

/-! Complete sets of MUBs in prime dimension `p`: the standard basis plus
`v_{a,i}(j) = p^{-1/2} ψ(a j² + i j)` for odd `p` (ψ the standard additive character of `ZMod p`),
and a Gaussian-integer certificate for `p = 2`. -/

open ComplexConjugate

namespace MUBPrime

/-- `IsMUBFamily` from coordinate identities. -/
theorem isMUB_of_fun {d : ℕ} {ι : Type} (W : ι → Fin d → Fin d → ℂ)
    (horth : ∀ r i i', ∑ j, conj (W r i j) * W r i' j = if i = i' then 1 else 0)
    (hunb : ∀ r s, r ≠ s → ∀ i i', ‖∑ j, conj (W r i j) * W s i' j‖ ^ 2 = 1 / (d : ℝ)) :
    ∃ B : ι → Fin d → DesignTest.PureVec d, DesignTest.IsMUBFamily B := by
  have hinner : ∀ r i s i', inner ℂ (WithLp.toLp 2 (W r i) : EuclideanSpace ℂ (Fin d))
      (WithLp.toLp 2 (W s i')) = ∑ j, conj (W r i j) * W s i' j := by
    intro r i s i'
    rw [EuclideanSpace.inner_toLp_toLp]
    simp [dotProduct, mul_comm]
  refine ⟨fun r i => ⟨WithLp.toLp 2 (W r i), ?_⟩, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    have h := hinner r i r i
    rw [horth, if_pos rfl] at h
    have h2 : ‖(WithLp.toLp 2 (W r i) : EuclideanSpace ℂ (Fin d))‖ ^ 2 = 1 := by
      rw [@norm_sq_eq_re_inner ℂ, h]; simp
    have := norm_nonneg (WithLp.toLp 2 (W r i) : EuclideanSpace ℂ (Fin d))
    nlinarith
  · intro r
    rw [orthonormal_iff_ite]
    intro i i'
    exact (hinner r i r i').trans (horth r i i')
  · intro r s hrs i i'
    simp only
    rw [hinner]
    exact hunb r s hrs i i'

section Odd

variable {p : ℕ} [Fact p.Prime]

local notation "ψ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)

lemma sum_lin (b : ZMod p) : ∑ x : ZMod p, ψ (b * x) = if b = 0 then (p : ℂ) else 0 := by
  simp_rw [mul_comm b]
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  split_ifs <;> simp

lemma conj_psi (x : ZMod p) : conj (ψ x) = ψ (-x) := (AddChar.map_neg_eq_conj _ _).symm

lemma two_ne_zero' (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')

lemma gauss_mul_conj (hp2 : p ≠ 2) (c d : ZMod p) (hc : c ≠ 0) :
    (∑ x, ψ (c * x ^ 2 + d * x)) * conj (∑ x, ψ (c * x ^ 2 + d * x)) = p := by
  rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
  have key : ∀ y : ZMod p, ∑ x, ψ (c * x ^ 2 + d * x) * conj (ψ (c * y ^ 2 + d * y)) =
      ∑ t, ψ (c * t ^ 2 + d * t) * ψ ((2 * c * t) * y) := by
    intro y
    rw [← Equiv.sum_comp (Equiv.addRight y)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [conj_psi, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [Equiv.coe_addRight]
    ring
  rw [Finset.sum_congr rfl fun y _ => key y, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_lin]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro t _ ht
    rw [if_neg (mul_ne_zero (mul_ne_zero (two_ne_zero' hp2) hc) ht), mul_zero]
  · simp

lemma gauss_normSq (hp2 : p ≠ 2) (c d : ZMod p) (hc : c ≠ 0) :
    ‖∑ x, ψ (c * x ^ 2 + d * x)‖ ^ 2 = p := by
  have h := gauss_mul_conj hp2 c d hc
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

/-- The coordinate bijection `Fin p ≃ ZMod p`. -/
abbrev e (p : ℕ) [NeZero p] : Fin p ≃+* ZMod p := ZMod.finEquiv p

noncomputable def c0 (p : ℕ) : ℂ := (((Real.sqrt p)⁻¹ : ℝ) : ℂ)

omit [Fact p.Prime] in
lemma c0_sq : conj (c0 p) * c0 p = (p : ℂ)⁻¹ := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [c0, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hp]
  push_cast; rfl

omit [Fact p.Prime] in
lemma norm_c0_sq : ‖c0 p‖ ^ 2 = 1 / (p : ℝ) := by
  rw [c0, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), one_div]

noncomputable def W (p : ℕ) [Fact p.Prime] : Fin (p + 1) → Fin p → Fin p → ℂ :=
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  Fin.cases (fun i j => if i = j then 1 else 0)
    (fun a i j => c0 p * (ZMod.stdAddChar : AddChar (ZMod p) ℂ) (e p a * e p j ^ 2 + e p i * e p j))

lemma W_zero (i j : Fin p) : W p 0 i j = if i = j then 1 else 0 := rfl

lemma W_succ (a i j : Fin p) :
    W p a.succ i j = c0 p * ψ (e p a * e p j ^ 2 + e p i * e p j) := rfl

lemma inner_zero_left (s : Fin (p + 1)) (i i' : Fin p) :
    ∑ j, conj (W p 0 i j) * W p s i' j = W p s i' i := by
  simp [W_zero]

lemma inner_zero_right (r : Fin (p + 1)) (i i' : Fin p) :
    ∑ j, conj (W p r i j) * W p 0 i' j = conj (W p r i i') := by
  simp [W_zero]

lemma inner_succ (a i a' i' : Fin p) :
    ∑ j, conj (W p a.succ i j) * W p a'.succ i' j =
      (p : ℂ)⁻¹ * ∑ x, ψ ((e p a' - e p a) * x ^ 2 + (e p i' - e p i) * x) := by
  rw [Finset.mul_sum, ← Equiv.sum_comp (e p).toEquiv]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [W_succ, W_succ, map_mul, conj_psi, mul_mul_mul_comm, c0_sq, ← AddChar.map_add_eq_mul]
  congr 2
  simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  ring

lemma norm_W_succ (a i j : Fin p) : ‖W p a.succ i j‖ ^ 2 = 1 / (p : ℝ) := by
  rw [W_succ, norm_mul, AddChar.norm_apply, mul_one, norm_c0_sq]

lemma horth (r : Fin (p + 1)) (i i' : Fin p) :
    ∑ j, conj (W p r i j) * W p r i' j = if i = i' then 1 else 0 := by
  induction r using Fin.cases with
  | zero => rw [inner_zero_left, W_zero]; simp only [eq_comm]
  | succ a =>
    rw [inner_succ, sub_self]
    simp_rw [zero_mul, zero_add, sum_lin, sub_eq_zero, (e p).injective.eq_iff]
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    split_ifs with h1 h2 h2
    · exact inv_mul_cancel₀ hp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp

lemma hunb (hp2 : p ≠ 2) (r s : Fin (p + 1)) (hrs : r ≠ s) (i i' : Fin p) :
    ‖∑ j, conj (W p r i j) * W p s i' j‖ ^ 2 = 1 / (p : ℝ) := by
  induction r using Fin.cases with
  | zero =>
    induction s using Fin.cases with
    | zero => exact absurd rfl hrs
    | succ a' => rw [inner_zero_left, norm_W_succ]
  | succ a =>
    induction s using Fin.cases with
    | zero => rw [inner_zero_right, Complex.norm_conj, norm_W_succ]
    | succ a' =>
      have ha : e p a' - e p a ≠ 0 := by
        rw [sub_ne_zero, Ne, (e p).injective.eq_iff]
        exact fun h => hrs (by rw [h])
      rw [inner_succ, norm_mul, mul_pow, gauss_normSq hp2 _ _ ha, norm_inv, Complex.norm_natCast]
      have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      field_simp

end Odd

end MUBPrime

open GaussianInt

namespace MUBCert2

/-- Gaussian-integer Hermitian product `Σ conj(u j) * v j`. -/
def gip {d : ℕ} (u v : Fin d → GaussianInt) : GaussianInt := ∑ j, star (u j) * v j

noncomputable def mkVec {d : ℕ} (k : ℕ) (u : Fin d → GaussianInt) : EuclideanSpace ℂ (Fin d) :=
  (((Real.sqrt k)⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (fun j => (u j : ℂ))

lemma inner_mkVec {d : ℕ} (k k' : ℕ) (u v : Fin d → GaussianInt) :
    inner ℂ (mkVec k u) (mkVec k' v) =
      (((Real.sqrt k)⁻¹ * (Real.sqrt k')⁻¹ : ℝ) : ℂ) * ((gip u v : GaussianInt) : ℂ) := by
  rw [mkVec, mkVec, inner_smul_left, inner_smul_right, EuclideanSpace.inner_toLp_toLp, gip,
    map_sum]
  simp only [dotProduct, Pi.star_apply, map_mul, toComplex_star, Complex.conj_ofReal,
    Complex.ofReal_mul, RCLike.star_def]
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  congr 1
  funext j
  ring

lemma norm_mkVec {d : ℕ} (k : ℕ) (hk : 0 < k) (u : Fin d → GaussianInt) (h : gip u u = (k : GaussianInt)) :
    ‖mkVec k u‖ = 1 := by
  have h1 := inner_mkVec k k u u
  rw [h, map_natCast] at h1
  have hs : (Real.sqrt k)⁻¹ * (Real.sqrt k)⁻¹ * (k : ℝ) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg k), inv_mul_cancel₀]
    exact_mod_cast hk.ne'
  have h3 : ‖mkVec k u‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ, h1, ← hs, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      RCLike.re_to_complex, Complex.ofReal_re]
  have h4 := norm_nonneg (mkVec k u)
  nlinarith

lemma normsq_inner_mkVec {d : ℕ} (k k' : ℕ) (u v : Fin d → GaussianInt) :
    ‖inner ℂ (mkVec k u) (mkVec k' v)‖ ^ 2 = ((gip u v).norm : ℝ) / ((k : ℝ) * k') := by
  rw [inner_mkVec, norm_mul, mul_pow, Complex.norm_real, ← Complex.normSq_eq_norm_sq,
    ← intCast_real_norm, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

/-- From the integer identities to `IsMUBFamily`. -/
theorem isMUB_of {d n : ℕ} (W : Fin n → Fin d → Fin d → GaussianInt) (k : Fin n → ℕ)
    (hk : ∀ r, 0 < k r)
    (horth : ∀ r i j, gip (W r i) (W r j) = if i = j then ((k r : ℕ) : GaussianInt) else 0)
    (hunb : ∀ r s, r ≠ s → ∀ i j, (gip (W r i) (W s j)).norm * d = (k r : ℤ) * k s) :
    ∃ B : Fin n → Fin d → DesignTest.PureVec d, DesignTest.IsMUBFamily B := by
  refine ⟨fun r i => ⟨mkVec (k r) (W r i), ?_⟩, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    exact norm_mkVec _ (hk r) _ (by simpa using horth r i i)
  · intro r
    rw [orthonormal_iff_ite]
    intro i j
    simp only
    rw [inner_mkVec, horth]
    split_ifs with hij
    · have hs : (Real.sqrt (k r))⁻¹ * (Real.sqrt (k r))⁻¹ * (k r : ℝ) = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), inv_mul_cancel₀]
        exact_mod_cast (hk r).ne'
      rw [map_natCast]
      exact_mod_cast hs
    · simp
  · intro r s hrs i j
    simp only
    rw [normsq_inner_mkVec]
    have h := hunb r s hrs i j
    have hd : (d : ℝ) ≠ 0 := by
      rintro h0
      have := hk r
      have h' : ((gip (W r i) (W s j)).norm : ℝ) * d = (k r : ℝ) * k s := by exact_mod_cast h
      rw [h0, mul_zero] at h'
      have : (0 : ℝ) < (k r : ℝ) * k s := by
        have := hk s; positivity
      linarith
    have h' : ((gip (W r i) (W s j)).norm : ℝ) * d = (k r : ℝ) * k s := by exact_mod_cast h
    have hkr : (k r : ℝ) * k s ≠ 0 := by have := hk r; have := hk s; positivity
    rw [div_eq_div_iff hkr hd]
    linarith

end MUBCert2

namespace MUBCert2

/-- Pauli eigenbases of `ℂ²` (Gaussian integers, before scaling). -/
def W : Fin 3 → Fin 2 → Fin 2 → GaussianInt :=
  ![![![⟨1, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨1, 0⟩]],
    ![![⟨1, 0⟩, ⟨1, 0⟩], ![⟨1, 0⟩, ⟨-1, 0⟩]],
    ![![⟨1, 0⟩, ⟨0, 1⟩], ![⟨1, 0⟩, ⟨0, -1⟩]]]

def k (r : Fin 3) : ℕ := if r = 0 then 1 else 2

theorem hk : ∀ r, 0 < k r := by decide

theorem horth : ∀ r i j, gip (W r i) (W r j) = if i = j then ((k r : ℕ) : GaussianInt) else 0 := by
  decide +kernel

theorem hunb : ∀ r s, r ≠ s → ∀ i j, (gip (W r i) (W s j)).norm * 2 = (k r : ℤ) * k s := by
  decide +kernel

end MUBCert2

theorem solution (p : ℕ) (hp : p.Prime) :
    ∃ B : Fin (p + 1) → Fin p → DesignTest.PureVec p, DesignTest.IsMUBFamily B := by
  have := Fact.mk hp
  rcases eq_or_ne p 2 with rfl | hp2
  · exact MUBCert2.isMUB_of MUBCert2.W MUBCert2.k MUBCert2.hk MUBCert2.horth MUBCert2.hunb
  · exact MUBPrime.isMUB_of_fun (MUBPrime.W p) MUBPrime.horth (MUBPrime.hunb hp2)
