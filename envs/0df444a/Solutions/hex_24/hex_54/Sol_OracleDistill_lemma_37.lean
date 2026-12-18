-- Prove2me | solution 1 for OracleDistill.lemma_37
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:39:29.083662+00:00
-- url     : https://prove2.me/submissions/ad0370b8-38d0-45f1-8b07-f59b68e94a70

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol
import Theorems.hex_9d.hex_0d.Thm_OracleDistill_lemma_35

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace L37

theorem card_weight_eq {n : ℕ} (j : ℕ) :
    (Finset.univ.filter fun a : Bits n => weight a = j).card = n.choose j := by
  have hc : n.choose j = (Finset.powersetCard j (Finset.univ : Finset (Fin n))).card := by simp
  rw [hc]
  refine Finset.card_nbij' (fun a => Finset.univ.filter fun i => a i = true)
    (fun s i => decide (i ∈ s)) ?_ ?_ ?_ ?_
  · intro a ha
    have ha' : weight a = j := by simpa using ha
    simpa [Finset.mem_powersetCard, weight] using ha'
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hs
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
    show weight _ = j
    simp only [weight, decide_eq_true_eq, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact hs.2
  · intro a _; funext i; simp
  · intro s _; ext i; simp

theorem card_Kr (n r : ℕ) : Fintype.card (Kr n r) = Mr n r := by
  rw [Fintype.card_subtype, Mr,
    Finset.card_eq_sum_card_fiberwise (f := weight) (t := Finset.range (r + 1))
      (fun a ha => by simpa [Nat.lt_succ_iff] using ha)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← card_weight_eq j, Finset.filter_filter]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [h]; simpa [Nat.lt_succ_iff] using hj

lemma neg_one_sq (k : ℕ) : ((-1 : ℝ) ^ k) * (-1 : ℝ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

/-- `(-1)^{a·z}` as a product over the qubits. -/
lemma sign_prod {n : ℕ} (a z : Bits n) :
    (-1 : ℝ) ^ dotB a z = ∏ i, (if (a i && z i) = true then (-1 : ℝ) else 1) := by
  unfold dotB
  rw [← Finset.prod_const, Finset.prod_filter]

/-- Orthogonality of the characters of `{0,1}^n`. -/
lemma char_orth {n : ℕ} (a b : Bits n) :
    ∑ z : Bits n, (-1 : ℝ) ^ dotB a z * (-1 : ℝ) ^ dotB b z = if a = b then (2 : ℝ) ^ n else 0 := by
  have h1 : ∀ z : Bits n, (-1 : ℝ) ^ dotB a z * (-1 : ℝ) ^ dotB b z =
      ∏ i, ((if (a i && z i) = true then (-1 : ℝ) else 1) *
        (if (b i && z i) = true then (-1 : ℝ) else 1)) := by
    intro z
    rw [sign_prod, sign_prod, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i (β : Bool) => (if (a i && β) = true then (-1 : ℝ) else 1) *
      (if (b i && β) = true then (-1 : ℝ) else 1))]
  have h2 : ∀ i, ∑ β : Bool, ((if (a i && β) = true then (-1 : ℝ) else 1) *
      (if (b i && β) = true then (-1 : ℝ) else 1)) = if a i = b i then 2 else 0 := by
    intro i
    rw [Fintype.sum_bool]
    cases a i <;> cases b i <;> norm_num
  simp_rw [h2]
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg hab]
    have : ∃ i, a i ≠ b i := by
      by_contra hc; push_neg at hc; exact hab (funext hc)
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi])

end L37

/-- **Lemma 37** (Total bound on query power; arXiv:2609.31596v1, Lemma 37, p. 82). Let `P` satisfy the
KLC for `r` errors with KL matrix `C`. Then `∑_z Λ_C(z) ≤ N/M_r` (F13), `N = 2^n`.
(`P` is a nonzero orthogonal projector, i.e. a codespace.) -/
theorem solution {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (r : ℕ)
    (P : Matrix (Bits n × E) (Bits n × E) ℂ) (hP : IsProj P) (hP0 : P ≠ 0)
    (C : Matrix (Kr n r) (Kr n r) ℂ) (hKLC : KLC r P C) :
    ∑ z : Bits n, christoffel C z ≤ (2 : ℝ) ^ n / Mr n r := by
  classical
  -- the diagonal of the KL matrix
  have hzz : ∀ a : Bits n, (zOn (E := E) a) * zOn a = 1 := by
    intro a
    unfold zOn
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hz : zStr a * zStr a = 1 := by
      unfold zStr
      rw [Matrix.diagonal_mul_diagonal]
      have : (fun z => sgn a z * sgn a z) = fun _ => (1 : ℂ) := by
        funext z; unfold sgn; rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [this, Matrix.diagonal_one]
    rw [hz, Matrix.one_kronecker_one]
  have hCdiag : ∀ a : Kr n r, C a a = 1 := by
    intro a
    have h := hKLC a a
    rw [hzz, Matrix.mul_one, hP.2] at h
    have h2 : (1 - C a a) • P = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · linear_combination -h3
    · exact absurd h3 hP0
  -- a unit vector of the code space, and positivity of the KL form (Lemma 35)
  obtain ⟨i, j, hij⟩ : ∃ i j, P i j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hP0 (Matrix.ext hcon)
  set w : Bits n × E → ℂ := P *ᵥ Pi.single j 1 with hw
  have hwi : w i = P i j := by simp [hw, Matrix.mulVec_single]
  have hPw : P *ᵥ w = w := by rw [hw, Matrix.mulVec_mulVec, hP.2]
  set s : ℝ := ∑ k, ‖w k‖ ^ 2 with hs
  have hs0 : 0 < s := by
    have h1 : 0 < ‖w i‖ ^ 2 := by rw [hwi]; positivity
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun k => ‖w k‖ ^ 2)
      (fun k _ => by positivity) (Finset.mem_univ i))
  set ψ : Bits n × E → ℂ := ((Real.sqrt s : ℂ))⁻¹ • w with hψ
  have hψu : IsUnitVec ψ := by
    unfold IsUnitVec
    simp only [hψ, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [← Finset.mul_sum, ← hs, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hs0.le, inv_mul_cancel₀ hs0.ne']
  have hψP : P *ᵥ ψ = ψ := by rw [hψ, Matrix.mulVec_smul, hPw]
  have hC35 := (lemma_35 r P hP C hKLC ψ hψu hψP).2
  have hpsd : ∀ u : Kr n r → ℝ,
      0 ≤ (∑ a, ∑ b, (u a : ℂ) * C a b * (u b : ℂ)).re := by
    intro u
    have h := hC35.dotProduct_mulVec_nonneg (fun a => (u a : ℂ))
    have e : star (fun a => (u a : ℂ)) ⬝ᵥ (C *ᵥ fun a => (u a : ℂ)) =
        ∑ a, ∑ b, (u a : ℂ) * C a b * (u b : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [e] at h
    exact (Complex.nonneg_iff.mp h).1
  -- the trial vectors `u(z) = v(z)/M_r`
  set M : ℝ := (Mr n r : ℝ) with hMdef
  have hcard : (Fintype.card (Kr n r) : ℝ) = M := by rw [hMdef, L37.card_Kr]
  have h0r : weight (fun _ : Fin n => false) ≤ r := by simp [weight]
  have hM0 : 0 < M := by
    rw [← hcard]
    exact_mod_cast Fintype.card_pos_iff.mpr (⟨⟨_, h0r⟩⟩ : Nonempty (Kr n r))
  have hv2 : ∀ (z : Bits n) (a : Kr n r), vchar r z a * vchar r z a = 1 :=
    fun z a => L37.neg_one_sq _
  have hΛ : ∀ z : Bits n, christoffel C z ≤
      (1 / M ^ 2) * (∑ a, ∑ b, (vchar r z a : ℂ) * C a b * (vchar r z b : ℂ)).re := by
    intro z
    unfold christoffel
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro t ⟨u, -, rfl⟩
      exact hpsd u
    · refine ⟨fun a => vchar r z a / M, ?_, ?_⟩
      · have e : ∀ a, vchar r z a / M * vchar r z a = 1 / M := by
          intro a; rw [div_mul_eq_mul_div, hv2]
        simp_rw [e]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        field_simp
      · have e : ∀ a b, ((vchar r z a / M : ℝ) : ℂ) * C a b * ((vchar r z b / M : ℝ) : ℂ) =
            ((1 / M ^ 2 : ℝ) : ℂ) * ((vchar r z a : ℂ) * C a b * (vchar r z b : ℂ)) := by
          intro a b
          push_cast
          field_simp
        simp_rw [e, ← Finset.mul_sum]
        rw [Complex.re_ofReal_mul]
  -- summing over `z` with the orthogonality of characters
  have hsumz : ∑ z : Bits n, (∑ a, ∑ b, (vchar r z a : ℂ) * C a b * (vchar r z b : ℂ)).re =
      (2 : ℝ) ^ n * M := by
    rw [← Complex.re_sum]
    have e1 : ∑ z : Bits n, ∑ a, ∑ b, (vchar r z a : ℂ) * C a b * (vchar r z b : ℂ) =
        ∑ a, ∑ b, C a b * ((∑ z : Bits n, vchar r z a * vchar r z b : ℝ) : ℂ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      ring
    rw [e1]
    have e2 : ∀ a b : Kr n r, (∑ z : Bits n, vchar r z a * vchar r z b) =
        if a = b then (2 : ℝ) ^ n else 0 := by
      intro a b
      unfold vchar
      rw [L37.char_orth]
      simp only [Subtype.ext_iff]
    simp_rw [e2]
    have e3 : ∀ a : Kr n r, ∑ b, C a b * (((if a = b then (2 : ℝ) ^ n else 0 : ℝ)) : ℂ) =
        ((2 : ℝ) ^ n : ℂ) := by
      intro a
      simp_rw [apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_zero, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ a), hCdiag, one_mul]
      push_cast; ring
    simp_rw [e3]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : ((Fintype.card (Kr n r) : ℂ)) = ((M : ℝ) : ℂ) := by rw [← hcard]; push_cast; ring
    rw [this]
    push_cast
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    norm_cast
    ring_nf
  calc ∑ z : Bits n, christoffel C z
      ≤ ∑ z : Bits n, (1 / M ^ 2) *
          (∑ a, ∑ b, (vchar r z a : ℂ) * C a b * (vchar r z b : ℂ)).re :=
        Finset.sum_le_sum fun z _ => hΛ z
    _ = (1 / M ^ 2) * ((2 : ℝ) ^ n * M) := by rw [← Finset.mul_sum, hsumz]
    _ = (2 : ℝ) ^ n / M := by field_simp

