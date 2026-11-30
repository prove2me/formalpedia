-- Prove2me | solution 1 for PhaseEncodedQGE.corollary_A_19
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T01:40:17.641783+00:00
-- url     : https://prove2.me/submissions/676864ca-5064-4f3d-9438-ccabe9a55c57

import Definitions.hex_8b.hex_6f.Def_PhaseEncodedQGE_Circuit
import Definitions.hex_e4.hex_21.Def_PhaseEncodedQGE_Profile

set_option autoImplicit false

namespace PhaseEncodedQGE
namespace TemplateProof

open Matrix

@[simp] theorem flip_same {n : ℕ} (x : Outcome n) (i : Fin n) :
    flip x i i = !x i := by simp [flip]

@[simp] theorem flip_other {n : ℕ} (x : Outcome n) (i j : Fin n) (h : j ≠ i) :
    flip x i j = x j := by simp [flip, Function.update_of_ne h]

theorem eq_flip_iff {n : ℕ} (x y : Outcome n) (i : Fin n) :
    y = flip x i ↔ y i = !x i ∧ ∀ j, j ≠ i → x j = y j := by
  constructor
  · rintro rfl
    refine ⟨by simp, ?_⟩
    intro j hj
    simp [hj]
  · rintro ⟨hi, hrest⟩
    funext j
    by_cases hj : j = i
    · subst j; simpa using hi
    · simpa [hj] using (hrest j hj).symm

theorem site_X_entry {n : ℕ} (x y : Outcome n) (i : Fin n) :
    site (pauli .X) i x y = if y = flip x i then 1 else 0 := by
  classical
  simp only [eq_flip_iff]
  simp only [site, pauli, QAlgorithms.pauliX, Matrix.of_apply]
  by_cases h : ∀ j, j ≠ i → x j = y j
  · try simp only [h, if_true, mul_one, and_true]
    cases hx : x i <;> cases hy : y i <;> simp
  · simp [h]

theorem site_Y_entry {n : ℕ} (x y : Outcome n) (i : Fin n) :
    site (pauli .Y) i x y =
      if y = flip x i then -Complex.I * (spin x i : ℂ) else 0 := by
  classical
  simp only [eq_flip_iff]
  simp only [site, pauli, QAlgorithms.pauliY, Matrix.of_apply]
  by_cases h : ∀ j, j ≠ i → x j = y j
  · try simp only [h, if_true, mul_one, and_true]
    cases hx : x i <;> cases hy : y i <;> simp [spin, hx, hy]
  · simp [h]

@[simp] theorem site_X_mulVec {n : ℕ} (f : Outcome n → ℂ) (x : Outcome n) (i : Fin n) :
    (site (pauli .X) i *ᵥ f) x = f (flip x i) := by
  classical
  simp [Matrix.mulVec, dotProduct, site_X_entry]

@[simp] theorem site_Y_mulVec {n : ℕ} (f : Outcome n → ℂ) (x : Outcome n) (i : Fin n) :
    (site (pauli .Y) i *ᵥ f) x = -Complex.I * (spin x i : ℂ) * f (flip x i) := by
  classical
  simp [Matrix.mulVec, dotProduct, site_Y_entry]

@[simp] theorem rot_zero (P : Axis) : rot P 0 = 1 := by
  simp [rot]

@[simp] theorem mixer_zero (n : ℕ) (P : Axis) : mixer (n := n) P 0 = 1 := by
  classical
  ext x y
  simp only [mixer, Matrix.of_apply, rot_zero, Matrix.one_apply]
  by_cases hxy : x = y
  · subst y; simp
  · have hex : ∃ i, x i ≠ y i := Function.ne_iff.mp hxy
    obtain ⟨i, hi⟩ := hex
    rw [if_neg hxy]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

@[simp] theorem circuitState_zero {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    circuitState prep P r G γ 0 x = preMixer prep r G γ x := by
  simp [circuitState, edgeMat, preMixer, Matrix.diagonal_pow, Matrix.mulVec_diagonal, Pi.pow_apply, Pi.mul_apply]


@[simp] theorem edgePhase_normSq {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    Complex.normSq (edgePhase G γ x) = 1 := by
  classical
  unfold edgePhase
  rw [map_prod]
  apply Finset.prod_eq_one
  intro e he
  simp [Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.div_re]

@[simp] theorem preMixer_normSq {n : ℕ} (prep : Outcome n → ℂ) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    Complex.normSq (preMixer prep r G γ x) = Complex.normSq (prep x) := by
  simp [preMixer, map_mul, map_pow]

@[simp] theorem born_zero {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    born prep P r G γ 0 x = Complex.normSq (prep x) := by
  simp [born]

@[simp] theorem rot_X_normSq (η : ℝ) (b : Bool) :
    Complex.normSq (rot .X η b false) =
      if b = false then Real.cos (η / 2) ^ 2 else Real.sin (η / 2) ^ 2 := by
  cases b
  · have hr : rot Axis.X η false false = (Real.cos (η / 2) : ℂ) := by
      simp [rot, pauli, QAlgorithms.pauliX]
    rw [hr, Complex.normSq_ofReal]
    simp [pow_two]
  · have hr : rot Axis.X η true false = -Complex.I * (Real.sin (η / 2) : ℂ) := by
      simp [rot, pauli, QAlgorithms.pauliX]
    rw [hr, map_mul, Complex.normSq_neg, Complex.normSq_I, one_mul, Complex.normSq_ofReal]
    simp [pow_two]

theorem cubic_maxDegree {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G) (v : Fin n) :
    maxDegree G = 3 := by
  unfold maxDegree
  rw [show degree G = fun _ => 3 from funext hG]
  exact Finset.sup_const ⟨v, Finset.mem_univ v⟩ 3

theorem degPrep_normSq {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (η : ℝ) (x : Outcome n) :
    Complex.normSq (degPrep G η x) =
      Real.cos (η / 2) ^ (2 * (defects x).card) *
        Real.sin (η / 2) ^ (2 * (n - (defects x).card)) := by
  classical
  unfold degPrep
  rw [map_prod]
  have hh : ∀ v : Fin n,
      Complex.normSq (rot Axis.X (η * ↑(degree G v) / ↑(maxDegree G)) (x v) false) =
        if x v = false then Real.cos (η / 2) ^ 2 else Real.sin (η / 2) ^ 2 := by
    intro v
    rw [hG v, cubic_maxDegree G hG v]
    norm_num
  simp_rw [hh]
  rw [Finset.prod_ite]
  have hc : (Finset.univ.filter (fun v : Fin n => ¬x v = false)).card = n - (defects x).card := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun v : Fin n => x v = false)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    unfold defects
    omega
  simp only [Finset.prod_const, hc, ← pow_mul]
  rfl

 theorem born_zero_deg {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (η γ : ℝ) (P : Axis) (r : ℕ) (x : Outcome n) :
    born (degPrep G η) P r G γ 0 x =
      Real.cos (η / 2) ^ (2 * (defects x).card) *
        Real.sin (η / 2) ^ (2 * (n - (defects x).card)) := by
  rw [born_zero, degPrep_normSq G hG]

 theorem born_zero_had {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (P : Axis)
    (r : ℕ) (x : Outcome n) :
    born (hadPrep n) P r G γ 0 x = (2 : ℝ)⁻¹ ^ n := by
  rw [born_zero]
  simp only [hadPrep, map_pow, map_inv₀, Complex.normSq_ofReal]
  rw [← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]


end TemplateProof
end PhaseEncodedQGE


set_option autoImplicit false

namespace PhaseEncodedQGE
namespace TemplateProof
open Matrix

 theorem rot_hasDerivAt (P : Axis) (a b : Bool) :
    HasDerivAt (fun β : ℝ => rot P β a b)
      ((-Complex.I / 2) * pauli P a b) 0 := by
  have hc : HasDerivAt (fun β : ℝ => (Real.cos (β / 2) : ℂ)) 0 0 := by
    convert ((Real.hasDerivAt_cos (0 / 2)).comp 0
      ((hasDerivAt_id (0 : ℝ)).div_const 2)).ofReal_comp using 1 <;> norm_num
  have hs : HasDerivAt (fun β : ℝ => (Real.sin (β / 2) : ℂ)) (1 / 2 : ℂ) 0 := by
    convert ((Real.hasDerivAt_sin (0 / 2)).comp 0
      ((hasDerivAt_id (0 : ℝ)).div_const 2)).ofReal_comp using 1 <;> norm_num
  change HasDerivAt (fun β : ℝ => (Real.cos (β / 2) : ℂ) *
    ((1 : Matrix Bool Bool ℂ) a b) -
      (Complex.I * (Real.sin (β / 2) : ℂ)) * pauli P a b) _ 0
  apply ((hc.mul_const ((1 : Matrix Bool Bool ℂ) a b)).sub
    ((hs.const_mul Complex.I).mul_const (pauli P a b))).congr_deriv
  simp
  ring

 theorem mixer_hasDerivAt {n : ℕ} (P : Axis) (x y : Outcome n) :
    HasDerivAt (fun β : ℝ => mixer P β x y)
      ((-Complex.I / 2) * generator P x y) 0 := by
  classical
  have h := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n)))
    (fun i _ => rot_hasDerivAt P (x i) (y i))
  change HasDerivAt (fun β : ℝ => ∏ i : Fin n, rot P β (x i) (y i)) _ 0
  apply h.congr_deriv
  simp only [rot_zero, Matrix.one_apply, smul_eq_mul, generator,
    Matrix.sum_apply, site, Matrix.of_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have heq : (∏ j ∈ Finset.univ.erase i, if x j = y j then (1 : ℂ) else 0) =
      if ∀ j, j ≠ i → x j = y j then 1 else 0 := by
    by_cases hxy : ∀ j, j ≠ i → x j = y j
    · rw [if_pos hxy]
      apply Finset.prod_eq_one
      intro j hj
      exact if_pos (hxy j (Finset.mem_erase.mp hj).1)
    · rw [if_neg hxy]
      push_neg at hxy
      obtain ⟨j, hji, hne⟩ := hxy
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) (if_neg hne)
  rw [heq]
  ring


noncomputable def powerTangent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E D : Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 0
  | r + 1 => D * E ^ r + E * powerTangent E D r

 theorem matrix_power_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ℝ → Matrix ι ι ℂ) (E D : Matrix ι ι ℂ)
    (hzero : C 0 = E) (hC : ∀ i j, HasDerivAt (fun β => C β i j) (D i j) 0)
    (r : ℕ) (i j : ι) :
    HasDerivAt (fun β => (C β ^ r) i j) (powerTangent E D r i j) 0 := by
  induction r generalizing i j with
  | zero => simpa [powerTangent] using hasDerivAt_const (0 : ℝ) ((1 : Matrix ι ι ℂ) i j)
  | succ r ih =>
    have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset ι))
      (fun k _ => (hC i k).mul (ih k j))
    have heq : (fun β => (C β ^ (r + 1)) i j) =
        fun β => ∑ k : ι, C β i k * (C β ^ r) k j := by
      funext β
      rw [pow_succ', Matrix.mul_apply]
    rw [heq]
    apply h.congr_deriv
    simp only [hzero, powerTangent, Matrix.add_apply, Matrix.mul_apply]
    exact Finset.sum_add_distrib

 theorem matrix_power_gen_tangent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E S : Matrix ι ι ℂ) (c : ℂ) (r : ℕ) :
    powerTangent E (c • (S * E)) r =
      c • ∑ b ∈ Finset.Icc 1 r, E ^ (r - b) * S * E ^ b := by
  induction r with
  | zero => simp [powerTangent]
  | succ r ih =>
    rw [powerTangent, ih, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
    have hs : E * (∑ b ∈ Finset.Icc 1 r, E ^ (r - b) * S * E ^ b) =
        ∑ b ∈ Finset.Icc 1 r, E ^ (r + 1 - b) * S * E ^ b := by
      rw [Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      have hb' : b ≤ r := (Finset.mem_Icc.mp hb).2
      rw [show r + 1 - b = (r - b) + 1 by omega, pow_succ']
      simp only [Matrix.mul_assoc]
    rw [hs]
    congr 1
    rw [Finset.sum_Icc_succ_top (by omega)]
    rw [Nat.sub_self, pow_zero, Matrix.one_mul, pow_succ', ← Matrix.mul_assoc]
    exact add_comm _ _

 theorem phase_step_hasDerivAt {n : ℕ} (P : Axis) (G : SimpleGraph (Fin n)) (γ : ℝ)
    (x y : Outcome n) :
    HasDerivAt (fun β : ℝ => (mixer (n := n) P β * edgeMat G γ) x y)
      (((-Complex.I / 2) • (generator (n := n) P * edgeMat G γ)) x y) 0 := by
  classical
  simp only [Matrix.mul_apply]
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Outcome n)))
    (fun z _ => (mixer_hasDerivAt P x z).mul_const (edgeMat G γ z y))
  apply h.congr_deriv
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  ring

 theorem circuitState_hasDerivAt {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    HasDerivAt (fun β : ℝ => circuitState prep P r G γ β x)
      ((-Complex.I / 2) * ∑ b ∈ Finset.Icc 1 r,
        ((edgeMat G γ ^ (r - b) * generator P * edgeMat G γ ^ b) *ᵥ prep) x) 0 := by
  classical
  have hp := matrix_power_hasDerivAt (fun β => mixer (n := n) P β * edgeMat G γ)
    (edgeMat G γ) ((-Complex.I / 2) • (generator (n := n) P * edgeMat G γ))
    (by simp) (phase_step_hasDerivAt P G γ) r
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Outcome n)))
    (fun y _ => (hp x y).mul_const (prep y))
  change HasDerivAt (fun β : ℝ => ∑ y, ((mixer (n := n) P β * edgeMat G γ) ^ r) x y * prep y) _ 0
  apply h.congr_deriv
  simp only [matrix_power_gen_tangent, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro y hy
  ring

 theorem bornDeriv_generator {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    bornDeriv prep P r G γ x =
      (starRingEnd ℂ (preMixer prep r G γ x) *
        ∑ b ∈ Finset.Icc 1 r,
          ((edgeMat G γ ^ (r - b) * generator P * edgeMat G γ ^ b) *ᵥ prep) x).im := by
  have hd := (circuitState_hasDerivAt prep P r G γ x).norm_sq
  have heq : (fun β : ℝ => born prep P r G γ β x) =
      fun β => ‖circuitState prep P r G γ β x‖ ^ 2 := by
    funext β
    exact Complex.normSq_eq_norm_sq _
  unfold bornDeriv
  rw [heq, hd.deriv, Complex.inner, circuitState_zero]
  simp only [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im]
  norm_num
  ring

end TemplateProof
end PhaseEncodedQGE

set_option autoImplicit false
namespace PhaseEncodedQGE
namespace TemplateProof
open Matrix

noncomputable def siteWeight {n : ℕ} (P : Axis) (x : Outcome n) (i : Fin n) : ℂ :=
  match P with
  | .X => 1
  | .Y => -Complex.I * (spin x i : ℂ)

 theorem generator_mulVec {n : ℕ} (P : Axis) (f : Outcome n → ℂ) (x : Outcome n) :
    (generator P *ᵥ f) x = ∑ i : Fin n, siteWeight P x i * f (flip x i) := by
  classical
  cases P <;> simp [generator, Matrix.sum_mulVec, Finset.sum_apply, siteWeight]

 theorem phase_sandwich {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r b : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n)
    (hb : b ≤ r) (q e : Fin n → ℂ)
    (hq : ∀ i, prep (flip x i) = q i * prep x)
    (he : ∀ i, edgePhase G γ (flip x i) = edgePhase G γ x * e i) :
    ((edgeMat G γ ^ (r - b) * generator P * edgeMat G γ ^ b) *ᵥ prep) x =
      preMixer prep r G γ x * ∑ i : Fin n, siteWeight P x i * q i * e i ^ b := by
  classical
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [edgeMat, Matrix.diagonal_pow, Matrix.mulVec_diagonal, Pi.pow_apply,
    Pi.mul_apply, generator_mulVec]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hq, he, mul_pow]
  unfold preMixer
  have hp : edgePhase G γ x ^ (r - b) * edgePhase G γ x ^ b = edgePhase G γ x ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hb]
  calc
    _ = (edgePhase G γ x ^ (r - b) * edgePhase G γ x ^ b) * prep x *
        (siteWeight P x i * q i * e i ^ b) := by ring
    _ = _ := by rw [hp]

 theorem firstOrder_expansion {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n)
    (hp : prep x ≠ 0) (q e : Fin n → ℂ)
    (hq : ∀ i, prep (flip x i) = q i * prep x)
    (he : ∀ i, edgePhase G γ (flip x i) = edgePhase G γ x * e i) :
    firstOrder prep P r G γ x =
      ∑ b ∈ Finset.Icc 1 r, ∑ i : Fin n, (siteWeight P x i * q i * e i ^ b).im := by
  classical
  unfold firstOrder
  rw [bornDeriv_generator]
  have hphase : preMixer prep r G γ x ≠ 0 := by
    unfold preMixer
    apply mul_ne_zero _ hp
    apply pow_ne_zero
    intro h
    have hn := edgePhase_normSq G γ x
    rw [h, Complex.normSq_zero] at hn
    norm_num at hn
  have hn : Complex.normSq (preMixer prep r G γ x) ≠ 0 :=
    mt Complex.normSq_eq_zero.mp hphase
  have hsum : (∑ b ∈ Finset.Icc 1 r,
      ((edgeMat G γ ^ (r - b) * generator P * edgeMat G γ ^ b) *ᵥ prep) x) =
      preMixer prep r G γ x * ∑ b ∈ Finset.Icc 1 r,
        ∑ i : Fin n, siteWeight P x i * q i * e i ^ b := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    exact phase_sandwich prep P r b G γ x (Finset.mem_Icc.mp hb).2 q e hq he
  rw [hsum, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self]
  rw [Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.im_sum]
  rw [← circuitState_zero prep P r G γ x]
  change (Complex.normSq (circuitState prep P r G γ 0 x) *
    ∑ b ∈ Finset.Icc 1 r, ∑ i : Fin n, (siteWeight P x i * q i * e i ^ b).im) /
      Complex.normSq (circuitState prep P r G γ 0 x) = _
  exact mul_div_cancel_left₀ _ (by simpa using hn)

end TemplateProof
end PhaseEncodedQGE

set_option autoImplicit false
namespace PhaseEncodedQGE
namespace TemplateProof
open Matrix

 theorem degPrep_cubic {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (η : ℝ) (x : Outcome n) :
    degPrep G η x = ∏ v : Fin n,
      if x v then -Complex.I * (Real.sin (η / 2) : ℂ) else (Real.cos (η / 2) : ℂ) := by
  classical
  unfold degPrep
  apply Finset.prod_congr rfl
  intro v hv
  rw [hG v, cubic_maxDegree G hG v]
  norm_num
  cases hx : x v <;> simp [hx, rot, pauli, QAlgorithms.pauliX, Matrix.one_apply]

 theorem degPrep_ne_zero {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (η : ℝ) (hc : Real.cos (η / 2) ≠ 0) (hs : Real.sin (η / 2) ≠ 0)
    (x : Outcome n) : degPrep G η x ≠ 0 := by
  classical
  rw [degPrep_cubic G hG]
  apply Finset.prod_ne_zero_iff.mpr
  intro v hv
  split
  · exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hs)
  · exact Complex.ofReal_ne_zero.mpr hc

 theorem degPrep_flip {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (η : ℝ) (hc : Real.cos (η / 2) ≠ 0) (hs : Real.sin (η / 2) ≠ 0)
    (x : Outcome n) (i : Fin n) :
    degPrep G η (flip x i) =
      (if x i then Complex.I * ((Real.tan (η / 2))⁻¹ : ℂ)
        else -Complex.I * (Real.tan (η / 2) : ℂ)) * degPrep G η x := by
  classical
  rw [degPrep_cubic G hG, degPrep_cubic G hG]
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
    (fun v => if flip x i v then -Complex.I * (Real.sin (η / 2) : ℂ)
      else (Real.cos (η / 2) : ℂ)) (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
    (fun v => if x v then -Complex.I * (Real.sin (η / 2) : ℂ)
      else (Real.cos (η / 2) : ℂ)) (Finset.mem_univ i)]
  have hp : (∏ v ∈ Finset.univ.erase i,
      if flip x i v then -Complex.I * (Real.sin (η / 2) : ℂ) else (Real.cos (η / 2) : ℂ)) =
      ∏ v ∈ Finset.univ.erase i,
        if x v then -Complex.I * (Real.sin (η / 2) : ℂ) else (Real.cos (η / 2) : ℂ) := by
    apply Finset.prod_congr rfl
    intro v hv
    rw [flip_other x i v (Finset.mem_erase.mp hv).1]
  rw [hp, flip_same]
  have hc' : (Real.cos (η / 2) : ℂ) ≠ 0 := by exact_mod_cast hc
  have hs' : (Real.sin (η / 2) : ℂ) ≠ 0 := by exact_mod_cast hs
  cases hx : x i <;> simp only [hx, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    Bool.true_eq_false, if_false, if_true]
  · rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
    field_simp
  · rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
    field_simp
    simp [Complex.I_sq]

 theorem hadPrep_ne_zero (n : ℕ) (x : Outcome n) : hadPrep n x ≠ 0 := by
  simp [hadPrep, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]

 theorem spinSum_eq {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (x : Outcome n) (i : Fin n) :
    spinSum G x i = 2 * (kdef G (defects x) i : ℤ) - 3 := by
  classical
  have hd : (nbrs G i ∩ defects x) = (nbrs G i).filter (fun v => x v = false) := by
    ext v
    simp [defects]
  have ht := Finset.card_filter_add_card_filter_not (s := nbrs G i) (p := fun v => x v = false)
  rw [← degree, hG] at ht
  unfold spinSum spin
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg, mul_one]
  rw [kdef, hd]
  have hf : (nbrs G i).filter (fun v => x v = true) =
      (nbrs G i).filter (fun v => ¬ x v = false) := by
    ext v
    cases x v <;> simp
  rw [hf]
  have hf' : (nbrs G i).filter (fun v => ¬ x v = true) =
      (nbrs G i).filter (fun v => x v = false) := by
    ext v
    cases x v <;> simp
  rw [hf']
  omega

end TemplateProof
end PhaseEncodedQGE

set_option autoImplicit false
namespace PhaseEncodedQGE
namespace TemplateProof

 theorem exp_I_re (a : ℝ) : (Complex.exp (Complex.I * (a : ℂ))).re = Real.cos a := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

 theorem exp_I_im (a : ℝ) : (Complex.exp (Complex.I * (a : ℂ))).im = Real.sin a := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

 theorem phase_power {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n)
    (i : Fin n) (b : ℕ) :
    Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)) ^ b =
      Complex.exp (Complex.I * (((b : ℝ) * γ * (spin x i : ℝ) * (spinSum G x i : ℝ) : ℝ) : ℂ)) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

 theorem X_local_term {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (γ t : ℝ) (x : Outcome n) (i : Fin n) (b : ℕ) :
    ((if x i then Complex.I * (t⁻¹ : ℂ) else -Complex.I * (t : ℂ)) *
      Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)) ^ b).im =
      if x i then t⁻¹ * Real.cos ((b : ℝ) * γ * (2 * (kdef G (defects x) i : ℝ) - 3))
      else -t * Real.cos ((b : ℝ) * γ * (2 * (kdef G (defects x) i : ℝ) - 3)) := by
  rw [phase_power]
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, zero_sub, add_zero, zero_add, exp_I_re, exp_I_im]
  have hss : (spinSum G x i : ℝ) = 2 * (kdef G (defects x) i : ℝ) - 3 := by
    exact_mod_cast spinSum_eq G hG x i
  rw [hss]
  cases hx : x i <;> simp [spin, hx, Real.cos_neg, mul_assoc]

 theorem had_local_term {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (γ : ℝ) (x : Outcome n) (i : Fin n) :
    (Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ))).im =
      if x i then -Real.sin (γ * (2 * (kdef G (defects x) i : ℝ) - 3))
      else Real.sin (γ * (2 * (kdef G (defects x) i : ℝ) - 3)) := by
  have hss : (spinSum G x i : ℝ) = 2 * (kdef G (defects x) i : ℝ) - 3 := by
    exact_mod_cast spinSum_eq G hG x i
  have he : Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)) =
      Complex.exp (Complex.I * ((γ * (spin x i : ℝ) * (spinSum G x i : ℝ) : ℝ) : ℂ)) := by
    congr 1
    push_cast
    ring
  rw [he, exp_I_im, hss]
  cases hx : x i <;> simp [spin, hx, mul_assoc, Real.sin_neg]

 theorem Y_local_term {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (γ t : ℝ) (x : Outcome n) (i : Fin n) :
    ((-Complex.I * (spin x i : ℂ)) *
      (if x i then Complex.I * (t⁻¹ : ℂ) else -Complex.I * (t : ℂ)) *
      Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ))).im =
      if x i then t⁻¹ * Real.sin (γ * (2 * (kdef G (defects x) i : ℝ) - 3))
      else -t * Real.sin (γ * (2 * (kdef G (defects x) i : ℝ) - 3)) := by
  have hz := had_local_term G hG γ x i
  cases hx : x i <;> simp [spin, hx] at hz <;>
    simp [spin, hx, Complex.mul_im, Complex.mul_re, hz]

 theorem sum_by_bit {n : ℕ} (x : Outcome n) (a b : Fin n → ℝ) :
    (∑ i : Fin n, if x i then a i else b i) =
      ∑ i ∈ Finset.univ \ defects x, a i + ∑ i ∈ defects x, b i := by
  classical
  rw [Finset.sum_ite]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext v
    cases x v <;> simp [defects]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext v
    cases x v <;> simp [defects]

end TemplateProof
end PhaseEncodedQGE


set_option autoImplicit false

namespace PhaseEncodedQGE
namespace EdgeFlipProof

@[simp] theorem spin_flip_same {n : ℕ} (x : Outcome n) (i : Fin n) :
    spin (flip x i) i = -spin x i := by
  cases h : x i <;> simp [spin, flip, h]

@[simp] theorem spin_flip_other {n : ℕ} (x : Outcome n) (i j : Fin n) (h : j ≠ i) :
    spin (flip x i) j = spin x j := by simp [spin, flip, h]

open Classical in
noncomputable def orientedEdges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)

theorem incident_sum {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) (f : Fin n → ℤ) :
    (∑ e ∈ orientedEdges G, if e.1 = i then f e.2 else 0) +
      (∑ e ∈ orientedEdges G, if e.2 = i then f e.1 else 0) =
      ∑ j ∈ nbrs G i, f j := by
  classical
  simp only [orientedEdges, nbrs, Finset.sum_filter, Fintype.sum_prod_type]
  have hrow : (∑ x : Fin n, ∑ y : Fin n,
      if x < y ∧ G.Adj x y then (if x = i then f y else 0) else 0) =
      ∑ y : Fin n, if i < y ∧ G.Adj i y then f y else 0 := by
    simp_rw [show ∀ x y : Fin n,
      (if x < y ∧ G.Adj x y then (if x = i then f y else 0) else 0) =
      (if x = i then (if i < y ∧ G.Adj i y then f y else 0) else 0) from
        fun x y => by by_cases h : x = i <;> simp [h]]
    simp
  have hcol : (∑ x : Fin n, ∑ y : Fin n,
      if x < y ∧ G.Adj x y then (if y = i then f x else 0) else 0) =
      ∑ x : Fin n, if x < i ∧ G.Adj x i then f x else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    simp_rw [show ∀ y : Fin n,
      (if x < y ∧ G.Adj x y then (if y = i then f x else 0) else 0) =
      (if y = i then (if x < i ∧ G.Adj x i then f x else 0) else 0) from
        fun y => by by_cases h : y = i <;> simp [h]]
    simp
  rw [hrow, hcol, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rcases lt_trichotomy i j with hlt | heq | hgt
  · simp [hlt, not_lt_of_gt hlt, G.adj_comm]
  · subst j; simp
  · simp [hgt, not_lt_of_gt hgt, G.adj_comm]

noncomputable def edgeEnergy {n : ℕ} (G : SimpleGraph (Fin n)) (x : Outcome n) : ℤ :=
  ∑ e ∈ orientedEdges G, spin x e.1 * spin x e.2

theorem edgeEnergy_flip {n : ℕ} (G : SimpleGraph (Fin n)) (x : Outcome n) (i : Fin n) :
    edgeEnergy G (flip x i) = edgeEnergy G x - 2 * spin x i * spinSum G x i := by
  classical
  have hlocal : ∀ e ∈ orientedEdges G,
      spin (flip x i) e.1 * spin (flip x i) e.2 = spin x e.1 * spin x e.2 -
        2 * spin x i * ((if e.1 = i then spin x e.2 else 0) +
          (if e.2 = i then spin x e.1 else 0)) := by
    intro e he
    have he' := (Finset.mem_filter.mp he).2.1
    by_cases h1 : e.1 = i
    · have h2 : e.2 ≠ i := by intro h2; simp [h1, h2] at he'
      simp [h1, h2]
      ring
    · by_cases h2 : e.2 = i
      · simp [h1, h2]
        ring
      · simp [h1, h2]
  unfold edgeEnergy
  rw [Finset.sum_congr rfl hlocal, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_add_distrib, incident_sum]
  rfl

theorem edgePhase_eq_exp {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    edgePhase G γ x = Complex.exp (-(Complex.I * γ * (edgeEnergy G x : ℂ)) / 2) := by
  classical
  unfold edgePhase
  rw [← Complex.exp_sum]
  congr 1
  simp only [edgeEnergy, orientedEdges, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_div, Finset.sum_neg_distrib]
  rw [← Finset.sum_neg_distrib, Finset.sum_div]

theorem edgePhase_flip {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) (i : Fin n) :
    edgePhase G γ (flip x i) = edgePhase G γ x *
      Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)) := by
  rw [edgePhase_eq_exp, edgePhase_eq_exp, ← Complex.exp_add]
  congr 1
  rw [edgeEnergy_flip]
  push_cast
  ring

end EdgeFlipProof
end PhaseEncodedQGE

set_option autoImplicit false
namespace PhaseEncodedQGE
namespace TemplateProof

 theorem template_X {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (η γ : ℝ) (hc : Real.cos (η / 2) ≠ 0) (hs : Real.sin (η / 2) ≠ 0)
    (r : ℕ) (x : Outcome n) :
    firstOrder (degPrep G η) .X r G γ x =
      (Real.tan (η / 2))⁻¹ * ∑ j ∈ Finset.univ \ defects x, hX r γ (kdef G (defects x) j) -
        Real.tan (η / 2) * ∑ j ∈ defects x, hX r γ (kdef G (defects x) j) := by
  classical
  rw [firstOrder_expansion (degPrep G η) .X r G γ x (degPrep_ne_zero G hG η hc hs x)
    (fun i => if x i then Complex.I * ((Real.tan (η / 2))⁻¹ : ℂ)
      else -Complex.I * (Real.tan (η / 2) : ℂ))
    (fun i => Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)))
    (degPrep_flip G hG η hc hs x) (EdgeFlipProof.edgePhase_flip G γ x)]
  simp only [siteWeight, one_mul]
  simp_rw [X_local_term G hG]
  rw [Finset.sum_comm]
  have hv : (∑ i : Fin n, ∑ b ∈ Finset.Icc 1 r,
      if x i then (Real.tan (η / 2))⁻¹ * Real.cos ((b : ℝ) * γ * (2 * (kdef G (defects x) i : ℝ) - 3))
      else -Real.tan (η / 2) * Real.cos ((b : ℝ) * γ * (2 * (kdef G (defects x) i : ℝ) - 3))) =
      ∑ i : Fin n, if x i then (Real.tan (η / 2))⁻¹ * hX r γ (kdef G (defects x) i)
        else -Real.tan (η / 2) * hX r γ (kdef G (defects x) i) := by
    apply Finset.sum_congr rfl
    intro i hi
    cases hx : x i <;> simp [hx, hX, Finset.mul_sum]
  rw [hv, sum_by_bit]
  simp only [← Finset.mul_sum, sub_eq_add_neg, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]

 theorem template_Y {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (η γ : ℝ) (hc : Real.cos (η / 2) ≠ 0) (hs : Real.sin (η / 2) ≠ 0)
    (x : Outcome n) :
    firstOrder (degPrep G η) .Y 1 G γ x =
      (Real.tan (η / 2))⁻¹ * ∑ j ∈ Finset.univ \ defects x, hY γ (kdef G (defects x) j) -
        Real.tan (η / 2) * ∑ j ∈ defects x, hY γ (kdef G (defects x) j) := by
  classical
  rw [firstOrder_expansion (degPrep G η) .Y 1 G γ x (degPrep_ne_zero G hG η hc hs x)
    (fun i => if x i then Complex.I * ((Real.tan (η / 2))⁻¹ : ℂ)
      else -Complex.I * (Real.tan (η / 2) : ℂ))
    (fun i => Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)))
    (degPrep_flip G hG η hc hs x) (EdgeFlipProof.edgePhase_flip G γ x)]
  simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, siteWeight]
  simp_rw [Y_local_term G hG]
  rw [sum_by_bit]
  simp only [← Finset.mul_sum, sub_eq_add_neg, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, hY]

 theorem template_had {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (γ : ℝ) (x : Outcome n) :
    firstOrder (hadPrep n) .X 1 G γ x =
      ∑ j ∈ defects x, Real.sin (γ * (2 * (kdef G (defects x) j : ℝ) - 3)) -
        ∑ j ∈ Finset.univ \ defects x, Real.sin (γ * (2 * (kdef G (defects x) j : ℝ) - 3)) := by
  classical
  rw [firstOrder_expansion (hadPrep n) .X 1 G γ x (hadPrep_ne_zero n x)
    (fun _ => 1)
    (fun i => Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)))
    (by intro i; simp [hadPrep]) (EdgeFlipProof.edgePhase_flip G γ x)]
  simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, siteWeight, one_mul]
  simp_rw [had_local_term G hG]
  rw [sum_by_bit]
  simp only [Finset.sum_neg_distrib, sub_eq_add_neg]
  exact add_comm _ _

end TemplateProof
end PhaseEncodedQGE

namespace PhaseEncodedQGE.Determination

/-- Grouping a finite sum by the four possible cubic-neighbour counts. -/
theorem sum_group_four {ι : Type*} (s : Finset ι) (k : ι → ℕ) (h : ℕ → ℝ)
    (hk : ∀ i ∈ s, k i ≤ 3) :
    (∑ i ∈ s, h (k i)) =
      ((s.filter (fun i => k i = 0)).card : ℝ) * h 0 +
      ((s.filter (fun i => k i = 1)).card : ℝ) * h 1 +
      ((s.filter (fun i => k i = 2)).card : ℝ) * h 2 +
      ((s.filter (fun i => k i = 3)).card : ℝ) * h 3 := by
  classical
  have hf := Finset.sum_fiberwise_of_maps_to
    (s := s) (t := Finset.range 4) (g := k)
    (fun i hi => Finset.mem_range.mpr (by have := hk i hi; omega)) (fun i => h (k i))
  calc
    (∑ i ∈ s, h (k i)) = ∑ j ∈ Finset.range 4, ∑ i ∈ s with k i = j, h (k i) := hf.symm
    _ = ∑ j ∈ Finset.range 4, ((s.filter (fun i => k i = j)).card : ℝ) * h j := by
      apply Finset.sum_congr rfl
      intro j hj
      calc
        _ = ∑ i ∈ s with k i = j, h j := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
        _ = _ := by simp
    _ = _ := by norm_num [Finset.sum_range_succ]

/-- The profile counts cover all vertices in a cubic neighbourhood-count partition. -/
theorem count_group_four {ι : Type*} (s : Finset ι) (k : ι → ℕ)
    (hk : ∀ i ∈ s, k i ≤ 3) :
    ((s.filter (fun i => k i = 0)).card : ℝ) +
      ((s.filter (fun i => k i = 1)).card : ℝ) +
      ((s.filter (fun i => k i = 2)).card : ℝ) +
      ((s.filter (fun i => k i = 3)).card : ℝ) = (s.card : ℝ) := by
  simpa using (sum_group_four s k (fun _ => (1 : ℝ)) hk).symm

lemma hX_three_eq_zero (r : ℕ) (γ : ℝ) : hX r γ 3 = hX r γ 0 := by
  unfold hX
  apply Finset.sum_congr rfl
  intro b hb
  norm_num only [Nat.cast_ofNat]
  have ha : (b : ℝ) * γ * 3 = -((b : ℝ) * γ * -3) := by ring
  rw [ha, Real.cos_neg]

lemma hX_two_eq_one (r : ℕ) (γ : ℝ) : hX r γ 2 = hX r γ 1 := by
  unfold hX
  apply Finset.sum_congr rfl
  intro b hb
  norm_num only [Nat.cast_ofNat]
  have ha : (b : ℝ) * γ * 1 = -((b : ℝ) * γ * -1) := by ring
  rw [ha, Real.cos_neg]

lemma kdef_le_three {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (D : Finset (Fin n)) (j : Fin n) : kdef G D j ≤ 3 := by
  calc
    kdef G D j ≤ degree G j := Finset.card_le_card Finset.inter_subset_left
    _ = 3 := hG j

lemma even_profile_sum {ι : Type*} (s : Finset ι) (k : ι → ℕ) (h : ℕ → ℝ)
    (hk : ∀ i ∈ s, k i ≤ 3) (h3 : h 3 = h 0) (h2 : h 2 = h 1) :
    (∑ i ∈ s, h (k i)) =
      (h 0 - h 1) * (((s.filter (fun i => k i = 0)).card : ℝ) +
        ((s.filter (fun i => k i = 3)).card : ℝ)) + (s.card : ℝ) * h 1 := by
  rw [sum_group_four s k h hk, h3, h2, ← count_group_four s k hk]
  ring

lemma x_sum_inside {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (D : Finset (Fin n)) (r : ℕ) (γ : ℝ) :
    (∑ j ∈ D, hX r γ (kdef G D j)) =
      (hX r γ 0 - hX r γ 1) * (Ein G D : ℝ) + (D.card : ℝ) * hX r γ 1 := by
  convert even_profile_sum D (kdef G D) (hX r γ)
    (fun j _ => kdef_le_three G hG D j) (hX_three_eq_zero r γ) (hX_two_eq_one r γ) using 1
  simp only [Ein, qin, Nat.cast_add]

lemma x_sum_outside {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (D : Finset (Fin n)) (r : ℕ) (γ : ℝ) :
    (∑ j ∈ Finset.univ \ D, hX r γ (kdef G D j)) =
      (hX r γ 0 - hX r γ 1) * (Eout G D : ℝ) + ((n : ℝ) - D.card) * hX r γ 1 := by
  convert even_profile_sum (Finset.univ \ D) (kdef G D) (hX r γ)
    (fun j _ => kdef_le_three G hG D j) (hX_three_eq_zero r γ) (hX_two_eq_one r γ) using 1
  simp only [Eout, qout, Nat.cast_add]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub (show D.card ≤ n by simpa using Finset.card_le_univ D)]

/-- The exact extremal-count readout, derived only from the raw template. -/
lemma x_extremal_formula_of_template {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (η γ : ℝ) (r : ℕ) (x : Outcome n)
    (htemplate : firstOrder (degPrep G η) .X r G γ x =
      (Real.tan (η / 2))⁻¹ * ∑ j ∈ Finset.univ \ defects x, hX r γ (kdef G (defects x) j) -
      Real.tan (η / 2) * ∑ j ∈ defects x, hX r γ (kdef G (defects x) j)) :
    firstOrder (degPrep G η) .X r G γ x =
      ((hX r γ 0 - hX r γ 1) * (Eout G (defects x) : ℝ) +
        ((n : ℝ) - (defects x).card) * hX r γ 1) / Real.tan (η / 2) -
      Real.tan (η / 2) * ((hX r γ 0 - hX r γ 1) * (Ein G (defects x) : ℝ) +
        ((defects x).card : ℝ) * hX r γ 1) := by
  rw [htemplate, x_sum_inside G hG, x_sum_outside G hG]
  simp only [div_eq_mul_inv]
  ring


lemma sin_three_mul (γ : ℝ) : Real.sin (3 * γ) = 3 * Real.sin γ - 4 * Real.sin γ ^ 3 := by
  have h : 3 * γ = 2 * γ + γ := by ring
  rw [h, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
  have hh := congrArg (fun z : ℝ => z * Real.sin γ) (Real.sin_sq_add_cos_sq γ)
  nlinarith [hh]

lemma y_sum_inside {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (D : Finset (Fin n)) (γ : ℝ) :
    (∑ j ∈ D, hY γ (kdef G D j)) =
      ((oddIn G D).1 : ℝ) * Real.sin (3 * γ) +
      ((oddIn G D).2 : ℝ) * Real.sin γ := by
  rw [sum_group_four D (kdef G D) (hY γ) (fun j _ => kdef_le_three G hG D j)]
  simp only [oddIn, qin, Int.cast_sub, Int.cast_natCast, hY]
  norm_num only [Nat.cast_ofNat]
  have h3 : γ * 3 = 3 * γ := by ring
  have hn3 : γ * -3 = -(3 * γ) := by ring
  simp only [mul_one, mul_neg_one, hn3, h3, Real.sin_neg]
  ring

lemma y_sum_outside {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (D : Finset (Fin n)) (γ : ℝ) :
    (∑ j ∈ Finset.univ \ D, hY γ (kdef G D j)) =
      ((oddOut G D).1 : ℝ) * Real.sin (3 * γ) +
      ((oddOut G D).2 : ℝ) * Real.sin γ := by
  rw [sum_group_four (Finset.univ \ D) (kdef G D) (hY γ) (fun j _ => kdef_le_three G hG D j)]
  simp only [oddOut, qout, Int.cast_sub, Int.cast_natCast, hY]
  norm_num only [Nat.cast_ofNat]
  have h3 : γ * 3 = 3 * γ := by ring
  have hn3 : γ * -3 = -(3 * γ) := by ring
  simp only [mul_one, mul_neg_one, hn3, h3, Real.sin_neg]
  ring

/-- The exact four-coordinate odd-reading formula, without any numerical approximation. -/
lemma y_odd_formula_of_template {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (η γ : ℝ) (x : Outcome n)
    (htemplate : firstOrder (degPrep G η) .Y 1 G γ x =
      (Real.tan (η / 2))⁻¹ * ∑ j ∈ Finset.univ \ defects x, hY γ (kdef G (defects x) j) -
      Real.tan (η / 2) * ∑ j ∈ defects x, hY γ (kdef G (defects x) j)) :
    firstOrder (degPrep G η) .Y 1 G γ x =
      (((oddOut G (defects x)).1 : ℝ) * (3 * Real.sin γ - 4 * Real.sin γ ^ 3) +
        ((oddOut G (defects x)).2 : ℝ) * Real.sin γ) / Real.tan (η / 2) -
      Real.tan (η / 2) *
        (((oddIn G (defects x)).1 : ℝ) * (3 * Real.sin γ - 4 * Real.sin γ ^ 3) +
          ((oddIn G (defects x)).2 : ℝ) * Real.sin γ) := by
  rw [htemplate, y_sum_inside G hG, y_sum_outside G hG, sin_three_mul]
  simp only [div_eq_mul_inv]
  ring


end PhaseEncodedQGE.Determination

namespace PhaseEncodedQGE
namespace ComplementProof

private theorem four_counts (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℕ)
    (hsize : a₀ + a₁ + a₂ + a₃ = b₀ + b₁ + b₂ + b₃)
    (heven : a₀ + a₃ = b₀ + b₃)
    (hodd₁ : (a₃ : ℤ) - a₀ = (b₃ : ℤ) - b₀)
    (hodd₂ : (a₂ : ℤ) - a₁ = (b₂ : ℤ) - b₁) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  omega

private theorem inside_total {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (D : Finset (Fin n)) :
    qin G D 0 + qin G D 1 + qin G D 2 + qin G D 3 = D.card := by
  have h := Determination.count_group_four D (kdef G D)
    (fun j _ => Determination.kdef_le_three G hG D j)
  unfold qin
  exact_mod_cast h

private theorem outside_total {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (D : Finset (Fin n)) :
    qout G D 0 + qout G D 1 + qout G D 2 + qout G D 3 = n - D.card := by
  have h := Determination.count_group_four (Finset.univ \ D) (kdef G D)
    (fun j _ => Determination.kdef_le_three G hG D j)
  have he : qout G D 0 + qout G D 1 + qout G D 2 + qout G D 3 = (Finset.univ \ D).card := by
    unfold qout
    exact_mod_cast h
  rwa [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin] at he

theorem profile_of_readings {n : ℕ} (G H : SimpleGraph (Fin n)) (hG : IsCubic G) (hH : IsCubic H)
    (D E : Finset (Fin n)) (hsize : D.card = E.card)
    (hEin : Ein G D = Ein H E) (hEout : Eout G D = Eout H E)
    (hOddIn : oddIn G D = oddIn H E) (hOddOut : oddOut G D = oddOut H E) :
    profile G D = profile H E := by
  have hIn := four_counts (qin G D 0) (qin G D 1) (qin G D 2) (qin G D 3)
    (qin H E 0) (qin H E 1) (qin H E 2) (qin H E 3)
    (by rw [inside_total G hG, inside_total H hH, hsize]) hEin
    (congrArg Prod.fst hOddIn) (congrArg Prod.snd hOddIn)
  have hOut := four_counts (qout G D 0) (qout G D 1) (qout G D 2) (qout G D 3)
    (qout H E 0) (qout H E 1) (qout H E 2) (qout H E 3)
    (by rw [outside_total G hG, outside_total H hH, hsize]) hEout
    (congrArg Prod.fst hOddOut) (congrArg Prod.snd hOddOut)
  unfold profile
  apply Prod.ext
  · funext k
    fin_cases k
    · exact hIn.1
    · exact hIn.2.1
    · exact hIn.2.2.1
    · exact hIn.2.2.2
  · funext k
    fin_cases k
    · exact hOut.1
    · exact hOut.2.1
    · exact hOut.2.2.1
    · exact hOut.2.2.2

end ComplementProof
end PhaseEncodedQGE

namespace PhaseEncodedQGE

open Matrix

/-- Corollary A.19, complementarity (Miller, Lee, *Structural Accessibility in Phase-Encoded Quantum Graph Embeddings*, STOC 2027 submission (build 2026-11-03), App. A.1.6, p.21).

For the single-repetition members, `h^{X,1}(k) = cos(γ(2k − 3))` is even and
`h^{Y,1}(k) = sin(γ(2k − 3))` is odd under `k ↦ 3 − k`. Consequently the PE-X1 value of an outcome
is a function of the even readings `(E_in, E_out)` of its profile and the PE-Y1 value a function of
the odd readings `(q_3 − q_0, q_2 − q_1)^in`, `(q_3 − q_0, q_2 − q_1)^out`. Given `|D|` and `n`, the
even and odd readings together determine the profile (18): for either count vector, `q_0 + q_3`,
`q_1 + q_2` and `q_3 − q_0`, `q_2 − q_1` are four independent linear forms in `(q_0, …, q_3)`.

**Formalization Note** "A function of" is stated as: equal readings (and, for the X value, equal
`|D|` on the same `n`, as in (27)) give equal values, across two cubic graphs on `Fin n` and the
degree-aware preparation with `cos(η/2) ≠ 0 ≠ sin(η/2)`. The independence of the four forms is the
nonvanishing of the determinant of their coefficient matrix. -/
theorem _root_.solution (γ : ℝ) :
    (∀ k : ℕ, k ≤ 3 → hX 1 γ (3 - k) = hX 1 γ k ∧ hY γ (3 - k) = -hY γ k) ∧
    (∀ (n : ℕ) (G G' : SimpleGraph (Fin n)), IsCubic G → IsCubic G' → ∀ (η : ℝ),
      Real.cos (η / 2) ≠ 0 → Real.sin (η / 2) ≠ 0 → ∀ x x' : Outcome n,
        (defects x).card = (defects x').card →
        Ein G (defects x) = Ein G' (defects x') → Eout G (defects x) = Eout G' (defects x') →
        firstOrder (degPrep G η) .X 1 G γ x = firstOrder (degPrep G' η) .X 1 G' γ x') ∧
    (∀ (n : ℕ) (G G' : SimpleGraph (Fin n)), IsCubic G → IsCubic G' → ∀ (η : ℝ),
      Real.cos (η / 2) ≠ 0 → Real.sin (η / 2) ≠ 0 → ∀ x x' : Outcome n,
        oddIn G (defects x) = oddIn G' (defects x') → oddOut G (defects x) = oddOut G' (defects x') →
        firstOrder (degPrep G η) .Y 1 G γ x = firstOrder (degPrep G' η) .Y 1 G' γ x') ∧
    (∀ (n : ℕ) (G G' : SimpleGraph (Fin n)), IsCubic G → IsCubic G' → ∀ D D' : Finset (Fin n),
      D.card = D'.card → Ein G D = Ein G' D' → Eout G D = Eout G' D' →
      oddIn G D = oddIn G' D' → oddOut G D = oddOut G' D' → profile G D = profile G' D') ∧
    Matrix.det !![(1 : ℚ), 0, 0, 1; 0, 1, 1, 0; -1, 0, 0, 1; 0, -1, 1, 0] ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hθ : 2 * ((3 - k : ℕ) : ℝ) - 3 = -(2 * (k : ℝ) - 3) := by
      rw [Nat.cast_sub hk]
      ring
    simp only [hX, hY, hθ, mul_neg, Real.cos_neg, Real.sin_neg, and_self]
  · intro n G H hG hH η hc hs x y hsize he₁ he₂
    rw [Determination.x_extremal_formula_of_template G hG η γ 1 x
        (TemplateProof.template_X G hG η γ hc hs 1 x),
      Determination.x_extremal_formula_of_template H hH η γ 1 y
        (TemplateProof.template_X H hH η γ hc hs 1 y),
      hsize, he₁, he₂]
  · intro n G H hG hH η hc hs x y ho₁ ho₂
    rw [Determination.y_odd_formula_of_template G hG η γ x
        (TemplateProof.template_Y G hG η γ hc hs x),
      Determination.y_odd_formula_of_template H hH η γ y
        (TemplateProof.template_Y H hH η γ hc hs y),
      ho₁, ho₂]
  · intro n G H hG hH D E hsize he₁ he₂ ho₁ ho₂
    exact ComplementProof.profile_of_readings G H hG hH D E hsize he₁ he₂ ho₁ ho₂
  · let M : Matrix (Fin 4) (Fin 4) ℤ :=
      !![1, 0, 0, 1; 0, 1, 1, 0; -1, 0, 0, 1; 0, -1, 1, 0]
    let N : Matrix (Fin 4) (Fin 4) ℤ :=
      !![1, 0, -1, 0; 0, 1, 0, -1; 0, 1, 0, 1; 1, 0, 1, 0]
    have hMN : M * N = (2 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    have hd := congrArg Matrix.det hMN
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hd
    have hm : M.det ≠ 0 := by
      intro he
      rw [he, zero_mul] at hd
      norm_num at hd
    have hcast : (Int.castRingHom ℚ).mapMatrix M =
        !![(1 : ℚ), 0, 0, 1; 0, 1, 1, 0; -1, 0, 0, 1; 0, -1, 1, 0] := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    rw [← hcast, ← RingHom.map_det]
    change (↑M.det : ℚ) ≠ 0
    exact_mod_cast hm

end PhaseEncodedQGE
