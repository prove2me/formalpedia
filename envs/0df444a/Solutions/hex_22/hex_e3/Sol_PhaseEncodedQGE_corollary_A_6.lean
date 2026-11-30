-- Prove2me | solution 1 for PhaseEncodedQGE.corollary_A_6
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-29T09:12:53.292972+00:00
-- url     : https://prove2.me/submissions/b10a2fbb-728f-46cf-a415-14dd3a159cb8

import Mathlib
import Definitions.hex_8b.hex_6f.Def_PhaseEncodedQGE_Circuit
import Definitions.hex_e4.hex_21.Def_PhaseEncodedQGE_Profile

set_option autoImplicit false
open PhaseEncodedQGE Matrix

lemma edge_flip {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) (i : Fin n) :
    edgePhase G γ (PhaseEncodedQGE.flip x i) =
      edgePhase G γ x * Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)) := by
  classical
  have key : ∀ e : Fin n × Fin n, e.1 < e.2 →
      spin (PhaseEncodedQGE.flip x i) e.1 * spin (PhaseEncodedQGE.flip x i) e.2 =
        spin x e.1 * spin x e.2 - 2 * spin x i * (if e.1 = i then spin x e.2 else 0)
          - 2 * spin x i * (if e.2 = i then spin x e.1 else 0) := by
    rintro ⟨u, v⟩ huv
    simp only at huv ⊢
    have hne : u ≠ v := ne_of_lt huv
    by_cases hu : u = i
    · subst hu
      have hv : v ≠ u := fun h => hne h.symm
      simp only [spin, PhaseEncodedQGE.flip, Function.update_self, Function.update_of_ne hv,
        if_true, if_neg hv]
      cases x u <;> cases x v <;> simp
    · by_cases hv : v = i
      · subst hv
        simp only [spin, PhaseEncodedQGE.flip, Function.update_self, Function.update_of_ne hu,
          if_true, if_neg hu]
        cases x u <;> cases x v <;> simp
      · simp only [spin, PhaseEncodedQGE.flip, Function.update_of_ne hu, Function.update_of_ne hv,
          if_neg hu, if_neg hv]
        ring
  set F := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)
  have hsum : ∑ e ∈ F, ((if e.1 = i then spin x e.2 else 0) + (if e.2 = i then spin x e.1 else 0))
      = spinSum G x i := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [spinSum, nbrs]
    have h1 : ∀ u v : Fin n, (if u < v ∧ G.Adj u v then
        ((if u = i then spin x v else 0) + (if v = i then spin x u else 0)) else 0) =
        (if u = i then (if i < v ∧ G.Adj i v then spin x v else 0) else 0) +
        (if v = i then (if u < i ∧ G.Adj u i then spin x u else 0) else 0) := by
      intro u v
      by_cases hu : u = i <;> by_cases hv : v = i <;> subst_vars <;> simp_all
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_add_distrib]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : G.Adj i v
    · have : i ≠ v := G.ne_of_adj hv
      rcases lt_or_gt_of_ne this with h | h
      · simp [hv, h, not_lt.mpr h.le, hv.symm]
      · simp [hv, h, not_lt.mpr h.le, hv.symm]
    · have : ¬ G.Adj v i := fun h => hv h.symm
      simp [hv, this]
  unfold edgePhase
  rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [Finset.sum_congr rfl (fun e he => by
    rw [key e (Finset.mem_filter.mp he).2.1])]
  rw [← hsum]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  ring

lemma prep_flip {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G) (η : ℝ)
    (hc : Real.cos (η / 2) ≠ 0) (hs : Real.sin (η / 2) ≠ 0) (i : Fin n) (x : Outcome n) :
    degPrep G η (PhaseEncodedQGE.flip x i) = degPrep G η x *
      (-Complex.I * (spin x i : ℂ) * (Real.tan (η / 2) : ℂ) ^ (spin x i)) ∧ degPrep G η x ≠ 0 := by
  classical
  have : Nonempty (Fin n) := ⟨i⟩
  have hmax : maxDegree G = 3 := by
    unfold maxDegree
    have : degree G = fun _ => 3 := funext hG
    rw [this]; exact Finset.sup_const Finset.univ_nonempty 3
  set a : Bool → ℂ := fun b => if b then -Complex.I * (Real.sin (η / 2) : ℂ) else (Real.cos (η / 2) : ℂ)
    with ha
  have hrep : ∀ y : Outcome n, degPrep G η y = ∏ v, a (y v) := by
    intro y
    unfold degPrep
    refine Finset.prod_congr rfl (fun v _ => ?_)
    rw [hG v, hmax]
    have : η * ((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = η := by push_cast; field_simp
    rw [this]
    cases y v <;> simp [a, rot, pauli, QAlgorithms.pauliX]
  have hc' : (Real.cos (η / 2) : ℂ) ≠ 0 := by exact_mod_cast hc
  have hs' : (Real.sin (η / 2) : ℂ) ≠ 0 := by exact_mod_cast hs
  have hane : ∀ b, a b ≠ 0 := by
    intro b; cases b
    · simpa [a] using hc'
    · simp only [a, if_true]; exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hs'
  have hR : a (!x i) = a (x i) *
      (-Complex.I * (spin x i : ℂ) * (Real.tan (η / 2) : ℂ) ^ (spin x i)) := by
    rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
    simp only [a]
    generalize (Real.sin (η / 2) : ℂ) = S at hs' ⊢
    generalize (Real.cos (η / 2) : ℂ) = C at hc' ⊢
    cases hxi : x i
    · simp only [spin, hxi, Bool.not_false, if_true, Bool.false_eq_true, if_false]
      simp only [Int.cast_one, zpow_one]
      field_simp
    · simp only [spin, hxi, Bool.not_true, if_true, Bool.false_eq_true, if_false]
      simp only [Int.cast_neg, Int.cast_one, _root_.zpow_neg_one, inv_div]
      field_simp
      ring_nf
      simp [Complex.I_sq]
  refine ⟨?_, ?_⟩
  · rw [hrep, hrep, Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i (fun v => a (x v))]
    have hrest : ∏ v ∈ ({i}ᶜ : Finset (Fin n)), a (PhaseEncodedQGE.flip x i v) =
        ∏ v ∈ ({i}ᶜ : Finset (Fin n)), a (x v) := by
      refine Finset.prod_congr rfl (fun v hv => ?_)
      have : v ≠ i := by simpa using hv
      simp [PhaseEncodedQGE.flip, Function.update_of_ne this]
    rw [hrest]
    simp only [PhaseEncodedQGE.flip, Function.update_self]
    rw [hR]; ring
  · rw [hrep]; exact Finset.prod_ne_zero_iff.mpr (fun v _ => hane _)

lemma edge_ne {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) : edgePhase G γ x ≠ 0 := by
  unfold edgePhase
  exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Complex.exp_ne_zero _)

lemma siteX {n : ℕ} (ϕ : Outcome n → ℂ) (i : Fin n) (x : Outcome n) :
    (site (pauli .X) i *ᵥ ϕ) x = ϕ (PhaseEncodedQGE.flip x i) := by
  simp only [mulVec, dotProduct, site, Matrix.of_apply]
  rw [Finset.sum_eq_single (PhaseEncodedQGE.flip x i)]
  · have hagree : ∀ j, j ≠ i → x j = PhaseEncodedQGE.flip x i j := by
      intro j hj; simp [PhaseEncodedQGE.flip, Function.update_of_ne hj]
    rw [if_pos hagree]
    simp only [PhaseEncodedQGE.flip, Function.update_self, pauli, QAlgorithms.pauliX, Matrix.of_apply]
    cases x i <;> simp
  · intro y _ hy
    by_cases hag : ∀ j, j ≠ i → x j = y j
    · have hyi : y i = x i := by
        by_contra hne
        apply hy
        funext j
        by_cases hj : j = i
        · subst hj; simp only [PhaseEncodedQGE.flip, Function.update_self]
          cases hx : x j <;> cases hy' : y j <;> simp_all
        · simp [PhaseEncodedQGE.flip, Function.update_of_ne hj, hag j hj]
      simp [pauli, QAlgorithms.pauliX, hyi]
    · rw [if_neg hag]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma lemA2 (n : ℕ) (G : SimpleGraph (Fin n)) (hG : IsCubic G) (η γ : ℝ)
    (hc : Real.cos (η / 2) ≠ 0) (hs : Real.sin (η / 2) ≠ 0) (r : ℕ) (i : Fin n) (x : Outcome n) :
    (∀ b ∈ Finset.Icc 1 r,
      ((edgeMat G γ ^ (r - b) * site (pauli .X) i) *ᵥ (edgeMat G γ ^ b *ᵥ degPrep G η)) x /
          preMixer (degPrep G η) r G γ x =
        -Complex.I * (spin x i : ℂ) * (Real.tan (η / 2) : ℂ) ^ (spin x i) *
          Complex.exp (Complex.I * (b : ℂ) * γ * (spin x i : ℂ) * (spinSum G x i : ℂ))) ∧
    -Complex.I * (spin x i : ℂ) * (Real.tan (η / 2) : ℂ) ^ (spin x i) *
        Complex.exp (Complex.I * ((1 : ℕ) : ℂ) * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)) =
      preMixer (degPrep G η) 1 G γ (PhaseEncodedQGE.flip x i) / preMixer (degPrep G η) 1 G γ x := by
  obtain ⟨hp, hp0⟩ := prep_flip G hG η hc hs i x
  set R := -Complex.I * (spin x i : ℂ) * (Real.tan (η / 2) : ℂ) ^ (spin x i) with hRdef
  set Q := Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)) with hQ
  have hE0 := edge_ne G γ x
  refine ⟨?_, ?_⟩
  · intro b hb
    have hbr : b ≤ r := (Finset.mem_Icc.mp hb).2
    rw [← Matrix.mulVec_mulVec, edgeMat, Matrix.diagonal_pow, Matrix.diagonal_pow,
      Matrix.mulVec_diagonal, siteX, Matrix.mulVec_diagonal]
    simp only [Pi.pow_apply]
    unfold preMixer
    rw [edge_flip, hp, ← hQ]
    have hexp : Complex.exp (Complex.I * (b : ℂ) * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)) = Q ^ b := by
      rw [hQ, ← Complex.exp_nat_mul]; congr 1; ring
    rw [hexp]
    have h0 : edgePhase G γ x ^ r * degPrep G η x ≠ 0 := mul_ne_zero (pow_ne_zero _ hE0) hp0
    rw [show edgePhase G γ x ^ (r - b) * ((edgePhase G γ x * Q) ^ b * (degPrep G η x * R)) =
        (edgePhase G γ x ^ (r - b) * edgePhase G γ x ^ b * degPrep G η x) * (R * Q ^ b) by ring,
      pow_sub_mul_pow _ hbr, mul_div_cancel_left₀ _ h0]
  · unfold preMixer
    rw [edge_flip, hp, ← hQ, pow_one, pow_one]
    have h0 : edgePhase G γ x * degPrep G η x ≠ 0 := mul_ne_zero hE0 hp0
    rw [show edgePhase G γ x * Q * (degPrep G η x * R) = (edgePhase G γ x * degPrep G η x) * (R * Q) by ring,
      mul_div_cancel_left₀ _ h0, hQ, Nat.cast_one, mul_one]

lemma prodBoole {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (∏ i ∈ s, (if p i then (1 : ℂ) else 0)) = if ∀ i ∈ s, p i then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one (fun i hi => by simp [h i hi])
  · push Not at h
    obtain ⟨i, hi, hp⟩ := h
    exact Finset.prod_eq_zero hi (by simp [hp])

lemma rot_deriv (P : Axis) (a b : Bool) :
    HasDerivAt (fun β : ℝ => rot P β a b) (-(Complex.I / 2) * pauli P a b) 0 := by
  have hc : HasDerivAt (fun β : ℝ => ((Real.cos (β / 2) : ℝ) : ℂ)) (((-Real.sin (0 / 2) * (1 / 2) : ℝ)) : ℂ) 0 := by
    exact HasDerivAt.ofReal_comp (((hasDerivAt_id' (0:ℝ)).div_const 2).cos)
  have hs : HasDerivAt (fun β : ℝ => ((Real.sin (β / 2) : ℝ) : ℂ)) (((Real.cos (0 / 2) * (1 / 2) : ℝ)) : ℂ) 0 := by
    exact HasDerivAt.ofReal_comp (((hasDerivAt_id' (0:ℝ)).div_const 2).sin)
  have h := (hc.mul_const ((1 : Matrix Bool Bool ℂ) a b)).sub ((hs.const_mul Complex.I).mul_const (pauli P a b))
  show HasDerivAt (fun β : ℝ => ((Real.cos (β / 2) : ℂ) • (1 : Matrix Bool Bool ℂ) -
    (Complex.I * Real.sin (β / 2)) • pauli P) a b) _ 0
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine h.congr_deriv ?_
  simp only [zero_div, Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, Complex.ofReal_zero,
    one_mul, Complex.ofReal_div, Complex.ofReal_one, zero_sub]
  push_cast
  ring

lemma rot_zero (P : Axis) : rot P 0 = 1 := by simp [rot]

lemma mixer_zero {n : ℕ} (P : Axis) : (mixer P 0 : Matrix (Outcome n) (Outcome n) ℂ) = 1 := by
  ext x y
  simp only [mixer, Matrix.of_apply, rot_zero, Matrix.one_apply]
  rw [prodBoole]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h, if_neg]; intro h'; exact h (funext fun v => h' v (Finset.mem_univ _))

lemma mixer_deriv {n : ℕ} (P : Axis) (x y : Outcome n) :
    HasDerivAt (fun β : ℝ => mixer P β x y) (-(Complex.I / 2) * generator P x y) 0 := by
  classical
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ) (x := (0:ℝ))
    (f := fun v β => rot P β (x v) (y v)) (fun v _ => rot_deriv P (x v) (y v))
  show HasDerivAt (fun β : ℝ => ∏ v : Fin n, rot P β (x v) (y v)) _ 0
  refine h.congr_deriv ?_
  simp only [rot_zero, Matrix.one_apply, prodBoole, smul_eq_mul, generator, Matrix.sum_apply, site,
    Matrix.of_apply, Finset.mul_sum, Finset.mem_erase]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  have : (∀ i, i ≠ v ∧ i ∈ Finset.univ → x i = y i) ↔ (∀ j, j ≠ v → x j = y j) := by
    simp
  simp only [this]
  split_ifs <;> ring

lemma vec_ident {n : ℕ} (E K : Matrix (Outcome n) (Outcome n) ℂ) (prep : Outcome n → ℂ) (k : ℕ) :
    (K * E) *ᵥ (E ^ k *ᵥ prep) + E *ᵥ (∑ b ∈ Finset.Icc 1 k, (E ^ (k - b) * K * E ^ b) *ᵥ prep) =
      ∑ b ∈ Finset.Icc 1 (k + 1), (E ^ (k + 1 - b) * K * E ^ b) *ᵥ prep := by
  rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, Matrix.one_mul, Matrix.mulVec_sum,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, ← pow_succ', add_comm]
  congr 1
  refine Finset.sum_congr rfl (fun b hb => ?_)
  have hb' : b ≤ k := (Finset.mem_Icc.mp hb).2
  rw [Matrix.mulVec_mulVec, show k + 1 - b = (k - b) + 1 by omega, pow_succ', Matrix.mul_assoc E,
    Matrix.mul_assoc E]

lemma vec_deriv {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (G : SimpleGraph (Fin n)) (γ : ℝ) :
    ∀ k : ℕ, HasDerivAt (fun β : ℝ => ((mixer P β * edgeMat G γ) ^ k) *ᵥ prep)
      (∑ b ∈ Finset.Icc 1 k,
        ((edgeMat G γ ^ (k - b) * ((-(Complex.I / 2)) • generator P) * edgeMat G γ ^ b) *ᵥ prep)) 0 := by
  intro k
  induction k with
  | zero => simpa using hasDerivAt_const (0 : ℝ) prep
  | succ k ih =>
    have hfun : (fun β : ℝ => ((mixer P β * edgeMat G γ) ^ (k + 1)) *ᵥ prep) =
        fun β => (mixer P β * edgeMat G γ) *ᵥ (((mixer P β * edgeMat G γ) ^ k) *ᵥ prep) := by
      funext β; rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hfun, ← vec_ident]
    apply hasDerivAt_pi.2
    intro x
    have hent : ∀ (β : ℝ) (y : Outcome n),
        (mixer P β * edgeMat G γ : Matrix (Outcome n) (Outcome n) ℂ) x y = mixer P β x y * edgePhase G γ y := by
      intro β y; simp [edgeMat, Matrix.mul_diagonal]
    show HasDerivAt (fun β : ℝ => ∑ y, (mixer P β * edgeMat G γ : Matrix (Outcome n) (Outcome n) ℂ) x y *
      (((mixer P β * edgeMat G γ) ^ k) *ᵥ prep) y) _ 0
    simp only [hent]
    have hD := fun y => ((mixer_deriv P x y).mul_const (edgePhase G γ y)).mul (hasDerivAt_pi.1 ih y)
    refine (HasDerivAt.fun_sum (u := Finset.univ) (fun y _ => hD y)).congr_deriv ?_
    simp only [mixer_zero, Matrix.one_mul]
    generalize edgeMat G γ ^ k *ᵥ prep = W
    generalize (∑ b ∈ Finset.Icc 1 k,
        ((edgeMat G γ ^ (k - b) * ((-(Complex.I / 2)) • generator P) * edgeMat G γ ^ b) *ᵥ prep)) = D
    simp only [Pi.add_apply, mulVec, dotProduct, Matrix.mul_apply, edgeMat, Matrix.diagonal_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_zero,
      zero_mul, mul_one, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma lemA1 (n : ℕ) (G : SimpleGraph (Fin n)) (hG : IsCubic G) (prep : Outcome n → ℂ)
    (P : Axis) (r : ℕ) (hr : 1 ≤ r) (γ : ℝ) (x : Outcome n) :
    bornDeriv prep P r G γ x =
      (starRingEnd ℂ (preMixer prep r G γ x) *
        ∑ b ∈ Finset.Icc 1 r,
          ((edgeMat G γ ^ (r - b) * generator P * edgeMat G γ ^ b) *ᵥ prep) x).im := by
  have hV := hasDerivAt_pi.1 (vec_deriv prep P G γ r) x
  have hN := hV.norm_sq
  unfold bornDeriv born circuitState
  simp_rw [Complex.normSq_eq_norm_sq]
  rw [hN.deriv, Complex.inner]
  have h0 : (((mixer P 0 * edgeMat G γ) ^ r) *ᵥ prep) x = preMixer prep r G γ x := by
    rw [mixer_zero, Matrix.one_mul, edgeMat, Matrix.diagonal_pow, Matrix.mulVec_diagonal]
    rfl
  rw [h0]
  have h1 : (∑ b ∈ Finset.Icc 1 r,
        ((edgeMat G γ ^ (r - b) * ((-(Complex.I / 2)) • generator P) * edgeMat G γ ^ b) *ᵥ prep)) x =
      -(Complex.I / 2) * ∑ b ∈ Finset.Icc 1 r,
          ((edgeMat G γ ^ (r - b) * generator P * edgeMat G γ ^ b) *ᵥ prep) x := by
    rw [Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [h1]
  generalize preMixer prep r G γ x = w
  generalize (∑ b ∈ Finset.Icc 1 r, ((edgeMat G γ ^ (r - b) * generator P * edgeMat G γ ^ b) *ᵥ prep) x) = S
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.div_re, Complex.div_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  norm_num
  ring

lemma norm_edge {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) : ‖edgePhase G γ x‖ = 1 := by
  unfold edgePhase
  rw [norm_prod]
  refine Finset.prod_eq_one (fun e _ => ?_)
  rw [Complex.norm_exp]
  simp

lemma born_zero {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r : ℕ) (G : SimpleGraph (Fin n)) (γ : ℝ)
    (x : Outcome n) : born prep P r G γ 0 x = ‖prep x‖ ^ 2 := by
  unfold born circuitState
  rw [mixer_zero, Matrix.one_mul, edgeMat, Matrix.diagonal_pow, Matrix.mulVec_diagonal,
    Complex.normSq_eq_norm_sq, Pi.pow_apply, norm_mul, norm_pow, norm_edge, one_pow, one_mul]


lemma cneg (z w : ℝ) (h : z = -w) : Real.cos z = Real.cos w := by rw [h, Real.cos_neg]

lemma hX_even (r : ℕ) (γ : ℝ) (k : ℕ) (hk : k ≤ 3) : hX r γ (3 - k) = hX r γ k := by
  unfold hX
  refine Finset.sum_congr rfl (fun b _ => cneg _ _ ?_)
  rw [Nat.cast_sub hk]; push_cast; ring

lemma im_term (c θ : ℝ) : (-Complex.I * (c:ℂ) * Complex.exp (Complex.I * (θ:ℂ))).im = -c * Real.cos θ := by
  rw [show Complex.I * (θ:ℂ) = (θ:ℂ) * Complex.I by ring, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

lemma spinSum_eq {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G) (x : Outcome n) (i : Fin n) :
    (spinSum G x i : ℝ) = 2 * (kdef G (defects x) i : ℝ) - 3 := by
  classical
  have hs : ∀ v, (spin x v : ℝ) = 2 * (if x v = false then 1 else 0) - 1 := by
    intro v; unfold spin; cases x v <;> norm_num
  unfold spinSum
  push_cast
  rw [Finset.sum_congr rfl (fun v _ => hs v), Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h1 : (nbrs G i).filter (fun v => x v = false) = nbrs G i ∩ defects x := by
    ext v; simp [defects]
  have h3 : (nbrs G i).card = 3 := hG i
  unfold kdef
  rw [h1, h3]; push_cast; ring

lemma kdef_le {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G) (D : Finset (Fin n)) (i : Fin n) :
    kdef G D i ≤ 3 := by
  unfold kdef; rw [← hG i]; exact Finset.card_le_card Finset.inter_subset_left

lemma hX_decomp (r : ℕ) (γ : ℝ) (k : ℕ) (hk : k ≤ 3) :
    hX r γ k = hX r γ 1 + (hX r γ 0 - hX r γ 1) * ((if k = 0 then 1 else 0) + (if k = 3 then 1 else 0)) := by
  interval_cases k
  · simp
  · simp
  · have := hX_even r γ 1 (by norm_num); norm_num at this; rw [← this]; simp
  · have := hX_even r γ 0 (by norm_num); norm_num at this; rw [this]; simp

lemma fo_formula (n : ℕ) (G : SimpleGraph (Fin n)) (hG : IsCubic G) (η γ : ℝ)
    (hc : Real.cos (η / 2) ≠ 0) (hs : Real.sin (η / 2) ≠ 0) (r : ℕ) (hr : 1 ≤ r) (x : Outcome n) :
    firstOrder (degPrep G η) .X r G γ x =
      -∑ i : Fin n, (spin x i : ℝ) * Real.tan (η / 2) ^ (spin x i) * hX r γ (kdef G (defects x) i) := by
  have hp0 : degPrep G η x ≠ 0 := by
    rcases isEmpty_or_nonempty (Fin n) with h | ⟨⟨i⟩⟩
    · simp [degPrep, Finset.univ_eq_empty]
    · exact (prep_flip G hG η hc hs i x).2
  have hϕ : preMixer (degPrep G η) r G γ x ≠ 0 := mul_ne_zero (pow_ne_zero _ (edge_ne G γ x)) hp0
  set ϕ := preMixer (degPrep G η) r G γ x with hϕdef
  set w : ℕ → Fin n → ℂ := fun b i => -Complex.I * (spin x i : ℂ) * (Real.tan (η / 2) : ℂ) ^ (spin x i) *
          Complex.exp (Complex.I * (b : ℂ) * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)) with hw
  have hterm : ∀ b ∈ Finset.Icc 1 r,
      ((edgeMat G γ ^ (r - b) * generator .X * edgeMat G γ ^ b) *ᵥ degPrep G η) x = ϕ * ∑ i, w b i := by
    intro b hb
    have key := fun i => (lemA2 n G hG η γ hc hs r i x).1 b hb
    rw [generator, Matrix.mul_sum, Finset.sum_mul, Matrix.sum_mulVec, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Matrix.mulVec_mulVec]
    have k2 := key i
    rw [← hϕdef, div_eq_iff hϕ] at k2
    rw [k2, hw]; ring
  have hnorm : ‖ϕ‖ = ‖degPrep G η x‖ := by
    rw [hϕdef, preMixer, norm_mul, norm_pow, norm_edge, one_pow, one_mul]
  have hn0 : ‖degPrep G η x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hp0)
  unfold firstOrder
  rw [lemA1 n G hG _ .X r hr γ x, born_zero, Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc,
    Complex.conj_mul', hnorm, ← Complex.ofReal_pow, Complex.im_ofReal_mul, mul_div_cancel_left₀ _ hn0]
  have hwi : ∀ b i, (w b i).im = -((spin x i : ℝ) * Real.tan (η / 2) ^ (spin x i)) *
      Real.cos ((b : ℝ) * γ * (2 * (kdef G (defects x) i : ℝ) - 3)) := by
    intro b i
    have e : w b i = -Complex.I * (((spin x i : ℝ) * Real.tan (η / 2) ^ (spin x i) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((b : ℝ) * γ * (spin x i : ℝ) * (spinSum G x i : ℝ) : ℝ) : ℂ)) := by
      rw [hw]; push_cast; ring
    rw [e, im_term, spinSum_eq G hG x i]
    congr 1
    unfold spin
    split_ifs
    · push_cast; exact cneg _ _ (by ring)
    · push_cast; ring_nf
  rw [Complex.im_sum]
  simp only [Complex.im_sum, hwi]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hX, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  ring

lemma sum_in {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G) (r : ℕ) (γ : ℝ) (D : Finset (Fin n)) :
    ∑ i ∈ D, hX r γ (kdef G D i) = (hX r γ 0 - hX r γ 1) * (Ein G D : ℝ) + (D.card : ℝ) * hX r γ 1 := by
  classical
  rw [Finset.sum_congr rfl (fun i _ => hX_decomp r γ _ (kdef_le G hG D i)), Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole,
    Finset.sum_boole]
  unfold Ein qin
  push_cast
  ring_nf

lemma sum_out {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G) (r : ℕ) (γ : ℝ) (D : Finset (Fin n)) :
    ∑ i ∈ Finset.univ \ D, hX r γ (kdef G D i) =
      (hX r γ 0 - hX r γ 1) * (Eout G D : ℝ) + ((Finset.univ \ D).card : ℝ) * hX r γ 1 := by
  classical
  rw [Finset.sum_congr rfl (fun i _ => hX_decomp r γ _ (kdef_le G hG D i)), Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole,
    Finset.sum_boole]
  unfold Eout qout
  push_cast
  ring_nf

theorem solution (r : ℕ) (hr : 1 ≤ r) (γ : ℝ) :
    (∀ k : ℕ, k ≤ 3 → hX r γ (3 - k) = hX r γ k) ∧
    hX r γ 0 = hX r γ 3 ∧ hX r γ 1 = hX r γ 2 ∧
    hX r γ 0 = ∑ b ∈ Finset.Icc 1 r, Real.cos (3 * (b : ℝ) * γ) ∧
    hX r γ 1 = ∑ b ∈ Finset.Icc 1 r, Real.cos ((b : ℝ) * γ) ∧
    (∀ (n m : ℕ) (G : SimpleGraph (Fin n)), IsCubic G → ∀ (η : ℝ), Real.cos (η / 2) ≠ 0 →
      Real.sin (η / 2) ≠ 0 → ∀ x : Outcome n, (defects x).card = m →
        firstOrder (degPrep G η) .X r G γ x =
          ((hX r γ 0 - hX r γ 1) * (Eout G (defects x) : ℝ) + ((n : ℝ) - m) * hX r γ 1) /
              Real.tan (η / 2) -
            Real.tan (η / 2) * ((hX r γ 0 - hX r γ 1) * (Ein G (defects x) : ℝ) + m * hX r γ 1)) := by
  refine ⟨hX_even r γ, by simpa using (hX_even r γ 3 le_rfl), by simpa using (hX_even r γ 2 (by norm_num)), ?_, ?_, ?_⟩
  · unfold hX; refine Finset.sum_congr rfl (fun b _ => cneg _ _ ?_); push_cast; ring
  · unfold hX; refine Finset.sum_congr rfl (fun b _ => cneg _ _ ?_); push_cast; ring
  · intro n m G hG η hc hs x hm
    classical
    rw [fo_formula n G hG η γ hc hs r hr x]
    rw [← Finset.sum_sdiff (Finset.subset_univ (defects x))]
    have hin : ∀ i ∈ defects x, (spin x i : ℝ) * Real.tan (η / 2) ^ (spin x i) * hX r γ (kdef G (defects x) i)
        = Real.tan (η / 2) * hX r γ (kdef G (defects x) i) := by
      intro i hi
      have : x i = false := by simpa [defects] using hi
      simp [spin, this]
    have hout : ∀ i ∈ Finset.univ \ defects x, (spin x i : ℝ) * Real.tan (η / 2) ^ (spin x i) *
        hX r γ (kdef G (defects x) i) = -((Real.tan (η / 2))⁻¹ * hX r γ (kdef G (defects x) i)) := by
      intro i hi
      have : x i = true := by simpa [defects] using hi
      simp [spin, this]
    rw [Finset.sum_congr rfl hin, Finset.sum_congr rfl hout, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_in G hG, sum_out G hG, Finset.card_univ_sdiff, Fintype.card_fin, hm,
      Nat.cast_sub (by rw [← hm]; exact (Finset.card_le_univ _).trans (by simp))]
    rw [div_eq_mul_inv]
    ring
