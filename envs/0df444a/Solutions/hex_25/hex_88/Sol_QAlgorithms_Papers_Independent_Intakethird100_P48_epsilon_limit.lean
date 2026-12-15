-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P48.epsilon_limit
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:21:51.86972+00:00
-- url     : https://prove2.me/submissions/be0c8d2a-d26d-4909-affb-4b0a85182bf5

import Definitions.hex_45.hex_5e.Def_QAlgorithms_Papers_Independent_Intakethird100_P48

noncomputable section
open scoped BigOperators TensorProduct
open QAlgorithms
open QAlgorithms.Papers.Independent.Intakethird100.P48

def sg (b : Bool) : ℝ := if b then -1 else 1

lemma sg_add (a b : Bool) : sg (a + b) = sg a * sg b := by
  cases a <;> cases b <;> simp [sg] <;> decide

lemma sg_sum (n : ℕ) (u : Fin n → Bool) : sg (∑ k, u k) = ∏ k, sg (u k) := by
  induction n with
  | zero => simp [sg]
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ, sg_add, ih]

lemma sg_dot (n : ℕ) (u : Qubits n) : sg (dotBits u (fun _ => true)) = ∏ k, sg (u k) := by
  simp [dotBits, sg_sum]

lemma sum_prod_pow (n : ℕ) (F : Bool → Bool → ℝ) :
    ∑ u : Fin n → Bool, ∑ v : Fin n → Bool, ∏ i, F (u i) (v i) = (∑ b, ∑ c, F b c) ^ n := by
  have h : ∏ _i : Fin n, ∑ p : Bool × Bool, F p.1 p.2 =
      ∑ w : Fin n → Bool × Bool, ∏ i, F (w i).1 (w i).2 := by
    rw [Finset.prod_univ_sum]; simp [Fintype.piFinset_univ]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.sum_prod_type] at h
  simp only at h
  rw [h]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm _ _ (fun _ => rfl)

lemma indic (a b p q : Bool) (w : ℝ) :
    (if p = a ∧ q = b then w else 0) = (1 + sg a * sg p) / 2 * ((1 + sg b * sg q) / 2) * w := by
  cases a <;> cases b <;> cases p <;> cases q <;> simp [sg]

def Lf (n : ℕ) (Q : Bool → Bool → ℝ) (φ ψ : Bool → ℝ) (u v : Fin n → Bool) : ℝ :=
  (∏ i, φ (u i)) * (∏ i, ψ (v i)) * ∏ i, Q (u i) (v i)

lemma T_eq (n : ℕ) (Q : Bool → Bool → ℝ) (φ ψ : Bool → ℝ) :
    ∑ u : Fin n → Bool, ∑ v : Fin n → Bool, Lf n Q φ ψ u v =
    (∑ b, ∑ c, φ b * ψ c * Q b c) ^ n := by
  rw [← sum_prod_pow]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  unfold Lf
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

lemma law_formula (n : ℕ) (P : Behavior) (x y : Bool)
    (h1 : ∑ a : Bool, ∑ b : Bool, P x y a b = 1) (a b : Bool) :
    parallelOutputLaw (parityProtocol n) P x y a b =
      (1 + sg a * (∑ s : Bool, ∑ t : Bool, sg s * P x y s t) ^ n
        + sg b * (∑ s : Bool, ∑ t : Bool, sg t * P x y s t) ^ n
        + sg a * sg b * (∑ s : Bool, ∑ t : Bool, sg s * sg t * P x y s t) ^ n) / 4 := by
  unfold parallelOutputLaw
  have key : ∀ u v : Qubits n,
      (if (parityProtocol n).aliceOutput x u = a ∧ (parityProtocol n).bobOutput y v = b then
        ∏ i : Fin n, P ((parityProtocol n).aliceInput x i) ((parityProtocol n).bobInput y i) (u i) (v i) else 0) =
      (1/4) * (Lf n (P x y) (fun _ => 1) (fun _ => 1) u v
        + sg a * Lf n (P x y) sg (fun _ => 1) u v
        + sg b * Lf n (P x y) (fun _ => 1) sg u v
        + sg a * sg b * Lf n (P x y) sg sg u v) := by
    intro u v
    have e1 : (parityProtocol n).aliceOutput x u = dotBits u (fun _ => true) := rfl
    have e2 : (parityProtocol n).bobOutput y v = dotBits v (fun _ => true) := rfl
    have e3 : ∏ i : Fin n, P ((parityProtocol n).aliceInput x i) ((parityProtocol n).bobInput y i) (u i) (v i)
        = ∏ i, P x y (u i) (v i) := rfl
    rw [e1, e2, e3, indic, sg_dot, sg_dot]
    unfold Lf
    simp only [Finset.prod_const_one]
    ring
  refine (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => key u v).trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [T_eq n (P x y) (fun _ => 1) (fun _ => 1), T_eq n (P x y) sg (fun _ => 1),
    T_eq n (P x y) (fun _ => 1) sg, T_eq n (P x y) sg sg]
  simp only [mul_one, one_mul, h1]
  have e : ∑ s : Bool, sg s * ∑ t : Bool, P x y s t = ∑ s : Bool, ∑ t : Bool, sg s * P x y s t := by
    simp only [Finset.mul_sum]
  rw [e]
  ring

lemma corr_eq (P : Behavior) (x y : Bool) :
    binaryCorrelator P x y = ∑ s : Bool, ∑ t : Bool, sg s * sg t * P x y s t := by
  simp [Fintype.sum_bool, sg, binaryCorrelator]; ring

lemma out_nonneg (n : ℕ) (P : Behavior) (hP : ∀ x y a b, 0 ≤ P x y a b) (x y a b : Bool) :
    0 ≤ parallelOutputLaw (parityProtocol n) P x y a b := by
  unfold parallelOutputLaw
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun i _ => hP _ _ _ _
  · exact le_refl _

lemma alpha_eq (P : Behavior) (h2 : ∀ x y z a, ∑ b : Bool, P x y a b = ∑ b : Bool, P x z a b)
    (x y z : Bool) :
    ∑ s : Bool, ∑ t : Bool, sg s * P x y s t = ∑ s : Bool, ∑ t : Bool, sg s * P x z s t := by
  have a1 := h2 x y z true
  have a2 := h2 x y z false
  simp only [Fintype.sum_bool, sg] at a1 a2 ⊢
  simp
  linarith

lemma beta_eq (P : Behavior) (h3 : ∀ x z y b, ∑ a : Bool, P x y a b = ∑ a : Bool, P z y a b)
    (x z y : Bool) :
    ∑ s : Bool, ∑ t : Bool, sg t * P x y s t = ∑ s : Bool, ∑ t : Bool, sg t * P z y s t := by
  have a1 := h3 x z y true
  have a2 := h3 x z y false
  simp only [Fintype.sum_bool, sg] at a1 a2 ⊢
  simp
  linarith

lemma out_NS (n : ℕ) (P : Behavior) (hP : IsBinaryNS P) :
    IsBinaryNS (parallelOutputLaw (parityProtocol n) P) := by
  obtain ⟨h0, h1, h2, h3⟩ := hP
  have h1' : ∀ x y, ∑ a : Bool, ∑ b : Bool, P x y a b = 1 := h1
  refine ⟨out_nonneg n P h0, ?_, ?_, ?_⟩
  · intro x y
    simp only [Fintype.sum_bool, law_formula n P x y (h1' x y)]
    simp [sg]; ring
  · intro x y z a
    rw [Fintype.sum_bool, Fintype.sum_bool, law_formula n P x y (h1' x y),
      law_formula n P x y (h1' x y), law_formula n P x z (h1' x z), law_formula n P x z (h1' x z),
      alpha_eq P h2 x y z]
    simp [sg]; ring
  · intro x z y b
    rw [Fintype.sum_bool, Fintype.sum_bool, law_formula n P x y (h1' x y),
      law_formula n P x y (h1' x y), law_formula n P z y (h1' z y), law_formula n P z y (h1' z y),
      beta_eq P h3 x z y]
    cases b <;> simp [sg] <;> ring

lemma out_corr (n : ℕ) (P : Behavior) (hP : IsBinaryNS P) (x y : Bool) :
    binaryCorrelator (parallelOutputLaw (parityProtocol n) P) x y = (binaryCorrelator P x y) ^ n := by
  have h1' : ∀ x y, ∑ a : Bool, ∑ b : Bool, P x y a b = 1 := hP.2.1
  rw [corr_eq, corr_eq]
  simp only [Fintype.sum_bool, law_formula n P x y (h1' x y)]
  simp [sg]; ring

lemma nl_congr (P Q : Behavior) (h : ∀ x y, binaryCorrelator P x y = binaryCorrelator Q x y) :
    nonlocality P = nonlocality Q := by
  unfold nonlocality chshAt
  simp only [h]
lemma box_corr (e d : ℝ) (x y : Bool) :
    binaryCorrelator (parameterBox e d) x y = 1 - 2 * (if x && y then e else d) := by
  cases x <;> cases y <;> simp [binaryCorrelator, parameterBox] <;> ring

lemma box_NS (e d : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    IsBinaryNS (parameterBox e d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y a b
    cases x <;> cases y <;> cases a <;> cases b <;> simp [parameterBox] <;> linarith
  · intro x y
    cases x <;> cases y <;> simp [parameterBox, Fintype.sum_bool] <;> ring
  · intro x y z a
    cases x <;> cases y <;> cases z <;> cases a <;> simp [parameterBox, Fintype.sum_bool] <;> ring
  · intro x z y b
    cases x <;> cases z <;> cases y <;> cases b <;> simp [parameterBox, Fintype.sum_bool] <;> ring

lemma nl_of (P : Behavior) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h00 : binaryCorrelator P false false = 1) (h01 : binaryCorrelator P false true = 1)
    (h10 : binaryCorrelator P true false = 1) (h11 : binaryCorrelator P true true = q) :
    nonlocality P = 3 - q := by
  simp only [nonlocality, chshAt, Bool.not_true, Bool.not_false, h00, h01, h10, h11]
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith)]
  simp only [max_def]
  split_ifs <;> linarith

lemma eps_NS (e : ℝ) (he0 : 0 < e) (he1 : e < 1 / 2) : IsBinaryNS (epsilonBox e) :=
  box_NS e 0 he0.le (by linarith) le_rfl zero_le_one

lemma eps_nl (e : ℝ) (he0 : 0 < e) (he1 : e < 1 / 2) : nonlocality (epsilonBox e) = 3 - (1 - 2 * e) := by
  refine nl_of _ _ (by linarith) (by linarith) ?_ ?_ ?_ ?_ <;>
    simp [epsilonBox, box_corr]

lemma eps_out_nl (e : ℝ) (he0 : 0 < e) (he1 : e < 1 / 2) (n : ℕ) :
    nonlocality (parallelOutputLaw (parityProtocol n) (epsilonBox e)) = 3 - (1 - 2 * e) ^ n := by
  have hq0 : 0 ≤ 1 - 2 * e := by linarith
  have hq1 : 1 - 2 * e ≤ 1 := by linarith
  refine nl_of _ _ (pow_nonneg hq0 n) (pow_le_one₀ hq0 hq1) ?_ ?_ ?_ ?_ <;>
    (rw [out_corr n _ (eps_NS e he0 he1)]; simp [epsilonBox, box_corr])

lemma eps_distills (e : ℝ) (he0 : 0 < e) (he1 : e < 1 / 2) (n : ℕ) (hn : 1 < n) :
    StrictlyDistills (parityProtocol n) (epsilonBox e) := by
  refine ⟨eps_NS e he0 he1, out_NS n _ (eps_NS e he0 he1), ?_, ?_⟩
  · rw [eps_nl e he0 he1]; linarith
  · rw [eps_nl e he0 he1, eps_out_nl e he0 he1]
    have := pow_lt_self_of_lt_one₀ (a := 1 - 2 * e) (by linarith) (by linarith) hn
    linarith

section Q
variable {A B : HilbertSystem}

lemma inner_mapL_symm (M : A.carrier →L[ℂ] A.carrier) (N : B.carrier →L[ℂ] B.carrier)
    (hM : ∀ x y, inner ℂ (M x) y = inner ℂ x (M y)) (hN : ∀ x y, inner ℂ (N x) y = inner ℂ x (N y))
    (s t : TensorProduct ℂ A.carrier B.carrier) :
    inner ℂ (TensorProduct.mapL M N s) t = inner ℂ s (TensorProduct.mapL M N t) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x' y' => simp [hM, hN]
    | add a b ha hb => rw [inner_add_right, map_add, inner_add_right, ha, hb]
  | add a b ha hb => rw [map_add, inner_add_left, inner_add_left, ha, hb]

lemma completion_inner_symm
    (F G : TensorProduct ℂ A.carrier B.carrier →L[ℂ] TensorProduct ℂ A.carrier B.carrier)
    (h : ∀ s t, inner ℂ (F s) t = inner ℂ s (G t)) (φ χ : JointSpace A B) :
    inner ℂ (F.completion φ) χ = inner ℂ φ (G.completion χ) := by
  induction φ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih s =>
    induction χ using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih t =>
      rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
        UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe]
      exact h s t

lemma completion_norm_le
    (F : TensorProduct ℂ A.carrier B.carrier →L[ℂ] TensorProduct ℂ A.carrier B.carrier)
    (φ : JointSpace A B) : ‖F.completion φ‖ ≤ ‖F‖ * ‖φ‖ := by
  induction φ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih s =>
    rw [ContinuousLinearMap.completion_apply_coe, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe]
    exact F.le_opNorm s

lemma completion_comp
    (F G : TensorProduct ℂ A.carrier B.carrier →L[ℂ] TensorProduct ℂ A.carrier B.carrier)
    (φ : JointSpace A B) : (F.comp G).completion φ = F.completion (G.completion φ) := by
  induction φ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih s => simp [ContinuousLinearMap.completion_apply_coe]

lemma completion_add
    (F G : TensorProduct ℂ A.carrier B.carrier →L[ℂ] TensorProduct ℂ A.carrier B.carrier)
    (φ : JointSpace A B) : (F + G).completion φ = F.completion φ + G.completion φ := by
  induction φ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih s => simp [ContinuousLinearMap.completion_apply_coe, UniformSpace.Completion.coe_add]

end Q

lemma povm_norm_le {X : HilbertSystem} (M : Bool → X.carrier →L[ℂ] X.carrier)
    (hM : IsBinaryPOVM (A := X) M) : ‖M false - M true‖ ≤ 1 := by
  obtain ⟨hpos, hsum⟩ := hM
  have h0 : 0 ≤ M false := (ContinuousLinearMap.nonneg_iff_isPositive _).mpr (hpos false)
  have h1 : 0 ≤ M true := (ContinuousLinearMap.nonneg_iff_isPositive _).mpr (hpos true)
  have hs : M true = 1 - M false := by
    have := hsum
    rw [Fintype.sum_bool] at this
    rw [← this]; abel
  have hc : Commute (M false) (M true) := by
    rw [hs]; exact (Commute.one_right _).sub_right (Commute.refl _)
  have hprod : 0 ≤ M false * M true := Commute.mul_nonneg h0 h1 hc
  set a := M false - M true with ha
  have hsa : IsSelfAdjoint a := by
    have e0 := (hpos false).isSelfAdjoint
    have e1 := (hpos true).isSelfAdjoint
    exact e0.sub e1
  have haa : a * a = 1 - ((M false * M true) + (M false * M true) + (M false * M true) + (M false * M true)) := by
    rw [ha, hs]
    noncomm_ring
  have hle : a * a ≤ 1 := by
    rw [haa]
    have : (0 : X.carrier →L[ℂ] X.carrier) ≤ (M false * M true) + (M false * M true) + (M false * M true) + (M false * M true) :=
      add_nonneg (add_nonneg (add_nonneg hprod hprod) hprod) hprod
    exact sub_le_self _ this
  have hnn : 0 ≤ a * a := by
    have := star_mul_self_nonneg a
    rwa [hsa.star_eq] at this
  have h2 : ‖a * a‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg (a * a) hnn).mpr hle
  rw [hsa.norm_mul_self] at h2
  nlinarith [norm_nonneg a]
section Q2
variable {A B : HilbertSystem}

lemma completion_sub
    (F G : TensorProduct ℂ A.carrier B.carrier →L[ℂ] TensorProduct ℂ A.carrier B.carrier)
    (φ : JointSpace A B) : (F - G).completion φ = F.completion φ - G.completion φ := by
  induction φ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih s => simp [ContinuousLinearMap.completion_apply_coe, UniformSpace.Completion.coe_sub]

lemma mapL_sub_left' (f₁ f₂ : A.carrier →L[ℂ] A.carrier) (g : B.carrier →L[ℂ] B.carrier) :
    TensorProduct.mapL (f₁ - f₂) g = TensorProduct.mapL f₁ g - TensorProduct.mapL f₂ g := by
  ext s
  simp only [sub_apply, TensorProduct.mapL_apply]
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [TensorProduct.sub_tmul]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; abel

lemma mapL_sub_right' (f : A.carrier →L[ℂ] A.carrier) (g₁ g₂ : B.carrier →L[ℂ] B.carrier) :
    TensorProduct.mapL f (g₁ - g₂) = TensorProduct.mapL f g₁ - TensorProduct.mapL f g₂ := by
  ext s
  simp only [sub_apply, TensorProduct.mapL_apply]
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [TensorProduct.tmul_sub]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; abel

lemma mapL_split (f : A.carrier →L[ℂ] A.carrier) (g : B.carrier →L[ℂ] B.carrier) :
    TensorProduct.mapL f g = (TensorProduct.mapL f (1 : B.carrier →L[ℂ] B.carrier)).comp
      (TensorProduct.mapL (1 : A.carrier →L[ℂ] A.carrier) g) := by
  ext s
  simp only [ContinuousLinearMap.comp_apply, TensorProduct.mapL_apply]
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
end Q2

section Q4
variable {X : HilbertSystem}

lemma povm_sym (M : Bool → X.carrier →L[ℂ] X.carrier) (hM : IsBinaryPOVM (A := X) M) (x y : X.carrier) :
    inner ℂ ((M false - M true) x) y = inner ℂ x ((M false - M true) y) := by
  have h0 : inner ℂ (M false x) y = inner ℂ x (M false y) := (hM.1 false).isSymmetric x y
  have h1 : inner ℂ (M true x) y = inner ℂ x (M true y) := (hM.1 true).isSymmetric x y
  simp only [sub_apply, inner_sub_left, inner_sub_right]
  rw [h0, h1]

end Q4

lemma not_quantum_eps (e : ℝ) (he0 : 0 < e) (he1 : e < 1 / 2) : ¬ IsQuantum (epsilonBox e) := by
  rintro ⟨A, B, ψ, M, N, hψ, hM, hN, hP⟩
  set Ax : Bool → A.carrier →L[ℂ] A.carrier := fun x => M x false - M x true with hAx
  set By : Bool → B.carrier →L[ℂ] B.carrier := fun y => N y false - N y true with hBy
  set U : Bool → (TensorProduct ℂ A.carrier B.carrier →L[ℂ] TensorProduct ℂ A.carrier B.carrier) :=
    fun x => TensorProduct.mapL (Ax x) (1 : B.carrier →L[ℂ] B.carrier) with hU
  set V : Bool → (TensorProduct ℂ A.carrier B.carrier →L[ℂ] TensorProduct ℂ A.carrier B.carrier) :=
    fun y => TensorProduct.mapL (1 : A.carrier →L[ℂ] A.carrier) (By y) with hV
  set u : Bool → JointSpace A B := fun x => (U x).completion ψ with hu
  set v : Bool → JointSpace A B := fun y => (V y).completion ψ with hv
  have hcorr : ∀ x y, binaryCorrelator (epsilonBox e) x y = (inner ℂ (u x) (v y)).re := by
    intro x y
    have h1 : inner ℂ (u x) (v y) = inner ℂ ψ (((U x).comp (V y)).completion ψ) := by
      rw [completion_comp]
      exact completion_inner_symm (U x) (U x)
        (fun s t => inner_mapL_symm _ _ (povm_sym (M x) (hM x)) (fun _ _ => rfl) s t) ψ _
    have h2 : (U x).comp (V y) = TensorProduct.mapL (Ax x) (By y) := (mapL_split _ _).symm
    have h3 : TensorProduct.mapL (Ax x) (By y) =
        TensorProduct.mapL (M x false) (N y false) - TensorProduct.mapL (M x false) (N y true)
        - TensorProduct.mapL (M x true) (N y false) + TensorProduct.mapL (M x true) (N y true) := by
      simp only [hAx, hBy, mapL_sub_left', mapL_sub_right']
      abel
    rw [h1, h2, h3, completion_add, completion_sub, completion_sub]
    simp only [inner_add_right, inner_sub_right, Complex.add_re, Complex.sub_re]
    have hp : ∀ a b, (inner ℂ ψ ((TensorProduct.mapL (M x a) (N y b)).completion ψ)).re =
        epsilonBox e x y a b := fun a b => (hP x y a b).symm
    rw [hp, hp, hp, hp]
    simp only [binaryCorrelator]
    ring
  have hnU : ∀ x, ‖u x‖ ≤ 1 := by
    intro x
    have h1 := completion_norm_le (U x) ψ
    have h2 : ‖U x‖ ≤ ‖Ax x‖ * ‖(1 : B.carrier →L[ℂ] B.carrier)‖ := TensorProduct.norm_mapL_le _ _
    have h3 : ‖Ax x‖ ≤ 1 := povm_norm_le (M x) (hM x)
    have h4 : ‖(1 : B.carrier →L[ℂ] B.carrier)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h5 : ‖U x‖ ≤ 1 := by nlinarith [norm_nonneg (Ax x), norm_nonneg (1 : B.carrier →L[ℂ] B.carrier)]
    calc ‖u x‖ ≤ ‖U x‖ * ‖ψ‖ := h1
      _ ≤ 1 := by rw [hψ]; linarith
  have hnV : ∀ y, ‖v y‖ ≤ 1 := by
    intro y
    have h1 := completion_norm_le (V y) ψ
    have h2 : ‖V y‖ ≤ ‖(1 : A.carrier →L[ℂ] A.carrier)‖ * ‖By y‖ := TensorProduct.norm_mapL_le _ _
    have h3 : ‖By y‖ ≤ 1 := povm_norm_le (N y) (hN y)
    have h4 : ‖(1 : A.carrier →L[ℂ] A.carrier)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h5 : ‖V y‖ ≤ 1 := by nlinarith [norm_nonneg (By y), norm_nonneg (1 : A.carrier →L[ℂ] A.carrier)]
    calc ‖v y‖ ≤ ‖V y‖ * ‖ψ‖ := h1
      _ ≤ 1 := by rw [hψ]; linarith
  have eqof : ∀ a b : JointSpace A B, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → (inner ℂ a b).re = 1 → a = b := by
    intro a b ha hb hab
    have h := norm_sub_sq (𝕜 := ℂ) a b
    have h2 : ‖a - b‖ ^ 2 ≤ 0 := by
      rw [h]; simp only [RCLike.re_to_complex] at *
      nlinarith [norm_nonneg a, norm_nonneg b]
    have : ‖a - b‖ = 0 := by nlinarith [norm_nonneg (a - b)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  have c00 : (inner ℂ (u false) (v false)).re = 1 := by
    rw [← hcorr, epsilonBox, box_corr]; simp
  have c01 : (inner ℂ (u false) (v true)).re = 1 := by
    rw [← hcorr, epsilonBox, box_corr]; simp
  have c10 : (inner ℂ (u true) (v false)).re = 1 := by
    rw [← hcorr, epsilonBox, box_corr]; simp
  have e00 := eqof _ _ (hnU false) (hnV false) c00
  have e01 := eqof _ _ (hnU false) (hnV true) c01
  have e10 := eqof _ _ (hnU true) (hnV false) c10
  have c11 : (inner ℂ (u true) (v true)).re = 1 - 2 * e := by
    rw [← hcorr]
    simp [epsilonBox, box_corr]
  have e11 : u true = v true := by rw [e10, ← e00, e01]
  have e22 : u true = u false := by rw [e10, ← e00]
  have hv : v true = u false := by rw [← e11, e22]
  rw [e22, hv] at c11
  rw [← e00] at c00
  linarith

theorem solution (epsilon : ℝ)
    (hepsilon : 0 < epsilon) (hepsilonHalf : epsilon < 1 / 2) :
    (∀ n : ℕ, 0 < n →
      nonlocality (parallelOutputLaw (parityProtocol n) (epsilonBox epsilon)) =
        3 - (1 - 2 * epsilon) ^ n) ∧
    Filter.Tendsto
      (fun n : ℕ => nonlocality (parallelOutputLaw (parityProtocol n) (epsilonBox epsilon)))
      Filter.atTop (nhds 3) ∧
    ¬ IsQuantum (epsilonBox epsilon) ∧
    (epsilon ≤ Real.sqrt 2 - 1 →
      nonlocality (epsilonBox epsilon) ≤ 2 * Real.sqrt 2 ∧
      ∃ n : ℕ, 1 < n ∧
        2 * Real.sqrt 2 < nonlocality (parallelOutputLaw (parityProtocol n) (epsilonBox epsilon))) := by
  have hq0 : 0 ≤ 1 - 2 * epsilon := by linarith
  have hq1 : 1 - 2 * epsilon < 1 := by linarith
  have htend : Filter.Tendsto (fun n : ℕ => (1 - 2 * epsilon) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  refine ⟨fun n _ => eps_out_nl epsilon hepsilon hepsilonHalf n, ?_,
    not_quantum_eps epsilon hepsilon hepsilonHalf, fun hle => ?_⟩
  · have := (tendsto_const_nhds (x := (3 : ℝ))).sub htend
    simp only [sub_zero] at this
    refine this.congr fun n => ?_
    rw [eps_out_nl epsilon hepsilon hepsilonHalf n]
  · refine ⟨?_, ?_⟩
    · rw [eps_nl epsilon hepsilon hepsilonHalf]; linarith
    · have hs : Real.sqrt 2 < 3 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hpos : (0 : ℝ) < 3 - 2 * Real.sqrt 2 := by linarith
      have hev := htend.eventually (gt_mem_nhds hpos)
      obtain ⟨n, hn1, hn2⟩ := (Filter.eventually_gt_atTop 1 |>.and hev).exists
      refine ⟨n, hn1, ?_⟩
      rw [eps_out_nl epsilon hepsilon hepsilonHalf n]
      linarith
