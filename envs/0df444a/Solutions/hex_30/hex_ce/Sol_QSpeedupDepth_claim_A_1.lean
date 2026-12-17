-- Prove2me | solution 1 for QSpeedupDepth.claim_A_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:30:26.061427+00:00
-- url     : https://prove2.me/submissions/37e3b5a8-6e4a-4f21-910b-12f0248670cf

import Mathlib
import Definitions.hex_e3.hex_a6.Def_QSpeedupDepth_Conjectures
import Theorems.hex_a0.hex_1e.Thm_QSpeedupDepth_proposition_A_2

set_option autoImplicit false

open QSpeedupDepth

namespace ClaimA1Aux

/-- The monomial `x ↦ ∏_{i ∈ S} x_i` on the cube, as a complex-valued function. -/
noncomputable def mono {N : ℕ} (S : Finset (Fin N)) : Cube N → ℂ :=
  fun x => ∏ i ∈ S, (if x i then (1 : ℂ) else 0)

/-- Complex-valued functions on the cube of degree at most `k`. -/
noncomputable def Vdeg (N k : ℕ) : Submodule ℂ (Cube N → ℂ) :=
  Submodule.span ℂ {f | ∃ S : Finset (Fin N), S.card ≤ k ∧ f = mono S}

lemma mono_mul {N : ℕ} (S T : Finset (Fin N)) : mono S * mono T = mono (S ∪ T) := by
  funext x
  simp only [Pi.mul_apply, mono]
  by_cases h : ∀ i ∈ S ∪ T, x i = true
  · have h1 : ∀ U ⊆ S ∪ T, ∏ i ∈ U, (if x i then (1:ℂ) else 0) = 1 := by
      intro U hU
      apply Finset.prod_eq_one
      intro i hi
      simp [h i (hU hi)]
    rw [h1 S Finset.subset_union_left, h1 T Finset.subset_union_right, h1 (S ∪ T) le_rfl]
    ring
  · push Not at h
    obtain ⟨i, hi, hx⟩ := h
    have h0 : ∀ U : Finset (Fin N), i ∈ U → ∏ j ∈ U, (if x j then (1:ℂ) else 0) = 0 := by
      intro U hU
      apply Finset.prod_eq_zero hU
      simp [hx]
    rw [h0 (S ∪ T) hi]
    rcases Finset.mem_union.1 hi with hS | hT
    · rw [h0 S hS]; ring
    · rw [h0 T hT]; ring

lemma Vdeg_mul {N k m : ℕ} {f g : Cube N → ℂ} (hf : f ∈ Vdeg N k) (hg : g ∈ Vdeg N m) :
    f * g ∈ Vdeg N (k + m) := by
  have h := Submodule.mul_mem_mul hf hg
  rw [Vdeg, Vdeg, Submodule.span_mul_span] at h
  refine (Submodule.span_le.2 ?_) h
  rintro z ⟨a, ⟨S, hS, rfl⟩, b, ⟨T, hT, rfl⟩, rfl⟩
  exact Submodule.subset_span
    ⟨S ∪ T, (Finset.card_union_le S T).trans (Nat.add_le_add hS hT), mono_mul S T⟩

lemma Vdeg_mono {N k m : ℕ} (h : k ≤ m) : Vdeg N k ≤ Vdeg N m := by
  apply Submodule.span_mono
  rintro f ⟨S, hS, rfl⟩
  exact ⟨S, hS.trans h, rfl⟩

lemma const_mem {N k : ℕ} (c : ℂ) : (fun _ : Cube N => c) ∈ Vdeg N k := by
  have h1 : mono (∅ : Finset (Fin N)) ∈ Vdeg N k :=
    Submodule.subset_span ⟨∅, by simp, rfl⟩
  have : (fun _ : Cube N => c) = c • mono (∅ : Finset (Fin N)) := by
    funext x; simp [mono]
  rw [this]
  exact Submodule.smul_mem _ _ h1

lemma ind_mem {N : ℕ} (i : Fin N) : (fun x : Cube N => if x i then (1 : ℂ) else 0) ∈ Vdeg N 1 := by
  have h1 : mono ({i} : Finset (Fin N)) ∈ Vdeg N 1 :=
    Submodule.subset_span ⟨{i}, by simp, rfl⟩
  have : (fun x : Cube N => if x i then (1 : ℂ) else 0) = mono ({i} : Finset (Fin N)) := by
    funext x; simp [mono]
  rw [this]; exact h1

lemma star_mem {N k : ℕ} {f : Cube N → ℂ} (hf : f ∈ Vdeg N k) :
    (fun x => star (f x)) ∈ Vdeg N k := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    have : (fun x => star (mono S x)) = mono S := by
      funext x
      simp only [mono, star_prod]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      split_ifs <;> simp
    rw [this]; exact Submodule.subset_span ⟨S, hS, rfl⟩
  | zero =>
    convert (Vdeg N k).zero_mem using 1
    funext x; simp
  | add g h _ _ hg hh =>
    have : (fun x => star ((g + h) x)) = (fun x => star (g x)) + (fun x => star (h x)) := by
      funext x; simp
    rw [this]; exact add_mem hg hh
  | smul c g _ hg =>
    have : (fun x => star ((c • g) x)) = (star c) • (fun x => star (g x)) := by
      funext x; simp
    rw [this]; exact Submodule.smul_mem _ _ hg

lemma rep_of_mem {N k : ℕ} {f : Cube N → ℂ} (hf : f ∈ Vdeg N k) :
    ∃ a : Finset (Fin N) → ℂ, (∀ S, k < S.card → a S = 0) ∧ ∀ x, f x = ∑ S, a S * mono S x := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    refine ⟨fun T => if T = S then 1 else 0, ?_, ?_⟩
    · intro T hT
      have : T ≠ S := by rintro rfl; omega
      simp [this]
    · intro x; simp
  | zero => exact ⟨0, by simp, by simp⟩
  | add g h _ _ hg hh =>
    obtain ⟨a, ha, ha'⟩ := hg
    obtain ⟨b, hb, hb'⟩ := hh
    refine ⟨a + b, ?_, ?_⟩
    · intro S hS; simp [ha S hS, hb S hS]
    · intro x; simp [ha' x, hb' x, add_mul, Finset.sum_add_distrib]
  | smul c g _ hg =>
    obtain ⟨a, ha, ha'⟩ := hg
    refine ⟨c • a, ?_, ?_⟩
    · intro S hS; simp [ha S hS]
    · intro x; simp [ha' x, Finset.mul_sum, mul_assoc]

lemma hasDeg_of_mem {N k : ℕ} (p : Cube N → ℝ) (hp : (fun x => (p x : ℂ)) ∈ Vdeg N k) :
    HasDegreeLE p k := by
  obtain ⟨a, ha, ha'⟩ := rep_of_mem hp
  refine ⟨fun S => (a S).re, ?_, ?_⟩
  · intro S hS; simp [ha S hS]
  · intro x
    have h := congrArg Complex.re (ha' x)
    simp only [Complex.ofReal_re] at h
    rw [h, Complex.re_sum]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    have : mono S x = ((∏ i ∈ S, (if x i then (1 : ℝ) else 0) : ℝ) : ℂ) := by
      simp only [mono]; push_cast
      exact Finset.prod_congr rfl (fun i _ => by split_ifs <;> simp)
    rw [this, Complex.re_mul_ofReal]

lemma prod_mem {N : ℕ} {ι : Type} (s : Finset ι) (f : ι → Cube N → ℂ)
    (hf : ∀ j ∈ s, f j ∈ Vdeg N 1) : (fun x => ∏ j ∈ s, f j x) ∈ Vdeg N s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_mem (N := N) (k := 0) 1
  | insert a s ha ih =>
    have h1 : f a ∈ Vdeg N 1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have h3 := Vdeg_mul h1 h2
    rw [Finset.card_insert_of_notMem ha, add_comm]
    have : (fun x => ∏ j ∈ insert a s, f j x) = f a * (fun x => ∏ j ∈ s, f j x) := by
      funext x; simp [Finset.prod_insert ha]
    rw [this]; exact h3


lemma lin_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ ι) (b : ι) :
    (L v) b = ∑ b', v b' * (L (EuclideanSpace.single b' 1)) b := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℂ).sum_repr v]
  simp [map_sum, map_smul]

lemma lin_mem {N k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (v : Cube N → EuclideanSpace ℂ ι)
    (hv : ∀ b, (fun x => v x b) ∈ Vdeg N k) (b : ι) : (fun x => (L (v x)) b) ∈ Vdeg N k := by
  have : (fun x => (L (v x)) b) = ∑ b', (L (EuclideanSpace.single b' 1)) b • (fun x => v x b') := by
    funext x
    rw [lin_apply L (v x) b]
    simp [Finset.sum_apply, mul_comm]
  rw [this]
  exact Submodule.sum_mem _ (fun b' _ => Submodule.smul_mem _ _ (hv b'))

lemma phase_mem {N t anc : ℕ} (b : QBasis N t anc) :
    (fun x : Cube N => phase x b) ∈ Vdeg N t := by
  have h := prod_mem (N := N) (Finset.univ : Finset (Fin t))
    (fun j x => if (x (b.1 j).1 && (b.1 j).2) then (-1 : ℂ) else 1) ?_
  · simpa [phase] using h
  · intro j _
    by_cases hb : (b.1 j).2 = true
    · have : (fun x : Cube N => if (x (b.1 j).1 && (b.1 j).2) then (-1 : ℂ) else 1) =
          (fun _ => (1 : ℂ)) + (-2 : ℂ) • (fun x : Cube N => if x (b.1 j).1 then (1 : ℂ) else 0) := by
        funext x; simp only [hb, Bool.and_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> norm_num
      rw [this]
      exact add_mem (const_mem 1) (Submodule.smul_mem _ _ (ind_mem _))
    · have : (fun x : Cube N => if (x (b.1 j).1 && (b.1 j).2) then (-1 : ℂ) else 1) =
          (fun _ => (1 : ℂ)) := by
        funext x; simp [hb]
      rw [this]; exact const_mem 1

lemma oracle_mem {N t anc k : ℕ} (v : Cube N → QState N t anc)
    (hv : ∀ b, (fun x => v x b) ∈ Vdeg N k) (b : QBasis N t anc) :
    (fun x => (oracle x (v x)) b) ∈ Vdeg N (t + k) := by
  have : (fun x => (oracle x (v x)) b) = (fun x => phase x b) * (fun x => v x b) := by
    funext x; simp [oracle]
  rw [this]
  exact Vdeg_mul (phase_mem b) (hv b)


section alg

variable {N t d : ℕ}

lemma preAux_mem (A : ParallelQueryAlg N t d) :
    ∀ (k : ℕ) (h : k < d) (b : QBasis N t A.anc),
      (fun x => (A.preAux x k h) b) ∈ Vdeg N (t * k) := by
  intro k
  induction k with
  | zero =>
    intro h b
    simp only [ParallelQueryAlg.preAux]
    exact const_mem _
  | succ k ih =>
    intro h b
    simp only [ParallelQueryAlg.preAux]
    have h1 := lin_mem (A.U ⟨k + 1, h⟩).toLinearEquiv.toLinearMap
      (fun x => oracle x (A.preAux x k (Nat.lt_of_succ_lt h)))
      (fun b' => oracle_mem _ (ih (Nat.lt_of_succ_lt h)) b') b
    have e : t * (k + 1) = t + t * k := by ring
    rw [e]
    exact h1

lemma finalState_mem (A : ParallelQueryAlg N t d) (b : QBasis N t A.anc) :
    (fun x => (A.finalState x) b) ∈ Vdeg N (t * d) := by
  by_cases hd : 1 ≤ d
  · have hpsi : ∀ x, A.psi d x = A.preAux x (d - 1) (by omega) := by
      intro x; simp [ParallelQueryAlg.psi, hd]
    have h1 : (fun x => (A.finalState x) b) = (fun x => (oracle x (A.preAux x (d - 1) (by omega))) b) := by
      funext x; simp [ParallelQueryAlg.finalState, hd, hpsi]
    rw [h1]
    have h2 := oracle_mem _ (preAux_mem A (d - 1) (by omega)) b
    have e : t + t * (d - 1) = t * d := by
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      simp; ring
    rw [e] at h2
    exact h2
  · have h1 : (fun x => (A.finalState x) b) = (fun _ => A.init b) := by
      funext x; simp [ParallelQueryAlg.finalState, hd]
    rw [h1]; exact const_mem _

lemma norm_sq_cast {ι : Type} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ((‖v‖ ^ 2 : ℝ) : ℂ) = ∑ b, v b * star (v b) := by
  rw [EuclideanSpace.norm_sq_eq]
  push_cast
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

lemma acc_deg (A : ParallelQueryAlg N t d) : HasDegreeLE A.acc (2 * (t * d)) := by
  apply hasDeg_of_mem
  have h : (fun x => ((A.acc x : ℝ) : ℂ)) =
      ∑ b, (fun x => (A.M0 (A.finalState x)) b) * (fun x => star ((A.M0 (A.finalState x)) b)) := by
    funext x
    simp only [ParallelQueryAlg.acc, norm_sq_cast, Finset.sum_apply, Pi.mul_apply]
  rw [h]
  refine Submodule.sum_mem _ (fun b _ => ?_)
  have h1 := lin_mem A.M0 (fun x => A.finalState x) (fun b' => finalState_mem A b') b
  have h2 := Vdeg_mul h1 (star_mem h1)
  rw [two_mul]
  exact h2

lemma norm_oracle {anc : ℕ} (x : Cube N) (v : QState N t anc) : ‖oracle x v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have hp : ‖phase x b‖ = 1 := by
    simp only [phase, norm_prod]
    apply Finset.prod_eq_one
    intro j _
    split_ifs <;> simp
  simp [oracle, hp]

lemma norm_preAux (A : ParallelQueryAlg N t d) (x : Cube N) :
    ∀ (k : ℕ) (h : k < d), ‖A.preAux x k h‖ = 1 := by
  intro k
  induction k with
  | zero => intro h; simp [ParallelQueryAlg.preAux, A.init_norm]
  | succ k ih =>
    intro h
    simp only [ParallelQueryAlg.preAux, LinearIsometryEquiv.norm_map, norm_oracle]
    exact ih _

lemma norm_finalState (A : ParallelQueryAlg N t d) (x : Cube N) : ‖A.finalState x‖ = 1 := by
  by_cases hd : 1 ≤ d
  · simp [ParallelQueryAlg.finalState, hd, norm_oracle, ParallelQueryAlg.psi, norm_preAux]
  · simp [ParallelQueryAlg.finalState, hd, A.init_norm]

lemma acc_bdd (A : ParallelQueryAlg N t d) (x : Cube N) : 0 ≤ A.acc x ∧ A.acc x ≤ 1 := by
  refine ⟨by unfold ParallelQueryAlg.acc; positivity, ?_⟩
  unfold ParallelQueryAlg.acc
  have h1 := A.M0_contr (A.finalState x)
  rw [norm_finalState] at h1
  have h0 : 0 ≤ ‖A.M0 (A.finalState x)‖ := norm_nonneg _
  nlinarith

lemma prX_div_le_var (f : Cube N → ℝ) (P : Cube N → Prop)
    (hP : ∀ x, P x → 1 / 36 ≤ (f x - EX f) ^ 2) : prX P / 36 ≤ Var f := by
  classical
  unfold prX Var EX
  have h1 : ((Finset.univ.filter P).card : ℝ) / 36 ≤ ∑ x, (f x - (∑ y, f y) / 2 ^ N) ^ 2 := by
    calc ((Finset.univ.filter P).card : ℝ) / 36 = ∑ x ∈ Finset.univ.filter P, (1 / 36 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ Finset.univ.filter P, (f x - (∑ y, f y) / 2 ^ N) ^ 2 := by
          apply Finset.sum_le_sum
          intro x hx
          exact hP x (Finset.mem_filter.1 hx).2
      _ ≤ ∑ x, (f x - (∑ y, f y) / 2 ^ N) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro x _ _; positivity
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  rw [div_div, mul_comm, ← div_div]
  exact div_le_div_of_nonneg_right h1 h2.le

lemma var_ge (A : ParallelQueryAlg N t d) : A.deltaAR / 36 ≤ Var A.acc := by
  by_cases hμ : EX A.acc ≤ 1 / 2
  · have h := prX_div_le_var A.acc (fun x => x ∈ A.AccSet) (by
      intro x hx
      simp only [ParallelQueryAlg.AccSet, Set.mem_ofPred_eq] at hx
      nlinarith)
    have h2 : A.deltaAR ≤ prSet A.AccSet := min_le_left _ _
    unfold prSet at h2
    linarith
  · push Not at hμ
    have h := prX_div_le_var A.acc (fun x => x ∈ A.RejSet) (by
      intro x hx
      simp only [ParallelQueryAlg.RejSet, Set.mem_ofPred_eq] at hx
      nlinarith)
    have h2 : A.deltaAR ≤ prSet A.RejSet := min_le_right _ _
    unfold prSet at h2
    linarith

lemma prX_nonneg' (P : Cube N → Prop) : 0 ≤ prX P := by
  unfold prX; positivity

lemma prX_le_one' (P : Cube N → Prop) : prX P ≤ 1 := by
  classical
  unfold prX
  rw [div_le_one (by positivity)]
  have := Finset.card_filter_le (Finset.univ : Finset (Cube N)) P
  simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Fintype.card_fin] at this
  exact_mod_cast this

end alg

end ClaimA1Aux

open ClaimA1Aux

theorem solution : AAConjecture → Conjecture1 := by
  rintro ⟨c₁, C₁, hc₁, hC₁, hAA⟩
  obtain ⟨c₂, hc₂, hA2⟩ := proposition_A_2
  refine ⟨c₂ * c₁ * (1 / 72 : ℝ) ^ C₁, C₁ + 1, by positivity, by linarith, ?_⟩
  intro N t ht A
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · exfalso
      have h0 : A.init = 0 := by
        ext b
        exact (b.1 0).1.elim0
      have := A.init_norm
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    · exact h
  have hdeg : HasDegreeLE A.acc (2 * t) := by
    have := acc_deg A
    simpa using this
  obtain ⟨i, hi⟩ := hAA N (2 * t) hN (by omega) A.acc hdeg (acc_bdd A)
  refine ⟨i, ?_⟩
  have h2 := hA2 N 1 t A i
  have hvar := var_ge A
  have hδ0 : 0 ≤ A.deltaAR := le_min (prX_nonneg' _) (prX_nonneg' _)
  have hδ1 : A.deltaAR ≤ 1 := (min_le_left _ _).trans (prX_le_one' _)
  set δ := A.deltaAR with hδ
  have hT : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hT0 : (0 : ℝ) < t := by linarith
  push_cast at hi
  -- (δ/(72 t))^C₁ ≤ (Var/(2t))^C₁
  have hb1 : δ / (72 * t) ≤ Var A.acc / (2 * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hpow : (δ / (72 * t)) ^ C₁ ≤ (Var A.acc / (2 * t)) ^ C₁ :=
    Real.rpow_le_rpow (by positivity) hb1 hC₁.le
  have hsplit : (δ / (72 * t)) ^ C₁ = (1 / 72 : ℝ) ^ C₁ * (δ / t) ^ C₁ := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    field_simp
  set X := (δ / t) ^ C₁ with hX
  have hX0 : 0 ≤ X := by positivity
  have hInf : c₁ * ((1 / 72 : ℝ) ^ C₁ * X) ≤ Inf A.acc i := by
    rw [← hsplit]
    exact (mul_le_mul_of_nonneg_left hpow hc₁.le).trans hi
  have hEW : c₂ * (c₁ * ((1 / 72 : ℝ) ^ C₁ * X)) / t ≤ A.EW i := by
    refine le_trans ?_ h2
    apply div_le_div_of_nonneg_right _ hT0.le
    exact mul_le_mul_of_nonneg_left hInf hc₂.le
  have hpow2 : (δ / t) ^ (C₁ + 1) = X * (δ / t) := by
    rw [Real.rpow_add' (by positivity) (by linarith), Real.rpow_one]
  rw [hpow2]
  have hK : 0 ≤ c₂ * c₁ * (1 / 72 : ℝ) ^ C₁ := by positivity
  have hle : X * (δ / t) ≤ X / t := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by nlinarith) hT0.le
  calc c₂ * c₁ * (1 / 72 : ℝ) ^ C₁ * (X * (δ / t))
      ≤ c₂ * c₁ * (1 / 72 : ℝ) ^ C₁ * (X / t) := mul_le_mul_of_nonneg_left hle hK
    _ = c₂ * (c₁ * ((1 / 72 : ℝ) ^ C₁ * X)) / t := by ring
    _ ≤ A.EW i := hEW
