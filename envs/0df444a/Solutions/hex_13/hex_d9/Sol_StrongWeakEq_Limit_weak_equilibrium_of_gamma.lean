-- Prove2me | solution 1 for StrongWeakEq.Limit.weak_equilibrium_of_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:04:41.982885+00:00
-- url     : https://prove2.me/submissions/6cd0d0e7-9881-4aee-a035-7ef3e2235a0b

import Definitions.hex_d2.hex_09.Def_StrongWeakEq_Existence_Model
import Definitions.hex_67.hex_91.Def_StrongWeakEq_Discrete_DiscreteModel
import Definitions.hex_cd.hex_36.Def_StrongWeakEq_Limit_Discretization

set_option linter.style.haveILetI false

open Filter Topology

namespace SWInfra


variable {N : ℕ}

def IsStoch (P : Matrix (Fin N) (Fin N) ℝ) : Prop := (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

lemma stoch_one : IsStoch (1 : Matrix (Fin N) (Fin N) ℝ) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · simp only [Matrix.one_apply]; split_ifs <;> norm_num
  · simp [Matrix.one_apply]

lemma stoch_mul {P R : Matrix (Fin N) (Fin N) ℝ} (hP : IsStoch P) (hR : IsStoch R) :
    IsStoch (P * R) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · simp only [Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hP.1 _ _) (hR.1 _ _)
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hR.2, mul_one, hP.2]

lemma stoch_pow {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsStoch P) (k : ℕ) : IsStoch (P ^ k) := by
  induction k with
  | zero => simpa using stoch_one
  | succ k ih => rw [pow_succ]; exact stoch_mul ih hP

lemma isClosed_stoch : IsClosed {P : Matrix (Fin N) (Fin N) ℝ | IsStoch P} := by
  have h1 : IsClosed {P : Matrix (Fin N) (Fin N) ℝ | ∀ i j, 0 ≤ P i j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
  have h2 : IsClosed {P : Matrix (Fin N) (Fin N) ℝ | ∀ i, ∑ j, P i j = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (continuous_finsetSum _ fun j _ => (continuous_apply j).comp (continuous_apply i))
      continuous_const
  exact h1.inter h2

lemma stoch_norm_le {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsStoch P) :
    @Norm.norm _ Matrix.linftyOpNormedAddCommGroup.toNorm P ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i : Fin N => ∑ j : Fin N, ‖P i j‖₊) ≤ 1 := by
    refine Finset.sup_le fun i _ => ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    simp only [coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one]
    rw [← hP.2 i]
    exact le_of_eq (Finset.sum_congr rfl fun j _ => abs_of_nonneg (hP.1 i j))
  exact_mod_cast this

lemma abs_stoch_sum_le {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsStoch P) (i : Fin N)
    (x : Fin N → ℝ) (B : ℝ) (hx : ∀ j, |x j| ≤ B) : |∑ j, P i j * x j| ≤ B := by
  calc |∑ j, P i j * x j| ≤ ∑ j, |P i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, P i j * B := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (hP.1 i j)]
        exact mul_le_mul_of_nonneg_left (hx j) (hP.1 i j)
    _ = B := by rw [← Finset.sum_mul, hP.2 i, one_mul]

/-- generator matrix -/
def IsGenM (Q : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ Q i j) ∧ ∀ i, ∑ j, Q i j = 0

lemma exp_nonneg_of_nonneg {B : Matrix (Fin N) (Fin N) ℝ} (hB : ∀ i j, 0 ≤ B i j) :
    ∀ i j, 0 ≤ NormedSpace.exp B i j := by
  have hpow : ∀ n : ℕ, ∀ i j, 0 ≤ (B ^ n) i j := by
    intro n
    induction n with
    | zero => intro i j; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ n ih =>
      intro i j; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih _ _) (hB _ _)
  have hs : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • B ^ n)) (NormedSpace.exp B) := by
    letI : NormedRing (Matrix (Fin N) (Fin N) ℝ) := Matrix.linftyOpNormedRing
    letI : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℝ) := Matrix.linftyOpNormedAlgebra
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B
  intro i j
  have hij := Pi.hasSum.1 (Pi.hasSum.1 hs i) j
  refine hij.nonneg fun n => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (hpow n i j)

lemma exp_rowsum {A : Matrix (Fin N) (Fin N) ℝ} (hA : ∀ i, ∑ j, A i j = 0) :
    ∀ i, ∑ j, NormedSpace.exp A i j = 1 := by
  set J : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun _ _ => 1 with hJ
  have hAJ : A * J = 0 := by
    ext i j; simp [hJ, Matrix.mul_apply, hA i]
  have hs0 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • A ^ n)) (NormedSpace.exp A) := by
    letI : NormedRing (Matrix (Fin N) (Fin N) ℝ) := Matrix.linftyOpNormedRing
    letI : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℝ) := Matrix.linftyOpNormedAlgebra
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have hs := hs0.mul_right J
  have hs2 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • A ^ n) * J) J := by
    have : (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • A ^ n) * J) = fun n => if n = 0 then J else 0 := by
      funext n
      rcases n with _ | n
      · simp
      · simp [pow_succ, mul_assoc, hAJ]
    rw [this]; exact hasSum_ite_eq 0 J
  have he := hs.unique hs2
  intro i
  have := congrFun (congrFun he i) i
  simpa [hJ, Matrix.mul_apply] using this

lemma exp_stoch {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : IsGenM Q) {t : ℝ} (ht : 0 ≤ t) :
    IsStoch (NormedSpace.exp (t • Q)) := by
  refine ⟨?_, exp_rowsum fun i => by simp [Matrix.smul_apply, ← Finset.mul_sum, hQ.2 i]⟩
  set c : ℝ := ∑ l, |Q l l| with hc
  have hsplit : t • Q = t • (Q + c • 1) + (-(t * c)) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    rw [smul_add, smul_smul, add_assoc, ← add_smul]; simp
  have hcomm : Commute (t • (Q + c • 1)) ((-(t * c)) • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
    (Commute.one_right _).smul_right _
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm]
  have hscal : NormedSpace.exp ((-(t * c)) • (1 : Matrix (Fin N) (Fin N) ℝ)) =
      Real.exp (-(t * c)) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    letI : NormedRing (Matrix (Fin N) (Fin N) ℝ) := Matrix.linftyOpNormedRing
    letI : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℝ) := Matrix.linftyOpNormedAlgebra
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ]
    exact (NormedSpace.algebraMap_exp_comm _).symm
  rw [hscal, Matrix.mul_smul, mul_one]
  have hnn : ∀ i j, 0 ≤ (t • (Q + c • (1 : Matrix (Fin N) (Fin N) ℝ))) i j := by
    intro i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    apply mul_nonneg ht
    by_cases hij : i = j
    · subst hij
      have : |Q i i| ≤ c := Finset.single_le_sum (f := fun l => |Q l l|)
        (fun l _ => abs_nonneg _) (Finset.mem_univ i)
      simp only [if_true, mul_one]
      linarith [neg_abs_le (Q i i)]
    · simp only [hij, if_false, mul_zero, add_zero]
      exact hQ.1 i j hij
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le (exp_nonneg_of_nonneg hnn i j)

lemma norm_pow_sub_pow_le {R : Type*} [NormedRing R] (a b : R) (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) : ∀ k : ℕ, ‖a ^ k - b ^ k‖ ≤ k * ‖a - b‖ := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [e]
    have h2 : ‖(a - b) * b ^ k‖ ≤ ‖a - b‖ := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp
      · calc ‖(a - b) * b ^ k‖ ≤ ‖a - b‖ * ‖b ^ k‖ := norm_mul_le _ _
          _ ≤ ‖a - b‖ * 1 := by
              apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
              exact (norm_pow_le' b hk).trans (pow_le_one₀ (norm_nonneg _) hb)
          _ = ‖a - b‖ := mul_one _
    calc ‖a * (a ^ k - b ^ k) + (a - b) * b ^ k‖
        ≤ ‖a * (a ^ k - b ^ k)‖ + ‖(a - b) * b ^ k‖ := norm_add_le _ _
      _ ≤ ‖a‖ * ‖a ^ k - b ^ k‖ + ‖a - b‖ := add_le_add (norm_mul_le _ _) h2
      _ ≤ 1 * (k * ‖a - b‖) + ‖a - b‖ := by
          gcongr
      _ = ((k + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

lemma gen_of_stoch {a : Matrix (Fin N) (Fin N) ℝ} (ha : IsStoch a) {d : ℝ} (hd : 0 < d) :
    IsGenM (d⁻¹ • (a - 1)) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · simp [Matrix.one_apply, hij]
    exact mul_nonneg (inv_nonneg.2 hd.le) (ha.1 i j)
  · simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ha.2 i]
    simp [Matrix.one_apply]

/-- Euler scheme, abstract Banach-algebra version. -/
lemma euler_abstract {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (a G : ℕ → 𝔸) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hd0 : Tendsto d atTop (𝓝 0))
    (haG : ∀ n, a n = 1 + d n • G n) (Q : 𝔸) (hQ : Tendsto G atTop (𝓝 Q))
    (m : ℕ → ℕ) (t : ℝ) (hm : Tendsto (fun n => (m n : ℝ) * d n) atTop (𝓝 t))
    (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖NormedSpace.exp (d n • G n)‖ ≤ 1) :
    Tendsto (fun n => a n ^ m n) atTop (𝓝 (NormedSpace.exp (t • Q))) := by
  letI : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  set x : ℕ → 𝔸 := fun n => d n • G n with hx
  have hx0 : Tendsto x atTop (𝓝 0) := by
    have := hd0.smul hQ
    simpa [hx] using this
  have h2 : Tendsto (fun n => NormedSpace.exp (x n) ^ m n) atTop (𝓝 (NormedSpace.exp (t • Q))) := by
    have e : ∀ n, NormedSpace.exp (x n) ^ m n = NormedSpace.exp (((m n : ℝ) * d n) • G n) := by
      intro n
      rw [← NormedSpace.exp_nsmul, hx]; simp only [mul_smul, Nat.cast_smul_eq_nsmul]
    simp_rw [e]
    exact (NormedSpace.exp_continuous.tendsto _).comp (hm.smul hQ)
  have hlo := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := 𝔸)).isLittleO
  have hlo' : (fun n => NormedSpace.exp (x n) - 1 - x n) =o[atTop] x := by
    have := hlo.comp_tendsto hx0
    simpa [Function.comp_def, NormedSpace.exp_zero] using this
  have hbound : Tendsto (fun n => (m n : ℝ) * ‖NormedSpace.exp (x n) - 1 - x n‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set K : ℝ := (|t| + 1) * (‖Q‖ + 1) with hK
    have hKpos : 0 < K := by positivity
    have hc : 0 < ε / (2 * K) := by positivity
    have e1 := hlo'.def hc
    have e2 : ∀ᶠ n in atTop, (m n : ℝ) * d n ≤ |t| + 1 :=
      hm.eventually (ge_mem_nhds (by linarith [le_abs_self t]))
    have e3 : ∀ᶠ n in atTop, ‖G n‖ ≤ ‖Q‖ + 1 := by
      have := (continuous_norm.tendsto Q).comp hQ
      exact this.eventually (ge_mem_nhds (by linarith))
    obtain ⟨n0, hn0⟩ := (e1.and (e2.and e3)).exists_forall_of_atTop
    refine ⟨n0, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hn0 n hn
    rw [Real.dist_eq, sub_zero]
    have hxn : ‖x n‖ ≤ d n * ‖G n‖ := by
      rw [hx]; simp only; rw [norm_smul, Real.norm_of_nonneg (hd n).le]
    have hpos : 0 ≤ (m n : ℝ) * ‖NormedSpace.exp (x n) - 1 - x n‖ := by positivity
    rw [abs_of_nonneg hpos]
    calc (m n : ℝ) * ‖NormedSpace.exp (x n) - 1 - x n‖
        ≤ (m n : ℝ) * (ε / (2 * K) * (d n * ‖G n‖)) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact h1.trans (mul_le_mul_of_nonneg_left hxn hc.le)
      _ = ε / (2 * K) * (((m n : ℝ) * d n) * ‖G n‖) := by ring
      _ ≤ ε / (2 * K) * ((|t| + 1) * (‖Q‖ + 1)) := by
          apply mul_le_mul_of_nonneg_left _ hc.le
          exact mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
      _ = ε / 2 := by rw [← hK]; field_simp
      _ < ε := by linarith
  have h1 : Tendsto (fun n => a n ^ m n - NormedSpace.exp (x n) ^ m n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hbound
    have := norm_pow_sub_pow_le (a n) (NormedSpace.exp (x n)) (ha n) (hb n) (m n)
    refine this.trans (le_of_eq ?_)
    congr 1
    rw [haG n, ← norm_neg]; congr 1; simp only [hx]; abel
  have := h1.add h2
  simpa using this

lemma stoch_norm_le' {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsStoch P) :
    (open scoped Matrix.Norms.Operator in ‖P‖) ≤ 1 := stoch_norm_le hP

set_option backward.isDefEq.respectTransparency false in
/-- Euler scheme: if `aₙ` are stochastic, `dₙ → 0⁺`, `(aₙ - 1)/dₙ → Q` and `mₙ dₙ → t`,
then `aₙ ^ mₙ → exp (t Q)`. -/
lemma euler_limit {a : ℕ → Matrix (Fin N) (Fin N) ℝ} (ha : ∀ n, IsStoch (a n))
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd0 : Tendsto d atTop (𝓝 0))
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Tendsto (fun n => (d n)⁻¹ • (a n - 1)) atTop (𝓝 Q))
    {m : ℕ → ℕ} {t : ℝ} (hm : Tendsto (fun n => (m n : ℝ) * d n) atTop (𝓝 t)) :
    Tendsto (fun n => a n ^ m n) atTop (𝓝 (NormedSpace.exp (t • Q))) := by
  have haG : ∀ n, a n = 1 + d n • ((d n)⁻¹ • (a n - 1)) := by
    intro n; simp only [smul_smul, mul_inv_cancel₀ (hd n).ne', one_smul]; abel
  have hbstoch : ∀ n, IsStoch (NormedSpace.exp (d n • ((d n)⁻¹ • (a n - 1)))) := by
    intro n
    exact exp_stoch (gen_of_stoch (ha n) (hd n)) (hd n).le
  exact open scoped Matrix.Norms.Operator in
    euler_abstract a (fun n => (d n)⁻¹ • (a n - 1)) d hd hd0 haG Q hQ m t hm
      (fun n => stoch_norm_le' (ha n)) (fun n => stoch_norm_le' (hbstoch n))

lemma floor_mul_le {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) : (⌊t / d⌋₊ : ℝ) * d ≤ t := by
  have := Nat.floor_le (div_nonneg ht hd.le)
  calc (⌊t / d⌋₊ : ℝ) * d ≤ t / d * d := mul_le_mul_of_nonneg_right this hd.le
    _ = t := by field_simp

lemma lt_floor_add_one_mul {d t : ℝ} (hd : 0 < d) : t < ((⌊t / d⌋₊ : ℝ) + 1) * d := by
  have := Nat.lt_floor_add_one (t / d)
  calc t = t / d * d := by field_simp
    _ < ((⌊t / d⌋₊ : ℝ) + 1) * d := mul_lt_mul_of_pos_right this hd

lemma mem_Ico_iff_floor {d t : ℝ} (hd : 0 < d) (m : ℕ) :
    t ∈ Set.Ico ((m : ℝ) * d) (((m : ℝ) + 1) * d) ↔ 0 ≤ t ∧ ⌊t / d⌋₊ = m := by
  constructor
  · rintro ⟨h1, h2⟩
    have ht : 0 ≤ t := le_trans (by positivity) h1
    refine ⟨ht, (Nat.floor_eq_iff (div_nonneg ht hd.le)).2 ⟨?_, ?_⟩⟩
    · rw [le_div_iff₀ hd]; exact h1
    · rw [div_lt_iff₀ hd]; exact h2
  · rintro ⟨ht, hm⟩
    rw [← hm]
    exact ⟨floor_mul_le hd ht, lt_floor_add_one_mul hd⟩

lemma hasSum_step_integral {d : ℝ} (hd : 0 < d) (A : ℕ → ℝ)
    (hint : MeasureTheory.IntegrableOn (fun t => A ⌊t / d⌋₊) (Set.Ioi 0)) :
    HasSum (fun m => A m * d) (∫ t in Set.Ioi 0, A ⌊t / d⌋₊) := by
  set s : ℕ → Set ℝ := fun m => Set.Ico ((m : ℝ) * d) (((m : ℝ) + 1) * d) with hs
  have hU : (⋃ m, s m) = Set.Ici 0 := by
    ext t
    simp only [Set.mem_iUnion, hs, mem_Ico_iff_floor hd, Set.mem_Ici]
    constructor
    · rintro ⟨m, h, _⟩; exact h
    · intro h; exact ⟨_, h, rfl⟩
  have hdisj : Pairwise (Function.onFun Disjoint s) := by
    intro m m' hmm'
    rw [Function.onFun, Set.disjoint_left]
    intro t h1 h2
    rw [hs, mem_Ico_iff_floor hd] at h1 h2
    exact hmm' (h1.2.symm.trans h2.2)
  have hint' : MeasureTheory.IntegrableOn (fun t => A ⌊t / d⌋₊) (⋃ m, s m) := by
    rw [hU]; exact (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 hint
  have h := MeasureTheory.hasSum_integral_iUnion (fun m => measurableSet_Ico) hdisj hint'
  rw [hU, MeasureTheory.integral_Ici_eq_integral_Ioi] at h
  have e : (fun m : ℕ => A m * d) = fun n : ℕ => ∫ x in s n, A ⌊x / d⌋₊ := by
    funext m
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico (g := fun _ => A m)]
    · rw [MeasureTheory.setIntegral_const, Real.volume_real_Ico_of_le (by nlinarith)]
      simp only [smul_eq_mul]; ring
    · intro t ht
      rw [mem_Ico_iff_floor hd] at ht
      simp [ht.2]
  rw [e]; exact h

lemma measurable_step {d : ℝ} (A : ℕ → ℝ) : Measurable (fun t : ℝ => A ⌊t / d⌋₊) :=
  measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_id.div_const _))

end SWInfra
namespace SWInfra

open MeasureTheory

variable {N : ℕ}

lemma exp_smul_continuous_abs {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (x : 𝔸) : Continuous fun t : ℝ => NormedSpace.exp (t • x) := by
  letI : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

lemma exp_smul_slope_abs {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (x : 𝔸) : Tendsto (fun ε : ℝ => ε⁻¹ • (NormedSpace.exp (ε • x) - 1)) (𝓝[>] 0) (𝓝 x) := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) x 0
  have := h.tendsto_slope_zero_right
  simpa [NormedSpace.exp_zero] using this

set_option backward.isDefEq.respectTransparency false in
lemma exp_smul_continuous (R : Matrix (Fin N) (Fin N) ℝ) :
    Continuous fun t : ℝ => NormedSpace.exp (t • R) :=
  open scoped Matrix.Norms.Operator in exp_smul_continuous_abs R

set_option backward.isDefEq.respectTransparency false in
lemma exp_smul_slope (R : Matrix (Fin N) (Fin N) ℝ) :
    Tendsto (fun ε : ℝ => ε⁻¹ • (NormedSpace.exp (ε • R) - 1)) (𝓝[>] 0) (𝓝 R) :=
  open scoped Matrix.Norms.Operator in exp_smul_slope_abs R

lemma setIntegral_Ioi_shift (h : ℝ → ℝ) (ε : ℝ) :
    ∫ t in Set.Ioi ε, h t = ∫ s in Set.Ioi 0, h (s + ε) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have := integral_add_right_eq_self (μ := (volume : Measure ℝ)) ((Set.Ioi ε).indicator h) ε
  rw [← this]
  congr 1; funext s
  simp only [Set.indicator_apply, Set.mem_Ioi, lt_add_iff_pos_left]

lemma integrableOn_Ioi_shift (h : ℝ → ℝ) (ε : ℝ) :
    IntegrableOn h (Set.Ioi ε) ↔ IntegrableOn (fun s => h (s + ε)) (Set.Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Ioi]
  constructor
  · intro hh
    refine (hh.comp_add_right ε).congr (Eventually.of_forall fun s => ?_)
    simp only [Set.indicator_apply, Set.mem_Ioi, lt_add_iff_pos_left]
  · intro hh
    refine (hh.comp_add_right (-ε)).congr (Eventually.of_forall fun s => ?_)
    simp only [Set.indicator_apply, Set.mem_Ioi]
    by_cases hs : ε < s
    · rw [if_pos hs, if_pos (by linarith)]; ring_nf
    · rw [if_neg hs, if_neg (by linarith)]

lemma stoch_of_gen_row {D : Fin N → Set (Fin N → ℝ)}
    (hrows : ∀ i, D i ⊆ StrongWeakEq.Existence.GenRow i) {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R ∈ StrongWeakEq.Existence.Controls D) : IsGenM R := by
  refine ⟨fun i j hij => ((hrows i) (hR i)).1 j (Ne.symm hij), fun i => ?_⟩
  have h := ((hrows i) (hR i)).2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h]; ring

end SWInfra

open StrongWeakEq.Limit StrongWeakEq.Existence SWInfra MeasureTheory

theorem solution {N : ℕ} (D : Fin N → Set (Fin N → ℝ))
    (f : ℝ → Fin N → (Fin N → ℝ) → ℝ) (hS : StrongWeakEq.Existence.Standing D f)
    (h58 : EventuallyNonincreasing D f)
    (Qs : Matrix (Fin N) (Fin N) ℝ) (hQs : Qs ∈ StrongWeakEq.Existence.Controls D)
    (hΓ : ∀ i, ∀ Q ∈ StrongWeakEq.Existence.Controls D,
      StrongWeakEq.Existence.Gamma f Qs i (Q i) ≤ StrongWeakEq.Existence.Gamma f Qs i (Qs i)) :
    StrongWeakEq.Existence.IsWeakEquilibrium D f Qs := by
  refine ⟨hQs, fun Q hQ i η hη => ?_⟩
  set φR : Matrix (Fin N) (Fin N) ℝ → ℝ → ℝ :=
    fun R t => ∑ j, NormedSpace.exp (t • R) i j * f t j (R j) with hφR
  set ψ : Fin N → ℝ → ℝ → ℝ :=
    fun l ε s => ∑ j, NormedSpace.exp (s • Qs) l j * f (s + ε) j (Qs j) with hψ
  -- majorant
  set c : ℝ := ∑ j, ‖Qs j‖ + ∑ j, ‖Q j‖ + 1 with hc
  have hs1 : 0 ≤ ∑ j, ‖Qs j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hs2 : 0 ≤ ∑ j, ‖Q j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hcpos : 0 < c := by linarith
  have hcQs : ∀ j, ‖Qs j‖ ≤ c := fun j => by
    have := Finset.single_le_sum (f := fun j => ‖Qs j‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ j)
    linarith
  have hcQ : ∀ j, ‖Q j‖ ≤ c := fun j => by
    have := Finset.single_le_sum (f := fun j => ‖Q j‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ j)
    linarith
  obtain ⟨g, hg_int, hg⟩ := hS.integ c hcpos
  have hgIoi : ∀ a, 0 ≤ a → IntegrableOn g (Set.Ioi a) := fun a ha =>
    hg_int.mono_set (fun t ht => le_of_lt (lt_of_le_of_lt ha ht))
  -- continuity
  have hfc : ∀ R ∈ Controls D, ∀ j, ContinuousOn (fun t => f t j (R j)) (Set.Ici 0) :=
    fun R hR j => hS.cont j (R j) (hR j)
  have hEc : ∀ (R : Matrix (Fin N) (Fin N) ℝ) (a b : Fin N),
      Continuous fun t : ℝ => NormedSpace.exp (t • R) a b :=
    fun R a b => (continuous_apply b).comp ((continuous_apply a).comp (exp_smul_continuous R))
  have hφc : ∀ R ∈ Controls D, ContinuousOn (φR R) (Set.Ici 0) := by
    intro R hR
    refine continuousOn_finsetSum _ fun j _ => ?_
    exact (hEc R i j).continuousOn.mul (hfc R hR j)
  have hφint : ∀ R ∈ Controls D, (∀ j, ‖R j‖ ≤ c) → IntegrableOn (φR R) (Set.Ioi 0) := by
    intro R hR hRc
    refine Integrable.mono' (hgIoi 0 le_rfl)
      (((hφc R hR).mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]
    exact abs_stoch_sum_le (exp_stoch (stoch_of_gen_row hS.rows hR) (le_of_lt ht)) i _ _
      (fun j => hg t (le_of_lt ht) j (R j) (hR j) (hRc j))
  have hψc : ∀ l ε, 0 ≤ ε → ContinuousOn (ψ l ε) (Set.Ici 0) := by
    intro l ε hε
    refine continuousOn_finsetSum _ fun j _ => ?_
    refine (hEc Qs l j).continuousOn.mul ?_
    refine (hfc Qs hQs j).comp (continuousOn_id.add continuousOn_const) ?_
    intro s hs; simp only [Set.mem_Ici] at hs ⊢; linarith
  have hψint : ∀ l ε, 0 ≤ ε → IntegrableOn (ψ l ε) (Set.Ioi 0) := by
    intro l ε hε
    have hgs : IntegrableOn (fun s => g (s + ε)) (Set.Ioi 0) :=
      (integrableOn_Ioi_shift g ε).1 (hgIoi ε hε)
    refine Integrable.mono' hgs
      (((hψc l ε hε).mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    rw [Real.norm_eq_abs]
    have hs0 : (0:ℝ) ≤ s := le_of_lt hs
    exact abs_stoch_sum_le (exp_stoch (stoch_of_gen_row hS.rows hQs) hs0) l _ _
      (fun j => hg (s + ε) (by linarith) j (Qs j) (hQs j) (hcQs j))
  -- the tail
  have htail : ∀ ε, 0 < ε → ∀ P : Matrix (Fin N) (Fin N) ℝ,
      IntegrableOn (fun t => ∑ j, (P * NormedSpace.exp ((t - ε) • Qs)) i j * f t j (Qs j))
        (Set.Ioi ε) ∧
      ∫ t in Set.Ioi ε, ∑ j, (P * NormedSpace.exp ((t - ε) • Qs)) i j * f t j (Qs j) =
        ∑ l, P i l * shiftedPayoff f ε Qs l := by
    intro ε hε P
    have e : ∀ s, (∑ j, (P * NormedSpace.exp ((s + ε - ε) • Qs)) i j * f (s + ε) j (Qs j)) =
        ∑ l, P i l * ψ l ε s := by
      intro s
      simp only [add_sub_cancel_right, Matrix.mul_apply, hψ, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hint : IntegrableOn (fun s => ∑ l, P i l * ψ l ε s) (Set.Ioi 0) :=
      integrable_finsetSum _ fun l _ => (hψint l ε hε.le).const_mul _
    refine ⟨(integrableOn_Ioi_shift _ ε).2 ?_, ?_⟩
    · simp_rw [e]; exact hint
    · rw [setIntegral_Ioi_shift]
      simp_rw [e]
      rw [integral_finsetSum _ fun l _ => (hψint l ε hε.le).const_mul _]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_const_mul]
      rfl
  -- splitting the payoffs
  have hsplit : ∀ ε, 0 < ε →
      payoff f Qs i - concatPayoff f ε Q Qs i =
        (∫ t in Set.Ioc 0 ε, φR Qs t) - (∫ t in Set.Ioc 0 ε, φR Q t) +
          ∑ l, (NormedSpace.exp (ε • Qs) i l - NormedSpace.exp (ε • Q) i l) *
            shiftedPayoff f ε Qs l := by
    intro ε hε
    have hU : Set.Ioi (0:ℝ) = Set.Ioc 0 ε ∪ Set.Ioi ε := (Set.Ioc_union_Ioi_eq_Ioi hε.le).symm
    have hdisj : Disjoint (Set.Ioc (0:ℝ) ε) (Set.Ioi ε) := Set.Ioc_disjoint_Ioi_same
    -- payoff
    have hP : payoff f Qs i = (∫ t in Set.Ioc 0 ε, φR Qs t) +
        ∑ l, NormedSpace.exp (ε • Qs) i l * shiftedPayoff f ε Qs l := by
      have hint := hφint Qs hQs hcQs
      have heq : Set.EqOn (φR Qs)
          (fun t => ∑ j, (NormedSpace.exp (ε • Qs) * NormedSpace.exp ((t - ε) • Qs)) i j *
            f t j (Qs j)) (Set.Ioi ε) := by
        intro t _
        simp only [hφR]
        have : t • Qs = ε • Qs + (t - ε) • Qs := by rw [← add_smul]; ring_nf
        rw [this, Matrix.exp_add_of_commute _ _ (((Commute.refl Qs).smul_left ε).smul_right _)]
      show (∫ t in Set.Ioi 0, φR Qs t) = _
      rw [hU, setIntegral_union hdisj measurableSet_Ioi (hint.mono_set (hU ▸ Set.subset_union_left))
        (hint.mono_set (hU ▸ Set.subset_union_right)), setIntegral_congr_fun measurableSet_Ioi heq,
        (htail ε hε _).2]
    -- concat
    have hC : concatPayoff f ε Q Qs i = (∫ t in Set.Ioc 0 ε, φR Q t) +
        ∑ l, NormedSpace.exp (ε • Q) i l * shiftedPayoff f ε Qs l := by
      set χ : ℝ → ℝ := fun t => ∑ j, concatTrans ε Q Qs t i j *
        f t j (if t ≤ ε then Q j else Qs j) with hχ
      have h1 : Set.EqOn χ (φR Q) (Set.Ioc 0 ε) := by
        intro t ht
        simp only [hχ, hφR, concatTrans, if_pos ht.2]
      have h2 : Set.EqOn χ
          (fun t => ∑ j, (NormedSpace.exp (ε • Q) * NormedSpace.exp ((t - ε) • Qs)) i j *
            f t j (Qs j)) (Set.Ioi ε) := by
        intro t ht
        have : ¬ t ≤ ε := not_le.2 ht
        simp only [hχ, concatTrans, if_neg this]
      have hi1 : IntegrableOn χ (Set.Ioc 0 ε) :=
        ((hφint Q hQ hcQ).mono_set Set.Ioc_subset_Ioi_self).congr_fun h1.symm measurableSet_Ioc
      have hi2 : IntegrableOn χ (Set.Ioi ε) :=
        (htail ε hε _).1.congr_fun h2.symm measurableSet_Ioi
      show (∫ t in Set.Ioi 0, χ t) = _
      rw [hU, setIntegral_union hdisj measurableSet_Ioi hi1 hi2,
        setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_congr_fun measurableSet_Ioi h2,
        (htail ε hε _).2]
    rw [hP, hC]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  -- head limits
  have hhead : ∀ R ∈ Controls D, Tendsto (fun ε => ε⁻¹ * ∫ t in Set.Ioc 0 ε, φR R t)
      (𝓝[>] 0) (𝓝 (f 0 i (R i))) := by
    intro R hR
    have h0 : φR R 0 = f 0 i (R i) := by
      simp [hφR, NormedSpace.exp_zero, Matrix.one_apply]
    have hderiv : HasDerivWithinAt (fun u => ∫ x in (0:ℝ)..u, φR R x) (φR R 0) (Set.Ici 0) 0 :=
      intervalIntegral.integral_hasDerivWithinAt_right (IntervalIntegrable.refl)
        (((hφc R hR).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici 0).filter_mono
          (nhdsWithin_mono _ Set.Ioi_subset_Ici_self))
        (((hφc R hR) 0 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self)
    have := hasDerivWithinAt_iff_tendsto_slope.1 hderiv
    have hdiff : Set.Ici (0:ℝ) \ {0} = Set.Ioi 0 := by
      ext x; simp [lt_iff_le_and_ne, eq_comm]
    rw [hdiff, h0] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [slope_def_field, intervalIntegral.integral_same, sub_zero, sub_zero,
      intervalIntegral.integral_of_le (le_of_lt hε), div_eq_inv_mul]
  -- slopes of exponentials
  have hexp : ∀ (R : Matrix (Fin N) (Fin N) ℝ) (l : Fin N),
      Tendsto (fun ε : ℝ => ε⁻¹ * (NormedSpace.exp (ε • R) i l - (1 : Matrix (Fin N) (Fin N) ℝ) i l))
        (𝓝[>] 0) (𝓝 (R i l)) := by
    intro R l
    have := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (exp_smul_slope R) i) l
    simpa [Matrix.smul_apply, Matrix.sub_apply] using this
  -- shifted payoffs converge
  obtain ⟨T, hTpos, hT⟩ := h58
  have hshift : ∀ l, Tendsto (fun ε => shiftedPayoff f ε Qs l) (𝓝[>] 0)
      (𝓝 (payoff f Qs l)) := by
    intro l
    have hK : ∀ j, ∃ B : ℝ, ∀ t ∈ Set.Icc (0:ℝ) (T + 1), ‖f t j (Qs j)‖ ≤ B := fun j =>
      isCompact_Icc.exists_bound_of_continuousOn ((hfc Qs hQs j).mono Set.Icc_subset_Ici_self)
    choose B hB using hK
    set Bm : ℝ := ∑ j, |B j| with hBm
    have hBm_ge : ∀ j, B j ≤ Bm := fun j =>
      (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |B j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ j))
    set bound : ℝ → ℝ := fun s => (Set.Iio T).indicator (fun _ => Bm) s + |g s| with hbound_def
    have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) := by
      refine Integrable.add ?_ ?_
      · rw [integrable_indicator_iff measurableSet_Iio]
        refine integrableOn_const ?_ ?_
        · rw [Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi, Real.volume_Ioo]
          exact ENNReal.ofReal_ne_top
        · simp
      · exact (hgIoi 0 le_rfl).abs
    show Tendsto (fun ε => ∫ s in Set.Ioi 0, ψ l ε s) _
      (𝓝 (∫ s in Set.Ioi 0, ∑ j, NormedSpace.exp (s • Qs) l j * f s j (Qs j)))
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ((hψc l ε (le_of_lt hε)).mono Set.Ioi_subset_Ici_self).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
      rw [Real.norm_eq_abs]
      refine abs_stoch_sum_le (exp_stoch (stoch_of_gen_row hS.rows hQs) (le_of_lt hs)) l _ _
        (fun j => ?_)
      have hs0 : (0:ℝ) < s := hs
      by_cases hsT : s < T
      · have h1 := hB j (s + ε) ⟨by linarith [hε.1], by linarith [hε.2]⟩
        rw [Real.norm_eq_abs] at h1
        have : bound s = Bm + |g s| := by
          simp [hbound_def, Set.indicator_of_mem (show s ∈ Set.Iio T from hsT)]
        rw [this]; linarith [abs_nonneg (g s), hBm_ge j]
      · push Not at hsT
        have hmono : |f (s + ε) j (Qs j)| ≤ |f s j (Qs j)| :=
          hT j (Qs j) (hQs j) (Set.mem_Ici.2 hsT) (Set.mem_Ici.2 (by linarith [hε.1]))
            (by linarith [hε.1])
        have h2 : |f s j (Qs j)| ≤ g s := hg s hs0.le j (Qs j) (hQs j) (hcQs j)
        have : bound s = |g s| := by
          simp [hbound_def, Set.indicator_of_notMem (show s ∉ Set.Iio T from not_lt.2 hsT)]
        rw [this]; exact hmono.trans (h2.trans (le_abs_self _))
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
      refine tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul ?_
      have hca := (hfc Qs hQs j).continuousAt (Ici_mem_nhds hs)
      have hse : Tendsto (fun ε : ℝ => s + ε) (𝓝[>] 0) (𝓝 s) := by
        have := (tendsto_const_nhds (x := s)).add (tendsto_id (x := 𝓝 (0:ℝ)))
        simpa using this.mono_left nhdsWithin_le_nhds
      exact hca.tendsto.comp hse
  -- the limit of the difference quotient
  have hL : Tendsto (fun ε => (payoff f Qs i - concatPayoff f ε Q Qs i) / ε) (𝓝[>] 0)
      (𝓝 (Gamma f Qs i (Qs i) - Gamma f Qs i (Q i))) := by
    have hlim := ((hhead Qs hQs).sub (hhead Q hQ)).add (tendsto_finsetSum Finset.univ
      fun l _ => ((hexp Qs l).sub (hexp Q l)).mul (hshift l))
    have hval : f 0 i (Qs i) - f 0 i (Q i) + ∑ l, (Qs i l - Q i l) * payoff f Qs l =
        Gamma f Qs i (Qs i) - Gamma f Qs i (Q i) := by
      simp only [Gamma, dotProduct, sub_mul, Finset.sum_sub_distrib]; ring
    rw [← hval]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hsplit ε hε, div_eq_inv_mul]
    simp only [mul_add, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
  have hgam := hΓ i Q hQ
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), -η < (payoff f Qs i - concatPayoff f ε Q Qs i) / ε :=
    hL.eventually (lt_mem_nhds (by linarith))
  exact hev.mono fun ε h => h.le
