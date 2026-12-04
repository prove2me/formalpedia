-- Prove2me | solution 1 for QuantumHMMR.distinguisher
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:49:47.349271+00:00
-- url     : https://prove2.me/submissions/9623013a-b6ff-49f6-b090-eb78d072488c

import Mathlib
import Definitions.hex_72.hex_d8.Def_QAlgorithms_Papers_Independent_Extend50_P45
import Definitions.hex_2f.hex_77.Def_QuantumHMMR_IsCliffordGenSet
import Definitions.hex_f9.hex_9d.Def_QuantumHMMR_walkLaw
import Definitions.hex_21.hex_10.Def_QuantumHMMR_CopyTest
import Definitions.hex_16.hex_3d.Def_QuantumHMMR_stabDim
import Definitions.hex_72.hex_75.Def_QuantumHMMR_logSq
import Theorems.hex_b8.hex_68.Thm_QuantumHMMR_eq_19
import Theorems.hex_f3.hex_ab.Thm_QuantumHMMR_eq_20
universe u

section
open QAlgorithms QAlgorithms.Stabilizer QAlgorithms.Papers.Independent.Extend50.P45 MeasureTheory Matrix
open scoped ENNReal

namespace QuantumHMMR.Dev.Dist

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixMeasurable

local instance borelQ (n : ℕ) : BorelSpace (QMat n) := ⟨rfl⟩

local instance secondQ (n : ℕ) : SecondCountableTopology (QMat n) :=
  inferInstanceAs (SecondCountableTopology (Qubits n → Qubits n → ℂ))

local instance t2Q (n : ℕ) : T2Space (QMat n) :=
  inferInstanceAs (T2Space (Qubits n → Qubits n → ℂ))

lemma measurable_mulQ (n : ℕ) : Measurable (fun p : QMat n × QMat n => p.1 * p.2) :=
  (continuous_fst.matrix_mul continuous_snd).measurable

lemma act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  simp [act, Matrix.mulVec_mulVec]

lemma continuous_act_state {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    Continuous (fun ψ : EuclideanSpace ℂ ι => act A ψ) := by
  unfold act
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _))

lemma continuous_act_mat {n : ℕ} (ψ : EuclideanSpace ℂ (Qubits n)) :
    Continuous (fun U : QMat n => act U ψ) := by
  unfold act
  exact (PiLp.continuous_toLp 2 _).comp (continuous_id.matrix_mulVec continuous_const)

lemma continuous_copies (n c w : ℕ) : Continuous (copiesInputState n c w) := by
  unfold copiesInputState
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun z => ?_)
  split_ifs
  · exact continuous_finsetProd _ fun t _ => PiLp.continuous_apply 2 _ _
  · exact continuous_const

lemma continuous_accept {n : ℕ} (D : CopyTest n) : Continuous D.accept := by
  unfold CopyTest.accept probEvent prob
  refine continuous_finsetSum _ fun z _ => ?_
  refine (Continuous.norm ?_).pow 2
  exact continuous_const.inner ((continuous_act_state _).comp (continuous_copies _ _ _))

lemma accept_nonneg {n : ℕ} (D : CopyTest n) (ψ : EuclideanSpace ℂ (Qubits n)) : 0 ≤ D.accept ψ := by
  unfold CopyTest.accept probEvent prob
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ### Measurability of the stabilizer dimension -/

lemma meas_stabDim (n : ℕ) (P : ℕ → Prop) :
    MeasurableSet {U : QMat n | P (stabDim (act U (zeroKet n)))} := by
  classical
  set T : Set (Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :=
    {S | P (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) S))} with hT
  have e : {U : QMat n | P (stabDim (act U (zeroKet n)))}
      = ⋃ S ∈ T, {U : QMat n | stabilizerLabels (act U (zeroKet n)) = S} := by
    ext U
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop, exists_eq_right', hT]
    rfl
  rw [e]
  refine MeasurableSet.biUnion (Set.to_countable _) fun S _ => ?_
  have e2 : {U : QMat n | stabilizerLabels (act U (zeroKet n)) = S}
      = ⋂ x, {U : QMat n | x ∈ stabilizerLabels (act U (zeroKet n)) ↔ x ∈ S} := by
    ext U
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.ext_iff]
  rw [e2]
  refine MeasurableSet.iInter fun x => ?_
  have hc : MeasurableSet {U : QMat n | x ∈ stabilizerLabels (act U (zeroKet n))} := by
    refine IsClosed.measurableSet ?_
    refine IsClosed.union ?_ ?_
    · exact isClosed_eq ((continuous_act_state _).comp (continuous_act_mat _))
        (continuous_act_mat _)
    · exact isClosed_eq ((continuous_act_state _).comp (continuous_act_mat _))
        (continuous_act_mat _).neg
  by_cases hx : x ∈ S
  · simpa [hx] using hc
  · simp only [hx, iff_false]
    exact hc.compl

def Good (n k : ℕ) : Set (QMat n) :=
  {U | U ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧ n ≤ stabDim (act U (zeroKet n)) + k}

lemma meas_good (n k : ℕ) : MeasurableSet (Good n k) := by
  have hu : IsClosed {U : QMat n | U ∈ Matrix.unitaryGroup (Qubits n) ℂ} := by
    have e : {U : QMat n | U ∈ Matrix.unitaryGroup (Qubits n) ℂ}
        = {U : QMat n | U * star U = 1} := by
      ext U; exact Matrix.mem_unitaryGroup_iff
    rw [e]
    exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose) continuous_const
  exact hu.measurableSet.inter (meas_stabDim n (fun d => n ≤ d + k))

lemma good_clifford {n k : ℕ} (hn : 2 ≤ n) (i : Fin n) (C : Clifford.normalizer 2)
    (b : QMat n) (hb : b ∈ Good n k) : edgeLift i C.val.val * b ∈ Good n k := by
  obtain ⟨_, h2, _, h4, _⟩ := QuantumHMMR.eq_20 n
  obtain ⟨V, hV, e⟩ := h4 hn i C
  rw [← e]
  refine ⟨mul_mem V.2 hb.1, ?_⟩
  rw [act_mul, h2 V hV]
  exact hb.2

lemma rotZ_unitary (φ : ℝ) : rotZ φ ∈ Matrix.unitaryGroup (Qubits 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  unfold rotZ
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext x
  rw [Pi.star_apply]
  split_ifs
  all_goals
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp

lemma firstWire_eq {n : ℕ} (h : 0 < n) (U : QMat 1) :
    firstWireLift n U = embedOp (k := 1) U
      ⟨fun _ => ⟨0, h⟩, fun a b _ => Subsingleton.elim a b⟩ := by
  ext x y
  simp only [firstWireLift, dif_pos h, embedOp, Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  constructor
  · intro hq a ha
    refine hq a fun e => ha ⟨0, ?_⟩
    exact Fin.ext e.symm
  · intro hq a ha
    refine hq a ?_
    rintro ⟨_, e⟩
    exact ha (by rw [← e]; rfl)

lemma embedOp_unitary {n : ℕ} {A : QMat 1} (hA : A ∈ Matrix.unitaryGroup (Qubits 1) ℂ)
    (i : Fin n) (w : Fin 1 ↪ Fin n) (hw : ∀ a, w a = i) :
    embedOp A w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  classical
  have hrange : ∀ a, a ∉ Set.range w ↔ a ≠ i := by
    intro a
    constructor
    · intro h e; exact h ⟨0, by rw [hw, e]⟩
    · rintro h ⟨b, hb⟩; exact h (by rw [← hb, hw])
  rw [Matrix.mem_unitaryGroup_iff]
  ext y z
  rw [Matrix.mul_apply]
  let f : Qubits 1 → Qubits n := fun u => Function.update y i (u 0)
  have hf : Function.Injective f := by
    intro u v h
    have := congrFun h i
    simp [f] at this
    funext a
    rw [Subsingleton.elim a 0, this]
  have hfw : ∀ u, f u ∘ w = u := by
    intro u; funext a
    simp [f, hw, Subsingleton.elim a 0]
  have hy : ∀ u a, a ∉ Set.range w → y a = f u a := by
    intro u a ha
    simp [f, Function.update_of_ne ((hrange a).1 ha)]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun a _ b _ h => hf h)]
    by_cases hyz : ∀ a, a ∉ Set.range w → y a = z a
    · have h1 : ∀ u, embedOp A w y (f u) * star (embedOp A w) (f u) z
          = A (y ∘ w) u * star A u (z ∘ w) := by
        intro u
        have h2 : ∀ a, a ∉ Set.range w → z a = f u a := fun a ha => by
          rw [← hyz a ha]; exact hy u a ha
        simp only [Matrix.star_apply, embedOp, Matrix.of_apply]
        rw [if_pos (hy u), if_pos h2, hfw]
      rw [Finset.sum_congr rfl fun u _ => h1 u, ← Matrix.mul_apply,
        Matrix.mem_unitaryGroup_iff.1 hA]
      have : y ∘ w = z ∘ w ↔ y = z := by
        constructor
        · intro h
          funext a
          by_cases ha : a = i
          · have := congrFun h 0
            simpa [hw, ha] using this
          · exact hyz a ((hrange a).2 ha)
        · rintro rfl; rfl
      simp only [Matrix.one_apply, this]
    · have hne : y ≠ z := fun h => hyz fun a _ => by rw [h]
      rw [Matrix.one_apply_ne hne]
      refine Finset.sum_eq_zero fun u _ => ?_
      have h2 : ¬ ∀ a, a ∉ Set.range w → z a = f u a := fun h => hyz fun a ha => by
        rw [h a ha]; exact hy u a ha
      simp only [Matrix.star_apply, embedOp, Matrix.of_apply]
      rw [if_neg h2, star_zero, mul_zero]
  · intro x _ hx
    have h1 : ¬ ∀ a, a ∉ Set.range w → y a = x a := by
      intro h
      apply hx
      refine Finset.mem_image.2 ⟨fun _ => x i, Finset.mem_univ _, ?_⟩
      funext a
      by_cases ha : a = i
      · subst ha; simp [f]
      · simp [f, Function.update_of_ne ha, h a ((hrange a).2 ha)]
    simp only [embedOp, Matrix.of_apply]
    rw [if_neg h1, zero_mul]

lemma good_rot {n k : ℕ} (hn : 0 < n) (φ : ℝ) (b : QMat n) (hb : b ∈ Good n k) :
    firstWireLift n (rotZ φ) * b ∈ Good n (k + 1) := by
  obtain ⟨_, _, h3, _, _⟩ := QuantumHMMR.eq_20 n
  rw [firstWire_eq hn]
  refine ⟨mul_mem (embedOp_unitary (rotZ_unitary φ) ⟨0, hn⟩ _ (fun _ => rfl)) hb.1, ?_⟩
  rw [act_mul]
  have := h3 ⟨0, hn⟩ φ (act b (zeroKet n))
  have h2 := hb.2
  omega

/-! ### The walk -/

/-- Lower bound recursion for `Pr[Bin(T, p) ≤ k]`. -/
noncomputable def R (p q : ℝ≥0∞) : ℕ → ℕ → ℝ≥0∞
  | 0, _ => 1
  | T + 1, 0 => q * R p q T 0
  | T + 1, k + 1 => q * R p q T (k + 1) + p * R p q T k

lemma meas_xi (n : ℕ) : Measurable (fun φ : ℝ => firstWireLift n (rotZ φ)) := by
  refine Continuous.measurable ?_
  have hr : Continuous rotZ := by
    refine Continuous.matrix_diagonal (continuous_pi fun x => ?_)
    split_ifs <;> fun_prop
  change Continuous (fun φ : ℝ => (fun x y : Qubits n => firstWireLift n (rotZ φ) x y))
  refine continuous_pi fun x => continuous_pi fun y => ?_
  unfold firstWireLift
  split_ifs
  · exact hr.matrix_elem _ _
  · exact continuous_const
  · exact continuous_const

instance cond_prob : IsProbabilityMeasure
    (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Ico 0 (2 * Real.pi))) := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [Real.volume_Ico]
    simp [Real.pi_pos]
  · rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top

instance xi_prob (n : ℕ) : IsProbabilityMeasure (xiLaw n) :=
  Measure.isProbabilityMeasure_map (meas_xi n).aemeasurable

lemma chi_prob {n : ℕ} (hn : 0 < n) {G : Finset (Clifford.ProjectiveGroup 2)} (hG : G.Nonempty) :
    IsProbabilityMeasure (chiLaw G n) := by
  constructor
  have hc : (G.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hG.card_pos.ne'
  unfold chiLaw
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, measure_univ,
    Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  rw [ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _), mul_one, Finset.card_univ,
    Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top _)

lemma step_bounds {n : ℕ} (hn : 2 ≤ n) {G : Finset (Clifford.ProjectiveGroup 2)} (hG : G.Nonempty)
    (m : ℕ) (ν : Measure (QMat n)) [IsProbabilityMeasure ν] (k : ℕ) :
    ENNReal.ofReal (1 - (m : ℝ)⁻¹) * ν (Good n k)
        ≤ convolve (stepLaw G n m) ν (Good n k) ∧
    ENNReal.ofReal (1 - (m : ℝ)⁻¹) * ν (Good n (k + 1)) + ENNReal.ofReal ((m : ℝ)⁻¹) * ν (Good n k)
        ≤ convolve (stepLaw G n m) ν (Good n (k + 1)) := by
  have := chi_prob (n := n) (by omega) hG
  have : IsFiniteMeasure (stepLaw G n m) := by
    unfold stepLaw
    have := Measure.smul_finite (chiLaw G n)
      (c := ENNReal.ofReal (1 - (m : ℝ)⁻¹)) ENNReal.ofReal_ne_top
    have := Measure.smul_finite (xiLaw n)
      (c := ENNReal.ofReal ((m : ℝ)⁻¹)) ENNReal.ofReal_ne_top
    infer_instance
  have expand : ∀ j, convolve (stepLaw G n m) ν (Good n j)
      = ENNReal.ofReal (1 - (m : ℝ)⁻¹) * ∫⁻ a, ν {b | a * b ∈ Good n j} ∂chiLaw G n
        + ENNReal.ofReal ((m : ℝ)⁻¹) * ∫⁻ a, ν {b | a * b ∈ Good n j} ∂xiLaw n := by
    intro j
    unfold convolve
    have hs : MeasurableSet ((fun p : QMat n × QMat n => p.1 * p.2) ⁻¹' Good n j) :=
      measurable_mulQ n (meas_good n j)
    rw [Measure.map_apply (measurable_mulQ n) (meas_good n j), Measure.prod_apply hs]
    unfold stepLaw
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    rfl
  have chi_le : ∀ (j : ℕ) (c : ℝ≥0∞),
      (∀ (i : Fin n) (C : Clifford.normalizer 2), c ≤ ν {b | edgeLift i C.val.val * b ∈ Good n j}) →
      c ≤ ∫⁻ a, ν {b | a * b ∈ Good n j} ∂chiLaw G n := by
    intro j c h
    have hc : c = ∫⁻ _, c ∂chiLaw G n := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [hc]
    unfold chiLaw
    simp only [lintegral_smul_measure, lintegral_finsetSum_measure, lintegral_dirac]
    refine mul_le_mul_right (Finset.sum_le_sum fun i _ => mul_le_mul_right
      (Finset.sum_le_sum fun g _ => h i _) _) _
  have xi_le : ∀ (j : ℕ) (c : ℝ≥0∞),
      (∀ φ : ℝ, c ≤ ν {b | firstWireLift n (rotZ φ) * b ∈ Good n j}) →
      c ≤ ∫⁻ a, ν {b | a * b ∈ Good n j} ∂xiLaw n := by
    intro j c h
    have hm : Measurable (fun a : QMat n => ν {b | a * b ∈ Good n j}) :=
      measurable_measure_prodMk_left (measurable_mulQ n (meas_good n j))
    unfold xiLaw
    rw [lintegral_map hm (meas_xi n)]
    have hc : c = ∫⁻ _, c ∂(ProbabilityTheory.cond (volume : Measure ℝ)
        (Set.Ico 0 (2 * Real.pi))) := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [hc]
    exact lintegral_mono h
  have cl : ∀ j, ν (Good n j) ≤ ∫⁻ a, ν {b | a * b ∈ Good n j} ∂chiLaw G n := fun j =>
    chi_le j _ fun i C => measure_mono fun b hb => good_clifford hn i C b hb
  constructor
  · rw [expand]
    exact le_add_right (mul_le_mul_right (cl k) _)
  · rw [expand]
    refine add_le_add (mul_le_mul_right (cl _) _) (mul_le_mul_right ?_ _)
    exact xi_le _ _ fun φ => measure_mono fun b hb => good_rot (by omega) φ b hb

lemma walk_bound {n : ℕ} (hn : 2 ≤ n) {G : Finset (Clifford.ProjectiveGroup 2)} (hG : G.Nonempty)
    (m : ℕ) (hm : 1 ≤ m) (T : ℕ) :
    IsProbabilityMeasure (steps (stepLaw G n m) T) ∧
    ∀ k, R (ENNReal.ofReal ((m : ℝ)⁻¹)) (ENNReal.ofReal (1 - (m : ℝ)⁻¹)) T k
      ≤ steps (stepLaw G n m) T (Good n k) := by
  have hstep : IsProbabilityMeasure (stepLaw G n m) := by
    have := chi_prob (n := n) (by omega) hG
    constructor
    unfold stepLaw
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    have h1 : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm)
    rw [← ENNReal.ofReal_add (by linarith) (by positivity)]
    simp
  induction T with
  | zero =>
    refine ⟨by unfold steps; infer_instance, fun k => ?_⟩
    have h1 : (1 : QMat n) ∈ Good n k := by
      refine ⟨one_mem _, ?_⟩
      have : act (1 : QMat n) (zeroKet n) = zeroKet n := by simp [act]
      rw [this, (QuantumHMMR.eq_20 n).1]
      omega
    simp [steps, R, Measure.dirac_apply_of_mem h1]
  | succ T ih =>
    obtain ⟨hp, ih⟩ := ih
    refine ⟨?_, fun k => ?_⟩
    · unfold steps convolve
      exact Measure.isProbabilityMeasure_map (measurable_mulQ n).aemeasurable
    · cases k with
      | zero =>
        refine le_trans ?_ (step_bounds hn hG m (steps (stepLaw G n m) T) 0).1
        exact mul_le_mul_right (ih 0) _
      | succ k =>
        refine le_trans ?_ (step_bounds hn hG m (steps (stepLaw G n m) T) k).2
        exact add_le_add (mul_le_mul_right (ih _) _) (mul_le_mul_right (ih _) _)

lemma R_full (p q : ℝ≥0∞) (h : q + p = 1) : ∀ T k, T ≤ k → R p q T k = 1 := by
  intro T
  induction T with
  | zero => intro k _; simp [R]
  | succ T ih =>
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [R, ih _ (by omega), ih _ (by omega), mul_one, mul_one, h]

noncomputable def S (p q : ℝ) (T k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (T.choose j : ℝ) * p ^ j * q ^ (T - j)

lemma S_rec (p q : ℝ) (T k : ℕ) : S p q (T + 1) (k + 1) = q * S p q T (k + 1) + p * S p q T k := by
  have key : ∀ j, ((T + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * q ^ (T + 1 - (j + 1))
      = q * ((T.choose (j + 1) : ℝ) * p ^ (j + 1) * q ^ (T - (j + 1)))
        + p * ((T.choose j : ℝ) * p ^ j * q ^ (T - j)) := by
    intro j
    rw [Nat.choose_succ_succ', Nat.succ_sub_succ_eq_sub]
    push_cast
    rcases lt_or_ge j T with h | h
    · have : T - j = (T - (j + 1)) + 1 := by omega
      rw [this]; ring
    · rw [Nat.choose_eq_zero_of_lt (show T < j + 1 by omega)]
      push_cast
      ring
  unfold S
  rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ' (fun j =>
    (T.choose j : ℝ) * p ^ j * q ^ (T - j)) (k + 1)]
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
  rw [pow_succ]
  ring

lemma R_eq (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ T k, R (ENNReal.ofReal p) (ENNReal.ofReal q) T k = ENNReal.ofReal (S p q T k) := by
  have hS : ∀ T k, 0 ≤ S p q T k := fun T k =>
    Finset.sum_nonneg fun j _ => by positivity
  intro T
  induction T with
  | zero =>
    intro k
    have : S p q 0 k = 1 := by
      unfold S
      rw [Finset.sum_range_succ']
      simp [Nat.choose_zero_succ]
    simp [R, this]
  | succ T ih =>
    intro k
    cases k with
    | zero =>
      have : S p q (T + 1) 0 = q * S p q T 0 := by
        simp [S, pow_succ, mul_comm]
      rw [R, ih, this, ENNReal.ofReal_mul hq]
    | succ k =>
      rw [R, ih, ih, S_rec, ENNReal.ofReal_add (mul_nonneg hq (hS _ _)) (mul_nonneg hp (hS _ _)),
        ENNReal.ofReal_mul hq, ENNReal.ofReal_mul hp]

lemma integral_lower {n : ℕ} (D : CopyTest n) (μ : Measure (QMat n)) [IsProbabilityMeasure μ]
    (k : ℕ) (s : ℝ) (hae : μ (Good n n) = 1) (hs : ENNReal.ofReal s ≤ μ (Good n k))
    (hD : ∀ ψ : EuclideanSpace ℂ (Qubits n), IsState ψ → n - k ≤ stabDim ψ →
      (5 / 8 : ℝ) ≤ D.accept ψ) :
    5 / 8 * s ≤ ∫ U, D.accept (act U (zeroKet n)) ∂μ := by
  set F : QMat n → ℝ := fun U => D.accept (act U (zeroKet n)) with hF
  have hcont : Continuous F := (continuous_accept D).comp (continuous_act_mat _)
  have hint : Integrable F μ := by
    set K : Set (QMat n) := Set.pi Set.univ (fun _ : Qubits n =>
      Set.pi Set.univ (fun _ : Qubits n => Metric.closedBall (0 : ℂ) 1)) with hK
    have hKc : IsCompact K :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hcont.continuousOn
    refine Integrable.of_bound hcont.measurable.aestronglyMeasurable C ?_
    have h1 : ∀ᵐ U ∂μ, U ∈ Good n n := by
      rw [ae_iff]
      exact (prob_compl_eq_zero_iff (meas_good n n)).2 hae
    filter_upwards [h1] with U hU
    refine hC U ?_
    intro i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entry_norm_bound_of_unitary hU.1 i j
  have h1 : (Good n k).indicator (fun _ => (5 / 8 : ℝ)) ≤ F := by
    intro U
    by_cases hU : U ∈ Good n k
    · rw [Set.indicator_of_mem hU]
      refine hD _ ?_ (by have := hU.2; omega)
      unfold IsState
      rw [act_norm_of_mem_unitaryGroup hU.1]
      simp [zeroKet, ket]
    · rw [Set.indicator_of_notMem hU]
      exact accept_nonneg _ _
  have h2 := integral_mono ((integrable_const (5 / 8 : ℝ)).indicator (meas_good n k)) hint h1
  rw [integral_indicator_const _ (meas_good n k), smul_eq_mul] at h2
  have h3 : s ≤ μ.real (Good n k) :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hs
  nlinarith

/-! ### Asymptotics -/

lemma logSq_large (β : ℝ) (hβ : 1 < β) :
    ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ logSq β n ∧ logSq β n ≤ (n : ℝ) / 12 := by
  have hl : 0 < Real.log β := Real.log_pos hβ
  have h1 : Filter.Tendsto (fun n : ℕ => logSq β n) Filter.atTop Filter.atTop := by
    unfold logSq
    exact (Filter.tendsto_pow_atTop two_ne_zero).comp
      ((Real.tendsto_logb_atTop hβ).comp tendsto_natCast_atTop_atTop)
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, Real.logb β x ^ 2 ≤ x / 12 := by
    have := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound
      (show 0 < Real.log β ^ 2 / 12 by positivity)
    filter_upwards [this, Filter.eventually_ge_atTop 0] with x hx hx0
    rw [Real.norm_of_nonneg (sq_nonneg _), id, Real.norm_of_nonneg hx0] at hx
    rw [Real.logb, div_pow, div_le_iff₀ (by positivity)]
    nlinarith
  have h3 := tendsto_natCast_atTop_atTop.eventually h2
  filter_upwards [h1.eventually_ge_atTop 4, h3] with n a b
  exact ⟨a, b⟩

end QuantumHMMR.Dev.Dist

namespace QuantumHMMR

open QuantumHMMR.Dev.Dist

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixMeasurable

theorem chk_distinguisher (β : ℝ) (hβ : 1 < β) (D' : (p : ℕ × ℕ) → CopyTest p.1)
    (hK : ∀ n h : ℕ, (D' (n, h)).K = 12 * h + 10)
    (hacc : ∀ n h : ℕ, 19 ≤ h → h ≤ n - 2 → ∀ ψ : EuclideanSpace ℂ (Qubits n), IsState ψ →
      n - h ≤ stabDim ψ → (5 / 8 : ℝ) ≤ (D' (n, h)).accept ψ)
    (hhaar : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h : ℕ, 19 ≤ h → h ≤ n - 2 →
      ∫ U, (D' (n, h)).accept (act U (zeroKet n)) ∂haarLaw n ≤ 1 / 2 + (2 : ℝ) ^ (-(c * n))) :
    (∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ((D' (n, 6 * ⌈logSq β n⌉₊)).K : ℝ) ≤ C * logSq β n) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∫ U, (D' (n, 6 * ⌈logSq β n⌉₊)).accept (act U (zeroKet n)) ∂haarLaw n ≤
        1 / 2 + (2 : ℝ) ^ (-(c₂ * n))) ∧
    ∀ G : Finset (Clifford.ProjectiveGroup 2), IsCliffordGenSet G → ∀ A : ℕ, 1 ≤ A →
      ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
        (5 / 8 : ℝ) - Real.exp (-(c₁ * logSq β n)) ≤
          ∫ U, (D' (n, 6 * ⌈logSq β n⌉₊)).accept (act U (zeroKet n))
            ∂walkLaw G n (A * n ^ 2) (3 * (A * n ^ 2) * ⌈logSq β n⌉₊) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (logSq_large β hβ)
  have hh : ∀ n ≥ max N 16, 19 ≤ 6 * ⌈logSq β n⌉₊ ∧ 6 * ⌈logSq β n⌉₊ ≤ n - 2 := by
    intro n hn
    obtain ⟨h4, h12⟩ := hN n (le_trans (le_max_left _ _) hn)
    have h16 : 16 ≤ n := le_trans (le_max_right _ _) hn
    have hc1 : (4 : ℝ) ≤ (⌈logSq β n⌉₊ : ℝ) := le_trans h4 (Nat.le_ceil _)
    have hc2 : (⌈logSq β n⌉₊ : ℝ) < logSq β n + 1 := Nat.ceil_lt_add_one (by linarith)
    have a : 4 ≤ ⌈logSq β n⌉₊ := by exact_mod_cast hc1
    refine ⟨by omega, ?_⟩
    have h16' : (16 : ℝ) ≤ n := by exact_mod_cast h16
    have : ((6 * ⌈logSq β n⌉₊ + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      linarith
    have : 6 * ⌈logSq β n⌉₊ + 2 ≤ n := by exact_mod_cast this
    omega
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨154, N, fun n hn => ?_⟩
    obtain ⟨h4, _⟩ := hN n hn
    have hc2 : (⌈logSq β n⌉₊ : ℝ) < logSq β n + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [hK]
    push_cast
    linarith
  · obtain ⟨c, hc, n₀, h⟩ := hhaar
    refine ⟨c, hc, max n₀ (max N 16), fun n hn => ?_⟩
    have := hh n (le_trans (le_max_right _ _) hn)
    exact h n (le_trans (le_max_left _ _) hn) _ this.1 this.2
  · intro G hG A hA
    have hGne : G.Nonempty := ⟨_, hG.1⟩
    obtain ⟨c, hc, htail⟩ := QuantumHMMR.eq_19.2 β hβ
    refine ⟨c, hc, max N 16, fun n hn => ?_⟩
    have h16 : 16 ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨h19, hle⟩ := hh n hn
    set l := ⌈logSq β n⌉₊ with hl
    set m := A * n ^ 2 with hm
    have hm2 : 2 ≤ m := by
      have : 1 * 16 ^ 2 ≤ A * n ^ 2 := Nat.mul_le_mul hA (Nat.pow_le_pow_left h16 2)
      omega
    set T := 3 * m * l with hT
    set p : ℝ := (m : ℝ)⁻¹ with hp
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ m))
    have hq0 : (0 : ℝ) ≤ 1 - p := by linarith
    obtain ⟨hprob, hw⟩ := walk_bound (n := n) (by omega) hGne m (by omega) T
    have hae : steps (stepLaw G n m) T (Good n n) = 1 := by
      refine le_antisymm prob_le_one ?_
      -- all of the mass lies on unitaries, and `Good n n` asks for nothing else
      have h1 := hw T
      rw [R_full _ _ (by rw [← ENNReal.ofReal_add hq0 hp0]; simp) T T le_rfl] at h1
      refine le_trans h1 (measure_mono fun U hU => ⟨hU.1, by omega⟩)
    set h := 6 * l with hhdef
    have hbin : 1 - Real.exp (-(c * logSq β n)) ≤ S p (1 - p) T h := by
      have e1 := (QuantumHMMR.eq_19.1 m T hm2).2
      have e2 := htail m n hm2
      rw [← hl, ← hT] at e2
      have total : ∑ k ∈ Finset.range (T + 1), (T.choose k : ℝ) * p ^ k * (1 - p) ^ (T - k) = 1 := by
        have h1 : p + (1 - p) = 1 := by ring
        have h2 := add_pow p (1 - p) T
        rw [h1, one_pow] at h2
        refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h2.symm
        ac_rfl
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (T + 1))
        (fun k => 2 * T < k * m)] at total
      have rest : ∑ k ∈ (Finset.range (T + 1)).filter (fun k => ¬ 2 * T < k * m),
          (T.choose k : ℝ) * p ^ k * (1 - p) ^ (T - k) ≤ S p (1 - p) T h := by
        unfold S
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
          (fun k _ _ => by positivity)
        rw [Finset.mem_filter] at hk
        rw [Finset.mem_range]
        have : k * m ≤ h * m := by
          have e : 2 * T = h * m := by rw [hT, hhdef]; ring
          omega
        have := Nat.le_of_mul_le_mul_right this (by omega)
        omega
      have := le_trans e1 e2
      linarith
    have hμ : ENNReal.ofReal (1 - Real.exp (-(c * logSq β n)))
        ≤ steps (stepLaw G n m) T (Good n h) := by
      refine le_trans (ENNReal.ofReal_le_ofReal hbin) ?_
      rw [← R_eq p (1 - p) hp0 hq0]
      exact hw h
    have := integral_lower (D' (n, h)) (steps (stepLaw G n m) T) h _ hae hμ
      (hacc n h h19 hle)
    unfold walkLaw
    have e := Real.exp_pos (-(c * logSq β n))
    linarith

end QuantumHMMR

end

theorem solution : type_of% @QuantumHMMR.chk_distinguisher := @QuantumHMMR.chk_distinguisher
