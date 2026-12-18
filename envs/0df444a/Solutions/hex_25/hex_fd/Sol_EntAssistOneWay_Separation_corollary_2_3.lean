-- Prove2me | solution 1 for EntAssistOneWay.Separation.corollary_2_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:55:33.717749+00:00
-- url     : https://prove2.me/submissions/026f3aef-820b-4e8d-95aa-fb17e379a54b

import Definitions.hex_ba.hex_d6.Def_EntAssistOneWay_Separation_Analysis

open scoped BigOperators ComplexOrder
open Classical
set_option autoImplicit false

open EntAssistOneWay.Separation

namespace C23

variable {d : ℕ}

local notation "opn" => EntAssistOneWay.Separation.spectralNorm

lemma opn_mul (M N : Matrix (Fin d) (Fin d) ℂ) : opn (M * N) ≤ opn M * opn N := by
  unfold EntAssistOneWay.Separation.spectralNorm SYKEdge.opNorm
  rw [map_mul]
  exact norm_mul_le _ _

lemma opn_one_le : opn (1 : Matrix (Fin d) (Fin d) ℂ) ≤ 1 := by
  unfold EntAssistOneWay.Separation.spectralNorm SYKEdge.opNorm
  rw [map_one]
  exact ContinuousLinearMap.norm_id_le

lemma opn_nonneg (M : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ opn M := by
  unfold EntAssistOneWay.Separation.spectralNorm SYKEdge.opNorm
  exact norm_nonneg _

lemma entry_le (M : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) : ‖M a b‖ ≤ opn M := by
  unfold EntAssistOneWay.Separation.spectralNorm SYKEdge.opNorm
  set v : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single b 1
  have hv : ‖v‖ = 1 := by simp [v]
  have h1 : ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M v)‖ ≤ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M‖ := by
    have := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M).le_opNorm v
    rw [hv, mul_one] at this; exact this
  have h2 := PiLp.norm_apply_le (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M v) a
  have h3 : (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M v).ofLp a = M a b := by
    rw [Matrix.ofLp_toEuclideanCLM]
    simp [v, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h3] at h2
  linarith

lemma trace_le (M : Matrix (Fin d) (Fin d) ℂ) : ‖M.trace‖ ≤ d * opn M := by
  unfold Matrix.trace
  calc ‖∑ a, M.diag a‖ ≤ ∑ a, ‖M.diag a‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Fin d, opn M := Finset.sum_le_sum (fun a _ => entry_le M a a)
    _ = d * opn M := by simp


/-- noncommutative list product -/
def prodL {n : ℕ} (F : Fin n → Matrix (Fin d) (Fin d) ℂ) (l : List (Fin n)) : Matrix (Fin d) (Fin d) ℂ :=
  (l.map F).prod

lemma sum_pow_eq {n : ℕ} (F : Fin n → Matrix (Fin d) (Fin d) ℂ) (p : ℕ) :
    (∑ i, F i) ^ p = ∑ v : Fin p → Fin n, prodL F (List.ofFn v) := by
  induction p with
  | zero => simp [prodL]
  | succ p ih =>
    rw [pow_succ', ih, Finset.sum_mul_sum]
    rw [← (Fin.consEquiv (fun _ : Fin (p + 1) => Fin n)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun v _ => ?_))
    simp [prodL, Fin.consEquiv, List.ofFn_succ]

lemma opn_prodL_le {n : ℕ} (F : Fin n → Matrix (Fin d) (Fin d) ℂ) (hF : ∀ i, opn (F i) ≤ 1)
    (l : List (Fin n)) : opn (prodL F l) ≤ 1 := by
  induction l with
  | nil => simp [prodL]; exact opn_one_le
  | cons i l ih =>
    simp only [prodL, List.map_cons, List.prod_cons] at ih ⊢
    calc opn (F i * (l.map F).prod) ≤ opn (F i) * opn ((l.map F).prod) := opn_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (hF i) ih (opn_nonneg _) (by norm_num)
      _ = 1 := by norm_num

lemma card_toFinset_le (p m n : ℕ) (hpm : p = 2 * m) (v : Fin p → Fin n)
    (hv : ∀ j, (List.ofFn v).count j ≠ 1) : (List.ofFn v).toFinset.card ≤ m := by
  have hsum : ∑ a ∈ (List.ofFn v).toFinset, (List.ofFn v).count a = (List.ofFn v).length := by
    have := Multiset.toFinset_sum_count_eq ((List.ofFn v) : Multiset (Fin n))
    simpa using this
  have hge : ∀ a ∈ (List.ofFn v).toFinset, 2 ≤ (List.ofFn v).count a := by
    intro a ha
    have h1 : 0 < (List.ofFn v).count a := List.count_pos_iff.mpr (List.mem_toFinset.mp ha)
    have h2 := hv a
    omega
  have h3 : 2 * (List.ofFn v).toFinset.card ≤ (List.ofFn v).length := by
    rw [← hsum]
    calc 2 * (List.ofFn v).toFinset.card = ∑ _a ∈ (List.ofFn v).toFinset, 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ (List.ofFn v).toFinset, (List.ofFn v).count a := Finset.sum_le_sum hge
  rw [List.length_ofFn] at h3
  omega

/-- counting sequences with no singleton value -/
lemma good_card_le (n p m : ℕ) (hpm : p = 2 * m) :
    (((Finset.univ : Finset (Fin p → Fin n)).filter
      (fun v => ∀ j, (List.ofFn v).count j ≠ 1)).card : ℝ) ≤ (4 * p * n : ℝ) ^ m := by
  set Good := (Finset.univ : Finset (Fin p → Fin n)).filter
      (fun v => ∀ j, (List.ofFn v).count j ≠ 1) with hGood
  rcases le_or_gt m n with hmn | hmn
  · -- m ≤ n
    have hsub : Good ⊆ (Finset.univ.powersetCard m).biUnion
        (fun S : Finset (Fin n) => Fintype.piFinset (fun _ : Fin p => S)) := by
      intro v hv
      rw [hGood, Finset.mem_filter] at hv
      have hc := card_toFinset_le p m n hpm v hv.2
      obtain ⟨S, hTS, hS⟩ := Finset.exists_superset_card_eq hc (by simpa using hmn)
      rw [Finset.mem_biUnion]
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, ?_⟩
      rw [Fintype.mem_piFinset]
      intro k
      apply hTS
      rw [List.mem_toFinset]
      exact List.mem_ofFn.mpr ⟨k, rfl⟩
    have hcard : (Good.card : ℝ) ≤ (n.choose m : ℝ) * (m : ℝ) ^ p := by
      have h12 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h3 : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          (Fintype.piFinset (fun _ : Fin p => S)).card = n.choose m * m ^ p := by
        rw [Finset.sum_congr rfl (fun S hS => by
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            (Finset.mem_powersetCard.mp hS).2])]
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
      have : Good.card ≤ n.choose m * m ^ p := h3 ▸ h12
      exact_mod_cast this
    have hch : (n.choose m : ℝ) ≤ (n : ℝ) ^ m / (m.factorial : ℝ) := Nat.choose_le_pow_div m n
    have hfact : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp m := Real.pow_div_factorial_le_exp _ (by positivity) m
    have hfpos : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have he : Real.exp (m : ℝ) ≤ 8 ^ m := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) m
    calc (Good.card : ℝ) ≤ (n.choose m : ℝ) * (m : ℝ) ^ p := hcard
      _ ≤ ((n : ℝ) ^ m / (m.factorial : ℝ)) * (m : ℝ) ^ p :=
          mul_le_mul_of_nonneg_right hch (by positivity)
      _ = (n : ℝ) ^ m * (m : ℝ) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
          rw [hpm, show 2 * m = m + m by ring, pow_add]; field_simp
      _ ≤ (n : ℝ) ^ m * (m : ℝ) ^ m * (8 : ℝ) ^ m := by
          apply mul_le_mul_of_nonneg_left (hfact.trans he) (by positivity)
      _ = (4 * p * n : ℝ) ^ m := by
          rw [hpm, ← mul_pow, ← mul_pow]; congr 1; push_cast; ring
  · -- m > n
    have h1 : (Good.card : ℝ) ≤ (n : ℝ) ^ p := by
      have : Good.card ≤ n ^ p := by
        calc Good.card ≤ (Finset.univ : Finset (Fin p → Fin n)).card := Finset.card_filter_le _ _
          _ = n ^ p := by simp
      exact_mod_cast this
    calc (Good.card : ℝ) ≤ (n : ℝ) ^ p := h1
      _ = ((n : ℝ) ^ 2) ^ m := by rw [hpm, pow_mul]
      _ ≤ (4 * p * n : ℝ) ^ m := by
          apply pow_le_pow_left₀ (by positivity)
          have : (n : ℝ) ≤ m := by exact_mod_cast hmn.le
          rw [hpm]; push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) n]


section Meas

variable {α : Type*} [MeasurableSpace α]

lemma meas_entry {F : α → Matrix (Fin d) (Fin d) ℂ} (hF : Measurable F) (a b : Fin d) :
    Measurable (fun x => F x a b) :=
  (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hF)

lemma meas_of_entry {F : α → Matrix (Fin d) (Fin d) ℂ} (h : ∀ a b, Measurable (fun x => F x a b)) :
    Measurable F := by
  rw [show Measurable F ↔ ∀ a, Measurable (fun x => F x a) from measurable_pi_iff]
  intro a
  rw [measurable_pi_iff]
  intro b
  exact h a b

lemma meas_mul {F G : α → Matrix (Fin d) (Fin d) ℂ} (hF : Measurable F) (hG : Measurable G) :
    Measurable (fun x => F x * G x) := by
  apply meas_of_entry
  intro a b
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ (fun c _ => (meas_entry hF a c).mul (meas_entry hG c b))

lemma meas_prodL {n : ℕ} {F : Fin n → α → Matrix (Fin d) (Fin d) ℂ} (hF : ∀ i, Measurable (F i))
    (l : List (Fin n)) : Measurable (fun x => prodL (fun i => F i x) l) := by
  induction l with
  | nil => simp only [prodL, List.map_nil, List.prod_nil]; exact measurable_const
  | cons i l ih =>
    simp only [prodL, List.map_cons, List.prod_cons] at ih ⊢
    exact meas_mul (hF i) ih

lemma meas_trace {F : α → Matrix (Fin d) (Fin d) ℂ} (hF : Measurable F) :
    Measurable (fun x => (F x).trace) := by
  simp only [Matrix.trace, Matrix.diag]
  exact Finset.measurable_sum _ (fun a _ => meas_entry hF a a)

end Meas


lemma prodL_congr {n : ℕ} {F F' : Fin n → Matrix (Fin d) (Fin d) ℂ} (l : List (Fin n))
    (h : ∀ i ∈ l, F i = F' i) : prodL F l = prodL F' l := by
  unfold prodL; rw [List.map_congr_left h]

section Prob

variable {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} (A : Fin n → Ω → Matrix (Fin d) (Fin d) ℂ)

lemma bound_ae (hBound : ∀ i, ∀ᵐ ω ∂μ, opn (A i ω) ≤ 1) :
    ∀ᵐ ω ∂μ, ∀ i, opn (A i ω) ≤ 1 := MeasureTheory.ae_all_iff.mpr hBound

lemma entry_prod_bound (ω : Ω) (hω : ∀ i, opn (A i ω) ≤ 1) (l : List (Fin n)) (a b : Fin d) :
    ‖prodL (fun i => A i ω) l a b‖ ≤ 1 :=
  (entry_le _ a b).trans (opn_prodL_le _ hω l)

lemma vanish (hMeas : ∀ i, Measurable (A i)) (hIndep : ProbabilityTheory.iIndepFun A μ)
    (hBound : ∀ i, ∀ᵐ ω ∂μ, opn (A i ω) ≤ 1)
    (hMean : ∀ i a b, (∫ ω, A i ω a b ∂μ) = 0) (l : List (Fin n)) (j : Fin n)
    (hj : l.count j = 1) : ∫ ω, (prodL (fun i => A i ω) l).trace ∂μ = 0 := by
  have hmem : j ∈ l := List.count_pos_iff.mp (by omega)
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hmem
  have hc := hj
  rw [List.count_append, List.count_cons_self] at hc
  have hj1 : j ∉ l1 := fun h => by have := List.count_pos_iff.mpr h; omega
  have hj2 : j ∉ l2 := fun h => by have := List.count_pos_iff.mpr h; omega
  -- pointwise decomposition
  have hpt : ∀ ω, (prodL (fun i => A i ω) (l1 ++ j :: l2)).trace =
      ∑ b, ∑ c, A j ω b c * prodL (fun i => A i ω) (l2 ++ l1) c b := by
    intro ω
    have e1 : prodL (fun i => A i ω) (l1 ++ j :: l2) =
        prodL (fun i => A i ω) l1 * (A j ω * prodL (fun i => A i ω) l2) := by
      simp [prodL, List.map_append, List.prod_append]
    have e2 : prodL (fun i => A i ω) (l2 ++ l1) =
        prodL (fun i => A i ω) l2 * prodL (fun i => A i ω) l1 := by
      simp [prodL, List.map_append, List.prod_append]
    rw [e1, Matrix.trace_mul_comm, Matrix.mul_assoc, ← e2]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp only [hpt]
  have hint : ∀ b c, MeasureTheory.Integrable
      (fun ω => A j ω b c * prodL (fun i => A i ω) (l2 ++ l1) c b) μ := by
    intro b c
    refine MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const (1 : ℝ))
      (((meas_entry (hMeas j) b c).mul (meas_entry (meas_prodL hMeas _) c b)).aestronglyMeasurable) ?_
    filter_upwards [bound_ae A hBound] with ω hω
    rw [norm_mul]
    have h1 : ‖A j ω b c‖ ≤ 1 := (entry_le _ b c).trans (hω j)
    have h2 := entry_prod_bound A ω hω (l2 ++ l1) c b
    calc ‖A j ω b c‖ * ‖prodL (fun i => A i ω) (l2 ++ l1) c b‖ ≤ 1 * 1 :=
          mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  rw [MeasureTheory.integral_finset_sum _ (fun b _ => MeasureTheory.integrable_finset_sum _
    (fun c _ => hint b c))]
  refine Finset.sum_eq_zero (fun b _ => ?_)
  rw [MeasureTheory.integral_finset_sum _ (fun c _ => hint b c)]
  refine Finset.sum_eq_zero (fun c _ => ?_)
  -- independence
  set S : Finset (Fin n) := {j} with hS
  set T : Finset (Fin n) := Finset.univ.erase j with hT
  have hdisj : Disjoint S T := by
    rw [hS, hT, Finset.disjoint_singleton_left]; exact Finset.notMem_erase j _
  have hST := hIndep.indepFun_finset S T hdisj hMeas
  set ψ : (S → Matrix (Fin d) (Fin d) ℂ) → ℂ := fun f => f ⟨j, by simp [hS]⟩ b c with hψ
  set G : (T → Matrix (Fin d) (Fin d) ℂ) → Fin n → Matrix (Fin d) (Fin d) ℂ :=
    fun f i => if h : i ∈ T then f ⟨i, h⟩ else 1 with hG
  set Φ : (T → Matrix (Fin d) (Fin d) ℂ) → ℂ := fun f => prodL (G f) (l2 ++ l1) c b with hΦ
  have hψm : Measurable ψ := meas_entry (measurable_pi_apply _) b c
  have hGm : ∀ i, Measurable (fun f => G f i) := by
    intro i
    by_cases h : i ∈ T
    · simp only [hG, dif_pos h]; exact measurable_pi_apply _
    · simp only [hG, dif_neg h]; exact measurable_const
  have hΦm : Measurable Φ := meas_entry (meas_prodL hGm _) c b
  have hind := hST.comp hψm hΦm
  have hX : (fun ω => ψ (fun i : S => A i ω)) = fun ω => A j ω b c := rfl
  have hY : (fun ω => Φ (fun i : T => A i ω)) = fun ω => prodL (fun i => A i ω) (l2 ++ l1) c b := by
    funext ω
    show prodL (G (fun i : T => A i ω)) (l2 ++ l1) c b = prodL (fun i => A i ω) (l2 ++ l1) c b
    rw [prodL_congr (l2 ++ l1) (F' := fun i => A i ω) (fun i hi => ?_)]
    have hiT : i ∈ T := by
      rw [hT, Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro hij
      rw [hij] at hi
      rcases List.mem_append.mp hi with h | h
      · exact hj2 h
      · exact hj1 h
    simp [hG, hiT]
  have hfS : Measurable (fun ω => (fun i : S => A i ω)) := measurable_pi_lambda _ (fun i => hMeas i)
  have hfT : Measurable (fun ω => (fun i : T => A i ω)) := measurable_pi_lambda _ (fun i => hMeas i)
  calc ∫ ω, A j ω b c * prodL (fun i => A i ω) (l2 ++ l1) c b ∂μ
      = ∫ ω, ψ (fun i : S => A i ω) * Φ (fun i : T => A i ω) ∂μ := by
        congr 1; funext ω; rw [congrFun hY ω]
    _ = (∫ ω, ψ (fun i : S => A i ω) ∂μ) * (∫ ω, Φ (fun i : T => A i ω) ∂μ) :=
        hind.integral_fun_mul_eq_mul_integral (hψm.comp hfS).aestronglyMeasurable
          (hΦm.comp hfT).aestronglyMeasurable
    _ = 0 := by
        rw [show (∫ ω, ψ (fun i : S => A i ω) ∂μ) = ∫ ω, A j ω b c ∂μ from rfl, hMean j b c,
          zero_mul]

end Prob


lemma trace_bound {n : ℕ} (F : Fin n → Matrix (Fin d) (Fin d) ℂ) (hF : ∀ i, opn (F i) ≤ 1)
    (l : List (Fin n)) : ‖(prodL F l).trace‖ ≤ d := by
  calc ‖(prodL F l).trace‖ ≤ d * opn (prodL F l) := trace_le _
    _ ≤ d * 1 := mul_le_mul_of_nonneg_left (opn_prodL_le F hF l) (by positivity)
    _ = d := mul_one _

end C23

/-- Corollary 2.3, p. 11, on any probability space; expectations are entrywise. -/
theorem solution (Ω : Type) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (n d : ℕ) (A : Fin n → Ω → Matrix (Fin d) (Fin d) ℂ)
    (hMeas : ∀ i, Measurable (A i))
    (hIndep : ProbabilityTheory.iIndepFun A μ)
    (hHerm : ∀ i, ∀ᵐ ω ∂μ, (A i ω).IsHermitian)
    (hBound : ∀ i, ∀ᵐ ω ∂μ, spectralNorm (A i ω) ≤ 1)
    (hMean : ∀ i a b, (∫ ω, A i ω a b ∂μ) = 0)
    (p : ℕ) (hp : Even p) (hp₂ : 2 ≤ p) :
    (∫ ω, ((∑ i, A i ω) ^ p).trace.re ∂μ) ≤
      (d : ℝ) * (4 * (p : ℝ) * n) ^ (p / 2) := by
  obtain ⟨m, hm⟩ := hp
  have hpm : p = 2 * m := by omega
  have hp2 : p / 2 = m := by omega
  rw [hp2]
  have hae := C23.bound_ae A hBound
  -- expansion
  have hpt : ∀ ω, ((∑ i, A i ω) ^ p).trace.re =
      ∑ v : Fin p → Fin n, (C23.prodL (fun i => A i ω) (List.ofFn v)).trace.re := by
    intro ω
    rw [C23.sum_pow_eq (fun i => A i ω) p, Matrix.trace_sum, Complex.re_sum]
  simp only [hpt]
  have hmeasT : ∀ v : Fin p → Fin n, Measurable (fun ω => (C23.prodL (fun i => A i ω) (List.ofFn v)).trace) :=
    fun v => C23.meas_trace (C23.meas_prodL hMeas _)
  have hintC : ∀ v : Fin p → Fin n, MeasureTheory.Integrable
      (fun ω => (C23.prodL (fun i => A i ω) (List.ofFn v)).trace) μ := by
    intro v
    refine MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const (d : ℝ))
      (hmeasT v).aestronglyMeasurable ?_
    filter_upwards [hae] with ω hω
    exact C23.trace_bound _ hω _
  have hintR : ∀ v : Fin p → Fin n, MeasureTheory.Integrable
      (fun ω => (C23.prodL (fun i => A i ω) (List.ofFn v)).trace.re) μ := fun v => (hintC v).re
  rw [MeasureTheory.integral_finset_sum _ (fun v _ => hintR v)]
  have hterm : ∀ v : Fin p → Fin n,
      ∫ ω, (C23.prodL (fun i => A i ω) (List.ofFn v)).trace.re ∂μ ≤
        if (∀ j, (List.ofFn v).count j ≠ 1) then (d : ℝ) else 0 := by
    intro v
    split_ifs with hgood
    · calc ∫ ω, (C23.prodL (fun i => A i ω) (List.ofFn v)).trace.re ∂μ ≤ ∫ _ω, (d : ℝ) ∂μ := by
            apply MeasureTheory.integral_mono_ae (hintR v) (MeasureTheory.integrable_const _)
            filter_upwards [hae] with ω hω
            exact (Complex.re_le_norm _).trans (C23.trace_bound _ hω _)
        _ = d := by simp
    · push Not at hgood
      obtain ⟨j, hj⟩ := hgood
      have h0 := C23.vanish A hMeas hIndep hBound hMean (List.ofFn v) j hj
      have := Complex.reCLM.integral_comp_comm (hintC v)
      simp only [Complex.reCLM_apply] at this
      rw [this, h0, Complex.zero_re]
  calc ∑ v : Fin p → Fin n, ∫ ω, (C23.prodL (fun i => A i ω) (List.ofFn v)).trace.re ∂μ
      ≤ ∑ v : Fin p → Fin n, (if (∀ j, (List.ofFn v).count j ≠ 1) then (d : ℝ) else 0) :=
        Finset.sum_le_sum (fun v _ => hterm v)
    _ = (d : ℝ) * (((Finset.univ : Finset (Fin p → Fin n)).filter
          (fun v => ∀ j, (List.ofFn v).count j ≠ 1)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ (d : ℝ) * (4 * (p : ℝ) * n) ^ m :=
        mul_le_mul_of_nonneg_left (C23.good_card_le n p m hpm) (by positivity)
