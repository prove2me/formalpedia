-- Prove2me | solution 1 for DeepQOperator.eq_47
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T05:57:32.604192+00:00
-- url     : https://prove2.me/submissions/2f15d80e-f661-4f8a-9ea3-1ade591c4f42

import Mathlib
import Definitions.hex_a6.hex_45.Def_DeepQOperator_Family
import Definitions.hex_c3.hex_7d.Def_DeepQOperator_Quantizer
import Definitions.hex_88.hex_99.Def_DeepQOperator_ReplyProtocol
import Definitions.hex_7c.hex_1a.Def_DeepQOperator_Sampling

open MeasureTheory ProbabilityTheory

namespace Sol_DQ_eq_47
open DeepQOperator

lemma walsh_abs (r i : ℕ) (v : Fin (2 ^ r)) : |walsh r i v| = 1 := by
  unfold walsh; simp

instance (m : ℕ) : DiscreteMeasurableSpace (Fin sampleSize → Addr m) := inferInstance

lemma uniform_pi (m : ℕ) :
    (uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) =
      Measure.pi (fun _ : Fin sampleSize => uniformOn (Set.univ : Set (Addr m))) := by
  rw [Measure.ext_iff_singleton]
  intro a
  rw [Measure.pi_singleton]
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_one, mul_one]
  push_cast
  rw [ENNReal.inv_pow]

lemma integral_uniform (m : ℕ) (f : Addr m → ℝ) :
    ∫ x, f x ∂(uniformOn (Set.univ : Set (Addr m))) = (∑ x, f x) / (nn m : ℝ) := by
  rw [integral_fintype Integrable.of_finite]
  simp only [measureReal_def, uniformOn_univ, Measure.count_singleton, smul_eq_mul,
    Fintype.card_fin]
  rw [Finset.sum_div, Finset.sum_congr rfl]
  intro x _
  rw [ENNReal.toReal_div]; simp; ring


instance addrNonempty (m : ℕ) : Nonempty (Addr m) := ⟨⟨0, Nat.two_pow_pos _⟩⟩

instance probU (m : ℕ) : IsProbabilityMeasure (uniformOn (Set.univ : Set (Addr m))) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- the summand `f(x) = c_i(x) a_x` -/
noncomputable def fS (m : ℕ) (θ : Coord m → ℝ) (i : Fin m) (x : Addr m) : ℝ :=
  walsh (rr m) i x * θ (Sum.inl x)

lemma fS_sq_le (m : ℕ) (θ : Coord m → ℝ)
    (ha : ∀ v : Addr m, θ (Sum.inl v) ∈ Set.Icc (-1 : ℝ) 1) (i : Fin m) (x : Addr m) :
    fS m θ i x ^ 2 ≤ 1 := by
  have h1 : |fS m θ i x| ≤ 1 := by
    unfold fS; rw [abs_mul, walsh_abs, one_mul]; exact abs_le.2 (ha x)
  have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  simpa using this

lemma expect_k (m : ℕ) (θ : Coord m → ℝ) (i : Fin m) (k : Fin sampleSize) (g : ℝ → ℝ) :
    ∫ V, g (fS m θ i (V k)) ∂(uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) =
      (∑ x, g (fS m θ i x)) / (nn m : ℝ) := by
  rw [uniform_pi, integral_comp_eval (μ := fun _ : Fin sampleSize => uniformOn (Set.univ : Set (Addr m))) (i := k) (f := fun x => g (fS m θ i x))
    (Measurable.of_discrete.aestronglyMeasurable), integral_uniform]

lemma bScore_eq (m : ℕ) (θ : Coord m → ℝ) (i : Fin m) :
    bScore m i θ = (∑ x, fS m θ i x) / (nn m : ℝ) / 2 := by
  unfold bScore fS; rw [div_div, mul_comm (2:ℝ)]

lemma sampleMean_eq (m : ℕ) (θ : Coord m → ℝ) (i : Fin m) (V : Fin sampleSize → Addr m) :
    sampleMean i V (fun w => θ (Sum.inl w)) =
      (1 / 2048 : ℝ) * ∑ k, fS m θ i (V k) := by
  unfold sampleMean fS; norm_num

theorem main (m : ℕ) (θ : Coord m → ℝ)
    (ha : ∀ v : Addr m, θ (Sum.inl v) ∈ Set.Icc (-1 : ℝ) 1) (i : Fin m) :
    (∀ k : Fin sampleSize,
      ∫ V, walsh (rr m) i (V k) * θ (Sum.inl (V k)) / 2
        ∂(ProbabilityTheory.uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) =
        bScore m i θ) ∧
    ∫ V, sampleMean i V (fun w => θ (Sum.inl w))
        ∂(ProbabilityTheory.uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) = bScore m i θ ∧
    ProbabilityTheory.variance (fun V => sampleMean i V (fun w => θ (Sum.inl w)))
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) ≤
      1 / (4 * (sampleSize : ℝ)) ∧
    1 / (4 * (sampleSize : ℝ)) = 1 / 4096 ∧
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin sampleSize → Addr m)))
        {V | 3 / 64 < |sampleMean i V (fun w => θ (Sum.inl w)) - bScore m i θ|} ≤
      ENNReal.ofReal (1 / 9) := by
  set μ := (ProbabilityTheory.uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) with hμ
  have : IsProbabilityMeasure μ := by rw [hμ, uniform_pi]; infer_instance
  have hE1 : ∀ k : Fin sampleSize,
      ∫ V, walsh (rr m) i (V k) * θ (Sum.inl (V k)) / 2 ∂μ = bScore m i θ := by
    intro k
    have := expect_k m θ i k (fun t => t / 2)
    rw [show (fun V : Fin sampleSize → Addr m => walsh (rr m) i (V k) * θ (Sum.inl (V k)) / 2)
      = fun V => fS m θ i (V k) / 2 from rfl, this, bScore_eq, ← Finset.sum_div]
    ring
  have hE2 : ∫ V, sampleMean i V (fun w => θ (Sum.inl w)) ∂μ = bScore m i θ := by
    simp_rw [sampleMean_eq]
    rw [integral_const_mul, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    have : ∀ k : Fin sampleSize, ∫ V, fS m θ i (V k) ∂μ = (∑ x, fS m θ i x) / (nn m : ℝ) :=
      fun k => expect_k m θ i k id
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, bScore_eq]
    simp; ring
  have hV : ProbabilityTheory.variance (fun V => sampleMean i V (fun w => θ (Sum.inl w))) μ ≤
      1 / 4096 := by
    simp_rw [sampleMean_eq]
    rw [variance_const_mul]
    have hsum : (fun V : Fin sampleSize → Addr m => ∑ k, fS m θ i (V k)) =
        ∑ k : Fin sampleSize, (fun V : Fin sampleSize → Addr m => fS m θ i (V k)) := by
      ext V; simp
    rw [hsum, IndepFun.variance_sum (fun _ _ => MemLp.of_discrete)]
    · have hb : ∀ k : Fin sampleSize,
          variance (fun V : Fin sampleSize → Addr m => fS m θ i (V k)) μ ≤ 1 := by
        intro k
        refine (variance_le_expectation_sq Measurable.of_discrete.aestronglyMeasurable).trans ?_
        have := expect_k m θ i k (fun t => t ^ 2)
        rw [show ((fun V : Fin sampleSize → Addr m => fS m θ i (V k)) ^ 2) =
          fun V => fS m θ i (V k) ^ 2 from rfl, this]
        rw [div_le_one (by positivity)]
        calc ∑ x, fS m θ i x ^ 2 ≤ ∑ _x : Addr m, (1 : ℝ) :=
              Finset.sum_le_sum fun x _ => fS_sq_le m θ ha i x
          _ = (nn m : ℝ) := by simp
      calc (1 / 2048 : ℝ) ^ 2 * ∑ k, variance (fun V => fS m θ i (V k)) μ
          ≤ (1 / 2048 : ℝ) ^ 2 * ∑ _k : Fin sampleSize, (1 : ℝ) := by
            gcongr with k; exact hb k
        _ = 1 / 4096 := by simp; norm_num
    · intro k _ l _ hkl
      have hind := iIndepFun_pi (μ := fun _ : Fin sampleSize => uniformOn (Set.univ : Set (Addr m)))
        (X := fun _ => fS m θ i) (fun _ => Measurable.of_discrete.aemeasurable)
      rw [hμ, uniform_pi]
      exact hind.indepFun hkl
  refine ⟨hE1, hE2, ?_, by norm_num, ?_⟩
  · refine hV.trans (le_of_eq ?_); norm_num
  · calc μ {V | 3 / 64 < |sampleMean i V (fun w => θ (Sum.inl w)) - bScore m i θ|}
        ≤ μ {V | 3 / 64 ≤ |sampleMean i V (fun w => θ (Sum.inl w)) - μ[fun V =>
            sampleMean i V (fun w => θ (Sum.inl w))]|} := by
          apply measure_mono; intro V hV'; simp only [Set.mem_ofPred_eq] at hV' ⊢
          rw [hE2]; exact hV'.le
      _ ≤ ENNReal.ofReal (variance (fun V => sampleMean i V (fun w => θ (Sum.inl w))) μ /
            (3 / 64) ^ 2) := meas_ge_le_variance_div_sq MemLp.of_discrete (by norm_num)
      _ ≤ ENNReal.ofReal (1 / 9) := by
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ (by norm_num)]
          linarith


/-! ## Order statistics of the odd median -/

noncomputable def srt {R : ℕ} (x : Fin R → ℝ) : List ℝ :=
  (List.ofFn x).mergeSort (fun a b => decide (a ≤ b))

lemma srt_len {R : ℕ} (x : Fin R → ℝ) : (srt x).length = R := by simp [srt]

lemma srt_pw {R : ℕ} (x : Fin R → ℝ) : (srt x).Pairwise (fun a b => decide (a ≤ b) = true) :=
  List.pairwise_mergeSort (fun a b c hab hbc => by simp at *; linarith)
    (fun a b => by simpa using le_total a b) _

lemma med_eq {R : ℕ} (x : Fin R → ℝ) (h : R / 2 < R) :
    oddMedian x = (srt x)[R / 2]'(by rw [srt_len]; exact h) := by
  unfold oddMedian
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
  rfl

lemma cnt_eq {R : ℕ} (x : Fin R → ℝ) (p : ℝ → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun t => p (x t))).card = (srt x).countP (fun a => decide (p a)) := by
  rw [srt, (List.mergeSort_perm _ _).countP_eq, List.ofFn_eq_map, List.countP_map, Fin.univ_def]
  simp [Finset.filter, List.countP_eq_length_filter, Function.comp_def]

lemma count_le {R : ℕ} (x : Fin R → ℝ) (h : R / 2 < R) :
    R / 2 + 1 ≤ (Finset.univ.filter (fun t => x t ≤ oddMedian x)).card := by
  rw [cnt_eq x (fun a => a ≤ oddMedian x)]
  have hL := srt_len x
  have hpw := srt_pw x
  have hall : ∀ a ∈ (srt x).take (R / 2 + 1), a ≤ oddMedian x := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    rw [List.getElem_take, med_eq x h]
    simp only [List.length_take] at hj
    rcases lt_or_eq_of_le (show j ≤ R / 2 by omega) with hlt | heq
    · have := List.pairwise_iff_getElem.1 hpw j (R / 2) (by omega) (by omega) hlt
      simpa using this
    · subst heq; exact le_refl _
  calc R / 2 + 1 = ((srt x).take (R / 2 + 1)).countP (fun a => decide (a ≤ oddMedian x)) := by
        rw [List.countP_eq_length.2 (fun a ha => by simpa using hall a ha), List.length_take]
        omega
    _ ≤ _ := (List.take_sublist _ _).countP_le

lemma count_ge {R : ℕ} (x : Fin R → ℝ) (h : R / 2 < R) :
    R - R / 2 ≤ (Finset.univ.filter (fun t => oddMedian x ≤ x t)).card := by
  rw [cnt_eq x (fun a => oddMedian x ≤ a)]
  have hL := srt_len x
  have hpw := srt_pw x
  have hall : ∀ a ∈ (srt x).drop (R / 2), oddMedian x ≤ a := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    rw [List.getElem_drop, med_eq x h]
    simp only [List.length_drop] at hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp
    · have := List.pairwise_iff_getElem.1 hpw (R / 2) (R / 2 + j) (by omega) (by omega) (by omega)
      simpa using this
  calc R - R / 2 = ((srt x).drop (R / 2)).countP (fun a => decide (oddMedian x ≤ a)) := by
        rw [List.countP_eq_length.2 (fun a ha => by simpa using hall a ha), List.length_drop]
        omega
    _ ≤ _ := (List.drop_sublist _ _).countP_le

lemma med_le {R : ℕ} (hR : 0 < R) (x y : Fin R → ℝ) (ρ : ℝ) (h : ∀ t, |x t - y t| ≤ ρ) :
    oddMedian x ≤ oddMedian y + ρ := by
  by_contra hc
  push Not at hc
  have hk : R / 2 < R := by omega
  have hA := count_ge x hk
  have hB := count_le y hk
  have hdis : Disjoint (Finset.univ.filter (fun t => oddMedian x ≤ x t))
      (Finset.univ.filter (fun t => y t ≤ oddMedian y)) := by
    rw [Finset.disjoint_filter]
    intro t _ h1 h2
    have := (abs_le.1 (h t)).2
    linarith
  have := Finset.card_union_of_disjoint hdis
  have := Finset.card_le_univ (Finset.univ.filter (fun t => oddMedian x ≤ x t) ∪
      Finset.univ.filter (fun t => y t ≤ oddMedian y))
  simp only [Fintype.card_fin] at this
  omega

theorem med_lip {R : ℕ} (hR : Odd R) (x y : Fin R → ℝ) (ρ : ℝ) (h : ∀ t, |x t - y t| ≤ ρ) :
    |oddMedian x - oddMedian y| ≤ ρ := by
  have hR0 : 0 < R := hR.pos
  rw [abs_sub_le_iff]
  constructor
  · linarith [med_le hR0 x y ρ h]
  · linarith [med_le hR0 y x ρ (fun t => by rw [abs_sub_comm]; exact h t)]

lemma med_bad {R : ℕ} (hR : Odd R) (x : Fin R → ℝ) (b c : ℝ) (hc : c < |oddMedian x - b|) :
    R / 2 + 1 ≤ (Finset.univ.filter (fun t => c < |x t - b|)).card := by
  have hk : R / 2 < R := by have := hR.pos; omega
  obtain ⟨r, rfl⟩ := hR
  rcases lt_abs.1 hc with h1 | h1
  · refine le_trans ?_ (le_trans (count_ge x hk) (Finset.card_le_card ?_))
    · omega
    · intro t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro ht; rw [lt_abs]; left; linarith
  · refine le_trans (count_le x hk) (Finset.card_le_card ?_)
    intro t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro ht; rw [lt_abs]; right; linarith

/-! ## The five-bit quantizer -/

lemma q5 (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |qRound 5 x - x| ≤ 1 / 32 := by
  obtain ⟨hx1, hx2⟩ := hx
  unfold qRound recon jEnc
  have h16 : (2 : ℝ) ^ (5 - 1) = 16 := by norm_num
  rw [h16]
  have hf1 := Int.floor_le (16 * (x + 1))
  have hf2 := Int.lt_floor_add_one (16 * (x + 1))
  have h0 : 0 ≤ ⌊16 * (x + 1)⌋ := Int.floor_nonneg.2 (by linarith)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  rw [hn] at hf1 hf2 ⊢
  simp only [Int.toNat_natCast, Int.cast_natCast] at hf1 hf2 ⊢
  have hn32 : (n : ℝ) ≤ 32 := by linarith
  rw [abs_le]
  rcases le_or_gt n 31 with h | h
  · rw [Nat.min_eq_right (by norm_num; omega)]
    constructor <;> norm_num <;> linarith
  · have hn' : n = 32 := by
      have : n ≤ 32 := by exact_mod_cast hn32
      omega
    subst hn'
    rw [Nat.min_eq_left (by norm_num)]
    norm_num at hf1 ⊢
    constructor <;> linarith

lemma part2 (m : ℕ) (θ : Coord m → ℝ) (ha : ∀ v : Addr m, θ (Sum.inl v) ∈ Set.Icc (-1 : ℝ) 1)
    (V : Fin sampleSize → Addr m) (i : Fin m) :
    |sampleMean i V (fun w => qRound 5 (θ (Sum.inl w))) - sampleMean i V (fun w => θ (Sum.inl w))|
      ≤ 1 / 64 := by
  unfold sampleMean
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
  have hs : |∑ k, (walsh (rr m) i (V k) * qRound 5 (θ (Sum.inl (V k))) -
      walsh (rr m) i (V k) * θ (Sum.inl (V k)))| ≤ ∑ _k : Fin sampleSize, (1 / 32 : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← mul_sub, abs_mul, walsh_abs, one_mul]
    exact q5 _ (ha _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs
  rw [abs_of_pos (by norm_num)]
  calc _ ≤ (1 / (2 * (sampleSize : ℝ))) * ((1024 : ℕ) • (1 / 32 : ℝ)) := by gcongr
    _ = 1 / 64 := by norm_num

/-! ## Repetitions -/

instance (m : ℕ) : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

lemma seed_pi (m R : ℕ) :
    samplingSeedLaw m R =
      Measure.pi (fun _ : Fin R => uniformOn (Set.univ : Set (Fin sampleSize → Addr m))) := by
  unfold samplingSeedLaw
  rw [Measure.ext_iff_singleton]
  intro a
  rw [Measure.pi_singleton]
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_one, mul_one]
  push_cast
  rw [ENNReal.inv_pow]

lemma real_bound (L : ℕ) :
    (2 : ℝ) ^ (2 * L + 1) * (1 / 9) ^ (L + 1) ≤ (2 : ℝ) ^ (-((2 * L + 1 : ℕ) : ℝ) / 2) := by
  have e : (-((2 * L + 1 : ℕ) : ℝ) / 2) = -(L : ℝ) + (-1 / 2) := by push_cast; ring
  rw [e, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have h12 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-1 / 2 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show (-1 : ℝ) ≤ -1 / 2 by norm_num)
    rw [Real.rpow_neg_one] at this; simpa using this
  have hp : (0 : ℝ) < 2 ^ L := by positivity
  have h89 : (8 : ℝ) ^ L ≤ 9 ^ L := pow_le_pow_left₀ (by norm_num) (by norm_num) L
  have ha3 : ((2 : ℝ) ^ L) ^ 3 = 8 ^ L := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h9 : (0 : ℝ) < 9 ^ L := by positivity
  calc (2 : ℝ) ^ (2 * L + 1) * (1 / 9) ^ (L + 1) = 2 * (2 ^ L) ^ 2 / (9 * 9 ^ L) := by
        rw [pow_succ, pow_mul', one_div_pow, pow_succ (9:ℝ)]; field_simp
    _ ≤ (2 ^ L)⁻¹ * (1 / 2) := by
        rw [div_le_iff₀ (by positivity)]
        field_simp
        nlinarith
    _ ≤ _ := by gcongr

theorem part1 (m L : ℕ) (θ : Coord m → ℝ) (ha : ∀ v : Addr m, θ (Sum.inl v) ∈ Set.Icc (-1 : ℝ) 1)
    (i : Fin m) :
    samplingSeedLaw m (2 * L + 1)
        {ω | 3 / 64 < |oddMedian (fun t => sampleMean i (ω t) (fun w => θ (Sum.inl w))) -
          bScore m i θ|} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-((2 * L + 1 : ℕ) : ℝ) / 2)) := by
  set B : Set (Fin sampleSize → Addr m) :=
    {V | 3 / 64 < |sampleMean i V (fun w => θ (Sum.inl w)) - bScore m i θ|} with hB
  have hμB : uniformOn (Set.univ : Set (Fin sampleSize → Addr m)) B ≤ ENNReal.ofReal (1 / 9) :=
    (main m θ ha i).2.2.2.2
  set 𝒮 := (Finset.univ : Finset (Finset (Fin (2 * L + 1)))).filter (fun S => L + 1 ≤ S.card)
  have hsub : {ω : Fin (2 * L + 1) → Fin sampleSize → Addr m |
      3 / 64 < |oddMedian (fun t => sampleMean i (ω t) (fun w => θ (Sum.inl w))) - bScore m i θ|} ⊆
      ⋃ S ∈ 𝒮, {ω | ∀ t ∈ S, ω t ∈ B} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    have := med_bad (odd_two_mul_add_one L) _ _ _ hω
    rw [show (2 * L + 1) / 2 = L by omega] at this
    simp only [Set.mem_iUnion]
    refine ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩, ?_⟩
    intro t ht
    simpa [hB] using ht
  have hone : ∀ S : Finset (Fin (2 * L + 1)), S ∈ 𝒮 →
      samplingSeedLaw m (2 * L + 1) {ω | ∀ t ∈ S, ω t ∈ B} ≤ ENNReal.ofReal (1 / 9) ^ (L + 1) := by
    intro S hS
    have hS' := (Finset.mem_filter.1 hS).2
    have hset : {ω : Fin (2 * L + 1) → Fin sampleSize → Addr m | ∀ t ∈ S, ω t ∈ B} =
        Set.univ.pi (fun t => if t ∈ S then B else Set.univ) := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_imp_iff]
      constructor
      · intro h t; split_ifs with ht
        · exact h t ht
        · trivial
      · intro h t ht; simpa [ht] using h t
    rw [hset, seed_pi, Measure.pi_pi]
    calc ∏ t, uniformOn (Set.univ : Set (Fin sampleSize → Addr m)) (if t ∈ S then B else Set.univ)
        ≤ ∏ t : Fin (2 * L + 1), (if t ∈ S then ENNReal.ofReal (1 / 9) else 1) := by
          refine Finset.prod_le_prod' fun t _ => ?_
          split_ifs
          · exact hμB
          · exact prob_le_one
      _ = ENNReal.ofReal (1 / 9) ^ S.card := by
          rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
      _ ≤ ENNReal.ofReal (1 / 9) ^ (L + 1) :=
          pow_le_pow_right_of_le_one' (by rw [ENNReal.ofReal_le_one]; norm_num) hS'
  calc _ ≤ samplingSeedLaw m (2 * L + 1) (⋃ S ∈ 𝒮, {ω | ∀ t ∈ S, ω t ∈ B}) := measure_mono hsub
    _ ≤ ∑ S ∈ 𝒮, samplingSeedLaw m (2 * L + 1) {ω | ∀ t ∈ S, ω t ∈ B} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _S ∈ 𝒮, ENNReal.ofReal (1 / 9) ^ (L + 1) := Finset.sum_le_sum hone
    _ = (𝒮.card : ENNReal) * ENNReal.ofReal (1 / 9) ^ (L + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 ^ (2 * L + 1) : ℕ) : ENNReal) * ENNReal.ofReal (1 / 9) ^ (L + 1) := by
        gcongr
        calc 𝒮.card ≤ (Finset.univ : Finset (Finset (Fin (2 * L + 1)))).card :=
              Finset.card_filter_le _ _
          _ = 2 ^ (2 * L + 1) := by simp
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * L + 1) * (1 / 9) ^ (L + 1)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_pow (by norm_num)]
        norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal (real_bound L)

lemma part1b (m : ℕ) (hm : 2 ≤ m) (δ : ℝ) (hδ0 : 0 < δ) :
    (2 : ℝ) ^ (-((2 * ⌈Real.logb 2 ((m : ℝ) / δ)⌉₊ + 1 : ℕ) : ℝ) / 2) ≤ δ / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hpos : (0 : ℝ) < m / δ := by positivity
  have hc := Nat.le_ceil (Real.logb 2 ((m : ℝ) / δ))
  calc (2 : ℝ) ^ (-((2 * ⌈Real.logb 2 ((m : ℝ) / δ)⌉₊ + 1 : ℕ) : ℝ) / 2)
      ≤ (2 : ℝ) ^ (-Real.logb 2 ((m : ℝ) / δ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast; linarith
    _ = δ / m := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hpos, inv_div]

theorem part4 (m L : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hm0 : 0 < m) (θ : Coord m → ℝ)
    (ha : ∀ v : Addr m, θ (Sum.inl v) ∈ Set.Icc (-1 : ℝ) 1)
    (hc : (2 : ℝ) ^ (-((2 * L + 1 : ℕ) : ℝ) / 2) ≤ δ / m) :
    ENNReal.ofReal (1 - δ) ≤
      samplingSeedLaw m (2 * L + 1)
        {ω | ∀ i : Fin m,
          |oddMedian (fun t => sampleMean i (ω t) (fun w => qRound 5 (θ (Sum.inl w)))) -
            bScore m i θ| ≤ 1 / 16} := by
  set μ := samplingSeedLaw m (2 * L + 1)
  have : IsProbabilityMeasure μ := by simp only [μ]; rw [seed_pi]; infer_instance
  set G := {ω : Fin (2 * L + 1) → Fin sampleSize → Addr m | ∀ i : Fin m,
          |oddMedian (fun t => sampleMean i (ω t) (fun w => qRound 5 (θ (Sum.inl w)))) -
            bScore m i θ| ≤ 1 / 16}
  set Bad := fun i : Fin m => {ω : Fin (2 * L + 1) → Fin sampleSize → Addr m |
      3 / 64 < |oddMedian (fun t => sampleMean i (ω t) (fun w => θ (Sum.inl w))) - bScore m i θ|}
  have hsub : Gᶜ ⊆ ⋃ i, Bad i := by
    intro ω hω
    simp only [G, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le] at hω
    obtain ⟨i, hi⟩ := hω
    simp only [Set.mem_iUnion, Bad, Set.mem_setOf_eq]
    refine ⟨i, ?_⟩
    have hl := med_lip (odd_two_mul_add_one L)
      (fun t => sampleMean i (ω t) (fun w => qRound 5 (θ (Sum.inl w))))
      (fun t => sampleMean i (ω t) (fun w => θ (Sum.inl w))) (1 / 64)
      (fun t => part2 m θ ha (ω t) i)
    have := abs_sub_le (oddMedian (fun t => sampleMean i (ω t) (fun w => qRound 5 (θ (Sum.inl w)))))
      (oddMedian (fun t => sampleMean i (ω t) (fun w => θ (Sum.inl w)))) (bScore m i θ)
    linarith
  have hGc : μ Gᶜ ≤ ENNReal.ofReal δ := by
    calc μ Gᶜ ≤ μ (⋃ i, Bad i) := measure_mono hsub
      _ ≤ ∑ i, μ (Bad i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin m, ENNReal.ofReal ((2 : ℝ) ^ (-((2 * L + 1 : ℕ) : ℝ) / 2)) :=
          Finset.sum_le_sum fun i _ => part1 m L θ ha i
      _ = ENNReal.ofReal (m * (2 : ℝ) ^ (-((2 * L + 1 : ℕ) : ℝ) / 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal δ := by
          apply ENNReal.ofReal_le_ofReal
          have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
          calc (m : ℝ) * _ ≤ m * (δ / m) := by gcongr
            _ = δ := by field_simp
  have hG : μ G = 1 - μ Gᶜ := by
    rw [prob_compl_eq_one_sub MeasurableSet.of_discrete, ENNReal.sub_sub_cancel ENNReal.one_ne_top
      prob_le_one]
  rw [hG, ENNReal.ofReal_sub _ hδ0.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hGc 1

end Sol_DQ_eq_47

open MeasureTheory DeepQOperator in
theorem solution (m : ℕ) (hm : 2 ≤ m) (δ : ℝ) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 2)
    (θ : Coord m → ℝ) (ha : ∀ v : Addr m, θ (Sum.inl v) ∈ Set.Icc (-1 : ℝ) 1) :
    (∀ i : Fin m,
      samplingSeedLaw m (2 * ⌈Real.logb 2 ((m : ℝ) / δ)⌉₊ + 1)
          {ω | 3 / 64 < |oddMedian (fun t => sampleMean i (ω t) (fun w => θ (Sum.inl w))) -
            bScore m i θ|} ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-((2 * ⌈Real.logb 2 ((m : ℝ) / δ)⌉₊ + 1 : ℕ) : ℝ) / 2))) ∧
    (2 : ℝ) ^ (-((2 * ⌈Real.logb 2 ((m : ℝ) / δ)⌉₊ + 1 : ℕ) : ℝ) / 2) ≤ δ / m ∧
    (∀ (ω : Fin (2 * ⌈Real.logb 2 ((m : ℝ) / δ)⌉₊ + 1) → Fin sampleSize → Addr m) t (i : Fin m),
      |sampleMean i (ω t) (fun w => qRound 5 (θ (Sum.inl w))) -
        sampleMean i (ω t) (fun w => θ (Sum.inl w))| ≤ 1 / 64) ∧
    (∀ (R : ℕ), Odd R → ∀ (x y : Fin R → ℝ) (ρ : ℝ), (∀ t, |x t - y t| ≤ ρ) →
      |oddMedian x - oddMedian y| ≤ ρ) ∧
    ENNReal.ofReal (1 - δ) ≤
      samplingSeedLaw m (2 * ⌈Real.logb 2 ((m : ℝ) / δ)⌉₊ + 1)
        {ω | ∀ i : Fin m,
          |oddMedian (fun t => sampleMean i (ω t) (fun w => qRound 5 (θ (Sum.inl w)))) -
            bScore m i θ| ≤ 1 / 16} :=
  ⟨fun i => Sol_DQ_eq_47.part1 m _ θ ha i, Sol_DQ_eq_47.part1b m hm δ hδ0,
    fun ω t i => Sol_DQ_eq_47.part2 m θ ha (ω t) i,
    fun _ hR x y ρ h => Sol_DQ_eq_47.med_lip hR x y ρ h,
    Sol_DQ_eq_47.part4 m _ δ hδ0 (by omega) θ ha (Sol_DQ_eq_47.part1b m hm δ hδ0)⟩
