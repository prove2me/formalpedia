-- Prove2me | solution 1 for AutobidSPPE.Supplement.theorem_3_19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:06:56.775077+00:00
-- url     : https://prove2.me/submissions/92f9f900-d68a-4e0c-ada6-f50fa65948b6

import Mathlib
import Definitions.hex_d8.hex_ca.Def_AutobidSPPE_Supplement_IsBayesianSPTE
import Definitions.hex_a4.hex_d2.Def_AutobidSPPE_Supplement_residualT
import Definitions.hex_a2.hex_3a.Def_AutobidSPPE_Supplement_iterateT
import Definitions.hex_9c.hex_e2.Def_AutobidSPPE_Supplement_coefT
open MeasureTheory ProbabilityTheory

namespace AutobidSPPE.T319
open AutobidSPPE AutobidSPPE.Supplement

variable {n : ℕ}

lemma pw_update_mem (α : Fin n → ℝ) (i : Fin n) (a : ℝ) (P : Finset (Fin n)) (hi : i ∈ P) :
    partWeight (Function.update α i a) P = a * partWeight (Function.update α i 1) P := by
  unfold partWeight
  have hc : i ∉ Pᶜ := by simpa using hi
  have e : ∀ b : ℝ, ∏ k ∈ Pᶜ, (1 - Function.update α i b k) = ∏ k ∈ Pᶜ, (1 - α k) :=
    fun b => Finset.prod_congr rfl (fun k hk => by
      rw [Function.update_of_ne (by rintro rfl; exact hc hk)])
  rw [Finset.prod_update_of_mem hi, Finset.prod_update_of_mem hi, e, e]
  ring

lemma pw_update_one_not_mem (α : Fin n → ℝ) (i : Fin n) (P : Finset (Fin n)) (hi : i ∉ P) :
    partWeight (Function.update α i 1) P = 0 := by
  unfold partWeight
  rw [Finset.prod_eq_zero (i := i) (Finset.mem_compl.2 hi) (by simp), mul_zero]

lemma allocT_not_mem (tie : TieRule n) (P : Finset (Fin n)) (v : Fin n → ℝ) (i : Fin n)
    (hi : i ∉ P) : allocT tie P v i = 0 := by
  unfold allocT; rw [if_neg (fun h => hi h.1)]

lemma spendT_update (μ : Measure (Fin n → ℝ)) (tie : TieRule n) (α : Fin n → ℝ) (i : Fin n)
    (a : ℝ) : spendT μ tie (Function.update α i a) i = a * spendT μ tie (Function.update α i 1) i := by
  unfold spendT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  by_cases hi : i ∈ P
  · rw [pw_update_mem α i a P hi]; ring
  · have : ∀ v, allocT tie P v i * highestOtherT P v i = 0 := fun v => by
      rw [allocT_not_mem tie P v i hi, zero_mul]
    simp [this]

lemma lossT_update (μ : Measure (Fin n → ℝ)) (tie : TieRule n) (α : Fin n → ℝ) (i : Fin n)
    (a : ℝ) : lossT μ tie (Function.update α i a) i = a * lossT μ tie (Function.update α i 1) i := by
  unfold lossT
  rw [mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun P _ => ?_)
  by_cases hi : i ∈ P
  · rw [pw_update_mem α i a P hi]; ring
  · have : ∀ v, allocT tie P v i * v i = 0 := fun v => by
      rw [allocT_not_mem tie P v i hi, zero_mul]
    simp [this]

lemma sum_pw (α : Fin n → ℝ) : ∑ P : Finset (Fin n), partWeight α P = 1 := by
  have h := Finset.prod_add (fun j => α j) (fun j => 1 - α j) (Finset.univ : Finset (Fin n))
  rw [Finset.prod_eq_one (fun j _ => by ring), Finset.powerset_univ] at h
  rw [h]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  unfold partWeight
  rw [Finset.compl_eq_univ_sdiff]

lemma partWeight_nonneg (α : Fin n → ℝ) (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    (P : Finset (Fin n)) : 0 ≤ partWeight α P := by
  unfold partWeight
  exact mul_nonneg (Finset.prod_nonneg fun j _ => (hα j).1)
    (Finset.prod_nonneg fun j _ => by linarith [(hα j).2])

lemma cube_update (α : Fin n → ℝ) (hα : ∀ k, α k ∈ Set.Icc (0:ℝ) 1) (j : Fin n) (a : ℝ)
    (ha : a ∈ Set.Icc (0:ℝ) 1) : ∀ k, Function.update α j a k ∈ Set.Icc (0:ℝ) 1 := by
  intro k
  by_cases h : k = j
  · subst h; simpa using ha
  · rw [Function.update_of_ne h]; exact hα k

lemma wsum_le (α : Fin n → ℝ) (hα : ∀ k, α k ∈ Set.Icc (0:ℝ) 1) (j : Fin n)
    (F : Finset (Fin n) → ℝ) (c : ℝ) (hF : ∀ P, j ∈ P → F P ≤ c) :
    ∑ P, partWeight (Function.update α j 1) P * F P ≤ c := by
  calc ∑ P, partWeight (Function.update α j 1) P * F P
        ≤ ∑ P, partWeight (Function.update α j 1) P * c := by
          apply Finset.sum_le_sum; intro P _
          by_cases hj : j ∈ P
          · exact mul_le_mul_of_nonneg_left (hF P hj)
              (partWeight_nonneg _ (cube_update α hα j 1 ⟨zero_le_one, le_rfl⟩) P)
          · rw [pw_update_one_not_mem α j P hj]; simp
    _ = c := by rw [← Finset.sum_mul, sum_pw, one_mul]

lemma wsum_ge (α : Fin n → ℝ) (hα : ∀ k, α k ∈ Set.Icc (0:ℝ) 1) (j : Fin n)
    (F : Finset (Fin n) → ℝ) (c : ℝ) (hF : ∀ P, j ∈ P → c ≤ F P) :
    c ≤ ∑ P, partWeight (Function.update α j 1) P * F P := by
  calc c = ∑ P, partWeight (Function.update α j 1) P * c := by
          rw [← Finset.sum_mul, sum_pw, one_mul]
    _ ≤ ∑ P, partWeight (Function.update α j 1) P * F P := by
          apply Finset.sum_le_sum; intro P _
          by_cases hj : j ∈ P
          · exact mul_le_mul_of_nonneg_left (hF P hj)
              (partWeight_nonneg _ (cube_update α hα j 1 ⟨zero_le_one, le_rfl⟩) P)
          · rw [pw_update_one_not_mem α j P hj]; simp

/-! the scalar response -/
noncomputable def rr (ρ B : ℝ) : ℝ := if B ≤ ρ then 1 else ρ / B

lemma rr_mem (ρ B : ℝ) (hρ : 0 < ρ) : rr ρ B ∈ Set.Icc (0:ℝ) 1 := by
  unfold rr; split_ifs with h
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h
    have hB : 0 < B := hρ.trans h
    exact ⟨(div_pos hρ hB).le, by rw [div_le_one hB]; exact h.le⟩

lemma feas_iff (ρ B a : ℝ) (hρ : 0 < ρ) :
    (a ∈ Set.Icc (0:ℝ) 1 ∧ a * B ≤ ρ) ↔ a ∈ Set.Icc 0 (rr ρ B) := by
  unfold rr; split_ifs with h
  · constructor
    · exact fun h' => h'.1
    · intro ha
      refine ⟨ha, ?_⟩
      rcases le_or_gt B 0 with hB | hB
      · nlinarith [ha.1]
      · nlinarith [ha.2]
  · push Not at h
    have hB : 0 < B := hρ.trans h
    have h1 : ρ / B ≤ 1 := by rw [div_le_one hB]; exact h.le
    constructor
    · rintro ⟨ha, hab⟩
      exact ⟨ha.1, by rw [le_div_iff₀ hB]; exact hab⟩
    · rintro ⟨ha0, ha1⟩
      exact ⟨⟨ha0, ha1.trans h1⟩, by rw [le_div_iff₀ hB] at ha1; exact ha1⟩


end AutobidSPPE.T319

namespace AutobidSPPE.T319
open AutobidSPPE AutobidSPPE.Supplement

variable {n : ℕ}

/-- uniform law on `[0,c]` -/
noncomputable abbrev ν (c : ℝ) : Measure ℝ := cond volume (Set.Icc (0:ℝ) c)

lemma ν_prob (c : ℝ) (hc : 0 < c) : IsProbabilityMeasure (ν c) :=
  cond_isProbabilityMeasure_of_finite (by rw [Real.volume_Icc]; simpa using hc)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

lemma valueLaw_eq_pi (vbar : Fin n → ℝ) : valueLaw vbar = Measure.pi (fun k => ν (vbar k)) := rfl

def Φ (i : Fin n) : (Fin n → ℝ) × ℝ → (Fin n → ℝ) := fun p => Function.update p.1 i p.2

lemma measurable_Φ (i : Fin n) : Measurable (Φ i) := measurable_update'

lemma map_Φ (μs : Fin n → Measure ℝ) [∀ k, IsProbabilityMeasure (μs k)] (i : Fin n) :
    ((Measure.pi μs).prod (μs i)).map (Φ i) = Measure.pi μs := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (measurable_Φ i) (MeasurableSet.univ_pi hs)]
  have hpre : Φ i ⁻¹' (Set.univ.pi s) = (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
    ext ⟨x, t⟩
    simp only [Φ, Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj; simp
        · have := h j; rw [Function.update_of_ne hj] at this; rw [Function.update_of_ne hj]; exact this
      · have := h i; simpa using this
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · have := h1 j; rw [Function.update_of_ne hj] at this; rw [Function.update_of_ne hj]; exact this
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => μs j (Function.update s i Set.univ j))
      (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => μs j (s j)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma integral_split (μs : Fin n → Measure ℝ) [∀ k, IsProbabilityMeasure (μs k)] (i : Fin n)
    (g : (Fin n → ℝ) → ℝ) (hg : AEStronglyMeasurable g (Measure.pi μs))
    (hgi : Integrable g (Measure.pi μs)) :
    ∫ u, g u ∂(Measure.pi μs) = ∫ x, ∫ t, g (Function.update x i t) ∂(μs i) ∂(Measure.pi μs) := by
  have hg' : AEStronglyMeasurable g (((Measure.pi μs).prod (μs i)).map (Φ i)) := by
    rwa [map_Φ μs i]
  have hgi' : Integrable g (((Measure.pi μs).prod (μs i)).map (Φ i)) := by rwa [map_Φ μs i]
  conv_lhs => rw [← map_Φ μs i]
  rw [integral_map (measurable_Φ i).aemeasurable hg']
  rw [integral_prod]
  · rfl
  · exact (integrable_map_measure hg' (measurable_Φ i).aemeasurable).1 hgi'

lemma ae_box (vbar : Fin n → ℝ) (hv : ∀ k, 0 < vbar k) :
    ∀ᵐ v ∂(valueLaw vbar), ∀ k, v k ∈ Set.Icc (0:ℝ) (vbar k) := by
  haveI : ∀ k, IsProbabilityMeasure (ν (vbar k)) := fun k => ν_prob _ (hv k)
  rw [ae_all_iff]; intro k
  exact (Measure.tendsto_eval_ae_ae (μ := fun k => ν (vbar k)) (i := k)).eventually
    (ae_cond_mem measurableSet_Icc)

/-- `max_{k∈S} v_k` with `max ∅ = 0` -/
noncomputable def MS (S : Finset (Fin n)) (v : Fin n → ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h v else 0

lemma measurable_MS (S : Finset (Fin n)) : Measurable (MS S) := by
  unfold MS
  by_cases h : S.Nonempty
  · simp only [h, dite_true]
    have := Finset.measurable_sup' h (f := fun j (v : Fin n → ℝ) => v j)
      (fun j _ => measurable_pi_apply j)
    convert this using 1; ext v; simp [Finset.sup'_apply]
  · simp only [h, dite_false]; exact measurable_const

lemma MS_update (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S) (x : Fin n → ℝ) (t : ℝ) :
    MS S (Function.update x j t) = MS S x := by
  unfold MS; split_ifs with h
  · apply Finset.sup'_congr _ rfl; intro k hk
    rw [Function.update_of_ne (by rintro rfl; exact hj hk)]
  · rfl

lemma MS_nonneg (S : Finset (Fin n)) (v : Fin n → ℝ) (hv : ∀ k, 0 ≤ v k) : 0 ≤ MS S v := by
  unfold MS; split_ifs with h
  · obtain ⟨k, hk⟩ := h
    exact (hv k).trans (Finset.le_sup' v hk)
  · exact le_rfl

lemma MS_le (S : Finset (Fin n)) (v : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ k ∈ S, v k ≤ c) :
    MS S v ≤ c := by
  unfold MS; split_ifs with hS
  · exact Finset.sup'_le _ _ h
  · exact hc

lemma inner_int (c : ℝ) (hc : 0 < c) (m : ℝ) (hm : 0 ≤ m) :
    ∫ t, (if m ≤ t then m else 0) ∂(ν c) = m * max (1 - m / c) 0 := by
  have hfun : (fun t : ℝ => if m ≤ t then m else 0) = (Set.Ici m).indicator (fun _ => m) := by
    funext t; simp [Set.indicator, Set.mem_Ici]
  rw [hfun, integral_indicator_const _ measurableSet_Ici, measureReal_def, smul_eq_mul, mul_comm]
  congr 1
  rw [cond_apply measurableSet_Icc]
  rcases le_or_gt m c with h | h
  · have : Set.Icc (0:ℝ) c ∩ Set.Ici m = Set.Icc m c := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]; constructor
      · intro h; exact ⟨h.2, h.1.2⟩
      · intro h; exact ⟨⟨by linarith [h.1], h.2⟩, h.1⟩
    rw [this, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith),
      max_eq_left (by rw [sub_nonneg, div_le_one hc]; exact h)]
    simp only [sub_zero]; field_simp
  · have : Set.Icc (0:ℝ) c ∩ Set.Ici m = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici, Set.mem_empty_iff_false,
        iff_false]
      intro h'; linarith [h'.1.2, h'.2]
    rw [this, max_eq_right (by rw [sub_nonpos, le_div_iff₀ hc]; linarith)]
    simp

lemma winner_le (tie : TieRule n) (P : Finset (Fin n)) (v : Fin n → ℝ) (j : Fin n)
    (h : allocT tie P v j ≠ 0) : j ∈ P ∧ ∀ k ∈ P, v k ≤ v j := by
  unfold allocT at h
  split_ifs at h with hw
  · obtain ⟨hjP, hpick⟩ := hw
    have hne : (P.filter fun l => ∀ k ∈ P, v k ≤ v l).Nonempty := by
      obtain ⟨l, hlP, hl⟩ := Finset.exists_max_image P v ⟨j, hjP⟩
      exact ⟨l, by simpa [hlP] using hl⟩
    have hmem := tie.pick_mem _ hne
    rw [hpick] at hmem
    exact ⟨hjP, (Finset.mem_filter.1 hmem).2⟩
  · exact absurd rfl h

lemma allocT_cases (tie : TieRule n) (P : Finset (Fin n)) (v : Fin n → ℝ) (j : Fin n) :
    allocT tie P v j = 0 ∨ allocT tie P v j = 1 := by
  unfold allocT; split_ifs <;> simp

/-- the conditional spending coefficient of the auction is at most `cⱼ(P∖{j})` -/
lemma K_le_coef (vbar : Fin n → ℝ) (hv : ∀ k, 0 < vbar k) (tie : TieRule n)
    (P : Finset (Fin n)) (j : Fin n) :
    ∫ v, allocT tie P v j * highestOtherT P v j ∂(valueLaw vbar) ≤ coefT vbar j (P.erase j) := by
  haveI : ∀ k, IsProbabilityMeasure (ν (vbar k)) := fun k => ν_prob _ (hv k)
  haveI : IsProbabilityMeasure (valueLaw vbar) := by rw [valueLaw_eq_pi]; infer_instance
  set S := P.erase j with hS
  have hjS : j ∉ S := Finset.notMem_erase j P
  have hO : ∀ v, highestOtherT P v j = MS S v := fun v => rfl
  let g : (Fin n → ℝ) → ℝ := fun v => if MS S v ≤ v j then MS S v else 0
  have hgm : Measurable g :=
    Measurable.ite (measurableSet_le (measurable_MS S) (measurable_pi_apply j)) (measurable_MS S)
      measurable_const
  have hgi : Integrable g (valueLaw vbar) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable (∑ k, vbar k) ?_
    filter_upwards [ae_box vbar hv] with v hv'
    have h0 := MS_nonneg S v (fun k => (hv' k).1)
    have h1 : MS S v ≤ ∑ k, vbar k := MS_le S v _ (Finset.sum_nonneg fun k _ => (hv k).le)
      (fun k _ => (hv' k).2.trans (Finset.single_le_sum (fun l _ => (hv l).le) (Finset.mem_univ k)))
    simp only [g]; split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
    · simp only [norm_zero]; exact Finset.sum_nonneg fun k _ => (hv k).le
  have step1 : ∫ v, allocT tie P v j * highestOtherT P v j ∂(valueLaw vbar) ≤ ∫ v, g v ∂(valueLaw vbar) := by
    refine integral_mono_of_nonneg ?_ hgi ?_
    · filter_upwards [ae_box vbar hv] with v hv'
      have h0 := MS_nonneg S v (fun k => (hv' k).1)
      rcases allocT_cases tie P v j with h | h
      · simp [h]
      · simp only [Pi.zero_apply, h, one_mul, hO]; exact h0
    · filter_upwards [ae_box vbar hv] with v hv'
      have h0 := MS_nonneg S v (fun k => (hv' k).1)
      rcases allocT_cases tie P v j with h | h
      · simp only [h, zero_mul, g]; split_ifs <;> [exact h0; exact le_rfl]
      · obtain ⟨_, hw⟩ := winner_le tie P v j (by rw [h]; norm_num)
        have : MS S v ≤ v j := MS_le S v _ (hv' j).1
          (fun k hk => hw k (Finset.mem_of_mem_erase hk))
        simp only [h, one_mul, hO, g, if_pos this]; exact le_rfl
  refine step1.trans (le_of_eq ?_)
  rw [valueLaw_eq_pi] at hgi ⊢
  rw [integral_split _ j g hgm.aestronglyMeasurable hgi]
  show _ = ∫ v, MS S v * max (1 - MS S v / vbar j) 0 ∂(Measure.pi fun k => ν (vbar k))
  apply integral_congr_ae
  have hb := ae_box vbar hv
  rw [valueLaw_eq_pi] at hb
  filter_upwards [hb] with x hx
  have h0 := MS_nonneg S x (fun k => (hx k).1)
  have : (fun t => g (Function.update x j t)) = fun t => if MS S x ≤ t then MS S x else 0 := by
    funext t; simp only [g, MS_update S j hjS, Function.update_self]
  simp only [this]
  exact inner_int _ (hv j) _ h0

/-! measurability of the allocation -/
lemma meas_win (P F : Finset (Fin n)) :
    MeasurableSet {v : Fin n → ℝ | P.filter (fun l => ∀ k ∈ P, v k ≤ v l) = F} := by
  have hle : ∀ k l : Fin n, Measurable fun v : Fin n → ℝ => v k ≤ v l := fun k l =>
    measurableSet_setOf.1 (measurableSet_le (measurable_pi_apply k) (measurable_pi_apply l))
  refine measurableSet_setOf.2 ?_
  simp only [Finset.ext_iff, Finset.mem_filter]
  exact Measurable.forall fun l => Measurable.iff
    (measurable_const.and (Measurable.forall fun k => measurable_const.imp (hle k l)))
    measurable_const

lemma meas_alloc (tie : TieRule n) (P : Finset (Fin n)) (j : Fin n) :
    Measurable fun v : Fin n → ℝ => allocT tie P v j := by
  set A := {v : Fin n → ℝ | j ∈ P ∧ tie.pick (P.filter fun l => ∀ k ∈ P, v k ≤ v l) = j}
  have hA : MeasurableSet A := by
    have : A = ⋃ F : Finset (Fin n),
        ({v | P.filter (fun l => ∀ k ∈ P, v k ≤ v l) = F} ∩ {_v | j ∈ P ∧ tie.pick F = j}) := by
      ext v; simp only [A, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h; exact ⟨_, rfl, h⟩
      · rintro ⟨F, hF, h⟩; rw [hF]; exact h
    rw [this]; exact MeasurableSet.iUnion fun F => (meas_win P F).inter (MeasurableSet.const _)
  have : (fun v : Fin n → ℝ => allocT tie P v j) = A.indicator (fun _ => 1) := by
    funext v; unfold allocT; simp only [Set.indicator, A, Set.mem_setOf_eq]
  rw [this]; exact measurable_const.indicator hA

lemma ν_ne_zero (c : ℝ) (a b : ℝ) (hab : a < b) (hsub : Set.Ioo a b ⊆ Set.Icc 0 c)
    (s : Set ℝ) (hs : Set.Ioo a b ⊆ s) : ν c s ≠ 0 := by
  rw [cond_apply measurableSet_Icc]
  refine mul_ne_zero (ENNReal.inv_ne_zero.2 (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) ?_
  refine (lt_of_lt_of_le ?_ (measure_mono (Set.subset_inter hsub hs))).ne'
  rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith)

/-- the won value of a participating bidder is strictly positive -/
lemma W_pos (vbar : Fin n → ℝ) (hv : ∀ k, 0 < vbar k) (tie : TieRule n)
    (P : Finset (Fin n)) (j : Fin n) (hj : j ∈ P) :
    0 < ∫ v, allocT tie P v j * v j ∂(valueLaw vbar) := by
  haveI : ∀ k, IsProbabilityMeasure (ν (vbar k)) := fun k => ν_prob _ (hv k)
  haveI : IsProbabilityMeasure (valueLaw vbar) := by rw [valueLaw_eq_pi]; infer_instance
  set c := vbar j / 2 with hc
  have hc0 : 0 < c := div_pos (hv j) two_pos
  let s : Fin n → Set ℝ := fun k => if k = j then Set.Ioi c else Set.Iio c
  let A := Set.univ.pi s
  have hAm : MeasurableSet A := MeasurableSet.univ_pi fun k => by
    simp only [s]; split_ifs
    · exact measurableSet_Ioi
    · exact measurableSet_Iio
  have hfm : Measurable fun v : Fin n → ℝ => allocT tie P v j * v j :=
    (meas_alloc tie P j).mul (measurable_pi_apply j)
  have hfi : Integrable (fun v : Fin n → ℝ => allocT tie P v j * v j) (valueLaw vbar) := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (vbar j) ?_
    filter_upwards [ae_box vbar hv] with v hv'
    rcases allocT_cases tie P v j with h | h
    · simp [h, (hv j).le]
    · rw [h, one_mul, Real.norm_eq_abs, abs_of_nonneg (hv' j).1]; exact (hv' j).2
  have hhi : Integrable (A.indicator fun _ => c) (valueLaw vbar) :=
    (integrable_const c).indicator hAm
  have hA_pos : 0 < (valueLaw vbar).real A := by
    rw [measureReal_def, valueLaw_eq_pi, Measure.pi_pi]
    refine ENNReal.toReal_pos (Finset.prod_ne_zero_iff.2 fun k _ => ?_)
      (ENNReal.prod_ne_top fun k _ => measure_ne_top _ _)
    simp only [s]
    split_ifs with hk
    · subst hk
      exact ν_ne_zero _ c (vbar k) (by linarith) (fun x hx => ⟨by linarith [hx.1], hx.2.le⟩) _
        (fun x hx => hx.1)
    · exact ν_ne_zero _ 0 (min c (vbar k)) (lt_min hc0 (hv k))
        (fun x hx => ⟨hx.1.le, hx.2.le.trans (min_le_right _ _)⟩) _
        (fun x hx => lt_of_lt_of_le hx.2 (min_le_left _ _))
  have hle : ∫ v, A.indicator (fun _ => c) v ∂(valueLaw vbar) ≤
      ∫ v, allocT tie P v j * v j ∂(valueLaw vbar) := by
    refine integral_mono_ae hhi hfi ?_
    filter_upwards [ae_box vbar hv] with v hv'
    by_cases hvA : v ∈ A
    · rw [Set.indicator_of_mem hvA]
      have hvj : c < v j := by have := hvA j (Set.mem_univ _); simpa [s] using this
      have hvk : ∀ k, k ≠ j → v k < c := fun k hk => by
        have := hvA k (Set.mem_univ _); simpa [s, hk] using this
      have hfilt : P.filter (fun l => ∀ k ∈ P, v k ≤ v l) = {j} := by
        ext l; simp only [Finset.mem_filter, Finset.mem_singleton]; constructor
        · rintro ⟨_, hl⟩
          by_contra hlj
          have := hl j hj
          linarith [hvk l hlj]
        · rintro rfl
          refine ⟨hj, fun k _ => ?_⟩
          by_cases hkj : k = l
          · rw [hkj]
          · linarith [hvk k hkj]
      have hal : allocT tie P v j = 1 := by
        unfold allocT
        rw [if_pos ⟨hj, by
          rw [hfilt]; exact Finset.mem_singleton.1 (tie.pick_mem {j} (Finset.singleton_nonempty j))⟩]
      rw [hal, one_mul]; exact hvj.le
    · rw [Set.indicator_of_notMem hvA]
      rcases allocT_cases tie P v j with h | h
      · simp [h]
      · rw [h, one_mul]; exact (hv' j).1
  refine lt_of_lt_of_le ?_ hle
  rw [integral_indicator_const _ hAm, smul_eq_mul]
  exact mul_pos hA_pos hc0

end AutobidSPPE.T319


namespace AutobidSPPE.T319
open AutobidSPPE AutobidSPPE.Supplement

variable {n : ℕ}

/-- the conditional (own-participation) spending `Bⱼ(α₋ⱼ)` -/
noncomputable def Bf (vbar : Fin n → ℝ) (tie : TieRule n) (α : Fin n → ℝ) (j : Fin n) : ℝ :=
  spendT (valueLaw vbar) tie (Function.update α j 1) j

/-- the conditional won value `Vⱼ(α₋ⱼ)` -/
noncomputable def Vf (vbar : Fin n → ℝ) (tie : TieRule n) (α : Fin n → ℝ) (j : Fin n) : ℝ :=
  -lossT (valueLaw vbar) tie (Function.update α j 1) j

/-- the auction spending coefficient with participation set `P` -/
noncomputable def Kf (vbar : Fin n → ℝ) (tie : TieRule n) (j : Fin n) (P : Finset (Fin n)) : ℝ :=
  ∫ v, allocT tie P v j * highestOtherT P v j ∂(valueLaw vbar)

lemma spend_upd (vbar : Fin n → ℝ) (tie : TieRule n) (α : Fin n → ℝ) (j : Fin n) (a : ℝ) :
    spendT (valueLaw vbar) tie (Function.update α j a) j = a * Bf vbar tie α j :=
  spendT_update _ _ _ _ _

lemma spend_eq (vbar : Fin n → ℝ) (tie : TieRule n) (α : Fin n → ℝ) (j : Fin n) :
    spendT (valueLaw vbar) tie α j = α j * Bf vbar tie α j := by
  conv_lhs => rw [← Function.update_eq_self j α]
  exact spend_upd _ _ _ _ _

lemma loss_upd (vbar : Fin n → ℝ) (tie : TieRule n) (α : Fin n → ℝ) (j : Fin n) (a : ℝ) :
    lossT (valueLaw vbar) tie (Function.update α j a) j = -(a * Vf vbar tie α j) := by
  rw [lossT_update]; unfold Vf; ring

lemma loss_eq (vbar : Fin n → ℝ) (tie : TieRule n) (α : Fin n → ℝ) (j : Fin n) :
    lossT (valueLaw vbar) tie α j = -(α j * Vf vbar tie α j) := by
  conv_lhs => rw [← Function.update_eq_self j α]
  exact loss_upd _ _ _ _ _

lemma resp_eq (vbar ρ : Fin n → ℝ) (tie : TieRule n) (α : Fin n → ℝ) (j : Fin n) (hρ : 0 < ρ j) :
    responseT vbar ρ tie α j = rr (ρ j) (Bf vbar tie α j) := by
  unfold responseT
  have : {a | a ∈ Set.Icc (0:ℝ) 1 ∧ spendT (valueLaw vbar) tie (Function.update α j a) j ≤ ρ j} =
      Set.Icc 0 (rr (ρ j) (Bf vbar tie α j)) := by
    ext a; simp only [Set.mem_setOf_eq, spend_upd]; exact feas_iff _ _ _ hρ
  rw [this, csSup_Icc (rr_mem _ _ hρ).1]

lemma Bf_congr (vbar : Fin n → ℝ) (tie : TieRule n) (α β : Fin n → ℝ) (j : Fin n)
    (h : ∀ k, k ≠ j → α k = β k) : Bf vbar tie α j = Bf vbar tie β j := by
  unfold Bf
  have : Function.update α j 1 = Function.update β j 1 := by
    funext k
    by_cases hk : k = j
    · subst hk; simp
    · rw [Function.update_of_ne hk, Function.update_of_ne hk, h k hk]
  rw [this]

lemma Bf_sum (vbar : Fin n → ℝ) (tie : TieRule n) (α : Fin n → ℝ) (j : Fin n) :
    Bf vbar tie α j = ∑ P, partWeight (Function.update α j 1) P * Kf vbar tie j P := rfl

lemma Vf_sum (vbar : Fin n → ℝ) (tie : TieRule n) (α : Fin n → ℝ) (j : Fin n) :
    Vf vbar tie α j = ∑ P, partWeight (Function.update α j 1) P *
      ∫ v, allocT tie P v j * v j ∂(valueLaw vbar) := by
  unfold Vf lossT; rw [neg_neg]
lemma Vf_pos (vbar : Fin n → ℝ) (hv : ∀ k, 0 < vbar k) (tie : TieRule n)
    (α : Fin n → ℝ) (hα : ∀ k, α k ∈ Set.Icc (0:ℝ) 1) (j : Fin n) :
    0 < Vf vbar tie α j := by
  rw [Vf_sum]
  set W : Finset (Fin n) → ℝ := fun P => ∫ v, allocT tie P v j * v j ∂(valueLaw vbar)
  have hne : (Finset.univ.filter (fun P : Finset (Fin n) => j ∈ P)).Nonempty :=
    ⟨{j}, by simp⟩
  have hw0 : 0 < (Finset.univ.filter (fun P : Finset (Fin n) => j ∈ P)).inf' hne W :=
    (Finset.lt_inf'_iff hne).2 (fun P hP => W_pos vbar hv tie P j (Finset.mem_filter.1 hP).2)
  exact lt_of_lt_of_le hw0 (wsum_ge α hα j W _ (fun P hP =>
    Finset.inf'_le W (Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩)))


lemma iter_succ (vbar ρ : Fin n → ℝ) (tie : TieRule n) (τ α0 : Fin n → ℝ) (t : ℕ) (k : Fin n) :
    iterateT vbar ρ tie τ α0 (t + 1) k = (1 - τ k) * iterateT vbar ρ tie τ α0 t k +
      τ k * responseT vbar ρ tie (iterateT vbar ρ tie τ α0 t) k := rfl

lemma iter_cube (vbar ρ : Fin n → ℝ) (hρ : ∀ k, 0 < ρ k) (tie : TieRule n) (τ : Fin n → ℝ)
    (hτ : ∀ j, 0 < τ j ∧ τ j ≤ 1) (α0 : Fin n → ℝ) (h0 : ∀ k, α0 k ∈ Set.Icc (0:ℝ) 1) :
    ∀ t, ∀ k, iterateT vbar ρ tie τ α0 t k ∈ Set.Icc (0:ℝ) 1 := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    intro k
    rw [iter_succ, resp_eq _ _ _ _ _ (hρ k)]
    have hr := rr_mem (ρ k) (Bf vbar tie (iterateT vbar ρ tie τ α0 t) k) (hρ k)
    have ha := ih k
    have h1 : 0 ≤ 1 - τ k := by linarith [(hτ k).2]
    constructor
    · exact add_nonneg (mul_nonneg h1 ha.1) (mul_nonneg (hτ k).1.le hr.1)
    · nlinarith [mul_le_mul_of_nonneg_left ha.2 h1, mul_le_mul_of_nonneg_left hr.2 (hτ k).1.le]


end AutobidSPPE.T319

namespace AutobidSPPE.T319
open AutobidSPPE AutobidSPPE.Supplement

variable {n : ℕ}

lemma inner_int_lt (c : ℝ) (hc : 0 < c) (m : ℝ) (hm : 0 ≤ m) :
    ∫ t, (if m < t then m else 0) ∂(ν c) = m * max (1 - m / c) 0 := by
  have hfun : (fun t : ℝ => if m < t then m else 0) = (Set.Ioi m).indicator (fun _ => m) := by
    funext t; simp [Set.indicator, Set.mem_Ioi]
  rw [hfun, integral_indicator_const _ measurableSet_Ioi, measureReal_def, smul_eq_mul, mul_comm]
  congr 1
  rw [cond_apply measurableSet_Icc]
  rcases le_or_gt m c with h | h
  · have : Set.Icc (0:ℝ) c ∩ Set.Ioi m = Set.Ioc m c := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ioc]; constructor
      · intro h; exact ⟨h.2, h.1.2⟩
      · intro h; exact ⟨⟨by linarith [h.1], h.2⟩, h.1⟩
    rw [this, Real.volume_Icc, Real.volume_Ioc, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith),
      max_eq_left (by rw [sub_nonneg, div_le_one hc]; exact h)]
    simp only [sub_zero]; field_simp
  · have : Set.Icc (0:ℝ) c ∩ Set.Ioi m = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false]
      intro h'; linarith [h'.1.2, h'.2]
    rw [this, max_eq_right (by rw [sub_nonpos, le_div_iff₀ hc]; linarith)]
    simp

lemma le_MS (S : Finset (Fin n)) (v : Fin n → ℝ) (k : Fin n) (hk : k ∈ S) : v k ≤ MS S v := by
  unfold MS; rw [dif_pos ⟨k, hk⟩]; exact Finset.le_sup' v hk

lemma K_ge_coef (vbar : Fin n → ℝ) (hv : ∀ k, 0 < vbar k) (tie : TieRule n)
    (P : Finset (Fin n)) (j : Fin n) (hj : j ∈ P) :
    coefT vbar j (P.erase j) ≤ Kf vbar tie j P := by
  haveI : ∀ k, IsProbabilityMeasure (ν (vbar k)) := fun k => ν_prob _ (hv k)
  haveI : IsProbabilityMeasure (valueLaw vbar) := by rw [valueLaw_eq_pi]; infer_instance
  set S := P.erase j with hS
  have hjS : j ∉ S := Finset.notMem_erase j P
  have hO : ∀ v, highestOtherT P v j = MS S v := fun v => rfl
  let g : (Fin n → ℝ) → ℝ := fun v => if MS S v < v j then MS S v else 0
  have hgm : Measurable g :=
    Measurable.ite (measurableSet_lt (measurable_MS S) (measurable_pi_apply j)) (measurable_MS S)
      measurable_const
  have hbd : ∀ v, (∀ k, v k ∈ Set.Icc (0:ℝ) (vbar k)) → 0 ≤ MS S v ∧ MS S v ≤ ∑ k, vbar k :=
    fun v hv' => ⟨MS_nonneg S v (fun k => (hv' k).1), MS_le S v _
      (Finset.sum_nonneg fun k _ => (hv k).le)
      (fun k _ => (hv' k).2.trans (Finset.single_le_sum (fun l _ => (hv l).le) (Finset.mem_univ k)))⟩
  have hfm : Measurable fun v => allocT tie P v j * highestOtherT P v j :=
    (meas_alloc tie P j).mul (measurable_MS S)
  have hfi : Integrable (fun v => allocT tie P v j * highestOtherT P v j) (valueLaw vbar) := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (∑ k, vbar k) ?_
    filter_upwards [ae_box vbar hv] with v hv'
    obtain ⟨h0, h1⟩ := hbd v hv'
    rcases allocT_cases tie P v j with h | h
    · simp only [h, zero_mul, norm_zero]; exact Finset.sum_nonneg fun k _ => (hv k).le
    · rw [h, one_mul, hO, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hgi : Integrable g (valueLaw vbar) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable (∑ k, vbar k) ?_
    filter_upwards [ae_box vbar hv] with v hv'
    obtain ⟨h0, h1⟩ := hbd v hv'
    simp only [g]; split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
    · simp only [norm_zero]; exact Finset.sum_nonneg fun k _ => (hv k).le
  have step1 : ∫ v, g v ∂(valueLaw vbar) ≤ Kf vbar tie j P := by
    unfold Kf
    refine integral_mono_ae hgi hfi ?_
    filter_upwards [ae_box vbar hv] with v hv'
    obtain ⟨h0, _⟩ := hbd v hv'
    simp only [g]
    split_ifs with hlt
    · have hfilt : P.filter (fun l => ∀ k ∈ P, v k ≤ v l) = {j} := by
        ext l; simp only [Finset.mem_filter, Finset.mem_singleton]; constructor
        · rintro ⟨hlP, hl⟩
          by_contra hlj
          have h1 : v l ≤ MS S v := le_MS S v l (Finset.mem_erase.2 ⟨hlj, hlP⟩)
          have := hl j hj
          linarith
        · intro hlj
          rw [hlj]
          refine ⟨hj, fun k hk => ?_⟩
          by_cases hkj : k = j
          · rw [hkj]
          · have : v k ≤ MS S v := le_MS S v k (Finset.mem_erase.2 ⟨hkj, hk⟩)
            linarith
      have hal : allocT tie P v j = 1 := by
        unfold allocT
        rw [if_pos ⟨hj, by
          rw [hfilt]; exact Finset.mem_singleton.1 (tie.pick_mem {j} (Finset.singleton_nonempty j))⟩]
      rw [hal, one_mul, hO]
    · rcases allocT_cases tie P v j with h | h
      · simp [h]
      · rw [h, one_mul, hO]; exact h0
  refine le_trans (le_of_eq ?_) step1
  rw [valueLaw_eq_pi] at hgi ⊢
  rw [integral_split _ j g hgm.aestronglyMeasurable hgi]
  show ∫ v, MS S v * max (1 - MS S v / vbar j) 0 ∂(Measure.pi fun k => ν (vbar k)) = _
  apply integral_congr_ae
  have hb := ae_box vbar hv
  rw [valueLaw_eq_pi] at hb
  filter_upwards [hb] with x hx
  have h0 := MS_nonneg S x (fun k => (hx k).1)
  have : (fun t => g (Function.update x j t)) = fun t => if MS S x < t then MS S x else 0 := by
    funext t; simp only [g, MS_update S j hjS, Function.update_self]
  simp only [this]
  exact (inner_int_lt _ (hv j) _ h0).symm

lemma Kf_eq (vbar : Fin n → ℝ) (hv : ∀ k, 0 < vbar k) (tie : TieRule n)
    (P : Finset (Fin n)) (j : Fin n) (hj : j ∈ P) :
    Kf vbar tie j P = coefT vbar j (P.erase j) :=
  le_antisymm (K_le_coef vbar hv tie P j) (K_ge_coef vbar hv tie P j hj)

lemma Bf_two (vbar : Fin 2 → ℝ) (tie : TieRule 2) (α : Fin 2 → ℝ) (j k : Fin 2) (hjk : j ≠ k) :
    Bf vbar tie α j = α k * Kf vbar tie j Finset.univ := by
  rw [Bf_sum, Finset.sum_eq_single Finset.univ]
  · congr 1
    unfold partWeight
    simp only [Finset.compl_univ, Finset.prod_empty, mul_one]
    fin_cases j <;> fin_cases k <;> simp_all [Fin.prod_univ_two]
  · intro P _ hP
    by_cases hjP : j ∈ P
    · have hkP : k ∉ P := by
        intro hkP; apply hP
        ext l; simp only [Finset.mem_univ, iff_true]
        fin_cases l <;> fin_cases j <;> fin_cases k <;> simp_all
      have hE : P.erase j = ∅ := by
        ext l; simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
        intro hlj hlP
        have : l = k := by fin_cases l <;> fin_cases j <;> fin_cases k <;> simp_all
        exact hkP (this ▸ hlP)
      have : Kf vbar tie j P = 0 := by
        unfold Kf highestOtherT
        simp [hE]
      rw [this, mul_zero]
    · rw [pw_update_one_not_mem α j P hjP, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma coef_single (vbar : Fin n → ℝ) (hv : ∀ k, 0 < vbar k) (j k : Fin n) :
    coefT vbar j {k} = ∫ t, t * max (1 - t / vbar j) 0 ∂(ν (vbar k)) := by
  haveI : ∀ k, IsProbabilityMeasure (ν (vbar k)) := fun k => ν_prob _ (hv k)
  have e : coefT vbar j {k} = ∫ v, v k * max (1 - v k / vbar j) 0 ∂(valueLaw vbar) := by
    unfold coefT
    simp only [Finset.singleton_nonempty, dite_true, Finset.sup'_singleton]
  rw [e, valueLaw_eq_pi]
  have hmp := measurePreserving_eval (fun k => ν (vbar k)) k
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
  rw [hmp.map_eq]
  exact (by fun_prop : Continuous fun t : ℝ => t * max (1 - t / vbar j) 0).aestronglyMeasurable

lemma int_nu (c : ℝ) (hc : 0 < c) (f : ℝ → ℝ) :
    ∫ t, f t ∂(ν c) = (∫ t in (0:ℝ)..c, f t) / c := by
  show ∫ t, f t ∂((volume (Set.Icc (0:ℝ) c))⁻¹ • volume.restrict (Set.Icc 0 c)) = _
  rw [integral_smul_measure, intervalIntegral.integral_of_le hc.le,
    ← integral_Icc_eq_integral_Ioc, Real.volume_Icc, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, sub_zero]
  field_simp

lemma int_beta (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∫ t in (0:ℝ)..c, t * max (1 - t / a) 0 = (min a c) ^ 2 / 2 - (min a c) ^ 3 / (3 * a) := by
  have hF : ∀ m : ℝ, ∫ t in (0:ℝ)..m, (t - t ^ 2 / a) = m ^ 2 / 2 - m ^ 3 / (3 * a) := by
    intro m
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => t ^ 2 / 2 - t ^ 3 / (3 * a))]
    · ring
    · intro t _
      apply HasDerivAt.congr_deriv (((hasDerivAt_pow 2 t).div_const 2).sub
        ((hasDerivAt_pow 3 t).div_const (3 * a)))
      field_simp; ring
    · exact (by fun_prop : Continuous fun t : ℝ => t - t ^ 2 / a).intervalIntegrable _ _
  have hcont : Continuous fun t : ℝ => t * max (1 - t / a) 0 := by fun_prop
  rcases le_or_gt c a with h | h
  · rw [min_eq_right h, ← hF c]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hc.le] at ht
    have : 0 ≤ 1 - t / a := by rw [sub_nonneg, div_le_one ha]; linarith [ht.2]
    simp only; rw [max_eq_left this]; field_simp
  · rw [min_eq_left h.le, ← hF a,
      ← intervalIntegral.integral_add_adjacent_intervals (b := a) (hcont.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _)]
    have h2 : ∫ t in a..c, t * max (1 - t / a) 0 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
      · simp
      · intro t ht
        rw [Set.uIcc_of_le h.le] at ht
        have : 1 - t / a ≤ 0 := by rw [sub_nonpos, le_div_iff₀ ha]; linarith [ht.1]
        simp only; rw [max_eq_right this, mul_zero]
    rw [h2, add_zero]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le ha.le] at ht
    have : 0 ≤ 1 - t / a := by rw [sub_nonneg, div_le_one ha]; linarith [ht.2]
    simp only; rw [max_eq_left this]; field_simp

lemma coef_beta (vbar : Fin n → ℝ) (hv : ∀ k, 0 < vbar k) (j k : Fin n) :
    coefT vbar j {k} = ((min (vbar j) (vbar k)) ^ 2 / 2 -
      (min (vbar j) (vbar k)) ^ 3 / (3 * vbar j)) / vbar k := by
  rw [coef_single vbar hv, int_nu _ (hv k), int_beta _ _ (hv j) (hv k)]

end AutobidSPPE.T319

open Filter Topology Finset

namespace AutobidSPPE.T319

/-- the normalized two-bidder throttling response `min{1, b/z}` (value one when `z ≤ b`) -/
noncomputable def R (b z : ℝ) : ℝ := if z ≤ b then 1 else b / z

lemma R_le_one {b z : ℝ} (hb : 0 < b) : R b z ≤ 1 := by
  unfold R; split_ifs with h
  · exact le_rfl
  · push Not at h; rw [div_le_one (hb.trans h)]; exact h.le

lemma R_nonneg {b z : ℝ} (hb : 0 < b) : 0 ≤ R b z := by
  unfold R; split_ifs with h
  · exact zero_le_one
  · push Not at h; exact (div_pos hb (hb.trans h)).le

lemma R_ge_min {b z : ℝ} (hb : 0 < b) (hz : z ≤ 1) : min b 1 ≤ R b z := by
  unfold R; split_ifs with h
  · exact min_le_right _ _
  · push Not at h
    have hz0 : 0 < z := hb.trans h
    refine (min_le_left _ _).trans ?_
    rw [le_div_iff₀ hz0]; nlinarith

lemma R_eq_div {b z : ℝ} (hb : 0 < b) (h : b ≤ z) : R b z = b / z := by
  unfold R; split_ifs with h'
  · rw [le_antisymm h' h, div_self hb.ne']
  · rfl

lemma R_cont {b : ℝ} (hb : 0 < b) : Continuous (R b) := by
  have : R b = fun z => min 1 (b / max z b) := by
    funext z; unfold R; split_ifs with h
    · rw [max_eq_right h, div_self hb.ne', min_self]
    · push Not at h
      rw [max_eq_left h.le, min_eq_right]
      rw [div_le_one (hb.trans h)]; exact h.le
  rw [this]
  exact continuous_const.min (continuous_const.div (continuous_id.max continuous_const)
    (fun z => (lt_of_lt_of_le hb (le_max_right z b)).ne'))

lemma R_up {b w z : ℝ} (hb : 0 < b) (hw : w ≤ 1) (h : w * z ≤ b) : w ≤ R b z := by
  unfold R; split_ifs with hz
  · exact hw
  · push Not at hz
    rw [le_div_iff₀ (hb.trans hz)]; exact h

lemma R_dn {b w z : ℝ} (hb : 0 < b) (hw0 : 0 ≤ w) (hz0 : 0 ≤ z) (h : b ≤ w * z) :
    R b z ≤ w := by
  unfold R; split_ifs with hz
  · have hz' : 0 < z := by
      rcases hz0.lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at h; simp at h; linarith
    by_contra hc
    push Not at hc
    nlinarith
  · push Not at hz
    rw [div_le_iff₀ (hb.trans hz)]; exact h

lemma xR_le {b x : ℝ} (hb : 0 < b) (hx0 : 0 ≤ x) : x * R b x ≤ b := by
  unfold R; split_ifs with h
  · linarith
  · push Not at h
    have hx : x ≠ 0 := (hb.trans h).ne'
    rw [show x * (b / x) = b by field_simp]

lemma R_prod {b x y : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hx1 : x ≤ 1)
    (hy1 : y ≤ 1) (hp : x * y ≤ b) : b ≤ R b y * R b x := by
  unfold R
  split_ifs with h1 h2 h2
  · simpa using hb1
  · push Not at h2; rw [one_mul, le_div_iff₀ (hb.trans h2)]; nlinarith
  · push Not at h1; rw [mul_one, le_div_iff₀ (hb.trans h1)]; nlinarith
  · push Not at h1 h2
    have hx := hb.trans h2
    have hy := hb.trans h1
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos hy hx)]
    nlinarith [mul_le_mul_of_nonneg_left hp hb.le]

lemma R_lip1 {b y : ℝ} (hb : 0 < b) (hy : 1 / 2 ≤ y) (hy1 : y ≤ 1) :
    |R b y - R b 1| ≤ 2 * b * (1 - y) := by
  unfold R
  by_cases h1 : (1:ℝ) ≤ b
  · rw [if_pos (hy1.trans h1), if_pos h1, sub_self, abs_zero]
    exact mul_nonneg (by linarith) (by linarith)
  · push Not at h1
    rw [if_neg (not_le.2 h1), div_one]
    by_cases hyb : y ≤ b
    · rw [if_pos hyb, abs_of_nonneg (by linarith)]
      have : 0 ≤ (2 * b - 1) * (1 - y) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    · push Not at hyb
      rw [if_neg (not_le.2 hyb)]
      have hy0 : 0 < y := by linarith
      rw [abs_le]; constructor
      · have : b ≤ b / y := by rw [le_div_iff₀ hy0]; nlinarith
        nlinarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hy0]
        nlinarith [mul_nonneg (mul_nonneg hb.le (sub_nonneg.2 hy1)) (by linarith : (0:ℝ) ≤ 2 * y - 1)]

lemma key_prod (τ1 τ2 b x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ((1 - τ1) * x + τ1 * (b / y)) * ((1 - τ2) * y + τ2 * (b / x)) - b =
      (x * y - b) * ((1 - τ1) * (1 - τ2) * (x * y) - τ1 * τ2 * b) / (x * y) := by
  field_simp
  ring

/-- the two-bidder averaged response dynamics in normalized form -/
structure Dyn (τ1 τ2 b1 b2 : ℝ) (x y : ℕ → ℝ) : Prop where
  t1 : 0 < τ1
  t2 : 0 < τ2
  ts : τ1 + τ2 ≤ 1
  hb1 : 0 < b1
  hb2 : 0 < b2
  x0 : x 0 ∈ Set.Icc (0:ℝ) 1
  y0 : y 0 ∈ Set.Icc (0:ℝ) 1
  hx : ∀ t, x (t + 1) = (1 - τ1) * x t + τ1 * R b1 (y t)
  hy : ∀ t, y (t + 1) = (1 - τ2) * y t + τ2 * R b2 (x t)

namespace Dyn

variable {τ1 τ2 b1 b2 : ℝ} {x y : ℕ → ℝ}

lemma swap (h : Dyn τ1 τ2 b1 b2 x y) : Dyn τ2 τ1 b2 b1 y x :=
  ⟨h.t2, h.t1, by linarith [h.ts], h.hb2, h.hb1, h.y0, h.x0, h.hy, h.hx⟩

lemma τ1_lt (h : Dyn τ1 τ2 b1 b2 x y) : τ1 < 1 := by linarith [h.ts, h.t2]
lemma τ2_lt (h : Dyn τ1 τ2 b1 b2 x y) : τ2 < 1 := by linarith [h.ts, h.t1]

lemma cube (h : Dyn τ1 τ2 b1 b2 x y) :
    ∀ t, x t ∈ Set.Icc (0:ℝ) 1 ∧ y t ∈ Set.Icc (0:ℝ) 1 := by
  intro t; induction t with
  | zero => exact ⟨h.x0, h.y0⟩
  | succ t ih =>
    obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := ih
    have r1 := R_nonneg (z := y t) h.hb1
    have r1' := R_le_one (z := y t) h.hb1
    have r2 := R_nonneg (z := x t) h.hb2
    have r2' := R_le_one (z := x t) h.hb2
    have a1 := h.τ1_lt
    have a2 := h.τ2_lt
    have b1 := h.t1
    have b2 := h.t2
    rw [h.hx t, h.hy t]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

lemma floor_x (h : Dyn τ1 τ2 b1 b2 x y) (t : ℕ) : τ1 * min b1 1 ≤ x (t + 1) := by
  rw [h.hx t]
  have := R_ge_min (z := y t) h.hb1 (h.cube t).2.2
  have := (h.cube t).1.1
  have := h.τ1_lt
  nlinarith [h.t1]

lemma dx (h : Dyn τ1 τ2 b1 b2 x y) (t : ℕ) : x (t + 1) - x t = τ1 * (R b1 (y t) - x t) := by
  rw [h.hx t]; ring

lemma dy (h : Dyn τ1 τ2 b1 b2 x y) (t : ℕ) : y (t + 1) - y t = τ2 * (R b2 (x t) - y t) := by
  rw [h.hy t]; ring

lemma x_up (h : Dyn τ1 τ2 b1 b2 x y) (t : ℕ) (hp : x t * y t ≤ b1) : x t ≤ x (t + 1) := by
  have hR := R_up h.hb1 (h.cube t).1.2 hp
  have h2 := mul_nonneg h.t1.le (sub_nonneg.2 hR)
  linarith [h.dx t]

lemma y_up (h : Dyn τ1 τ2 b1 b2 x y) (t : ℕ) (hp : x t * y t ≤ b2) : y t ≤ y (t + 1) := by
  have hR := R_up h.hb2 (h.cube t).2.2 (by rw [mul_comm]; exact hp)
  have h2 := mul_nonneg h.t2.le (sub_nonneg.2 hR)
  linarith [h.dy t]

lemma x_dn (h : Dyn τ1 τ2 b1 b2 x y) (t : ℕ) (hp : b1 ≤ x t * y t) : x (t + 1) ≤ x t := by
  have hR := R_dn h.hb1 (h.cube t).1.1 (h.cube t).2.1 hp
  have h2 := mul_nonneg h.t1.le (sub_nonneg.2 hR)
  linarith [h.dx t]

lemma y_dn (h : Dyn τ1 τ2 b1 b2 x y) (t : ℕ) (hp : b2 ≤ x t * y t) : y (t + 1) ≤ y t := by
  have hR := R_dn h.hb2 (h.cube t).2.1 (h.cube t).1.1 (by rw [mul_comm]; exact hp)
  have h2 := mul_nonneg h.t2.le (sub_nonneg.2 hR)
  linarith [h.dy t]

/-- the region `p ≥ b₁` is invariant (paper (86)) -/
lemma inv1 (h : Dyn τ1 τ2 b1 b2 x y) (h12 : b1 ≤ b2) (t : ℕ) (hp : b1 ≤ x t * y t) :
    b1 ≤ x (t + 1) * y (t + 1) := by
  obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := h.cube t
  have hyb : b1 ≤ y t := by nlinarith
  have hxb : b1 ≤ x t := by nlinarith
  have hy : 0 < y t := h.hb1.trans_le hyb
  have hx : 0 < x t := h.hb1.trans_le hxb
  have e1 : x (t + 1) = (1 - τ1) * x t + τ1 * (b1 / y t) := by rw [h.hx t, R_eq_div h.hb1 hyb]
  have r2 : b1 / x t ≤ R b2 (x t) := by
    unfold R; split_ifs with hc
    · rw [div_le_one hx]; exact hxb
    · gcongr
  have hX : 0 ≤ x (t + 1) := (h.cube (t + 1)).1.1
  have hY : (1 - τ2) * y t + τ2 * (b1 / x t) ≤ y (t + 1) := by
    rw [h.hy t]; nlinarith [h.t2]
  have key := key_prod τ1 τ2 b1 (x t) (y t) hx hy
  have hA : τ1 * τ2 ≤ (1 - τ1) * (1 - τ2) := by nlinarith [h.ts]
  have hp0 : 0 ≤ x t * y t := by positivity
  have hsign : 0 ≤ (x t * y t - b1) * ((1 - τ1) * (1 - τ2) * (x t * y t) - τ1 * τ2 * b1) /
      (x t * y t) := by
    apply div_nonneg _ hp0
    apply mul_nonneg (by linarith)
    have e1 := mul_le_mul_of_nonneg_right hA hp0
    have e2 := mul_le_mul_of_nonneg_left hp (mul_nonneg h.t1.le h.t2.le)
    linarith
  calc b1 ≤ ((1 - τ1) * x t + τ1 * (b1 / y t)) * ((1 - τ2) * y t + τ2 * (b1 / x t)) := by
        linarith
    _ ≤ x (t + 1) * y (t + 1) := by
        rw [← e1]; exact mul_le_mul_of_nonneg_left hY hX

/-- the middle strip `b₁ ≤ p ≤ b₂` is invariant -/
lemma inv2 (h : Dyn τ1 τ2 b1 b2 x y) (t : ℕ) (hp1 : b1 ≤ x t * y t) (hp2 : x t * y t ≤ b2) :
    x (t + 1) * y (t + 1) ≤ b2 := by
  have hxd := h.x_dn t hp1
  have hY0 := (h.cube (t + 1)).2.1
  have hxr := xR_le h.hb2 (h.cube t).1.1
  have h1 : 0 ≤ 1 - τ2 := by linarith [h.τ2_lt]
  calc x (t + 1) * y (t + 1) ≤ x t * y (t + 1) := mul_le_mul_of_nonneg_right hxd hY0
    _ = (1 - τ2) * (x t * y t) + τ2 * (x t * R b2 (x t)) := by rw [h.hy t]; ring
    _ ≤ (1 - τ2) * b2 + τ2 * b2 :=
        add_le_add (mul_le_mul_of_nonneg_left hp2 h1) (mul_le_mul_of_nonneg_left hxr h.t2.le)
    _ = b2 := by ring

/-- three monotone phases: potential bound on the running variation -/
lemma var_claim (h : Dyn τ1 τ2 b1 b2 x y) (h12 : b1 ≤ b2) : ∀ N : ℕ,
    (x N * y N < b1 → ∑ t ∈ range N, |x (t + 1) - x t| ≤ x N ∧
      ∑ t ∈ range N, |y (t + 1) - y t| ≤ y N) ∧
    (b1 ≤ x N * y N → b2 < x N * y N → ∑ t ∈ range N, |x (t + 1) - x t| ≤ 2 - x N ∧
      ∑ t ∈ range N, |y (t + 1) - y t| ≤ 2 - y N) ∧
    (b1 ≤ x N * y N → x N * y N ≤ b2 → ∑ t ∈ range N, |x (t + 1) - x t| ≤ 2 - x N ∧
      ∑ t ∈ range N, |y (t + 1) - y t| ≤ 2 + y N) := by
  intro N
  induction N with
  | zero =>
    obtain ⟨⟨x0, x1⟩, ⟨y0, y1⟩⟩ := h.cube 0
    simp only [range_zero, sum_empty]
    refine ⟨fun _ => ⟨x0, y0⟩, fun _ _ => ⟨by linarith, by linarith⟩,
      fun _ _ => ⟨by linarith, by linarith⟩⟩
  | succ N ih =>
    obtain ⟨ihA, ihC, ihM⟩ := ih
    obtain ⟨⟨x0, x1⟩, ⟨y0, y1⟩⟩ := h.cube N
    obtain ⟨⟨x0', x1'⟩, ⟨y0', y1'⟩⟩ := h.cube (N + 1)
    rw [sum_range_succ, sum_range_succ]
    rcases lt_or_ge (x N * y N) b1 with hA | hB
    · have dx := h.x_up N hA.le
      have dy := h.y_up N (hA.le.trans h12)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      obtain ⟨s1, s2⟩ := ihA hA
      exact ⟨fun _ => ⟨by linarith, by linarith⟩, fun _ _ => ⟨by linarith, by linarith⟩,
        fun _ _ => ⟨by linarith, by linarith⟩⟩
    · have hB' := h.inv1 h12 N hB
      rcases lt_or_ge b2 (x N * y N) with hC | hM
      · have dx := h.x_dn N hB
        have dy := h.y_dn N hC.le
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        obtain ⟨s1, s2⟩ := ihC hB hC
        exact ⟨fun h' => absurd hB' (not_le.2 h'), fun _ _ => ⟨by linarith, by linarith⟩,
          fun _ _ => ⟨by linarith, by linarith⟩⟩
      · have dx := h.x_dn N hB
        have dy := h.y_up N hM
        have hM' := h.inv2 N hB hM
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
        obtain ⟨s1, s2⟩ := ihM hB hM
        exact ⟨fun h' => absurd hB' (not_le.2 h'), fun _ h' => absurd hM' (not_le.2 h'),
          fun _ _ => ⟨by linarith, by linarith⟩⟩

lemma var_le (h : Dyn τ1 τ2 b1 b2 x y) (h12 : b1 ≤ b2) (N : ℕ) :
    ∑ t ∈ range N, |x (t + 1) - x t| ≤ 3 ∧ ∑ t ∈ range N, |y (t + 1) - y t| ≤ 3 := by
  obtain ⟨hA, hC, hM⟩ := h.var_claim h12 N
  obtain ⟨⟨x0, x1⟩, ⟨y0, y1⟩⟩ := h.cube N
  rcases lt_or_ge (x N * y N) b1 with h1 | h1
  · obtain ⟨s1, s2⟩ := hA h1; exact ⟨by linarith, by linarith⟩
  · rcases lt_or_ge b2 (x N * y N) with h2 | h2
    · obtain ⟨s1, s2⟩ := hC h1 h2; exact ⟨by linarith, by linarith⟩
    · obtain ⟨s1, s2⟩ := hM h1 h2; exact ⟨by linarith, by linarith⟩

end Dyn

lemma conv_of_var {f : ℕ → ℝ} (hf : ∀ N, ∑ t ∈ range N, |f (t + 1) - f t| ≤ 3) :
    ∃ L, Tendsto f atTop (𝓝 L) := by
  have hs : Summable (fun t => dist (f t) (f (t + 1))) := by
    refine summable_of_sum_range_le (c := 3) (fun _ => dist_nonneg) (fun N => ?_)
    refine le_trans (le_of_eq ?_) (hf N)
    exact Finset.sum_congr rfl fun t _ => by rw [Real.dist_eq, abs_sub_comm]
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hs)


namespace Dyn

variable {τ1 τ2 b1 b2 : ℝ} {x y : ℕ → ℝ}

lemma fix_x (h : Dyn τ1 τ2 b1 b2 x y) {Lx Ly : ℝ} (hxL : Tendsto x atTop (𝓝 Lx))
    (hyL : Tendsto y atTop (𝓝 Ly)) : Lx = R b1 Ly := by
  have h1 : Tendsto (fun t => x (t + 1)) atTop (𝓝 Lx) := hxL.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun t => x (t + 1)) atTop (𝓝 ((1 - τ1) * Lx + τ1 * R b1 Ly)) := by
    have : (fun t => x (t + 1)) = fun t => (1 - τ1) * x t + τ1 * R b1 (y t) := funext h.hx
    rw [this]
    exact (hxL.const_mul _).add ((((R_cont h.hb1).tendsto Ly).comp hyL).const_mul _)
  have e := tendsto_nhds_unique h1 h2
  have : τ1 * (Lx - R b1 Ly) = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 h.t1.ne'
  · linarith

lemma lim_cube (h : Dyn τ1 τ2 b1 b2 x y) {Lx Ly : ℝ} (hxL : Tendsto x atTop (𝓝 Lx))
    (hyL : Tendsto y atTop (𝓝 Ly)) : Lx ∈ Set.Icc (0:ℝ) 1 ∧ Ly ∈ Set.Icc (0:ℝ) 1 :=
  ⟨isClosed_Icc.mem_of_tendsto hxL (Eventually.of_forall fun t => (h.cube t).1),
   isClosed_Icc.mem_of_tendsto hyL (Eventually.of_forall fun t => (h.cube t).2)⟩

/-- geometric rate once bidder 2 is uncapped-at-one and `y ≥ 1/2` -/
lemma rate_cap (h : Dyn τ1 τ2 b1 b2 x y) (Lx : ℝ) (hLx : Lx = R b1 1) (T : ℕ)
    (hT : ∀ t, T ≤ t → R b2 (x t) = 1 ∧ 1 / 2 ≤ y t) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ t, T ≤ t → |x t - Lx| + |y t - 1| ≤ C * q ^ (t - T) := by
  set M : ℝ := max 1 (4 * b1) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM4 : 4 * b1 ≤ M := le_max_right _ _
  set q : ℝ := max (1 - τ1 / 2) (1 - τ2) with hq
  have hq1 : 1 - τ1 / 2 ≤ q := le_max_left _ _
  have hq2 : 1 - τ2 ≤ q := le_max_right _ _
  have ht1 := h.τ1_lt
  have ht2 := h.τ2_lt
  have hq0 : 0 < q := lt_of_lt_of_le (by linarith) hq1
  have hqlt : q < 1 := max_lt (by linarith [h.t1]) (by linarith [h.t2])
  have hR0 := R_nonneg (b := b1) (z := 1) h.hb1
  have hR1 := R_le_one (b := b1) (z := 1) h.hb1
  have claim : ∀ k, |y (T + k) - 1| ≤ q ^ k ∧ |x (T + k) - Lx| ≤ M * q ^ k := by
    intro k
    induction k with
    | zero =>
      obtain ⟨⟨a0, a1⟩, ⟨c0, c1⟩⟩ := h.cube T
      simp only [add_zero, pow_zero, mul_one]
      constructor
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hTk := hT (T + k) (Nat.le_add_right _ _)
      obtain ⟨_, ⟨hy0, hy1⟩⟩ := h.cube (T + k)
      have hqk : 0 ≤ q ^ k := pow_nonneg hq0.le k
      rw [show T + (k + 1) = (T + k) + 1 by ring]
      constructor
      · rw [h.hy, hTk.1]
        have e : (1 - τ2) * y (T + k) + τ2 * 1 - 1 = (1 - τ2) * (y (T + k) - 1) := by ring
        rw [e, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - τ2), pow_succ]
        calc (1 - τ2) * |y (T + k) - 1| ≤ q * q ^ k := mul_le_mul hq2 ih1 (abs_nonneg _) hq0.le
          _ = q ^ k * q := mul_comm _ _
      · rw [h.hx]
        have hl := R_lip1 h.hb1 hTk.2 hy1
        have e : (1 - τ1) * x (T + k) + τ1 * R b1 (y (T + k)) - Lx =
            (1 - τ1) * (x (T + k) - Lx) + τ1 * (R b1 (y (T + k)) - R b1 1) := by rw [hLx]; ring
        rw [e]
        have hy' : 1 - y (T + k) ≤ q ^ k := by have := (abs_le.1 ih1).1; linarith
        have hl' : |R b1 (y (T + k)) - R b1 1| ≤ 2 * b1 * q ^ k :=
          hl.trans (mul_le_mul_of_nonneg_left hy' (by linarith [h.hb1]))
        have h1 : 0 ≤ 1 - τ1 := by linarith
        calc |(1 - τ1) * (x (T + k) - Lx) + τ1 * (R b1 (y (T + k)) - R b1 1)|
            ≤ (1 - τ1) * |x (T + k) - Lx| + τ1 * |R b1 (y (T + k)) - R b1 1| := by
              refine (abs_add_le _ _).trans (le_of_eq ?_)
              rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_pos h.t1]
          _ ≤ (1 - τ1) * (M * q ^ k) + τ1 * (2 * b1 * q ^ k) :=
              add_le_add (mul_le_mul_of_nonneg_left ih2 h1) (mul_le_mul_of_nonneg_left hl' h.t1.le)
          _ ≤ (1 - τ1 / 2) * (M * q ^ k) := by
              nlinarith [mul_le_mul_of_nonneg_left hM4 (mul_nonneg h.t1.le hqk)]
          _ ≤ q * (M * q ^ k) := mul_le_mul_of_nonneg_right hq1 (by positivity)
          _ = M * q ^ (k + 1) := by ring
  refine ⟨M + 1, q, hq0, hqlt, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_sub_cancel_left]
  obtain ⟨c1, c2⟩ := claim k
  linarith

/-- equal budgets, region `p ≥ b` from time `T` on -/
lemma rate_above (h : Dyn τ1 τ2 b1 b1 x y) (T : ℕ) (hab : ∀ t, T ≤ t → b1 ≤ x t * y t)
    {Lx Ly : ℝ} (hxL : Tendsto x atTop (𝓝 Lx)) (hyL : Tendsto y atTop (𝓝 Ly))
    (hfix : Lx * Ly = b1) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ t, T ≤ t → |x t - Lx| + |y t - Ly| ≤ C * q ^ (t - T) := by
  have ht1 := h.τ1_lt
  have ht2 := h.τ2_lt
  have hb := h.hb1
  obtain ⟨⟨hLx0, hLx1⟩, ⟨hLy0, hLy1⟩⟩ := h.lim_cube hxL hyL
  set A : ℝ := (1 - τ1) * (1 - τ2) with hA
  have hA0 : 0 < A := mul_pos (by linarith) (by linarith)
  have hA1 : A < 1 := by nlinarith [h.t1, h.t2]
  -- monotone tails
  have hxm : Antitone fun k => x (k + T) := antitone_nat_of_succ_le fun k => by
    have := h.x_dn (k + T) (hab _ (by omega)); rwa [show k + 1 + T = k + T + 1 by ring]
  have hym : Antitone fun k => y (k + T) := antitone_nat_of_succ_le fun k => by
    have := h.y_dn (k + T) (hab _ (by omega)); rwa [show k + 1 + T = k + T + 1 by ring]
  have hxL' : Tendsto (fun k => x (k + T)) atTop (𝓝 Lx) := (tendsto_add_atTop_iff_nat T).2 hxL
  have hyL' : Tendsto (fun k => y (k + T)) atTop (𝓝 Ly) := (tendsto_add_atTop_iff_nat T).2 hyL
  have hxge : ∀ k, Lx ≤ x (k + T) := fun k => hxm.le_of_tendsto hxL' k
  have hyge : ∀ k, Ly ≤ y (k + T) := fun k => hym.le_of_tendsto hyL' k
  -- product contraction
  have step : ∀ t, T ≤ t → x (t + 1) * y (t + 1) - b1 ≤ A * (x t * y t - b1) := by
    intro t ht
    have hp := hab t ht
    obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := h.cube t
    have hyb : b1 ≤ y t := by nlinarith
    have hxb : b1 ≤ x t := by nlinarith
    have hy : 0 < y t := hb.trans_le hyb
    have hx : 0 < x t := hb.trans_le hxb
    have e : x (t + 1) * y (t + 1) =
        ((1 - τ1) * x t + τ1 * (b1 / y t)) * ((1 - τ2) * y t + τ2 * (b1 / x t)) := by
      rw [h.hx t, h.hy t, R_eq_div hb hyb, R_eq_div hb hxb]
    rw [e, key_prod τ1 τ2 b1 (x t) (y t) hx hy]
    have hp0 : 0 < x t * y t := mul_pos hx hy
    rw [div_le_iff₀ hp0]
    have : 0 ≤ (x t * y t - b1) * (τ1 * τ2 * b1) :=
      mul_nonneg (by linarith) (by have := h.t1; have := h.t2; positivity)
    nlinarith
  have claim : ∀ k, x (k + T) * y (k + T) - b1 ≤ A ^ k := by
    intro k
    induction k with
    | zero =>
      obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := h.cube T
      simp only [zero_add, pow_zero]; nlinarith
    | succ k ih =>
      have := step (k + T) (by omega)
      rw [show k + 1 + T = k + T + 1 by ring, pow_succ]
      nlinarith [hab (k + T) (by omega)]
  refine ⟨1 / b1, A, hA0, hA1, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_sub_cancel_left, show T + k = k + T by ring]
  have c := claim k
  have hxk := hxge k
  have hyk := hyge k
  obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := h.cube (k + T)
  have hp := hab (k + T) (by omega)
  have hyb : b1 ≤ y (k + T) := by nlinarith
  have hLxb : b1 ≤ Lx := by nlinarith
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  have hdec : x (k + T) * y (k + T) - b1 =
      (x (k + T) - Lx) * y (k + T) + Lx * (y (k + T) - Ly) := by rw [← hfix]; ring
  have h3 : b1 * ((x (k + T) - Lx) + (y (k + T) - Ly)) ≤ A ^ k := by
    nlinarith [mul_le_mul_of_nonneg_left hyb (by linarith : (0:ℝ) ≤ x (k + T) - Lx),
      mul_le_mul_of_nonneg_right hLxb (by linarith : (0:ℝ) ≤ y (k + T) - Ly)]
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hb]
  linarith

/-- equal budgets `b < 1`, trajectory stays below `b` forever -/
lemma rate_below (h : Dyn τ1 τ2 b1 b1 x y) (hb1 : b1 < 1) (hbel : ∀ t, x t * y t < b1)
    {Lx Ly : ℝ} (hxL : Tendsto x atTop (𝓝 Lx)) (hyL : Tendsto y atTop (𝓝 Ly))
    (hfix : Lx * Ly = b1) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ t, 1 ≤ t → |x t - Lx| + |y t - Ly| ≤ C * q ^ (t - 1) := by
  have ht1 := h.τ1_lt
  have ht2 := h.τ2_lt
  have hb := h.hb1
  obtain ⟨⟨hLx0, hLx1⟩, ⟨hLy0, hLy1⟩⟩ := h.lim_cube hxL hyL
  have hxm : Monotone x := monotone_nat_of_le_succ fun t => h.x_up t (hbel t).le
  have hym : Monotone y := monotone_nat_of_le_succ fun t => h.y_up t (hbel t).le
  have hxle : ∀ t, x t ≤ Lx := fun t => hxm.ge_of_tendsto hxL t
  have hyle : ∀ t, y t ≤ Ly := fun t => hym.ge_of_tendsto hyL t
  set u : ℝ := min τ1 τ2 with hu
  have hu0 : 0 < u := lt_min h.t1 h.t2
  have hu1 : u < 1 := (min_le_left _ _).trans_lt ht1
  have hut1 : u ≤ τ1 := min_le_left _ _
  have hut2 : u ≤ τ2 := min_le_right _ _
  set sb := Real.sqrt b1 with hsb
  have hsb0 : 0 ≤ sb := Real.sqrt_nonneg _
  have hsb2 : sb ^ 2 = b1 := Real.sq_sqrt hb.le
  -- the square-root step
  have sstep : ∀ t, (1 - u) * Real.sqrt (x t * y t) + u * sb ≤
      Real.sqrt (x (t + 1) * y (t + 1)) := by
    intro t
    obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := h.cube t
    have hp := (hbel t).le
    set r1 := R b1 (y t)
    set r2 := R b1 (x t)
    have hr1 : x t ≤ r1 := R_up hb hx1 hp
    have hr2 : y t ≤ r2 := R_up hb hy1 (by rw [mul_comm]; exact hp)
    have hrr : b1 ≤ r1 * r2 := R_prod hb hb1.le hx1 hy1 hp
    set P := (1 - u) * x t + u * r1
    set Q := (1 - u) * y t + u * r2
    have hr10' : 0 ≤ r1 := hx0.trans hr1
    have hr20' : 0 ≤ r2 := hy0.trans hr2
    have h1u : 0 ≤ 1 - u := by linarith
    have hP0 : 0 ≤ P := add_nonneg (mul_nonneg h1u hx0) (mul_nonneg hu0.le hr10')
    have hQ0 : 0 ≤ Q := add_nonneg (mul_nonneg h1u hy0) (mul_nonneg hu0.le hr20')
    have hxP : P ≤ x (t + 1) := by
      rw [h.hx t]; nlinarith [mul_le_mul_of_nonneg_right hut1 (sub_nonneg.2 hr1)]
    have hyQ : Q ≤ y (t + 1) := by
      rw [h.hy t]; nlinarith [mul_le_mul_of_nonneg_right hut2 (sub_nonneg.2 hr2)]
    set sp := Real.sqrt (x t * y t)
    have hsp0 : 0 ≤ sp := Real.sqrt_nonneg _
    have hsp2 : sp ^ 2 = x t * y t := Real.sq_sqrt (by positivity)
    have hr10 : 0 ≤ r1 := hx0.trans hr1
    have hr20 : 0 ≤ r2 := hy0.trans hr2
    set Aa := x t * r2
    set Bb := y t * r1
    have hAa : 0 ≤ Aa := by positivity
    have hBb : 0 ≤ Bb := by positivity
    have hAB : (sp * sb) ^ 2 ≤ Aa * Bb := by
      rw [mul_pow, hsp2, hsb2]
      have : Aa * Bb = (x t * y t) * (r1 * r2) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hrr (by positivity)
    have h4 : (2 * (sp * sb)) ^ 2 ≤ (Aa + Bb) ^ 2 := by nlinarith [sq_nonneg (Aa - Bb)]
    have h5 : 2 * (sp * sb) ≤ Aa + Bb := by
      have := Real.sqrt_le_sqrt h4
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at this
    have hPQ : ((1 - u) * sp + u * sb) ^ 2 ≤ P * Q := by
      have e : P * Q = (1 - u) ^ 2 * (x t * y t) + u * (1 - u) * (Aa + Bb) + u ^ 2 * (r1 * r2) := by
        simp only [P, Q, Aa, Bb]; ring
      have e2 : ((1 - u) * sp + u * sb) ^ 2 =
          (1 - u) ^ 2 * sp ^ 2 + u * (1 - u) * (2 * (sp * sb)) + u ^ 2 * sb ^ 2 := by ring
      rw [e, e2, hsp2, hsb2]
      have hu' : 0 ≤ u * (1 - u) := mul_nonneg hu0.le (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left h5 hu', mul_le_mul_of_nonneg_left hrr (sq_nonneg u)]
    have hfin : P * Q ≤ x (t + 1) * y (t + 1) := mul_le_mul hxP hyQ hQ0 (hP0.trans hxP)
    have := Real.sqrt_le_sqrt (hPQ.trans hfin)
    rwa [Real.sqrt_sq (by have : 0 ≤ 1 - u := by linarith
                          positivity)] at this
  have hsle : ∀ t, Real.sqrt (x t * y t) ≤ sb := fun t => Real.sqrt_le_sqrt (hbel t).le
  have claim : ∀ k, sb - Real.sqrt (x (k + 1) * y (k + 1)) ≤ (1 - u) ^ k * sb := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, zero_add]
      linarith [Real.sqrt_nonneg (x 1 * y 1)]
    | succ k ih =>
      have := sstep (k + 1)
      rw [pow_succ]
      nlinarith
  refine ⟨2 * b1 / (τ1 * b1), 1 - u, by linarith, by linarith, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_sub_cancel_left, add_comm 1 k]
  have c := claim k
  have hxk := hxle (k + 1)
  have hyk := hyle (k + 1)
  obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := h.cube (k + 1)
  have hfl := h.floor_x k
  rw [min_eq_left hb1.le] at hfl
  have hLyb : b1 ≤ Ly := by rw [← hfix]; exact mul_le_of_le_one_left hLy0 hLx1
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  set p := x (k + 1) * y (k + 1)
  have hp0 : 0 ≤ p := by positivity
  set sp := Real.sqrt p
  have hsp2 : sp ^ 2 = p := Real.sq_sqrt hp0
  have hsp0 : 0 ≤ sp := Real.sqrt_nonneg _
  have hsps : sp ≤ sb := hsle (k + 1)
  have hbp : b1 - p ≤ 2 * sb * ((1 - u) ^ k * sb) := by
    have : b1 - p = (sb - sp) * (sb + sp) := by rw [← hsb2, ← hsp2]; ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right c (by linarith : (0:ℝ) ≤ sb + sp)]
  have hdec : b1 - p = (Lx - x (k + 1)) * Ly + x (k + 1) * (Ly - y (k + 1)) := by
    rw [← hfix]; ring
  have hd : 0 < τ1 * b1 := mul_pos h.t1 hb
  have h3 : τ1 * b1 * ((Lx - x (k + 1)) + (Ly - y (k + 1))) ≤ b1 - p := by
    rw [hdec]
    have hτb : τ1 * b1 ≤ Ly := (mul_le_of_le_one_left hb.le ht1.le).trans hLyb
    have e1 := mul_le_mul_of_nonneg_right hτb (by linarith : (0:ℝ) ≤ Lx - x (k + 1))
    have e2 := mul_le_mul_of_nonneg_right hfl (by linarith : (0:ℝ) ≤ Ly - y (k + 1))
    calc τ1 * b1 * ((Lx - x (k + 1)) + (Ly - y (k + 1)))
        = τ1 * b1 * (Lx - x (k + 1)) + τ1 * b1 * (Ly - y (k + 1)) := by ring
      _ ≤ Ly * (Lx - x (k + 1)) + x (k + 1) * (Ly - y (k + 1)) := add_le_add e1 e2
      _ = (Lx - x (k + 1)) * Ly + x (k + 1) * (Ly - y (k + 1)) := by ring
  have e : 2 * sb * ((1 - u) ^ k * sb) = 2 * b1 * (1 - u) ^ k := by rw [← hsb2]; ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  have e3 : (-(x (k + 1) - Lx) + -(y (k + 1) - Ly)) * (τ1 * b1) =
      τ1 * b1 * ((Lx - x (k + 1)) + (Ly - y (k + 1))) := by ring
  rw [e3]
  linarith

end Dyn


namespace Dyn

variable {τ1 τ2 b1 b2 : ℝ} {x y : ℕ → ℝ}

theorem main_le (h : Dyn τ1 τ2 b1 b2 x y) (h12 : b1 ≤ b2) :
    ∃ Lx Ly : ℝ, Tendsto x atTop (𝓝 Lx) ∧ Tendsto y atTop (𝓝 Ly) ∧
      Lx = R b1 Ly ∧ Ly = R b2 Lx ∧
      ∃ T : ℕ, ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ t, T ≤ t → |x t - Lx| + |y t - Ly| ≤ C * q ^ (t - T) := by
  obtain ⟨Lx, hxL⟩ := conv_of_var (fun N => (h.var_le h12 N).1)
  obtain ⟨Ly, hyL⟩ := conv_of_var (fun N => (h.var_le h12 N).2)
  have fx := h.fix_x hxL hyL
  have fy := h.swap.fix_x hyL hxL
  obtain ⟨⟨hLx0, hLx1⟩, ⟨hLy0, hLy1⟩⟩ := h.lim_cube hxL hyL
  have hb1 := h.hb1
  have hb2 := h.hb2
  refine ⟨Lx, Ly, hxL, hyL, fx, fy, ?_⟩
  by_cases hcap : b1 < b2 ∨ 1 ≤ b1
  · have hLxb : Lx ≤ b2 := by
      by_contra hc
      push Not at hc
      rcases hcap with hlt | hge
      · have hLy : Ly = b2 / Lx := by rw [fy, R_eq_div hb2 hc.le]
        have hLx0' : 0 < Lx := hb2.trans hc
        have hp : Lx * Ly = b2 := by rw [hLy]; field_simp
        rw [fx] at hp
        unfold R at hp
        split_ifs at hp with hh
        · rw [one_mul] at hp; linarith
        · push Not at hh
          rw [div_mul_cancel₀ _ (hb1.trans hh).ne'] at hp; linarith
      · linarith
    have hLy1' : Ly = 1 := by rw [fy]; unfold R; rw [if_pos hLxb]
    have hLxR : Lx = R b1 1 := by rw [fx, hLy1']
    have ev1 : ∀ᶠ t in atTop, x t ≤ b2 := by
      rcases hcap with hlt | hge
      · by_cases h1 : (1:ℝ) ≤ b1
        · exact Eventually.of_forall fun t => ((h.cube t).1.2.trans h1).trans h12
        · have hLb : Lx < b2 := by
            rw [hLxR]; unfold R; rw [if_neg h1, div_one]; exact hlt
          exact (hxL.eventually (gt_mem_nhds hLb)).mono fun t ht => ht.le
      · exact Eventually.of_forall fun t => ((h.cube t).1.2.trans hge).trans h12
    have ev2 : ∀ᶠ t in atTop, 1 / 2 < y t := by
      rw [hLy1'] at hyL
      exact hyL.eventually (lt_mem_nhds (by norm_num))
    obtain ⟨T, hT⟩ := eventually_atTop.1 (ev1.and ev2)
    obtain ⟨C, q, hq0, hq1, hr⟩ := h.rate_cap Lx hLxR T (fun t ht => by
      obtain ⟨a1, a2⟩ := hT t ht
      exact ⟨by unfold R; rw [if_pos a1], a2.le⟩)
    exact ⟨T, C, q, hq0, hq1, fun t ht => by rw [hLy1']; exact hr t ht⟩
  · push Not at hcap
    obtain ⟨hge, hlt⟩ := hcap
    have heq : b2 = b1 := le_antisymm hge h12
    subst heq
    have hfix : Lx * Ly = b2 := by
      by_cases hc : Ly ≤ b2
      · have hLx : Lx = 1 := by rw [fx]; unfold R; rw [if_pos hc]
        have hLy : Ly = b2 := by
          rw [fy, hLx]; unfold R; rw [if_neg (not_le.2 hlt), div_one]
        rw [hLx, hLy, one_mul]
      · push Not at hc
        rw [fx, R_eq_div hb2 hc.le, div_mul_cancel₀ _ (hb2.trans hc).ne']
    by_cases hex : ∃ T, b2 ≤ x T * y T
    · obtain ⟨T, hT⟩ := hex
      have hab : ∀ t, T ≤ t → b2 ≤ x t * y t := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact hT
        | succ t _ ih => exact h.inv1 le_rfl t ih
      obtain ⟨C, q, hq0, hq1, hr⟩ := h.rate_above T hab hxL hyL hfix
      exact ⟨T, C, q, hq0, hq1, hr⟩
    · push Not at hex
      obtain ⟨C, q, hq0, hq1, hr⟩ := h.rate_below hlt hex hxL hyL hfix
      exact ⟨1, C, q, hq0, hq1, hr⟩

theorem main (h : Dyn τ1 τ2 b1 b2 x y) :
    (∀ N, ∑ t ∈ range N, |x (t + 1) - x t| ≤ 3) ∧ (∀ N, ∑ t ∈ range N, |y (t + 1) - y t| ≤ 3) ∧
    ∃ Lx Ly : ℝ, Tendsto x atTop (𝓝 Lx) ∧ Tendsto y atTop (𝓝 Ly) ∧
      Lx = R b1 Ly ∧ Ly = R b2 Lx ∧
      ∃ T : ℕ, ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ t, T ≤ t → |x t - Lx| + |y t - Ly| ≤ C * q ^ (t - T) := by
  rcases le_total b1 b2 with h12 | h21
  · exact ⟨fun N => (h.var_le h12 N).1, fun N => (h.var_le h12 N).2, h.main_le h12⟩
  · obtain ⟨Ly, Lx, hyL, hxL, fy, fx, T, C, q, hq0, hq1, hr⟩ := h.swap.main_le h21
    refine ⟨fun N => (h.swap.var_le h21 N).2, fun N => (h.swap.var_le h21 N).1,
      Lx, Ly, hxL, hyL, fx, fy, T, C, q, hq0, hq1, fun t ht => ?_⟩
    rw [add_comm]; exact hr t ht

end Dyn

end AutobidSPPE.T319

namespace AutobidSPPE.T319
open AutobidSPPE AutobidSPPE.Supplement MeasureTheory

lemma rr_eq_R (ρ β y : ℝ) (hρ : 0 < ρ) (hβ : 0 < β) : rr ρ (y * β) = R (ρ / β) y := by
  unfold rr R
  have e : y * β ≤ ρ ↔ y ≤ ρ / β := by rw [le_div_iff₀ hβ]
  by_cases h : y ≤ ρ / β
  · rw [if_pos (e.2 h), if_pos h]
  · rw [if_neg (fun h' => h (e.1 h')), if_neg h]
    have hy : 0 < y := lt_of_lt_of_le (div_pos hρ hβ) (le_of_not_ge h)
    field_simp

lemma fixed_spte {n : ℕ} (vbar ρ : Fin n → ℝ) (hv : ∀ k, 0 < vbar k) (hρ : ∀ k, 0 < ρ k)
    (tie : TieRule n) (α : Fin n → ℝ) (hα : ∀ k, α k ∈ Set.Icc (0:ℝ) 1)
    (hfix : ∀ j, responseT vbar ρ tie α j = α j) : IsBayesianSPTE vbar ρ tie α := by
  refine ⟨hα, fun j => ?_⟩
  have hr := hfix j
  rw [resp_eq _ _ _ _ _ (hρ j)] at hr
  have hfe := (feas_iff (ρ j) (Bf vbar tie α j) (α j) (hρ j)).2 ⟨(hα j).1, hr.ge⟩
  refine ⟨by rw [spend_eq]; exact hfe.2, fun a ha hf => ?_⟩
  rw [spend_upd] at hf
  have hle := ((feas_iff _ _ _ (hρ j)).1 ⟨ha, hf⟩).2
  have hV := (Vf_pos vbar hv tie α hα j).le
  rw [loss_eq, loss_upd]
  rw [hr] at hle
  nlinarith

lemma coef_pos {n : ℕ} (vbar : Fin n → ℝ) (hv : ∀ k, 0 < vbar k) (j k : Fin n) :
    0 < coefT vbar j {k} := by
  rw [coef_beta vbar hv]
  apply div_pos _ (hv k)
  have hm0 : 0 < min (vbar j) (vbar k) := lt_min (hv j) (hv k)
  have hmj : min (vbar j) (vbar k) ≤ vbar j := min_le_left _ _
  set m := min (vbar j) (vbar k)
  have hvj := hv j
  have : m ^ 3 / (3 * vbar j) ≤ m ^ 2 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have := mul_le_mul_of_nonneg_left hmj (sq_nonneg m)
    nlinarith
  nlinarith [pow_pos hm0 2]

lemma resp_two (vbar ρ : Fin 2 → ℝ) (hv : ∀ k, 0 < vbar k) (hρ : ∀ k, 0 < ρ k)
    (tie : TieRule 2) (α : Fin 2 → ℝ) (j k : Fin 2) (hjk : j ≠ k) :
    responseT vbar ρ tie α j = R (ρ j / coefT vbar j {k}) (α k) := by
  rw [resp_eq _ _ _ _ _ (hρ j), Bf_two vbar tie α j k hjk,
    Kf_eq vbar hv tie _ j (Finset.mem_univ _)]
  have hE : (Finset.univ : Finset (Fin 2)).erase j = {k} := by
    ext l; fin_cases l <;> fin_cases j <;> fin_cases k <;> simp_all
  rw [hE, rr_eq_R _ _ _ (hρ j) (coef_pos vbar hv j k)]

lemma norm_sq_le (v : Fin 2 → ℝ) : ‖v‖ ^ 2 ≤ ∑ i, v i ^ 2 := by
  have hs : ‖v‖ ≤ Real.sqrt (∑ i, v i ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => v i ^ 2)
      (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))
  calc ‖v‖ ^ 2 ≤ (Real.sqrt (∑ i, v i ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
    _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)

lemma sqrt_two_le (a b : ℝ) : Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + |b| := by
  rw [show |a| + |b| = Real.sqrt ((|a| + |b|) ^ 2) from
    (Real.sqrt_sq (by positivity)).symm]
  have h1 := mul_nonneg (abs_nonneg a) (abs_nonneg b)
  have h2 : a ^ 2 + b ^ 2 ≤ (|a| + |b|) ^ 2 := by nlinarith [sq_abs a, sq_abs b]
  exact Real.sqrt_le_sqrt h2

theorem main319 (vbar ρ : Fin 2 → ℝ) (hvbar : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i)
    (tie : TieRule 2) (τ : Fin 2 → ℝ) (hτ : ∀ i, 0 < τ i) (hτsum : τ 0 + τ 1 ≤ 1) :
    (∀ α0 : Fin 2 → ℝ, (∀ i, α0 i ∈ Set.Icc (0 : ℝ) 1) →
      ∃ αinf : Fin 2 → ℝ, IsBayesianSPTE vbar ρ tie αinf ∧
        Filter.Tendsto (iterateT vbar ρ tie τ α0) Filter.atTop (nhds αinf) ∧
        (∀ N : ℕ, ∑ t ∈ Finset.range N,
          ∑ i, (residualT vbar ρ tie (iterateT vbar ρ tie τ α0 t) i) ^ 2 ≤ 3 * (1 / τ 0 + 1 / τ 1)) ∧
        (∀ N : ℕ, 1 ≤ N → ∃ t < N,
          ‖residualT vbar ρ tie (iterateT vbar ρ tie τ α0 t)‖ ^ 2 ≤ 3 * (1 / τ 0 + 1 / τ 1) / N) ∧
        ∃ (T : ℕ) (C₂ q : ℝ), 0 < q ∧ q < 1 ∧ ∀ t : ℕ, T ≤ t →
          Real.sqrt (∑ i, (iterateT vbar ρ tie τ α0 t i - αinf i) ^ 2) ≤ C₂ * q ^ (t - T)) ∧
    (let v0 : ℝ := min (vbar 0) (vbar 1)
     let β : Fin 2 → ℝ := fun i =>
       if i = 0 then v0 ^ 2 / (2 * vbar 1) - v0 ^ 3 / (3 * vbar 0 * vbar 1)
       else v0 ^ 2 / (2 * vbar 0) - v0 ^ 3 / (3 * vbar 0 * vbar 1)
     ρ 0 / β 0 = ρ 1 / β 1 → ρ 0 / β 0 < 1 →
       ∃ α0 α0' L L' : Fin 2 → ℝ, (∀ i, α0 i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ i, α0' i ∈ Set.Icc (0 : ℝ) 1) ∧
         Filter.Tendsto (iterateT vbar ρ tie τ α0) Filter.atTop (nhds L) ∧
         Filter.Tendsto (iterateT vbar ρ tie τ α0') Filter.atTop (nhds L') ∧ L ≠ L') := by
  have hτ1 : ∀ j, 0 < τ j ∧ τ j ≤ 1 := Fin.forall_fin_two.2
    ⟨⟨hτ 0, by linarith [hτ 1]⟩, ⟨hτ 1, by linarith [hτ 0]⟩⟩
  refine ⟨fun α0 h0 => ?_, ?_⟩
  · have hb0 : 0 < ρ 0 / coefT vbar 0 {1} := div_pos (hρ 0) (coef_pos vbar hvbar 0 1)
    have hb1 : 0 < ρ 1 / coefT vbar 1 {0} := div_pos (hρ 1) (coef_pos vbar hvbar 1 0)
    have r0 : ∀ a : Fin 2 → ℝ, responseT vbar ρ tie a 0 = R (ρ 0 / coefT vbar 0 {1}) (a 1) :=
      fun a => resp_two vbar ρ hvbar hρ tie a 0 1 (by decide)
    have r1 : ∀ a : Fin 2 → ℝ, responseT vbar ρ tie a 1 = R (ρ 1 / coefT vbar 1 {0}) (a 0) :=
      fun a => resp_two vbar ρ hvbar hρ tie a 1 0 (by decide)
    have hD : Dyn (τ 0) (τ 1) (ρ 0 / coefT vbar 0 {1}) (ρ 1 / coefT vbar 1 {0})
        (fun t => iterateT vbar ρ tie τ α0 t 0) (fun t => iterateT vbar ρ tie τ α0 t 1) :=
      { t1 := hτ 0, t2 := hτ 1, ts := hτsum, hb1 := hb0, hb2 := hb1, x0 := h0 0, y0 := h0 1,
        hx := fun t => by
          show iterateT vbar ρ tie τ α0 (t + 1) 0 = (1 - τ 0) * iterateT vbar ρ tie τ α0 t 0 +
            τ 0 * R (ρ 0 / coefT vbar 0 {1}) (iterateT vbar ρ tie τ α0 t 1)
          rw [iter_succ, r0]
        hy := fun t => by
          show iterateT vbar ρ tie τ α0 (t + 1) 1 = (1 - τ 1) * iterateT vbar ρ tie τ α0 t 1 +
            τ 1 * R (ρ 1 / coefT vbar 1 {0}) (iterateT vbar ρ tie τ α0 t 0)
          rw [iter_succ, r1] }
    obtain ⟨vx, vy, Lx, Ly, hxL, hyL, fx, fy, T, C, q, hq0, hq1, hr⟩ := hD.main
    obtain ⟨hLx, hLy⟩ := hD.lim_cube hxL hyL
    have hcubeT := iter_cube vbar ρ hρ tie τ hτ1 α0 h0
    have hres : ∀ t (i : Fin 2), (residualT vbar ρ tie (iterateT vbar ρ tie τ α0 t) i) ^ 2 ≤
        |iterateT vbar ρ tie τ α0 (t + 1) i - iterateT vbar ρ tie τ α0 t i| / τ i := by
      intro t i
      have ha := hcubeT t i
      have hr := rr_mem (ρ i) (Bf vbar tie (iterateT vbar ρ tie τ α0 t) i) (hρ i)
      rw [← resp_eq _ _ _ _ _ (hρ i)] at hr
      unfold residualT
      rw [iter_succ, le_div_iff₀ (hτ i)]
      set a := iterateT vbar ρ tie τ α0 t i
      set r := responseT vbar ρ tie (iterateT vbar ρ tie τ α0 t) i
      have e : (1 - τ i) * a + τ i * r - a = τ i * (r - a) := by ring
      rw [e, abs_mul, abs_of_pos (hτ i), abs_sub_comm r a]
      have h1 : |a - r| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hr.1, hr.2]
      have h2 : (a - r) ^ 2 ≤ |a - r| := by
        rw [← sq_abs]; nlinarith [abs_nonneg (a - r)]
      have := mul_le_mul_of_nonneg_right h2 (hτ i).le
      linarith
    have hsum : ∀ N : ℕ, ∑ t ∈ Finset.range N,
        ∑ i, (residualT vbar ρ tie (iterateT vbar ρ tie τ α0 t) i) ^ 2 ≤ 3 * (1 / τ 0 + 1 / τ 1) := by
      intro N
      calc ∑ t ∈ Finset.range N, ∑ i, (residualT vbar ρ tie (iterateT vbar ρ tie τ α0 t) i) ^ 2
          ≤ ∑ t ∈ Finset.range N,
            (|iterateT vbar ρ tie τ α0 (t + 1) 0 - iterateT vbar ρ tie τ α0 t 0| / τ 0 +
             |iterateT vbar ρ tie τ α0 (t + 1) 1 - iterateT vbar ρ tie τ α0 t 1| / τ 1) := by
            apply Finset.sum_le_sum; intro t _
            rw [Fin.sum_univ_two]; exact add_le_add (hres t 0) (hres t 1)
        _ = (∑ t ∈ Finset.range N,
              |iterateT vbar ρ tie τ α0 (t + 1) 0 - iterateT vbar ρ tie τ α0 t 0|) / τ 0 +
            (∑ t ∈ Finset.range N,
              |iterateT vbar ρ tie τ α0 (t + 1) 1 - iterateT vbar ρ tie τ α0 t 1|) / τ 1 := by
            rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
        _ ≤ 3 / τ 0 + 3 / τ 1 := by
            exact add_le_add ((div_le_div_iff_of_pos_right (hτ 0)).2 (vx N))
              ((div_le_div_iff_of_pos_right (hτ 1)).2 (vy N))
        _ = 3 * (1 / τ 0 + 1 / τ 1) := by ring
    refine ⟨![Lx, Ly], ?_, ?_, hsum, ?_, ?_⟩
    · refine fixed_spte vbar ρ hvbar hρ tie _ (Fin.forall_fin_two.2 ⟨hLx, hLy⟩)
        (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · rw [r0]; simp [fx]
      · rw [r1]; simp [fy]
    · exact tendsto_pi_nhds.2 (Fin.forall_fin_two.2 ⟨hxL, hyL⟩)
    · intro N hN
      by_contra hcon
      push Not at hcon
      have hlt := Finset.sum_lt_sum_of_nonempty (s := Finset.range N)
        (Finset.nonempty_range_iff.2 (by omega)) (fun t ht => hcon t (Finset.mem_range.1 ht))
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
      have hN' : (0:ℝ) < N := by exact_mod_cast hN
      have e : (N:ℝ) * (3 * (1 / τ 0 + 1 / τ 1) / N) = 3 * (1 / τ 0 + 1 / τ 1) := by
        field_simp
      have := Finset.sum_le_sum (s := Finset.range N)
        (fun t _ => norm_sq_le (residualT vbar ρ tie (iterateT vbar ρ tie τ α0 t)))
      linarith [hsum N]
    · refine ⟨T, C, q, hq0, hq1, fun t ht => le_trans ?_ (hr t ht)⟩
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact sqrt_two_le _ _
  · intro v0 β hEq hlt
    have hβ0 : β 0 = coefT vbar 0 {1} := by
      rw [coef_beta vbar hvbar]
      simp only [β, v0, if_pos]
      have := hvbar 0; have := hvbar 1
      field_simp
    have hβ1 : β 1 = coefT vbar 1 {0} := by
      rw [coef_beta vbar hvbar, min_comm (vbar 1)]
      simp only [β, v0]
      have := hvbar 0; have := hvbar 1
      simp
      field_simp
    have hb : 0 < ρ 0 / β 0 := div_pos (hρ 0) (by rw [hβ0]; exact coef_pos vbar hvbar 0 1)
    have r0 : ∀ a : Fin 2 → ℝ, responseT vbar ρ tie a 0 = R (ρ 0 / β 0) (a 1) := fun a => by
      rw [resp_two vbar ρ hvbar hρ tie a 0 1 (by decide), ← hβ0]
    have r1 : ∀ a : Fin 2 → ℝ, responseT vbar ρ tie a 1 = R (ρ 0 / β 0) (a 0) := fun a => by
      rw [resp_two vbar ρ hvbar hρ tie a 1 0 (by decide), ← hβ1, ← hEq]
    have hRb1 : R (ρ 0 / β 0) 1 = ρ 0 / β 0 := by
      unfold R; rw [if_neg (not_le.2 hlt), div_one]
    have hRbb : R (ρ 0 / β 0) (ρ 0 / β 0) = 1 := by unfold R; rw [if_pos le_rfl]
    have const : ∀ a : Fin 2 → ℝ, (∀ j, responseT vbar ρ tie a j = a j) →
        iterateT vbar ρ tie τ a = fun _ => a := by
      intro a ha
      funext t
      induction t with
      | zero => rfl
      | succ t ih => funext j; rw [iter_succ, ih, ha j]; ring
    have f1 : ∀ j, responseT vbar ρ tie ![ρ 0 / β 0, 1] j = ![ρ 0 / β 0, 1] j :=
      Fin.forall_fin_two.2 ⟨by rw [r0]; simp [hRb1], by rw [r1]; simp [hRbb]⟩
    have f2 : ∀ j, responseT vbar ρ tie ![1, ρ 0 / β 0] j = ![1, ρ 0 / β 0] j :=
      Fin.forall_fin_two.2 ⟨by rw [r0]; simp [hRbb], by rw [r1]; simp [hRb1]⟩
    refine ⟨![ρ 0 / β 0, 1], ![1, ρ 0 / β 0], ![ρ 0 / β 0, 1], ![1, ρ 0 / β 0],
      Fin.forall_fin_two.2 ⟨⟨hb.le, hlt.le⟩, ⟨zero_le_one, le_rfl⟩⟩,
      Fin.forall_fin_two.2 ⟨⟨zero_le_one, le_rfl⟩, ⟨hb.le, hlt.le⟩⟩, ?_, ?_, ?_⟩
    · rw [const _ f1]; exact tendsto_const_nhds
    · rw [const _ f2]; exact tendsto_const_nhds
    · intro h
      have := congrFun h 0
      simp at this
      linarith

end AutobidSPPE.T319

open AutobidSPPE AutobidSPPE.Supplement

theorem solution (vbar ρ : Fin 2 → ℝ) (hvbar : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i)
    (tie : TieRule 2) (τ : Fin 2 → ℝ) (hτ : ∀ i, 0 < τ i) (hτsum : τ 0 + τ 1 ≤ 1) :
    (∀ α0 : Fin 2 → ℝ, (∀ i, α0 i ∈ Set.Icc (0 : ℝ) 1) →
      ∃ αinf : Fin 2 → ℝ, IsBayesianSPTE vbar ρ tie αinf ∧
        Filter.Tendsto (iterateT vbar ρ tie τ α0) Filter.atTop (nhds αinf) ∧
        (∀ N : ℕ, ∑ t ∈ Finset.range N,
          ∑ i, (residualT vbar ρ tie (iterateT vbar ρ tie τ α0 t) i) ^ 2 ≤ 3 * (1 / τ 0 + 1 / τ 1)) ∧
        (∀ N : ℕ, 1 ≤ N → ∃ t < N,
          ‖residualT vbar ρ tie (iterateT vbar ρ tie τ α0 t)‖ ^ 2 ≤ 3 * (1 / τ 0 + 1 / τ 1) / N) ∧
        ∃ (T : ℕ) (C₂ q : ℝ), 0 < q ∧ q < 1 ∧ ∀ t : ℕ, T ≤ t →
          Real.sqrt (∑ i, (iterateT vbar ρ tie τ α0 t i - αinf i) ^ 2) ≤ C₂ * q ^ (t - T)) ∧
    (let v0 : ℝ := min (vbar 0) (vbar 1)
     let β : Fin 2 → ℝ := fun i =>
       if i = 0 then v0 ^ 2 / (2 * vbar 1) - v0 ^ 3 / (3 * vbar 0 * vbar 1)
       else v0 ^ 2 / (2 * vbar 0) - v0 ^ 3 / (3 * vbar 0 * vbar 1)
     ρ 0 / β 0 = ρ 1 / β 1 → ρ 0 / β 0 < 1 →
       ∃ α0 α0' L L' : Fin 2 → ℝ, (∀ i, α0 i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ i, α0' i ∈ Set.Icc (0 : ℝ) 1) ∧
         Filter.Tendsto (iterateT vbar ρ tie τ α0) Filter.atTop (nhds L) ∧
         Filter.Tendsto (iterateT vbar ρ tie τ α0') Filter.atTop (nhds L') ∧ L ≠ L') :=
  AutobidSPPE.T319.main319 vbar ρ hvbar hρ tie τ hτ hτsum
