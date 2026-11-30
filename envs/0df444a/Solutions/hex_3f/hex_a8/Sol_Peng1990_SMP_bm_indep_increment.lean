-- Prove2me | solution 1 for Peng1990.SMP.bm_indep_increment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:34:21.988287+00:00
-- url     : https://prove2.me/submissions/4015a257-38ff-4066-9deb-54687026de00

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic

section
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix

namespace Peng1990.SMP

section BMHelpers

variable {Ω' : Type*}

noncomputable def bmDy (n : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌊t * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n

lemma bmDy_le (n : ℕ) (t : ℝ≥0) : bmDy n t ≤ t := by
  unfold bmDy
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

lemma tendsto_bmDy (t : ℝ≥0) : Tendsto (fun n => bmDy n t) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  have hlow : ∀ n : ℕ, (t : ℝ) - 1 / 2 ^ n ≤ (bmDy n t : ℝ) := by
    intro n
    have h1 := Nat.lt_floor_add_one (t * 2 ^ n)
    have h1' : (t : ℝ) * 2 ^ n < (⌊t * 2 ^ n⌋₊ : ℝ) + 1 := by exact_mod_cast h1
    have h2 : (bmDy n t : ℝ) = (⌊t * 2 ^ n⌋₊ : ℝ) / 2 ^ n := by
      unfold bmDy; push_cast; rfl
    rw [h2, le_div_iff₀ (by positivity), sub_mul, one_div, inv_mul_cancel₀ (by positivity)]
    linarith
  have hup : ∀ n : ℕ, (bmDy n t : ℝ) ≤ t := fun n => by exact_mod_cast bmDy_le n t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlow hup
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have he : (fun n : ℕ => (1 / 2 : ℝ) ^ n) = fun n => 1 / 2 ^ n := by
    funext n; rw [one_div_pow]
  rw [he] at h
  simpa using (tendsto_const_nhds (x := (t : ℝ))).sub h

lemma bm_dy_meas (i : ℝ≥0) (m : MeasurableSpace Ω') (B1 : ℝ≥0 → Ω' → ℝ)
    (hB1 : ∀ r ≤ i, Measurable[m] (B1 r)) (n : ℕ) :
    Measurable[Subtype.instMeasurableSpace.prod m]
      (fun p : Set.Iic i × Ω' => B1 (bmDy n p.1) p.2) := by
  classical
  let g : ℕ × Ω' → ℝ := fun q =>
    if ((q.1 : ℝ≥0) / 2 ^ n ≤ i) then B1 ((q.1 : ℝ≥0) / 2 ^ n) q.2 else 0
  have hg : Measurable g := by
    refine measurable_from_prod_countable_right (fun k => ?_)
    show Measurable fun y => if ((k : ℝ≥0) / 2 ^ n ≤ i) then B1 ((k : ℝ≥0) / 2 ^ n) y else 0
    by_cases hk : ((k : ℝ≥0) / 2 ^ n ≤ i)
    · simp only [hk, if_true]; exact hB1 _ hk
    · simp only [hk, if_false]; exact measurable_const
  have hφ : Measurable (fun p : Set.Iic i × Ω' => (⌊(p.1 : ℝ≥0) * 2 ^ n⌋₊, p.2)) := by
    refine Measurable.prodMk ?_ measurable_snd
    exact ((measurable_subtype_coe.comp measurable_fst).mul_const _).nat_floor
  have : (fun p : Set.Iic i × Ω' => B1 (bmDy n p.1) p.2) = g ∘
      (fun p : Set.Iic i × Ω' => (⌊(p.1 : ℝ≥0) * 2 ^ n⌋₊, p.2)) := by
    funext p
    have hp : bmDy n p.1 ≤ i := (bmDy_le n p.1).trans p.1.2
    simp only [Function.comp, g]
    split_ifs with h
    · rfl
    · exact (h hp).elim
  rw [this]
  exact hg.comp hφ

lemma bm_meas_limUnder {X : Type*} (mX : MeasurableSpace X) (f : ℕ → X → ℝ)
    (hf : ∀ n, Measurable[mX] (f n)) :
    Measurable[mX] (fun x => limUnder atTop (fun n => f n x)) :=
  (StronglyMeasurable.limUnder (fun n => (hf n).stronglyMeasurable)).measurable

lemma bm_meas_pi {α δ : Type*} {X : δ → Type*} [∀ a, MeasurableSpace (X a)]
    (m : MeasurableSpace α) (g : α → ∀ a, X a) (h : ∀ a, Measurable[m] fun x => g x a) :
    Measurable[m] g := measurable_pi_lambda g h

end BMHelpers

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem bm_measurable_filtration (hB : IsStdBrownian P B) {s t : ℝ≥0} (hst : s ≤ t) :
    StronglyMeasurable[brownianFiltration hB t] (B s) := by
  have h : Measurable[brownianFiltration hB t] (B s) := by
    refine Measurable.of_comap_le ?_
    exact le_iSup₂ (f := fun j (_ : j ≤ t) => MeasurableSpace.comap (B j) inferInstance) s hst
  exact h.stronglyMeasurable

theorem bm_indep_increment (hB : IsStdBrownian P B) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (brownianFiltration hB s)
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) P := by
  classical
  set F : Fin d → Ω → ℝ≥0 → ℝ := fun j ω r => B (s + r) ω j - B s ω j with hFdef
  set G : Fin d → Ω → Set.Iic s → ℝ := fun j ω r => B r ω j with hGdef
  set Z : Fin d → Ω → ℝ≥0 → ℝ := fun j ω r => B r ω j with hZdef
  have hZ : iIndepFun Z P := hB.indep
  have hFG : ∀ j, IndepFun (F j) (G j) P := fun j =>
    (hB.brownian j).toIsPreBrownianReal.indepFun_shift s
  have hFZ : ∀ j, MeasurableSpace.comap (F j) inferInstance ≤ MeasurableSpace.comap (Z j) inferInstance := by
    intro j
    refine Measurable.comap_le ?_
    have hz : Measurable[MeasurableSpace.comap (Z j) inferInstance] (Z j) := comap_measurable _
    refine bm_meas_pi _ _ (fun r => ?_)
    exact ((measurable_pi_apply (s + r)).comp hz).sub ((measurable_pi_apply s).comp hz)
  have hGZ : ∀ j, MeasurableSpace.comap (G j) inferInstance ≤ MeasurableSpace.comap (Z j) inferInstance := by
    intro j
    refine Measurable.comap_le ?_
    have hz : Measurable[MeasurableSpace.comap (Z j) inferInstance] (Z j) := comap_measurable _
    exact bm_meas_pi _ _ (fun r => (measurable_pi_apply (r : ℝ≥0)).comp hz)
  have hZle : ∀ j, MeasurableSpace.comap (Z j) inferInstance ≤ mΩ := by
    intro j
    refine Measurable.comap_le ?_
    exact measurable_pi_lambda _ (fun r => (measurable_pi_apply j).comp (hB.meas r))
  let m : Fin d ⊕ Fin d → MeasurableSpace Ω :=
    Sum.elim (fun j => MeasurableSpace.comap (F j) inferInstance)
      (fun j => MeasurableSpace.comap (G j) inferInstance)
  have hm_le : ∀ i, m i ≤ mΩ := by
    rintro (j | j)
    · exact (hFZ j).trans (hZle j)
    · exact (hGZ j).trans (hZle j)
  have hind : iIndep m P := by
    rw [iIndep_iff]
    intro S f hf
    let g : Fin d ⊕ Fin d → Set Ω := fun i => if i ∈ S then f i else Set.univ
    have hg : ∀ i, MeasurableSet[m i] (g i) := by
      intro i
      by_cases hi : i ∈ S
      · simp only [g, hi, if_true]; exact hf i hi
      · simp only [g, hi, if_false]; exact MeasurableSet.univ
    have h1 : (⋂ i ∈ S, f i) = ⋂ j, (g (Sum.inl j) ∩ g (Sum.inr j)) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, g]
      constructor
      · intro h j
        constructor
        · split_ifs with hj
          · exact h _ hj
          · trivial
        · split_ifs with hj
          · exact h _ hj
          · trivial
      · intro h i hi
        rcases i with j | j
        · have := (h j).1; rwa [if_pos hi] at this
        · have := (h j).2; rwa [if_pos hi] at this
    have h2 : ∏ i ∈ S, P (f i) = ∏ j, (P (g (Sum.inl j)) * P (g (Sum.inr j))) := by
      rw [Finset.prod_mul_distrib, ← Fintype.prod_sum_type (f := fun i => P (g i))]
      have : ∀ i, P (g i) = if i ∈ S then P (f i) else 1 := by
        intro i; by_cases hi : i ∈ S <;> simp [g, hi]
      simp_rw [this]
      rw [Finset.prod_ite_mem]
      simp
    rw [h1, h2]
    rw [hZ.meas_iInter (s := fun j => g (Sum.inl j) ∩ g (Sum.inr j)) (fun j =>
      ((hFZ j) _ (hg (Sum.inl j))).inter ((hGZ j) _ (hg (Sum.inr j))))]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    exact (IndepFun_iff _ _ _).1 (hFG j) _ _ (hg (Sum.inl j)) (hg (Sum.inr j))
  have key := indep_iSup_of_disjoint hm_le hind (S := Set.range Sum.inr) (T := Set.range Sum.inl)
    (by
      rw [Set.disjoint_left]
      rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      exact Sum.inl_ne_inr hb)
  refine indep_of_indep_of_le key ?_ ?_
  · 
    refine iSup₂_le (fun r hr => ?_)
    refine Measurable.comap_le ?_
    refine bm_meas_pi _ _ (fun j => ?_)
    have : Measurable[m (Sum.inr j)] (fun ω => B r ω j) := by
      have hg : Measurable[m (Sum.inr j)] (G j) := comap_measurable _
      exact (measurable_pi_apply (⟨r, hr⟩ : Set.Iic s)).comp hg
    exact this.mono (le_iSup₂ (f := fun i (_ : i ∈ Set.range Sum.inr) => m i) (Sum.inr j) ⟨j, rfl⟩) le_rfl
  · refine Measurable.comap_le ?_
    refine bm_meas_pi _ _ (fun j => ?_)
    have : Measurable[m (Sum.inl j)] (fun ω => B t ω j - B s ω j) := by
      have hf : Measurable[m (Sum.inl j)] (F j) := comap_measurable _
      have := (measurable_pi_apply (t - s)).comp hf
      convert this using 2 with ω
      simp [F, add_tsub_cancel_of_le hst]
    exact this.mono (le_iSup₂ (f := fun i (_ : i ∈ Set.range Sum.inl) => m i) (Sum.inl j) ⟨j, rfl⟩) le_rfl

theorem bm_increment_iIndep (hB : IsStdBrownian P B) {s t : ℝ≥0} (hst : s ≤ t) :
    iIndepFun (fun (j : Fin d) (ω : Ω) => B t ω j - B s ω j) P := by
  have := hB.indep.comp (fun _ (x : ℝ≥0 → ℝ) => x t - x s)
    (fun _ => (measurable_pi_apply t).sub (measurable_pi_apply s))
  exact this

theorem bm_increment_law (hB : IsStdBrownian P B) {s t : ℝ≥0} (hst : s ≤ t) (j : Fin d) :
    HasLaw (fun ω => B t ω j - B s ω j) (gaussianReal 0 (t - s)) P := by
  have h := (hB.brownian j).toIsPreBrownianReal.hasLaw_sub t s
  convert h using 2
  · rfl
  apply NNReal.eq
  have : (s : ℝ) ≤ t := by exact_mod_cast hst
  simp only [coe_nndist, Real.dist_eq, NNReal.coe_sub hst, NNReal.val_eq_coe]
  rw [abs_of_nonneg (sub_nonneg.mpr this)]

theorem bm_progressive_version (hB : IsStdBrownian P B) :
    ∃ B' : ℝ≥0 → Ω → Fin d → ℝ, IsStronglyProgressive (brownianFiltration hB) B' ∧
      ∀ t, B' t =ᵐ[P] B t := by
  refine ⟨fun t ω j => limUnder atTop (fun n => B (bmDy n t) ω j), ?_, ?_⟩
  · intro i
    have hm : Measurable[Subtype.instMeasurableSpace.prod (brownianFiltration hB i)]
        (fun p : Set.Iic i × Ω => fun j => limUnder atTop (fun n => B (bmDy n p.1) p.2 j)) := by
      refine bm_meas_pi _ _ (fun j => ?_)
      have hB1 : ∀ r ≤ i, Measurable[brownianFiltration hB i] (fun ω => B r ω j) := by
        intro r hr
        have h1 : Measurable[brownianFiltration hB i] (B r) :=
          (bm_measurable_filtration hB hr).measurable
        exact (measurable_pi_apply j).comp h1
      have h2 : ∀ n, Measurable[Subtype.instMeasurableSpace.prod (brownianFiltration hB i)]
          (fun p : Set.Iic i × Ω => B (bmDy n p.1) p.2 j) :=
        fun n => bm_dy_meas i (brownianFiltration hB i) (fun r ω => B r ω j) hB1 n
      exact bm_meas_limUnder _ (fun n (p : Set.Iic i × Ω) => B (bmDy n p.1) p.2 j) h2
    exact hm.stronglyMeasurable
  · intro t
    have hc : ∀ᵐ ω ∂P, ∀ j, Continuous (fun r => B r ω j) :=
      ae_all_iff.2 (fun j => (hB.brownian j).cont)
    filter_upwards [hc] with ω hω
    funext j
    exact (((hω j).tendsto t).comp (tendsto_bmDy t)).limUnder_eq

end Peng1990.SMP
end

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : Peng1990.SMP.IsStdBrownian P B) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (Peng1990.SMP.brownianFiltration hB s)
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) P :=
  Peng1990.SMP.bm_indep_increment hB hst

