-- Prove2me | solution 1 for GIGnBounds.Tail.lemma_14_reversal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:18:49.409718+00:00
-- url     : https://prove2.me/submissions/e1cd2af4-5fd5-4d9f-b022-8802953344d4

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GIGnBounds_Tail_Setting

open MeasureTheory ProbabilityTheory

namespace GIGnBounds.Tail
namespace RevAux

lemma diverge (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (ε : ℝ) (hε : 0 < ε)
    (hinf : ∀ N, ∃ j ≥ N, ε ≤ a j) (T t : ℝ) :
    {k : ℕ | T + ∑ j ∈ Finset.range k, a j ≤ t}.Finite := by
  have mono : ∀ k k', k ≤ k' → ∑ j ∈ Finset.range k, a j ≤ ∑ j ∈ Finset.range k', a j :=
    fun k k' h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
      (fun i _ _ => ha i)
  have key : ∀ M : ℕ, ∃ K, ∀ k ≥ K, (M : ℝ) * ε ≤ ∑ j ∈ Finset.range k, a j := by
    intro M
    induction M with
    | zero => exact ⟨0, fun k _ => by simpa using Finset.sum_nonneg (fun i _ => ha i)⟩
    | succ M ih =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨j, hj, hεj⟩ := hinf K
      refine ⟨j + 1, fun k hk => ?_⟩
      have h1 := hK j hj
      have h2 := mono (j + 1) k hk
      rw [Finset.sum_range_succ] at h2
      push_cast; linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((t - T) / ε)
  obtain ⟨K, hK⟩ := key M
  apply (Finset.finite_toSet (Finset.range K)).subset
  intro k hk
  simp only [Set.mem_ofPred_eq] at hk
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hcon
  have := hK k (not_lt.mp hcon)
  rw [div_lt_iff₀ hε] at hM
  linarith

lemma exists_eps (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : IsTimeLaw μ) :
    ∃ ε > 0, 0 < μ (Set.Ici ε) := by
  by_contra hc
  push Not at hc
  have hnull : μ {x : ℝ | ¬ x ≤ 0} = 0 := by
    apply measure_mono_null (t := ⋃ n : ℕ, Set.Ici (1 / ((n : ℝ) + 1)))
    · intro x hx
      simp only [Set.mem_ofPred_eq, not_le] at hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact Set.mem_iUnion.mpr ⟨n, le_of_lt hn⟩
    · exact measure_iUnion_null (fun n => le_antisymm (hc _ (by positivity)) bot_le)
  have hae : (fun x : ℝ => x) ≤ᵐ[μ] 0 := by
    rw [Filter.EventuallyLE, ae_iff]; simpa using hnull
  have := integral_nonpos_of_ae hae
  linarith [h.mean_pos]



section single
variable {μS : Measure ℝ} [IsProbabilityMeasure μS] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

lemma good_single (hS : IsTimeLaw μS) (Y : Option ℕ → Ω → ℝ) (hY : ∀ o, Measurable (Y o))
    (hind : iIndepFun Y P) (h0 : P.map (Y none) = eqLaw μS) (h1 : ∀ j, P.map (Y (some j)) = μS) :
    ∀ᵐ ω ∂P, 0 < Y none ω ∧ (∀ j, 0 ≤ Y (some j) ω) ∧
      ∀ t : ℝ, ∃ K, t < ∑ j ∈ Finset.range K, Y (some j) ω := by
  have ha : ∀ᵐ ω ∂P, 0 < Y none ω := by
    rw [ae_iff]
    have : {ω | ¬ 0 < Y none ω} = Y none ⁻¹' Set.Iic 0 := by ext ω; simp
    rw [this, ← Measure.map_apply (hY none) measurableSet_Iic, h0]
    unfold eqLaw
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have : Set.Iic (0:ℝ) ∩ Set.Ioi 0 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false, not_and, not_lt]; intro h; exact h
    rw [this, Measure.restrict_empty, lintegral_zero_measure]
  have hb : ∀ᵐ ω ∂P, ∀ j, 0 ≤ Y (some j) ω := by
    rw [ae_all_iff]; intro j
    rw [ae_iff]
    have : {ω | ¬ 0 ≤ Y (some j) ω} = Y (some j) ⁻¹' Set.Iio 0 := by ext ω; simp
    rw [this, ← Measure.map_apply (hY _) measurableSet_Iio, h1 j]
    exact hS.nonneg
  obtain ⟨ε, hε, hp⟩ := exists_eps μS hS
  have hq : μS (Set.Iio ε) < 1 := by
    rw [← Set.compl_Ici, prob_compl_eq_one_sub measurableSet_Ici]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp.ne'
  have hindX : iIndepFun (fun j : ℕ => Y (some j)) P :=
    hind.precomp (g := fun j : ℕ => (some j : Option ℕ)) (Option.some_injective _)
  have hc : ∀ᵐ ω ∂P, ∀ N, ∃ j ≥ N, ε ≤ Y (some j) ω := by
    rw [ae_all_iff]; intro N
    rw [ae_iff]
    apply le_antisymm _ bot_le
    apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
    intro M
    have hsub : {ω | ¬ ∃ j ≥ N, ε ≤ Y (some j) ω} ⊆
        ⋂ j ∈ Finset.Ico N (N + M), Y (some j) ⁻¹' Set.Iio ε := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iio, Finset.mem_Ico]
      intro j hj; exact hω j hj.1
    refine (measure_mono hsub).trans (le_of_eq ?_)
    rw [hindX.meas_biInter (fun j _ => ⟨Set.Iio ε, measurableSet_Iio, rfl⟩)]
    have : ∀ j, P (Y (some j) ⁻¹' Set.Iio ε) = μS (Set.Iio ε) := by
      intro j
      rw [← Measure.map_apply (hY _) measurableSet_Iio, h1 j]
    simp only [this, Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
  filter_upwards [ha, hb, hc] with ω hω1 hω2 hω3
  refine ⟨hω1, hω2, fun t => ?_⟩
  have hfin := diverge _ hω2 ε hε hω3 0 t
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, ?_⟩
  by_contra hcon
  have : N + 1 ∈ {k : ℕ | 0 + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t} := by
    simp only [Set.mem_ofPred_eq, zero_add]; exact not_lt.mp hcon
  have := hN this; omega
end single

lemma measurable_natCard {Ω : Type*} [MeasurableSpace Ω] (p : ℕ → Ω → Prop)
    (hp : ∀ k, MeasurableSet {ω | p k ω}) : Measurable (fun ω => Nat.card {k // p k ω}) := by
  classical
  apply measurable_to_countable'
  intro m
  -- infinite part
  set Inf := {ω | ∀ N : ℕ, ∃ k, N ≤ k ∧ p k ω} with hInf
  have hInfm : MeasurableSet Inf := by
    have : Inf = ⋂ N : ℕ, ⋃ k : ℕ, ⋃ (_ : N ≤ k), {ω | p k ω} := by
      ext ω; simp [hInf]
    rw [this]
    exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun k =>
      MeasurableSet.iUnion fun _ => hp k
  -- finite part: exists a finset equal to the set
  set Fin' := ⋃ F : Finset ℕ, ⋃ (_ : F.card = m), {ω | ∀ k, p k ω ↔ k ∈ F} with hFin'
  have hFinm : MeasurableSet Fin' := by
    refine MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ => ?_
    have : {ω | ∀ k, p k ω ↔ k ∈ F} = ⋂ k : ℕ, (if k ∈ F then {ω | p k ω} else {ω | p k ω}ᶜ) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun k => ?_
      split_ifs with h <;> simp [h]
    rw [this]
    exact MeasurableSet.iInter fun k => by split_ifs <;> [exact hp k; exact (hp k).compl]
  have key : (fun ω => Nat.card {k // p k ω}) ⁻¹' {m} =
      Fin' ∪ (if m = 0 then Inf else ∅) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
    by_cases hfin : {k | p k ω}.Finite
    · have hnotInf : ω ∉ Inf := by
        intro h
        obtain ⟨N, hN⟩ := hfin.bddAbove
        obtain ⟨k, hk1, hk2⟩ := h (N + 1)
        have := hN hk2; omega
      have hc : Nat.card {k // p k ω} = hfin.toFinset.card := by
        rw [← Set.ncard_eq_toFinset_card _ hfin]; rfl
      rw [hc]
      constructor
      · intro h
        left
        simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨hfin.toFinset, h, fun k => by simp⟩
      · rintro (h | h)
        · simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq] at h
          obtain ⟨F, hF, hFk⟩ := h
          have : hfin.toFinset = F := by ext k; simp [hFk k]
          rw [this, hF]
        · split_ifs at h with hm
          · exact absurd h hnotInf
          · exact absurd h (Set.notMem_empty _)
    · have hInfω : ω ∈ Inf := by
        intro N
        by_contra hcon
        push Not at hcon
        apply hfin
        exact (Set.finite_lt_nat N).subset (fun k hk => by
          show k < N
          by_contra h; exact hcon k (not_lt.mp h) hk)
      have hc : Nat.card {k // p k ω} = 0 := by
        have : Infinite {k // p k ω} := Set.infinite_coe_iff.mpr hfin
        exact Nat.card_eq_zero_of_infinite
      rw [hc]
      have hnotFin : ω ∉ Fin' := by
        simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
        intro F _ hF
        apply hfin
        exact F.finite_toSet.subset (fun k hk => (hF k).mp hk)
      constructor
      · intro h; right; rw [if_pos h.symm]; exact hInfω
      · rintro (h | h)
        · exact absurd h hnotFin
        · split_ifs at h with hm
          · exact hm.symm
          · exact absurd h (Set.notMem_empty _)
  rw [key]
  exact hFinm.union (by split_ifs <;> [exact hInfm; exact MeasurableSet.empty])

lemma measurable_eqCount {Ω : Type*} [MeasurableSpace Ω] (R : Ω → ℝ) (X : ℕ → Ω → ℝ)
    (hR : Measurable R) (hX : ∀ j, Measurable (X j)) (t : ℝ) :
    Measurable (fun ω => eqCount (R ω) (fun j => X j ω) t) := by
  unfold eqCount
  apply measurable_natCard (fun k ω => R ω + ∑ j ∈ Finset.range k, X j ω ≤ t)
  intro k
  exact measurableSet_le (hR.add (Finset.measurable_sum _ fun j _ => hX j)) measurable_const


abbrev D := (ℕ → ℝ) × ℝ

noncomputable def L (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measure D :=
  (Measure.infinitePi (fun _ : ℕ => μ)).prod volume

def Rg : Set D := {d | 0 < d.2 ∧ d.2 < d.1 0}

noncomputable def M (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measure D :=
  ENNReal.ofReal (rate μ) • (L μ).restrict Rg

def piv (d : D) : Option ℕ → ℝ := fun o => Option.elim o d.2 (fun j => d.1 (j + 1))

noncomputable def nu (μ : Measure ℝ) : Option ℕ → Measure ℝ := fun o => Option.elim o (eqLaw μ) (fun _ => μ)

lemma measurableSet_Rg : MeasurableSet Rg :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd ((measurable_pi_apply 0).comp measurable_fst))

lemma measurable_piv : Measurable piv := by
  rw [measurable_pi_iff]; intro o
  cases o with
  | none => exact measurable_snd
  | some j => exact (measurable_pi_apply (j + 1)).comp measurable_fst

lemma prod_option (f : Option ℕ → ENNReal) (s : Finset (Option ℕ)) :
    ∏ o ∈ s, f o = (if none ∈ s then f none else 1) * ∏ j ∈ Finset.eraseNone s, f (some j) := by
  rw [Finset.prod_eraseNone, ← Finset.prod_ite_eq' s none (fun _ => f none), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro o _
  cases o <;> simp

lemma rate_nonneg {μS : Measure ℝ} (hS : IsTimeLaw μS) : 0 ≤ rate μS := by
  unfold rate mean; exact inv_nonneg.mpr hS.mean_pos.le

section law
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

instance nu_prob [IsProbabilityMeasure (eqLaw μ)] (o : Option ℕ) : IsProbabilityMeasure (nu μ o) := by
  cases o <;> simp only [nu, Option.elim] <;> infer_instance

lemma eqLaw_apply_set (hμ : IsTimeLaw μ) (A : Set ℝ) (hA : MeasurableSet A) :
    eqLaw μ A = ENNReal.ofReal (rate μ) * ∫⁻ r in A ∩ Set.Ioi 0, μ (Set.Ioi r) := by
  unfold eqLaw
  rw [withDensity_apply _ hA, Measure.restrict_restrict hA]
  have hdm : Measurable (fun z : ℝ => μ (Set.Ioi z)) := by
    apply Antitone.measurable
    intro a b hab; exact measure_mono (Set.Ioi_subset_Ioi hab)
  rw [← lintegral_const_mul _ hdm]
  apply lintegral_congr; intro z
  rw [ENNReal.ofReal_mul (rate_nonneg hμ), ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma section_meas (r : ℝ) (s' : Finset ℕ) (tt : ℕ → Set ℝ) (htt : ∀ j, MeasurableSet (tt j)) :
    Measure.infinitePi (fun _ : ℕ => μ) {Y : ℕ → ℝ | r < Y 0 ∧ ∀ j ∈ s', Y (j + 1) ∈ tt j} =
      μ (Set.Ioi r) * ∏ j ∈ s', μ (tt j) := by
  classical
  set g : ℕ → Set ℝ := fun n => if n = 0 then Set.Ioi r else tt (n - 1) with hg
  have e : {Y : ℕ → ℝ | r < Y 0 ∧ ∀ j ∈ s', Y (j + 1) ∈ tt j} =
      Set.pi (↑(insert 0 (s'.map ⟨Nat.succ, Nat.succ_injective⟩))) g := by
    ext Y
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_insert, Finset.coe_map,
      Set.mem_insert_iff, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk, hg]
    constructor
    · rintro ⟨h1, h2⟩ n hn
      rcases hn with rfl | ⟨j, hj, rfl⟩
      · simpa using h1
      · simpa using h2 j hj
    · intro h
      refine ⟨by simpa using h 0 (Or.inl rfl), fun j hj => ?_⟩
      simpa using h (j + 1) (Or.inr ⟨j, hj, rfl⟩)
  rw [e, Measure.infinitePi_pi]
  · rw [Finset.prod_insert (by simp), Finset.prod_map]
    simp [hg]
  · intro n _; simp only [hg]; split_ifs
    · exact measurableSet_Ioi
    · exact htt _

theorem map_piv (hμ : IsTimeLaw μ) [IsProbabilityMeasure (eqLaw μ)] :
    (M μ).map piv = Measure.infinitePi (nu μ) := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  have hsm : MeasurableSet ((s : Set (Option ℕ)).pi t) :=
    MeasurableSet.pi s.countable_toSet (fun i _ => ht i)
  rw [Measure.map_apply measurable_piv hsm]
  set A : Set ℝ := if none ∈ s then t none else Set.univ with hA
  have hAm : MeasurableSet A := by rw [hA]; split_ifs; exact ht _; exact MeasurableSet.univ
  set s' := Finset.eraseNone s
  set C := ∏ j ∈ s', μ (t (some j)) with hC
  have hpre : piv ⁻¹' ((s : Set (Option ℕ)).pi t) ∩ Rg =
      {d : D | d.2 ∈ A ∩ Set.Ioi 0 ∧ d.2 < d.1 0 ∧ ∀ j ∈ s', d.1 (j + 1) ∈ t (some j)} := by
    ext d
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Rg,
      Set.mem_ofPred_eq, Set.mem_Ioi, hA, s', Finset.mem_eraseNone]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨?_, h2⟩, h3, fun j hj => h1 _ hj⟩
      split_ifs with h
      · exact h1 none h
      · trivial
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨fun o ho => ?_, h2, h3⟩
      cases o with
      | none => rw [if_pos ho] at h1; exact h1
      | some j => exact h4 j ho
  have hEm : MeasurableSet {d : D | d.2 ∈ A ∩ Set.Ioi 0 ∧ d.2 < d.1 0 ∧
      ∀ j ∈ s', d.1 (j + 1) ∈ t (some j)} := by
    have : {d : D | d.2 ∈ A ∩ Set.Ioi 0 ∧ d.2 < d.1 0 ∧ ∀ j ∈ s', d.1 (j + 1) ∈ t (some j)} =
        Prod.snd ⁻¹' (A ∩ Set.Ioi 0) ∩ ({d : D | d.2 < d.1 0} ∩
          ⋂ j ∈ s', (fun d : D => d.1 (j + 1)) ⁻¹' t (some j)) := by ext d; simp
    rw [this]
    exact (measurable_snd (hAm.inter measurableSet_Ioi)).inter
      ((measurableSet_lt measurable_snd ((measurable_pi_apply 0).comp measurable_fst)).inter
        (Finset.measurableSet_biInter _ fun j _ =>
          ((measurable_pi_apply _).comp measurable_fst) (ht _)))
  rw [M, Measure.smul_apply, Measure.restrict_apply' measurableSet_Rg, hpre, L,
    Measure.prod_apply_symm hEm]
  have hsec : ∀ r : ℝ, Measure.infinitePi (fun _ : ℕ => μ)
      ((fun Y => (Y, r)) ⁻¹' {d : D | d.2 ∈ A ∩ Set.Ioi 0 ∧ d.2 < d.1 0 ∧
        ∀ j ∈ s', d.1 (j + 1) ∈ t (some j)}) =
      (A ∩ Set.Ioi 0).indicator (fun r => μ (Set.Ioi r) * C) r := by
    intro r
    by_cases hr : r ∈ A ∩ Set.Ioi 0
    · rw [Set.indicator_of_mem hr]
      have : (fun Y => (Y, r)) ⁻¹' {d : D | d.2 ∈ A ∩ Set.Ioi 0 ∧ d.2 < d.1 0 ∧
          ∀ j ∈ s', d.1 (j + 1) ∈ t (some j)} =
          {Y : ℕ → ℝ | r < Y 0 ∧ ∀ j ∈ s', Y (j + 1) ∈ (fun j => t (some j)) j} := by
        ext Y; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hr, h.1, h.2⟩⟩
      rw [this, section_meas r s' _ (fun j => ht _)]
    · rw [Set.indicator_of_notMem hr]
      have : (fun Y => (Y, r)) ⁻¹' {d : D | d.2 ∈ A ∩ Set.Ioi 0 ∧ d.2 < d.1 0 ∧
          ∀ j ∈ s', d.1 (j + 1) ∈ t (some j)} = ∅ := by
        ext Y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro h; exact absurd h hr
      rw [this, measure_empty]
  simp_rw [hsec]
  have hdm : Measurable (fun z : ℝ => μ (Set.Ioi z)) := by
    apply Antitone.measurable
    intro a b hab; exact measure_mono (Set.Ioi_subset_Ioi hab)
  rw [lintegral_indicator (hAm.inter measurableSet_Ioi), lintegral_mul_const _ hdm,
    prod_option (fun o => nu μ o (t o)) s]
  have hnone : (if none ∈ s then nu μ none (t none) else 1) = eqLaw μ A := by
    rw [hA]; split_ifs
    · rfl
    · exact measure_univ.symm
  rw [hnone, eqLaw_apply_set hμ A hAm, mul_assoc]
  rfl

end law

def rv (k j : ℕ) : ℕ := if j ≤ k then k - j else j

lemma rv_rv (k j : ℕ) : rv k (rv k j) = j := by unfold rv; split_ifs <;> omega

def rvE (k : ℕ) : ℕ ≃ ℕ := ⟨rv k, rv k, rv_rv k, rv_rv k⟩

def pt (d : D) (k : ℕ) : ℝ := d.2 + ∑ l ∈ Finset.range k, d.1 (l + 1)

def Tk (t : ℝ) (k : ℕ) (d : D) : D := if k = 0 then d else (fun j => d.1 (rv k j), t - pt d (k - 1))

lemma measurable_pt (k : ℕ) : Measurable (fun d : D => pt d k) :=
  measurable_snd.add (Finset.measurable_sum _ fun l _ => (measurable_pi_apply _).comp measurable_fst)

lemma measurable_Tk (t : ℝ) (k : ℕ) : Measurable (Tk t k) := by
  unfold Tk
  split_ifs
  · exact measurable_id
  · refine Measurable.prodMk ?_ (measurable_const.sub (measurable_pt _))
    rw [measurable_pi_iff]; intro j; exact (measurable_pi_apply _).comp measurable_fst

section pres
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma perm_pres (k : ℕ) : MeasurePreserving (fun Y : ℕ → ℝ => fun j => Y (rv k j))
    (Measure.infinitePi fun _ : ℕ => μ) (Measure.infinitePi fun _ : ℕ => μ) := by
  have e : (fun Y : ℕ → ℝ => fun j => Y (rv k j)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℝ) (rvE k)) := by
    funext Y j
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    rfl
  rw [e]
  exact ⟨MeasurableEquiv.measurable _, Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => μ) (rvE k)⟩

lemma Tk_pres (t : ℝ) (k : ℕ) : MeasurePreserving (Tk t k) (L μ) (L μ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : Tk t 0 = id := by funext d; simp [Tk]
    rw [this]; exact MeasurePreserving.id _
  set φ : (ℕ → ℝ) → ℝ := fun Y => ∑ l ∈ Finset.range (k - 1), Y (l + 1) with hφ
  have hφm : Measurable φ := Finset.measurable_sum _ fun l _ => measurable_pi_apply _
  have h1 : MeasurePreserving (fun p : D => (id p.1, (fun Y r => (t - φ Y) - r) p.1 p.2))
      (L μ) (L μ) := by
    unfold L
    refine MeasurePreserving.skew_product (μc := (volume : Measure ℝ)) (μd := (volume : Measure ℝ)) (g := fun Y r => (t - φ Y) - r) (MeasurePreserving.id (Measure.infinitePi fun _ : ℕ => μ)) ?_ ?_
    · exact ((measurable_const.sub (hφm.comp measurable_fst)).sub measurable_snd)
    · exact Filter.Eventually.of_forall fun Y => (Measure.measurePreserving_sub_left volume _).map_eq
  have h2 : MeasurePreserving (Prod.map (fun Y : ℕ → ℝ => fun j => Y (rv k j)) id) (L μ) (L μ) :=
    (perm_pres k).prod (MeasurePreserving.id volume)
  have e : Tk t k = Prod.map (fun Y : ℕ → ℝ => fun j => Y (rv k j)) id ∘
      (fun p : D => (id p.1, (fun Y r => (t - φ Y) - r) p.1 p.2)) := by
    funext d
    simp only [Tk, if_neg hk.ne', Function.comp, Prod.map, id, pt, hφ]
    congr 1; ring
  rw [e]; exact h2.comp h1

end pres

open Classical in
noncomputable def kk (t : ℝ) (d : D) : ℕ := if h : ∃ k, t < pt d k then Nat.find h else 0

noncomputable def T (t : ℝ) (d : D) : D := Tk t (kk t d) d

lemma kk_eq_iff (t : ℝ) (d : D) (k : ℕ) : kk t d = k ↔
    (t < pt d k ∧ ∀ k' < k, pt d k' ≤ t) ∨ (k = 0 ∧ ∀ k', pt d k' ≤ t) := by
  classical
  unfold kk
  split_ifs with h
  · rw [Nat.find_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact Or.inl ⟨h1, fun k' hk' => not_lt.mp (h2 k' hk')⟩
    · rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
      · exact ⟨h1, fun k' hk' => not_lt.mpr (h2 k' hk')⟩
      · obtain ⟨k0, hk0⟩ := h; exact absurd (h2 k0) (not_le.mpr hk0)
  · push Not at h
    constructor
    · rintro rfl; exact Or.inr ⟨rfl, h⟩
    · rintro (⟨h1, _⟩ | ⟨rfl, _⟩)
      · exact absurd (h k) (not_le.mpr h1)
      · rfl

lemma measurableSet_kk (t : ℝ) (k : ℕ) : MeasurableSet {d : D | kk t d = k} := by
  have : {d : D | kk t d = k} = ({d : D | t < pt d k} ∩ ⋂ k' ∈ Finset.range k, {d : D | pt d k' ≤ t}) ∪
      (if k = 0 then ⋂ k', {d : D | pt d k' ≤ t} else ∅) := by
    ext d
    simp only [Set.mem_ofPred_eq, kk_eq_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_range]
    split_ifs with hk
    · simp [hk]
    · simp [hk]
  rw [this]
  refine MeasurableSet.union ((measurableSet_lt measurable_const (measurable_pt k)).inter
    (Finset.measurableSet_biInter _ fun k' _ => measurableSet_le (measurable_pt k') measurable_const)) ?_
  split_ifs
  · exact MeasurableSet.iInter fun k' => measurableSet_le (measurable_pt k') measurable_const
  · exact MeasurableSet.empty

lemma measurable_kk (t : ℝ) : Measurable (kk t) :=
  measurable_to_countable' fun k => measurableSet_kk t k

lemma measurable_T (t : ℝ) : Measurable (T t) := by
  have h : Measurable (fun p : D × ℕ => Tk t p.2 p.1) :=
    measurable_from_prod_countable_left fun k => measurable_Tk t k
  exact h.comp (measurable_id.prodMk (measurable_kk t))

lemma pt_mono (d : D) (hY : ∀ j, 0 ≤ d.1 j) {k k' : ℕ} (h : k ≤ k') : pt d k ≤ pt d k' := by
  unfold pt
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
    (fun l _ _ => hY (l + 1)) (f := fun l => d.1 (l + 1))
  linarith

lemma pt_succ (d : D) (k : ℕ) : pt d (k + 1) = pt d k + d.1 (k + 1) := by
  unfold pt; rw [Finset.sum_range_succ]; ring

lemma kk_iff_pos (t : ℝ) (d : D) (hY : ∀ j, 0 ≤ d.1 j) (k : ℕ) (hk : 1 ≤ k) :
    kk t d = k ↔ pt d (k - 1) ≤ t ∧ t < pt d k := by
  rw [kk_eq_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h, _⟩)
    · exact ⟨h2 _ (by omega), h1⟩
    · omega
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨h2, fun k' hk' => le_trans (pt_mono d hY (by omega)) h1⟩

lemma Tk_fst (t : ℝ) (k : ℕ) (hk : 1 ≤ k) (d : D) (j : ℕ) : (Tk t k d).1 j = d.1 (rv k j) := by
  simp [Tk, show k ≠ 0 by omega]

lemma Tk_snd (t : ℝ) (k : ℕ) (hk : 1 ≤ k) (d : D) : (Tk t k d).2 = t - pt d (k - 1) := by
  simp [Tk, show k ≠ 0 by omega]

lemma rv_le (k l : ℕ) (h : l ≤ k) : rv k l = k - l := by simp [rv, h]

/-- points of the reversed configuration -/
lemma pt_Tk (t : ℝ) (k : ℕ) (hk : 1 ≤ k) (d : D) (j : ℕ) (hj : j + 1 ≤ k) :
    pt (Tk t k d) j = t - pt d (k - 1 - j) := by
  have hs : ∑ l ∈ Finset.range j, (Tk t k d).1 (l + 1) = ∑ l ∈ Finset.range j, d.1 (k - 1 - l) := by
    apply Finset.sum_congr rfl; intro l hl
    simp only [Finset.mem_range] at hl
    rw [Tk_fst t k hk, rv_le k (l + 1) (by omega)]; exact congrArg d.1 (by omega)
  have hsplit : ∑ l ∈ Finset.range (k - 1), d.1 (l + 1) =
      ∑ l ∈ Finset.range (k - 1 - j), d.1 (l + 1) + ∑ l ∈ Finset.range j, d.1 (k - 1 - l) := by
    have := Finset.sum_range_add_sum_Ico (fun l => d.1 (l + 1)) (show k - 1 - j ≤ k - 1 by omega)
    rw [← this]; congr 1
    rw [Finset.sum_Ico_eq_sum_range, show k - 1 - (k - 1 - j) = j by omega,
      ← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl; intro l hl; simp only [Finset.mem_range] at hl
    exact congrArg d.1 (by omega)
  have e : pt (Tk t k d) j = (Tk t k d).2 + ∑ l ∈ Finset.range j, (Tk t k d).1 (l + 1) := rfl
  rw [e, hs, Tk_snd t k hk]
  simp only [pt]
  rw [hsplit]; ring

lemma pt_Tk_last (t : ℝ) (k : ℕ) (hk : 1 ≤ k) (d : D) : pt (Tk t k d) k = t - d.2 + d.1 0 := by
  have h1 := pt_Tk t k hk d (k - 1) (by omega)
  have : k = (k - 1) + 1 := by omega
  rw [this, pt_succ, ← this, h1, Tk_fst t k hk]
  unfold rv; rw [if_pos (by omega), show k - 1 - (k - 1) = 0 by omega, show k - k = 0 by omega]
  simp [pt]

section pres2
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma ae_nonneg (hμ : IsTimeLaw μ) : ∀ᵐ d ∂(L μ), ∀ j, 0 ≤ d.1 j := by
  have h0 : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]
    have : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp
    rw [this]; exact hμ.nonneg
  have h1 : ∀ᵐ Y ∂(Measure.infinitePi fun _ : ℕ => μ), ∀ j, 0 ≤ Y j := by
    rw [ae_all_iff]; intro j
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j).quasiMeasurePreserving.ae h0
  exact Measure.quasiMeasurePreserving_fst.ae h1

lemma ae_ne_graph (c : (ℕ → ℝ) → ℝ) (hc : Measurable c) : ∀ᵐ d ∂(L μ), d.2 ≠ c d.1 := by
  unfold L
  have hE : MeasurableSet {d : D | ¬ d.2 ≠ c d.1} := by
    simp only [ne_eq, not_not]; exact measurableSet_eq_fun measurable_snd (hc.comp measurable_fst)
  rw [ae_iff, Measure.prod_apply hE]
  have h : ∀ Y, volume (Prod.mk Y ⁻¹' {d : D | ¬ d.2 ≠ c d.1}) = 0 := fun Y => by
    have : Prod.mk Y ⁻¹' {d : D | ¬ d.2 ≠ c d.1} = {c Y} := by ext r; simp
    rw [this, measure_singleton]
  simp [h]

lemma ae_Tk (hμ : IsTimeLaw μ) (t : ℝ) (k : ℕ) :
    ∀ᵐ d ∂(L μ), (d ∈ Rg ∩ {d : D | kk t d = k} ↔ Tk t k d ∈ Rg ∩ {d : D | kk t d = k}) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Filter.Eventually.of_forall fun d => by simp [Tk]
  filter_upwards [ae_nonneg hμ, ae_ne_graph (μ := μ) (fun _ => 0) measurable_const,
    ae_ne_graph (μ := μ) (fun Y => t - ∑ l ∈ Finset.range (k - 1), Y (l + 1))
      (measurable_const.sub (Finset.measurable_sum _ fun l _ => measurable_pi_apply _))]
    with d hY h0 hpt
  have hY' : ∀ j, 0 ≤ (Tk t k d).1 j := fun j => by rw [Tk_fst t k hk]; exact hY _
  simp only [Set.mem_inter_iff, Rg, Set.mem_ofPred_eq]
  rw [kk_iff_pos t d hY k hk, kk_iff_pos t _ hY' k hk, pt_Tk t k hk d (k - 1) (by omega),
    pt_Tk_last t k hk d, Tk_snd t k hk, Tk_fst t k hk]
  have e1 : rv k 0 = k := by simp [rv]
  have e2 : k - 1 - (k - 1) = 0 := by omega
  rw [e1, e2]
  have hk1 : pt d k = pt d (k - 1) + d.1 k := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [pt_succ, ← this]
  have hp0 : pt d 0 = d.2 := by simp [pt]
  rw [hk1, hp0]
  have hne : pt d (k - 1) ≠ t := by
    intro h; apply hpt; unfold pt at h; linarith
  have h0' : d.2 ≠ 0 := h0
  constructor
  · rintro ⟨⟨a1, a2⟩, a3, a4⟩
    refine ⟨⟨?_, by linarith⟩, by linarith, by linarith⟩
    rcases lt_or_eq_of_le a3 with h | h
    · linarith
    · exact absurd h hne
  · rintro ⟨⟨a1, a2⟩, a3, a4⟩
    refine ⟨⟨?_, by linarith⟩, by linarith, by linarith⟩
    rcases lt_or_eq_of_le (show 0 ≤ d.2 by linarith) with h | h
    · exact h
    · exact absurd h.symm h0'

theorem T_pres (hμ : IsTimeLaw μ) (t : ℝ) : MeasurePreserving (T t) (M μ) (M μ) := by
  refine ⟨measurable_T t, ?_⟩
  ext B hB
  rw [Measure.map_apply (measurable_T t) hB]
  simp only [M, Measure.smul_apply, smul_eq_mul]
  rw [Measure.restrict_apply ((measurable_T t) hB), Measure.restrict_apply hB]
  congr 1
  have hPm := measurableSet_kk t
  have decomp : ∀ E : Set D, E ∩ Rg = ⋃ k, E ∩ (Rg ∩ {d : D | kk t d = k}) := by
    intro E; ext d; simp
  have hdisj : ∀ E : Set D, Pairwise (Function.onFun Disjoint fun k => E ∩ (Rg ∩ {d : D | kk t d = k})) := by
    intro E i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro d ⟨_, _, h1⟩ ⟨_, _, h2⟩
    exact hij (h1.symm.trans h2)
  rw [decomp, decomp B, measure_iUnion (hdisj _) (fun k => ((measurable_T t) hB).inter
      (measurableSet_Rg.inter (hPm k))),
    measure_iUnion (hdisj _) (fun k => hB.inter (measurableSet_Rg.inter (hPm k)))]
  congr 1; funext k
  have e1 : T t ⁻¹' B ∩ (Rg ∩ {d : D | kk t d = k}) = Tk t k ⁻¹' B ∩ (Rg ∩ {d : D | kk t d = k}) := by
    ext d; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, T]
    constructor
    · rintro ⟨h1, h2, rfl⟩; exact ⟨h1, h2, rfl⟩
    · rintro ⟨h1, h2, rfl⟩; exact ⟨h1, h2, rfl⟩
  rw [e1]
  have hae : (Rg ∩ {d : D | kk t d = k} : Set D) =ᵐ[L μ] Tk t k ⁻¹' (Rg ∩ {d : D | kk t d = k}) := by
    filter_upwards [ae_Tk hμ t k] with d hd
    exact propext hd
  rw [measure_congr ((Filter.EventuallyEq.refl _ _).inter hae), ← Set.preimage_inter,
    (Tk_pres t k).measure_preimage ((hB.inter (measurableSet_Rg.inter (hPm k))).nullMeasurableSet)]

end pres2

noncomputable def cntd (d : D) (u : ℝ) : ℕ := eqCount d.2 (fun j => d.1 (j + 1)) u

lemma natCard_filter (P : ℕ → Prop) [DecidablePred P] (K : ℕ) (h : ∀ k, P k → k < K) :
    Nat.card {k // P k} = ((Finset.range K).filter P).card := by
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun k => by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hk => ⟨h k hk, hk⟩, fun hk => hk.2⟩)

lemma cntd_eq (d : D) (hY : ∀ j, 0 ≤ d.1 j) (u : ℝ) (K : ℕ) (hK : u < pt d K) :
    cntd d u = ((Finset.range K).filter (fun k => pt d k ≤ u)).card := by
  classical
  unfold cntd eqCount
  exact natCard_filter (fun k => pt d k ≤ u) K (fun k hk => by
    by_contra hc
    have := pt_mono d hY (not_lt.mp hc)
    change pt d k ≤ u at hk
    linarith)

lemma kk_spec (t : ℝ) (d : D) (h : ∃ k, t < pt d k) :
    t < pt d (kk t d) ∧ ∀ k < kk t d, pt d k ≤ t := by
  have := (kk_eq_iff t d (kk t d)).mp rfl
  rcases this with h1 | ⟨_, h2⟩
  · exact h1
  · obtain ⟨k, hk⟩ := h; exact absurd (h2 k) (not_le.mpr hk)

lemma rev_count (t : ℝ) (d : D) (hY : ∀ j, 0 ≤ d.1 j) (hR : d ∈ Rg) (hdiv : ∃ K, t < pt d K)
    (s s'' : ℝ) (hs0 : 0 ≤ s) (hss : s < s'') (hs't : s'' ≤ t)
    (hgap : ∀ k, pt d k ≤ t → s < pt d k → s'' ≤ pt d k) :
    (cntd d t : ℝ) - cntd d s = cntd (T t d) (t - s'') := by
  classical
  obtain ⟨hK1, hK2⟩ := kk_spec t d hdiv
  set K := kk t d with hKdef
  have ct : cntd d t = K := by
    rw [cntd_eq d hY t K hK1, Finset.filter_true_of_mem (fun k hk => hK2 k (Finset.mem_range.mp hk)),
      Finset.card_range]
  have cs : cntd d s = ((Finset.range K).filter (fun k => pt d k ≤ s)).card :=
    cntd_eq d hY s K (by linarith)
  have lhs : (cntd d t : ℝ) - cntd d s = ((Finset.range K).filter (fun k => s < pt d k)).card := by
    rw [ct, cs]
    have := Finset.card_filter_add_card_filter_not (s := Finset.range K) (fun k => pt d k ≤ s)
    rw [Finset.card_range] at this
    have e : (Finset.range K).filter (fun k => ¬ pt d k ≤ s) = (Finset.range K).filter (fun k => s < pt d k) :=
      Finset.filter_congr (fun k _ => not_le)
    rw [e] at this
    have h3 : (((Finset.range K).filter (fun k => pt d k ≤ s)).card : ℝ) +
        ((Finset.range K).filter (fun k => s < pt d k)).card = K := by exact_mod_cast this
    linarith
  rw [lhs]
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · have hT : T t d = d := by simp [T, ← hKdef, hK0, Tk]
    rw [hT, cntd_eq d hY (t - s'') K (by linarith), hK0]; simp
  have hTd : T t d = Tk t K d := rfl
  have hY' : ∀ j, 0 ≤ (Tk t K d).1 j := fun j => by rw [Tk_fst t K hKpos]; exact hY _
  have hlast : t - s'' < pt (Tk t K d) K := by
    have hR' : 0 < d.2 ∧ d.2 < d.1 0 := hR
    rw [pt_Tk_last t K hKpos]; linarith [hR'.1, hR'.2]
  rw [hTd, cntd_eq _ hY' (t - s'') K hlast]
  congr 1
  apply Finset.card_nbij' (fun j => K - 1 - j) (fun j => K - 1 - j)
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj ⊢
    refine ⟨by omega, ?_⟩
    rw [pt_Tk t K hKpos d (K - 1 - j) (by omega), show K - 1 - (K - 1 - j) = j by omega]
    have := hgap j (hK2 j hj.1) hj.2; linarith
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj ⊢
    rw [pt_Tk t K hKpos d j (by omega)] at hj
    exact ⟨by omega, by linarith [hj.2]⟩
  · intro j hj; simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
    show K - 1 - (K - 1 - j) = j; omega
  · intro j hj; simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
    show K - 1 - (K - 1 - j) = j; omega

section joint
variable {m : ℕ}

noncomputable def Fb (t : ℝ) (dj : D × (Fin m → D)) (s : ℝ) : ℝ :=
  ((cntd dj.1 t : ℝ) - cntd dj.1 s) - ∑ i, ((cntd (dj.2 i) t : ℝ) - cntd (dj.2 i) s)

noncomputable def Ff (dj : D × (Fin m → D)) (s : ℝ) : ℝ :=
  (cntd dj.1 s : ℝ) - ∑ i, (cntd (dj.2 i) s : ℝ)

noncomputable def TJ (t : ℝ) (dj : D × (Fin m → D)) : D × (Fin m → D) :=
  (T t dj.1, fun i => T t (dj.2 i))

def GoodD (t : ℝ) (d : D) : Prop := (∀ j, 0 ≤ d.1 j) ∧ d ∈ Rg ∧ ∃ K, t < pt d K

lemma gap_of (t s : ℝ) (d : D) (hd : GoodD t d) (Z : Finset ℝ)
    (hZ : ∀ k < kk t d, s < pt d k → pt d k ∈ Z) (s'' : ℝ) (hs'' : ∀ z ∈ Z, s'' ≤ z) :
    ∀ k, pt d k ≤ t → s < pt d k → s'' ≤ pt d k := by
  intro k hk1 hk2
  obtain ⟨hK1, _⟩ := kk_spec t d hd.2.2
  have hkK : k < kk t d := by
    by_contra hc
    have := pt_mono d hd.1 (not_lt.mp hc); linarith
  exact hs'' _ (hZ k hkK hk2)

lemma joint_path (t : ℝ) (dj : D × (Fin m → D)) (h1 : GoodD t dj.1) (h2 : ∀ i, GoodD t (dj.2 i))
    (s : ℝ) (hs0 : 0 ≤ s) (hst : s < t) :
    ∃ u, 0 ≤ u ∧ u ≤ t ∧ Fb t dj s = Ff (TJ t dj) u := by
  classical
  set Z : Finset ℝ := ((Finset.range (kk t dj.1)).image (pt dj.1) ∪
    Finset.univ.biUnion (fun i => (Finset.range (kk t (dj.2 i))).image (pt (dj.2 i)))).filter
      (fun z => s < z) with hZ
  have hZt : ∀ z ∈ Z, s < z ∧ z ≤ t := by
    intro z hz
    simp only [hZ, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at hz
    refine ⟨hz.2, ?_⟩
    rcases hz.1 with ⟨k, hk, rfl⟩ | ⟨i, k, hk, rfl⟩
    · exact (kk_spec t _ h1.2.2).2 k hk
    · exact (kk_spec t _ (h2 i).2.2).2 k hk
  set s'' : ℝ := if h : Z.Nonempty then Z.min' h else t with hs''
  have hs1 : s < s'' := by
    simp only [hs'']; split_ifs with h
    · exact (hZt _ (Z.min'_mem h)).1
    · exact hst
  have hs2 : s'' ≤ t := by
    simp only [hs'']; split_ifs with h
    · exact (hZt _ (Z.min'_mem h)).2
    · exact le_rfl
  have hle : ∀ z ∈ Z, s'' ≤ z := by
    intro z hz
    have hne : Z.Nonempty := ⟨z, hz⟩
    simp only [hs'', dif_pos hne]; exact Z.min'_le z hz
  have g1 := gap_of t s dj.1 h1 Z (fun k hk hsk => by
    simp only [hZ, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact ⟨Or.inl ⟨k, hk, rfl⟩, hsk⟩) s'' hle
  have g2 : ∀ i, ∀ k, pt (dj.2 i) k ≤ t → s < pt (dj.2 i) k → s'' ≤ pt (dj.2 i) k := fun i =>
    gap_of t s (dj.2 i) (h2 i) Z (fun k hk hsk => by
      simp only [hZ, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range,
        Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨Or.inr ⟨i, k, hk, rfl⟩, hsk⟩) s'' hle
  refine ⟨t - s'', by linarith, by linarith, ?_⟩
  unfold Fb Ff TJ
  simp only
  rw [rev_count t dj.1 h1.1 h1.2.1 h1.2.2 s s'' hs0 hs1 hs2 g1]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  exact rev_count t (dj.2 i) (h2 i).1 (h2 i).2.1 (h2 i).2.2 s s'' hs0 hs1 hs2 (g2 i)

lemma Fb_t (t : ℝ) (dj : D × (Fin m → D)) : Fb t dj t = 0 := by simp [Fb]

/-- backward sup is bounded by the positive part of the forward sup of the reversed data -/
lemma sup_le (t : ℝ) (ht : 0 ≤ t) (dj : D × (Fin m → D)) (h1 : GoodD t dj.1)
    (h2 : ∀ i, GoodD t (dj.2 i)) :
    supUpTo (Fb t dj) t ≤ max 0 (supUpTo (Ff (TJ t dj)) t) := by
  unfold supUpTo
  apply iSup₂_le
  rintro s ⟨hs0, hst⟩
  rcases lt_or_eq_of_le hst with hlt | rfl
  · obtain ⟨u, hu0, hut, he⟩ := joint_path t dj h1 h2 s hs0 hlt
    rw [he]
    exact le_max_of_le_right (le_iSup₂ (f := fun u (_ : 0 ≤ u ∧ u ≤ t) => (Ff (TJ t dj) u : EReal))
      u ⟨hu0, hut⟩)
  · rw [Fb_t]; exact le_max_left _ _

end joint

section lawV
variable {m : ℕ} {μA μS : Measure ℝ} [IsProbabilityMeasure μA] [IsProbabilityMeasure μS]
  [IsProbabilityMeasure (eqLaw μA)] [IsProbabilityMeasure (eqLaw μS)]

abbrev W (m : ℕ) := (Option ℕ → ℝ) × (Fin m → Option ℕ → ℝ)

noncomputable def Lam (m : ℕ) (μA μS : Measure ℝ) [IsProbabilityMeasure μA] [IsProbabilityMeasure μS]
    [IsProbabilityMeasure (eqLaw μA)] [IsProbabilityMeasure (eqLaw μS)] : Measure (W m) :=
  (Measure.infinitePi (nu μA)).prod (Measure.pi fun _ : Fin m => Measure.infinitePi (nu μS))

noncomputable def nuJ (m : ℕ) (μA μS : Measure ℝ) : Option ℕ ⊕ (Fin m × Option ℕ) → Measure ℝ :=
  fun k => Sum.elim (fun o => nu μA o) (fun p => nu μS p.2) k

instance nuJ_prob (k : Option ℕ ⊕ (Fin m × Option ℕ)) : IsProbabilityMeasure (nuJ m μA μS k) := by
  cases k <;> simp only [nuJ, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def Rf (z : Option ℕ ⊕ (Fin m × Option ℕ) → ℝ) : W m := (fun o => z (Sum.inl o), fun i o => z (Sum.inr (i, o)))
def Rinv (w : W m) : Option ℕ ⊕ (Fin m × Option ℕ) → ℝ := fun k => Sum.elim w.1 (fun p => w.2 p.1 p.2) k

lemma measurable_Rf : Measurable (Rf (m := m)) := by
  unfold Rf
  refine Measurable.prodMk ?_ ?_
  · rw [measurable_pi_iff]; intro o; exact measurable_pi_apply _
  · rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro o; exact measurable_pi_apply _

lemma measurable_Rinv : Measurable (Rinv (m := m)) := by
  rw [measurable_pi_iff]; intro k
  cases k with
  | inl o => exact (measurable_pi_apply o).comp measurable_fst
  | inr p => exact (measurable_pi_apply p.2).comp ((measurable_pi_apply p.1).comp measurable_snd)

lemma Rf_Rinv (w : W m) : Rf (Rinv w) = w := rfl

lemma Lam_map_Rinv : (Lam m μA μS).map Rinv = Measure.infinitePi (nuJ m μA μS) := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  have hsm : MeasurableSet ((s : Set (Option ℕ ⊕ (Fin m × Option ℕ))).pi t) :=
    MeasurableSet.pi s.countable_toSet (fun i _ => ht i)
  rw [Measure.map_apply measurable_Rinv hsm]
  set r := s.toRight
  set ti : Fin m → Finset (Option ℕ) := fun i => (r.filter (fun p => p.1 = i)).image Prod.snd with hti
  have hr : ∀ p : Fin m × Option ℕ, p ∈ r ↔ p.1 ∈ (Finset.univ : Finset (Fin m)) ∧ p.2 ∈ ti p.1 := by
    intro p; simp only [hti, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hp; exact ⟨p, ⟨hp, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hq1⟩, hq2⟩
      have : q = p := Prod.ext hq1 hq2
      rw [← this]; exact hq
  have hpre : Rinv ⁻¹' ((s : Set (Option ℕ ⊕ (Fin m × Option ℕ))).pi t) =
      ((s.toLeft : Set (Option ℕ)).pi (fun o => t (Sum.inl o))) ×ˢ
        (Set.univ.pi (fun i => ((ti i : Set (Option ℕ)).pi (fun o => t (Sum.inr (i, o)))))) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
      true_implies, Finset.mem_toLeft]
    constructor
    · intro h
      refine ⟨fun o ho => h _ ho, fun i o ho => ?_⟩
      have : (i, o) ∈ r := (hr (i, o)).mpr ⟨Finset.mem_univ _, ho⟩
      exact h (Sum.inr (i, o)) (Finset.mem_toRight.mp this)
    · rintro ⟨h1, h2⟩ k hk
      cases k with
      | inl o => exact h1 o hk
      | inr p =>
        have := ((hr p).mp (Finset.mem_toRight.mpr hk)).2
        exact h2 p.1 p.2 this
  rw [hpre, Lam, Measure.prod_prod, Measure.pi_pi, Measure.infinitePi_pi _ (fun o _ => ht _)]
  simp_rw [Measure.infinitePi_pi _ (fun o _ => ht _)]
  rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  congr 1
  rw [Finset.prod_finset_product' r Finset.univ ti hr (f := fun i o => nuJ m μA μS (Sum.inr (i, o)) (t (Sum.inr (i, o))))]
  rfl

end lawV

section target
variable {m : ℕ}

noncomputable def cntv (v : Option ℕ → ℝ) (u : ℝ) : ℕ := eqCount (v none) (fun j => v (some j)) u

noncomputable def FbW (t : ℝ) (w : W m) (s : ℝ) : ℝ :=
  ((cntv w.1 t : ℝ) - cntv w.1 s) - ∑ i, ((cntv (w.2 i) t : ℝ) - cntv (w.2 i) s)

noncomputable def FfW (w : W m) (s : ℝ) : ℝ := (cntv w.1 s : ℝ) - ∑ i, (cntv (w.2 i) s : ℝ)

def piJ (dj : D × (Fin m → D)) : W m := (piv dj.1, fun i => piv (dj.2 i))

lemma Fb_eq (t : ℝ) (dj : D × (Fin m → D)) : Fb t dj = FbW t (piJ dj) := rfl
lemma Ff_eq (dj : D × (Fin m → D)) : Ff dj = FfW (piJ dj) := rfl

noncomputable def Sc (t : ℝ) (f : ℝ → ℝ) : EReal :=
  max (f t : EReal) (⨆ q : ℚ, if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ t then (f q : EReal) else ⊥)

def RC (f : ℝ → ℝ) : Prop := ∀ s, ∃ δ > 0, ∀ u, s ≤ u → u < s + δ → f u = f s

lemma RC_const (c : ℝ) : RC (fun _ => c) := fun _ => ⟨1, one_pos, fun _ _ _ => rfl⟩

lemma RC.sub {f g : ℝ → ℝ} (hf : RC f) (hg : RC g) : RC (fun u => f u - g u) := by
  intro s
  obtain ⟨δ1, h1, hf'⟩ := hf s
  obtain ⟨δ2, h2, hg'⟩ := hg s
  refine ⟨min δ1 δ2, lt_min h1 h2, fun u hu1 hu2 => ?_⟩
  beta_reduce
  rw [hf' u hu1 (by linarith [min_le_left δ1 δ2]), hg' u hu1 (by linarith [min_le_right δ1 δ2])]

lemma RC_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, RC (f i)) :
    RC (fun u => ∑ i ∈ S, f i u) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using RC_const 0
  | insert a S ha ih =>
    have h := (hf a).sub ((RC_const 0).sub ih)
    intro s
    obtain ⟨δ, hδ, hd⟩ := h s
    refine ⟨δ, hδ, fun u h1 h2 => ?_⟩
    have := hd u h1 h2
    simp only [Finset.sum_insert ha]
    simp only [zero_sub, sub_neg_eq_add] at this
    exact this

lemma supUpTo_eq_Sc (t : ℝ) (ht : 0 ≤ t) (f : ℝ → ℝ) (hf : RC f) : supUpTo f t = Sc t f := by
  unfold supUpTo Sc
  apply le_antisymm
  · apply iSup₂_le
    rintro s ⟨hs0, hst⟩
    rcases lt_or_eq_of_le hst with hlt | rfl
    · obtain ⟨δ, hδ, hd⟩ := hf s
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (show s < s + δ by linarith) hlt)
      have hfq := hd q hq1.le (lt_of_lt_of_le hq2 (min_le_left _ _))
      refine le_max_of_le_right (le_iSup_of_le q ?_)
      rw [if_pos ⟨by linarith, (lt_of_lt_of_le hq2 (min_le_right _ _)).le⟩, hfq]
    · exact le_max_left _ _
  · apply max_le
    · exact le_iSup₂ (f := fun s (_ : 0 ≤ s ∧ s ≤ t) => (f s : EReal)) t ⟨ht, le_rfl⟩
    · apply iSup_le; intro q
      split_ifs with h
      · exact le_iSup₂ (f := fun s (_ : 0 ≤ s ∧ s ≤ t) => (f s : EReal)) (q : ℝ) h
      · exact bot_le

def Gv (v : Option ℕ → ℝ) : Prop :=
  0 < v none ∧ (∀ j, 0 ≤ v (some j)) ∧ ∀ u : ℝ, ∃ K, u < ∑ j ∈ Finset.range K, v (some j)

lemma eqCount_eq_of (R : ℝ) (X : ℕ → ℝ) (hX : ∀ j, 0 ≤ X j) (t : ℝ) (K : ℕ)
    (h1 : t < R + ∑ j ∈ Finset.range K, X j) (h2 : ∀ m < K, R + ∑ j ∈ Finset.range m, X j ≤ t) :
    eqCount R X t = K := by
  unfold eqCount
  have : {k : ℕ | R + ∑ j ∈ Finset.range k, X j ≤ t} = Set.Iio K := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    constructor
    · intro hk; by_contra hc
      have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (not_lt.mp hc))
        (fun i _ _ => hX i) (f := X)
      linarith
    · exact h2 k
  have h' : Nat.card {k : ℕ // R + ∑ j ∈ Finset.range k, X j ≤ t} = Nat.card (Set.Iio K) := by
    rw [← this]; rfl
  rw [h']; simp

lemma RC_cntv (v : Option ℕ → ℝ) (hv : Gv v) : RC (fun u => (cntv v u : ℝ)) := by
  classical
  intro s
  have hex : ∃ K, s < v none + ∑ j ∈ Finset.range K, v (some j) := by
    obtain ⟨K, hK⟩ := hv.2.2 s; exact ⟨K, by linarith [hv.1]⟩
  set K := Nat.find hex
  have hK := Nat.find_spec hex
  have hmin : ∀ k < K, v none + ∑ j ∈ Finset.range k, v (some j) ≤ s := fun k hk => by
    have := Nat.find_min hex hk; push Not at this; exact this
  refine ⟨v none + ∑ j ∈ Finset.range K, v (some j) - s, by linarith, fun u hu1 hu2 => ?_⟩
  unfold cntv
  beta_reduce
  rw [eqCount_eq_of _ _ hv.2.1 u K (by linarith) (fun k hk => le_trans (hmin k hk) hu1),
    eqCount_eq_of _ _ hv.2.1 s K hK hmin]

lemma RC_FbW (t : ℝ) (w : W m) (h1 : Gv w.1) (h2 : ∀ i, Gv (w.2 i)) : RC (FbW t w) := by
  have := ((RC_const (cntv w.1 t : ℝ)).sub (RC_cntv _ h1)).sub
    (RC_sum Finset.univ (fun i u => (cntv (w.2 i) t : ℝ) - cntv (w.2 i) u)
      (fun i => (RC_const _).sub (RC_cntv _ (h2 i))))
  exact this

lemma RC_FfW (w : W m) (h1 : Gv w.1) (h2 : ∀ i, Gv (w.2 i)) : RC (FfW w) :=
  (RC_cntv _ h1).sub (RC_sum Finset.univ (fun i u => (cntv (w.2 i) u : ℝ)) (fun i => RC_cntv _ (h2 i)))

lemma measurable_cntv (u : ℝ) : Measurable (fun v : Option ℕ → ℝ => cntv v u) :=
  measurable_eqCount (fun v : Option ℕ → ℝ => v none) (fun j v => v (some j))
    (measurable_pi_apply _) (fun j => measurable_pi_apply _) u

lemma measurable_FbW (t s : ℝ) : Measurable (fun w : W m => FbW t w s) := by
  unfold FbW
  have hc : ∀ u, Measurable (fun v : Option ℕ → ℝ => (cntv v u : ℝ)) := fun u =>
    measurable_from_top.comp (measurable_cntv u)
  refine ((hc t).comp measurable_fst |>.sub ((hc s).comp measurable_fst)).sub
    (Finset.measurable_sum _ fun i _ => ?_)
  exact ((hc t).comp ((measurable_pi_apply i).comp measurable_snd)).sub
    ((hc s).comp ((measurable_pi_apply i).comp measurable_snd))

lemma measurable_FfW (s : ℝ) : Measurable (fun w : W m => FfW w s) := by
  unfold FfW
  have hc : ∀ u, Measurable (fun v : Option ℕ → ℝ => (cntv v u : ℝ)) := fun u =>
    measurable_from_top.comp (measurable_cntv u)
  exact ((hc s).comp measurable_fst).sub (Finset.measurable_sum _ fun i _ =>
    (hc s).comp ((measurable_pi_apply i).comp measurable_snd))

lemma measurable_Sc (t : ℝ) (f : W m → ℝ → ℝ) (hf : ∀ s, Measurable (fun w => f w s)) :
    Measurable (fun w => Sc t (f w)) := by
  unfold Sc
  refine Measurable.max (measurable_coe_real_ereal.comp (hf t)) (Measurable.iSup fun q => ?_)
  by_cases h : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ t
  · simp only [h, and_self, if_true]; exact measurable_coe_real_ereal.comp (hf q)
  · simp only [h, if_false]; exact measurable_const

end target

section aeGood
variable {m : ℕ} {μA μS : Measure ℝ} [IsProbabilityMeasure μA] [IsProbabilityMeasure μS]
  [IsProbabilityMeasure (eqLaw μA)] [IsProbabilityMeasure (eqLaw μS)]

lemma ae_Gv_single {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure (eqLaw μ)]
    (hμ : IsTimeLaw μ) : ∀ᵐ v ∂(Measure.infinitePi (nu μ)), Gv v := by
  have hind : iIndepFun (fun (o : Option ℕ) (v : Option ℕ → ℝ) => v o) (Measure.infinitePi (nu μ)) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  exact good_single hμ (fun (o : Option ℕ) (v : Option ℕ → ℝ) => v o) (fun o => measurable_pi_apply o) hind
    (Measure.infinitePi_map_eval _ none) (fun j => Measure.infinitePi_map_eval _ (some j))

lemma ae_Gv_Lam (hA : IsTimeLaw μA) (hS : IsTimeLaw μS) :
    ∀ᵐ w ∂(Lam m μA μS), Gv w.1 ∧ ∀ i, Gv (w.2 i) := by
  have h1 : ∀ᵐ w ∂(Lam m μA μS), Gv w.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_Gv_single hA)
  have h2' : ∀ᵐ x ∂(Measure.pi fun _ : Fin m => Measure.infinitePi (nu μS)), ∀ i, Gv (x i) := by
    rw [ae_all_iff]; intro i
    exact (measurePreserving_eval (fun _ : Fin m => Measure.infinitePi (nu μS)) i).quasiMeasurePreserving.ae
      (ae_Gv_single hS)
  have h2 : ∀ᵐ w ∂(Lam m μA μS), ∀ i, Gv (w.2 i) :=
    Measure.quasiMeasurePreserving_snd.ae h2'
  filter_upwards [h1, h2] with w a b using ⟨a, b⟩

end aeGood

section final
variable {m : ℕ} {μA μS : Measure ℝ} [IsProbabilityMeasure μA] [IsProbabilityMeasure μS]

lemma M_prob {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure (eqLaw μ)]
    (hμ : IsTimeLaw μ) : IsProbabilityMeasure (M μ) := by
  constructor
  have h := congrArg (fun ν : Measure (Option ℕ → ℝ) => ν Set.univ) (map_piv hμ)
  rw [Measure.map_apply measurable_piv MeasurableSet.univ, Set.preimage_univ] at h
  rw [h, measure_univ]

lemma measurable_piJ : Measurable (piJ (m := m)) := by
  unfold piJ
  refine Measurable.prodMk (measurable_piv.comp measurable_fst) ?_
  rw [measurable_pi_iff]; intro i
  exact measurable_piv.comp ((measurable_pi_apply i).comp measurable_snd)

lemma law_V {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure (eqLaw μA)] [IsProbabilityMeasure (eqLaw μS)]
    (F : RenewalFamily Ω P m μA μS) :
    P.map (fun ω => (((fun o => F.arr o ω), fun i o => F.srv i o ω) : W m)) = Lam m μA μS := by
  set Z : Option ℕ ⊕ (Fin m × Option ℕ) → Ω → ℝ :=
    fun k ω => Sum.elim (fun j => F.arr j ω) (fun p => F.srv p.1 p.2 ω) k with hZ
  have hZm : ∀ k, Measurable (Z k) := by
    intro k; cases k with
    | inl o => exact F.measurable_arr o
    | inr p => exact F.measurable_srv p.1 p.2
  have h1 : P.map (fun ω k => Z k ω) = Measure.infinitePi (fun k => P.map (Z k)) :=
    F.indep_all.map_fun_eq_infinitePi_map hZm
  have h2 : (fun k => P.map (Z k)) = nuJ m μA μS := by
    funext k
    cases k with
    | inl o =>
      cases o with
      | none => exact F.law_arr_none
      | some j => exact F.law_arr_some j
    | inr p =>
      obtain ⟨i, o⟩ := p
      cases o with
      | none => exact F.law_srv_none i
      | some j => exact F.law_srv_some i j
  have hZf : Measurable (fun ω k => Z k ω) := measurable_pi_iff.mpr hZm
  have e : (fun ω => (((fun o => F.arr o ω), fun i o => F.srv i o ω) : W m)) =
      Rf ∘ (fun ω k => Z k ω) := rfl
  rw [e, ← Measure.map_map measurable_Rf hZf, h1, h2, ← Lam_map_Rinv,
    Measure.map_map measurable_Rf measurable_Rinv]
  have : Rf ∘ Rinv = (id : W m → W m) := by funext w; rfl
  rw [this, Measure.map_id]

theorem reversal (hm : 0 < m) (hA : IsTimeLaw μA) (hS : IsTimeLaw μS)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : RenewalFamily Ω P m μA μS) (t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    P.real {ω | (x : EReal) ≤ supUpTo (fun s => ((F.Ae ω t : ℝ) - F.Ae ω s) -
        ∑ i, ((F.Ne i ω t : ℝ) - F.Ne i ω s)) t} ≤
      P.real {ω | (x : EReal) ≤ supUpTo (fun s => (F.Ae ω s : ℝ) - ∑ i, (F.Ne i ω s : ℝ)) t} := by
  haveI : IsProbabilityMeasure (eqLaw μA) := by
    rw [← F.law_arr_none]; exact Measure.isProbabilityMeasure_map (F.measurable_arr none).aemeasurable
  haveI : IsProbabilityMeasure (eqLaw μS) := by
    rw [← F.law_srv_none ⟨0, hm⟩]
    exact Measure.isProbabilityMeasure_map (F.measurable_srv ⟨0, hm⟩ none).aemeasurable
  haveI := M_prob hA
  haveI := M_prob hS
  set V : Ω → W m := fun ω => ((fun o => F.arr o ω), fun i o => F.srv i o ω) with hVdef
  have hVm : Measurable V := by
    refine Measurable.prodMk ?_ ?_
    · rw [measurable_pi_iff]; exact F.measurable_arr
    · rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; exact F.measurable_srv i
  have hV : P.map V = Lam m μA μS := law_V F
  set MJ : Measure (D × (Fin m → D)) := (M μA).prod (Measure.pi fun _ : Fin m => M μS) with hMJ
  have hpiJ : MJ.map piJ = Lam m μA μS := by
    have e : (piJ : D × (Fin m → D) → W m) = Prod.map piv (fun y i => piv (y i)) := rfl
    have hpm : Measurable (fun (y : Fin m → D) (i : Fin m) => piv (y i)) := by
      rw [measurable_pi_iff]; intro i; exact measurable_piv.comp (measurable_pi_apply i)
    rw [e, hMJ, ← Measure.map_prod_map _ _ measurable_piv hpm, map_piv hA, Lam]
    congr 1
    haveI : ∀ i : Fin m, SigmaFinite ((M μS).map piv) := fun i => by rw [map_piv hS]; infer_instance
    rw [Measure.pi_map_pi (fun i => measurable_piv.aemeasurable)]
    simp_rw [map_piv hS]
  have hTJ : MeasurePreserving (TJ t) MJ MJ := by
    have e : (TJ t : D × (Fin m → D) → D × (Fin m → D)) = Prod.map (T t) (fun y i => T t (y i)) := rfl
    rw [e]
    exact (T_pres hA t).prod (measurePreserving_pi _ _ (fun i => T_pres hS t))
  -- events on W
  set Ebc : Set (W m) := {w | (x : EReal) ≤ Sc t (FbW t w)} with hEbc
  set Efc : Set (W m) := {w | (x : EReal) ≤ Sc t (FfW w)} with hEfc
  have hEbcm : MeasurableSet Ebc :=
    measurableSet_le measurable_const (measurable_Sc t _ (fun s => measurable_FbW t s))
  have hEfcm : MeasurableSet Efc :=
    measurableSet_le measurable_const (measurable_Sc t _ (fun s => measurable_FfW s))
  have hgoodP : ∀ᵐ ω ∂P, Gv (V ω).1 ∧ ∀ i, Gv ((V ω).2 i) :=
    ae_of_ae_map hVm.aemeasurable (by rw [hV]; exact ae_Gv_Lam hA hS)
  have hL : {ω | (x : EReal) ≤ supUpTo (fun s => ((F.Ae ω t : ℝ) - F.Ae ω s) -
        ∑ i, ((F.Ne i ω t : ℝ) - F.Ne i ω s)) t} =ᵐ[P] V ⁻¹' Ebc := by
    filter_upwards [hgoodP] with ω hω
    have : supUpTo (fun s => ((F.Ae ω t : ℝ) - F.Ae ω s) - ∑ i, ((F.Ne i ω t : ℝ) - F.Ne i ω s)) t =
        Sc t (FbW t (V ω)) := supUpTo_eq_Sc t ht.le _ (RC_FbW t (V ω) hω.1 hω.2)
    change ((x : EReal) ≤ supUpTo _ t) = ((x : EReal) ≤ Sc t (FbW t (V ω)))
    rw [this]
  have hR : {ω | (x : EReal) ≤ supUpTo (fun s => (F.Ae ω s : ℝ) - ∑ i, (F.Ne i ω s : ℝ)) t}
      =ᵐ[P] V ⁻¹' Efc := by
    filter_upwards [hgoodP] with ω hω
    have : supUpTo (fun s => (F.Ae ω s : ℝ) - ∑ i, (F.Ne i ω s : ℝ)) t = Sc t (FfW (V ω)) :=
      supUpTo_eq_Sc t ht.le _ (RC_FfW (V ω) hω.1 hω.2)
    change ((x : EReal) ≤ supUpTo _ t) = ((x : EReal) ≤ Sc t (FfW (V ω)))
    rw [this]
  -- a.e. properties on MJ
  have hG1 : ∀ᵐ dj ∂MJ, Gv (piJ dj).1 ∧ ∀ i, Gv ((piJ dj).2 i) :=
    ae_of_ae_map measurable_piJ.aemeasurable (by rw [hpiJ]; exact ae_Gv_Lam hA hS)
  have hG2 : ∀ᵐ dj ∂MJ, Gv (piJ (TJ t dj)).1 ∧ ∀ i, Gv ((piJ (TJ t dj)).2 i) :=
    hTJ.quasiMeasurePreserving.ae hG1
  have hRgM : ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ], ∀ᵐ d ∂(M μ), d ∈ Rg := by
    intro μ _
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Rg) _
  have hRg : ∀ᵐ dj ∂MJ, dj.1 ∈ Rg ∧ ∀ i, dj.2 i ∈ Rg := by
    have a1 : ∀ᵐ dj ∂MJ, dj.1 ∈ Rg := Measure.quasiMeasurePreserving_fst.ae hRgM
    have a2' : ∀ᵐ y ∂(Measure.pi fun _ : Fin m => M μS), ∀ i, y i ∈ Rg := by
      rw [ae_all_iff]; intro i
      exact (measurePreserving_eval (fun _ : Fin m => M μS) i).quasiMeasurePreserving.ae hRgM
    have a2 : ∀ᵐ dj ∂MJ, ∀ i, dj.2 i ∈ Rg := Measure.quasiMeasurePreserving_snd.ae a2'
    filter_upwards [a1, a2] with dj h1 h2 using ⟨h1, h2⟩
  have goodD : ∀ d : D, Gv (piv d) → d ∈ Rg → GoodD t d := by
    intro d hg hr
    have hr' : 0 < d.2 ∧ d.2 < d.1 0 := hr
    refine ⟨fun j => ?_, hr, ?_⟩
    · cases j with
      | zero => linarith
      | succ l => exact hg.2.1 l
    · obtain ⟨K, hK⟩ := hg.2.2 t
      exact ⟨K, by unfold pt; have : d.2 > 0 := hr'.1; simp only [piv, Option.elim] at hK; linarith⟩
  have hmono : piJ ⁻¹' Ebc ≤ᵐ[MJ] TJ t ⁻¹' (piJ ⁻¹' Efc) := by
    filter_upwards [hG1, hG2, hRg] with dj h1 h2 h3
    intro hdj
    change (x : EReal) ≤ Sc t (FbW t (piJ dj)) at hdj
    change (x : EReal) ≤ Sc t (FfW (piJ (TJ t dj)))
    have g1 : GoodD t dj.1 := goodD _ h1.1 h3.1
    have g2 : ∀ i, GoodD t (dj.2 i) := fun i => goodD _ (h1.2 i) (h3.2 i)
    rw [← supUpTo_eq_Sc t ht.le _ (RC_FbW t _ h1.1 h1.2), ← Fb_eq] at hdj
    rw [← supUpTo_eq_Sc t ht.le _ (RC_FfW _ h2.1 h2.2), ← Ff_eq]
    have hle := sup_le t ht.le dj g1 g2
    have hxle := le_trans hdj hle
    by_contra hc
    push Not at hc
    have : max 0 (supUpTo (Ff (TJ t dj)) t) < (x : EReal) :=
      max_lt (by exact_mod_cast hx) hc
    exact absurd hxle (not_le.mpr this)
  have key : P {ω | (x : EReal) ≤ supUpTo (fun s => ((F.Ae ω t : ℝ) - F.Ae ω s) -
        ∑ i, ((F.Ne i ω t : ℝ) - F.Ne i ω s)) t} ≤
      P {ω | (x : EReal) ≤ supUpTo (fun s => (F.Ae ω s : ℝ) - ∑ i, (F.Ne i ω s : ℝ)) t} := by
    rw [measure_congr hL, measure_congr hR, ← Measure.map_apply hVm hEbcm,
      ← Measure.map_apply hVm hEfcm, hV, ← hpiJ, Measure.map_apply measurable_piJ hEbcm,
      Measure.map_apply measurable_piJ hEfcm]
    calc MJ (piJ ⁻¹' Ebc) ≤ MJ (TJ t ⁻¹' (piJ ⁻¹' Efc)) := measure_mono_ae hmono
      _ = MJ (piJ ⁻¹' Efc) := hTJ.measure_preimage (measurable_piJ hEfcm).nullMeasurableSet
  exact ENNReal.toReal_mono (measure_ne_top _ _) key

end final

end RevAux
end GIGnBounds.Tail

open GIGnBounds.Tail in
theorem solution (m : ℕ) (hm : 0 < m) (μA μS : Measure ℝ) [IsProbabilityMeasure μA] [IsProbabilityMeasure μS]
    (hA : IsTimeLaw μA) (hS : IsTimeLaw μS)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : RenewalFamily Ω P m μA μS) (t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    P.real {ω | (x : EReal) ≤ supUpTo (fun s => ((F.Ae ω t : ℝ) - F.Ae ω s) - ∑ i, ((F.Ne i ω t : ℝ) - F.Ne i ω s)) t} ≤
      P.real {ω | (x : EReal) ≤ supUpTo (fun s => (F.Ae ω s : ℝ) - ∑ i, (F.Ne i ω s : ℝ)) t} :=
  GIGnBounds.Tail.RevAux.reversal hm hA hS Ω P F t x ht hx
