-- Prove2me | solution 1 for ConformalCovariateShift.conformal_coverage
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T16:48:41.860911+00:00
-- url     : https://prove2.me/submissions/cb18c777-c68c-4b46-90fe-e1ad279dd5e6

import Mathlib
import Definitions.hex_fc.hex_a2.Def_ConformalCovariateShift_Basic

open MeasureTheory ProbabilityTheory

namespace ConformalCovariateShift

theorem _root_.solution {Omega : Type*} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    {d n : ℕ} (Z : Fin (n + 1) → Omega → DataPt d) (hZ : IsExchangeable P Z)
    (S : ScoreFn (DataPt d)) (hS : ∀ i, Measurable (fun z : Fin (n + 1) → DataPt d => scores S z i))
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ENNReal.ofReal (1 - α) ≤
      P {ω | (Z (Fin.last n) ω).2 ∈
        conformalBand S α (fun i => Z i.castSucc ω) (Z (Fin.last n) ω).1} ∧
    (P {ω | ∃ i j, i ≠ j ∧ scores S (fun k => Z k ω) i = scores S (fun k => Z k ω) j} = 0 →
      P {ω | (Z (Fin.last n) ω).2 ∈
        conformalBand S α (fun i => Z i.castSucc ω) (Z (Fin.last n) ω).1} ≤
        ENNReal.ofReal (1 - α + 1 / ((n : ℝ) + 1))) := by
  classical
  have hs (ω : Omega) : withTest (fun i => Z i.castSucc ω) (Z (Fin.last n) ω) = fun i => Z i ω := by
    funext i
    exact Fin.lastCases (by simp [withTest]) (fun j => by simp [withTest]) i
  have hperm (z : Fin (n+1) → DataPt d) (σ : Equiv.Perm (Fin (n+1))) (i) :
      scores S (z ∘ σ) i = scores S z (σ i) := by
    unfold scores
    congr 1
    have he : (Finset.univ.erase i).map σ.toEmbedding = Finset.univ.erase (σ i) := by
      simp [Finset.map_erase]
    rw [← he]
    change _ = Multiset.map z (Multiset.map σ (Finset.univ.erase i).val)
    rw [Multiset.map_map]
  have hex : IsExchangeable P (fun i ω => scores S (fun j => Z j ω) i) := by
    refine ⟨fun i => (hS i).comp (measurable_pi_lambda _ hZ.1), fun σ => ?_⟩
    have h := congrArg (Measure.map (scores S)) (hZ.2 σ)
    rw [Measure.map_map (measurable_pi_lambda _ hS) (measurable_pi_lambda _ fun i => hZ.1 (σ i)),
      Measure.map_map (measurable_pi_lambda _ hS) (measurable_pi_lambda _ hZ.1)] at h
    convert h using 2
    · funext ω i
      exact (hperm _ σ i).symm
    · rfl
  simp only [conformalBand, Set.mem_setOf_eq, Prod.eta, hs]
  have bound
      {n : ℕ} (V : Fin (n + 1) → Omega → ℝ) (hV : IsExchangeable P V)
      (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
      ENNReal.ofReal β ≤ P {ω | (V (Fin.last n) ω : EReal) ≤ quantileWithInf β (fun i => V i ω)} ∧
      (P {ω | ∃ i j, i ≠ j ∧ V i ω = V j ω} = 0 →
        P {ω | (V (Fin.last n) ω : EReal) ≤ quantileWithInf β (fun i => V i ω)} ≤
          ENNReal.ofReal (β + 1 / ((n : ℝ) + 1))) := by
    classical
    have qi_meas_eq{n : ℕ} (v : Fin (n + 1) → ℝ) (z : EReal) (hz : z < (v (Fin.last n) : EReal)) :
        augDist (fun _ => 1 / ((n : ℝ) + 1)) v (Set.Iic z) =
          discreteDist (fun _ => 1 / ((n : ℝ) + 1)) (fun i => (v i : EReal)) (Set.Iic z) := by
      unfold augDist discreteDist
      simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic]
      split_ifs with h
      · subst h
        have h1 : (⊤ : EReal) ∉ Set.Iic z := by
          simp only [Set.mem_Iic, top_le_iff]; rintro rfl; exact absurd hz (by simp)
        have h2 : ((v (Fin.last n) : ℝ) : EReal) ∉ Set.Iic z := by
          simp only [Set.mem_Iic, not_le]; exact hz
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      · rfl
    
    have quantile_with_inf_iff {n : ℕ} (v : Fin (n + 1) → ℝ) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
        (v (Fin.last n) : EReal) ≤ quantileWithInf β v ↔ (v (Fin.last n) : EReal) ≤ empQuantile β v := by
      unfold quantileWithInf empQuantile quantile
      rw [le_sInf_iff, le_sInf_iff]
      constructor
      · intro h z hz
        by_contra hlt
        rw [not_le] at hlt
        exact absurd (h z (by simp only [Set.mem_setOf_eq] at hz ⊢; rw [qi_meas_eq v z hlt]; exact hz)) (not_le.mpr hlt)
      · intro h z hz
        by_contra hlt
        rw [not_le] at hlt
        exact absurd (h z (by simp only [Set.mem_setOf_eq] at hz ⊢; rw [← qi_meas_eq v z hlt]; exact hz)) (not_le.mpr hlt)
    let m : ℝ := (n : ℝ) + 1
    have hm : 0 < m := by dsimp [m]; positivity
    let k := ⌈β*m⌉₊
    have hk0 : 0 < k := Nat.ceil_pos.mpr (mul_pos hβ0 hm)
    have hk1 : k ≤ n+1 := by
      apply Nat.ceil_le.mpr
      push_cast
      simpa [m] using (mul_le_mul_of_nonneg_right hβ1.le hm.le)
    let r : Fin (n+1) := ⟨k-1, by omega⟩
    have hcdf (v : Fin (n+1) → ℝ) (t : EReal) :
        ENNReal.ofReal β ≤ discreteDist (fun _ => 1 / m) (fun i => (v i : EReal)) (Set.Iic t) ↔
        k ≤ (Finset.univ.filter (fun i => (v i : EReal) ≤ t)).card := by
      unfold discreteDist
      simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Set.mem_Iic, Pi.one_apply,
        mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_const]
      rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)]
      rw [Nat.ceil_le]
      rw [← div_eq_mul_one_div, le_div_iff₀ hm]
    have heq (v : Fin (n+1) → ℝ) : empQuantile β v = (v (Tuple.sort v r) : EReal) := by
      let e := Tuple.sort v
      have hs : Monotone (fun i => (v (e i) : EReal)) := fun i j hij =>
        EReal.coe_le_coe_iff.mpr (Tuple.monotone_sort v hij)
      have he (t : EReal) :
          k ≤ (Finset.univ.filter (fun i => (v i : EReal) ≤ t)).card ↔ (v (e r) : EReal) ≤ t := by
        have hcard : (Finset.univ.filter (fun i => (v (e i) : EReal) ≤ t)).card =
            (Finset.univ.filter (fun i => (v i : EReal) ≤ t)).card := by
          apply Finset.card_bij' (fun i _ => e i) (fun j _ => e.symm j) <;> simp_all
        rw [← Tuple.lt_card_le_iff_apply_le_of_monotone (j := r) hs, hcard]
        change k ≤ _ ↔ k - 1 < _
        omega
      unfold empQuantile quantile
      change sInf {t | ENNReal.ofReal β ≤ discreteDist (fun _ => 1 / m) (fun i => (v i : EReal)) (Set.Iic t)} = _
      simp_rw [hcdf, he]
      exact csInf_Ici
    have event (ω : Omega) := quantile_with_inf_iff (fun i => V i ω) β hβ0 hβ1
    simp only [event, heq, EReal.coe_le_coe_iff]
    let X := fun ω i => V i ω
    let A := fun (i : Fin (n+1)) => {v : Fin (n+1) → ℝ | v i ≤ v (Tuple.sort v r)}
    have hA (i) : MeasurableSet (A i) := by
      have eqn : A i = ⋃ σ : Equiv.Perm (Fin (n+1)), {v | Monotone (v ∘ σ) ∧ v i ≤ v (σ r)} := by
        ext v
        simp only [Set.mem_iUnion, Set.mem_setOf_eq]
        constructor
        · intro hv
          exact ⟨Tuple.sort v, Tuple.monotone_sort v, hv⟩
        · rintro ⟨σ, hm, hv⟩
          exact hv.trans_eq (congrFun (Tuple.comp_sort_eq_comp_iff_monotone.mpr hm) r)
      rw [eqn]
      apply MeasurableSet.iUnion
      intro σ
      rw [Set.setOf_and]
      refine MeasurableSet.inter ?_ (measurableSet_le (measurable_pi_apply i) (measurable_pi_apply (σ r)))
      change MeasurableSet {v : Fin (n+1) → ℝ | ∀ a b, a ≤ b → v (σ a) ≤ v (σ b)}
      simp only [Set.setOf_forall]
      exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
    have hX : Measurable X := measurable_pi_lambda _ hV.1
    let B := fun i => X ⁻¹' A i
    let l := Fin.last n
    have hB (i) : MeasurableSet (B i) := (hA i).preimage hX
    have hsame (i) : P (B i) = P (B l) := by
      let σ := Equiv.swap l i
      have h := congrArg (fun μ : Measure (Fin (n+1) → ℝ) => μ (A l)) (hV.2 σ)
      simp only [Measure.map_apply (measurable_pi_lambda _ fun j => hV.1 (σ j)) (hA l),
        Measure.map_apply hX (hA l)] at h
      convert h using 2
      ext ω
      change (X ω i ≤ _) ↔ ((X ω ∘ σ) l ≤ _)
      have hs := congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := X ω) (σ := σ)) r
      change (X ω i ≤ _) ↔ (X ω (σ l) ≤ (X ω ∘ σ) (Tuple.sort (X ω ∘ σ) r))
      rw [show σ l = i from Equiv.swap_apply_left ..]
      exact Iff.of_eq (congrArg (fun t => X ω i ≤ t) hs.symm)
      exact (Measure.map_apply hX (hA l)).symm
    let F := fun i => (B i).indicator (1 : Omega → ℝ)
    have hF (i) : Integrable (F i) P := (integrable_const _).indicator (hB i)
    have hint : (∫ ω, ∑ i, F i ω ∂P) = m * P.real (B l) := by
      rw [integral_finsetSum _ (fun i _ => hF i)]
      simp only [F, integral_indicator_one (hB _), measureReal_def, hsame]
      simp [m, nsmul_eq_mul]
    have hcount (ω) : (∑ i, F i ω) = ∑ j : Fin (n+1),
        if X ω (Tuple.sort (X ω) j) ≤ X ω (Tuple.sort (X ω) r) then (1:ℝ) else 0 := by
      rw [← Equiv.sum_comp (Tuple.sort (X ω)) (fun i => F i ω)]
      rfl
    have hr : (∑ j : Fin (n+1), if j ≤ r then (1:ℝ) else 0) = k := by
      rw [← Finset.sum_filter]
      have he : (Finset.univ.filter (fun j => j ≤ r)) = Finset.Iic r := by ext; simp
      rw [he, Finset.sum_const, Fin.card_Iic]
      simp only [nsmul_eq_mul, mul_one]
      congr 1
      change k-1+1 = k
      omega
    change ENNReal.ofReal β ≤ P (B l) ∧ (_ → P (B l) ≤ _)
    constructor
    · rw [← ofReal_measureReal (μ := P) (s := B l)]
      apply ENNReal.ofReal_le_ofReal
      have hlow : (∫ _, (k:ℝ) ∂P) ≤ ∫ ω, ∑ i, F i ω ∂P := by
        apply integral_mono (integrable_const _) (integrable_finsetSum _ fun i _ => hF i)
        intro ω
        change (k:ℝ) ≤ ∑ i, F i ω
        rw [hcount, ← hr]
        apply Finset.sum_le_sum
        intro j _
        split_ifs <;> first | linarith | exact False.elim (by apply_assumption; exact Tuple.monotone_sort (X ω) (by assumption))
      rw [hint] at hlow
      simp at hlow
      have hh : β * m ≤ k := Nat.le_ceil _
      nlinarith
    · intro ht
      have hae : ∀ᵐ ω ∂P, Function.Injective (X ω) := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp ht] with ω hω i j hij
        by_contra hn
        exact hω ⟨i,j,hn,hij⟩
      have hupper : (∫ ω, ∑ i, F i ω ∂P) = ∫ _, (k:ℝ) ∂P := by
        apply integral_congr_ae
        filter_upwards [hae] with ω hω
        have hstrict := (Tuple.monotone_sort (X ω)).strictMono_of_injective (hω.comp (Tuple.sort (X ω)).injective)
        rw [hcount, ← hr]
        apply Finset.sum_congr rfl
        intro i _
        simp only [← Function.comp_apply (f := X ω) (g := (Tuple.sort (X ω) : _ → _)), hstrict.le_iff_le]
      rw [hint] at hupper
      simp at hupper
      rw [← ofReal_measureReal (μ := P) (s := B l)]
      apply ENNReal.ofReal_le_ofReal
      change _ ≤ β + 1 / m
      have hk := Nat.ceil_lt_add_one (show 0 ≤ β*m by positivity)
      change (k:ℝ) < β*m+1 at hk
      have hd : (1/m)*m = 1 := div_mul_cancel₀ _ hm.ne'
      nlinarith
  exact bound _ hex (1-α) (by linarith) (by linarith)

end ConformalCovariateShift
