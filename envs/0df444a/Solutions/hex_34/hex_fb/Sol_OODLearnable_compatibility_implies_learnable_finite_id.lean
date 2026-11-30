-- Prove2me | solution 1 for OODLearnable.compatibility_implies_learnable_finite_id
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:59:12.171606+00:00
-- url     : https://prove2.me/submissions/7f2c4223-1d49-427d-9d44-c9ad386dd099

import Mathlib
import Definitions.hex_9e.hex_22.Def_OODLearnable_Basic

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace OODLearnable

theorem _root_.solution {dim : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin dim))} (h𝒳 : Bornology.IsBounded 𝒳) {K : ℕ}
    (ℓ : Fin (K + 1) → Fin (K + 1) → ℝ≥0) (hℓ : IsOODLoss ℓ)
    (H : Set (𝒳 → Fin (K + 1))) (hHne : H.Nonempty) (hHmeas : ∀ h ∈ H, Measurable h)
    (𝒟 : Set (Domain 𝒳 K)) (h𝒟 : IsFiniteIDSpace 𝒟) (hC3 : Compatibility ℓ 𝒟 H) :
    IsLearnable ℓ 𝒟 H ∧
      ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        IsLearnableAtRate ℓ 𝒟 H (fun n => 1 / Real.sqrt ((n : ℝ) ^ (1 - θ))) := by
  classical
  by_cases empty : 𝒟 = ∅
  · subst 𝒟
    obtain ⟨h,hh⟩ := hHne
    have ok : IsConsistent ℓ ∅ H (fun _ _ => h) (fun _ => 0) := ⟨fun _ _ _ => hh,antitone_const,tendsto_const_nhds,by simp⟩
    exact ⟨⟨_,_,ok⟩,fun _ _ => ⟨_,_,0,ok,by simp⟩⟩
  let F := Domain.DI '' 𝒟
  have dist (μ ν : F) (hne : μ ≠ ν) : ∃ B : Set (𝒳 × Fin K), MeasurableSet B ∧
      (μ.val : Measure (𝒳 × Fin K)) B ≠ (ν.val : Measure (𝒳 × Fin K)) B := by
    by_contra! h
    apply hne
    apply Subtype.ext
    apply Subtype.ext
    exact Measure.ext h
  have opt (μ : F) (n : ℕ) : ∃ h ∈ H, ∀ D ∈ 𝒟, D.DI = μ.val →
      riskOut ℓ D h ≤ (⨅ g ∈ H, riskOut ℓ D g) + ENNReal.ofReal (1/((n:ℝ)+1)) ∧
      riskIn ℓ D h ≤ (⨅ g ∈ H, riskIn ℓ D g) + ENNReal.ofReal (1/((n:ℝ)+1)) := by
    obtain ⟨D',hd,he⟩ := μ.property
    simpa [he] using hC3 D' hd (1/((n:ℝ)+1)) (by positivity)
  let counts (B : Set (𝒳 × Fin K)) (n : ℕ) (s : Fin n → 𝒳 × Fin K) : ℝ :=
    ∑ i, B.indicator (fun _ => (1:ℝ)) (s i)
  have cheb (D : Domain 𝒳 K) (B : Set (𝒳 × Fin K)) (hB : MeasurableSet B) (n : ℕ)
      (d : ℝ) (hd : 0 < d) :
      sampleMeasure D n {s | d ≤ |counts B n s - n * (D.DI : Measure (𝒳 × Fin K)).real B|} ≤
        ENNReal.ofReal ((n:ℝ)/d^2) := by
    haveI : IsProbabilityMeasure (sampleMeasure D n) := by unfold sampleMeasure; infer_instance
    let μ := (D.DI : Measure (𝒳 × Fin K))
    let Y := B.indicator (fun _ => (1:ℝ))
    let X (i : Fin n) (s : Fin n → 𝒳 × Fin K) := Y (s i)
    have lp : MemLp Y 2 μ := (memLp_const (1:ℝ)).indicator hB
    have lpi (i : Fin n) : MemLp (X i) 2 (sampleMeasure D n) :=
      lp.comp_measurePreserving (measurePreserving_eval _ i)
    have lpS : MemLp (counts B n) 2 (sampleMeasure D n) := by
      simpa [counts,X,Y,Finset.sum_apply] using memLp_finsetSum Finset.univ (fun i _ => lpi i)
    have mean : (∫ s, counts B n s ∂sampleMeasure D n) = n*μ.real B := by
      change (∫ s, ∑ i, X i s ∂sampleMeasure D n) = _
      rw [integral_finsetSum _ (fun i _ => (lpi i).integrable (by norm_num))]
      have one (i : Fin n) : (∫ s, X i s ∂sampleMeasure D n) = μ.real B := by
        change (∫ s, Y (s i) ∂Measure.pi (fun _ : Fin n => μ)) = _
        have mp := measurePreserving_eval (fun _ : Fin n => μ) i
        rw [← integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact lp.aestronglyMeasurable),mp.map_eq]
        simp [Y,integral_indicator_const,hB]
      simp [one,nsmul_eq_mul]
    have bound : ProbabilityTheory.variance Y μ ≤ 1 := by
      have b := ProbabilityTheory.variance_le_sq_of_bounded (μ := μ) (X := Y) (a := 0) (b := 1)
        (ae_of_all _ fun z => by by_cases hz : z ∈ B <;> simp [Y,hz]) lp.aestronglyMeasurable.aemeasurable
      linarith
    have var : ProbabilityTheory.variance (counts B n) (sampleMeasure D n) ≤ n := by
      have he := ProbabilityTheory.variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => Y) (fun _ => lp)
      simp only [Finset.sum_apply,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
      change ProbabilityTheory.variance (fun s => ∑ i, Y (s i)) (Measure.pi (fun _ : Fin n => μ)) ≤ _
      have ef : (∑ i : Fin n, fun s : Fin n → 𝒳 × Fin K => Y (s i)) = fun s => ∑ i, Y (s i) := by funext s; simp
      rw [ef] at he
      rw [he]
      simpa using mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg n)
    simpa only [mean] using (ProbabilityTheory.meas_ge_le_variance_div_sq lpS hd).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right var (sq_nonneg d)))
  have fn : F.Nonempty := by
    obtain ⟨D,hD⟩ := Set.nonempty_iff_ne_empty.mpr empty
    exact ⟨D.DI,D,hD,rfl⟩
  letI := h𝒟.2.fintype
  letI : Nonempty F := fn.to_subtype
  have tests (j : F × F) : ∃ B : Set (𝒳 × Fin K), MeasurableSet B ∧ (j.1 ≠ j.2 →
      (j.1.val : Measure (𝒳 × Fin K)).real B ≠ (j.2.val : Measure (𝒳 × Fin K)).real B) := by
    by_cases e : j.1 = j.2
    · exact ⟨∅,MeasurableSet.empty,fun ne => (ne e).elim⟩
    obtain ⟨B,hB,hne⟩ := dist _ _ e
    exact ⟨B,hB,fun _ eq => hne ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp eq)⟩
  choose B hB hdist using tests
  let p (a : F) (j : F × F) := (a.val : Measure (𝒳 × Fin K)).real (B j)
  let δ (j : F × F) := if j.1 = j.2 then 1 else |p j.1 j-p j.2 j|/2
  have dp (j) : 0 < δ j := by
    by_cases he : j.1 = j.2
    · simp [δ,he]
    · simp only [δ,he,if_false]
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (hdist j he))) (by norm_num)
  let Acc (n : ℕ) (v : F × F → ℝ) (a : F) := ∀ j, |v j - n*p a j| < n*δ j
  let decode (n : ℕ) (v : F × F → ℝ) : F := if h : ∃ a, Acc n v a then h.choose else Classical.choice inferInstance
  let E (n : ℕ) (s : Fin n → 𝒳 × Fin K) := decode n (fun j => counts (B j) n s)
  have correct (n : ℕ) (hn : 1 ≤ n) (s) (a : F) (ok : Acc n (fun j => counts (B j) n s) a) : E n s = a := by
    have ex : ∃ b, Acc n (fun j => counts (B j) n s) b := ⟨a,ok⟩
    have ac : Acc n (fun j => counts (B j) n s) (E n s) := by
      change Acc n _ (if h : ∃ a, Acc n (fun j => counts (B j) n s) a then h.choose else _)
      rw [dif_pos ex]
      exact ex.choose_spec
    by_contra he
    let j : F × F := (E n s,a)
    have eq : δ j = |p (E n s) j - p a j|/2 := if_neg he
    have h1 := ac j
    have h2 := ok j
    rw [eq] at h1 h2
    have tri := abs_sub_le ((n:ℝ)*p (E n s) j) (counts (B j) n s) ((n:ℝ)*p a j)
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg n),abs_sub_comm ((n:ℝ)*p (E n s) j)] at tri
    linarith
  let C := ∑ j : F × F, (δ j ^ 2)⁻¹
  have fail (D : Domain 𝒳 K) (hD : D ∈ 𝒟) (n : ℕ) (hn : 1 ≤ n) :
      sampleMeasure D n {s | (E n s).val ≠ D.DI} ≤ ENNReal.ofReal (C/n) := by
    let a : F := ⟨D.DI,⟨D,hD,rfl⟩⟩
    let bad (j : F × F) := {s | (n:ℝ)*δ j ≤ |counts (B j) n s - n*p a j|}
    have sn : 0 < (n:ℝ) := by exact_mod_cast hn
    have incl : {s | (E n s).val ≠ D.DI} ⊆ ⋃ j, bad j := by
      intro s hs
      by_contra! h
      have ok : Acc n (fun j => counts (B j) n s) a := fun j => lt_of_not_ge (by
        intro z
        exact h (Set.mem_iUnion.mpr ⟨j,z⟩))
      exact hs (congrArg Subtype.val (correct n hn s a ok))
    calc
      _ ≤ _ := measure_mono incl
      _ ≤ _ := measure_iUnion_le bad
      _ = _ := tsum_fintype _
      _ ≤ ∑ j : F × F, ENNReal.ofReal ((δ j ^ 2)⁻¹ / n) := by
        refine Finset.sum_le_sum fun j _ => (cheb D _ (hB j) n _ (mul_pos sn (dp j))).trans ?_
        apply ENNReal.ofReal_le_ofReal
        apply le_of_eq
        field_simp
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        simp [C,Finset.sum_div]
  let Obs (n : ℕ) (s : Fin n → 𝒳 × Fin K) (i : Fin n) (j : F × F) : Fin 2 := if s i ∈ B j then 1 else 0
  have obsMeas (n) : Measurable (Obs n) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    exact Measurable.ite ((measurable_pi_apply i) (hB j)) measurable_const measurable_const
  have factor (n : ℕ) {β : Type} [MeasurableSpace β] (f : F → β) :
      Measurable (fun s => f (E n s)) := by
    let dec (t : Fin n → F × F → Fin 2) := decode n (fun j => ∑ i, ((t i j).val : ℝ))
    have eq (s) : dec (Obs n s) = E n s := by
      unfold dec E
      congr 1
      funext j
      apply Finset.sum_congr rfl
      intro i _
      by_cases hx : s i ∈ B j <;> simp [Obs,Set.indicator,hx]
    simpa only [Function.comp_def,eq] using (measurable_of_finite (fun t => f (dec t))).comp (obsMeas n)
  choose g hg hgopt using opt
  let A : Algorithm 𝒳 K := fun n s => g (E n s) n
  let M : ℝ≥0 := ∑ i, ∑ j, ℓ i j
  have loss (i j) : ℓ i j ≤ M := (Finset.single_le_sum (f := ℓ i) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun k => ∑ l, ℓ k l) (fun _ _ => zero_le) (Finset.mem_univ i))
  have cpos : 0 ≤ C := Finset.sum_nonneg fun j _ => by positivity
  let Z : ℝ := 1+2*(M:ℝ)*C
  have zp : 0 ≤ Z := by dsimp [Z]; positivity
  have hc : IsConsistent ℓ 𝒟 H A (fun n => Z*(1/((n:ℝ)+1))) := by
    refine ⟨fun n _ s => hg _ n, ?_, ?_, ?_⟩
    · intro i j hij
      dsimp
      gcongr
    · simpa using (tendsto_const_nhds (x := Z)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · intro D hD n hn
      let b := ENNReal.ofReal (1-D.piOut)
      let c := ENNReal.ofReal D.piOut
      have bc : b+c = 1 := by
        dsimp [b,c]
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr D.piOut.2.2.le) D.piOut.2.1,sub_add_cancel,ENNReal.ofReal_one]
      let e := 1/((n:ℝ)+1)
      have ep : 0 ≤ e := by dsimp [e]; positivity
      have rn (h) : risk ℓ D h ≤ M := by
        have hi : riskIn ℓ D h ≤ M := (lintegral_mono (μ := (D.DI : Measure (𝒳 × Fin K))) (fun (p : 𝒳 × Fin K) => ENNReal.coe_le_coe.mpr (loss (h p.1) p.2.castSucc))).trans (by simp)
        have ho : riskOut ℓ D h ≤ M := (lintegral_mono (μ := (D.DO : Measure 𝒳)) (fun x => ENNReal.coe_le_coe.mpr (loss (h x) (Fin.last K)))).trans (by simp)
        exact (add_le_add (mul_le_mul_right hi b) (mul_le_mul_right ho c)).trans_eq (by rw [← add_mul,bc,one_mul])
      let W := {s | (E n s).val ≠ D.DI}
      have mw : MeasurableSet W := by
        let k (a : F) : Fin 2 := if a.val ≠ D.DI then 1 else 0
        have he := factor n k (measurableSet_singleton 1)
        convert he using 1
        ext s
        by_cases h : (E n s).val = D.DI <;> simp [W,k,h]
      haveI : IsProbabilityMeasure (sampleMeasure D n) := by unfold sampleMeasure; infer_instance
      refine ⟨(factor n (fun a => risk ℓ D (g a n))).aemeasurable,?_⟩
      simp only [ENNReal.iInf_add]
      refine le_iInf fun h => le_iInf fun hh => ?_
      let r := risk ℓ D h + ENNReal.ofReal e
      have pt (s) : risk ℓ D (A n s) ≤ r + W.indicator (fun _ => (M:ℝ≥0∞)) s := by
        by_cases w : s ∈ W
        · exact (rn _).trans (by simp [w])
        have he : D.DI = (E n s).val := (not_ne_iff.mp w).symm
        obtain ⟨ho,hi⟩ := hgopt (E n s) n D hD he
        rw [Set.indicator_of_notMem w,add_zero]
        change b*_+c*_ ≤ b*_+c*_+ENNReal.ofReal e
        calc
          _ ≤ b*(riskIn ℓ D h + ENNReal.ofReal e)+c*(riskOut ℓ D h + ENNReal.ofReal e) :=
            add_le_add (mul_le_mul_right (hi.trans (add_le_add (iInf₂_le h hh) le_rfl)) b)
              (mul_le_mul_right (ho.trans (add_le_add (iInf₂_le h hh) le_rfl)) c)
          _ = _ := by rw [mul_add,mul_add,add_add_add_comm,← add_mul,bc,one_mul]
      calc
        _ ≤ _ := lintegral_mono pt
        _ = r + M * sampleMeasure D n W := by rw [lintegral_add_left measurable_const,lintegral_indicator mw,setLIntegral_const]; simp
        _ ≤ r + M * ENNReal.ofReal (C/n) := add_le_add le_rfl (mul_le_mul_right (fail D hD n hn) _)
        _ ≤ _ := by
          unfold r
          rw [add_assoc]
          apply add_le_add le_rfl
          have combine : ENNReal.ofReal (e + (M:ℝ)*(C/n)) = ENNReal.ofReal e + (M:ℝ≥0∞)*ENNReal.ofReal (C/n) := by
            rw [ENNReal.ofReal_add ep (by positivity)]
            apply congrArg (ENNReal.ofReal e + ·)
            exact (ENNReal.ofReal_mul (q := C/(n:ℝ)) (show (0:ℝ) ≤ (M:ℝ) from M.2)).trans (by rw [ENNReal.ofReal_coe_nnreal])
          rw [← combine]
          apply ENNReal.ofReal_le_ofReal
          have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
          dsimp [e,Z]
          field_simp
          have hprod : 0 ≤ (M:ℝ)*C*((n:ℝ)-1) := mul_nonneg (mul_nonneg M.2 cpos) (sub_nonneg.mpr hn')
          linarith only [hprod]
  refine ⟨⟨A,_,hc⟩,fun θ hθ => ⟨A,_,Z,hc,?_⟩⟩
  intro n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hpow : (n:ℝ)^(1-θ) ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn' (show 1-θ ≤ (1:ℝ) by linarith [hθ.1])
  have sqrtle : Real.sqrt ((n:ℝ)^(1-θ)) ≤ (n:ℝ)+1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,hpow.trans (by nlinarith)⟩
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) sqrtle) zp

end OODLearnable
