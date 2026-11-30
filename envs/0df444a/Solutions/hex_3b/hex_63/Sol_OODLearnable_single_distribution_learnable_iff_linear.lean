-- Prove2me | solution 1 for OODLearnable.single_distribution_learnable_iff_linear
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:55:08.701399+00:00
-- url     : https://prove2.me/submissions/b2c47b5e-524c-4a62-bbef-b6750acde807

import Mathlib
import Definitions.hex_9e.hex_22.Def_OODLearnable_Basic

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace OODLearnable

theorem _root_.solution {dim : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin dim))} {K : ℕ}
    (ℓ : Fin (K + 1) → Fin (K + 1) → ℝ≥0) (hℓ : IsOODLoss ℓ)
    (H : Set (𝒳 → Fin (K + 1))) (hHne : H.Nonempty) (hHmeas : ∀ h ∈ H, Measurable h)
    (D : Domain 𝒳 K) :
    IsLearnable ℓ (singleSpace D) H ↔ LinearCondition ℓ (singleSpace D) H := by
  classical
  constructor
  · intro hL
    let 𝒟 := singleSpace D
    have h𝒟 : IsPriorUnknown 𝒟 := by
      rintro _ ⟨a,rfl⟩ b
      exact ⟨b,rfl⟩
    classical
    have prior : (IsPriorUnknown (priorClosure 𝒟) ∧ 𝒟 ⊆ priorClosure 𝒟) ∧
      (IsPriorUnknown 𝒟 → (IsLearnable ℓ 𝒟 H ↔ IsStronglyLearnable ℓ 𝒟 H)) ∧
      (IsStronglyLearnable ℓ 𝒟 H ↔ IsLearnable ℓ (priorClosure 𝒟) H) := by
      classical
      have sub : 𝒟 ⊆ priorClosure 𝒟 := fun D hD => ⟨D, hD, D.piOut, rfl⟩
      have forward : IsStronglyLearnable ℓ 𝒟 H → IsLearnable ℓ (priorClosure 𝒟) H := by
        rintro ⟨A, ε, hA, hm, ht, h⟩
        refine ⟨A, ε, hA, hm, ht, ?_⟩
        rintro _ ⟨D,hD,a,rfl⟩ n hn
        exact h D hD a ⟨a.2.1,a.2.2.le⟩ n hn
      have back : IsLearnable ℓ (priorClosure 𝒟) H → IsStronglyLearnable ℓ 𝒟 H := by
        rintro ⟨A, ε, hA, hm, ht, h⟩
        refine ⟨A, ε, hA, hm, ht, ?_⟩
        intro D hD a ha n hn
        have interior (b : ℝ) (hb : b ∈ Set.Ico (0:ℝ) 1) :=
          h (withPrior D ⟨b,hb⟩) ⟨D,hD,⟨b,hb⟩,rfl⟩ n hn
        by_cases hlt : a < 1
        · exact interior a ⟨ha.1,hlt⟩
        have he : a = 1 := le_antisymm ha.2 (le_of_not_gt hlt)
        subst a
        obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0:ℝ) < 1)
        let M : ℝ≥0 := ∑ i, ∑ j, ℓ i j
        have bound (i j) : ℓ i j ≤ M := by
          exact (Finset.single_le_sum (f := ℓ i) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (f := fun k => ∑ l, ℓ k l) (fun _ _ => zero_le) (Finset.mem_univ i))
        have cont (g : 𝒳 → Fin (K+1)) : Continuous (fun t => alphaRisk ℓ D t g) := by
          have hi : riskIn ℓ D g ≤ M := by
            unfold riskIn
            exact (lintegral_mono (μ := (D.DI : Measure (𝒳 × Fin K))) (fun (p : 𝒳 × Fin K) => ENNReal.coe_le_coe.mpr (bound (g p.1) p.2.castSucc))).trans (by simp)
          have ho : riskOut ℓ D g ≤ M := by
            unfold riskOut
            exact (lintegral_mono (fun x => ENNReal.coe_le_coe.mpr (bound (g x) (Fin.last K)))).trans (by simp)
          exact ((ENNReal.continuous_mul_const (lt_of_le_of_lt hi ENNReal.coe_lt_top).ne).comp
            (ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id))).add
            ((ENNReal.continuous_mul_const (lt_of_le_of_lt ho ENNReal.coe_lt_top).ne).comp ENNReal.continuous_ofReal)
        let F := fun k (s : Fin n → 𝒳 × Fin K) => alphaRisk ℓ D (u k) (A n s)
        have meas (k) : AEMeasurable (F k) (sampleMeasure D n) := (interior _ ⟨(hu k).1.le,(hu k).2⟩).1
        have lim (s) : Tendsto (fun k => F k s) atTop (𝓝 (alphaRisk ℓ D 1 (A n s))) :=
          ((cont _).tendsto 1).comp hlim
        refine ⟨aemeasurable_of_tendsto_metrizable_ae' meas (ae_of_all _ lim), ?_⟩
        simp only [ENNReal.iInf_add]
        refine le_iInf fun g => le_iInf fun hg => ?_
        calc
          _ = ∫⁻ s, liminf (fun k => F k s) atTop ∂sampleMeasure D n := lintegral_congr fun s => (lim s).liminf_eq.symm
          _ ≤ _ := lintegral_liminf_le' meas
          _ ≤ liminf (fun k => alphaRisk ℓ D (u k) g + ENNReal.ofReal (ε n)) atTop := by
            refine liminf_le_liminf ?_
            exact Eventually.of_forall fun k => (interior _ ⟨(hu k).1.le,(hu k).2⟩).2.trans
              (add_le_add (iInf₂_le g hg) le_rfl)
          _ = _ := ((((cont g).tendsto 1).comp hlim).add tendsto_const_nhds).liminf_eq
      refine ⟨⟨?_, sub⟩, ?_, ⟨forward, back⟩⟩
      · rintro _ ⟨D,hD,a,rfl⟩ b
        exact ⟨D,hD,b,rfl⟩
      · intro h
        have eq : priorClosure 𝒟 = 𝒟 := Set.Subset.antisymm (by
          rintro _ ⟨D,hD,a,rfl⟩
          exact h D hD a) sub
        rw [eq] at forward back
        exact ⟨back,forward⟩
    obtain ⟨A, ε, hA, -, ht, hs⟩ := prior.2.1 h𝒟 |>.mp hL
    intro D hD a ha
    let b := ENNReal.ofReal (1-a)
    let c := ENNReal.ofReal a
    let I := ⨅ h ∈ H, riskIn ℓ D h
    let O := ⨅ h ∈ H, riskOut ℓ D h
    let V := ⨅ h ∈ H, alphaRisk ℓ D a h
    change V = b*I+c*O
    apply le_antisymm
    · have step (n : ℕ) (hn : 1 ≤ n) : V ≤ b*(I+ENNReal.ofReal (ε n))+c*(O+ENNReal.ofReal (ε n)) := by
        have hi := hs D hD 0 (by constructor <;> norm_num) n hn
        have ho := hs D hD 1 (by constructor <;> norm_num) n hn
        simp [alphaRisk] at hi ho
        haveI : IsProbabilityMeasure (sampleMeasure D n) := by unfold sampleMeasure; infer_instance
        calc
          V = ∫⁻ _, V ∂sampleMeasure D n := by simp
          _ ≤ ∫⁻ s, alphaRisk ℓ D a (A n s) ∂sampleMeasure D n := lintegral_mono fun s => iInf₂_le _ (hA _ hn s)
          _ = _ := by
            unfold alphaRisk
            rw [lintegral_add_left' (hi.1.const_mul _) _, lintegral_const_mul'' _ hi.1, lintegral_const_mul'' _ ho.1]
          _ ≤ _ := add_le_add (mul_le_mul_right hi.2 b) (mul_le_mul_right ho.2 c)
      have he : Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) := by simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp ht
      have tI : Tendsto (fun n => I + ENNReal.ofReal (ε n)) atTop (𝓝 I) := by simpa using (tendsto_const_nhds (x := I)).add he
      have tO : Tendsto (fun n => O + ENNReal.ofReal (ε n)) atTop (𝓝 O) := by simpa using (tendsto_const_nhds (x := O)).add he
      apply le_of_tendsto_of_tendsto tendsto_const_nhds (((ENNReal.continuous_const_mul (a := b) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp tI).add ((ENNReal.continuous_const_mul (a := c) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp tO))
      exact (eventually_ge_atTop 1).mono step
    · exact le_iInf fun g => le_iInf fun hg => add_le_add
        (mul_le_mul_right (iInf₂_le g hg) b) (mul_le_mul_right (iInf₂_le g hg) c)
  · intro hc
    have hd : D ∈ singleSpace D := ⟨D.piOut,rfl⟩
    let I := ⨅ h ∈ H, riskIn ℓ D h
    let O := ⨅ h ∈ H, riskOut ℓ D h
    let M : ℝ≥0 := ∑ i, ∑ j, ℓ i j
    have bound (i j) : ℓ i j ≤ M := by
      exact (Finset.single_le_sum (f := ℓ i) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun k => ∑ l, ℓ k l) (fun _ _ => zero_le) (Finset.mem_univ i))
    have fi (g) : riskIn ℓ D g ≠ ⊤ := by
      apply ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := M))
      unfold riskIn
      exact (lintegral_mono (μ := (D.DI : Measure (𝒳 × Fin K))) (fun (p : 𝒳 × Fin K) => ENNReal.coe_le_coe.mpr (bound (g p.1) p.2.castSucc))).trans (by simp)
    have fo (g) : riskOut ℓ D g ≠ ⊤ := by
      apply ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := M))
      unfold riskOut
      exact (lintegral_mono (fun x => ENNReal.coe_le_coe.mpr (bound (g x) (Fin.last K)))).trans (by simp)
    obtain ⟨g,hg⟩ := hHne
    have fI : I ≠ ⊤ := ne_top_of_le_ne_top (fi g) (iInf₂_le g hg)
    have fO : O ≠ ⊤ := ne_top_of_le_ne_top (fo g) (iInf₂_le g hg)
    let e (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
    have ep (n) : 0 < e n := by dsimp [e]; positivity
    have get (n : ℕ) : ∃ h ∈ H, (riskIn ℓ D h).toReal ≤ I.toReal + 2*e n ∧
        (riskOut ℓ D h).toReal ≤ O.toReal + 2*e n := by
      have eq := hc D hd (1/2) (by constructor <;> norm_num)
      let V := ⨅ h ∈ H, alphaRisk ℓ D (1/2) h
      have vf : V ≠ ⊤ := by change (⨅ h ∈ H, _) ≠ ⊤; rw [eq]; finiteness
      have ex := ENNReal.lt_add_right vf (ENNReal.ofReal_pos.mpr (ep n)).ne'
      change (⨅ h ∈ H, alphaRisk ℓ D (1/2) h) < _ at ex
      obtain ⟨h,hlt⟩ := iInf_lt_iff.mp ex
      obtain ⟨hh,hlt⟩ := iInf_lt_iff.mp hlt
      change alphaRisk ℓ D (1/2) h < (⨅ h ∈ H, alphaRisk ℓ D (1/2) h) + _ at hlt
      rw [eq] at hlt
      change alphaRisk ℓ D (1/2) h < _ * I + _ * O + _ at hlt
      unfold alphaRisk at hlt
      have fhi := fi h
      have fho := fo h
      have ht := ENNReal.toReal_strict_mono (by finiteness) hlt
      simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, fi, fo, fI, fO, ENNReal.toReal_ofReal, (ep n).le] at ht
      have hi := ENNReal.toReal_mono (fi h) (show I ≤ riskIn ℓ D h from iInf₂_le h hh)
      have ho := ENNReal.toReal_mono (fo h) (show O ≤ riskOut ℓ D h from iInf₂_le h hh)
      refine ⟨h,hh,?_,?_⟩ <;> norm_num at ht <;> linarith
    choose h hh hi ho using get
    refine ⟨fun n _ => h n, fun n => 2*e n, fun n _ _ => hh n, ?_, ?_, ?_⟩
    · intro i j hij
      dsimp [e]
      gcongr
    · have ht : Tendsto e atTop (𝓝 0) := by
        simpa [e,Function.comp_def] using (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1:ℝ)))))
      simpa using (tendsto_const_nhds (x := (2:ℝ))).mul ht
    · rintro _ ⟨a,rfl⟩ n hn
      have eq := hc D hd a a.property
      haveI : IsProbabilityMeasure (sampleMeasure (withPrior D a) n) := by unfold sampleMeasure; infer_instance
      refine ⟨aemeasurable_const, ?_⟩
      rw [lintegral_const,measure_univ,mul_one]
      change alphaRisk ℓ D a (h n) ≤ (⨅ h ∈ H, alphaRisk ℓ D a h) + _
      rw [eq]
      change _ ≤ _ * I + _ * O + _
      unfold alphaRisk
      have fhi := fi (h n)
      have fho := fo (h n)
      apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      have ha := a.2
      simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, fi,fo,fI,fO,ENNReal.toReal_ofReal, ha.1, sub_nonneg.mpr ha.2.le, (mul_pos (by norm_num : (0:ℝ)<2) (ep n)).le]
      rw [ENNReal.toReal_ofReal ha.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2.le)]
      nlinarith [mul_le_mul_of_nonneg_left (hi n) (sub_nonneg.mpr ha.2.le),mul_le_mul_of_nonneg_left (ho n) ha.1]

end OODLearnable
