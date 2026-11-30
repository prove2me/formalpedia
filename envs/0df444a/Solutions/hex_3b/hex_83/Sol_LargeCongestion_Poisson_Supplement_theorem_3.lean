-- Prove2me | solution 1 for LargeCongestion.Poisson.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:14:43.101193+00:00
-- url     : https://prove2.me/submissions/f35df4ab-3da5-432b-b80f-bcd317783cbb

import Mathlib
import Definitions.hex_06.hex_1d.Def_LargeCongestion_Poisson_Supplement_PoissonCongestion

open LargeCongestion
open LargeCongestion.Poisson
open LargeCongestion.Poisson.Supplement

theorem solution {E T : Type*} [Fintype E] [DecidableEq E] [Fintype T] [DecidableEq T]
    (S : T → Finset (Finset E)) (hS : StrategiesNonempty S)
    (c : E → ℕ → ℝ) (hc : IsCostFamily c)
    (d : T → ℝ) (hd : ∀ t, 0 < d t) (nu dmax : ℝ) (h18 : Condition18 c d nu dmax)
    (q : ∀ t, CongestionAction S t → ℝ) (hq : IsTypeProfile q) :
    (poissonGame d (congestionCost S c)).IsEquilibrium q ↔
      IsWardrop S (cBreve c) d (inducedFlow S d q) (inducedLoad S d q) := by
        classical
        open MeasureTheory ProbabilityTheory in
          open scoped BigOperators NNReal ENNReal in
            set_option maxHeartbeats 800000 in
              have hpn : ∀ x k, 0 ≤ poissonPmf x k := by
                intro x k
                exact measureReal_nonneg
              have hpsum : ∀ x, 0 ≤ x → HasSum (poissonPmf x) 1 := by
                intro x hx
                change HasSum (fun k => poissonPmf x k) 1
                simpa only [poissonPmf_eq hx, Real.coe_toNNReal x hx] using
                  hasSum_one_poissonMeasure x.toNNReal
              have hprec : ∀ x, 0 ≤ x → ∀ k : ℕ,
                  ((k : ℝ) + 1) * poissonPmf x (k + 1) = x * poissonPmf x k := by
                intro x hx k
                rw [poissonPmf_eq hx, poissonPmf_eq hx, Nat.factorial_succ, Nat.cast_mul,
                  Nat.cast_add, Nat.cast_one, pow_succ]
                have hf : (k.factorial : ℝ) ≠ 0 := by positivity
                have hk : (k : ℝ) + 1 ≠ 0 := by positivity
                field_simp
                <;> ring
              have hpmean : ∀ x, 0 ≤ x → HasSum (fun k : ℕ => (k : ℝ) * poissonPmf x k) x := by
                intro x hx
                have hh := (hpsum x hx).mul_left x
                have hh' : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * poissonPmf x (k + 1)) x := by
                  simpa only [Nat.cast_add, Nat.cast_one, hprec x hx, mul_one] using hh
                simpa using (hasSum_nat_add_iff (f := fun k : ℕ => (k : ℝ) * poissonPmf x k) (g := x) 1).mp hh'
              let μ : Measure (T → ℕ) := Measure.pi (fun t => poissonMeasure (d t).toNNReal)
              have hμ : ∀ n, μ.real {n} = poissonPopulation d n := by
                intro n
                simp [μ, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod,
                  poissonPopulation, poissonPmf]
              have hpmeanInt : ∀ x : ℝ, 0 ≤ x → Integrable (fun k : ℕ => (k : ℝ)) (poissonMeasure x.toNNReal) := by
                intro x hx
                rw [integrable_poissonMeasure_iff]
                simpa only [Real.coe_toNNReal x hx, Real.norm_natCast, poissonPmf_eq hx, mul_comm] using
                  (hpmean x hx).summable
              have hmean : ∀ t, populationMean (poissonPopulation d) t = d t := by
                intro t
                have hi : Integrable (fun n : T → ℕ => (n t : ℝ)) μ :=
                  integrable_comp_eval (hpmeanInt (d t) (hd t).le)
                have he : (∫ n : T → ℕ, (n t : ℝ) ∂μ) = d t := by
                  rw [show μ = Measure.pi (fun t => poissonMeasure (d t).toNNReal) from rfl,
                    integral_comp_eval (by fun_prop), integral_poissonMeasure]
                  simp only [smul_eq_mul, Real.coe_toNNReal _ (hd t).le]
                  convert (hpmean (d t) (hd t).le).tsum_eq using 1
                  apply tsum_congr
                  intro k
                  rw [poissonPmf_eq (hd t).le]
                  ring
                rw [integral_countable hi] at he
                simpa only [populationMean, smul_eq_mul, hμ, mul_comm] using he
              have hpalm : ∀ t n, palm (poissonPopulation d) t n = poissonPopulation d n := by
                intro t n
                rw [palm, hmean]
                apply (div_eq_iff (hd t).ne').mpr
                have he : poissonPopulation d (Function.update n t (n t + 1)) =
                    poissonPmf (d t) (n t + 1) * ∏ j ∈ Finset.univ.erase t, poissonPmf (d j) (n j) := by
                  rw [poissonPopulation, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
                  simp only [Function.update_self]
                  congr 1
                  apply Finset.prod_congr rfl
                  intro j hj
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                rw [he, ← mul_assoc, hprec (d t) (hd t).le,
                  poissonPopulation, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
                ring
              let r : Sigma (CongestionAction S) → ℝ≥0 := fun p =>
                ⟨d p.1 * q p.1 p.2, mul_nonneg (hd p.1).le (hq.1 p.1 p.2)⟩
              have hr : ∀ p, (r p : ℝ) = d p.1 * q p.1 p.2 := fun _ => rfl
              let ν : Measure (Sigma (CongestionAction S) → ℕ) :=
                Measure.pi (fun p => poissonMeasure (r p))
              have hν : ∀ n, ν.real {n} = ∏ p, poissonPmf (r p) (n p) := by
                intro n
                simp [ν, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod,
                  poissonPmf, Real.toNNReal_coe]
              have hkernel : ∀ n, populationFlowPmf (poissonPopulation d) q n = ν.real {n} := by
                intro n
                rw [hν, populationFlowPmf, poissonPopulation, ← Finset.prod_mul_distrib,
                  Fintype.prod_sigma]
                apply Finset.prod_congr rfl
                intro t ht
                have he : (∑ a : CongestionAction S t, -(d t * q t a)) = -d t := by
                  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hq.2 t, mul_one]
                rw [poissonPmf_eq (hd t).le]
                simp_rw [poissonPmf_eq (r _).coe_nonneg, hr, mul_pow,
                  Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Real.exp_sum, he,
                  Finset.prod_pow_eq_pow_sum]
                have hf : ((typeCounts n t).factorial : ℝ) ≠ 0 := by positivity
                dsimp [typeCounts]
                field_simp
                <;> ring
              have hpkernel : ∀ t n, populationFlowPmf (palm (poissonPopulation d) t) q n = ν.real {n} := by
                intro t n
                have hp : palm (poissonPopulation d) t = poissonPopulation d := funext (hpalm t)
                rw [hp, hkernel]
              have hzero : poissonMeasure 0 = Measure.dirac (0 : ℕ) := by
                apply Measure.ext_of_singleton
                intro n
                rw [poissonMeasure_singleton]
                cases n <;> simp
              have hsumlaw : ∀ s : Finset (Sigma (CongestionAction S)),
                  HasLaw (fun n : Sigma (CongestionAction S) → ℕ => ∑ p ∈ s, n p)
                    (poissonMeasure (∑ p ∈ s, r p)) ν := by
                intro s
                have hind : iIndepFun (fun p (n : Sigma (CongestionAction S) → ℕ) => n p) ν :=
                  iIndepFun_pi (fun _ => measurable_id.aemeasurable)
                induction s using Finset.induction_on with
                | empty =>
                    refine ⟨?_, ?_⟩
                    · exact (measurable_const : Measurable (fun _ : Sigma (CongestionAction S) → ℕ => (0 : ℕ))).aemeasurable.congr (by simp)
                    · simp [ν, hzero, Measure.map_const]
                | @insert p s hp ih =>
                    have hih : HasLaw (∑ j ∈ s, fun n : Sigma (CongestionAction S) → ℕ => n j)
                        (poissonMeasure (∑ j ∈ s, r j)) ν := by
                      simpa only [Finset.sum_fn] using ih
                    have hh := (hind.indepFun_finsetSum_of_notMem (fun p => measurable_pi_apply p) hp).hasLaw_add_poissonMeasure
                      hih (measurePreserving_eval (fun p => poissonMeasure (r p)) p).hasLaw
                    change HasLaw (fun n => (∑ j ∈ s, fun n : Sigma (CongestionAction S) → ℕ => n j) n + n p) _ _ at hh
                    simpa only [Finset.sum_insert hp, Finset.sum_apply, add_comm] using hh
              have hload : ∀ e, ((∑ p ∈ Finset.univ.filter (fun p : Sigma (CongestionAction S) => e ∈ p.2.val), r p : ℝ≥0) : ℝ) =
                  inducedLoad S d q e := by
                intro e
                simp only [NNReal.coe_sum, Finset.sum_filter, inducedLoad, Fintype.sum_sigma]
                apply Finset.sum_congr rfl
                intro t ht
                rw [← Finset.sum_coe_sort (S t)]
                apply Finset.sum_congr rfl
                intro a ha
                by_cases he : e ∈ a.val <;> simp [he, hr, inducedFlow, a.property]
              have hloadlaw : ∀ e, HasLaw (fun n => countLoad S n e)
                  (poissonMeasure (∑ p ∈ Finset.univ.filter (fun p : Sigma (CongestionAction S) => e ∈ p.2.val), r p)) ν := by
                intro e
                simpa [countLoad, Finset.sum_filter] using
                  hsumlaw (Finset.univ.filter (fun p : Sigma (CongestionAction S) => e ∈ p.2.val))
              have hD : 0 < dmax := lt_of_le_of_lt
                (Finset.sum_nonneg (fun t _ => (hd t).le)) h18.1
              have hci : ∀ e x, 0 ≤ x → x < dmax →
                  Integrable (fun k : ℕ => c e (1 + k)) (poissonMeasure x.toNNReal) := by
                intro e x hx hxd
                let B : ℕ → ℝ := fun k => Real.exp dmax * (k.factorial : ℝ) / dmax ^ k
                have hBpos : ∀ k, 0 < B k := by intro k; dsimp [B]; positivity
                have hBone : ∀ k, 1 ≤ B k := by
                  intro k
                  have hh := Real.pow_div_factorial_le_exp dmax hD.le k
                  dsimp [B]
                  apply (le_div_iff₀ (pow_pos hD k)).mpr
                  have hk : (0 : ℝ) < k.factorial := by positivity
                  have hh' := (div_le_iff₀ hk).mp hh
                  nlinarith
                have hBmono : ∀ j k, j ≤ k → B j ≤ Real.exp dmax * B k := by
                  intro j k hj
                  have hf : (j.factorial : ℝ) * ((k-j).factorial : ℝ) ≤ k.factorial := by
                    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos k)
                      (Nat.factorial_mul_factorial_dvd_factorial hj)
                  have he := (div_le_iff₀ (show (0 : ℝ) < (k-j).factorial by positivity)).mp
                    (Real.pow_div_factorial_le_exp dmax hD.le (k-j))
                  have hp : dmax ^ k = dmax ^ j * dmax ^ (k-j) := by
                    rw [← pow_add, Nat.add_sub_of_le hj]
                  dsimp [B]
                  rw [mul_div_assoc]
                  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos dmax).le
                  apply (div_le_div_iff₀ (pow_pos hD j) (pow_pos hD k)).mpr
                  rw [hp]
                  have hf' := mul_le_mul_of_nonneg_left hf (Real.exp_pos dmax).le
                  have he' := mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ j.factorial by positivity)
                  have hh : (j.factorial : ℝ) * dmax ^ (k-j) ≤ Real.exp dmax * (k.factorial : ℝ) := by
                    nlinarith
                  have hh' := mul_le_mul_of_nonneg_left hh (pow_nonneg hD.le j)
                  nlinarith
                have hnu : 0 ≤ nu := (tsum_nonneg (fun k => mul_nonneg (abs_nonneg _) (hpn _ _))).trans (h18.2 e).2
                have hdiff : ∀ j, |deltaPow 2 (c e) (1+j)| ≤ nu * B j := by
                  intro j
                  have hh := ((h18.2 e).1.le_tsum j (fun k _ => mul_nonneg (abs_nonneg _) (hpn _ _))).trans (h18.2 e).2
                  have he : poissonPmf dmax j * B j = 1 := by
                    rw [poissonPmf_eq hD.le]
                    dsimp [B]
                    rw [Real.exp_neg]
                    have hj : (j.factorial : ℝ) ≠ 0 := by positivity
                    have hdp : dmax ^ j ≠ 0 := pow_ne_zero _ hD.ne'
                    field_simp
                  calc
                    _ = (|deltaPow 2 (c e) (1+j)| * poissonPmf dmax j) * B j := by rw [mul_assoc, he, mul_one]
                    _ ≤ nu * B j := mul_le_mul_of_nonneg_right hh (hBpos j).le
                let C : ℝ := |c e 1| + |delta (c e) 1| + nu * Real.exp dmax
                have hC : 0 ≤ C := by dsimp [C]; positivity
                have hbound : ∀ k, |c e (1+k)| ≤ C * ((k : ℝ)+1)^2 * B k := by
                  intro k
                  have hdelt : ∀ j, j ≤ k → |delta (c e) (1+j)| ≤
                      |delta (c e) 1| + (j : ℝ) * (nu * Real.exp dmax * B k) := by
                    intro j hj
                    have hs : delta (c e) (1+j) = delta (c e) 1 +
                        ∑ i ∈ Finset.range j, deltaPow 2 (c e) (1+i) := by
                      have hh := Finset.sum_range_sub (fun i => delta (c e) (1+i)) j
                      simp only [deltaPow, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
                        id_eq, delta] at hh ⊢
                      simp only [show 1+0=1 by omega] at hh
                      convert (eq_add_of_sub_eq' hh.symm) using 1 <;> congr 2 <;> omega
                    rw [hs]
                    calc
                      _ ≤ |delta (c e) 1| + ∑ i ∈ Finset.range j, |deltaPow 2 (c e) (1+i)| :=
                        (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
                      _ ≤ |delta (c e) 1| + (j : ℝ) * (nu * Real.exp dmax * B k) := by
                        gcongr
                        calc
                          _ ≤ ∑ i ∈ Finset.range j, nu * Real.exp dmax * B k := by
                            apply Finset.sum_le_sum
                            intro i hi
                            calc
                              _ ≤ nu * B i := hdiff i
                              _ ≤ nu * (Real.exp dmax * B k) :=
                                mul_le_mul_of_nonneg_left (hBmono i k (by have := Finset.mem_range.mp hi; omega)) hnu
                              _ = _ := by ring
                          _ = _ := by simp
                  have hs : c e (1+k) = c e 1 + ∑ j ∈ Finset.range k, delta (c e) (1+j) := by
                    have hh := Finset.sum_range_sub (fun j => c e (1+j)) k
                    simp only [delta, show 1+0=1 by omega]
                    convert (eq_add_of_sub_eq' hh.symm) using 1 <;> congr 2 <;> omega
                  have hb : |c e (1+k)| ≤ |c e 1| + (k : ℝ) *
                      (|delta (c e) 1| + (k : ℝ) * (nu * Real.exp dmax * B k)) := by
                    rw [hs]
                    calc
                      _ ≤ |c e 1| + ∑ j ∈ Finset.range k, |delta (c e) (1+j)| :=
                        (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
                      _ ≤ _ := by
                        gcongr
                        calc
                          _ ≤ ∑ j ∈ Finset.range k,
                              (|delta (c e) 1| + (k : ℝ) * (nu * Real.exp dmax * B k)) := by
                            apply Finset.sum_le_sum
                            intro j hj
                            exact (hdelt j (Finset.mem_range.mp hj).le).trans (by
                              gcongr
                              exact_mod_cast (Finset.mem_range.mp hj).le)
                          _ = _ := by simp; ring
                  apply hb.trans
                  have hb1 := hBone k
                  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
                  have hp1 : |c e 1| ≤ |c e 1| * B k := le_mul_of_one_le_right (abs_nonneg _) hb1
                  have hp2 : |delta (c e) 1| ≤ |delta (c e) 1| * B k := le_mul_of_one_le_right (abs_nonneg _) hb1
                  have hp3 : (k : ℝ) * |delta (c e) 1| ≤ (k : ℝ) * (|delta (c e) 1| * B k) :=
                    mul_le_mul_of_nonneg_left hp2 hk
                  calc
                    _ ≤ (|c e 1| + (k : ℝ) * |delta (c e) 1| +
                        (k : ℝ)^2 * (nu * Real.exp dmax)) * B k := by nlinarith
                    _ ≤ C * ((k : ℝ)+1)^2 * B k := by
                      apply mul_le_mul_of_nonneg_right _ (hBpos k).le
                      dsimp [C]
                      have ha := abs_nonneg (c e 1)
                      have hb := abs_nonneg (delta (c e) 1)
                      have hn := mul_nonneg hnu (Real.exp_pos dmax).le
                      have h1 : 1 ≤ ((k : ℝ)+1)^2 := by nlinarith
                      have h2 : (k : ℝ) ≤ ((k : ℝ)+1)^2 := by nlinarith
                      have h3 : (k : ℝ)^2 ≤ ((k : ℝ)+1)^2 := by nlinarith
                      have hh1 := mul_le_mul_of_nonneg_left h1 ha
                      have hh2 := mul_le_mul_of_nonneg_left h2 hb
                      have hh3 := mul_le_mul_of_nonneg_left h3 hn
                      nlinarith
                have hz : ‖x / dmax‖ < 1 := by
                  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hx hD.le)]
                  exact (div_lt_one hD).mpr hxd
                have hser : Summable (fun k : ℕ => ((k : ℝ)+1)^2 * (x/dmax)^k) := by
                  have h0 := summable_geometric_of_norm_lt_one hz
                  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hz
                  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hz
                  apply ((h2.add (h1.mul_left 2)).add h0).congr
                  intro k
                  simp only [pow_one]
                  ring
                rw [integrable_poissonMeasure_iff]
                apply (hser.mul_left (C * Real.exp (dmax-x))).of_norm_bounded
                intro k
                simp only [Real.coe_toNNReal x hx, Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg (by positivity : 0 ≤ Real.exp (-x) * x^k / (k.factorial : ℝ)),
                  abs_abs]
                calc
                  _ ≤ (Real.exp (-x) * x^k / (k.factorial : ℝ)) *
                      (C * ((k : ℝ)+1)^2 * B k) := by
                    gcongr
                    exact hbound k
                  _ = C * Real.exp (dmax-x) * (((k : ℝ)+1)^2 * (x/dmax)^k) := by
                    dsimp [B]
                    rw [Real.exp_sub, div_pow]
                    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
                    rw [Real.exp_neg]
                    field_simp
                    <;> ring
              have hfeas : IsFeasible S d (inducedFlow S d q) (inducedLoad S d q) := by
                refine ⟨?_, ?_, fun _ => rfl⟩
                · intro t
                  have hs : (∑ s ∈ S t, inducedFlow S d q t s) =
                      d t * ∑ a : CongestionAction S t, q t a := by
                    rw [Finset.mul_sum]
                    rw [← Finset.sum_coe_sort]
                    apply Finset.sum_congr rfl
                    intro a ha
                    simp [inducedFlow, a.property]
                  rw [hs, hq.2 t, mul_one]
                · intro t s hs
                  simpa [inducedFlow, hs] using mul_nonneg (hd t).le (hq.1 t ⟨s, hs⟩)
              have hlrange : ∀ e, 0 ≤ inducedLoad S d q e ∧ inducedLoad S d q e < dmax := by
                intro e
                constructor
                · rw [← hload]
                  positivity
                · apply lt_of_le_of_lt _ h18.1
                  dsimp [inducedLoad]
                  apply Finset.sum_le_sum
                  intro t ht
                  rw [hfeas.1 t]
                  apply Finset.sum_le_sum
                  intro s hs
                  split_ifs
                  · exact le_rfl
                  · exact hfeas.2.1 t s hs
              have hresInt : ∀ e, Integrable (fun n => c e (1 + countLoad S n e)) ν := by
                intro e
                have hh := hci e (inducedLoad S d q e) (hlrange e).1 (hlrange e).2
                rw [← hload e, Real.toNNReal_coe] at hh
                have hmp := (hloadlaw e).measurePreserving (by fun_prop)
                exact hmp.integrable_comp_of_integrable hh
              have hcost : ∀ t (a : CongestionAction S t),
                  Summable (fun n => populationFlowPmf (palm (poissonPopulation d) t) q n *
                    congestionCost S c n ⟨t, a⟩) ∧
                  populationCost (poissonGame d (congestionCost S c)) q ⟨t, a⟩ =
                    ∑ e ∈ a.val, cBreve c e (inducedLoad S d q e) := by
                intro t a
                have hi : Integrable (fun n => congestionCost S c n ⟨t, a⟩) ν := by
                  exact integrable_finsetSum _ (fun e _ => hresInt e)
                have hs : Summable (fun n => ν.real {n} * congestionCost S c n ⟨t, a⟩) := by
                  have hn : Summable (fun n => ν.real {n} * ‖congestionCost S c n ⟨t, a⟩‖) := by
                    rw [← Measure.sum_smul_dirac ν] at hi
                    exact (integrable_sum_dirac_iff
                      (f := fun n => congestionCost S c n ⟨t, a⟩)
                      (x := id) (c := fun n => ν {n}) (fun n => measure_ne_top ν {n})).mp hi
                  apply summable_norm_iff.mp
                  simpa only [norm_mul, Real.norm_of_nonneg (measureReal_nonneg : 0 ≤ ν.real {_})] using hn
                refine ⟨?_, ?_⟩
                · simpa only [hpkernel] using hs
                · change (∑' n, populationFlowPmf (palm (poissonPopulation d) t) q n *
                      congestionCost S c n ⟨t, a⟩) = _
                  simp_rw [hpkernel]
                  have hie := integral_countable hi
                  simp only [smul_eq_mul] at hie
                  rw [← hie]
                  change (∫ n, ∑ e ∈ a.val, c e (1 + countLoad S n e) ∂ν) = _
                  rw [integral_finsetSum _ (fun e _ => hresInt e)]
                  apply Finset.sum_congr rfl
                  intro e he
                  have hh := (hloadlaw e).integral_comp
                    (f := fun k : ℕ => c e (1+k)) (by fun_prop)
                  change (∫ n, c e (1+countLoad S n e) ∂ν) = _ at hh
                  rw [hh, integral_poissonMeasure]
                  dsimp [cBreve, poissonMean]
                  apply tsum_congr
                  intro k
                  rw [poissonPmf_eq (hlrange e).1, ← hload e]
                  ring
              constructor
              · intro heq
                refine ⟨hfeas, ?_⟩
                intro t s hs s' hs' hp
                have hpos : 0 < q t ⟨s, hs⟩ := by
                  have : 0 < d t * q t ⟨s, hs⟩ := by simpa [inducedFlow, hs] using hp
                  exact (mul_pos_iff_of_pos_left (hd t)).mp this
                simpa only [(hcost t ⟨s, hs⟩).2, (hcost t ⟨s', hs'⟩).2] using
                  heq.2.2 t ⟨s, hs⟩ ⟨s', hs'⟩ hpos
              · intro hw
                refine ⟨hq, fun t a => (hcost t a).1, ?_⟩
                intro t a b hp
                rw [(hcost t a).2, (hcost t b).2]
                apply hw.2 t a.val a.property b.val b.property
                simpa [inducedFlow, a.property] using mul_pos (hd t) hp
