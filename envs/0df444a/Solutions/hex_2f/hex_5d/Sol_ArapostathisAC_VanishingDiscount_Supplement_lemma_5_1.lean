-- Prove2me | solution 1 for ArapostathisAC.VanishingDiscount.Supplement.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:14:09.746968+00:00
-- url     : https://prove2.me/submissions/49d94102-f353-416f-af18-f1680555024d

import Mathlib
import Definitions.hex_c4.hex_f6.Def_ArapostathisAC_VanishingDiscount_CMP
import Definitions.hex_d2.hex_fd.Def_ArapostathisAC_VanishingDiscount_StationaryChain
import Definitions.hex_42.hex_4e.Def_ArapostathisAC_VanishingDiscount_Supplement_Occupation

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open ArapostathisAC.VanishingDiscount

open ArapostathisAC
open ArapostathisAC.VanishingDiscount
open ArapostathisAC.VanishingDiscount.Supplement

/-- Lemma 5.1 (p. 310), under the standing assumptions of §5.3. Let `π ∈ Π` and let `μ` be an
initial law. Outside a `𝒫^π_μ`-null set: for every limit point `ν` in `𝒫(S̄ × A)` of the empirical
measures `ν_t` (5.17) with `δ_ν = ν(S × A) > 0`, the normalized restriction `ν'` of `ν` to `S × A`
in (5.18) equals `η̂(f)` for some `f ∈ Π_SSR`; that is, `ν(B) = δ_ν η̂(f)(B)` for every Borel
`B ⊆ S × A`. -/
theorem solution {A : Type*} [MetricSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (M : CMP A) (hstd : StandingConvex M) (π : Policy M) (μ : Measure ℕ)
    [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂(pathLawC M π μ), ∀ ν : ProbabilityMeasure (ℕ∞ × A),
      MapClusterPt ν atTop (empiricalP ω) →
      0 < (ν : Measure (ℕ∞ × A)) (Set.range embedS) →
      ∃ φ : RandRule M, IsStableR M φ ∧ ∃ η, IsInvariantProb M φ η ∧
        ∀ B : Set (ℕ × A), MeasurableSet B →
          (ν : Measure (ℕ∞ × A)) (embedS '' B) =
            (ν : Measure (ℕ∞ × A)) (Set.range embedS) * occ φ η B := by
              classical
              letI : Nonempty A := ⟨(M.U_nonempty 0).choose⟩
              have cond_bound : ∀ (Q : Measure (ℕ → ℕ × A)) [IsProbabilityMeasure Q]
                  (m : MeasurableSpace (ℕ → ℕ × A)) (hm : m ≤ (MeasurableSpace.pi))
                  (X : (ℕ → ℕ × A) → ℝ), @Measurable _ _ MeasurableSpace.pi _ X →
                  (∀ᵐ ω ∂Q, X ω ∈ Set.Icc (-1) 1) →
                  Q[X | m] =ᵐ[Q] 0 → HasCondSubgaussianMGF m hm X 1 Q := by
                intro Q hQ m hm X hX hb hc
                letI : MeasurableSpace (ℕ → ℕ × A) := MeasurableSpace.pi
                have hi : Integrable X Q := Integrable.of_mem_Icc (-1) 1 hX.aemeasurable hb
                have hzero : ∀ᵐ ω ∂Q.trim hm, ∫ x, X x ∂condExpKernel Q m ω = 0 := by
                  have heq := condExp_ae_eq_trim_integral_condExpKernel hm hi
                  have hz : Q[X | m] =ᵐ[Q.trim hm] 0 := by
                    exact (StronglyMeasurable.ae_eq_trim_iff hm stronglyMeasurable_condExp
                      stronglyMeasurable_const).2 hc
                  exact heq.symm.trans hz
                have hbb : ∀ᵐ ω ∂Q.trim hm, ∀ᵐ x ∂condExpKernel Q m ω,
                    X x ∈ Set.Icc (-1) 1 := by
                  apply Measure.ae_ae_of_ae_comp
                  simpa only [condExpKernel_comp_trim hm] using hb
                constructor
                · intro t
                  rw [condExpKernel_comp_trim hm]
                  exact integrable_exp_mul_of_mem_Icc hX.aemeasurable hb
                · filter_upwards [hzero, hbb] with ω hz hbw
                  have hg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
                    hX.aemeasurable hbw hz
                  convert hg.mgf_le using 1 <;> norm_num
              have gaussian_lln : ∀ (Q : Measure (ℕ → ℕ × A)) [IsProbabilityMeasure Q]
                  (Z : ℕ → (ℕ → ℕ × A) → ℝ),
                  (∀ n, HasSubgaussianMGF (Z n) (n + 1) Q) →
                  ∀ᵐ ω ∂Q, Tendsto (fun n => Z n ω / (n + 1 : ℝ)) atTop (𝓝 0) := by
                intro Q hQ Z hZ
                have upper : ∀ (W : ℕ → (ℕ → ℕ × A) → ℝ),
                    (∀ n, HasSubgaussianMGF (W n) (n + 1) Q) →
                    ∀ᵐ ω ∂Q, ∀ k : ℕ, ∀ᶠ n in atTop,
                      W n ω / (n + 1 : ℝ) < 1 / (k + 1 : ℝ) := by
                  intro W hW
                  apply ae_all_iff.mpr
                  intro k
                  let ε : ℝ := 1 / (k + 1 : ℝ)
                  have hε : 0 < ε := by dsimp [ε]; positivity
                  have hs : Summable (fun n : ℕ => Real.exp ((n : ℝ) * (-(ε ^ 2) / 2))) :=
                    Real.summable_exp_nat_mul_iff.mpr (by
                      have := sq_pos_of_pos hε
                      linarith)
                  have hs' : Summable (fun n : ℕ => Real.exp (((n : ℝ) + 1) * (-(ε ^ 2) / 2))) := by
                    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs
                  have hbound (n : ℕ) :
                      Q {ω | ε * (n + 1 : ℝ) ≤ W n ω} ≤
                        ENNReal.ofReal (Real.exp (((n : ℝ) + 1) * (-(ε ^ 2) / 2))) := by
                    have h := (hW n).measure_ge_le (ε := ε * (n + 1 : ℝ)) (by positivity)
                    have he : -(ε * (n + 1 : ℝ)) ^ 2 / (2 * ((n + 1 : NNReal) : ℝ)) =
                        ((n : ℝ) + 1) * (-(ε ^ 2) / 2) := by
                      push_cast
                      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
                      field_simp
                      <;> ring
                    rw [he] at h
                    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
                      ENNReal.ofReal_le_ofReal h
                  have hevent := ae_eventually_notMem
                    (s := fun n => {ω | ε * (n + 1 : ℝ) ≤ W n ω})
                    (ne_of_lt ((ENNReal.tsum_le_tsum hbound).trans_lt hs'.tsum_ofReal_lt_top))
                  filter_upwards [hevent] with ω hω
                  filter_upwards [hω] with n hn
                  exact (div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr (lt_of_not_ge hn)
                have hu := upper Z hZ
                have hl := upper (fun n => -Z n) (fun n => (hZ n).neg)
                filter_upwards [hu, hl] with ω hu hl
                apply Metric.tendsto_atTop.mpr
                intro ε hε
                obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
                have hboth := (hu k).and (hl k)
                obtain ⟨N, hN⟩ := eventually_atTop.mp hboth
                refine ⟨N, fun n hn => ?_⟩
                rcases hN n hn with ⟨hup, hlo⟩
                rw [Real.dist_eq, sub_zero, abs_lt]
                constructor
                · have hlo' : -(Z n ω / (n + 1 : ℝ)) < 1 / (k + 1 : ℝ) := by
                    simpa only [Pi.neg_apply, neg_div] using hlo
                  linarith
                · exact hup.trans hk
              have init_prob (ρ : Policy M) (i : ℕ) : IsProbabilityMeasure (initMeasure ρ i) := by
                dsimp [initMeasure]
                exact Measure.isProbabilityMeasure_map (measurable_const.prodMk measurable_id).aemeasurable
              have path_prob (ρ : Policy M) (i : ℕ) : IsProbabilityMeasure (pathMeasure M ρ i) := by
                letI := init_prob ρ i
                unfold pathMeasure
                infer_instance
              have pmeas (j : ℕ) : Measurable (fun p : ℕ × A => prob M p.1 p.2 j) :=
                (M.P.measurable_coe (measurableSet_singleton j)).ennreal_toReal
              have pbounds (i : ℕ) (a : A) (j : ℕ) : prob M i a j ∈ Set.Icc 0 1 := by
                exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal (by simp) (by simpa using (measure_mono (μ := M.P (i, a)) (Set.subset_univ ({j} : Set ℕ))))⟩
              set_option backward.isDefEq.respectTransparency false in
              have step_apply (ρ : Policy M) (n : ℕ) (h : Π _ : Finset.Iic n, ℕ × A) (j : ℕ) :
                  stepKernel M ρ n h ({j} ×ˢ Set.univ) = M.P (lastPair n h) {j} := by
                unfold stepKernel
                letI : IsMarkovKernel (M.P.comap (lastPair (A := A) n) (measurable_pi_apply _)) :=
                  Kernel.IsMarkovKernel.comap _ _
                letI : IsMarkovKernel ((ρ.rule (n + 1)).comap
                    (fun p : (Π _ : Finset.Iic n, ℕ × A) × ℕ => (histFin n p.1, p.2))
                    (((measurable_histFin n).comp measurable_fst).prodMk measurable_snd)) :=
                  Kernel.IsMarkovKernel.comap _ _
                rw [Kernel.compProd_apply_prod (measurableSet_singleton j) MeasurableSet.univ]
                simp only [measure_univ, lintegral_const, Measure.restrict_apply_univ, mul_one, one_mul]
                rfl
              have eval_meas (n k : ℕ) (hk : k ≤ n) :
                  Measurable[Filtration.piLE (X := fun _ : ℕ => ℕ × A) n]
                    (fun ω : ℕ → ℕ × A => ω k) := by
                rw [Filtration.piLE_eq_comap_frestrictLe]
                have he : Measurable (fun h : Finset.Iic n → ℕ × A =>
                    h ⟨k, Finset.mem_Iic.mpr hk⟩) := measurable_pi_apply _
                exact he.comp (Measurable.of_comap_le le_rfl)
              set_option backward.isDefEq.respectTransparency false in
              have cond_step (ρ : Policy M) (i n j : ℕ) :
                  (pathMeasure M ρ i)[fun ω => (if (ω (n + 1)).1 = j then 1 else 0 : ℝ) |
                    Filtration.piLE (X := fun _ : ℕ => ℕ × A) n] =ᵐ[pathMeasure M ρ i]
                  (fun ω => prob M (ω n).1 (ω n).2 j) := by
                letI := init_prob ρ i
                letI := path_prob ρ i
                have hm : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => ℕ × A) n) := by fun_prop
                have hd := Kernel.condDistrib_trajMeasure (X := fun _ : ℕ => ℕ × A) (μ₀ := initMeasure ρ i) (κ := stepKernel M ρ) (a := n)
                have hd' := ae_of_ae_map hm.aemeasurable hd
                have hc := condDistrib_ae_eq_condExp (μ := pathMeasure M ρ i) hm
                  (measurable_pi_apply (n + 1)) ((measurableSet_singleton j).prod MeasurableSet.univ)
                rw [← Filtration.piLE_eq_comap_frestrictLe (X := fun _ : ℕ => ℕ × A) n] at hc
                have hf : ((fun f : ℕ → ℕ × A => f (n + 1)) ⁻¹' ({j} ×ˢ Set.univ)).indicator
                    (fun _ => (1 : ℝ)) = (fun ω => if (ω (n + 1)).1 = j then 1 else 0) := by
                  funext ω
                  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_prod,
                    Set.mem_singleton_iff, Set.mem_univ, and_true]
                rw [hf] at hc
                filter_upwards [hc, hd'] with ω hc hd
                rw [← hc]
                unfold pathMeasure
                rw [hd]
                change (stepKernel M ρ n (Preorder.frestrictLe n ω) ({j} ×ˢ Set.univ)).toReal = _
                rw [step_apply]
                rfl
              let g : ℕ → ℕ × A → ℝ := fun j p => if p.1 = j then 1 else 0
              have gmeas (j : ℕ) : Measurable (g j) := by
                exact Measurable.ite ((measurableSet_singleton j).preimage measurable_fst)
                  measurable_const measurable_const
              have gbounds (j : ℕ) (p : ℕ × A) : g j p ∈ Set.Icc 0 1 := by
                dsimp [g]
                split_ifs <;> norm_num
              let D : ℕ → ℕ → (ℕ → ℕ × A) → ℝ := fun j n ω =>
                g j (ω (n + 1)) - prob M (ω n).1 (ω n).2 j
              have dmeas (j n : ℕ) : Measurable (D j n) :=
                ((gmeas j).comp (measurable_pi_apply (n + 1))).sub
                  ((pmeas j).comp (measurable_pi_apply n))
              have dbounds (j n : ℕ) (ω : ℕ → ℕ × A) : D j n ω ∈ Set.Icc (-1) 1 := by
                have hg := gbounds j (ω (n + 1))
                have hp := pbounds (ω n).1 (ω n).2 j
                dsimp only [D]
                constructor <;> linarith [hg.1, hg.2, hp.1, hp.2]
              have dcond (ρ : Policy M) (i j n : ℕ) :
                  (pathMeasure M ρ i)[D j n | Filtration.piLE (X := fun _ : ℕ => ℕ × A) n]
                    =ᵐ[pathMeasure M ρ i] 0 := by
                letI := path_prob ρ i
                have hi₁ : Integrable (fun ω : ℕ → ℕ × A => g j (ω (n + 1))) (pathMeasure M ρ i) :=
                  Integrable.of_mem_Icc 0 1 ((gmeas j).comp (measurable_pi_apply _)).aemeasurable
                    (ae_of_all _ fun ω => gbounds j _)
                have hi₂ : Integrable (fun ω : ℕ → ℕ × A => prob M (ω n).1 (ω n).2 j)
                    (pathMeasure M ρ i) :=
                  Integrable.of_mem_Icc 0 1 ((pmeas j).comp (measurable_pi_apply _)).aemeasurable
                    (ae_of_all _ fun ω => pbounds _ _ _)
                have hm : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ => ℕ × A) n]
                    (fun ω : ℕ → ℕ × A => prob M (ω n).1 (ω n).2 j) :=
                  ((pmeas j).comp (eval_meas n n le_rfl)).stronglyMeasurable
                have hc := condExp_sub hi₁ hi₂ (Filtration.piLE (X := fun _ : ℕ => ℕ × A) n)
                have he := condExp_of_stronglyMeasurable (Filtration.piLE.le n) hm hi₂
                have hf := cond_step ρ i n j
                filter_upwards [hc, hf] with ω hc hf
                change ((pathMeasure M ρ i)[D j n | Filtration.piLE n]) ω = 0
                change ((pathMeasure M ρ i)[D j n | Filtration.piLE n]) ω = _ at hc
                rw [hc, he]
                change ((pathMeasure M ρ i)[fun ω => g j (ω (n + 1)) | Filtration.piLE n]) ω - _ = 0
                change ((pathMeasure M ρ i)[fun ω => g j (ω (n + 1)) | Filtration.piLE n]) ω = _ at hf
                rw [hf]
                simp
              have drift_ae (ρ : Policy M) (i j : ℕ) :
                  ∀ᵐ ω ∂pathMeasure M ρ i,
                    Tendsto (fun n => (∑ t ∈ Finset.range (n + 1), D j t ω) / (n + 1 : ℝ))
                      atTop (𝓝 0) := by
                letI := path_prob ρ i
                let F : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → ℕ × A)) :=
                  { seq := fun n => Filtration.piLE (n + 1)
                    mono' := fun _ _ h => Filtration.piLE.mono (Nat.add_le_add_right h 1)
                    le' := fun n => Filtration.piLE.le (n + 1) }
                have had : StronglyAdapted F (D j) := by
                  intro n
                  exact (((gmeas j).comp (eval_meas (n + 1) (n + 1) le_rfl)).sub
                    ((pmeas j).comp (eval_meas (n + 1) n (Nat.le_succ _)))).stronglyMeasurable
                have h0 : HasSubgaussianMGF (D j 0) 1 (pathMeasure M ρ i) := by
                  have hi : Integrable (D j 0) (pathMeasure M ρ i) :=
                    Integrable.of_mem_Icc (-1) 1 (dmeas _ _).aemeasurable
                      (ae_of_all _ fun ω => dbounds _ _ _)
                  have hc := dcond ρ i j 0
                  have hz : ∫ ω, D j 0 ω ∂pathMeasure M ρ i = 0 := by
                    rw [← integral_condExp (Filtration.piLE.le 0), integral_congr_ae hc]
                    simp
                  have hg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
                    (dmeas j 0).aemeasurable (ae_of_all _ fun ω => dbounds j 0 ω) hz
                  convert hg using 1 <;> norm_num
                apply gaussian_lln
                intro n
                have h := HasSubgaussianMGF.sum_of_hasCondSubgaussianMGF (cY := fun _ => 1)
                  had h0 (n + 1) (fun k hk =>
                    cond_bound _ (F k) (F.le k) (D j (k + 1)) (dmeas _ _)
                      (ae_of_all _ fun ω => dbounds _ _ _) (dcond ρ i j (k + 1)))
                simpa using h
              have drift_all : ∀ᵐ ω ∂pathLawC M π μ, ∀ j,
                  Tendsto (fun n => (∑ t ∈ Finset.range (n + 1), D j t ω) / (n + 1 : ℝ))
                    atTop (𝓝 0) := by
                unfold pathLawC
                apply Measure.ae_sum_iff.mpr
                intro i
                exact Measure.ae_smul_measure (ae_all_iff.mpr (fun j => drift_ae π i j)) _
              let C : ℕ → Set (ℕ∞ × A) := fun i => Prod.fst ⁻¹' {(i : ℕ∞)}
              have cclopen (i : ℕ) : IsClopen (C i) := by
                exact (show IsClopen ({(i : ℕ∞)} : Set ℕ∞) from
                  ⟨isClosed_singleton, ENat.isOpen_singleton (ENat.natCast_ne_top i)⟩).preimage continuous_fst
              let T : ℕ → C(A, ℝ) → C(ℕ∞ × A, ℝ) := fun i f =>
                ⟨(C i).indicator (fun p => f p.2),
                  (cclopen i).continuous_indicator (f.continuous.comp continuous_snd)⟩
              let Ptest : ℕ → ℕ → C(ℕ∞ × A, ℝ) := fun i j => T i
                ⟨(fun a => prob M i a j), continuousOn_univ.mp (by simpa only [hstd.1 i, prob] using M.P_cont i j)⟩
              let Gtest : ℕ → C(ℕ∞ × A, ℝ) := fun j => T j (ContinuousMap.const A 1)
              have t_on (i : ℕ) (f : C(A, ℝ)) (p : ℕ × A) :
                  T i f (embedS p) = if p.1 = i then f p.2 else 0 := by
                simp only [T, C, ContinuousMap.coe_mk, Set.indicator_apply, Set.mem_preimage,
                  Set.mem_singleton_iff, embedS, ENat.coe_inj]
              have g_on (j : ℕ) (p : ℕ × A) : Gtest j (embedS p) = g j p := by
                simp only [Gtest, t_on, ContinuousMap.const_apply, g]
              have empirical_int (f : C(ℕ∞ × A, ℝ)) (ω : ℕ → ℕ × A) (n : ℕ) :
                  ∫ p, f p ∂empirical ω n =
                    (∑ t ∈ Finset.range (n + 1), f (embedS (ω t))) / (n + 1 : ℝ) := by
                rw [empirical, integral_smul_measure, integral_finset_sum_measure]
                · simp [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_add,
                    embedS, div_eq_mul_inv, mul_comm]
                · intro t ht
                  exact (BoundedContinuousFunction.mkOfCompact f).integrable _
              have empirical_ineq (ω : ℕ → ℕ × A) (N j n : ℕ) :
                  (∑ i ∈ Finset.range N, ∫ p, Ptest i j p ∂empirical ω n) ≤
                    (∫ p, Gtest j p ∂empirical ω n) + 1 / (n + 1 : ℝ) -
                      (∑ t ∈ Finset.range (n + 1), D j t ω) / (n + 1 : ℝ) := by
                have hpoint (t : ℕ) :
                    (∑ i ∈ Finset.range N, Ptest i j (embedS (ω t))) ≤
                      prob M (ω t).1 (ω t).2 j := by
                  simp only [Ptest, t_on, ContinuousMap.coe_mk]
                  simp only [eq_comm (a := (ω t).1), Finset.sum_ite_eq']
                  split_ifs
                  · exact le_rfl
                  · exact (pbounds _ _ _).1
                have hsum := Finset.sum_le_sum (s := Finset.range (n + 1))
                  (fun t ht => hpoint t)
                have hd : (∑ t ∈ Finset.range (n + 1), D j t ω) =
                    (∑ t ∈ Finset.range (n + 1), g j (ω (t + 1))) -
                      (∑ t ∈ Finset.range (n + 1), prob M (ω t).1 (ω t).2 j) := by
                  simp only [D, Finset.sum_sub_distrib]
                have hs := Finset.sum_range_sub (fun t => g j (ω t)) (n + 1)
                simp only [Finset.sum_sub_distrib] at hs
                have hg0 := gbounds j (ω 0)
                have hgn := gbounds j (ω (n + 1))
                simp_rw [empirical_int]
                rw [← Finset.sum_div, Finset.sum_comm, ← add_div, ← sub_div]
                simp_rw [g_on]
                apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).mpr
                linarith [hg0.1, hgn.2]
              have weak_balance (ω : ℕ → ℕ × A)
                  (hd : ∀ j, Tendsto (fun n =>
                    (∑ t ∈ Finset.range (n + 1), D j t ω) / (n + 1 : ℝ)) atTop (𝓝 0))
                  (ν : ProbabilityMeasure (ℕ∞ × A)) (hν : MapClusterPt ν atTop (empiricalP ω)) :
                  ∀ N j, (∑ i ∈ Finset.range N, ∫ p, Ptest i j p ∂(ν : Measure (ℕ∞ × A))) ≤
                    ∫ p, Gtest j p ∂(ν : Measure (ℕ∞ × A)) := by
                let l : Filter ℕ := comap (empiricalP ω) (𝓝 ν) ⊓ atTop
                haveI : NeBot l := neBot_inf_comap_iff_map'.mpr hν
                have ht : Tendsto (empiricalP ω) l (𝓝 ν) := tendsto_comap.mono_left inf_le_left
                have htime : Tendsto (fun n : ℕ => (n : ℝ) + 1) l atTop :=
                  (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).mono_left inf_le_right
                have hz : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) l (𝓝 0) :=
                  tendsto_const_nhds.div_atTop htime
                intro N j
                have hp := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht
                have hleft := tendsto_finset_sum (Finset.range N) (fun i hi => hp (BoundedContinuousFunction.mkOfCompact (Ptest i j)))
                have hright := ((hp (BoundedContinuousFunction.mkOfCompact (Gtest j))).add hz).sub
                  ((hd j).mono_left inf_le_right)
                have hh := le_of_tendsto_of_tendsto hleft hright
                  (Filter.Eventually.of_forall (fun n => empirical_ineq ω N j n))
                simpa only [BoundedContinuousFunction.mkOfCompact_apply, add_zero, sub_zero] using hh
              have emb : MeasurableEmbedding (embedS (A := A)) := by
                have hn : MeasurableEmbedding ((↑) : ℕ → ℕ∞) :=
                  ⟨(fun x y h => ENat.natCast_inj.mp h), measurable_from_top, fun _ _ => MeasurableSet.of_discrete⟩
                exact hn.prodMap MeasurableEmbedding.id
              have c_range (i : ℕ) : C i ⊆ Set.range (embedS (A := A)) := by
                intro p hp
                refine ⟨(i, p.2), ?_⟩
                exact Prod.ext (Set.mem_singleton_iff.mp hp).symm rfl
              have imageC (i : ℕ) : embedS '' ({i} ×ˢ (Set.univ : Set A)) = C i := by
                apply Set.Subset.antisymm
                · rintro p ⟨q, hq, rfl⟩
                  change (q.1 : ℕ∞) = (i : ℕ∞)
                  exact congrArg (fun n : ℕ => (n : ℕ∞)) hq.1
                · intro p hp
                  refine ⟨(i, p.2), ⟨rfl, Set.mem_univ _⟩, ?_⟩
                  exact Prod.ext (Set.mem_singleton_iff.mp hp).symm rfl
              have pnonneg (i j : ℕ) (p : ℕ∞ × A) : 0 ≤ Ptest i j p := by
                dsimp [Ptest, T]
                exact Set.indicator_nonneg (fun p hp => (pbounds i p.2 j).1) p
              have pull_test (ν : ProbabilityMeasure (ℕ∞ × A)) (i : ℕ) (f : C(A, ℝ)) :
                  (∫⁻ p, ENNReal.ofReal (T i f p) ∂(ν : Measure (ℕ∞ × A))) =
                    ∫⁻ p, ENNReal.ofReal (T i f (embedS p)) ∂(ν : Measure (ℕ∞ × A)).comap embedS := by
                rw [← emb.lintegral_map (μ := (ν : Measure (ℕ∞ × A)).comap embedS)
                  (fun p => ENNReal.ofReal (T i f p)), emb.map_comap,
                  ← lintegral_indicator emb.measurableSet_range]
                apply lintegral_congr_ae
                filter_upwards [] with p
                by_cases hp : p ∈ Set.range (embedS (A := A))
                · rw [Set.indicator_of_mem hp]
                · rw [Set.indicator_of_notMem hp]
                  have hc : p ∉ C i := fun h => hp (c_range i h)
                  simp only [T, ContinuousMap.coe_mk, Set.indicator_of_notMem hc, ENNReal.ofReal_zero]
              have gint (ν : ProbabilityMeasure (ℕ∞ × A)) (j : ℕ) :
                  (∫ p, Gtest j p ∂(ν : Measure (ℕ∞ × A))) =
                    ((ν : Measure (ℕ∞ × A)) (C j)).toReal := by
                change (∫ p, (C j).indicator (fun _ => (1 : ℝ)) p ∂(ν : Measure (ℕ∞ × A))) = _
                rw [integral_indicator_const _ (cclopen j).1.measurableSet]
                simp [measureReal_def]
              have sub_balance (ω : ℕ → ℕ × A)
                  (hd : ∀ j, Tendsto (fun n =>
                    (∑ t ∈ Finset.range (n + 1), D j t ω) / (n + 1 : ℝ)) atTop (𝓝 0))
                  (ν : ProbabilityMeasure (ℕ∞ × A)) (hν : MapClusterPt ν atTop (empiricalP ω)) :
                  ∀ j, (∫⁻ p, M.P p {j} ∂(ν : Measure (ℕ∞ × A)).comap embedS) ≤
                    ((ν : Measure (ℕ∞ × A)).comap embedS).fst {j} := by
                intro j
                let τ := (ν : Measure (ℕ∞ × A)).comap embedS
                have hf (i : ℕ) : Integrable (Ptest i j) (ν : Measure (ℕ∞ × A)) :=
                  (BoundedContinuousFunction.mkOfCompact (Ptest i j)).integrable _
                have hN (N : ℕ) :
                    (∑ i ∈ Finset.range N, ∫⁻ p, ENNReal.ofReal (Ptest i j p) ∂(ν : Measure (ℕ∞ × A))) ≤
                      (ν : Measure (ℕ∞ × A)) (C j) := by
                  have hh := ENNReal.ofReal_le_ofReal (weak_balance ω hd ν hν N j)
                  rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => integral_nonneg (pnonneg i j)), gint,
                    ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
                  simpa only [ofReal_integral_eq_lintegral_ofReal (hf _) (ae_of_all _ (pnonneg _ _))] using hh
                have hs : (∑' i : ℕ, ∫⁻ p, ENNReal.ofReal (Ptest i j p) ∂(ν : Measure (ℕ∞ × A))) ≤
                    (ν : Measure (ℕ∞ × A)) (C j) := by
                  rw [ENNReal.tsum_eq_iSup_nat]
                  exact iSup_le hN
                have he (p : ℕ × A) :
                    (∑' i : ℕ, ENNReal.ofReal (Ptest i j (embedS p))) = M.P p {j} := by
                  simp only [Ptest, t_on, ContinuousMap.coe_mk, apply_ite, ENNReal.ofReal_zero]
                  simp only [eq_comm (a := p.1), tsum_ite_eq]
                  exact ENNReal.ofReal_toReal (measure_ne_top _ _)
                have hcalc : (∫⁻ p, M.P p {j} ∂τ) =
                    ∑' i : ℕ, ∫⁻ p, ENNReal.ofReal (Ptest i j p) ∂(ν : Measure (ℕ∞ × A)) := by
                  simp_rw [← he]
                  rw [lintegral_tsum]
                  · apply tsum_congr
                    intro i
                    exact (pull_test ν i _).symm
                  · intro i
                    exact (((Ptest i j).continuous.measurable.comp emb.measurable).ennreal_ofReal).aemeasurable
                rw [hcalc]
                convert hs using 1
                rw [Measure.fst_apply (measurableSet_singleton j), emb.comap_apply]
                have hset : (Prod.fst ⁻¹' ({j} : Set ℕ) : Set (ℕ × A)) = {j} ×ˢ Set.univ := by
                  ext p
                  simp
                rw [hset, imageC]
              filter_upwards [drift_all] with ω hd
              intro ν hν hδ
              let τ : Measure (ℕ × A) := (ν : Measure (ℕ∞ × A)).comap embedS
              let δ : ℝ≥0∞ := (ν : Measure (ℕ∞ × A)) (Set.range embedS)
              have hτ : τ Set.univ = δ := by
                rw [emb.comap_apply]
                simp only [Set.image_univ]
                rfl
              have hδfin : δ ≠ ⊤ := measure_ne_top _ _
              have hδpos : δ ≠ 0 := ne_of_gt hδ
              letI : IsFiniteMeasure τ := ⟨by rw [hτ]; exact hδfin.lt_top⟩
              have hsub : M.P ∘ₘ τ ≤ τ.fst := by
                have hj (j : ℕ) : (M.P ∘ₘ τ) {j} ≤ τ.fst {j} := by
                  rw [Measure.bind_apply (measurableSet_singleton j) M.P.aemeasurable]
                  exact sub_balance ω hd ν hν j
                rw [← Measure.sum_smul_dirac (M.P ∘ₘ τ), ← Measure.sum_smul_dirac τ.fst]
                apply Measure.le_iff.mpr
                intro B hB
                rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
                apply ENNReal.tsum_le_tsum
                intro j
                simp only [Measure.smul_apply, smul_eq_mul]
                exact mul_le_mul_left (hj j) _
              have hbal : M.P ∘ₘ τ = τ.fst := by
                apply Measure.eq_of_le_of_measure_univ_eq hsub
                rw [Measure.bind_apply MeasurableSet.univ M.P.aemeasurable,
                  Measure.fst_apply MeasurableSet.univ]
                simp
              let σ : Measure (ℕ × A) := δ⁻¹ • τ
              letI : IsProbabilityMeasure σ := by
                constructor
                rw [Measure.smul_apply, hτ, smul_eq_mul]
                exact ENNReal.inv_mul_cancel hδpos hδfin
              have hσbal : M.P ∘ₘ σ = σ.fst := by
                dsimp only [σ]
                rw [Measure.comp_smul, hbal]
                simp only [Measure.fst, Measure.map_smul]
              let φ : RandRule M :=
                { rule := fun i => σ.condKernel i
                  isProb := fun i => inferInstance
                  adm := fun i => by rw [hstd.1 i]; simp }
              have φkernel : φ.kernel = σ.condKernel := by
                ext i B hB
                rfl
              have hdis : σ.fst ⊗ₘ φ.kernel = σ := by
                rw [φkernel]
                exact σ.disintegrate σ.condKernel
              let η : ℕ → ℝ := fun i => (σ.fst {i}).toReal
              have ηnonneg (i : ℕ) : 0 ≤ η i := ENNReal.toReal_nonneg
              have ηofReal (i : ℕ) : ENNReal.ofReal (η i) = σ.fst {i} :=
                ENNReal.ofReal_toReal (measure_ne_top _ _)
              have ηsumEN : (∑' i : ℕ, σ.fst {i}) = 1 := by
                have hh := congrArg (fun m : Measure ℕ => m Set.univ) (Measure.sum_smul_dirac σ.fst)
                simpa only [Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, measure_univ,
                  smul_eq_mul, mul_one] using hh
              have ηsum : HasSum η 1 := by
                have hs := ENNReal.summable_toReal (f := fun i : ℕ => σ.fst {i})
                  (by rw [ηsumEN]; norm_num)
                convert hs.hasSum using 1
                change 1 = ∑' i : ℕ, (σ.fst {i}).toReal
                rw [← ENNReal.tsum_toReal_eq (fun i => measure_ne_top σ.fst {i}), ηsumEN]
                simp
              have hprod (i : ℕ) : (Measure.dirac i).prod (φ.rule i) = Measure.dirac i ⊗ₘ φ.kernel := by
                ext B hB
                rw [Measure.prod_apply hB, lintegral_dirac, Measure.dirac_compProd_apply hB]
                rfl
              have hocc : occ φ η = σ := by
                unfold occ
                simp_rw [ηofReal, hprod]
                simp_rw [← Measure.compProd_smul_left]
                rw [← Measure.compProd_sum_left, Measure.sum_smul_dirac, hdis]
              have hτeq : τ = δ • occ φ η := by
                rw [hocc]
                dsimp only [σ]
                rw [smul_smul, ENNReal.mul_inv_cancel hδpos hδfin, one_smul]
              let L : Kernel ℕ (ℕ × A) := Kernel.id ×ₖ φ.kernel
              let K : Kernel (ℕ × A) (ℕ × A) := L ∘ₖ M.P
              have hL (i : ℕ) : L i = (Measure.dirac i).prod (φ.rule i) := by
                rw [Kernel.prod_apply, Kernel.id_apply]
                rfl
              have hinit (i : ℕ) : initMeasure φ.toPolicy i = L i := by
                rw [hL, Measure.dirac_prod]
                rfl
              have hKσ : K ∘ₘ σ = σ := by
                change (L ∘ₖ M.P) ∘ₘ σ = σ
                rw [← Measure.comp_assoc, hσbal]
                exact (Measure.compProd_eq_comp_prod σ.fst φ.kernel).symm.trans hdis
              have hstep (n : ℕ) (h : Finset.Iic n → ℕ × A) :
                  stepKernel M φ.toPolicy n h = K (lastPair n h) := by
                ext B hB
                rw [stepKernel, Kernel.compProd_apply hB, Kernel.comp_apply' _ _ _ hB]
                apply lintegral_congr
                intro j
                rw [hL, Measure.prod_apply hB, lintegral_dirac]
                rfl
              set_option backward.isDefEq.respectTransparency false in
              have htrans (i n : ℕ) (E : Set (ℕ → ℕ × A))
                  (hE : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ × A) n] E) :
                  ((pathMeasure M φ.toPolicy i).restrict E).map (fun ω => ω (n + 1)) =
                    K ∘ₘ (((pathMeasure M φ.toPolicy i).restrict E).map (fun ω => ω n)) := by
                letI := init_prob φ.toPolicy i
                letI := path_prob φ.toPolicy i
                have hm : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => ℕ × A) n) := by fun_prop
                have hd := Kernel.condDistrib_trajMeasure (X := fun _ : ℕ => ℕ × A)
                  (μ₀ := initMeasure φ.toPolicy i) (κ := stepKernel M φ.toPolicy) (a := n)
                have hd' := ae_of_ae_map hm.aemeasurable hd
                have hme (k : ℕ) : Measurable (fun ω : ℕ → ℕ × A => ω k) := by fun_prop
                ext B hB
                rw [Measure.map_apply (hme (n + 1)) hB,
                  Measure.restrict_apply ((hme (n + 1)) hB),
                  Measure.bind_apply hB K.aemeasurable,
                  lintegral_map (K.measurable_coe hB) (hme n)]
                have hc := setLIntegral_condDistrib_of_measurableSet
                  (μ := pathMeasure M φ.toPolicy i) hm
                  (hme (n + 1)).aemeasurable hB
                  (by rw [← Filtration.piLE_eq_comap_frestrictLe (X := fun _ : ℕ => ℕ × A) n]; exact hE :
                    MeasurableSet[MeasurableSpace.comap (Preorder.frestrictLe n) inferInstance] E)
                rw [Set.inter_comm, ← hc]
                apply setLIntegral_congr_fun_ae (Filtration.piLE.le n E hE)
                filter_upwards [hd'] with ω hdω hω
                unfold pathMeasure
                rw [hdω, hstep]
                rfl
              have hmap0 (i : ℕ) : (pathMeasure M φ.toPolicy i).map (fun ω => ω 0) = L i := by
                rw [pathMeasure, Kernel.trajMeasure]
                have he : (fun ω : ℕ → ℕ × A => ω 0) =
                    (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => ℕ × A)) ∘
                      Preorder.frestrictLe 0 := rfl
                rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_comp _ _ (by fun_prop),
                  Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
                  Measure.map_map (by fun_prop) (by fun_prop)]
                change (initMeasure φ.toPolicy i).map id = L i
                rw [Measure.map_id]
                exact hinit i
              have hmono {ξ ζ : Measure (ℕ × A)} (h : ξ ≤ ζ) : K ∘ₘ ξ ≤ K ∘ₘ ζ := by
                apply Measure.le_iff.mpr
                intro B hB
                rw [Measure.bind_apply hB K.aemeasurable, Measure.bind_apply hB K.aemeasurable]
                exact lintegral_mono' h le_rfl
              let S (i : ℕ) : Set (ℕ × A) := Prod.fst ⁻¹' {i}
              have hS (i : ℕ) : MeasurableSet (S i) := (measurableSet_singleton i).preimage measurable_fst
              have hslice (i : ℕ) : σ.restrict (S i) = σ.fst {i} • L i := by
                rw [← hdis]
                ext B hB
                rw [Measure.restrict_apply hB, Measure.compProd_apply (hB.inter (hS i)),
                  Measure.smul_apply, hL, Measure.prod_apply hB, lintegral_dirac]
                simp only [Measure.fst_compProd]
                have he : (fun a : ℕ => φ.kernel a (Prod.mk a ⁻¹' (B ∩ S i))) =
                    ({i} : Set ℕ).indicator (fun a => φ.kernel a (Prod.mk a ⁻¹' B)) := by
                  funext a
                  have hpre : Prod.mk a ⁻¹' S i = if a = i then Set.univ else ∅ := by
                    ext b
                    by_cases ha : a = i <;> simp [S, ha]
                  by_cases ha : a = i
                  · subst a
                    simp [Set.preimage_inter, hpre]
                  · simp [Set.preimage_inter, hpre, ha]
                rw [he, lintegral_indicator (measurableSet_singleton i), lintegral_singleton]
                simp only [smul_eq_mul]
                change (φ.rule i) _ * _ = _ * (φ.rule i) _
                exact mul_comm _ _
              have hdom (i n : ℕ) : σ.fst {i} • (pathMeasure M φ.toPolicy i).map (fun ω => ω n) ≤ σ := by
                induction n with
                | zero => rw [hmap0, ← hslice]; exact Measure.restrict_le_self
                | succ n hn =>
                  have hh := htrans i n Set.univ MeasurableSet.univ
                  simp only [Measure.restrict_univ] at hh
                  rw [hh, ← Measure.comp_smul]
                  exact (hmono hn).trans_eq hKσ
              have hpos (i : ℕ) : σ.fst {i} ≠ 0 := by
                obtain ⟨j, hj⟩ : ∃ j : ℕ, σ.fst {j} ≠ 0 := by
                  by_contra h
                  push_neg at h
                  have hh := ηsumEN
                  simp [h] at hh
                obtain ⟨n, hn⟩ := hstd.2 φ j i
                intro hi
                have hh := (hdom j n) (S i)
                rw [Measure.smul_apply, Measure.map_apply (by fun_prop) (hS i)] at hh
                have hs : σ (S i) = 0 := by simpa only [Measure.fst_apply (measurableSet_singleton i)] using hi
                rw [hs] at hh
                have hz := le_antisymm hh zero_le
                have hz' := (mul_eq_zero.mp hz)
                exact hz'.elim hj (fun h => (ne_of_gt hn) h)
              have hstable : IsStableR M φ := by
                intro i
                let Q := pathMeasure M φ.toPolicy i
                let q := σ.fst {i}
                let E (n : ℕ) : Set (ℕ → ℕ × A) := {ω | ∀ t : ℕ, t ≤ n → 1 ≤ t → (ω t).1 ≠ i}
                have hE (n : ℕ) : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ × A) n] (E n) := by
                  simp only [E, Set.setOf_forall]
                  apply MeasurableSet.iInter
                  intro t
                  apply MeasurableSet.iInter
                  intro ht
                  apply MeasurableSet.iInter
                  intro h1
                  exact ((measurableSet_singleton i).preimage (measurable_fst.comp (eval_meas n t ht))).compl
                have hEf (n : ℕ) : MeasurableSet (E n) := Filtration.piLE.le n _ (hE n)
                have hE0 : E 0 = Set.univ := by ext ω; simp [E]
                have hEs (n : ℕ) : E (n + 1) = E n ∩ (fun ω => ω (n + 1)) ⁻¹' (S i)ᶜ := by
                  ext ω
                  simp only [E, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, S, Set.mem_singleton_iff]
                  constructor
                  · intro h; exact ⟨fun t ht h1 => h t (by omega) h1, h (n + 1) le_rfl (by omega)⟩
                  · rintro ⟨h, hn⟩ t ht h1
                    by_cases he : t = n + 1
                    · simpa [he] using hn
                    · exact h t (by omega) h1
                let α (n : ℕ) : Measure (ℕ × A) := (Q.restrict (E n)).map (fun ω => ω n)
                let F (ξ : Measure (ℕ × A)) := (K ∘ₘ ξ).restrict (S i)ᶜ
                have hα0 : α 0 = L i := by simp only [α, hE0, Measure.restrict_univ]; exact hmap0 i
                have hαs (n : ℕ) : α (n + 1) = F (α n) := by
                  dsimp only [α, F]
                  rw [← htrans i n (E n) (hE n), Measure.restrict_map (by fun_prop) (hS i).compl,
                    Measure.restrict_restrict ((hS i).compl.preimage (by fun_prop)), hEs, Set.inter_comm]
                have hFadd (ξ ζ : Measure (ℕ × A)) : F (ξ + ζ) = F ξ + F ζ := by
                  simp only [F, Measure.comp_add, Measure.restrict_add]
                have hFsmul (c : ℝ≥0∞) (ξ : Measure (ℕ × A)) : F (c • ξ) = c • F ξ := by
                  simp only [F, Measure.comp_smul, Measure.restrict_smul]
                have hFsum (n : ℕ) : F (∑ t ∈ Finset.range n, α t) = ∑ t ∈ Finset.range n, F (α t) := by
                  induction n with
                  | zero => simp [F]
                  | succ n hn => simp only [Finset.sum_range_succ, hFadd, hn]
                have hbound (n : ℕ) : q • (∑ t ∈ Finset.range n, α t) ≤ σ := by
                  induction n with
                  | zero => simp only [Finset.sum_range_zero, smul_zero]; exact Measure.zero_le _
                  | succ n hn =>
                    rw [Finset.sum_range_succ', smul_add]
                    have he : q • (∑ t ∈ Finset.range n, α (t + 1)) = F (q • ∑ t ∈ Finset.range n, α t) := by
                      rw [hFsmul, hFsum]
                      simp_rw [hαs]
                    rw [he, hα0, ← hslice]
                    have hm : F (q • ∑ t ∈ Finset.range n, α t) ≤ σ.restrict (S i)ᶜ := by
                      dsimp only [F]
                      rw [← hKσ]
                      exact Measure.restrict_mono_measure (hmono hn) _
                    exact (add_le_add hm le_rfl).trans_eq (Measure.restrict_compl_add_restrict (μ := σ) (hS i))
                have hsurv : (∑' n : ℕ, Q (E n)) ≤ q⁻¹ := by
                  rw [ENNReal.tsum_eq_iSup_nat]
                  apply iSup_le
                  intro n
                  have hh := (hbound n) Set.univ
                  rw [Measure.smul_apply, Measure.finsetSum_apply, measure_univ] at hh
                  have hu (t : ℕ) : α t Set.univ = Q (E t) := by
                    dsimp only [α]
                    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
                    simp only [Set.preimage_univ, Measure.restrict_apply_univ]
                  simp_rw [hu] at hh
                  have hq : q ≠ 0 := hpos i
                  have hqf : q ≠ ⊤ := measure_ne_top _ _
                  have hh' := mul_le_mul_right hh q⁻¹
                  simpa only [smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hq hqf, one_mul, mul_one] using hh'
                have hElt (ω : ℕ → ℕ × A) (n : ℕ) (hn : (n : ℕ∞) < returnTime i ω) : ω ∈ E n := by
                  intro t ht h1 he
                  have hh : returnTime i ω ≤ (t : ℕ∞) := by
                    unfold returnTime
                    exact iInf_le (fun t : {t : ℕ // 1 ≤ t ∧ (ω t).1 = i} => (t.1 : ℕ∞)) ⟨t, h1, he⟩
                  have ht' : (t : ℕ∞) ≤ n := by exact_mod_cast ht
                  exact (not_lt_of_ge (hh.trans ht')) hn
                have hpoint (ω : ℕ → ℕ × A) : ((returnTime i ω : ℕ∞) : ℝ≥0∞) ≤
                    ∑' n : ℕ, (E n).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
                  generalize hr : returnTime i ω = r
                  cases r using ENat.recTopCoe with
                  | top =>
                    have he (n : ℕ) : ω ∈ E n := hElt ω n (by rw [hr]; exact ENat.coe_lt_top n)
                    simp only [he, Set.indicator_of_mem, ENat.toENNReal_top]
                    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
                  | coe k =>
                    have he (n : ℕ) (hn : n ∈ Finset.range k) : ω ∈ E n := by
                      apply hElt
                      rw [hr]
                      exact_mod_cast Finset.mem_range.mp hn
                    calc
                      ((k : ℕ∞) : ℝ≥0∞) = ∑ n ∈ Finset.range k, (E n).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
                        rw [ENat.toENNReal_coe]
                        have heq : (∑ n ∈ Finset.range k, (E n).indicator (fun _ => (1 : ℝ≥0∞)) ω) = ∑ n ∈ Finset.range k, (1 : ℝ≥0∞) := by
                          apply Finset.sum_congr rfl
                          intro n hn
                          exact Set.indicator_of_mem (he n hn) _
                        rw [heq]
                        simp
                      _ ≤ ∑' n : ℕ, (E n).indicator (fun _ => (1 : ℝ≥0∞)) ω := ENNReal.sum_le_tsum _
                have hint : (∫⁻ ω, ((returnTime i ω : ℕ∞) : ℝ≥0∞) ∂Q) ≤ q⁻¹ := by
                  calc
                    _ ≤ ∫⁻ ω, ∑' n : ℕ, (E n).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂Q := lintegral_mono hpoint
                    _ = ∑' n : ℕ, Q (E n) := by
                      rw [lintegral_tsum]
                      · simp only [lintegral_indicator (hEf _), lintegral_one, Measure.restrict_apply_univ]
                      · intro n; exact ((measurable_const.indicator (hEf n))).aemeasurable
                    _ ≤ q⁻¹ := hsurv
                exact ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr (hpos i)) hint
              have hone (i j : ℕ) : pathMeasure M φ.toPolicy i {ω | (ω 1).1 = j} =
                  (M.P ∘ₘ L i) {j} := by
                have hm := htrans i 0 Set.univ MeasurableSet.univ
                simp only [Measure.restrict_univ, hmap0] at hm
                calc
                  _ = ((pathMeasure M φ.toPolicy i).map (fun ω => ω 1)).fst {j} := by
                    rw [Measure.fst_apply (measurableSet_singleton j), Measure.map_apply (by fun_prop) ((measurableSet_singleton j).preimage measurable_fst)]
                    rfl
                  _ = (K ∘ₘ L i).fst {j} := by rw [hm]
                  _ = (M.P ∘ₘ L i) {j} := by
                    change ((L ∘ₖ M.P) ∘ₘ L i).fst {j} = _
                    rw [← Measure.comp_assoc]
                    change (((Kernel.id ×ₖ φ.kernel) ∘ₘ (M.P ∘ₘ L i)).fst) {j} = _
                    rw [← Measure.compProd_eq_comp_prod, Measure.fst_compProd]
              have hηbal (j : ℕ) : ∑' i : ℕ, σ.fst {i} * (M.P ∘ₘ L i) {j} = σ.fst {j} := by
                have he : L ∘ₘ σ.fst = σ := (Measure.compProd_eq_comp_prod σ.fst φ.kernel).symm.trans hdis
                have hb := congrArg (fun ξ : Measure ℕ => ξ {j}) hσbal
                rw [← he, Measure.comp_assoc, Measure.bind_apply (measurableSet_singleton j) (Kernel.aemeasurable _)] at hb
                rw [he] at hb
                simpa only [lintegral_countable', mul_comm, Kernel.comp_apply] using hb
              refine ⟨φ, hstable, η, ⟨ηnonneg, ηsum, ?_⟩, ?_⟩
              · intro j
                simp_rw [hone]
                have hf : (∑' i : ℕ, σ.fst {i} * (M.P ∘ₘ L i) {j}) ≠ ⊤ := by
                  rw [hηbal]
                  exact measure_ne_top _ _
                have hs := ENNReal.hasSum_toReal hf
                have ht : ∑' i : ℕ, (σ.fst {i} * (M.P ∘ₘ L i) {j}).toReal = η j := by
                  rw [← ENNReal.tsum_toReal_eq (fun i => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), hηbal]
                rw [ht] at hs
                simpa only [ENNReal.toReal_mul, η] using hs
              · intro B hB
                change (ν : Measure (ℕ∞ × A)) (embedS '' B) = δ * occ φ η B
                rw [← emb.comap_apply _ B]
                change τ B = δ * occ φ η B
                rw [hτeq, Measure.smul_apply]
                rfl
