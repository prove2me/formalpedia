-- Prove2me | Definitions.hex_06.hex_56.Def_Avram2004_EXL_U05
-- name    : Avram2004_EXL_U05
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:07:41.047354+00:00
-- url     : https://prove2.me/theorems/06568404-aa7c-4d03-8a85-828c6b93e0d9
-- title:
--   Spectrally negative Lévy library, unit 05
-- statement:
--   Unit 05 of the supporting library for the exit-problem results of Avram, Kyprianou and Pistorius (2004) on spectrally negative Lévy processes $X$. Together the units establish: the strong Markov property of $X$ at stopping times; the Wiener–Hopf factorisation, i.e. the joint law of the running supremum $S_{e_q}$ and the reflected value $S_{e_q}-X_{e_q}$ at an independent exponential time $e_q$; the Laplace exponent $\psi$ and its right inverse $\Phi(q)$; the existence and uniqueness of the $q$-scale function $W^{(q)}$ characterised by $\int_0^\infty e^{-\beta x}W^{(q)}(x)\,dx = 1/(\psi(\beta)-q)$ for $\beta>\Phi(q)$; and first-passage and reflected-exit times as stopping times.
--
--   This unit contains only definitions and auxiliary lemmas used by later results; it states no theorem of the paper by itself.
-- source:
--   Avram, Kyprianou, Pistorius (2004), Ann. Appl. Probab. 14(1), 215-238; https://arxiv.org/abs/math/0402034

import Definitions.hex_a5.hex_53.Def_Avram2004_EXL_U04
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Filter Topology

namespace Avram2004.Markov92562e40

open Filter Topology

lemma reflY_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (y : ℝ) (t : ℝ≥0) (ω : Ω) : 0 ≤ Shared.refl y 0 X t ω := by
  have h := refl_eq_Yform hX y ((t : ℝ), ω)
  simp only [Real.toNNReal_coe] at h
  rw [h]
  have := Ynr_nonpos hX ((t : ℝ), ω)
  have := le_max_right (y - supP X ((t : ℝ), ω)) 0
  linarith

lemma reflY_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) {y : ℝ} (hy : 0 ≤ y) (ω : Ω) : Shared.refl y 0 X 0 ω = y := by
  unfold Shared.refl Shared.runMax
  have hI : Set.Icc (0 : ℝ≥0) 0 = {0} := Set.Icc_self 0
  rw [hI, Set.image_singleton, csSup_singleton]
  simp [hX.start_zero ω, max_eq_left hy]

lemma refl_sx {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (s x : ℝ) (t : ℝ≥0) (ω : Ω) :
    Shared.refl s x X t ω = Shared.refl (s - x) 0 X t ω := by
  have h1 := refl_eq_decomp hX s x ((t : ℝ), ω)
  have h2 := refl_eq_Yform hX (s - x) ((t : ℝ), ω)
  simp only [Real.toNNReal_coe] at h1 h2
  rw [h1, h2]

lemma runSup_rc (w : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt w (Set.Ici t) t)
    (hb : ∀ t, BddAbove (w '' Set.Iic t)) (u : ℝ≥0) :
    ContinuousWithinAt (fun v => sSup (w '' Set.Iic v)) (Set.Ici u) u := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hw⟩ := Metric.continuousWithinAt_iff.1 (hrc u) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun {v} hv hvd => ?_⟩
  have huv : u ≤ v := hv
  have hne : ∀ z : ℝ≥0, (w '' Set.Iic z).Nonempty := fun z => ⟨w z, z, Set.mem_Iic.2 le_rfl, rfl⟩
  have hge : sSup (w '' Set.Iic u) ≤ sSup (w '' Set.Iic v) :=
    csSup_le_csSup (hb v) (hne u) (Set.image_mono (Set.Iic_subset_Iic.2 huv))
  have hle : sSup (w '' Set.Iic v) ≤ sSup (w '' Set.Iic u) + ε / 2 := by
    refine csSup_le (hne v) ?_
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzu : z ≤ u
    · have := le_csSup (hb u) ⟨z, Set.mem_Iic.2 hzu, rfl⟩
      linarith
    · have hzu' : u ≤ z := le_of_lt (lt_of_not_ge hzu)
      have hzd : dist z u < δ := by
        rw [NNReal.dist_eq] at hvd ⊢
        have h0 : (u : ℝ) ≤ v := NNReal.coe_le_coe.2 huv
        have h1 : (u : ℝ) ≤ z := NNReal.coe_le_coe.2 hzu'
        have h2 : (z : ℝ) ≤ v := NNReal.coe_le_coe.2 (Set.mem_Iic.1 hz)
        rw [abs_of_nonneg (sub_nonneg.2 h0)] at hvd
        rw [abs_of_nonneg (sub_nonneg.2 h1)]
        linarith
      have h3 := hw (Set.mem_Ici.2 hzu') hzd
      rw [Real.dist_eq] at h3
      have := le_csSup (hb u) ⟨u, Set.mem_Iic.2 le_rfl, rfl⟩
      have := (abs_lt.1 h3).2
      linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hge)]
  linarith

lemma reflY_rc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (y : ℝ) (ω : Ω) (u : ℝ≥0) :
    ContinuousWithinAt (fun v => Shared.refl y 0 X v ω) (Set.Ici u) u := by
  have heq : (fun v => Shared.refl y 0 X v ω) =
      fun v => max y (sSup ((fun z => X z ω) '' Set.Iic v)) - X v ω := by
    funext v
    rw [refl_eq_reflQ X y v ω (hX.right_continuous ω) (supP_bdd hX v ω),
      reflQ_eq v y _ (hX.right_continuous ω) (supP_bdd hX v ω)]
  rw [heq]
  exact (continuousWithinAt_const.max (runSup_rc _ (hX.right_continuous ω)
    (fun t => supP_bdd hX t ω) u)).sub (hX.right_continuous ω u)

lemma measurable_lintegral_rc {Ω : Type*} [MeasurableSpace Ω] (Y' : ℝ≥0 → Ω → ℝ)
    (hm : ∀ v, Measurable (Y' v))
    (hrc : ∀ ω v, ContinuousWithinAt (fun r => Y' r ω) (Set.Ici v) v) (S : Set ℝ)
    {φ : ℝ × ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable (fun ω => ∫⁻ u in S, φ (u, Y' (Real.toNNReal u) ω)) := by
  have hj : Measurable (fun p : ℝ≥0 × Ω => Y' p.1 p.2) := measurable_joint_of_rc Y' hm hrc
  have hG : Measurable (fun q : Ω × ℝ => φ (q.2, Y' (Real.toNNReal q.2) q.1)) :=
    hφ.comp (measurable_snd.prodMk
      (hj.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)))
  exact hG.lintegral_prod_right'

lemma measurable_runInt_past {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X) (y : ℝ) (t : ℝ≥0)
    {φ : ℝ × ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable[𝓕 t] (fun ω => ∫⁻ u in Set.Ioc (0 : ℝ) t,
      φ (u, Shared.refl y 0 X (Real.toNNReal u) ω)) := by
  have hXL := hX.isSNLevy
  have hm : ∀ v, Measurable[𝓕 t] (fun ω => Shared.refl y 0 X (min v t) ω) := fun v =>
    (measurable_refl_past 𝓕 P X hX y (min v t)).mono (𝓕.mono (min_le_right v t)) le_rfl
  have hrc : ∀ ω v, ContinuousWithinAt (fun r => Shared.refl y 0 X (min r t) ω)
      (Set.Ici v) v := by
    intro ω v
    have h1 := reflY_rc hXL y ω (min v t)
    have h2 : ContinuousWithinAt (fun r : ℝ≥0 => min r t) (Set.Ici v) v :=
      (continuous_id.min continuous_const).continuousWithinAt
    exact ContinuousWithinAt.comp (g := fun v => Shared.refl y 0 X v ω)
      (f := fun r : ℝ≥0 => min r t) h1 h2
      (fun r hr => Set.mem_Ici.2 (min_le_min (Set.mem_Ici.1 hr) le_rfl))
  have heq : (fun ω => ∫⁻ u in Set.Ioc (0 : ℝ) t, φ (u, Shared.refl y 0 X (Real.toNNReal u) ω)) =
      fun ω => ∫⁻ u in Set.Ioc (0 : ℝ) t,
        φ (u, (fun v ω => Shared.refl y 0 X (min v t) ω) (Real.toNNReal u) ω) := by
    funext ω
    refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have : min (Real.toNNReal u) t = Real.toNNReal u :=
      min_eq_left ((Real.toNNReal_le_iff_le_coe).2 hu.2)
    simp only [this]
  rw [heq]
  exact @measurable_lintegral_rc Ω (𝓕 t) (fun v ω => Shared.refl y 0 X (min v t) ω) hm hrc _ φ hφ

noncomputable def runG {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (lam β y : ℝ) (ω : Ω) (u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (lam * Real.exp (-(β * u) + Shared.refl y 0 X (Real.toNNReal u) ω))

noncomputable def resF {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (β : ℝ) (f : ℝ → ℝ≥0∞) (y : ℝ) (ω : Ω)
    (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(β * s))) * f (Shared.refl y 0 X (Real.toNNReal s) ω)

noncomputable def Lproc {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (β lam y : ℝ) (f : ℝ → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(β * t))) * resU Q X β f (Shared.refl y 0 X t ω) +
    ∫⁻ u in Set.Ioc (0 : ℝ) t, runG X lam β y ω u

lemma alg4 (a b c d : ℝ≥0∞) (h : c ≤ d) : a + (b + c) ≤ d + a + b := by
  calc a + (b + c) ≤ a + (b + d) := add_le_add le_rfl (add_le_add le_rfl h)
    _ = d + a + b := by rw [add_comm b d, ← add_assoc, add_comm a d]

set_option maxHeartbeats 1000000 in

theorem super_core {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (Q : Measure Ω) [IsProbabilityMeasure Q] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 Q X)
    (β lam y : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hfl : ∀ z, 0 ≤ z → ENNReal.ofReal (lam * Real.exp z) ≤ f z)
    {i j : ℝ≥0} (hij : i ≤ j) {A : Set Ω} (hA : MeasurableSet[𝓕 i] A) :
    ∫⁻ ω in A, Lproc Q X β lam y f j ω ∂Q ≤ ∫⁻ ω in A, Lproc Q X β lam y f i ω ∂Q := by
  have hXL := hX.isSNLevy
  have hAj : MeasurableSet[𝓕 j] A := 𝓕.mono hij A hA
  have hYp : Measurable (fun p : ℝ × Ω => Shared.refl y 0 X (Real.toNNReal p.1) p.2) :=
    (measurable_reflY hXL).comp (measurable_const.prodMk measurable_id)
  have hgm : Measurable (fun q : Ω × ℝ => runG X lam β y q.1 q.2) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      ((measurable_const.mul measurable_snd).neg.add
        (hYp.comp (measurable_snd.prodMk measurable_fst)))))
  have hFm : Measurable (fun q : Ω × ℝ => resF X β f y q.1 q.2) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul measurable_snd).neg)).mul
      (hf.comp (hYp.comp (measurable_snd.prodMk measurable_fst)))
  have hgF : ∀ ω u, runG X lam β y ω u ≤ resF X β f y ω u := by
    intro ω u
    unfold runG resF
    calc ENNReal.ofReal (lam * Real.exp (-(β * u) + Shared.refl y 0 X (Real.toNNReal u) ω))
        = ENNReal.ofReal (Real.exp (-(β * u))) *
            ENNReal.ofReal (lam * Real.exp (Shared.refl y 0 X (Real.toNNReal u) ω)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_add]; congr 1; ring
      _ ≤ _ := by gcongr; exact hfl _ (reflY_nonneg hXL y _ ω)
  have hIm : ∀ S : Set ℝ, Measurable (fun ω => ∫⁻ u in S, runG X lam β y ω u) := fun S =>
    hgm.lintegral_prod_right'
  have hJm : ∀ S : Set ℝ, Measurable (fun ω => ∫⁻ u in S, resF X β f y ω u) := fun S =>
    hFm.lintegral_prod_right'
  have hRm : ∀ t : ℝ≥0, Measurable (fun ω => ENNReal.ofReal (Real.exp (-(β * t))) *
      resU Q X β f (Shared.refl y 0 X t ω)) := fun t =>
    ((measurable_resU hXL β hf).comp
      ((measurable_refl_past 𝓕 Q X hX y t).mono (𝓕.le t) le_rfl)).const_mul _
  have hij' : (i : ℝ) ≤ j := NNReal.coe_le_coe.2 hij
  have hd1 : Disjoint (Set.Ioc (0 : ℝ) i) (Set.Ioc (i : ℝ) j) :=
    Set.disjoint_left.2 fun x hx1 hx2 => absurd hx1.2 (not_le.2 hx2.1)
  have hd2 : Disjoint (Set.Ioc (i : ℝ) j) (Set.Ioi (j : ℝ)) :=
    Set.disjoint_left.2 fun x hx1 hx2 => absurd hx1.2 (not_le.2 hx2)
  have hsplitI : ∀ ω, ∫⁻ u in Set.Ioc (0 : ℝ) j, runG X lam β y ω u =
      (∫⁻ u in Set.Ioc (0 : ℝ) i, runG X lam β y ω u) +
        ∫⁻ u in Set.Ioc (i : ℝ) j, runG X lam β y ω u := by
    intro ω
    have hU : Set.Ioc (0 : ℝ) i ∪ Set.Ioc (i : ℝ) j = Set.Ioc (0 : ℝ) j :=
      Set.Ioc_union_Ioc_eq_Ioc (NNReal.coe_nonneg i) hij'
    rw [← hU, lintegral_union measurableSet_Ioc hd1]
  have hsplitF : ∀ ω, ∫⁻ u in Set.Ioi (i : ℝ), resF X β f y ω u =
      (∫⁻ u in Set.Ioc (i : ℝ) j, resF X β f y ω u) +
        ∫⁻ u in Set.Ioi (j : ℝ), resF X β f y ω u := by
    intro ω
    have hU : Set.Ioc (i : ℝ) j ∪ Set.Ioi (j : ℝ) = Set.Ioi (i : ℝ) := Set.Ioc_union_Ioi_eq_Ioi hij'
    rw [← hU, lintegral_union measurableSet_Ioi hd2]
  have hMi : ∫⁻ ω in A, (∫⁻ s in Set.Ioi (i : ℝ), resF X β f y ω s) ∂Q =
      ENNReal.ofReal (Real.exp (-(β * i))) * ∫⁻ ω in A, resU Q X β f (Shared.refl y 0 X i ω) ∂Q :=
    markov_resolvent 𝓕 Q X hX β y hf i hA
  have hMj : ∫⁻ ω in A, (∫⁻ s in Set.Ioi (j : ℝ), resF X β f y ω s) ∂Q =
      ENNReal.ofReal (Real.exp (-(β * j))) * ∫⁻ ω in A, resU Q X β f (Shared.refl y 0 X j ω) ∂Q :=
    markov_resolvent 𝓕 Q X hX β y hf j hAj
  unfold Lproc
  rw [lintegral_add_left (hRm j), lintegral_add_left (hRm i),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hMi, ← hMj]
  simp_rw [hsplitI, hsplitF]
  rw [lintegral_add_left (hIm (Set.Ioc (0 : ℝ) i)), lintegral_add_left (hJm (Set.Ioc (i : ℝ) j))]
  have hmono : ∫⁻ ω in A, (∫⁻ u in Set.Ioc (i : ℝ) j, runG X lam β y ω u) ∂Q ≤
      ∫⁻ ω in A, (∫⁻ u in Set.Ioc (i : ℝ) j, resF X β f y ω u) ∂Q :=
    lintegral_mono fun ω => lintegral_mono fun u => hgF ω u
  exact alg4 _ _ _ _ hmono

end Avram2004.Markov92562e40


