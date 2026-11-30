-- Prove2me | Definitions.hex_6b.hex_a6.Def_Avram2004_EXL_U08
-- name    : Avram2004_EXL_U08
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:37:50.237131+00:00
-- url     : https://prove2.me/theorems/6ba6e38e-8639-50a5-a33a-0ec6d5ddfa1e
-- title:
--   Spectrally negative Lévy library, unit 08
-- statement:
--   Unit 08 of the supporting library for the exit-problem results of Avram, Kyprianou and Pistorius (2004) on spectrally negative Lévy processes $X$. Together the units establish: the strong Markov property of $X$ at stopping times; the Wiener–Hopf factorisation, i.e. the joint law of the running supremum $S_{e_q}$ and the reflected value $S_{e_q}-X_{e_q}$ at an independent exponential time $e_q$; the Laplace exponent $\psi$ and its right inverse $\Phi(q)$; the existence and uniqueness of the $q$-scale function $W^{(q)}$ characterised by $\int_0^\infty e^{-\beta x}W^{(q)}(x)\,dx = 1/(\psi(\beta)-q)$ for $\beta>\Phi(q)$; and first-passage and reflected-exit times as stopping times.
--
--   This unit contains only definitions and auxiliary lemmas used by later results; it states no theorem of the paper by itself.
-- source:
--   Avram, Kyprianou, Pistorius (2004), Ann. Appl. Probab. 14(1), 215-238; https://arxiv.org/abs/math/0402034

import Definitions.hex_ec.hex_be.Def_Avram2004_EXL_U07
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Filter Topology

namespace Avram2004.Markov92562e40

lemma sm_tau_level {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (z k : ℝ) (ω : Ω) (T : ℝ≥0)
    (hT : Shared.tau 0 (-z) X k ω = (T : WithTop ℝ≥0)) :
    k ≤ Shared.refl 0 (-z) X T ω := by
  have hnn := Canadized.AV2.refl_nonneg hX 0 (-z) ω
  have hS : ∀ s, Shared.refl 0 (-z) X s ω ∉ Set.Ico 0 k ↔ k ≤ Shared.refl 0 (-z) X s ω := by
    intro s
    simp only [Set.mem_Ico, not_and, not_lt]
    exact ⟨fun h => h (hnn s), fun h _ => h⟩
  have htau : Shared.tau 0 (-z) X k ω =
      ⨅ s ∈ {s | k ≤ Shared.refl 0 (-z) X s ω}, (s : WithTop ℝ≥0) := by
    unfold Shared.tau
    congr 1
    funext s
    simp only [Set.mem_setOf_eq, hS]
  have hne : {s | k ≤ Shared.refl 0 (-z) X s ω}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [htau, hemp] at hT
    simp only [Set.mem_empty_iff_false, iInf_false, iInf_top] at hT
    exact absurd hT WithTop.top_ne_coe
  set s := sInf {s | k ≤ Shared.refl 0 (-z) X s ω}
  have hsS : k ≤ Shared.refl 0 (-z) X s ω :=
    Canadized.AV1.sInf_mem_level _ (Canadized.AV2.refl_rc hX 0 (-z) ω) k hne
  have h1 : Shared.tau 0 (-z) X k ω ≤ (s : WithTop ℝ≥0) := by
    rw [htau]; exact iInf₂_le s hsS
  have h2 : ((s : ℝ≥0) : WithTop ℝ≥0) ≤ Shared.tau 0 (-z) X k ω := by
    rw [htau]
    exact le_iInf₂ fun u hu => WithTop.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) hu)
  have hTs : T = s := by
    rw [hT] at h1 h2
    exact le_antisymm (WithTop.coe_le_coe.1 h1) (WithTop.coe_le_coe.1 h2)
  rw [hTs]
  exact hsS

lemma sm_refl_lt {Ω : Type*} (z k : ℝ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : ℝ≥0)
    (hs : (s : WithTop ℝ≥0) < Shared.tau 0 (-z) X k ω) :
    0 ≤ Shared.refl 0 (-z) X s ω ∧ Shared.refl 0 (-z) X s ω < k := by
  by_contra hcon
  have hmem : Shared.refl 0 (-z) X s ω ∉ Set.Ico 0 k := fun h => hcon ⟨h.1, h.2⟩
  have : Shared.tau 0 (-z) X k ω ≤ (s : WithTop ℝ≥0) := by
    unfold Shared.tau
    exact iInf₂_le s hmem
  exact absurd hs (not_lt.2 this)

lemma sm_coe_finT {Ω : Type*} (τ : Ω → WithTop ℝ≥0) (ω : Ω) (h : τ ω ≠ ⊤) :
    τ ω = ((finT τ ω : ℝ≥0) : WithTop ℝ≥0) := by
  unfold finT
  cases hτ : τ ω with
  | top => exact absurd hτ h
  | coe r => rfl

open Avram2004.Canadized in
lemma sm_cCR_zero {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {p lam : ℝ} (hlam : 0 < lam) (hpl : lam < p) (hκ1 : 1 < kap P X p)
    (hpos : 0 < kappaLow P X p lam) : cCR P X p lam = 0 := by
  obtain ⟨h1, h2⟩ := ks_facts 𝓕 P X hX hlam hpl hκ1
  have heq := le_antisymm h1 (not_lt.1 fun h => hpos.ne' (h2 h))
  unfold cCR
  rw [heq]
  have hne : p - lam ≠ 0 := by linarith
  have : lam + (p - lam) * (-lam / (p - lam)) = 0 := by field_simp; ring
  rw [this, neg_zero, zero_div]

open Avram2004.Canadized in
set_option maxHeartbeats 2000000 in

theorem attain_CR {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X : ℝ≥0 → Ω → ℝ)
    (hX : Shared.IsSNLevyWrt 𝓕 P X) {r : ℝ} (hr : 0 ≤ r) (hψ : Shared.psi P X 1 = r)
    (hQ : Shared.IsEsscher 𝓕 P Q X r) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {z : ℝ} (hz : 0 ≤ z) (hpos : 0 < kappaLow P X (α + lam + r) lam) :
    ENNReal.ofReal (hCR P X (α + lam + r) lam z) ≤
      ∫⁻ ω, (payoffAt (α + lam) (Shared.refl 0 (-z) X)
          (Shared.tau 0 (-z) X (kappaLow P X (α + lam + r) lam)) ω
        + ENNReal.ofReal lam * runIntegral (α + lam) (Shared.refl 0 (-z) X)
          (Shared.tau 0 (-z) X (kappaLow P X (α + lam + r) lam)) ω) ∂Q := by
  have hXL := hX.isSNLevy
  have hXQ := esscher_isSNLevyWrt hX hQ
  have hXQL := hXQ.isSNLevy
  have hβ : 0 < α + lam := by linarith
  have hp : 0 < α + lam + r := by linarith
  have hκ1 : 1 < kap P X (α + lam + r) := by
    have h1 := kap_esscher hX hQ hψ hr hβ
    have h2 := kap_pos 𝓕 Q X hXQ hβ
    linarith
  set p := α + lam + r with hpdef
  set β := α + lam with hβdef
  set κ := kappaLow P X p lam with hκdef
  set τ := Shared.tau 0 (-z) X κ with hτdef
  set T := finT τ with hTdef
  set A : Set Ω := {ω | τ ω ≠ ⊤} with hAdef
  have hc0 : cCR P X p lam = 0 := sm_cCR_zero 𝓕 P X hX hlam (by linarith) hκ1 hpos
  set f : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp y) * kCR lam p κ (cCR P X p lam) y
    with hfdef
  have hf : Measurable f :=
    (ENNReal.measurable_ofReal.comp Real.measurable_exp).mul (measurable_kCR _ _ _ _)
  have hfY : ∀ y, y < κ → f y = ENNReal.ofReal lam * ENNReal.ofReal (Real.exp y) := by
    intro y hy
    simp only [hfdef, kCR, hc0, ENNReal.ofReal_zero, ite_self, add_zero, if_neg (not_lt.2 hy.le)]
    rw [mul_comm]
  have hres : ∀ y, 0 ≤ y → resU Q X β f y = ENNReal.ofReal (hCR P X p lam y) :=
    fun y hy => resU_hCR 𝓕 P Q X hX hr hψ hQ hα hlam hy
  have hhCR : ∀ y, κ ≤ y → hCR P X p lam y = Real.exp y := by
    intro y hy
    unfold hCR
    rw [Canadized.AsmCR.Z_nonpos P X p (κ - y) hp.le (by linarith)]
    field_simp
    ring
  have hτst : IsStoppingTime 𝓕 τ := Canadized.AV1.tau_isStoppingTime 𝓕 P X hX z κ
  have hfin : ∀ᵐ ω ∂Q, τ ω ≠ ⊤ := Canadized.AV1.tau_ae_finite 𝓕 P Q X hX r hQ z κ
  have hQA : Q.restrict A = Q := Measure.restrict_eq_self_of_ae_mem hfin
  have hYeq : ∀ t ω, Shared.refl 0 (-z) X t ω = Shared.refl z 0 X t ω := by
    intro t ω
    rw [refl_sx hXL 0 (-z) t ω, sub_neg_eq_add, zero_add]
  have hT : Measurable T := measurable_finT 𝓕 τ hτst
  have hTr : Measurable (fun ω => (T ω : ℝ)) := measurable_coe_nnreal_real.comp hT
  have hc : Measurable (fun r : ℝ => ENNReal.ofReal (Real.exp (-(β * r)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg)
  have hG2 : Measurable (fun q : Ω × ℝ => ENNReal.ofReal (Real.exp (-(β * q.2))) *
      f (Shared.refl z 0 X (Real.toNNReal q.2) q.1)) :=
    (hc.comp measurable_snd).mul ((hf.comp (measurable_reflY hXL)).comp
      (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)))
  set g : Ω → ℝ → ℝ≥0∞ := fun ω s => ENNReal.ofReal (Real.exp (-(β * s))) *
      f (Shared.refl z 0 X (Real.toNNReal s) ω) with hgdef

  have hstep1 : ENNReal.ofReal (hCR P X p lam z) =
      ∫⁻ ω in A, (∫⁻ s in Set.Ioi (0 : ℝ), g ω s) ∂Q := by
    rw [hQA, ← hres z hz]
    unfold resU
    have : ∀ s : ℝ, ENNReal.ofReal (Real.exp (-(β * s))) *
        ∫⁻ ω, f (Shared.refl z 0 X (Real.toNNReal s) ω) ∂Q = ∫⁻ ω, g ω s ∂Q := by
      intro s
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [this]
    exact lintegral_lintegral_swap ((hG2.comp measurable_swap).aemeasurable)

  have hI2m : Measurable (fun ω => ∫⁻ s in Set.Ioi (T ω : ℝ), g ω s) := by
    have hJ : Measurable (fun q : Ω × ℝ =>
        (Set.Ioi (T q.1 : ℝ)).indicator (fun s => g q.1 s) q.2) := by
      have : (fun q : Ω × ℝ => (Set.Ioi (T q.1 : ℝ)).indicator (fun s => g q.1 s) q.2) =
          fun q => if (T q.1 : ℝ) < q.2 then g q.1 q.2 else 0 := by
        funext q; simp only [Set.indicator, Set.mem_Ioi]
      rw [this]
      exact Measurable.ite (measurableSet_lt (hTr.comp measurable_fst) measurable_snd) hG2
        measurable_const
    convert hJ.lintegral_prod_right' (ν := (volume : Measure ℝ)) using 1
    funext ω
    exact (lintegral_indicator measurableSet_Ioi _).symm
  have hAm : MeasurableSet A := by
    have : A = ⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [hAdef, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hne
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
        obtain ⟨n, hn⟩ := exists_nat_ge r
        exact ⟨n, by rw [← hr]; exact WithTop.coe_le_coe.2 hn⟩
      · rintro ⟨n, hn⟩ h; rw [h] at hn; exact absurd hn (not_le.2 (WithTop.coe_lt_top _))
    rw [this]
    exact MeasurableSet.iUnion fun n => 𝓕.le _ _ (hτst _)

  have hsplit : ∀ ω ∈ A, ∫⁻ s in Set.Ioi (0 : ℝ), g ω s =
      (∫⁻ s in Set.Ioc (0 : ℝ) (T ω), g ω s) + ∫⁻ s in Set.Ioi (T ω : ℝ), g ω s := by
    intro ω _
    rw [← Set.Ioc_union_Ioi_eq_Ioi (NNReal.coe_nonneg (T ω))]
    exact lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same

  have hI1 : ∀ ω ∈ A, ∫⁻ s in Set.Ioc (0 : ℝ) (T ω), g ω s ≤
      ENNReal.ofReal lam * runIntegral β (Shared.refl 0 (-z) X) τ ω := by
    intro ω hω
    have hτω := sm_coe_finT τ ω hω
    have hset : {t : ℝ | 0 < t ∧ (((t.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω)} =
        Set.Ioc 0 (T ω : ℝ) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
      rw [hτω, WithTop.coe_le_coe, Real.toNNReal_le_iff_le_coe]
    unfold runIntegral
    rw [hset, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ (T ω : ℝ) := by
      rw [ae_iff]; simp
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with s hs hsT
    have hlt : s < (T ω : ℝ) := lt_of_le_of_ne hs.2 hsT
    have hlt' : ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) < τ ω := by
      rw [hτω, WithTop.coe_lt_coe, Real.toNNReal_lt_iff_lt_coe hs.1.le]
      exact hlt
    obtain ⟨-, hYk⟩ := sm_refl_lt z κ X ω _ hlt'
    rw [hYeq] at hYk
    simp only [hgdef]
    rw [hfY _ hYk, hYeq, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, neg_mul]
    apply le_of_eq
    ring

  have hI2 : ∫⁻ ω in A, (∫⁻ s in Set.Ioi (T ω : ℝ), g ω s) ∂Q =
      ∫⁻ ω in A, payoffAt β (Shared.refl 0 (-z) X) τ ω ∂Q := by
    rw [sm_resolvent 𝓕 Q X hXQ β z hf τ hτst]
    refine setLIntegral_congr_fun hAm fun ω hω => ?_
    have hτω := sm_coe_finT τ ω hω
    have hlev := sm_tau_level hXL z κ ω (T ω) hτω
    have hY0 := Canadized.AV2.refl_nonneg hXL 0 (-z) ω (T ω)
    rw [hYeq] at hlev hY0
    rw [hres _ hY0, hhCR _ hlev]
    simp only [payoffAt, hτω]
    rw [hYeq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_mul]
  calc ENNReal.ofReal (hCR P X p lam z)
      = ∫⁻ ω in A, (∫⁻ s in Set.Ioi (0 : ℝ), g ω s) ∂Q := hstep1
    _ = ∫⁻ ω in A, ((∫⁻ s in Set.Ioc (0 : ℝ) (T ω), g ω s) +
          ∫⁻ s in Set.Ioi (T ω : ℝ), g ω s) ∂Q :=
        setLIntegral_congr_fun hAm hsplit
    _ ≤ ∫⁻ ω in A, (ENNReal.ofReal lam * runIntegral β (Shared.refl 0 (-z) X) τ ω +
          ∫⁻ s in Set.Ioi (T ω : ℝ), g ω s) ∂Q :=
        setLIntegral_mono' hAm fun ω hω => add_le_add (hI1 ω hω) le_rfl
    _ = ∫⁻ ω in A, ENNReal.ofReal lam * runIntegral β (Shared.refl 0 (-z) X) τ ω ∂Q +
          ∫⁻ ω in A, (∫⁻ s in Set.Ioi (T ω : ℝ), g ω s) ∂Q := lintegral_add_right _ hI2m
    _ = ∫⁻ ω, ENNReal.ofReal lam * runIntegral β (Shared.refl 0 (-z) X) τ ω ∂Q +
          ∫⁻ ω, payoffAt β (Shared.refl 0 (-z) X) τ ω ∂Q := by rw [hI2, hQA]
    _ ≤ _ := by rw [add_comm]; exact le_lintegral_add _ _

end Avram2004.Markov92562e40


