-- Prove2me | Definitions.hex_c9.hex_84.Def_Avram2004_EXL_U02
-- name    : Avram2004_EXL_U02
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:48:21.55714+00:00
-- url     : https://prove2.me/theorems/c9844493-2dd2-5ded-b25c-cc7d82109b19
-- title:
--   Spectrally negative Lévy library, unit 02
-- statement:
--   Unit 02 of the supporting library for the exit-problem results of Avram, Kyprianou and Pistorius (2004) on spectrally negative Lévy processes $X$. Together the units establish: the strong Markov property of $X$ at stopping times; the Wiener–Hopf factorisation, i.e. the joint law of the running supremum $S_{e_q}$ and the reflected value $S_{e_q}-X_{e_q}$ at an independent exponential time $e_q$; the Laplace exponent $\psi$ and its right inverse $\Phi(q)$; the existence and uniqueness of the $q$-scale function $W^{(q)}$ characterised by $\int_0^\infty e^{-\beta x}W^{(q)}(x)\,dx = 1/(\psi(\beta)-q)$ for $\beta>\Phi(q)$; and first-passage and reflected-exit times as stopping times.
--
--   This unit contains only definitions and auxiliary lemmas used by later results; it states no theorem of the paper by itself.
-- source:
--   Avram, Kyprianou, Pistorius (2004), Ann. Appl. Probab. 14(1), 215-238; https://arxiv.org/abs/math/0402034

import Definitions.hex_f3.hex_4f.Def_Avram2004_EXL_U01
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Filter Topology

namespace Avram2004.Markov92562e40

open Filter Topology

theorem measurable_joint_of_rc {Ω β : Type*} [MeasurableSpace Ω] [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [MeasurableSpace β] [BorelSpace β]
    (Y : ℝ≥0 → Ω → β) (hm : ∀ t, Measurable (Y t))
    (hrc : ∀ ω t, ContinuousWithinAt (fun r => Y r ω) (Set.Ici t) t) :
    Measurable (fun p : ℝ≥0 × Ω => Y p.1 p.2) := by
  have happ : ∀ n : ℕ, Measurable (fun p : ℝ≥0 × Ω => Y (dyad n Prod.fst p) p.2) := by
    intro n
    have hk : Measurable (fun p : ℝ≥0 × Ω => ⌈p.1 * 2 ^ n⌉₊) :=
      Nat.measurable_ceil.comp (measurable_fst.mul_const _)
    have hF : Measurable (fun z : ℕ × Ω => Y ((z.1 : ℝ≥0) / 2 ^ n) z.2) :=
      measurable_from_prod_countable_right fun j => by dsimp only; exact hm _
    exact hF.comp (hk.prodMk measurable_snd)
  refine measurable_of_tendsto_metrizable happ (tendsto_pi_nhds.2 fun p => ?_)
  exact (hrc p.2 p.1).tendsto.comp (tendsto_dyad Prod.fst p)

noncomputable def rterm (θ : ℝ) (s u : ℝ≥0) (f : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(θ * (f u - f s))))

noncomputable def rexpP (θ : ℝ) (s : ℝ≥0) (f : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ⨅ u : Set.Iic s, rterm θ s u f

noncomputable def rexpQ (θ : ℝ) (s : ℝ≥0) (f : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  min 1 (⨅ r : {r : ℚ // Real.toNNReal r ≤ s}, rterm θ s (Real.toNNReal r) f)

lemma rterm_self (θ : ℝ) (s : ℝ≥0) (f : ℝ≥0 → ℝ) : rterm θ s s f = 1 := by
  simp [rterm]

lemma measurable_rterm (θ : ℝ) (s u : ℝ≥0) : Measurable (rterm θ s u) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((measurable_const.mul ((measurable_pi_apply u).sub (measurable_pi_apply s))).neg))

lemma measurable_rexpQ (θ : ℝ) (s : ℝ≥0) : Measurable (rexpQ θ s) :=
  measurable_const.min (Measurable.iInf fun _ => measurable_rterm θ s _)

lemma rexpP_le_one (θ : ℝ) (s : ℝ≥0) (f : ℝ≥0 → ℝ) : rexpP θ s f ≤ 1 :=
  (iInf_le _ ⟨s, Set.mem_Iic.mpr le_rfl⟩).trans (rterm_self θ s f).le

lemma rexpP_eq_rexpQ (θ : ℝ) (s : ℝ≥0) (f : ℝ≥0 → ℝ)
    (hrc : ∀ t, ContinuousWithinAt f (Set.Ici t) t) : rexpP θ s f = rexpQ θ s f := by
  apply le_antisymm
  · exact le_min (rexpP_le_one θ s f) (le_iInf fun r => iInf_le (fun u : Set.Iic s => rterm θ s u f) ⟨Real.toNNReal r, r.2⟩)
  · refine le_iInf fun u => ?_
    rcases (Set.mem_Iic.mp u.2).eq_or_lt with h | h
    · rw [h, rterm_self]; exact min_le_left _ _
    · by_contra hcon
      push Not at hcon
      have hfin : rexpQ θ s f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
      have hlt : Real.exp (-(θ * (f u - f s))) < (rexpQ θ s f).toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal (Real.exp_pos _).le hfin).mp hcon
      have hrc' : ∀ t, ContinuousWithinAt (fun v => -Real.exp (-(θ * (f v - f s))))
          (Set.Ici t) t := fun t =>
        (((continuousWithinAt_const.mul ((hrc t).sub continuousWithinAt_const)).neg).rexp).neg
      obtain ⟨r, hrs, hr⟩ := exists_rat_hit _ hrc' (a := -(rexpQ θ s f).toReal)
        ⟨u, h, by linarith⟩
      have h1 : rexpQ θ s f ≤ rterm θ s (Real.toNNReal r) f :=
        (min_le_right _ _).trans (iInf_le (fun r : {r : ℚ // Real.toNNReal r ≤ s} =>
          rterm θ s (Real.toNNReal r) f) ⟨r, hrs.le⟩)
      have h2 : rterm θ s (Real.toNNReal r) f < rexpQ θ s f := by
        unfold rterm
        rw [ENNReal.ofReal_lt_iff_lt_toReal (Real.exp_pos _).le hfin]
        linarith
      exact absurd h1 (not_le.mpr h2)

theorem rexpP_rc (θ : ℝ) (f : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Set.Ici t) t)
    (v : ℝ≥0) : ContinuousWithinAt (fun w => rexpP θ w f) (Set.Ici v) v := by
  set g : ℝ≥0 → ℝ≥0∞ := fun u => ENNReal.ofReal (Real.exp (-(θ * f u))) with hg
  set A : ℝ≥0 → ℝ≥0∞ := fun w => ENNReal.ofReal (Real.exp (θ * f w)) with hA
  set B : ℝ≥0 → ℝ≥0∞ := fun w => ⨅ u : Set.Iic w, g u with hB
  have hsplit : ∀ w, rexpP θ w f = A w * B w := by
    intro w
    rw [hB, ENNReal.mul_iInf_of_ne (by simp [hA, Real.exp_pos]) ENNReal.ofReal_ne_top]
    refine iInf_congr fun u => ?_
    simp only [rterm, hA, hg]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have hAc : ContinuousWithinAt A (Set.Ici v) v :=
    ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
      ((continuousWithinAt_const.mul (hrc v)).rexp)
  have hgc : ContinuousWithinAt g (Set.Ici v) v :=
    ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
      ((continuousWithinAt_const.mul (hrc v)).neg.rexp)
  have hBle : ∀ w, v ≤ w → B w ≤ B v := fun w hw =>
    le_iInf fun u => iInf_le (fun u : Set.Iic w => g u) ⟨u, le_trans (Set.mem_Iic.mp u.2) hw⟩
  have hBv : B v ≤ g v := iInf_le (fun u : Set.Iic v => g u) ⟨v, Set.mem_Iic.mpr le_rfl⟩
  have hBc : ContinuousWithinAt B (Set.Ici v) v := by
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · obtain ⟨b', hb1, hb2⟩ := exists_between hb
      have hev : ∀ᶠ u in 𝓝[≥] v, b' < g u :=
        hgc.eventually (lt_mem_nhds (lt_of_lt_of_le hb2 hBv))
      obtain ⟨w, hw, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hev
      have hmem : Set.Ico v w ∈ 𝓝[≥] v := Ico_mem_nhdsGE hw
      filter_upwards [hmem] with w' hw'
      refine lt_of_lt_of_le hb1 (le_iInf fun u => ?_)
      by_cases huv : (u : ℝ≥0) ≤ v
      · exact le_trans hb2.le (iInf_le (fun u : Set.Iic v => g u) ⟨u, huv⟩)
      · exact (hsub ⟨(not_le.mp huv).le, lt_of_le_of_lt (Set.mem_Iic.mp u.2) hw'.2⟩).le
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact lt_of_le_of_lt (hBle w hw) hb
  have hB1 : B v ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBv
  have h := ENNReal.Tendsto.mul hAc (Or.inr hB1) hBc (Or.inr ENNReal.ofReal_ne_top)
  simp only [ContinuousWithinAt]
  simp_rw [hsplit]
  exact h

noncomputable def rexpJ (θ : ℝ) {α : Type*} (τ : α → ℝ≥0) (π : α → ℝ≥0 → ℝ) (z : α) : ℝ≥0∞ :=
  limsup (fun n => rexpQ θ (dyad n τ z) (π z)) atTop

lemma measurable_rexpJ (θ : ℝ) {α : Type*} [MeasurableSpace α] {τ : α → ℝ≥0}
    {π : α → ℝ≥0 → ℝ} (hτ : Measurable τ) (hπ : Measurable π) : Measurable (rexpJ θ τ π) := by
  show Measurable (fun z => limsup (fun n => rexpQ θ (dyad n τ z) (π z)) atTop)
  refine Measurable.limsup (f := fun n z => rexpQ θ (dyad n τ z) (π z)) fun n => ?_
  have hk : Measurable (fun z => ⌈τ z * 2 ^ n⌉₊) := Nat.measurable_ceil.comp (hτ.mul_const _)
  have hF : Measurable (fun p : ℕ × (ℝ≥0 → ℝ) => rexpQ θ ((p.1 : ℝ≥0) / 2 ^ n) p.2) :=
    measurable_from_prod_countable_right fun j => by dsimp only; exact measurable_rexpQ θ _
  have heq : (fun z => rexpQ θ (dyad n τ z) (π z)) =
      (fun p : ℕ × (ℝ≥0 → ℝ) => rexpQ θ ((p.1 : ℝ≥0) / 2 ^ n) p.2) ∘
        (fun z => (⌈τ z * 2 ^ n⌉₊, π z)) := by
    funext z; simp only [Function.comp, dyad]
  rw [heq]
  exact hF.comp (hk.prodMk hπ)

lemma rexpJ_eq (θ : ℝ) {α : Type*} (τ : α → ℝ≥0) (π : α → ℝ≥0 → ℝ) (z : α)
    (hrc : ∀ t, ContinuousWithinAt (π z) (Set.Ici t) t) :
    rexpJ θ τ π z = rexpP θ (τ z) (π z) := by
  have h : Tendsto (fun n => rexpQ θ (dyad n τ z) (π z)) atTop (𝓝 (rexpP θ (τ z) (π z))) := by
    have h1 := (rexpP_rc θ (π z) hrc (τ z)).tendsto.comp (tendsto_dyad τ z)
    refine h1.congr fun n => ?_
    exact rexpP_eq_rexpQ θ _ (π z) hrc
  exact h.limsup_eq

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

lemma rexp_split {f : ℝ≥0 → ℝ} {τ t : ℝ≥0} {θ : ℝ} (hθ : 0 ≤ θ) (hτt : τ ≤ t)
    (hbefore : ∀ u, u < τ → f u ≤ f τ) :
    rexpP θ t f = rexpP θ (t - τ) (fun v => f (τ + v) - f τ) := by
  have hterm : ∀ v, rterm θ (t - τ) v (fun v => f (τ + v) - f τ) = rterm θ t (τ + v) f := by
    intro v
    simp only [rterm]
    rw [add_tsub_cancel_of_le hτt]
    congr 3
    ring
  apply le_antisymm
  · refine le_iInf fun v => ?_
    rw [hterm]
    have hv : τ + (v : ℝ≥0) ≤ t := by
      have h1 := add_le_add (le_refl τ) (Set.mem_Iic.mp v.2)
      rwa [add_tsub_cancel_of_le hτt] at h1
    exact iInf_le (fun u : Set.Iic t => rterm θ t u f) ⟨τ + v, hv⟩
  · refine le_iInf fun u => ?_
    by_cases hu : τ ≤ (u : ℝ≥0)
    · have hv : (u : ℝ≥0) - τ ≤ t - τ := tsub_le_tsub_right (Set.mem_Iic.mp u.2) τ
      calc rexpP θ (t - τ) (fun v => f (τ + v) - f τ)
          ≤ rterm θ (t - τ) ((u : ℝ≥0) - τ) (fun v => f (τ + v) - f τ) :=
            iInf_le (fun v : Set.Iic (t - τ) => rterm θ (t - τ) v _) ⟨_, hv⟩
        _ = rterm θ t u f := by rw [hterm, add_tsub_cancel_of_le hu]
    · push Not at hu
      calc rexpP θ (t - τ) (fun v => f (τ + v) - f τ)
          ≤ rterm θ (t - τ) 0 (fun v => f (τ + v) - f τ) :=
            iInf_le (fun v : Set.Iic (t - τ) => rterm θ (t - τ) v _) ⟨0, by simp⟩
        _ = rterm θ t τ f := by rw [hterm, add_zero]
        _ ≤ rterm θ t u f := by
          unfold rterm
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have h1 := mul_le_mul_of_nonneg_left (hbefore u hu) hθ
          linarith

theorem wh_split {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {x θ : ℝ} (hx : 0 ≤ x) (hθ : 0 ≤ θ) {t T : ℝ≥0} (htT : t ≤ T) :
    ∫⁻ ω in {ω | hitT X x T ω < t}, rexpP θ t (fun u => X u ω) ∂P =
      ∫⁻ ω in {ω | hitT X x T ω < t},
        (∫⁻ ω', rexpP θ (t - hitT X x T ω) (fun u => X u ω') ∂P) ∂P := by
  have hXL := hX.isSNLevy
  have hXp : Measurable (fun ω (u : ℝ≥0) => X u ω) :=
    measurable_pi_lambda _ fun u => hXL.measurable u
  have hτ : Measurable (hitT X x T) := measurable_hitT 𝓕 hX x T
  have hZ := measurable_post hXL _ hτ
  have hAm : MeasurableSet {ω | hitT X x T ω < t} :=
    𝓕.le _ _ (measurableSet_hitT_lt 𝓕 hX x T t)
  have hAst : ∀ s : ℝ≥0, MeasurableSet[𝓕 s]
      ({ω | hitT X x T ω < t} ∩ {ω | hitT X x T ω ≤ s}) := by
    intro s
    by_cases hs : t ≤ s
    · exact (𝓕.mono hs _ (measurableSet_hitT_lt 𝓕 hX x T t)).inter
        (measurableSet_hitT_le 𝓕 hX x T s)
    · push Not at hs
      have heq : {ω | hitT X x T ω < t} ∩ {ω | hitT X x T ω ≤ s} = {ω | hitT X x T ω ≤ s} := by
        ext ω
        exact ⟨fun h => h.2, fun h => ⟨lt_of_le_of_lt h hs, h⟩⟩
      rw [heq]
      exact measurableSet_hitT_le 𝓕 hX x T s
  have hGm : Measurable (rexpJ θ (fun z : ℝ≥0 × (ℝ≥0 → ℝ) => t - z.1) Prod.snd) :=
    measurable_rexpJ θ (measurable_const.sub measurable_fst) measurable_snd
  have hpath : ∀ ω ∈ {ω | hitT X x T ω < t}, rexpP θ t (fun u => X u ω) =
      rexpJ θ (fun z : ℝ≥0 × (ℝ≥0 → ℝ) => t - z.1) Prod.snd
        (hitT X x T ω, fun u => X (hitT X x T ω + u) ω - X (hitT X x T ω) ω) := by
    intro ω hω
    have hω' : hitT X x T ω < t := hω
    have hex : ∃ u, u < T ∧ x < X u ω := by
      rcases (hitT_lt_iff X x T ω t).mp hω' with h | ⟨u, hu, hxu⟩
      · exact absurd htT (not_le.mpr h)
      · exact ⟨u, lt_of_lt_of_le hu htT, hxu⟩
    have hcr := creep_hitT hXL hx T ω hex
    rw [rexpJ_eq θ _ _ _ (post_rc hXL _ ω)]
    refine rexp_split hθ hω'.le fun u hu => ?_
    rw [hcr]
    exact le_of_lt_hitT X x T ω u hu
  calc ∫⁻ ω in {ω | hitT X x T ω < t}, rexpP θ t (fun u => X u ω) ∂P
      = ∫⁻ ω in {ω | hitT X x T ω < t}, rexpJ θ (fun z : ℝ≥0 × (ℝ≥0 → ℝ) => t - z.1) Prod.snd
          (hitT X x T ω, fun u => X (hitT X x T ω + u) ω - X (hitT X x T ω) ω) ∂P :=
        setLIntegral_congr_fun hAm hpath
    _ = ∫⁻ z, rexpJ θ (fun z : ℝ≥0 × (ℝ≥0 → ℝ) => t - z.1) Prod.snd z
          ∂((P.restrict {ω | hitT X x T ω < t}).map
            (fun ω => (hitT X x T ω, fun u => X (hitT X x T ω + u) ω - X (hitT X x T ω) ω))) := by
        rw [lintegral_map hGm (hτ.prodMk hZ)]
    _ = ∫⁻ z, rexpJ θ (fun z : ℝ≥0 × (ℝ≥0 → ℝ) => t - z.1) Prod.snd z
          ∂(((P.restrict {ω | hitT X x T ω < t}).map (hitT X x T)).prod
            (P.map (fun ω (u : ℝ≥0) => X u ω))) := by
        rw [strongMarkov_joint 𝓕 P X hX _ hτ _ hAm hAst]
    _ = ∫⁻ s, ∫⁻ f, rexpJ θ (fun z : ℝ≥0 × (ℝ≥0 → ℝ) => t - z.1) Prod.snd (s, f)
          ∂(P.map (fun ω (u : ℝ≥0) => X u ω))
          ∂((P.restrict {ω | hitT X x T ω < t}).map (hitT X x T)) :=
        lintegral_prod _ hGm.aemeasurable
    _ = ∫⁻ ω in {ω | hitT X x T ω < t}, ∫⁻ f, rexpJ θ (fun z : ℝ≥0 × (ℝ≥0 → ℝ) => t - z.1)
          Prod.snd (hitT X x T ω, f) ∂(P.map (fun ω (u : ℝ≥0) => X u ω)) ∂P :=
        lintegral_map hGm.lintegral_prod_right' hτ
    _ = ∫⁻ ω in {ω | hitT X x T ω < t},
          (∫⁻ ω', rexpP θ (t - hitT X x T ω) (fun u => X u ω') ∂P) ∂P := by
        refine lintegral_congr fun ω => ?_
        have hmf : Measurable (fun f : ℝ≥0 → ℝ => rexpJ θ (fun z : ℝ≥0 × (ℝ≥0 → ℝ) => t - z.1)
            Prod.snd (hitT X x T ω, f)) := hGm.comp measurable_prodMk_left
        rw [lintegral_map hmf hXp]
        exact lintegral_congr fun ω' => rexpJ_eq θ _ _ _ (hXL.right_continuous ω')

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

open Filter Topology

lemma measurable_rexpMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevy P X) (θ : ℝ) :
    Measurable (fun s : ℝ≥0 => ∫⁻ ω, rexpP θ s (fun u => X u ω) ∂P) := by
  have hXp : Measurable (fun ω (u : ℝ≥0) => X u ω) :=
    measurable_pi_lambda _ fun u => hX.measurable u
  have hG : Measurable (rexpJ θ (fun z : ℝ≥0 × Ω => z.1) (fun z => fun u => X u z.2)) :=
    measurable_rexpJ θ measurable_fst (hXp.comp measurable_snd)
  have h := hG.lintegral_prod_right' (ν := P)
  have heq : (fun s : ℝ≥0 => ∫⁻ ω, rexpP θ s (fun u => X u ω) ∂P) =
      fun s => ∫⁻ ω, rexpJ θ (fun z : ℝ≥0 × Ω => z.1) (fun z => fun u => X u z.2) (s, ω) ∂P :=
    funext fun s => lintegral_congr fun ω =>
      (rexpJ_eq θ (fun z : ℝ≥0 × Ω => z.1) (fun z => fun u => X u z.2) (s, ω)
        (hX.right_continuous ω)).symm
  rw [heq]
  exact h

lemma measurable_expWeight (q : ℝ) : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-(q * t)))) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg)

lemma shift_lintegral (F : ℝ≥0 → ℝ≥0∞) (hF : Measurable F) (q : ℝ) (p : ℝ≥0) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(q * t))) *
        (if p < Real.toNNReal t then F (Real.toNNReal t - p) else 0) =
      ENNReal.ofReal (Real.exp (-(q * p))) *
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(q * s))) * F (Real.toNNReal s) := by
  set g : ℝ → ℝ≥0∞ := (Set.Ioi (p : ℝ)).indicator
    (fun t => ENNReal.ofReal (Real.exp (-(q * t))) * F (Real.toNNReal t - p)) with hg
  have h1 : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(q * t))) *
        (if p < Real.toNNReal t then F (Real.toNNReal t - p) else 0) = ∫⁻ t, g t := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t => ?_
    simp only [hg, Set.indicator, Set.mem_Ioi]
    by_cases ht : (p : ℝ) < t
    · have ht0 : (0 : ℝ) < t := lt_of_le_of_lt p.2 ht
      have hpt : p < Real.toNNReal t := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht0.le]; exact ht
      simp [ht, ht0, hpt]
    · have hpt : ¬ p < Real.toNNReal t := by
        intro h
        apply ht
        rcases le_or_gt t 0 with h0 | h0
        · rw [Real.toNNReal_of_nonpos h0] at h
          exact absurd h (by simp)
        · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h0.le] at h
          exact h
      simp [ht, hpt]
  have h2 : ∫⁻ t, g t = ∫⁻ s, g (s + p) := (lintegral_add_right_eq_self g (p : ℝ)).symm
  have h3 : ∀ s, g (s + p) = ENNReal.ofReal (Real.exp (-(q * p))) *
      (Set.Ioi (0 : ℝ)).indicator
        (fun s => ENNReal.ofReal (Real.exp (-(q * s))) * F (Real.toNNReal s)) s := by
    intro s
    simp only [hg, Set.indicator, Set.mem_Ioi]
    by_cases hs : (0 : ℝ) < s
    · have hsp : (p : ℝ) < s + p := by linarith
      have hsub : Real.toNNReal (s + p) - p = Real.toNNReal s := by
        rw [show s + (p : ℝ) = ((Real.toNNReal s + p : ℝ≥0) : ℝ) by
          push_cast [Real.coe_toNNReal _ hs.le]; ring, Real.toNNReal_coe, add_tsub_cancel_right]
      rw [if_pos hsp, if_pos hs, hsub, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      congr 3
      ring
    · have hsp : ¬ (p : ℝ) < s + p := by linarith
      rw [if_neg hsp, if_neg hs, mul_zero]
  rw [h1, h2]
  simp_rw [h3]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_Ioi]

theorem wh_resolvent {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {x θ : ℝ} (hx : 0 ≤ x) (hθ : 0 ≤ θ) (q : ℝ) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(q * t))) *
        ∫⁻ ω in {ω | ∃ u, u < Real.toNNReal t ∧ x < X u ω},
          rexpP θ (Real.toNNReal t) (fun u => X u ω) ∂P =
      (∫⁻ ω in {ω | ∃ u, x < X u ω}, expPass X q x ω ∂P) *
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(q * s))) *
          ∫⁻ ω, rexpP θ (Real.toNNReal s) (fun u => X u ω) ∂P := by
  have hXL := hX.isSNLevy
  have hXp : Measurable (fun ω (u : ℝ≥0) => X u ω) :=
    measurable_pi_lambda _ fun u => hXL.measurable u
  set F : ℝ≥0 → ℝ≥0∞ := fun s => ∫⁻ ω, rexpP θ s (fun u => X u ω) ∂P with hFdef
  have hF : Measurable F := measurable_rexpMean hXL θ
  have hpm : Measurable (pass X x) := measurable_pass hXL x
  have hEm : MeasurableSet {ω | ∃ u, x < X u ω} := by
    have : {ω | ∃ u, x < X u ω} = {ω | (fun u => X u ω) ∈ exceedSet x} := by
      ext ω
      exact (mem_exceedSet_iff _ (hXL.right_continuous ω) x).symm
    rw [this]
    exact hXp (measurableSet_exceedSet x)
  set k : ℝ → Ω → ℝ≥0∞ := fun t ω =>
    if pass X x ω < Real.toNNReal t then F (Real.toNNReal t - pass X x ω) else 0 with hk
  have hkm : Measurable (Function.uncurry fun t ω => ENNReal.ofReal (Real.exp (-(q * t))) * k t ω) := by
    refine ((measurable_expWeight q).comp measurable_fst).mul ?_
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt (hpm.comp measurable_snd) (measurable_real_toNNReal.comp measurable_fst)
    · exact hF.comp ((measurable_real_toNNReal.comp measurable_fst).sub (hpm.comp measurable_snd))
  have hstep : ∀ t : ℝ, ∫⁻ ω in {ω | ∃ u, u < Real.toNNReal t ∧ x < X u ω},
      rexpP θ (Real.toNNReal t) (fun u => X u ω) ∂P = ∫⁻ ω in {ω | ∃ u, x < X u ω}, k t ω ∂P := by
    intro t
    set t' := Real.toNNReal t
    have hA : {ω | ∃ u, u < t' ∧ x < X u ω} = {ω | hitT X x t' ω < t'} := by
      ext ω
      simp only [Set.mem_setOf_eq, hitT_lt_iff, lt_irrefl, false_or]
    have hAm : MeasurableSet {ω | hitT X x t' ω < t'} :=
      𝓕.le _ _ (measurableSet_hitT_lt 𝓕 hX x t' t')
    rw [hA, wh_split 𝓕 P X hX hx hθ le_rfl, ← lintegral_indicator hAm, ← lintegral_indicator hEm]
    refine lintegral_congr fun ω => ?_
    by_cases hω : hitT X x t' ω < t'
    · have hex : ∃ u, u < t' ∧ x < X u ω := (hitT_lt_iff X x t' ω t').mp hω |>.resolve_left (lt_irrefl _)
      have heq := hitT_eq X x t' ω hex
      obtain ⟨u, hu, hxu⟩ := hex
      have hpass : pass X x ω < t' :=
        lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) hxu) hu
      rw [Set.indicator_of_mem (show ω ∈ {ω | hitT X x t' ω < t'} from hω),
        Set.indicator_of_mem (show ω ∈ {ω | ∃ u, x < X u ω} from ⟨u, hxu⟩)]
      have hp : hitT X x t' ω = pass X x ω := heq
      show F (t' - hitT X x t' ω) = if pass X x ω < t' then F (t' - pass X x ω) else 0
      rw [hp, if_pos (hp ▸ hω)]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | hitT X x t' ω < t'} from hω)]
      by_cases hE : ω ∈ {ω | ∃ u, x < X u ω}
      · rw [Set.indicator_of_mem hE]
        simp only [hk]
        rw [if_neg]
        intro hlt
        apply hω
        obtain ⟨u, hu, hxu⟩ := (csInf_lt_iff (OrderBot.bddBelow _) hE).mp hlt
        exact (hitT_lt_iff X x t' ω t').mpr (Or.inr ⟨u, hxu, hu⟩)
      · rw [Set.indicator_of_notMem hE]
  calc ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(q * t))) *
        ∫⁻ ω in {ω | ∃ u, u < Real.toNNReal t ∧ x < X u ω},
          rexpP θ (Real.toNNReal t) (fun u => X u ω) ∂P
      = ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ ω in {ω | ∃ u, x < X u ω},
          ENNReal.ofReal (Real.exp (-(q * t))) * k t ω ∂P := by
        refine lintegral_congr fun t => ?_
        rw [hstep t, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ ω in {ω | ∃ u, x < X u ω}, (∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(q * t))) * k t ω) ∂P :=
        lintegral_lintegral_swap hkm.aemeasurable
    _ = ∫⁻ ω in {ω | ∃ u, x < X u ω}, expPass X q x ω *
          (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(q * s))) * F (Real.toNNReal s)) ∂P := by
        refine lintegral_congr fun ω => ?_
        exact shift_lintegral F hF q (pass X x ω)
    _ = _ := lintegral_mul_const _ (measurable_expPass hXL q x)

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

open Filter Topology

theorem bddAbove_of_cadlag (f : ℝ≥0 → ℝ) (hrc : ∀ s, ContinuousWithinAt f (Set.Ici s) s)
    (hll : ∀ s : ℝ≥0, 0 < s → ∃ l : ℝ, Tendsto f (𝓝[<] s) (𝓝 l)) (t : ℝ≥0) :
    BddAbove (f '' Set.Iic t) := by
  have hloc : ∀ s : ℝ≥0, ∃ C : ℝ, {u | f u < C} ∈ 𝓝 s := by
    intro s
    by_cases hpos' : 0 < s
    swap
    · have h0 : s = 0 := le_antisymm (not_lt.mp hpos') (by simp)
      refine ⟨f s + 1, ?_⟩
      have hR : ∀ᶠ u in 𝓝[≥] s, f u < f s + 1 := (hrc s).eventually (gt_mem_nhds (by linarith))
      have hL : ∀ᶠ u in 𝓝[<] s, f u < f s + 1 := by
        have hE : Set.Iio s = ∅ := by
          rw [h0]; ext u; simp
        rw [hE, nhdsWithin_empty]
        exact Filter.eventually_bot
      rw [← nhdsLT_sup_nhdsGE s]
      exact Filter.mem_sup.mpr ⟨hL, hR⟩
    · obtain ⟨l, hl⟩ := hll s hpos'
      refine ⟨max (f s) l + 1, ?_⟩
      have hR : ∀ᶠ u in 𝓝[≥] s, f u < max (f s) l + 1 :=
        (hrc s).eventually (gt_mem_nhds (by have := le_max_left (f s) l; linarith))
      have hL : ∀ᶠ u in 𝓝[<] s, f u < max (f s) l + 1 :=
        hl.eventually (gt_mem_nhds (by have := le_max_right (f s) l; linarith))
      rw [← nhdsLT_sup_nhdsGE s]
      exact Filter.mem_sup.mpr ⟨hL, hR⟩
  choose C hC using hloc
  have hK : IsCompact (Set.Iic t) := by
    rw [show Set.Iic t = Set.Icc 0 t by ext; simp]
    exact isCompact_Icc
  obtain ⟨T, -, hcov⟩ := hK.elim_nhds_subcover (fun s => {u | f u < C s})
    (fun s _ => hC s)
  refine ⟨∑ s ∈ T, |C s|, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨s, hs, hus⟩ := Set.mem_iUnion₂.mp (hcov hu)
  have h1 : f u < C s := hus
  have h2 : C s ≤ ∑ s ∈ T, |C s| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) hs)
  linarith

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

open Filter Topology

lemma exceed_before (f : ℝ≥0 → ℝ) (h0 : f 0 = 0)
    (hll : ∀ s : ℝ≥0, 0 < s → ∃ l : ℝ, Tendsto f (𝓝[<] s) (𝓝 l))
    (hnj : ∀ s : ℝ≥0, 0 < s → f s ≤ Function.leftLim f s) {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) :
    (∃ u, u < t ∧ x < f u) ↔ (∃ u, u ≤ t ∧ x < f u) := by
  constructor
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu.le, h⟩
  · rintro ⟨u, hu, h⟩
    rcases hu.lt_or_eq with hlt | heq
    · exact ⟨u, hlt, h⟩
    · subst heq
      have hpos : 0 < u := pos_iff_ne_zero.mpr (by rintro rfl; rw [h0] at h; linarith)
      obtain ⟨l, hl⟩ := hll u hpos
      haveI : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
      have hL : Function.leftLim f u = l := leftLim_eq_of_tendsto hl
      have hxl : x < l := lt_of_lt_of_le h (hL ▸ hnj u hpos)
      have hev : ∀ᶠ v in 𝓝[<] u, x < f v := hl.eventually (lt_mem_nhds hxl)
      obtain ⟨v, hv1, hv2⟩ := (hev.and eventually_mem_nhdsWithin).exists
      exact ⟨v, hv2, hv1⟩

lemma rexpP_eq_sup {θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ≥0) (f : ℝ≥0 → ℝ)
    (hb : BddAbove (f '' Set.Iic t)) :
    rexpP θ t f = ENNReal.ofReal (Real.exp (-(θ * (sSup (f '' Set.Iic t) - f t)))) := by
  set g : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-(θ * (y - f t)))) with hgdef
  have hg : Antitone g := by
    intro a b hab
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have := mul_le_mul_of_nonneg_left (show a - f t ≤ b - f t by linarith) hθ
    linarith
  have hgc : Continuous g :=
    ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_id.sub continuous_const)).neg))
  have hne : (f '' Set.Iic t).Nonempty := ⟨f t, t, Set.mem_Iic.mpr le_rfl, rfl⟩
  show (⨅ u : Set.Iic t, rterm θ t u f) = g (sSup (f '' Set.Iic t))
  rw [Antitone.map_csSup_of_continuousAt hgc.continuousAt hg hne hb, Set.image_image, sInf_image']
  rfl

lemma layer_cake_exp {θ : ℝ} (hθ : 0 ≤ θ) {S : ℝ} (hS : 0 ≤ S) :
    1 + ∫⁻ x in Set.Ioi (0 : ℝ),
        (Set.Iio S).indicator (fun x => ENNReal.ofReal (θ * Real.exp (θ * x))) x =
      ENNReal.ofReal (Real.exp (θ * S)) := by
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    show Set.Iio S ∩ Set.Ioi 0 = Set.Ioo 0 S by ext; simp [and_comm],
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hd : ∀ x ∈ Set.uIcc 0 S, HasDerivAt (fun x => Real.exp (θ * x)) (θ * Real.exp (θ * x)) x := by
    intro x _
    have := ((hasDerivAt_id' x).const_mul θ).exp
    convert this using 1
    ring
  have hcont : Continuous (fun x => θ * Real.exp (θ * x)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hii : IntervalIntegrable (fun x => θ * Real.exp (θ * x)) MeasureTheory.volume 0 S :=
    hcont.intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii
  rw [intervalIntegral.integral_of_le hS] at hftc
  have hint : IntegrableOn (fun x => θ * Real.exp (θ * x)) (Set.Ioc 0 S) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hS).mp hii
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x => mul_nonneg hθ (Real.exp_pos _).le), hftc]
  simp only [mul_zero, Real.exp_zero]
  have h1 : 1 ≤ Real.exp (θ * S) := Real.one_le_exp (mul_nonneg hθ hS)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]
  congr 1
  ring

lemma path_identity (f : ℝ≥0 → ℝ) (h0 : f 0 = 0) (hrc : ∀ s, ContinuousWithinAt f (Set.Ici s) s)
    (hll : ∀ s : ℝ≥0, 0 < s → ∃ l : ℝ, Tendsto f (𝓝[<] s) (𝓝 l))
    (hnj : ∀ s : ℝ≥0, 0 < s → f s ≤ Function.leftLim f s) {θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ≥0) :
    ENNReal.ofReal (Real.exp (θ * f t)) = rexpP θ t f +
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (θ * Real.exp (θ * x)) *
        ({x : ℝ | ∃ u, u < t ∧ x < f u}.indicator (fun _ => rexpP θ t f) x) := by
  have hb := bddAbove_of_cadlag f hrc hll t
  set S := sSup (f '' Set.Iic t) with hSdef
  have hne : (f '' Set.Iic t).Nonempty := ⟨f t, t, Set.mem_Iic.mpr le_rfl, rfl⟩
  have hS0 : 0 ≤ S := le_csSup hb ⟨0, Set.mem_Iic.mpr (by simp), h0⟩
  have hR : rexpP θ t f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (rexpP_le_one θ t f)
  calc ENNReal.ofReal (Real.exp (θ * f t))
      = rexpP θ t f * ENNReal.ofReal (Real.exp (θ * S)) := by
        rw [rexpP_eq_sup hθ t f hb, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring
    _ = rexpP θ t f * (1 + ∫⁻ x in Set.Ioi (0 : ℝ),
          (Set.Iio S).indicator (fun x => ENNReal.ofReal (θ * Real.exp (θ * x))) x) := by
        rw [layer_cake_exp hθ hS0]
    _ = rexpP θ t f + ∫⁻ x in Set.Ioi (0 : ℝ), rexpP θ t f *
          (Set.Iio S).indicator (fun x => ENNReal.ofReal (θ * Real.exp (θ * x))) x := by
        rw [mul_add, mul_one, lintegral_const_mul' _ _ hR]
    _ = _ := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hx0 : 0 ≤ x := le_of_lt hx
        have hiff : (∃ u, u < t ∧ x < f u) ↔ x < S := by
          rw [exceed_before f h0 hll hnj hx0 t, hSdef, lt_csSup_iff hb hne]
          constructor
          · rintro ⟨u, hu, h⟩
            exact ⟨f u, ⟨u, Set.mem_Iic.mpr hu, rfl⟩, h⟩
          · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
            exact ⟨u, Set.mem_Iic.mp hu, h⟩
        by_cases hxS : x < S
        · rw [Set.indicator_of_mem (show x ∈ Set.Iio S from hxS),
            Set.indicator_of_mem (show x ∈ {x : ℝ | ∃ u, u < t ∧ x < f u} from hiff.mpr hxS)]
          ring
        · rw [Set.indicator_of_notMem (show x ∉ Set.Iio S from hxS),
            Set.indicator_of_notMem (show x ∉ {x : ℝ | ∃ u, u < t ∧ x < f u} from
              fun h => hxS (hiff.mp h))]
          simp

theorem wh_identity {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {θ : ℝ} (hθ : 0 ≤ θ) {q : ℝ} (hq : 0 < q) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(q * t))) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X (Real.toNNReal t) ω)) ∂P =
      (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(q * s))) *
          ∫⁻ ω, rexpP θ (Real.toNNReal s) (fun u => X u ω) ∂P) *
        (1 + ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (θ * Real.exp (θ * x)) *
          ∫⁻ ω in {ω | ∃ u, x < X u ω}, expPass X q x ω ∂P) := by
  have hXL := hX.isSNLevy
  have hXp : Measurable (fun ω (u : ℝ≥0) => X u ω) :=
    measurable_pi_lambda _ fun u => hXL.measurable u
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (-(q * t))) with hw
  set c : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (θ * Real.exp (θ * x)) with hc
  set R : ℝ → Ω → ℝ≥0∞ := fun t ω => rexpP θ (Real.toNNReal t) (fun u => X u ω) with hRdef
  have hcm : Measurable c :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
  set Z : Set ((ℝ × ℝ) × Ω) := {z | ∃ u, u < Real.toNNReal z.1.1 ∧ z.1.2 < X u z.2} with hZ
  have hZm : MeasurableSet Z := by
    have : Z = ⋃ r : ℚ, {z : (ℝ × ℝ) × Ω |
        Real.toNNReal r < Real.toNNReal z.1.1 ∧ z.1.2 < X (Real.toNNReal r) z.2} := by
      ext z
      simp only [hZ, Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · intro h
        exact exists_rat_hit (fun u => X u z.2) (hXL.right_continuous z.2) h
      · rintro ⟨r, h1, h2⟩
        exact ⟨_, h1, h2⟩
    rw [this]
    refine MeasurableSet.iUnion fun r => ?_
    exact (measurableSet_lt measurable_const
      (measurable_real_toNNReal.comp (measurable_fst.comp measurable_fst))).inter
      (measurableSet_lt (measurable_snd.comp measurable_fst) ((hXL.measurable _).comp measurable_snd))
  have hRj : Measurable (fun z : (ℝ × ℝ) × Ω => R z.1.1 z.2) := by
    have h := measurable_rexpJ θ (τ := fun z : (ℝ × ℝ) × Ω => Real.toNNReal z.1.1)
      (π := fun z => fun u => X u z.2)
      (measurable_real_toNNReal.comp (measurable_fst.comp measurable_fst)) (hXp.comp measurable_snd)
    have heq : (fun z : (ℝ × ℝ) × Ω => R z.1.1 z.2) =
        rexpJ θ (fun z : (ℝ × ℝ) × Ω => Real.toNNReal z.1.1) (fun z => fun u => X u z.2) :=
      funext fun z => (rexpJ_eq θ (fun z : (ℝ × ℝ) × Ω => Real.toNNReal z.1.1)
        (fun z => fun u => X u z.2) z (hXL.right_continuous z.2)).symm
    rw [heq]
    exact h
  have hRt : ∀ t, Measurable (R t) := fun t =>
    hRj.comp (show Measurable fun ω : Ω => (((t, (0 : ℝ)) : ℝ × ℝ), ω) from
      measurable_const.prodMk measurable_id)
  set K : (ℝ × ℝ) × Ω → ℝ≥0∞ := Z.indicator (fun z => R z.1.1 z.2) with hK
  have hKm : Measurable K := hRj.indicator hZm
  have hKx : ∀ t x ω, K ((t, x), ω) =
      ({x' : ℝ | ∃ u, u < Real.toNNReal t ∧ x' < X u ω}).indicator (fun _ => R t ω) x :=
    fun t x ω => rfl
  have hKA : ∀ t x, ∫⁻ ω, K ((t, x), ω) ∂P =
      ∫⁻ ω in {ω | ∃ u, u < Real.toNNReal t ∧ x < X u ω}, R t ω ∂P := by
    intro t x
    have hm : MeasurableSet {ω | ∃ u, u < Real.toNNReal t ∧ x < X u ω} :=
      (show Measurable fun ω : Ω => (((t, x) : ℝ × ℝ), ω) from
        measurable_const.prodMk measurable_id) hZm
    rw [← lintegral_indicator hm]
    rfl
  have hstep : ∀ t : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X (Real.toNNReal t) ω)) ∂P =
      ∫⁻ ω, R t ω ∂P + ∫⁻ x in Set.Ioi (0 : ℝ), c x * ∫⁻ ω, K ((t, x), ω) ∂P := by
    intro t
    have hpw : ∀ ω, ENNReal.ofReal (Real.exp (θ * X (Real.toNNReal t) ω)) =
        R t ω + ∫⁻ x in Set.Ioi (0 : ℝ), c x * K ((t, x), ω) := by
      intro ω
      simp_rw [hKx]
      exact path_identity (fun u => X u ω) (hXL.start_zero ω) (hXL.right_continuous ω)
        (hXL.left_limits ω) (hXL.no_positive_jumps ω) hθ (Real.toNNReal t)
    rw [lintegral_congr hpw, lintegral_add_left (hRt t)]
    congr 1
    have hmeas : Measurable (Function.uncurry fun (ω : Ω) (x : ℝ) => c x * K ((t, x), ω)) :=
      (hcm.comp measurable_snd).mul (hKm.comp
        ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hG : Measurable fun z : ℝ × ℝ => ∫⁻ ω, K (z, ω) ∂P := hKm.lintegral_prod_right'
  have hρm : Measurable fun t : ℝ => w t * ∫⁻ ω, R t ω ∂P :=
    (measurable_expWeight q).mul ((measurable_rexpMean hXL θ).comp measurable_real_toNNReal)
  have hjoint : Measurable (Function.uncurry fun (t x : ℝ) => w t * (c x * ∫⁻ ω, K ((t, x), ω) ∂P)) :=
    ((measurable_expWeight q).comp measurable_fst).mul ((hcm.comp measurable_snd).mul hG)
  set ρ := ∫⁻ s in Set.Ioi (0 : ℝ), w s * ∫⁻ ω, R s ω ∂P with hρdef
  have hρ : ρ ≠ ⊤ := by
    have hle : ρ ≤ ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-q * s)) := by
      refine lintegral_mono fun s => ?_
      have h1 : ∫⁻ ω, R s ω ∂P ≤ 1 := by
        calc ∫⁻ ω, R s ω ∂P ≤ ∫⁻ _, 1 ∂P := lintegral_mono fun ω => rexpP_le_one _ _ _
          _ = 1 := by simp
      calc w s * ∫⁻ ω, R s ω ∂P ≤ w s * 1 := by gcongr
        _ = ENNReal.ofReal (Real.exp (-q * s)) := by rw [mul_one, hw, neg_mul]
    exact ne_top_of_le_ne_top (exp_neg_integrableOn_Ioi 0 hq).lintegral_lt_top.ne hle
  calc ∫⁻ t in Set.Ioi (0 : ℝ), w t * ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X (Real.toNNReal t) ω)) ∂P
      = ∫⁻ t in Set.Ioi (0 : ℝ), (w t * ∫⁻ ω, R t ω ∂P +
          ∫⁻ x in Set.Ioi (0 : ℝ), w t * (c x * ∫⁻ ω, K ((t, x), ω) ∂P)) := by
        refine lintegral_congr fun t => ?_
        rw [hstep t, mul_add, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ρ + ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x in Set.Ioi (0 : ℝ),
          w t * (c x * ∫⁻ ω, K ((t, x), ω) ∂P) := lintegral_add_left hρm _
    _ = ρ + ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ),
          w t * (c x * ∫⁻ ω, K ((t, x), ω) ∂P) := by
        rw [lintegral_lintegral_swap hjoint.aemeasurable]
    _ = ρ + ∫⁻ x in Set.Ioi (0 : ℝ), c x *
          ((∫⁻ ω in {ω | ∃ u, x < X u ω}, expPass X q x ω ∂P) * ρ) := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        simp_rw [mul_left_comm (w _) (c x)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        simp_rw [hKA]
        exact wh_resolvent 𝓕 P X hX (le_of_lt hx) hθ q
    _ = ρ * (1 + ∫⁻ x in Set.Ioi (0 : ℝ), c x *
          ∫⁻ ω in {ω | ∃ u, x < X u ω}, expPass X q x ω ∂P) := by
        rw [mul_add, mul_one, ← lintegral_const_mul' _ _ hρ]
        congr 1
        refine lintegral_congr fun x => ?_
        ring

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

open Filter Topology

theorem mgf_mult {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (θ : ℝ) (s t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X (s + t) ω)) ∂P =
      (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X s ω)) ∂P) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X t ω)) ∂P := by
  have hXL := hX.isSNLevy
  set φ : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (θ * y)) with hφ
  have hφm : Measurable φ :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  set Δ : Ω → ℝ := fun ω => X (s + t) ω - X s ω with hΔ
  have hΔm : Measurable Δ := (hXL.measurable _).sub (hXL.measurable _)
  have h1 : ∀ ω, ENNReal.ofReal (Real.exp (θ * X (s + t) ω)) = φ (X s ω) * φ (Δ ω) := by
    intro ω
    simp only [hφ, hΔ]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  rw [lintegral_congr h1]
  have hind : Indep (𝓕 s) (MeasurableSpace.comap Δ inferInstance) P := (hX.indep_past s t).symm
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      (f := fun ω => φ (X s ω)) (g := fun ω => φ (Δ ω)) (𝓕.le s)
      (measurable_iff_comap_le.1 hΔm) hind (hφm.comp (hX.adapted s))
      (hφm.comp (comap_measurable Δ))]
  refine congrArg₂ (· * ·) rfl ?_
  exact ((hXL.stationary_increments s t).comp hφm).lintegral_eq

lemma measurableSet_exceedBefore {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevy P X) (t : ℝ≥0) :
    MeasurableSet {p : Ω × ℝ | ∃ u, u < t ∧ p.2 < X u p.1} := by
  have : {p : Ω × ℝ | ∃ u, u < t ∧ p.2 < X u p.1} =
      ⋃ r : ℚ, {p : Ω × ℝ | Real.toNNReal r < t ∧ p.2 < X (Real.toNNReal r) p.1} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact exists_rat_hit (fun u => X u p.1) (hX.right_continuous p.1) h
    · rintro ⟨r, h1, h2⟩
      exact ⟨_, h1, h2⟩
  rw [this]
  refine MeasurableSet.iUnion fun r => ?_
  by_cases hr : Real.toNNReal r < t
  · simp only [hr, true_and]
    exact measurableSet_lt measurable_snd ((hX.measurable _).comp measurable_fst)
  · simp only [hr, false_and, Set.setOf_false]
    exact MeasurableSet.empty

lemma measurableSet_exceeds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevy P X) (x : ℝ) :
    MeasurableSet {ω | ∃ u, x < X u ω} := by
  have hXp : Measurable (fun ω (u : ℝ≥0) => X u ω) :=
    measurable_pi_lambda _ fun u => hX.measurable u
  have : {ω | ∃ u, x < X u ω} = {ω | (fun u => X u ω) ∈ exceedSet x} := by
    ext ω
    exact (mem_exceedSet_iff _ (hX.right_continuous ω) x).symm
  rw [this]
  exact hXp (measurableSet_exceedSet x)

lemma prob_exceed_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevy P X) {q : ℝ} (hq : 0 ≤ q) (t : ℝ≥0) (x : ℝ) :
    P {ω | ∃ u, u < t ∧ x < X u ω} ≤ ENNReal.ofReal (Real.exp (q * t)) *
      ∫⁻ ω in {ω | ∃ u, x < X u ω}, expPass X q x ω ∂P := by
  have hA : MeasurableSet {ω | ∃ u, u < t ∧ x < X u ω} :=
    measurable_prodMk_right (measurableSet_exceedBefore hX t)
  have hE := measurableSet_exceeds hX x
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator_one hA,
    ← lintegral_indicator hE]
  refine lintegral_mono fun ω => ?_
  by_cases h : ∃ u, u < t ∧ x < X u ω
  · obtain ⟨u, hu, hxu⟩ := h
    have hpass : pass X x ω < t := lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) hxu) hu
    rw [Set.indicator_of_mem (show ω ∈ {ω | ∃ u, u < t ∧ x < X u ω} from ⟨u, hu, hxu⟩),
      Set.indicator_of_mem (show ω ∈ {ω | ∃ u, x < X u ω} from ⟨u, hxu⟩)]
    simp only [Pi.one_apply]
    unfold expPass
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    have : ((pass X x ω : ℝ≥0) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hpass.le
    nlinarith
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | ∃ u, u < t ∧ x < X u ω} from h)]
    simp

theorem mgf_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevy P X) {θ : ℝ} (hθ : 0 ≤ θ) {q : ℝ} (hq : 0 ≤ q)
    (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X t ω)) ∂P ≤ 1 + ENNReal.ofReal (Real.exp (q * t)) *
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (θ * Real.exp (θ * x)) *
        ∫⁻ ω in {ω | ∃ u, x < X u ω}, expPass X q x ω ∂P := by
  set c : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (θ * Real.exp (θ * x)) with hc
  have hcm : Measurable c :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
  have hZ := measurableSet_exceedBefore hX t
  set Z := {p : Ω × ℝ | ∃ u, u < t ∧ p.2 < X u p.1} with hZdef
  have hpw : ∀ ω, ENNReal.ofReal (Real.exp (θ * X t ω)) ≤
      1 + ∫⁻ x in Set.Ioi (0 : ℝ), c x * Z.indicator 1 (ω, x) := by
    intro ω
    rw [path_identity (fun u => X u ω) (hX.start_zero ω) (hX.right_continuous ω)
      (hX.left_limits ω) (hX.no_positive_jumps ω) hθ t]
    refine add_le_add (rexpP_le_one θ t _) (lintegral_mono fun x => ?_)
    gcongr
    by_cases h : ∃ u, u < t ∧ x < X u ω
    · rw [Set.indicator_of_mem (show x ∈ {x : ℝ | ∃ u, u < t ∧ x < X u ω} from h),
        Set.indicator_of_mem (show (ω, x) ∈ Z from h)]
      exact rexpP_le_one θ t _
    · rw [Set.indicator_of_notMem (show x ∉ {x : ℝ | ∃ u, u < t ∧ x < X u ω} from h)]
      simp
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X t ω)) ∂P
      ≤ ∫⁻ ω, (1 + ∫⁻ x in Set.Ioi (0 : ℝ), c x * Z.indicator 1 (ω, x)) ∂P := lintegral_mono hpw
    _ = 1 + ∫⁻ x in Set.Ioi (0 : ℝ), c x * P {ω | ∃ u, u < t ∧ x < X u ω} := by
        rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
        congr 1
        have hm : Measurable (Function.uncurry fun (ω : Ω) (x : ℝ) => c x * Z.indicator 1 (ω, x)) :=
          (hcm.comp measurable_snd).mul (measurable_one.indicator hZ)
        rw [lintegral_lintegral_swap hm.aemeasurable]
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        have hs : MeasurableSet {ω | ∃ u, u < t ∧ x < X u ω} := measurable_prodMk_right hZ
        rw [← lintegral_indicator_one hs]
        rfl
    _ ≤ 1 + ∫⁻ x in Set.Ioi (0 : ℝ), c x * (ENNReal.ofReal (Real.exp (q * t)) *
          ∫⁻ ω in {ω | ∃ u, x < X u ω}, expPass X q x ω ∂P) := by
        gcongr with x
        exact prob_exceed_le P hX hq t x
    _ = _ := by
        congr 1
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        ring

lemma pass_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) {c : ℝ} (hc : 0 < c) (ω : Ω) (hω : ∃ u, c < X u ω) :
    0 < pass X c ω := by
  have hev : ∀ᶠ r in 𝓝[≥] (0 : ℝ≥0), X r ω < c :=
    (hX.right_continuous ω 0).eventually (gt_mem_nhds (by show X 0 ω < c; rw [hX.start_zero ω]; exact hc))
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hev
  refine lt_of_lt_of_le hδ (le_csInf hω fun u hu => ?_)
  by_contra hlt
  push Not at hlt
  have := hsub ⟨by simp, hlt⟩
  exact absurd (show c < X u ω from hu) (not_lt.mpr (show X u ω < c from this).le)

theorem laplace_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevy P X) :
    Tendsto (fun q : ℝ => ∫⁻ ω in {ω | ∃ u, 1 < X u ω}, expPass X q 1 ω ∂P) atTop (𝓝 0) := by
  have hE := measurableSet_exceeds hX 1
  have h := tendsto_lintegral_filter_of_dominated_convergence' (μ := P.restrict {ω | ∃ u, 1 < X u ω})
    (l := atTop) (F := fun q => expPass X q 1) (f := fun _ => 0) (fun _ => 1)
    (Eventually.of_forall fun q => (measurable_expPass hX q 1).aemeasurable)
    ((eventually_ge_atTop 0).mono fun q hq => Eventually.of_forall fun ω => by
      refine ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr ?_)
      have := mul_nonneg hq (NNReal.coe_nonneg (pass X 1 ω))
      linarith)
    (by simp)
    ((ae_restrict_iff' hE).mpr (Eventually.of_forall fun ω hω => by
      have hp : (0 : ℝ) < (pass X 1 ω : ℝ) := by exact_mod_cast pass_pos hX one_pos ω hω
      have h1 : Tendsto (fun q : ℝ => -(q * (pass X 1 ω : ℝ))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hp)
      have h2 := ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp h1)
      rw [ENNReal.ofReal_zero] at h2
      exact h2))
  simpa using h

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

open Filter Topology

theorem exists_mgf_bound {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ q : ℝ, 0 ≤ q ∧ ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t : ℝ≥0,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X t ω)) ∂P ≤ 1 + ENNReal.ofReal (Real.exp (q * t)) * M := by
  have hXL := hX.isSNLevy
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-(θ + 1))) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  obtain ⟨q, hqL, hq⟩ := (((laplace_tendsto_zero P hXL).eventually (gt_mem_nhds hpos)).and
    (eventually_ge_atTop 0)).exists
  have hqL' : ∫⁻ ω in {ω | ∃ u, 1 < X u ω}, expPass X q 1 ω ∂P ≤
      ENNReal.ofReal (Real.exp (-(θ + 1))) := le_of_lt hqL
  refine ⟨q, hq, ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (θ * Real.exp (θ * x)) *
      ∫⁻ ω in {ω | ∃ u, x < X u ω}, expPass X q x ω ∂P, ?_, fun t => mgf_bound P hXL hθ hq t⟩
  have hle : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (θ * Real.exp (θ * x)) *
      ∫⁻ ω in {ω | ∃ u, x < X u ω}, expPass X q x ω ∂P ≤
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (θ * Real.exp (-1 * x)) := by
    refine setLIntegral_mono' measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    rw [laplace_rpow 𝓕 P X hX hq hx]
    calc ENNReal.ofReal (θ * Real.exp (θ * x)) *
          (∫⁻ ω in {ω | ∃ u, 1 < X u ω}, expPass X q 1 ω ∂P) ^ x
        ≤ ENNReal.ofReal (θ * Real.exp (θ * x)) * ENNReal.ofReal (Real.exp (-(θ + 1))) ^ x := by
          gcongr
      _ = ENNReal.ofReal (θ * Real.exp (-1 * x)) := by
          rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
            ← ENNReal.ofReal_mul (mul_nonneg hθ (Real.exp_pos _).le)]
          congr 1
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  exact ne_top_of_le_ne_top ((exp_neg_integrableOn_Ioi 0 one_pos).const_mul θ).lintegral_lt_top.ne hle

theorem mgf_finite {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X t ω)) ∂P ≠ ⊤ := by
  obtain ⟨q, -, M, hM, hb⟩ := exists_mgf_bound 𝓕 P X hX hθ
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM⟩) (hb t)

theorem mgf_exp {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X t ω)) ∂P =
      ENNReal.ofReal (Real.exp (t * Shared.psi P X θ)) := by
  have hXL := hX.isSNLevy
  set G : ℝ≥0 → ℝ≥0∞ := fun s => ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X s ω)) ∂P with hG
  have hGfin : ∀ s, G s ≠ ⊤ := fun s => mgf_finite 𝓕 P X hX hθ s
  have hGpos : ∀ s, 0 < G s := by
    intro s
    have hm : Measurable fun ω => ENNReal.ofReal (Real.exp (θ * X s ω)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (hXL.measurable s)))
    show 0 < ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X s ω)) ∂P
    rw [lintegral_pos_iff_support hm]
    have : Function.support (fun ω => ENNReal.ofReal (Real.exp (θ * X s ω))) = Set.univ :=
      Set.eq_univ_of_forall fun ω => by simp [Function.mem_support, Real.exp_pos]
    rw [this, measure_univ]
    exact one_pos
  obtain ⟨q, hq, M, hM, hb⟩ := exists_mgf_bound 𝓕 P X hX hθ
  set h : ℝ → ℝ := fun a => (G (Real.toNNReal a)).toReal * Real.exp (-(q * a)) with hh
  have hpos : ∀ a, 0 ≤ a → 0 < h a := fun a _ =>
    mul_pos (ENNReal.toReal_pos (hGpos _).ne' (hGfin _)) (Real.exp_pos _)
  have hmul : ∀ a b, 0 ≤ a → 0 ≤ b → h (a + b) = h a * h b := by
    intro a b ha hb'
    simp only [hh]
    rw [Real.toNNReal_add ha hb']
    have := mgf_mult 𝓕 P X hX θ (Real.toNNReal a) (Real.toNNReal b)
    simp only [hG]
    rw [this, ENNReal.toReal_mul]
    rw [show -(q * (a + b)) = -(q * a) + -(q * b) by ring, Real.exp_add]
    ring
  have hbd : ∀ a, 0 ≤ a → h a ≤ 1 + M.toReal := by
    intro a ha
    have h1 : (G (Real.toNNReal a)).toReal ≤ 1 + Real.exp (q * a) * M.toReal := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM⟩) (hb (Real.toNNReal a))
      rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.coe_toNNReal _ ha,
        ENNReal.toReal_one] at this
      exact this
    have h2 : Real.exp (-(q * a)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h3 : Real.exp (q * a) * Real.exp (-(q * a)) = 1 := by rw [← Real.exp_add]; simp
    have hM0 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
    calc h a = (G (Real.toNNReal a)).toReal * Real.exp (-(q * a)) := rfl
      _ ≤ (1 + Real.exp (q * a) * M.toReal) * Real.exp (-(q * a)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-(q * a)) + M.toReal * (Real.exp (q * a) * Real.exp (-(q * a))) := by ring
      _ ≤ 1 + M.toReal := by rw [h3, mul_one]; linarith
  have hpow : ∀ a, 0 ≤ a → ∀ n : ℕ, h (n * a) = h a ^ n := by
    intro a ha n
    induction n with
    | zero =>
      have h0 : h 0 = 1 := by
        have := hmul 0 0 le_rfl le_rfl
        rw [add_zero] at this
        have hp := hpos 0 le_rfl
        have : h 0 * (h 0 - 1) = 0 := by linarith [this]
        rcases mul_eq_zero.mp this with h' | h'
        · linarith
        · linarith
      simp [h0]
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℝ) * a = n * a + a by push_cast; ring,
        hmul _ _ (mul_nonneg (Nat.cast_nonneg n) ha) ha, ih, pow_succ]
  have hle : ∀ a, 0 ≤ a → h a ≤ 1 := by
    intro a ha
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 + M.toReal) hlt
    have := hbd (n * a) (mul_nonneg (Nat.cast_nonneg n) ha)
    rw [hpow a ha n] at this
    linarith
  have hc := cauchy_real h hmul hle hpos

  have hmgf : (G 1).toReal = mgf (X 1) P θ := by
    show _ = ∫ ω, Real.exp (θ * X 1 ω) ∂P
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun ω => Real.exp (θ * X 1 ω))
      (Eventually.of_forall fun ω => (Real.exp_pos _).le)
      (Real.measurable_exp.comp (measurable_const.mul (hXL.measurable 1))).aestronglyMeasurable]
  have hmgfpos : 0 < mgf (X 1) P θ := hmgf ▸ ENNReal.toReal_pos (hGpos 1).ne' (hGfin 1)
  have ht := hc t t.2
  have h1 : h 1 = (G 1).toReal * Real.exp (-q) := by
    simp only [hh, Real.toNNReal_one, mul_one]
  show G t = _
  rw [← ENNReal.ofReal_toReal (hGfin t)]
  congr 1
  have hGt : (G t).toReal = h t * Real.exp (q * t) := by
    simp only [hh, Real.toNNReal_coe]
    rw [mul_assoc, ← Real.exp_add]
    simp
  rw [hGt, ht, h1, Real.mul_rpow (ENNReal.toReal_nonneg) (Real.exp_pos _).le, ← Real.exp_mul,
    hmgf, Real.rpow_def_of_pos hmgfpos, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold Shared.psi cgf
  ring

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

open Filter Topology

lemma lintegral_exp_Ioi {a : ℝ} (ha : a < 0) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (a * x)) = ENNReal.ofReal (-a)⁻¹ := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi ha 0)
    (Eventually.of_forall fun x => (Real.exp_pos _).le), integral_exp_mul_Ioi ha 0]
  congr 1
  rw [mul_zero, Real.exp_zero]
  have : a ≠ 0 := ha.ne
  field_simp

lemma lintegral_exp_Ioi_top {a : ℝ} (ha : 0 ≤ a) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (c * Real.exp (a * x)) = ⊤ := by
  refine eq_top_iff.mpr ?_
  calc (⊤ : ℝ≥0∞) = ∫⁻ _ in Set.Ioi (0 : ℝ), ENNReal.ofReal c := by
        rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top (by simpa using hc)]
    _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Ioi fun x hx => ENNReal.ofReal_le_ofReal ?_
        have : 1 ≤ Real.exp (a * x) := Real.one_le_exp (mul_nonneg ha (le_of_lt hx))
        nlinarith

lemma time_integral_lt {q ψ : ℝ} (h : ψ < q) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(q * t))) *
      ENNReal.ofReal (Real.exp (t * ψ)) = ENNReal.ofReal (q - ψ)⁻¹ := by
  have : ∀ t : ℝ, ENNReal.ofReal (Real.exp (-(q * t))) * ENNReal.ofReal (Real.exp (t * ψ)) =
      ENNReal.ofReal (Real.exp ((ψ - q) * t)) := by
    intro t
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  simp_rw [this]
  rw [lintegral_exp_Ioi (by linarith)]
  congr 2
  ring

lemma time_integral_top {q ψ : ℝ} (h : q ≤ ψ) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(q * t))) *
      ENNReal.ofReal (Real.exp (t * ψ)) = ⊤ := by
  have : ∀ t : ℝ, ENNReal.ofReal (Real.exp (-(q * t))) * ENNReal.ofReal (Real.exp (t * ψ)) =
      ENNReal.ofReal (1 * Real.exp ((ψ - q) * t)) := by
    intro t
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, one_mul]
    congr 2
    ring
  simp_rw [this]
  exact lintegral_exp_Ioi_top (by linarith) one_pos

lemma level_integral_lt {θ κ : ℝ} (hθ : 0 ≤ θ) (h : θ < κ) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (θ * Real.exp (θ * x)) *
      ENNReal.ofReal (Real.exp (-κ)) ^ x = ENNReal.ofReal (θ * (κ - θ)⁻¹) := by
  have : ∀ x : ℝ, ENNReal.ofReal (θ * Real.exp (θ * x)) * ENNReal.ofReal (Real.exp (-κ)) ^ x =
      ENNReal.ofReal θ * ENNReal.ofReal (Real.exp ((θ - κ) * x)) := by
    intro x
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      ENNReal.ofReal_mul hθ, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    ring
  simp_rw [this]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_Ioi (by linarith),
    ← ENNReal.ofReal_mul hθ]
  congr 2
  ring

lemma level_integral_top {θ κ : ℝ} (hθ : 0 < θ) (h : κ ≤ θ) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (θ * Real.exp (θ * x)) *
      ENNReal.ofReal (Real.exp (-κ)) ^ x = ⊤ := by
  have : ∀ x : ℝ, ENNReal.ofReal (θ * Real.exp (θ * x)) * ENNReal.ofReal (Real.exp (-κ)) ^ x =
      ENNReal.ofReal (θ * Real.exp ((θ - κ) * x)) := by
    intro x
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      ← ENNReal.ofReal_mul (mul_nonneg hθ.le (Real.exp_pos _).le), mul_assoc, ← Real.exp_add]
    congr 3
    ring
  simp_rw [this]
  exact lintegral_exp_Ioi_top (by linarith) hθ

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

open Filter Topology

lemma rho_ne_top {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) {q : ℝ} (hq : 0 < q) (θ : ℝ) :
    (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(q * s))) *
      ∫⁻ ω, rexpP θ (Real.toNNReal s) (fun u => X u ω) ∂P) ≠ ⊤ := by
  have hle : (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(q * s))) *
      ∫⁻ ω, rexpP θ (Real.toNNReal s) (fun u => X u ω) ∂P) ≤
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-q * s)) := by
    refine lintegral_mono fun s => ?_
    have h1 : ∫⁻ ω, rexpP θ (Real.toNNReal s) (fun u => X u ω) ∂P ≤ 1 :=
      (lintegral_mono fun ω => rexpP_le_one _ _ _).trans (by simp)
    calc ENNReal.ofReal (Real.exp (-(q * s))) * ∫⁻ ω, rexpP θ (Real.toNNReal s) (fun u => X u ω) ∂P
        ≤ ENNReal.ofReal (Real.exp (-(q * s))) * 1 := by gcongr
      _ = ENNReal.ofReal (Real.exp (-q * s)) := by rw [mul_one, neg_mul]
  exact ne_top_of_le_ne_top (exp_neg_integrableOn_Ioi 0 hq).lintegral_lt_top.ne hle

lemma rho_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevy P X) {θ : ℝ} (hθ : 0 ≤ θ) (q : ℝ) :
    0 < ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(q * s))) *
      ∫⁻ ω, rexpP θ (Real.toNNReal s) (fun u => X u ω) ∂P := by
  have hXp : Measurable (fun ω (u : ℝ≥0) => X u ω) :=
    measurable_pi_lambda _ fun u => hX.measurable u
  have hin : ∀ s : ℝ≥0, 0 < ∫⁻ ω, rexpP θ s (fun u => X u ω) ∂P := by
    intro s
    have hm : Measurable fun ω => rexpP θ s (fun u => X u ω) := by
      have : (fun ω => rexpP θ s (fun u => X u ω)) = fun ω => rexpQ θ s (fun u => X u ω) :=
        funext fun ω => rexpP_eq_rexpQ θ s _ (hX.right_continuous ω)
      rw [this]
      exact (measurable_rexpQ θ s).comp hXp
    rw [lintegral_pos_iff_support hm]
    have : Function.support (fun ω => rexpP θ s (fun u => X u ω)) = Set.univ :=
      Set.eq_univ_of_forall fun ω => by
        rw [Function.mem_support, rexpP_eq_sup hθ s _
          (bddAbove_of_cadlag _ (hX.right_continuous ω) (hX.left_limits ω) s)]
        exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    rw [this, measure_univ]
    exact one_pos
  have hm : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-(q * s))) *
      ∫⁻ ω, rexpP θ (Real.toNNReal s) (fun u => X u ω) ∂P :=
    (measurable_expWeight q).mul ((measurable_rexpMean hX θ).comp measurable_real_toNNReal)
  rw [lintegral_pos_iff_support hm]
  have : Function.support (fun s : ℝ => ENNReal.ofReal (Real.exp (-(q * s))) *
      ∫⁻ ω, rexpP θ (Real.toNNReal s) (fun u => X u ω) ∂P) = Set.univ :=
    Set.eq_univ_of_forall fun s =>
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' (hin _).ne').ne'
  rw [this, Measure.restrict_apply_univ, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

lemma laplace_lt_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevy P X) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω in {ω | ∃ u, 1 < X u ω}, expPass X q 1 ω ∂P < 1 := by
  have hEm := measurableSet_exceeds hX 1
  by_cases hE0 : P {ω | ∃ u, 1 < X u ω} = 0
  · rw [Measure.restrict_eq_zero.mpr hE0, lintegral_zero_measure]
    exact zero_lt_one
  · calc ∫⁻ ω in {ω | ∃ u, 1 < X u ω}, expPass X q 1 ω ∂P
        < ∫⁻ _ in {ω | ∃ u, 1 < X u ω}, 1 ∂P := by
          refine setLIntegral_strict_mono hEm hE0 measurable_const
            ((setLIntegral_expPass_le_one P X hq.le 1 _).trans_lt ENNReal.one_lt_top).ne
            (Eventually.of_forall fun ω hω => ?_)
          have hp : (0 : ℝ) < (pass X 1 ω : ℝ) := by exact_mod_cast pass_pos hX one_pos ω hω
          refine ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr ?_)
          nlinarith
      _ = P {ω | ∃ u, 1 < X u ω} := by rw [setLIntegral_const, one_mul]
      _ ≤ 1 := prob_le_one

end Avram2004.Markov92562e40


