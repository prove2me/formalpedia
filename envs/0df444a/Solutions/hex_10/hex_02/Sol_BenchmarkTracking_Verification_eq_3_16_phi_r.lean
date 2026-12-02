-- Prove2me | solution 1 for BenchmarkTracking.Verification.eq_3_16_phi_r
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:48:23.558268+00:00
-- url     : https://prove2.me/submissions/24fa0ba1-6275-4250-9df3-aa4db03e9cfe

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation
import Theorems.hex_a2.hex_11.Thm_ProbabilityTheory_IsBrownianReal_reflection
import Theorems.hex_28.hex_75.Thm_BenchmarkTracking_Verification_lemma_3_3_indep

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification.NH

/-- countable dense subset of `[0,t]` containing `t` -/
def C (t : ℝ) : Set ℝ := {x | x ∈ Icc 0 t ∧ (x = t ∨ ∃ q : ℚ, (q : ℝ) = x)}

theorem C_countable (t : ℝ) : (C t).Countable := by
  have : C t ⊆ {t} ∪ range ((↑) : ℚ → ℝ) := by
    rintro x ⟨-, hx | ⟨q, rfl⟩⟩
    · left; exact hx
    · right; exact mem_range_self q
  exact ((countable_singleton t).union (countable_range _)).mono this

theorem sSup_image_C {g : ℝ → ℝ} {t : ℝ} (hg : ContinuousOn g (Icc 0 t)) :
    sSup (g '' Icc 0 t) = sSup (g '' C t) := by
  rcases lt_or_ge t 0 with ht | ht
  · have h1 : Icc (0:ℝ) t = ∅ := Icc_eq_empty (not_le.mpr ht)
    have h2 : C t = ∅ := by
      ext x; simp only [C, mem_setOf_eq, h1, mem_empty_iff_false, false_and]
    rw [h1, h2]
  have hsub : C t ⊆ Icc 0 t := fun x hx => hx.1
  have htC : t ∈ C t := ⟨⟨ht, le_rfl⟩, Or.inl rfl⟩
  have hbdd : BddAbove (g '' Icc 0 t) := (isCompact_Icc.image_of_continuousOn hg).bddAbove
  have hbddC : BddAbove (g '' C t) := hbdd.mono (image_mono hsub)
  apply le_antisymm
  · apply csSup_le (Nonempty.image _ (⟨t, ⟨ht, le_rfl⟩⟩ : (Icc (0:ℝ) t).Nonempty))
    rintro b ⟨x, hx, rfl⟩
    rcases hx.2.eq_or_lt with hxt | hxt
    · rw [hxt]; exact le_csSup hbddC (mem_image_of_mem g htC)
    · -- approximate x from the right by rationals in (x, t)
      have hseq : ∀ n : ℕ, ∃ q : ℚ, x < q ∧ (q : ℝ) < min (x + 1 / ((n : ℝ) + 1)) t := by
        intro n
        apply exists_rat_btwn
        apply lt_min _ hxt
        have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      choose q hq using hseq
      have hqC : ∀ n, (q n : ℝ) ∈ C t := fun n =>
        ⟨⟨by linarith [hx.1, (hq n).1], ((hq n).2.trans_le (min_le_right _ _)).le⟩,
          Or.inr ⟨q n, rfl⟩⟩
      have hlim : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x) := by
        have hup : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add x
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        · intro n; exact (hq n).1.le
        · intro n; exact ((hq n).2.trans_le (min_le_left _ _)).le
      have hlim' : Tendsto (fun n => (q n : ℝ)) atTop (𝓝[Icc 0 t] x) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Eventually.of_forall (fun n => hsub (hqC n)))
      have hg' := ((hg x hx).tendsto).comp hlim'
      exact le_of_tendsto hg' (Eventually.of_forall
        (fun n => le_csSup hbddC (mem_image_of_mem g (hqC n))))
  · exact csSup_le_csSup hbdd (Nonempty.image _ (⟨t, htC⟩ : (C t).Nonempty)) (image_mono hsub)

/-- the regulator along a path, computed as a countable supremum -/
noncomputable def regPath (a : ℝ → ℝ → ℝ) (w : ℝ≥0 → ℝ) (t : ℝ) : ℝ :=
  ⨆ i : C t, max (-(a i (w (i : ℝ).toNNReal))) 0

theorem regPath_measurable (a : ℝ → ℝ → ℝ) (ha : ∀ s, Measurable (a s)) (t : ℝ) :
    Measurable (fun w : ℝ≥0 → ℝ => regPath a w t) := by
  haveI : Countable (C t) := (C_countable t).to_subtype
  unfold regPath
  exact Measurable.iSup (fun i => (((ha i).comp (measurable_pi_apply _)).neg).max measurable_const)

theorem skorokhodReg_eq (a : ℝ → ℝ → ℝ) (w : ℝ≥0 → ℝ) (t : ℝ)
    (hc : ContinuousOn (fun s => a s (w s.toNNReal)) (Icc 0 t)) :
    RankBasedSDI.LoadBalancing.skorokhodReg (fun s => a s (w s.toNNReal)) t = regPath a w t := by
  unfold RankBasedSDI.LoadBalancing.skorokhodReg regPath
  have hc' : ContinuousOn (fun s => max (-(a s (w s.toNNReal))) 0) (Icc 0 t) :=
    ContinuousOn.sup (ContinuousOn.neg hc) continuousOn_const
  rw [sSup_image_C hc', sSup_image']

theorem zext_mono {u : ℝ → ℝ} (hm : Monotone u) (h0 : ∀ t, 0 ≤ u t) :
    Monotone (fun t => if 0 ≤ t then u t else 0) := by
  intro a b hab
  dsimp only
  split_ifs with ha hb hb
  · exact hm hab
  · exact absurd (ha.trans hab) hb
  · exact h0 b
  · exact le_rfl

theorem zext_rc {u : ℝ → ℝ} (hu : Continuous u) (x : ℝ) :
    ContinuousWithinAt (fun t => if 0 ≤ t then u t else 0) (Ici x) x := by
  rcases le_or_gt 0 x with hx | hx
  · apply (hu.continuousWithinAt (s := Ici x) (x := x)).congr
    · intro y hy; rw [if_pos (hx.trans hy)]
    · rw [if_pos hx]
  · apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [if_neg (not_le.mpr hy)]

/-- running maximum of `g` on `[0, t ∨ 0]` -/
noncomputable def runMax (g : ℝ → ℝ) (t : ℝ) : ℝ := sSup (g '' Icc 0 (max t 0))

theorem runMax_eq' (g : ℝ → ℝ) (t : ℝ) :
    runMax g t = sSup ((fun u => g (u * max t 0)) '' Icc 0 1) := by
  unfold runMax
  rw [← image_image g (fun u => u * max t 0), image_mul_right_Icc zero_le_one (le_max_right t 0),
    zero_mul, one_mul]

theorem runMax_continuous {g : ℝ → ℝ} (hg : Continuous g) : Continuous (runMax g) := by
  have : runMax g = fun t => sSup ((fun u => g (u * max t 0)) '' Icc 0 1) := by
    funext t; exact runMax_eq' g t
  rw [this]
  apply isCompact_Icc.continuous_sSup
  show Continuous (fun p : ℝ × ℝ => g (p.2 * max p.1 0))
  exact hg.comp (continuous_snd.mul (continuous_fst.max continuous_const))

theorem runMax_mono {g : ℝ → ℝ} (hg : Continuous g) : Monotone (runMax g) := by
  intro a b hab
  unfold runMax
  apply csSup_le_csSup (isCompact_Icc.image hg).bddAbove
  · exact (nonempty_Icc.mpr (le_max_right a 0)).image g
  · exact image_mono (Icc_subset_Icc le_rfl (max_le_max hab le_rfl))

theorem reg_eq {g : ℝ → ℝ} (hg : Continuous g) (h t : ℝ) (ht : 0 ≤ t) :
    RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t = max (runMax g t - h) 0 := by
  unfold RankBasedSDI.LoadBalancing.skorokhodReg runMax
  rw [max_eq_left ht]
  have hfun : (fun s => max (-(h - g s)) 0) = (fun x => max (x - h) 0) ∘ g := by
    funext s; simp only [Function.comp, neg_sub]
  rw [hfun, image_comp]
  symm
  exact Monotone.map_csSup_of_continuousAt (f := fun x => max (x - h) 0) (A := g '' Icc 0 t)
    ((continuous_id.sub continuous_const).max continuous_const).continuousAt
    (fun a b hab => max_le_max (by linarith) le_rfl)
    ((nonempty_Icc.mpr ht).image g) (isCompact_Icc.image hg).bddAbove

theorem clamp_mono {h : ℝ} (hh : 0 ≤ h) :
    Monotone (fun x : ℝ => max x 0 - max (x - h) 0) := by
  intro a b hab
  dsimp only
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    rcases le_total (a - h) 0 with hah | hah <;> rcases le_total (b - h) 0 with hbh | hbh <;>
    simp only [max_eq_left, max_eq_right, ha, hb, hah, hbh] <;> linarith

theorem clamp_nonneg {h : ℝ} (hh : 0 ≤ h) (x : ℝ) : 0 ≤ max x 0 - max (x - h) 0 := by
  have : max (x - h) 0 ≤ max x 0 := max_le_max (by linarith) le_rfl
  linarith

/-- `ω ↦ ∫⁻ f(ω,t) dκ(ω)` is measurable for a kernel whose measures are all finite. -/
theorem lintegral_kernel_of_finite {Ω : Type*} [MeasurableSpace Ω] {β : Type*} [MeasurableSpace β] (κ : Kernel Ω β)
    (hκs : ∀ a, IsFiniteMeasure (κ a)) {f : Ω → β → ℝ≥0∞}
    (hf : Measurable (uncurry f)) : Measurable fun a => ∫⁻ b, f a b ∂κ a := by
  let F : ℕ → SimpleFunc (Ω × β) ℝ≥0∞ := SimpleFunc.eapprox (uncurry f)
  have h : ∀ a, ⨆ n, F n a = uncurry f a := SimpleFunc.iSup_eapprox_apply hf
  simp only [Prod.forall, uncurry_apply_pair] at h
  simp_rw [← h]
  have : ∀ a, (∫⁻ b, ⨆ n, F n (a, b) ∂κ a) = ⨆ n, ∫⁻ b, F n (a, b) ∂κ a := by
    intro a
    rw [lintegral_iSup]
    · exact fun n => (F n).measurable.comp measurable_prodMk_left
    · exact fun i j hij b => SimpleFunc.monotone_eapprox (uncurry f) hij _
  simp_rw [this]
  refine .iSup fun n => ?_
  refine SimpleFunc.induction
    (motive := fun f => Measurable (fun (a : Ω) => ∫⁻ (b : β), f (a, b) ∂κ a)) ?_ ?_ (F n)
  · intro c t ht
    simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
      SimpleFunc.coe_zero, Set.piecewise_eq_indicator]
    unfold Function.const
    simp_rw [lintegral_indicator_const_comp measurable_prodMk_left ht _]
    exact Measurable.const_mul (Kernel.measurable_kernel_prodMk_left_of_finite ht hκs) c
  · intro g₁ g₂ _ hm₁ hm₂
    simp only [SimpleFunc.coe_add, Pi.add_apply]
    have h_add :
      (fun a => ∫⁻ b, g₁ (a, b) + g₂ (a, b) ∂κ a) =
        (fun a => ∫⁻ b, g₁ (a, b) ∂κ a) + fun a => ∫⁻ b, g₂ (a, b) ∂κ a := by
      ext1 a
      rw [Pi.add_apply, lintegral_add_left (by fun_prop)]
    rw [h_add]
    exact Measurable.add hm₁ hm₂

theorem zeroExt_measurable {Ω : Type*} [MeasurableSpace Ω] {A : Ω → ℝ → ℝ} (hAm : ∀ t, Measurable fun ω => A ω t) (t : ℝ) :
    Measurable fun ω => zeroExt (A ω) t := by
  unfold zeroExt
  split_ifs
  · exact hAm t
  · exact measurable_const

/-- Measurability in `ω` of the pathwise Lebesgue–Stieltjes integral. -/
theorem stieltjesLIntegral_measurable {Ω : Type*} [MeasurableSpace Ω] {A : Ω → ℝ → ℝ}
    (hA : ∀ ω, Monotone (zeroExt (A ω)) ∧ ∀ x, ContinuousWithinAt (zeroExt (A ω)) (Ici x) x)
    (hAm : ∀ t, Measurable fun ω => A ω t)
    {f : Ω → ℝ → ℝ≥0∞} (hf : Measurable (uncurry f)) :
    Measurable fun ω => stieltjesLIntegral (A ω) (f ω) := by
  let S : Ω → StieltjesFunction ℝ := fun ω => StieltjesFunction.mk _ (hA ω).1 (hA ω).2
  have hS : ∀ ω, stieltjesLIntegral (A ω) (f ω) = ∫⁻ t in Ici 0, f ω t ∂(S ω).measure := by
    intro ω; unfold stieltjesLIntegral; rw [dif_pos (hA ω)]
  simp_rw [hS]
  -- truncation
  let g : Ω → ℝ → ℝ≥0∞ := fun ω => (Ici (0:ℝ)).indicator (f ω)
  have hg : Measurable (uncurry g) := by
    have : uncurry g = (fun p : Ω × ℝ => (Ici (0:ℝ)).indicator (fun _ => (1:ℝ≥0∞)) p.2 *
        uncurry f p) := by
      funext p; show (Ici (0:ℝ)).indicator (f p.1) p.2 = _
      by_cases hp : p.2 ∈ Ici (0:ℝ)
      · rw [indicator_of_mem hp, indicator_of_mem hp, one_mul]; rfl
      · rw [indicator_of_notMem hp, indicator_of_notMem hp, zero_mul]
    rw [this]
    exact ((measurable_const.indicator measurableSet_Ici).comp measurable_snd).mul hf
  have hsup : ∀ ω, ∫⁻ t in Ici 0, f ω t ∂(S ω).measure =
      ⨆ N : ℕ, ∫⁻ t in Ioc (-1) (N : ℝ), g ω t ∂(S ω).measure := by
    intro ω
    rw [← lintegral_indicator measurableSet_Ici]
    have hmono : Monotone (fun N : ℕ => (Ioc (-1:ℝ) N).indicator (g ω)) := by
      intro m n hmn t
      show (Ioc (-1:ℝ) m).indicator (g ω) t ≤ (Ioc (-1:ℝ) n).indicator (g ω) t
      by_cases ht : t ∈ Ioc (-1:ℝ) m
      · have ht' : t ∈ Ioc (-1:ℝ) n := ⟨ht.1, ht.2.trans (by exact_mod_cast hmn)⟩
        rw [indicator_of_mem ht, indicator_of_mem ht']
      · rw [indicator_of_notMem ht]; exact zero_le
    have hmeas : ∀ N : ℕ, Measurable ((Ioc (-1:ℝ) N).indicator (g ω)) := by
      intro N
      exact (hg.comp measurable_prodMk_left).indicator measurableSet_Ioc
    simp_rw [← lintegral_indicator measurableSet_Ioc]
    rw [← lintegral_iSup hmeas hmono]
    congr 1
    funext t
    by_cases ht : t ∈ Ici (0:ℝ)
    · obtain ⟨N, hN⟩ := exists_nat_ge t
      apply le_antisymm
      · apply le_iSup_of_le N
        have htN : t ∈ Ioc (-1:ℝ) N := ⟨by linarith [mem_Ici.mp ht], hN⟩
        rw [indicator_of_mem htN]
      · apply iSup_le; intro n
        by_cases htn : t ∈ Ioc (-1:ℝ) n
        · rw [indicator_of_mem htn]
        · rw [indicator_of_notMem htn]; exact zero_le
    · rw [indicator_of_notMem ht]
      symm; apply le_antisymm _ zero_le
      apply iSup_le; intro n
      by_cases htn : t ∈ Ioc (-1:ℝ) n
      · rw [indicator_of_mem htn]; simp only [g, indicator_of_notMem ht, le_refl]
      · rw [indicator_of_notMem htn]
  simp_rw [hsup]
  refine Measurable.iSup fun N => ?_
  -- the kernel of restricted Stieltjes measures
  have hfin : ∀ ω, IsFiniteMeasure ((S ω).measure.restrict (Ioc (-1) (N : ℝ))) := by
    intro ω
    exact isFiniteMeasure_restrict.mpr (by rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top)
  have hkm : Measurable (fun ω => (S ω).measure.restrict (Ioc (-1) (N : ℝ))) := by
    have hgen : (inferInstance : MeasurableSpace ℝ) =
        .generateFrom { s : Set ℝ | ∃ l u, l < u ∧ Ioc l u = s } := by
      rw [← borel_eq_generateFrom_Ioc ℝ]; exact BorelSpace.measurable_eq
    refine Measurable.measure_of_isPiSystem hgen (isPiSystem_Ioc id id) ?_ ?_
    · rintro s ⟨l, u, -, rfl⟩
      have : ∀ ω, (S ω).measure.restrict (Ioc (-1) (N : ℝ)) (Ioc l u) =
          ENNReal.ofReal (zeroExt (A ω) (u ⊓ N) - zeroExt (A ω) (l ⊔ -1)) := by
        intro ω
        rw [Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc, StieltjesFunction.measure_Ioc]
      simp_rw [this]
      exact ENNReal.measurable_ofReal.comp
        ((zeroExt_measurable hAm _).sub (zeroExt_measurable hAm _))
    · have : ∀ ω, (S ω).measure.restrict (Ioc (-1) (N : ℝ)) univ =
          ENNReal.ofReal (zeroExt (A ω) N - zeroExt (A ω) (-1)) := by
        intro ω
        rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, StieltjesFunction.measure_Ioc]
      simp_rw [this]
      exact ENNReal.measurable_ofReal.comp
        ((zeroExt_measurable hAm _).sub (zeroExt_measurable hAm _))
  let κ : Kernel Ω ℝ := ⟨fun ω => (S ω).measure.restrict (Ioc (-1) (N : ℝ)), hkm⟩
  exact lintegral_kernel_of_finite κ hfin hg

theorem bm_cont {Ω : Type*} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (i : Fin 3) (ω : Ω) :
    Continuous (fun s : ℝ => bm B i s ω) := by
  have h1 : Continuous (fun u : ℝ≥0 => B u ω i) := (PiLp.continuous_apply 2 _ i).comp (hc ω)
  exact h1.comp continuous_real_toNNReal

theorem stieltjes_ok {g : ℝ → ℝ} (hg : Continuous g) (h : ℝ) :
    Monotone (zeroExt (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t)) ∧
      ∀ x, ContinuousWithinAt
        (zeroExt (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t))
        (Ici x) x := by
  have e : zeroExt (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t) =
      fun t => if 0 ≤ t then max (runMax g t - h) 0 else 0 := by
    funext t; unfold zeroExt; split_ifs with ht
    · exact reg_eq hg h t ht
    · rfl
  rw [e]
  exact ⟨zext_mono (fun a b hab => max_le_max (by linarith [runMax_mono hg hab]) le_rfl)
    (fun t => le_max_right _ _),
    zext_rc (((runMax_continuous hg).sub continuous_const).max continuous_const)⟩

/-- For `h₁ ≤ h₂` the Stieltjes measure of the regulator started at `h₁` is that of the regulator
started at `h₂` plus a measure of total mass at most `h₂ − h₁`. -/
theorem stieltjes_split {g : ℝ → ℝ} (hg : Continuous g) {h₁ h₂ : ℝ} (h12 : h₁ ≤ h₂) :
    ∃ D : StieltjesFunction ℝ,
      (∀ f : ℝ → ℝ≥0∞,
        stieltjesLIntegral (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h₁ - g s) t) f =
        stieltjesLIntegral (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h₂ - g s) t) f +
          ∫⁻ t in Ici 0, f t ∂D.measure) ∧ D.measure (Ici 0) ≤ ENNReal.ofReal (h₂ - h₁) := by
  have hMc := runMax_continuous hg
  have hMm := runMax_mono hg
  set uD : ℝ → ℝ := fun t => max (runMax g t - h₁) 0 - max (runMax g t - h₂) 0 with huD
  have hcl : ∀ x : ℝ, max (x - h₂) 0 = max ((x - h₁) - (h₂ - h₁)) 0 := by
    intro x; ring_nf
  have uDm : Monotone uD := by
    intro a b hab
    simp only [huD, hcl]
    exact clamp_mono (by linarith) (by linarith [hMm hab])
  have uDc : Continuous uD :=
    ((hMc.sub continuous_const).max continuous_const).sub
      ((hMc.sub continuous_const).max continuous_const)
  have uDn : ∀ t, 0 ≤ uD t := fun t => by
    simp only [huD, hcl]; exact clamp_nonneg (by linarith) _
  have uDb : ∀ t, uD t ≤ h₂ - h₁ := fun t => by
    simp only [huD]
    rcases le_total (runMax g t - h₁) 0 with h | h
    · rw [max_eq_right h]; linarith [le_max_right (runMax g t - h₂) 0]
    · rw [max_eq_left h]; linarith [le_max_left (runMax g t - h₂) 0]
  let SD : StieltjesFunction ℝ :=
    StieltjesFunction.mk (fun t => if 0 ≤ t then uD t else 0) (zext_mono uDm uDn) (zext_rc uDc)
  refine ⟨SD, ?_, ?_⟩
  · intro f
    have P1 := stieltjes_ok hg h₁
    have P2 := stieltjes_ok hg h₂
    have hsum : StieltjesFunction.mk _ P1.1 P1.2 = StieltjesFunction.mk _ P2.1 P2.2 + SD := by
      ext t
      show zeroExt _ t = zeroExt _ t + (if 0 ≤ t then uD t else 0)
      unfold zeroExt
      split_ifs with ht
      · rw [reg_eq hg h₁ t ht, reg_eq hg h₂ t ht]; simp only [huD]; ring
      · simp
    unfold stieltjesLIntegral
    rw [dif_pos P1, dif_pos P2, hsum, StieltjesFunction.measure_add, Measure.restrict_add,
      lintegral_add_measure]
  · calc SD.measure (Ici 0) ≤ SD.measure (⋃ N : ℕ, Ioc (-1 : ℝ) N) := by
          apply measure_mono
          intro t ht
          obtain ⟨N, hN⟩ := exists_nat_ge t
          exact mem_iUnion.mpr ⟨N, by linarith [mem_Ici.mp ht], hN⟩
      _ = ⨆ N : ℕ, SD.measure (Ioc (-1 : ℝ) N) := by
          apply Monotone.measure_iUnion
          intro m n hmn; exact Ioc_subset_Ioc le_rfl (by exact_mod_cast hmn)
      _ ≤ ENNReal.ofReal (h₂ - h₁) := by
          apply iSup_le; intro N
          rw [StieltjesFunction.measure_Ioc]
          apply ENNReal.ofReal_le_ofReal
          show (if 0 ≤ (N:ℝ) then uD N else 0) - (if 0 ≤ (-1:ℝ) then uD (-1) else 0) ≤ h₂ - h₁
          rw [if_pos (Nat.cast_nonneg N), if_neg (by norm_num)]
          linarith [uDb N]

theorem exp_lip {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (not_le.mp hab).le
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h2 : Real.exp (-a) * (1 - Real.exp (-(b - a))) ≤ 1 * (b - a) := by
    have he : Real.exp (-(b-a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    apply mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) _ (by linarith) zero_le_one
    linarith [Real.add_one_le_exp (-(b - a))]
  have h3 : Real.exp (-a) * Real.exp (-(b - a)) = Real.exp (-b) := by
    rw [← Real.exp_add]; ring_nf
  rw [mul_sub, mul_one, h3, one_mul] at h2
  linarith

/-- closed form `R^r_s = max(r, m_s) − X_s` -/
theorem procR_closed {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) (r : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    procR M ρ B r s ω =
      max r (runMax (fun u => -((M.alpha ^ 2 / 2 - ρ) * u + M.alpha * bm B 1 u ω)) s) -
        -((M.alpha ^ 2 / 2 - ρ) * s + M.alpha * bm B 1 s ω) := by
  set X : ℝ → ℝ := fun u => -((M.alpha ^ 2 / 2 - ρ) * u + M.alpha * bm B 1 u ω) with hX
  have hXc : Continuous X :=
    ((continuous_const.mul continuous_id).add (continuous_const.mul (bm_cont hc 1 ω))).neg
  have hreg : regR M ρ B r s ω = max (runMax X s - r) 0 := by
    unfold regR
    rw [← reg_eq hXc r s hs]
    congr 1
    funext u; simp only [hX]; ring
  unfold procR
  rw [hreg]
  rcases le_total (runMax X s) r with h | h
  · rw [max_eq_right (by linarith : runMax X s - r ≤ 0), max_eq_left h]; ring
  · rw [max_eq_left (by linarith : 0 ≤ runMax X s - r), max_eq_right h]; ring

theorem procR_nonneg {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) (r : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ procR M ρ B r s ω := by
  rw [procR_closed M ρ hc ω r hs]
  set X : ℝ → ℝ := fun u => -((M.alpha ^ 2 / 2 - ρ) * u + M.alpha * bm B 1 u ω) with hX
  have hXc : Continuous X :=
    ((continuous_const.mul continuous_id).add (continuous_const.mul (bm_cont hc 1 ω))).neg
  have : X s ≤ runMax X s := by
    unfold runMax
    rw [max_eq_left hs]
    exact le_csSup (isCompact_Icc.image hXc).bddAbove (mem_image_of_mem X ⟨hs, le_rfl⟩)
  show 0 ≤ max r (runMax X s) - X s
  linarith [le_max_right r (runMax X s)]

theorem procR_lip {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) (r₁ r₂ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    |procR M ρ B r₁ s ω - procR M ρ B r₂ s ω| ≤ |r₁ - r₂| := by
  rw [procR_closed M ρ hc ω r₁ hs, procR_closed M ρ hc ω r₂ hs, sub_sub_sub_cancel_right]
  exact abs_max_sub_max_le_abs _ _ _

theorem procR_mono' {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) {s : ℝ}
    (hs : 0 ≤ s) : procR M ρ B r₁ s ω ≤ procR M ρ B r₂ s ω := by
  rw [procR_closed M ρ hc ω r₁ hs, procR_closed M ρ hc ω r₂ hs]
  linarith [max_le_max h (le_refl (runMax (fun u => -((M.alpha ^ 2 / 2 - ρ) * u +
    M.alpha * bm B 1 u ω)) s))]

/-- the integrand bounds: for `0 ≤ r₁ ≤ r₂`, `f_{r₂} ≤ f_{r₁} ≤ f_{r₂} + (r₂ − r₁)` on `s ≥ 0` -/
theorem integrand_bounds {d : ℕ} (M : Params d) {ρ : ℝ} (hρ : 0 < ρ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (h : r₁ ≤ r₂)
    {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal (Real.exp (-ρ * s - procR M ρ B r₂ s ω)) ≤
        ENNReal.ofReal (Real.exp (-ρ * s - procR M ρ B r₁ s ω)) ∧
      ENNReal.ofReal (Real.exp (-ρ * s - procR M ρ B r₁ s ω)) ≤
        ENNReal.ofReal (Real.exp (-ρ * s - procR M ρ B r₂ s ω)) + ENNReal.ofReal (r₂ - r₁) := by
  have m := procR_mono' M ρ hc ω h hs
  have n1 := procR_nonneg M ρ hc ω r₁ hs
  have n2 := procR_nonneg M ρ hc ω r₂ hs
  have l := procR_lip M ρ hc ω r₁ r₂ hs
  constructor
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  · rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by linarith)]
    apply ENNReal.ofReal_le_ofReal
    have e := exp_lip (a := ρ * s + procR M ρ B r₁ s ω) (b := ρ * s + procR M ρ B r₂ s ω)
      (by positivity) (by positivity)
    have e1 : -(ρ * s + procR M ρ B r₁ s ω) = -ρ * s - procR M ρ B r₁ s ω := by ring
    have e2 : -(ρ * s + procR M ρ B r₂ s ω) = -ρ * s - procR M ρ B r₂ s ω := by ring
    rw [e1, e2] at e
    have : |ρ * s + procR M ρ B r₁ s ω - (ρ * s + procR M ρ B r₂ s ω)| ≤ r₂ - r₁ := by
      rw [show ρ * s + procR M ρ B r₁ s ω - (ρ * s + procR M ρ B r₂ s ω) =
        procR M ρ B r₁ s ω - procR M ρ B r₂ s ω by ring]
      rw [abs_sub_comm r₁ r₂, abs_of_nonneg (sub_nonneg.mpr h : (0:ℝ) ≤ r₂ - r₁)] at l
      exact l
    linarith [(abs_le.mp (e.trans this)).2]

theorem bm_meas {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hm : ∀ t, Measurable (B t)) (i : Fin 3) (s : ℝ) : Measurable (fun ω => bm B i s ω) :=
  (PiLp.continuous_apply 2 _ i).measurable.comp (hm _)

theorem path_meas {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hm : ∀ t, Measurable (B t)) (i : Fin 3) : Measurable (fun ω (u : ℝ≥0) => B u ω i) :=
  measurable_pi_lambda _ (fun u => (PiLp.continuous_apply 2 _ i).measurable.comp (hm u))

theorem regG_meas {d : ℕ} (M : Params d) {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (h t : ℝ) :
    Measurable (fun ω => regG M B h t ω) := by
  set aG : ℝ → ℝ → ℝ := fun s x => h - M.muB * s - M.sigmaB * x with haG
  have e : (fun ω => regG M B h t ω) =
      (fun w => regPath aG w t) ∘ (fun ω (u : ℝ≥0) => B u ω 0) := by
    funext ω
    simp only [Function.comp, regG, bm]
    exact skorokhodReg_eq aG (fun u => B u ω 0) t (Continuous.continuousOn (by
      simp only [haG]; exact (continuous_const.sub (continuous_const.mul continuous_id)).sub
        (continuous_const.mul (bm_cont hc 0 ω))))
  rw [e]
  exact (regPath_measurable aG (fun s => by simp only [haG]; fun_prop) t).comp (path_meas hm 0)

theorem procR_meas {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (r s : ℝ) :
    Measurable (fun ω => procR M ρ B r s ω) := by
  set aR : ℝ → ℝ → ℝ := fun s x => r + (M.alpha ^ 2 / 2 - ρ) * s + M.alpha * x with haR
  have e : (fun ω => regR M ρ B r s ω) =
      (fun w => regPath aR w s) ∘ (fun ω (u : ℝ≥0) => B u ω 1) := by
    funext ω; simp only [Function.comp, regR, bm]
    exact skorokhodReg_eq aR (fun u => B u ω 1) s (Continuous.continuousOn (by
      simp only [haR]; exact (continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_const.mul (bm_cont hc 1 ω))))
  have hreg : Measurable (fun ω => regR M ρ B r s ω) := by
    rw [e]
    exact (regPath_measurable aR (fun s => by simp only [haR]; fun_prop) s).comp (path_meas hm 1)
  unfold procR
  exact Measurable.add (Measurable.add measurable_const ((bm_meas hm 1 s).const_mul _)) hreg

/-- the integrand `e^{−ρs − R^r_s}` of (3.13) -/
noncomputable def fR {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (r : ℝ) (ω : Ω) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-ρ * s - procR M ρ B r s ω))

theorem stieltjes_congr {A : ℝ → ℝ} {f₁ f₂ : ℝ → ℝ≥0∞} (h : ∀ t, 0 ≤ t → f₁ t = f₂ t) :
    stieltjesLIntegral A f₁ = stieltjesLIntegral A f₂ := by
  unfold stieltjesLIntegral; split_ifs with hA
  · exact setLIntegral_congr_fun measurableSet_Ici (fun t ht => h t ht)
  · rfl

theorem F_meas {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (r h : ℝ) :
    Measurable (fun ω => stieltjesLIntegral (fun s => regG M B h s ω) (fR M ρ B r ω)) := by
  have e1 : (fun ω => stieltjesLIntegral (fun s => regG M B h s ω) (fR M ρ B r ω)) =
      fun ω => stieltjesLIntegral (fun s => regG M B h s ω)
        (fun t => ENNReal.ofReal (Real.exp (-ρ * t - procR M ρ B r (max t 0) ω))) := by
    funext ω
    apply stieltjes_congr
    intro t ht
    simp only [fR, max_eq_left ht]
  rw [e1]
  have hgc : ∀ ω, Continuous (fun u => M.muB * u + M.sigmaB * bm B 0 u ω) := fun ω =>
    (continuous_const.mul continuous_id).add (continuous_const.mul (bm_cont hc 0 ω))
  apply stieltjesLIntegral_measurable
  · intro ω
    have hp : (fun t => regG M B h t ω) = fun t => RankBasedSDI.LoadBalancing.skorokhodReg
        (fun s => h - (fun u => M.muB * u + M.sigmaB * bm B 0 u ω) s) t := by
      funext t; unfold regG; congr 1; funext u; ring
    rw [hp]
    exact stieltjes_ok (hgc ω) h
  · intro t; exact regG_meas M hm hc h t
  · have hu : Measurable (uncurry fun (t : ℝ) ω =>
        ENNReal.ofReal (Real.exp (-ρ * t - procR M ρ B r (max t 0) ω))) := by
      apply measurable_uncurry_of_continuous_of_measurable
      · intro ω
        set X : ℝ → ℝ := fun u => -((M.alpha ^ 2 / 2 - ρ) * u + M.alpha * bm B 1 u ω) with hX
        have hXc : Continuous X :=
          ((continuous_const.mul continuous_id).add (continuous_const.mul (bm_cont hc 1 ω))).neg
        have e : (fun t : ℝ => procR M ρ B r (max t 0) ω) =
            fun t => max r (runMax X (max t 0)) - X (max t 0) := by
          funext t; exact procR_closed M ρ hc ω r (le_max_right t 0)
        have hc2 : Continuous (fun t : ℝ => procR M ρ B r (max t 0) ω) := by
          rw [e]
          exact (continuous_const.max ((runMax_continuous hXc).comp
            (continuous_id.max continuous_const))).sub (hXc.comp (continuous_id.max continuous_const))
        exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
          ((continuous_const.mul continuous_id).sub hc2))
      · intro t
        exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.sub (procR_meas M ρ hm hc r (max t 0))))
    exact hu.comp measurable_swap

/-- Stieltjes integral comparison: for a continuous path `g`, the regulator with initial value
`h ≥ 0` has a smaller Lebesgue–Stieltjes measure than the regulator with initial value `0`. -/
theorem stieltjes_le {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (hh : 0 ≤ h)
    {f₁ f₂ : ℝ → ℝ≥0∞} (hf : ∀ s, 0 ≤ s → f₁ s ≤ f₂ s) :
    stieltjesLIntegral (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t) f₁ ≤
      stieltjesLIntegral (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => 0 - g s) t)
        f₂ := by
  set Mg := runMax g with hMg
  have hMc : Continuous Mg := runMax_continuous hg
  have hMm : Monotone Mg := runMax_mono hg
  set uh : ℝ → ℝ := fun t => max (Mg t - h) 0 with huh
  set u0 : ℝ → ℝ := fun t => max (Mg t - 0) 0 with hu0
  set uD : ℝ → ℝ := fun t => max (Mg t) 0 - max (Mg t - h) 0 with huD
  have ehz : zeroExt (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t) =
      fun t => if 0 ≤ t then uh t else 0 := by
    funext t; unfold zeroExt; split_ifs with ht
    · exact reg_eq hg h t ht
    · rfl
  have e0z : zeroExt (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => 0 - g s) t) =
      fun t => if 0 ≤ t then u0 t else 0 := by
    funext t; unfold zeroExt; split_ifs with ht
    · exact reg_eq hg 0 t ht
    · rfl
  have uhm : Monotone uh := fun a b hab => max_le_max (by linarith [hMm hab]) le_rfl
  have u0m : Monotone u0 := fun a b hab => max_le_max (by linarith [hMm hab]) le_rfl
  have uDm : Monotone uD := fun a b hab => clamp_mono hh (hMm hab)
  have uhc : Continuous uh := (hMc.sub continuous_const).max continuous_const
  have u0c : Continuous u0 := (hMc.sub continuous_const).max continuous_const
  have uDc : Continuous uD :=
    (hMc.max continuous_const).sub ((hMc.sub continuous_const).max continuous_const)
  have Ph : Monotone (zeroExt (fun t =>
      RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t)) ∧
      ∀ x, ContinuousWithinAt (zeroExt (fun t =>
        RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t)) (Ici x) x := by
    rw [ehz]; exact ⟨zext_mono uhm (fun t => le_max_right _ _), zext_rc uhc⟩
  have P0 : Monotone (zeroExt (fun t =>
      RankBasedSDI.LoadBalancing.skorokhodReg (fun s => 0 - g s) t)) ∧
      ∀ x, ContinuousWithinAt (zeroExt (fun t =>
        RankBasedSDI.LoadBalancing.skorokhodReg (fun s => 0 - g s) t)) (Ici x) x := by
    rw [e0z]; exact ⟨zext_mono u0m (fun t => le_max_right _ _), zext_rc u0c⟩
  let SD : StieltjesFunction ℝ :=
    StieltjesFunction.mk (fun t => if 0 ≤ t then uD t else 0)
      (zext_mono uDm (fun t => clamp_nonneg hh _)) (zext_rc uDc)
  have hsum : StieltjesFunction.mk _ P0.1 P0.2 = StieltjesFunction.mk _ Ph.1 Ph.2 + SD := by
    ext t
    show zeroExt _ t = zeroExt _ t + (if 0 ≤ t then uD t else 0)
    rw [ehz, e0z]
    dsimp only
    split_ifs
    · simp only [huD, huh, hu0, sub_zero]; ring
    · simp
  unfold stieltjesLIntegral
  rw [dif_pos Ph, dif_pos P0, hsum, StieltjesFunction.measure_add]
  calc ∫⁻ t in Ici 0, f₁ t ∂(StieltjesFunction.mk _ Ph.1 Ph.2).measure
      ≤ ∫⁻ t in Ici 0, f₂ t ∂(StieltjesFunction.mk _ Ph.1 Ph.2).measure :=
        setLIntegral_mono' measurableSet_Ici (fun s hs => hf s hs)
    _ ≤ ∫⁻ t in Ici 0, f₂ t ∂((StieltjesFunction.mk _ Ph.1 Ph.2).measure + SD.measure) :=
        lintegral_mono' (Measure.restrict_mono subset_rfl
          (Measure.le_add_right le_rfl)) (fun _ => le_rfl)

theorem expectG_le {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Pr : Measure Ω) {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) {r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) :
    expectG M ρ Pr B r h ≤ expectG M ρ Pr B 0 0 := by
  unfold expectG
  apply lintegral_mono
  intro ω
  set gG : ℝ → ℝ := fun u => M.muB * u + M.sigmaB * bm B 0 u ω with hgG
  have hgc : Continuous gG :=
    (continuous_const.mul continuous_id).add (continuous_const.mul (bm_cont hc 0 ω))
  have hpath : ∀ a : ℝ, (fun t => regG M B a t ω) =
      fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => a - gG s) t := by
    intro a; funext t; unfold regG; congr 1; funext u; simp only [hgG]; ring
  dsimp only
  rw [hpath h, hpath 0]
  apply stieltjes_le hgc hh
  intro s hs
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith [procR_mono' M ρ hc ω hr hs]

theorem bm_sq_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) (t : ℝ≥0) :
    ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P = (t : ℝ≥0∞) := by
  have hL := hX.toIsPreBrownianReal.hasLaw_eval t
  have h1 : ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P = ∫⁻ x, ‖x‖ₑ ^ 2 ∂(gaussianReal 0 t) :=
    hL.lintegral_comp (f := fun x : ℝ => ‖x‖ₑ ^ 2) (by fun_prop)
  rw [h1]
  have hv : variance id (gaussianReal 0 t) = t := variance_id_gaussianReal
  have hm : ∫ x, id x ∂(gaussianReal 0 t) = 0 := integral_id_gaussianReal
  have hev : evariance id (gaussianReal 0 t) = ∫⁻ x, ‖x‖ₑ ^ 2 ∂(gaussianReal 0 t) := by
    unfold evariance; rw [hm]; simp
  rw [← hev]
  have hfin := evariance_lt_top (memLp_id_gaussianReal' (μ := 0) (v := t) 2 (by norm_num))
  unfold variance at hv
  rw [← ENNReal.ofReal_toReal hfin.ne, hv, ENNReal.ofReal_coe_nnreal]

theorem pos_part_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (max (X t ω) 0) ∂P ≤ 1 + (t : ℝ≥0∞) := by
  calc ∫⁻ ω, ENNReal.ofReal (max (X t ω) 0) ∂P ≤ ∫⁻ ω, 1 + ‖X t ω‖ₑ ^ 2 ∂P := by
        apply lintegral_mono; intro ω
        show ENNReal.ofReal (max (X t ω) 0) ≤ 1 + ‖X t ω‖ₑ ^ 2
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        rcases le_total (X t ω) 0 with h | h
        · rw [max_eq_right h]; positivity
        · rw [max_eq_left h]; nlinarith
    _ = 1 + (t : ℝ≥0∞) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          bm_sq_moment hX t]


theorem discretize {A : ℝ → ℝ} {ρ : ℝ} {f : ℝ → ℝ≥0∞}
    (hA : Monotone (zeroExt A) ∧ ∀ x, ContinuousWithinAt (zeroExt A) (Ici x) x)
    (hf : ∀ s, 0 ≤ s → f s ≤ ENNReal.ofReal (Real.exp (-ρ * s))) (hρ : 0 ≤ ρ) :
    stieltjesLIntegral A f ≤
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-ρ * n)) * ENNReal.ofReal (A (n + 1)) := by
  unfold stieltjesLIntegral
  rw [dif_pos hA]
  set μ := (StieltjesFunction.mk (zeroExt A) hA.1 hA.2).measure
  calc ∫⁻ t in Ici 0, f t ∂μ ≤ ∫⁻ t in ⋃ n : ℕ, Ico (n : ℝ) (n + 1), f t ∂μ := by
        apply lintegral_mono_set
        intro s hs
        exact mem_iUnion.mpr ⟨⌊s⌋₊, Nat.floor_le hs, Nat.lt_floor_add_one s⟩
    _ ≤ ∑' n : ℕ, ∫⁻ t in Ico (n : ℝ) (n + 1), f t ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-ρ * n)) * ENNReal.ofReal (A (n + 1)) := by
        apply ENNReal.tsum_le_tsum; intro n
        calc ∫⁻ t in Ico (n : ℝ) (n + 1), f t ∂μ
            ≤ ∫⁻ t in Ico (n : ℝ) (n + 1), ENNReal.ofReal (Real.exp (-ρ * n)) ∂μ := by
              apply setLIntegral_mono' measurableSet_Ico
              intro s hs
              refine (hf s ((Nat.cast_nonneg n).trans hs.1)).trans ?_
              apply ENNReal.ofReal_le_ofReal
              apply Real.exp_le_exp.mpr
              nlinarith [hs.1]
          _ = ENNReal.ofReal (Real.exp (-ρ * n)) * μ (Ico (n : ℝ) (n + 1)) :=
              setLIntegral_const _ _
          _ ≤ ENNReal.ofReal (Real.exp (-ρ * n)) * ENNReal.ofReal (A (n + 1)) := by
              gcongr
              calc μ (Ico (n : ℝ) (n + 1)) ≤ μ (Ioc (-1) ((n : ℝ) + 1)) := by
                    apply measure_mono; intro s hs
                    exact ⟨by linarith [hs.1, (Nat.cast_nonneg n : (0:ℝ) ≤ n)], hs.2.le⟩
                _ = ENNReal.ofReal (A (n + 1)) := by
                    rw [StieltjesFunction.measure_Ioc]
                    show ENNReal.ofReal (zeroExt A ((n:ℝ) + 1) - zeroExt A (-1)) = _
                    unfold zeroExt
                    rw [if_pos (by positivity), if_neg (by norm_num), sub_zero]

/-- the running maximum of `B⁰` (positive part), as a Skorokhod regulator -/
noncomputable def Vsup {Ω : Type*} (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (t : ℝ) (ω : Ω) : ℝ :=
  RankBasedSDI.LoadBalancing.skorokhodReg (fun s => 0 - bm B 0 s ω) t

theorem Vsup_eq {Ω : Type*} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    Vsup B t ω = max (runMax (fun u => bm B 0 u ω) t - 0) 0 := by
  rw [← reg_eq (bm_cont hc 0 ω) 0 t ht]; rfl

theorem Vsup_meas {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (t : ℝ) :
    Measurable (fun ω => Vsup B t ω) := by
  set aG : ℝ → ℝ → ℝ := fun _ x => 0 - x with haG
  have e : (fun ω => Vsup B t ω) =
      (fun w => regPath aG w t) ∘ (fun ω (u : ℝ≥0) => B u ω 0) := by
    funext ω
    simp only [Function.comp, Vsup, bm]
    exact skorokhodReg_eq aG (fun u => B u ω 0) t (Continuous.continuousOn (by
      simp only [haG]; exact continuous_const.sub (bm_cont hc 0 ω)))
  rw [e]
  exact (regPath_measurable aG (fun s => by simp only [haG]; fun_prop) t).comp (path_meas hm 0)

theorem regG_le_Vsup {d : ℕ} (M : Params d) (hσ : 0 ≤ M.sigmaB) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    regG M B 0 t ω ≤ |M.muB| * t + M.sigmaB * Vsup B t ω := by
  have hbc : Continuous (fun u => bm B 0 u ω) := bm_cont hc 0 ω
  have hgc : Continuous (fun u => M.muB * u + M.sigmaB * bm B 0 u ω) :=
    (continuous_const.mul continuous_id).add (continuous_const.mul hbc)
  have e1 : regG M B 0 t ω = max (runMax (fun u => M.muB * u + M.sigmaB * bm B 0 u ω) t - 0) 0 := by
    rw [← reg_eq hgc 0 t ht]; unfold regG; congr 1; funext u; ring
  rw [e1, Vsup_eq hc ω ht, sub_zero, sub_zero]
  have hle : runMax (fun u => M.muB * u + M.sigmaB * bm B 0 u ω) t ≤
      |M.muB| * t + M.sigmaB * runMax (fun u => bm B 0 u ω) t := by
    unfold runMax
    rw [max_eq_left ht]
    apply csSup_le ((nonempty_Icc.mpr ht).image _)
    rintro _ ⟨u, hu, rfl⟩
    have h1 : bm B 0 u ω ≤ sSup ((fun u => bm B 0 u ω) '' Icc 0 t) :=
      le_csSup (isCompact_Icc.image hbc).bddAbove (mem_image_of_mem (fun u => bm B 0 u ω) hu)
    have h2 : M.muB * u ≤ |M.muB| * t :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hu.1).trans
        (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _))
    have h3 := mul_le_mul_of_nonneg_left h1 hσ
    dsimp only
    linarith
  have h4 : M.sigmaB * runMax (fun u => bm B 0 u ω) t ≤
      M.sigmaB * max (runMax (fun u => bm B 0 u ω) t) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hσ
  have h5 : 0 ≤ |M.muB| * t + M.sigmaB * max (runMax (fun u => bm B 0 u ω) t) 0 := by positivity
  exact max_le (by linarith) h5

theorem sup_set_iff {Ω : Type*} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) {c : ℝ} (hc0 : 0 < c) :
    c ≤ Vsup B t ω ↔ (c : EReal) ≤ ⨆ s ≤ t.toNNReal, ((fun s ω => B s ω 0) s ω).toEReal := by
  have hbc : Continuous (fun u => bm B 0 u ω) := bm_cont hc 0 ω
  rw [Vsup_eq hc ω ht, sub_zero]
  have hcomp : IsCompact ((fun u => bm B 0 u ω) '' Icc 0 t) := isCompact_Icc.image hbc
  have hne : ((fun u => bm B 0 u ω) '' Icc 0 t).Nonempty := (nonempty_Icc.mpr ht).image _
  have hR : runMax (fun u => bm B 0 u ω) t = sSup ((fun u => bm B 0 u ω) '' Icc 0 t) := by
    unfold runMax; rw [max_eq_left ht]
  constructor
  · intro h
    have h' : c ≤ runMax (fun u => bm B 0 u ω) t := by
      rcases le_max_iff.mp h with h | h
      · exact h
      · linarith
    obtain ⟨u, hu, hmax⟩ := hcomp.sSup_mem hne
    rw [hR, ← hmax] at h'
    have hs : u.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hu.2
    refine le_trans ?_ (le_iSup₂_of_le u.toNNReal hs le_rfl)
    exact EReal.coe_le_coe_iff.mpr h'
  · intro h
    apply le_max_of_le_left
    have : (⨆ s ≤ t.toNNReal, ((fun s ω => B s ω 0) s ω).toEReal) ≤
        ((runMax (fun u => bm B 0 u ω) t : ℝ) : EReal) := by
      apply iSup₂_le
      intro s hs
      apply EReal.coe_le_coe_iff.mpr
      rw [hR]
      have hs' : (s : ℝ) ∈ Icc 0 t := ⟨s.2, (Real.le_toNNReal_iff_coe_le ht).mp hs⟩
      have := le_csSup hcomp.bddAbove (mem_image_of_mem (fun u => bm B 0 u ω) hs')
      simpa [bm] using this
    exact EReal.coe_le_coe_iff.mp (h.trans this)

theorem E_Vsup_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hB : EthierKurtz.IsStandardBrownian P B)
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ ω, ENNReal.ofReal (Vsup B t ω) ∂P ≤ 2 * (1 + ENNReal.ofReal t) := by
  obtain ⟨hm, hc, hbr, -⟩ := hB
  have hX : IsBrownianReal (fun s ω => B s ω 0) P := hbr 0
  have hXm : Measurable (fun ω => B t.toNNReal ω 0) :=
    (PiLp.continuous_apply 2 _ 0).measurable.comp (hm _)
  have hV0 : ∀ ω, 0 ≤ Vsup B t ω := fun ω => by
    rw [Vsup_eq hc ω ht.le]; exact le_max_right _ _
  rw [lintegral_eq_lintegral_meas_le P (Eventually.of_forall hV0)
    (Vsup_meas hm hc t).aemeasurable]
  have hpos : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have step : ∀ c ∈ Ioi (0:ℝ), P {ω | c ≤ Vsup B t ω} =
      2 * P {ω | c ≤ max (B t.toNNReal ω 0) 0} := by
    intro c hc0
    have hset : {ω | c ≤ Vsup B t ω} =
        {ω | (c : EReal) ≤ ⨆ s ≤ t.toNNReal, ((fun s ω => B s ω 0) s ω).toEReal} := by
      ext ω; exact sup_set_iff hc ω ht.le hc0
    have hset2 : {ω | c ≤ max (B t.toNNReal ω 0) 0} = {ω | c ≤ (fun s ω => B s ω 0) t.toNNReal ω} := by
      ext ω; simp only [mem_setOf_eq, le_max_iff]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd h (not_le.mpr hc0)
      · exact Or.inl
    have hrefl := ProbabilityTheory.IsBrownianReal.reflection hX hpos (le_of_lt hc0)
    rw [hset, hset2]
    rw [measureReal_def, measureReal_def] at hrefl
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _), hrefl, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_toReal (measure_ne_top P _), ENNReal.ofReal_ofNat]
  rw [setLIntegral_congr_fun measurableSet_Ioi step, lintegral_const_mul' _ _ (by norm_num)]
  have hlc := lintegral_eq_lintegral_meas_le (f := fun ω => max (B t.toNNReal ω 0) 0) P
    (Eventually.of_forall (fun ω => le_max_right _ _)) (hXm.max measurable_const).aemeasurable
  rw [← hlc]
  gcongr
  have := pos_part_moment hX t.toNNReal
  simpa [ENNReal.ofReal] using this

theorem E_regG_le {d : ℕ} (M : Params d) (hσ : 0 ≤ M.sigmaB) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hB : EthierKurtz.IsStandardBrownian P B)
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ ω, ENNReal.ofReal (regG M B 0 t ω) ∂P ≤
      ENNReal.ofReal (|M.muB| * t) + ENNReal.ofReal M.sigmaB * (2 * (1 + ENNReal.ofReal t)) := by
  have hm := hB.1
  have hc := hB.2.1
  calc ∫⁻ ω, ENNReal.ofReal (regG M B 0 t ω) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (|M.muB| * t) + ENNReal.ofReal M.sigmaB * ENNReal.ofReal (Vsup B t ω) ∂P := by
        apply lintegral_mono; intro ω
        show ENNReal.ofReal (regG M B 0 t ω) ≤
          ENNReal.ofReal (|M.muB| * t) + ENNReal.ofReal M.sigmaB * ENNReal.ofReal (Vsup B t ω)
        have hV0 : 0 ≤ Vsup B t ω := by rw [Vsup_eq hc ω ht.le]; exact le_max_right _ _
        rw [← ENNReal.ofReal_mul hσ, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (regG_le_Vsup M hσ hc ω ht.le)
    _ = ENNReal.ofReal (|M.muB| * t) + ENNReal.ofReal M.sigmaB * ∫⁻ ω, ENNReal.ofReal (Vsup B t ω) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ (Vsup_meas hm hc t).ennreal_ofReal]
    _ ≤ _ := by gcongr; exact E_Vsup_le hB ht

theorem expectG_zero_finite {d : ℕ} (M : Params d) (hM : M.Standing) {ρ : ℝ} (hρ : 0 < ρ)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hB : EthierKurtz.IsStandardBrownian Pr B) :
    expectG M ρ Pr B 0 0 < ∞ := by
  have hσ : 0 ≤ M.sigmaB := hM.2.2.2.2.1
  have hm := hB.1
  have hc := hB.2.1
  have hgc : ∀ ω, Continuous (fun u => M.muB * u + M.sigmaB * bm B 0 u ω) := fun ω =>
    (continuous_const.mul continuous_id).add (continuous_const.mul (bm_cont hc 0 ω))
  have hpath : ∀ ω, (fun t => regG M B 0 t ω) = fun t => RankBasedSDI.LoadBalancing.skorokhodReg
      (fun s => 0 - (fun u => M.muB * u + M.sigmaB * bm B 0 u ω) s) t := by
    intro ω; funext t; unfold regG; congr 1; funext u; ring
  set a : ℕ → ℝ := fun n => Real.exp (-ρ * n) *
    (|M.muB| * (n + 1) + M.sigmaB * (2 * (1 + (n + 1)))) with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => by simp only [ha]; positivity
  have hsum : Summable a := by
    set K : ℝ := |M.muB| + 4 * M.sigmaB
    have hs : Summable (fun n : ℕ => K * ((n : ℝ) ^ 1 * Real.exp (-ρ * n) +
        (n : ℝ) ^ 0 * Real.exp (-ρ * n))) :=
      ((Real.summable_pow_mul_exp_neg_nat_mul 1 hρ).add
        (Real.summable_pow_mul_exp_neg_nat_mul 0 hρ)).mul_left K
    refine hs.of_nonneg_of_le ha0 (fun n => ?_)
    simp only [ha, pow_one, pow_zero, one_mul]
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have he : 0 < Real.exp (-ρ * n) := Real.exp_pos _
    have hK : |M.muB| * (n + 1) + M.sigmaB * (2 * (1 + (n + 1))) ≤ K * (n + 1) := by
      simp only [K]; nlinarith [abs_nonneg M.muB]
    nlinarith
  have hterm : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-ρ * n)) *
      (ENNReal.ofReal (|M.muB| * ((n:ℝ) + 1)) + ENNReal.ofReal M.sigmaB *
        (2 * (1 + ENNReal.ofReal ((n:ℝ) + 1)))) = ENNReal.ofReal (a n) := by
    intro n
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    symm
    simp only [ha]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_add (p := |M.muB| * ((n:ℝ) + 1)) (q := M.sigmaB * (2 * (1 + ((n:ℝ) + 1))))
        (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := M.sigmaB) hσ, ENNReal.ofReal_mul (p := (2:ℝ)) (by norm_num),
      ENNReal.ofReal_add (p := (1:ℝ)) (q := (n:ℝ) + 1) zero_le_one (by positivity),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  calc expectG M ρ Pr B 0 0
      ≤ ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (Real.exp (-ρ * n)) *
          ENNReal.ofReal (regG M B 0 (n + 1) ω) ∂Pr := by
        unfold expectG
        apply lintegral_mono; intro ω
        dsimp only
        have hok := stieltjes_ok (hgc ω) 0
        rw [← hpath ω] at hok
        exact discretize hok (fun s hs => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (by linarith [procR_nonneg M ρ hc ω 0 hs]))) hρ.le
    _ = ∑' n : ℕ, ENNReal.ofReal (Real.exp (-ρ * n)) *
          ∫⁻ ω, ENNReal.ofReal (regG M B 0 (n + 1) ω) ∂Pr := by
        rw [lintegral_tsum (fun n => (((regG_meas M hm hc 0 _).ennreal_ofReal).const_mul _).aemeasurable)]
        congr 1; funext n
        rw [lintegral_const_mul _ (regG_meas M hm hc 0 _).ennreal_ofReal]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-ρ * n)) *
          (ENNReal.ofReal (|M.muB| * ((n:ℝ) + 1)) + ENNReal.ofReal M.sigmaB *
            (2 * (1 + ENNReal.ofReal ((n:ℝ) + 1)))) := by
        apply ENNReal.tsum_le_tsum; intro n
        gcongr
        exact E_regG_le M hσ hB (by positivity)
    _ = ∑' n : ℕ, ENNReal.ofReal (a n) := by congr 1; funext n; exact hterm n
    _ = ENNReal.ofReal (∑' n, a n) := (ENNReal.ofReal_tsum_of_nonneg ha0 hsum).symm
    _ < ∞ := ENNReal.ofReal_lt_top

theorem gauss_half : (gaussianReal 0 1) (Ioi 0) + (gaussianReal 0 1) (Ioi 0) = 1 := by
  set N := gaussianReal 0 1 with hN
  haveI : NullSingletonClass N := nullSingletonClass_gaussianReal one_ne_zero
  have hsym : N (Iic 0) = N (Ioi 0) := by
    have hm : N.map (fun x => -x) = N := by rw [hN, gaussianReal_map_neg, neg_zero]
    have h1 : N (Iic 0) = N (Iio 0) := by
      rw [← Iio_union_right, measure_union (by simp) (measurableSet_singleton 0),
        measure_singleton, add_zero]
    calc N (Iic 0) = N (Iio 0) := h1
      _ = (N.map (fun x => -x)) (Iio 0) := by rw [hm]
      _ = N ((fun x => -x) ⁻¹' Iio 0) := Measure.map_apply measurable_neg measurableSet_Iio
      _ = N (Ioi 0) := by congr 1; ext x; simp
  have := measure_add_measure_compl (μ := N) (measurableSet_Iic (a := (0:ℝ)))
  rw [compl_Iic, hsym, measure_univ] at this
  exact this

theorem rat_approx {g : ℝ → ℝ} (hg : Continuous g) {s t c : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t)
    (ht : 0 < t) (h : c < g s) : ∃ q : ℚ, 0 ≤ (q:ℝ) ∧ (q:ℝ) ≤ t ∧ c < g q := by
  have hev : ∀ᶠ u in 𝓝 s, c < g u := hg.continuousAt.eventually (lt_mem_nhds h)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hlt : max (s - δ) 0 < min (s + δ) t := by
    apply max_lt <;> apply lt_min <;> linarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  refine ⟨q, (le_max_right _ _).trans hq1.le, hq2.le.trans (min_le_right _ _), ?_⟩
  apply hball
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [le_max_left (s - δ) 0, min_le_left (s + δ) t]

/-- the event that `a s + σ X_s > 0` for some rational `s ∈ [0, ε]` -/
def Aev {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (a σ ε : ℝ) : Set Ω :=
  {ω | ∃ q : ℚ, 0 ≤ (q:ℝ) ∧ (q:ℝ) ≤ ε ∧ 0 < a * q + σ * X (q:ℝ).toNNReal ω}

theorem Aev_meas {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable (X t)) (a σ ε : ℝ) : MeasurableSet (Aev X a σ ε) := by
  have : Aev X a σ ε = ⋃ q : ℚ, ⋃ (_ : 0 ≤ (q:ℝ) ∧ (q:ℝ) ≤ ε),
      {ω | 0 < a * q + σ * X (q:ℝ).toNNReal ω} := by
    ext ω; simp [Aev, and_assoc]
  rw [this]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const (((hm _).const_mul σ).const_add _)

theorem Aev_mono {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {a σ ε ε' : ℝ} (h : ε ≤ ε') :
    Aev X a σ ε ⊆ Aev X a σ ε' := by
  rintro ω ⟨q, h0, h1, h2⟩; exact ⟨q, h0, h1.trans h, h2⟩

/-- Brownian motion with drift becomes positive immediately: almost surely, for every `ε > 0` there
is `s ∈ [0, ε]` with `a s + σ X_s > 0`. -/
theorem drifted_immediately_positive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, Continuous (fun t => X t ω)) (a σ : ℝ)
    (hσ : 0 < σ) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ s : ℝ≥0, (s : ℝ) ≤ ε ∧ 0 < a * s + σ * X s ω := by
  set N := gaussianReal 0 1 with hN
  set x : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1) with hx
  have hxpos : ∀ n, 0 < x n := fun n => by simp only [hx]; positivity
  set δ : ℕ → ℝ := fun n => σ * x n / (|a| + 1) with hδ
  have hδpos : ∀ n, 0 < δ n := fun n => by
    simp only [hδ]; have := hxpos n; positivity
  set t : ℕ → ℝ := fun n => δ n ^ 2 with htd
  have htpos : ∀ n, 0 < t n := fun n => by simp only [htd]; have := hδpos n; positivity
  set c : ℕ → ℝ := fun n => δ n * x n with hcd
  -- the key estimate: P (Aev t_n)ᶜ ≤ 1 - 2 N(Ici x_n)
  have hlaw : ∀ n, P {ω | c n ≤ X (t n).toNNReal ω} = N (Ici (x n)) := by
    intro n
    have hL := hX.toIsPreBrownianReal.hasLaw_eval (t n).toNNReal
    have hmap : N.map (fun y => Real.sqrt (t n) * y) = gaussianReal 0 (t n).toNNReal := by
      rw [hN, gaussianReal_map_const_mul, mul_zero]
      congr 1
      ext
      simp only [NNReal.coe_mk, NNReal.coe_one, mul_one,
        Real.coe_toNNReal _ (htpos n).le]
      exact Real.sq_sqrt (htpos n).le
    have hsq : Real.sqrt (t n) = δ n := by
      simp only [htd]; exact Real.sqrt_sq (hδpos n).le
    calc P {ω | c n ≤ X (t n).toNNReal ω} = P (X (t n).toNNReal ⁻¹' Ici (c n)) := rfl
      _ = (P.map (X (t n).toNNReal)) (Ici (c n)) :=
          (Measure.map_apply (hm _) measurableSet_Ici).symm
      _ = (N.map (fun y => Real.sqrt (t n) * y)) (Ici (c n)) := by rw [hL.map_eq, hmap]
      _ = N ((fun y => Real.sqrt (t n) * y) ⁻¹' Ici (c n)) :=
          Measure.map_apply (measurable_const.mul measurable_id) measurableSet_Ici
      _ = N (Ici (x n)) := by
          congr 1; ext y
          simp only [mem_preimage, mem_Ici, hsq, hcd]
          constructor
          · intro h; exact le_of_mul_le_mul_left h (hδpos n)
          · intro h; exact mul_le_mul_of_nonneg_left h (hδpos n).le
  have hsub : ∀ n, {ω | ((c n : ℝ) : EReal) ≤ ⨆ s ≤ (t n).toNNReal, (X s ω).toEReal} ⊆
      Aev X a σ (t n) := by
    intro n ω hω
    have hc' : |a| * t n / σ < c n := by
      simp only [hcd, htd, hδ]
      have h1 := hxpos n
      rw [div_lt_iff₀ hσ]
      have h2 : 0 < |a| + 1 := by positivity
      field_simp
      nlinarith [abs_nonneg a, mul_pos h1 h1, mul_pos (mul_pos h1 h1) hσ]
    have hlt : ((|a| * t n / σ : ℝ) : EReal) < ⨆ s ≤ (t n).toNNReal, (X s ω).toEReal :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hc') hω
    obtain ⟨s, hs⟩ := lt_iSup_iff.mp hlt
    obtain ⟨hst, hs2⟩ := lt_iSup_iff.mp hs
    have hs3 : |a| * t n / σ < X s ω := EReal.coe_lt_coe_iff.mp hs2
    have hg : Continuous (fun u : ℝ => X u.toNNReal ω) := (hc ω).comp continuous_real_toNNReal
    have hst' : (s : ℝ) ≤ t n := (Real.le_toNNReal_iff_coe_le (htpos n).le).mp hst
    obtain ⟨q, hq0, hqt, hq⟩ := rat_approx (c := |a| * t n / σ) hg s.2 hst' (htpos n)
      (by convert hs3 using 2; simp)
    refine ⟨q, hq0, hqt, ?_⟩
    have : -(|a| * t n) ≤ a * q := by
      have e1 : -|a| * q ≤ a * q := mul_le_mul_of_nonneg_right (neg_abs_le a) hq0
      have e2 : |a| * q ≤ |a| * t n := mul_le_mul_of_nonneg_left hqt (abs_nonneg a)
      linarith
    have h4 := (div_lt_iff₀ hσ).mp hq
    nlinarith
  have hbound : ∀ n, P (Aev X a σ (t n))ᶜ ≤ 1 - 2 * N (Ici (x n)) := by
    intro n
    rw [prob_compl_eq_one_sub (Aev_meas hm a σ (t n))]
    gcongr
    have hrefl := ProbabilityTheory.IsBrownianReal.reflection hX
      (Real.toNNReal_pos.mpr (htpos n)) (c := c n) (by have := hδpos n; have := hxpos n; positivity)
    rw [measureReal_def, measureReal_def] at hrefl
    have heq : P {ω | ((c n : ℝ) : EReal) ≤ ⨆ s ≤ (t n).toNNReal, (X s ω).toEReal} =
        2 * P {ω | c n ≤ X (t n).toNNReal ω} := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), hrefl, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_toReal (measure_ne_top P _), ENNReal.ofReal_ofNat]
    rw [← hlaw n, ← heq]
    exact measure_mono (hsub n)
  -- limit
  have hmono : Monotone (fun n => Ici (x n)) := by
    intro m n hmn
    apply Ici_subset_Ici.mpr
    simp only [hx]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hmn 1
  have hU : (⋃ n, Ici (x n)) = Ioi 0 := by
    ext y; simp only [mem_iUnion, mem_Ici, mem_Ioi]
    constructor
    · rintro ⟨n, hn⟩; exact (hxpos n).trans_le hn
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hy
      exact ⟨n, by simp only [hx]; exact hn.le⟩
  have hlim : Tendsto (fun n => N (Ici (x n))) atTop (𝓝 (N (Ioi 0))) := by
    have := tendsto_measure_iUnion_atTop (μ := N) hmono
    rw [hU] at this
    exact this
  have hlim2 : Tendsto (fun n => 1 - 2 * N (Ici (x n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => 2 * N (Ici (x n))) atTop (𝓝 (2 * N (Ioi 0))) :=
      ENNReal.Tendsto.const_mul hlim (Or.inr (by norm_num))
    have h2 := ENNReal.Tendsto.sub tendsto_const_nhds h1 (Or.inl ENNReal.one_ne_top)
    rw [two_mul, gauss_half, tsub_self] at h2
    exact h2
  -- each complement is null
  have hnull : ∀ m : ℕ, P (Aev X a σ (t m))ᶜ = 0 := by
    intro m
    apply le_antisymm _ zero_le
    apply ge_of_tendsto hlim2
    filter_upwards [eventually_ge_atTop m] with n hn
    refine le_trans (measure_mono ?_) (hbound n)
    apply compl_subset_compl.mpr
    apply Aev_mono
    simp only [htd, hδ, hx]
    have h1 : 1 / ((n:ℝ) + 1) ≤ 1 / ((m:ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have h2 : 0 ≤ 1 / ((n:ℝ) + 1) := by positivity
    have h3 : 0 < |a| + 1 := by positivity
    gcongr
  have hall : P (⋃ m : ℕ, (Aev X a σ (t m))ᶜ) = 0 := measure_iUnion_null hnull
  rw [ae_iff]
  apply measure_mono_null _ hall
  intro ω hω
  simp only [mem_setOf_eq, not_forall] at hω
  obtain ⟨ε, hε, hno⟩ := hω
  -- find m with t m ≤ ε
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have hx0 : Tendsto x atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have : Tendsto (fun n => (σ * x n / (|a| + 1)) ^ 2) atTop (𝓝 ((σ * 0 / (|a| + 1)) ^ 2)) :=
      (((hx0.const_mul σ).div_const _).pow 2)
    simpa [htd, hδ] using this
  obtain ⟨m, hm'⟩ := (ht0.eventually (gt_mem_nhds hε)).exists
  refine mem_iUnion.mpr ⟨m, fun hA => ?_⟩
  obtain ⟨q, hq0, hqt, hq⟩ := hA
  apply hno
  refine ⟨(q:ℝ).toNNReal, ?_, ?_⟩
  · rw [Real.coe_toNNReal _ hq0]; linarith
  · rw [Real.coe_toNNReal _ hq0]; exact hq


/-! ## The Neumann condition `φ_h(r, 0) = β e^{-r}` -/

/-- the difference path `D^h = G^0 − G^h` of two Skorokhod regulators -/
noncomputable def Dp (g : ℝ → ℝ) (h t : ℝ) : ℝ :=
  RankBasedSDI.LoadBalancing.skorokhodReg (fun s => 0 - g s) t -
    RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t

theorem Dp_zext {g : ℝ → ℝ} (hg : Continuous g) (h : ℝ) :
    zeroExt (Dp g h) =
      fun t => if 0 ≤ t then max (runMax g t) 0 - max (runMax g t - h) 0 else 0 := by
  funext t; unfold zeroExt Dp; split_ifs with ht
  · rw [reg_eq hg 0 t ht, reg_eq hg h t ht, sub_zero]
  · rfl

theorem Dp_ok {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (hh : 0 ≤ h) :
    Monotone (zeroExt (Dp g h)) ∧ ∀ x, ContinuousWithinAt (zeroExt (Dp g h)) (Ici x) x := by
  rw [Dp_zext hg h]
  refine ⟨zext_mono (u := fun t => max (runMax g t) 0 - max (runMax g t - h) 0)
    (fun a b hab => clamp_mono hh (runMax_mono hg hab)) (fun t => clamp_nonneg hh _),
    zext_rc (u := fun t => max (runMax g t) 0 - max (runMax g t - h) 0) ?_⟩
  exact ((runMax_continuous hg).max continuous_const).sub
    (((runMax_continuous hg).sub continuous_const).max continuous_const)

theorem Dp_split {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (hh : 0 ≤ h) (f : ℝ → ℝ≥0∞) :
    stieltjesLIntegral (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => 0 - g s) t) f =
      stieltjesLIntegral (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t) f +
        stieltjesLIntegral (Dp g h) f := by
  have P1 := stieltjes_ok hg 0
  have P2 := stieltjes_ok hg h
  have PD := Dp_ok hg hh
  have hsum : StieltjesFunction.mk _ P1.1 P1.2 = StieltjesFunction.mk _ P2.1 P2.2 +
      StieltjesFunction.mk _ PD.1 PD.2 := by
    ext t
    show zeroExt _ t = zeroExt _ t + zeroExt (Dp g h) t
    unfold zeroExt Dp
    split_ifs with ht
    · ring
    · simp
  unfold stieltjesLIntegral
  rw [dif_pos P1, dif_pos P2, dif_pos PD, hsum, StieltjesFunction.measure_add,
    Measure.restrict_add, lintegral_add_measure]

theorem Dp_val {g : ℝ → ℝ} (hg : Continuous g) {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hm : h ≤ runMax g t) : zeroExt (Dp g h) t = h := by
  rw [Dp_zext hg h]
  simp only [if_pos ht]
  rw [max_eq_left (by linarith : (0:ℝ) ≤ runMax g t),
    max_eq_left (by linarith : (0:ℝ) ≤ runMax g t - h)]
  ring

theorem Dp_le {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (hh : 0 ≤ h) (t : ℝ) :
    zeroExt (Dp g h) t ≤ h := by
  rw [Dp_zext hg h]
  dsimp only
  split_ifs
  · rcases le_total (runMax g t) 0 with h1 | h1
    · rw [max_eq_right h1, max_eq_right (by linarith : runMax g t - h ≤ 0)]; linarith
    · rw [max_eq_left h1]; linarith [le_max_left (runMax g t - h) 0]
  · exact hh

theorem Dp_neg {g : ℝ → ℝ} {h t : ℝ} (ht : t < 0) : zeroExt (Dp g h) t = 0 := by
  unfold zeroExt; rw [if_neg (not_le.mpr ht)]

theorem Dp_meas_Icc {g : ℝ → ℝ} (hg : Continuous g) {h δ : ℝ} (hh : 0 ≤ h) (hδ : 0 ≤ δ)
    (hm : h ≤ runMax g δ) :
    (StieltjesFunction.mk _ (Dp_ok hg hh).1 (Dp_ok hg hh).2).measure (Icc 0 δ) =
      ENNReal.ofReal h := by
  rw [StieltjesFunction.measure_Icc]
  have hl : leftLim (StieltjesFunction.mk _ (Dp_ok hg hh).1 (Dp_ok hg hh).2) 0 = 0 := by
    apply leftLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (Dp_neg ht).symm
  rw [hl]
  show ENNReal.ofReal (zeroExt (Dp g h) δ - 0) = _
  rw [Dp_val hg hh hδ hm, sub_zero]

theorem Dp_meas_Ioi {g : ℝ → ℝ} (hg : Continuous g) {h δ : ℝ} (hh : 0 ≤ h) (hδ : 0 ≤ δ)
    (hm : h ≤ runMax g δ) :
    (StieltjesFunction.mk _ (Dp_ok hg hh).1 (Dp_ok hg hh).2).measure (Ioi δ) = 0 := by
  have hU : Ioi δ = ⋃ N : ℕ, Ioc δ (δ + N) := by
    ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro ht; obtain ⟨N, hN⟩ := exists_nat_ge (t - δ); exact ⟨N, ht, by linarith⟩
    · rintro ⟨N, h1, -⟩; exact h1
  rw [hU]
  apply measure_iUnion_null
  intro N
  rw [StieltjesFunction.measure_Ioc]
  show ENNReal.ofReal (zeroExt (Dp g h) (δ + N) - zeroExt (Dp g h) δ) = 0
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  rw [Dp_val hg hh (by linarith) (hm.trans (runMax_mono hg (by linarith))), Dp_val hg hh hδ hm,
    sub_self, ENNReal.ofReal_zero]

theorem Dp_meas_Ici {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (hh : 0 ≤ h) :
    (StieltjesFunction.mk _ (Dp_ok hg hh).1 (Dp_ok hg hh).2).measure (Ici 0) ≤
      ENNReal.ofReal h := by
  set SD := StieltjesFunction.mk _ (Dp_ok hg hh).1 (Dp_ok hg hh).2
  calc SD.measure (Ici 0) ≤ SD.measure (⋃ N : ℕ, Ioc (-1 : ℝ) N) := by
          apply measure_mono
          intro t ht
          obtain ⟨N, hN⟩ := exists_nat_ge t
          exact mem_iUnion.mpr ⟨N, by linarith [mem_Ici.mp ht], hN⟩
      _ = ⨆ N : ℕ, SD.measure (Ioc (-1 : ℝ) N) := by
          apply Monotone.measure_iUnion
          intro m n hmn; exact Ioc_subset_Ioc le_rfl (by exact_mod_cast hmn)
      _ ≤ ENNReal.ofReal h := by
          apply iSup_le; intro N
          rw [StieltjesFunction.measure_Ioc]
          apply ENNReal.ofReal_le_ofReal
          show zeroExt (Dp g h) N - zeroExt (Dp g h) (-1) ≤ h
          rw [Dp_neg (by norm_num : (-1:ℝ) < 0)]
          linarith [Dp_le hg hh (N:ℝ)]

theorem Dp_int_le {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (hh : 0 ≤ h) {f : ℝ → ℝ≥0∞}
    (hf : ∀ s, 0 ≤ s → f s ≤ 1) : stieltjesLIntegral (Dp g h) f ≤ ENNReal.ofReal h := by
  unfold stieltjesLIntegral
  rw [dif_pos (Dp_ok hg hh)]
  calc _ ≤ ∫⁻ t in Ici 0, 1 ∂(StieltjesFunction.mk _ (Dp_ok hg hh).1 (Dp_ok hg hh).2).measure :=
        setLIntegral_mono' measurableSet_Ici (fun s hs => hf s hs)
    _ = _ := setLIntegral_one _
    _ ≤ _ := Dp_meas_Ici hg hh

/-- pathwise: if `g` becomes positive immediately, `(1/h) ∫ f dD^h → f(0)` as `h ↓ 0`. -/
theorem Dp_limit {g : ℝ → ℝ} (hg : Continuous g)
    (hpos : ∀ δ : ℝ, 0 < δ → ∃ s, 0 ≤ s ∧ s ≤ δ ∧ 0 < g s)
    {f : ℝ → ℝ≥0∞} {L : ℝ≥0∞} (hL : L ≠ ⊤) (hf : ContinuousWithinAt f (Ici 0) 0)
    (hf0 : f 0 = L) :
    Tendsto (fun h => stieltjesLIntegral (Dp g h) f / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 L) := by
  apply ENNReal.tendsto_nhds_of_Icc
  intro ε hε
  have hnb : Icc (L - ε) (L + ε) ∈ 𝓝 (f 0) := by rw [hf0]; exact ENNReal.Icc_mem_nhds hL hε.ne'
  have h1 : f ⁻¹' Icc (L - ε) (L + ε) ∈ 𝓝[Ici 0] 0 := hf hnb
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.mp h1
  set δ := η / 2 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨s0, hs0, hs0δ, hgs⟩ := hpos δ hδ
  have hmpos : 0 < runMax g δ := by
    have : g s0 ≤ runMax g δ := by
      unfold runMax
      apply le_csSup ((isCompact_Icc.image hg).bddAbove)
      exact mem_image_of_mem g ⟨hs0, by rw [max_eq_left hδ.le]; exact hs0δ⟩
    linarith
  have hfδ : ∀ s ∈ Icc 0 δ, f s ∈ Icc (L - ε) (L + ε) := by
    intro s hs
    apply hball
    refine ⟨?_, hs.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2]
  filter_upwards [Ioo_mem_nhdsGT hmpos] with h hh
  have hh0 : 0 ≤ h := hh.1.le
  have hm : h ≤ runMax g δ := hh.2.le
  have hdisj : Disjoint (Icc (0:ℝ) δ) (Ioi δ) :=
    disjoint_left.mpr (fun x hx hx' => (not_lt.mpr hx.2) hx')
  have hJ : stieltjesLIntegral (Dp g h) f =
      ∫⁻ t in Icc 0 δ, f t ∂(StieltjesFunction.mk _ (Dp_ok hg hh0).1 (Dp_ok hg hh0).2).measure := by
    unfold stieltjesLIntegral
    rw [dif_pos (Dp_ok hg hh0), ← Icc_union_Ioi_eq_Ici hδ.le, lintegral_union measurableSet_Ioi hdisj,
      setLIntegral_measure_zero _ _ (Dp_meas_Ioi hg hh0 hδ.le hm), add_zero]
  have hne0 : ENNReal.ofReal h ≠ 0 := (ENNReal.ofReal_pos.mpr hh.1).ne'
  have hMeas := Dp_meas_Icc hg hh0 hδ.le hm
  constructor
  · rw [ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top), hJ, ← hMeas,
      ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Icc (fun s hs => (hfδ s hs).1)
  · apply ENNReal.div_le_of_le_mul
    rw [hJ, ← hMeas, ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Icc (fun s hs => (hfδ s hs).2)

/-- the driving path `µ_B u + σ_B B⁰_u` of `G^h` -/
noncomputable def gB {d : ℕ} (M : Params d) {Ω : Type*} (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3))
    (ω : Ω) (u : ℝ) : ℝ :=
  M.muB * u + M.sigmaB * bm B 0 u ω

theorem gB_cont {d : ℕ} (M : Params d) {Ω : Type*} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) : Continuous (gB M B ω) :=
  (continuous_const.mul continuous_id).add (continuous_const.mul (bm_cont hc 0 ω))

theorem regG_eq {d : ℕ} (M : Params d) {Ω : Type*} (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3))
    (ω : Ω) (h t : ℝ) :
    regG M B h t ω = RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - gB M B ω s) t := by
  unfold regG gB; congr 1; funext u; ring

theorem regG_fun_eq {d : ℕ} (M : Params d) {Ω : Type*} (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3))
    (ω : Ω) (h : ℝ) :
    (fun t => regG M B h t ω) =
      fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - gB M B ω s) t := by
  funext t; exact regG_eq M B ω h t

/-- `J_h(ω) = ∫ e^{-ρs-R^r_s} d(G^0 − G^h)_s` -/
noncomputable def Jh {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (r h : ℝ) (ω : Ω) : ℝ≥0∞ :=
  stieltjesLIntegral (Dp (gB M B ω) h) (fR M ρ B r ω)

theorem fRmax_meas {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (r : ℝ) :
    Measurable (uncurry fun (t : ℝ) ω =>
        ENNReal.ofReal (Real.exp (-ρ * t - procR M ρ B r (max t 0) ω))) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · intro ω
    set X : ℝ → ℝ := fun u => -((M.alpha ^ 2 / 2 - ρ) * u + M.alpha * bm B 1 u ω) with hX
    have hXc : Continuous X :=
      ((continuous_const.mul continuous_id).add (continuous_const.mul (bm_cont hc 1 ω))).neg
    have e : (fun t : ℝ => procR M ρ B r (max t 0) ω) =
        fun t => max r (runMax X (max t 0)) - X (max t 0) := by
      funext t; exact procR_closed M ρ hc ω r (le_max_right t 0)
    have hc2 : Continuous (fun t : ℝ => procR M ρ B r (max t 0) ω) := by
      rw [e]
      exact (continuous_const.max ((runMax_continuous hXc).comp
        (continuous_id.max continuous_const))).sub (hXc.comp (continuous_id.max continuous_const))
    exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub hc2))
  · intro t
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.sub (procR_meas M ρ hm hc r (max t 0))))

theorem Jh_meas {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (r : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    Measurable (fun ω => Jh M ρ B r h ω) := by
  have e1 : (fun ω => Jh M ρ B r h ω) = fun ω => stieltjesLIntegral (Dp (gB M B ω) h)
        (fun t => ENNReal.ofReal (Real.exp (-ρ * t - procR M ρ B r (max t 0) ω))) := by
    funext ω; unfold Jh; apply stieltjes_congr; intro t ht; simp only [fR, max_eq_left ht]
  rw [e1]
  apply stieltjesLIntegral_measurable (A := fun ω => Dp (gB M B ω) h)
  · intro ω; exact Dp_ok (gB_cont M hc ω) hh
  · intro t
    have : (fun ω => Dp (gB M B ω) h t) = fun ω => regG M B 0 t ω - regG M B h t ω := by
      funext ω; unfold Dp; rw [regG_eq, regG_eq]
    rw [this]; exact (regG_meas M hm hc 0 t).sub (regG_meas M hm hc h t)
  · exact (fRmax_meas M ρ hm hc r).comp measurable_swap

theorem fR_le_one {d : ℕ} (M : Params d) {ρ : ℝ} (hρ : 0 < ρ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω))
    (r : ℝ) (ω : Ω) (s : ℝ) (hs : 0 ≤ s) : fR M ρ B r ω s ≤ 1 := by
  unfold fR
  apply ENNReal.ofReal_le_one.mpr
  apply Real.exp_le_one_iff.mpr
  have := procR_nonneg M ρ hc ω r hs
  nlinarith [mul_nonneg hρ.le hs]

theorem fR_cont {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω))
    (ω : Ω) {r : ℝ} (hr : 0 ≤ r) (h0 : bm B 1 0 ω = 0) :
    ContinuousWithinAt (fR M ρ B r ω) (Ici 0) 0 ∧
      fR M ρ B r ω 0 = ENNReal.ofReal (Real.exp (-r)) := by
  have hXc : Continuous (fun u => -((M.alpha ^ 2 / 2 - ρ) * u + M.alpha * bm B 1 u ω)) :=
    ((continuous_const.mul continuous_id).add (continuous_const.mul (bm_cont hc 1 ω))).neg
  have hcont : Continuous (fun t => ENNReal.ofReal (Real.exp (-ρ * t -
      (max r (runMax (fun u => -((M.alpha ^ 2 / 2 - ρ) * u + M.alpha * bm B 1 u ω)) t) -
        -((M.alpha ^ 2 / 2 - ρ) * t + M.alpha * bm B 1 t ω))))) :=
    ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub
        ((continuous_const.max (runMax_continuous hXc)).sub hXc)))
  constructor
  · refine hcont.continuousWithinAt.congr (fun y hy => ?_) ?_
    · unfold fR; rw [procR_closed M ρ hc ω r hy]
    · unfold fR; rw [procR_closed M ρ hc ω r le_rfl]
  · have hR0 : runMax (fun u => -((M.alpha ^ 2 / 2 - ρ) * u + M.alpha * bm B 1 u ω)) 0 = 0 := by
      unfold runMax
      rw [max_self, Icc_self, image_singleton, csSup_singleton, h0]
      ring
    have hp : procR M ρ B r 0 ω = r := by
      rw [procR_closed M ρ hc ω r le_rfl, hR0, max_eq_left hr, h0]; ring
    unfold fR; rw [hp, mul_zero, zero_sub]

theorem phi_neumann_h' {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hσB : M.sigmaB ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ∀ r : ℝ, 0 ≤ r → pd2₂ (phiRep M ρ Pr B) (Ici 0) r 0 = M.beta * Real.exp (-r) := by
  intro r hr
  have hm := hB.1
  have hc := hB.2.1
  have hbr := hB.2.2.1
  have hσ : 0 < M.sigmaB := lt_of_le_of_ne hM.2.2.2.2.1 (Ne.symm hσB)
  set L := ENNReal.ofReal (Real.exp (-r)) with hL
  -- pathwise limit, almost surely
  have hae : ∀ᵐ ω ∂Pr, Tendsto (fun h => Jh M ρ B r h ω / ENNReal.ofReal h) (𝓝[>] 0) (𝓝 L) := by
    have h1 := drifted_immediately_positive (hbr 0)
      (fun t => (PiLp.continuous_apply 2 _ 0).measurable.comp (hm t))
      (fun ω => (PiLp.continuous_apply 2 _ 0).comp (hc ω)) M.muB M.sigmaB hσ
    have h2 := (hbr 1).toIsPreBrownianReal.eval_zero_ae_eq_zero
    filter_upwards [h1, h2] with ω hω1 hω2
    have hb10 : bm B 1 0 ω = 0 := by simp only [bm, Real.toNNReal_zero]; exact hω2
    obtain ⟨hfc, hf0⟩ := fR_cont M ρ hc ω hr hb10
    apply Dp_limit (gB_cont M hc ω) _ ENNReal.ofReal_ne_top hfc hf0
    intro δ hδ
    obtain ⟨s, hs, hpos⟩ := hω1 δ hδ
    refine ⟨s, s.2, hs, ?_⟩
    simp only [gB, bm, Real.toNNReal_coe]; exact hpos
  -- dominated convergence
  have hlimI : Tendsto (fun h => ∫⁻ ω, Jh M ρ B r h ω / ENNReal.ofReal h ∂Pr) (𝓝[>] 0)
      (𝓝 (∫⁻ _ω, L ∂Pr)) := by
    apply tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact (Jh_meas M ρ hm hc r (le_of_lt hh)).div_const _
    · filter_upwards [self_mem_nhdsWithin] with h hh
      refine ae_of_all _ (fun ω => ENNReal.div_le_of_le_mul ?_)
      rw [one_mul]
      exact Dp_int_le (gB_cont M hc ω) (le_of_lt hh) (fR_le_one M hρ0 hc r ω)
    · simp
    · exact hae
  rw [lintegral_const, measure_univ, mul_one] at hlimI
  -- splitting the expectation
  have hsplit : ∀ h, 0 ≤ h →
      expectG M ρ Pr B r 0 = expectG M ρ Pr B r h + ∫⁻ ω, Jh M ρ B r h ω ∂Pr := by
    intro h hh
    calc expectG M ρ Pr B r 0
        = ∫⁻ ω, (stieltjesLIntegral (fun s => regG M B h s ω) (fR M ρ B r ω) + Jh M ρ B r h ω)
            ∂Pr := by
          show ∫⁻ ω, stieltjesLIntegral (fun s => regG M B 0 s ω) (fR M ρ B r ω) ∂Pr = _
          apply lintegral_congr; intro ω
          rw [regG_fun_eq M B ω 0, regG_fun_eq M B ω h]
          exact Dp_split (gB_cont M hc ω) hh _
      _ = expectG M ρ Pr B r h + ∫⁻ ω, Jh M ρ B r h ω ∂Pr :=
          lintegral_add_left (F_meas M ρ hm hc r h) _
  have hEfin : ∀ h, 0 ≤ h → expectG M ρ Pr B r h < ⊤ := fun h hh =>
    (expectG_le M ρ Pr hc hr hh).trans_lt (expectG_zero_finite M hM hρ0 Pr hB)
  have hInt : ∀ h, 0 < h → ∫⁻ ω, Jh M ρ B r h ω / ENNReal.ofReal h ∂Pr =
      (∫⁻ ω, Jh M ρ B r h ω ∂Pr) / ENNReal.ofReal h := by
    intro h hh
    simp only [div_eq_mul_inv]
    exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hh).ne')
  have hT : Tendsto (slope (fun h => phiRep M ρ Pr B r h) 0) (𝓝[>] 0)
      (𝓝 (M.beta * Real.exp (-r))) := by
    have h1 : Tendsto (fun h => M.beta * (∫⁻ ω, Jh M ρ B r h ω / ENNReal.ofReal h ∂Pr).toReal)
        (𝓝[>] 0) (𝓝 (M.beta * L.toReal)) :=
      ((ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hlimI).const_mul _
    rw [hL, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
    apply h1.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    have hs := hsplit h hh'.le
    have hEh := (hEfin h hh'.le).ne
    have hJf : ∫⁻ ω, Jh M ρ B r h ω ∂Pr ≠ ⊤ := by
      have : ∫⁻ ω, Jh M ρ B r h ω ∂Pr ≤ expectG M ρ Pr B r 0 := by rw [hs]; exact le_add_self
      exact ne_top_of_le_ne_top (hEfin 0 le_rfl).ne this
    have hreal : (expectG M ρ Pr B r 0).toReal =
        (expectG M ρ Pr B r h).toReal + (∫⁻ ω, Jh M ρ B r h ω ∂Pr).toReal := by
      rw [hs, ENNReal.toReal_add hEh hJf]
    rw [hInt h hh', slope_def_field, ENNReal.toReal_div, ENNReal.toReal_ofReal hh'.le]
    unfold phiRep
    rw [hreal, sub_zero]
    ring
  have hD : HasDerivWithinAt (fun h => phiRep M ρ Pr B r h) (M.beta * Real.exp (-r)) (Ici 0) 0 := by
    have hdiff : Ici (0:ℝ) \ {0} = Ioi 0 := by
      ext x
      simp only [mem_diff, mem_Ici, mem_singleton_iff, mem_Ioi]
      constructor
      · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 (Ne.symm h2)
      · intro hx; exact ⟨hx.le, hx.ne'⟩
    rw [hasDerivWithinAt_iff_tendsto_slope, hdiff]
    exact hT
  unfold pd2₂
  exact hD.derivWithin (uniqueDiffWithinAt_Ici 0)

theorem expectW_finite {d : ℕ} (M : Params d) (hM : M.Standing) {ρ : ℝ} (hρ : 0 < ρ)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ∫⁻ ω, stieltjesLIntegral (fun s => regG M B 0 s ω) (fun s => ENNReal.ofReal (Real.exp (-ρ * s)))
      ∂Pr < ∞ := by
  have hσ : 0 ≤ M.sigmaB := hM.2.2.2.2.1
  have hm := hB.1
  have hc := hB.2.1
  have hgc : ∀ ω, Continuous (fun u => M.muB * u + M.sigmaB * bm B 0 u ω) := fun ω =>
    (continuous_const.mul continuous_id).add (continuous_const.mul (bm_cont hc 0 ω))
  have hpath : ∀ ω, (fun t => regG M B 0 t ω) = fun t => RankBasedSDI.LoadBalancing.skorokhodReg
      (fun s => 0 - (fun u => M.muB * u + M.sigmaB * bm B 0 u ω) s) t := by
    intro ω; funext t; unfold regG; congr 1; funext u; ring
  set a : ℕ → ℝ := fun n => Real.exp (-ρ * n) *
    (|M.muB| * (n + 1) + M.sigmaB * (2 * (1 + (n + 1)))) with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => by simp only [ha]; positivity
  have hsum : Summable a := by
    set K : ℝ := |M.muB| + 4 * M.sigmaB
    have hs : Summable (fun n : ℕ => K * ((n : ℝ) ^ 1 * Real.exp (-ρ * n) +
        (n : ℝ) ^ 0 * Real.exp (-ρ * n))) :=
      ((Real.summable_pow_mul_exp_neg_nat_mul 1 hρ).add
        (Real.summable_pow_mul_exp_neg_nat_mul 0 hρ)).mul_left K
    refine hs.of_nonneg_of_le ha0 (fun n => ?_)
    simp only [ha, pow_one, pow_zero, one_mul]
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have he : 0 < Real.exp (-ρ * n) := Real.exp_pos _
    have hK : |M.muB| * (n + 1) + M.sigmaB * (2 * (1 + (n + 1))) ≤ K * (n + 1) := by
      simp only [K]; nlinarith [abs_nonneg M.muB]
    nlinarith
  have hterm : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-ρ * n)) *
      (ENNReal.ofReal (|M.muB| * ((n:ℝ) + 1)) + ENNReal.ofReal M.sigmaB *
        (2 * (1 + ENNReal.ofReal ((n:ℝ) + 1)))) = ENNReal.ofReal (a n) := by
    intro n
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    symm
    simp only [ha]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_add (p := |M.muB| * ((n:ℝ) + 1)) (q := M.sigmaB * (2 * (1 + ((n:ℝ) + 1))))
        (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := M.sigmaB) hσ, ENNReal.ofReal_mul (p := (2:ℝ)) (by norm_num),
      ENNReal.ofReal_add (p := (1:ℝ)) (q := (n:ℝ) + 1) zero_le_one (by positivity),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  calc ∫⁻ ω, stieltjesLIntegral (fun s => regG M B 0 s ω)
        (fun s => ENNReal.ofReal (Real.exp (-ρ * s))) ∂Pr
      ≤ ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (Real.exp (-ρ * n)) *
          ENNReal.ofReal (regG M B 0 (n + 1) ω) ∂Pr := by
        apply lintegral_mono; intro ω
        have hok := stieltjes_ok (hgc ω) 0
        rw [← hpath ω] at hok
        exact discretize hok (fun s _ => le_rfl) hρ.le
    _ = ∑' n : ℕ, ENNReal.ofReal (Real.exp (-ρ * n)) *
          ∫⁻ ω, ENNReal.ofReal (regG M B 0 (n + 1) ω) ∂Pr := by
        rw [lintegral_tsum (fun n => (((regG_meas M hm hc 0 _).ennreal_ofReal).const_mul _).aemeasurable)]
        congr 1; funext n
        rw [lintegral_const_mul _ (regG_meas M hm hc 0 _).ennreal_ofReal]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-ρ * n)) *
          (ENNReal.ofReal (|M.muB| * ((n:ℝ) + 1)) + ENNReal.ofReal M.sigmaB *
            (2 * (1 + ENNReal.ofReal ((n:ℝ) + 1)))) := by
        apply ENNReal.tsum_le_tsum; intro n
        gcongr
        exact E_regG_le M hσ hB (by positivity)
    _ = ∑' n : ℕ, ENNReal.ofReal (a n) := by congr 1; funext n; exact hterm n
    _ = ENNReal.ofReal (∑' n, a n) := (ENNReal.ofReal_tsum_of_nonneg ha0 hsum).symm
    _ < ∞ := ENNReal.ofReal_lt_top


/-! ## The Neumann condition `φ_r(0, h) = 0` -/

theorem stieltjes_mono_f {A : ℝ → ℝ} {f₁ f₂ : ℝ → ℝ≥0∞} (hf : ∀ s, 0 ≤ s → f₁ s ≤ f₂ s) :
    stieltjesLIntegral A f₁ ≤ stieltjesLIntegral A f₂ := by
  unfold stieltjesLIntegral
  split_ifs
  · exact setLIntegral_mono' measurableSet_Ici (fun s hs => hf s hs)
  · exact le_rfl

/-- the free path `X_u = −((α²/2 − ρ)u + αB¹_u)` whose running maximum drives `R^r` -/
noncomputable def Xp {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (ω : Ω) (u : ℝ) : ℝ :=
  -((M.alpha ^ 2 / 2 - ρ) * u + M.alpha * bm B 1 u ω)

theorem Xp_cont {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) :
    Continuous (Xp M ρ B ω) :=
  ((continuous_const.mul continuous_id).add (continuous_const.mul (bm_cont hc 1 ω))).neg

theorem procR_closed' {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) (r : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    procR M ρ B r s ω = max r (runMax (Xp M ρ B ω) s) - Xp M ρ B ω s :=
  procR_closed M ρ hc ω r hs

theorem procRmax_cont {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω))
    (ω : Ω) (r : ℝ) : Continuous (fun t : ℝ => procR M ρ B r (max t 0) ω) := by
  have e : (fun t : ℝ => procR M ρ B r (max t 0) ω) =
      fun t => max r (runMax (Xp M ρ B ω) (max t 0)) - Xp M ρ B ω (max t 0) := by
    funext t; exact procR_closed' M ρ hc ω r (le_max_right t 0)
  rw [e]
  exact (continuous_const.max ((runMax_continuous (Xp_cont M ρ hc ω)).comp
    (continuous_id.max continuous_const))).sub
    ((Xp_cont M ρ hc ω).comp (continuous_id.max continuous_const))

/-- `q_r(s) = e^{-ρs}(R^r_s − R^0_s)/r` -/
noncomputable def qR {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (r : ℝ) (ω : Ω) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-ρ * s) *
    ((procR M ρ B r (max s 0) ω - procR M ρ B 0 (max s 0) ω) / r))

theorem qR_cont {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω))
    (r : ℝ) (ω : Ω) : Continuous (qR M ρ B r ω) :=
  ENNReal.continuous_ofReal.comp ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (((procRmax_cont M ρ hc ω r).sub (procRmax_cont M ρ hc ω 0)).div_const r))

theorem procR_diff {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω))
    (ω : Ω) (r : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    procR M ρ B r s ω - procR M ρ B 0 s ω =
      max r (runMax (Xp M ρ B ω) s) - max 0 (runMax (Xp M ρ B ω) s) := by
  rw [procR_closed' M ρ hc ω r hs, procR_closed' M ρ hc ω 0 hs]; ring

theorem qR_le {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω))
    {r : ℝ} (hr : 0 < r) (ω : Ω) {s : ℝ} (hs : 0 ≤ s) :
    qR M ρ B r ω s ≤ ENNReal.ofReal (Real.exp (-ρ * s)) := by
  unfold qR
  rw [max_eq_left hs, procR_diff M ρ hc ω r hs]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_of_le_one_right (Real.exp_pos _).le
  rw [div_le_one hr]
  set m := runMax (Xp M ρ B ω) s
  rcases le_total m 0 with h1 | h1
  · rw [max_eq_left h1, max_eq_left (h1.trans hr.le)]; linarith
  · rw [max_eq_right h1]
    have : max r m ≤ r + m := max_le (by linarith) (by linarith)
    linarith

theorem qR_le_one {d : ℕ} (M : Params d) {ρ : ℝ} (hρ : 0 < ρ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω))
    {r : ℝ} (hr : 0 < r) (ω : Ω) {s : ℝ} (hs : 0 ≤ s) : qR M ρ B r ω s ≤ 1 := by
  refine (qR_le M ρ hc hr ω hs).trans (ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr ?_))
  nlinarith [mul_nonneg hρ.le hs]

theorem qR_zero {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω))
    {r : ℝ} (hr : 0 < r) (ω : Ω) {s : ℝ} (hs : 0 ≤ s) (hm : r ≤ runMax (Xp M ρ B ω) s) :
    qR M ρ B r ω s = 0 := by
  unfold qR
  rw [max_eq_left hs, procR_diff M ρ hc ω r hs, max_eq_right hm,
    max_eq_right (hr.le.trans hm), sub_self, zero_div, mul_zero, ENNReal.ofReal_zero]

theorem pointwise_r {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω))
    {r : ℝ} (hr : 0 < r) (ω : Ω) {s : ℝ} (hs : 0 ≤ s) :
    fR M ρ B 0 ω s ≤ fR M ρ B r ω s + ENNReal.ofReal r * qR M ρ B r ω s := by
  unfold fR qR
  rw [max_eq_left hs]
  set a := procR M ρ B 0 s ω with ha_def
  set b := procR M ρ B r s ω with hb_def
  have ha : 0 ≤ a := procR_nonneg M ρ hc ω 0 hs
  have hb : 0 ≤ b := procR_nonneg M ρ hc ω r hs
  have hab : a ≤ b := procR_mono' M ρ hc ω hr.le hs
  have hlip := exp_lip ha hb
  rw [abs_of_nonpos (by linarith : a - b ≤ 0)] at hlip
  have h1 : Real.exp (-a) - Real.exp (-b) ≤ b - a := (le_abs_self _).trans (by linarith)
  have key : Real.exp (-ρ * s - a) ≤ Real.exp (-ρ * s - b) + Real.exp (-ρ * s) * (b - a) := by
    rw [sub_eq_add_neg, Real.exp_add, sub_eq_add_neg (-ρ * s) b, Real.exp_add]
    have he := Real.exp_pos (-ρ * s)
    nlinarith
  have hq : ENNReal.ofReal r * ENNReal.ofReal (Real.exp (-ρ * s) * ((b - a) / r)) =
      ENNReal.ofReal (Real.exp (-ρ * s) * (b - a)) := by
    rw [← ENNReal.ofReal_mul hr.le]
    congr 1
    field_simp
  rw [hq]
  calc ENNReal.ofReal (Real.exp (-ρ * s - a))
      ≤ ENNReal.ofReal (Real.exp (-ρ * s - b) + Real.exp (-ρ * s) * (b - a)) :=
        ENNReal.ofReal_le_ofReal key
    _ ≤ _ := ENNReal.ofReal_add_le

theorem path_ineq_r {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω))
    {r : ℝ} (hr : 0 < r) (h : ℝ) (ω : Ω) :
    stieltjesLIntegral (fun s => regG M B h s ω) (fR M ρ B 0 ω) ≤
      stieltjesLIntegral (fun s => regG M B h s ω) (fR M ρ B r ω) +
        ENNReal.ofReal r * stieltjesLIntegral (fun s => regG M B h s ω) (qR M ρ B r ω) := by
  unfold stieltjesLIntegral
  split_ifs with hA
  · calc _ ≤ ∫⁻ t in Ici 0, (fR M ρ B r ω t + ENNReal.ofReal r * qR M ρ B r ω t)
          ∂(StieltjesFunction.mk _ hA.1 hA.2).measure :=
          setLIntegral_mono' measurableSet_Ici (fun s hs => pointwise_r M ρ hc hr ω hs)
      _ = _ := by
          rw [lintegral_add_right _ ((qR_cont M ρ hc r ω).measurable.const_mul _),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · simp

theorem Z_meas {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (r h : ℝ) :
    Measurable (fun ω => stieltjesLIntegral (fun s => regG M B h s ω) (qR M ρ B r ω)) := by
  apply stieltjesLIntegral_measurable
  · intro ω
    rw [regG_fun_eq M B ω h]
    exact stieltjes_ok (gB_cont M hc ω) h
  · intro t; exact regG_meas M hm hc h t
  · have hu : Measurable (uncurry fun (s : ℝ) ω => qR M ρ B r ω s) := by
      apply measurable_uncurry_of_continuous_of_measurable
      · intro ω; exact qR_cont M ρ hc r ω
      · intro s
        exact ENNReal.measurable_ofReal.comp (measurable_const.mul
          (((procR_meas M ρ hm hc r (max s 0)).sub (procR_meas M ρ hm hc 0 (max s 0))).div_const r))
    exact hu.comp measurable_swap

/-- the regulator charges little mass near `0` when it starts from `0` -/
theorem reg_small {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (hg0 : g 0 ≤ h) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : ℝ → ℝ≥0∞, (∀ s, 0 ≤ s → f s ≤ 1) → (∀ s, δ < s → f s = 0) →
      stieltjesLIntegral (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t) f
        ≤ ε := by
  obtain ⟨e, -, he_pos, heε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have he : 0 < e := ENNReal.ofReal_pos.mp he_pos
  set G : ℝ → ℝ := fun t => max (runMax g t - h) 0 with hG
  have hGc : Continuous G := ((runMax_continuous hg).sub continuous_const).max continuous_const
  have hG0 : G 0 = 0 := by
    simp only [hG]; unfold runMax
    rw [max_self, Icc_self, image_singleton, csSup_singleton]
    exact max_eq_right (by linarith)
  obtain ⟨η, hη, hball⟩ := Metric.continuous_iff.mp hGc 0 e he
  refine ⟨η / 2, by positivity, fun f hf1 hf2 => ?_⟩
  have hδ : 0 < η / 2 := by positivity
  have P := stieltjes_ok hg h
  unfold stieltjesLIntegral
  rw [dif_pos P]
  have hdisj : Disjoint (Icc (0:ℝ) (η / 2)) (Ioi (η / 2)) :=
    disjoint_left.mpr (fun x hx hx' => (not_lt.mpr hx.2) hx')
  rw [← Icc_union_Ioi_eq_Ici hδ.le, lintegral_union measurableSet_Ioi hdisj]
  have h2 : ∫⁻ t in Ioi (η / 2), f t ∂(StieltjesFunction.mk _ P.1 P.2).measure =
      ∫⁻ t in Ioi (η / 2), 0 ∂(StieltjesFunction.mk _ P.1 P.2).measure :=
    setLIntegral_congr_fun measurableSet_Ioi (fun s hs => hf2 s hs)
  rw [h2, lintegral_zero, add_zero]
  calc ∫⁻ t in Icc 0 (η / 2), f t ∂(StieltjesFunction.mk _ P.1 P.2).measure
      ≤ ∫⁻ t in Icc 0 (η / 2), 1 ∂(StieltjesFunction.mk _ P.1 P.2).measure :=
        setLIntegral_mono' measurableSet_Icc (fun s hs => hf1 s hs.1)
    _ = (StieltjesFunction.mk _ P.1 P.2).measure (Icc 0 (η / 2)) := setLIntegral_one _
    _ = ENNReal.ofReal (G (η / 2)) := by
        rw [StieltjesFunction.measure_Icc]
        have hl : leftLim (StieltjesFunction.mk _ P.1 P.2) 0 = 0 := by
          apply leftLim_eq_of_tendsto
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          show 0 = zeroExt _ t
          unfold zeroExt; rw [if_neg (not_le.mpr (show t < 0 from ht))]
        rw [hl, sub_zero]
        show ENNReal.ofReal (zeroExt _ (η / 2)) = _
        unfold zeroExt; rw [if_pos hδ.le, reg_eq hg h (η / 2) hδ.le]
    _ ≤ ENNReal.ofReal e := by
        apply ENNReal.ofReal_le_ofReal
        have := hball (η / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; linarith)
        rw [Real.dist_eq, hG0, sub_zero] at this
        exact (le_abs_self _).trans this.le
    _ ≤ ε := heε.le

theorem Z_limit {d : ℕ} (M : Params d) {ρ : ℝ} (hρ : 0 < ρ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω))
    {h : ℝ} (hh : 0 ≤ h) (ω : Ω) (hb0 : bm B 0 0 ω = 0)
    (hpos : ∀ δ : ℝ, 0 < δ → ∃ s, 0 ≤ s ∧ s ≤ δ ∧ 0 < Xp M ρ B ω s) :
    Tendsto (fun r => stieltjesLIntegral (fun s => regG M B h s ω) (qR M ρ B r ω)) (𝓝[>] 0)
      (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hg0 : gB M B ω 0 ≤ h := by simp only [gB, hb0]; linarith
  obtain ⟨δ, hδ, hsmall⟩ := reg_small (gB_cont M hc ω) hg0 hε
  obtain ⟨s0, hs0, hs0δ, hXs⟩ := hpos δ hδ
  have hMpos : 0 < runMax (Xp M ρ B ω) δ := by
    have : Xp M ρ B ω s0 ≤ runMax (Xp M ρ B ω) δ := by
      unfold runMax
      apply le_csSup ((isCompact_Icc.image (Xp_cont M ρ hc ω)).bddAbove)
      exact mem_image_of_mem _ ⟨hs0, by rw [max_eq_left hδ.le]; exact hs0δ⟩
    linarith
  filter_upwards [Ioo_mem_nhdsGT hMpos] with r hr
  rw [regG_fun_eq M B ω h]
  apply hsmall
  · intro s hs; exact qR_le_one M hρ hc hr.1 ω hs
  · intro s hs
    exact qR_zero M ρ hc hr.1 ω (hδ.le.trans hs.le)
      (hr.2.le.trans (runMax_mono (Xp_cont M ρ hc ω) hs.le))

theorem Xp_pos {d : ℕ} (M : Params d) {ρ : ℝ} (hρ : 0 < ρ)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ∀ᵐ ω ∂Pr, ∀ δ : ℝ, 0 < δ → ∃ s, 0 ≤ s ∧ s ≤ δ ∧ 0 < Xp M ρ B ω s := by
  have hm := hB.1
  have hc := hB.2.1
  have hbr := hB.2.2.1
  have hα0 : 0 ≤ M.alpha := by unfold Params.alpha; exact Real.sqrt_nonneg _
  rcases hα0.eq_or_lt with hα | hα
  · refine ae_of_all _ (fun ω δ hδ => ⟨δ, hδ.le, le_rfl, ?_⟩)
    simp only [Xp, ← hα]
    nlinarith
  · have hneg : IsBrownianReal (fun t ω => -(B t ω 1)) Pr := (hbr 1).neg
    have h1 := drifted_immediately_positive hneg
      (fun t => ((PiLp.continuous_apply 2 _ 1).measurable.comp (hm t)).neg)
      (fun ω => ((PiLp.continuous_apply 2 _ 1).comp (hc ω)).neg) (-(M.alpha ^ 2 / 2 - ρ)) M.alpha hα
    filter_upwards [h1] with ω hω δ hδ
    obtain ⟨s, hs, hpos⟩ := hω δ hδ
    refine ⟨s, s.2, hs, ?_⟩
    simp only [Xp, bm, Real.toNNReal_coe]
    linarith

theorem phi_neumann_r' {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hσB : M.sigmaB ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ∀ h : ℝ, 0 ≤ h → pd2₁ (phiRep M ρ Pr B) (Ici 0) 0 h = 0 := by
  intro h hh
  have hm := hB.1
  have hc := hB.2.1
  have hbr := hB.2.2.1
  set Z : ℝ → Ω → ℝ≥0∞ := fun r ω =>
    stieltjesLIntegral (fun s => regG M B h s ω) (qR M ρ B r ω) with hZ
  set W : Ω → ℝ≥0∞ := fun ω =>
    stieltjesLIntegral (fun s => regG M B 0 s ω) (fun s => ENNReal.ofReal (Real.exp (-ρ * s)))
    with hWdef
  have hW : ∫⁻ ω, W ω ∂Pr < ⊤ := expectW_finite M hM hρ0 Pr hB
  have hZW : ∀ r, 0 < r → ∀ ω, Z r ω ≤ W ω := by
    intro r hr ω
    simp only [hZ, hWdef]
    rw [regG_fun_eq M B ω h, regG_fun_eq M B ω 0]
    exact stieltjes_le (gB_cont M hc ω) hh (fun s hs => qR_le M ρ hc hr ω hs)
  have hae : ∀ᵐ ω ∂Pr, Tendsto (fun r => Z r ω) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [Xp_pos M hρ0 Pr hB, (hbr 0).toIsPreBrownianReal.eval_zero_ae_eq_zero]
      with ω h1 h2
    have hb0 : bm B 0 0 ω = 0 := by simp only [bm, Real.toNNReal_zero]; exact h2
    exact Z_limit M hρ0 hc hh ω hb0 h1
  have hlim : Tendsto (fun r => ∫⁻ ω, Z r ω ∂Pr) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_lintegral_filter_of_dominated_convergence (μ := Pr) W
      (Filter.Eventually.of_forall (fun r => Z_meas M ρ hm hc r h))
      (by filter_upwards [self_mem_nhdsWithin] with r hr; exact ae_of_all _ (hZW r hr))
      hW.ne hae
    simpa using this
  have hEfin : ∀ r, 0 ≤ r → expectG M ρ Pr B r h < ⊤ := fun r hr =>
    (expectG_le M ρ Pr hc hr hh).trans_lt (expectG_zero_finite M hM hρ0 Pr hB)
  have hmono : ∀ r, 0 ≤ r → expectG M ρ Pr B r h ≤ expectG M ρ Pr B 0 h := by
    intro r hr
    unfold expectG
    apply lintegral_mono; intro ω
    apply stieltjes_mono_f
    intro s hs
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [procR_mono' M ρ hc ω hr hs]))
  have hineq : ∀ r, 0 < r →
      expectG M ρ Pr B 0 h ≤ expectG M ρ Pr B r h + ENNReal.ofReal r * ∫⁻ ω, Z r ω ∂Pr := by
    intro r hr
    show ∫⁻ ω, stieltjesLIntegral (fun s => regG M B h s ω) (fR M ρ B 0 ω) ∂Pr ≤
      ∫⁻ ω, stieltjesLIntegral (fun s => regG M B h s ω) (fR M ρ B r ω) ∂Pr +
        ENNReal.ofReal r * ∫⁻ ω, Z r ω ∂Pr
    calc _ ≤ ∫⁻ ω, (stieltjesLIntegral (fun s => regG M B h s ω) (fR M ρ B r ω) +
          ENNReal.ofReal r * Z r ω) ∂Pr :=
          lintegral_mono (fun ω => path_ineq_r M ρ hc hr h ω)
      _ = _ := by
          rw [lintegral_add_left (F_meas M ρ hm hc r h),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hu : Tendsto (fun r => (∫⁻ ω, Z r ω ∂Pr).toReal) (𝓝[>] 0) (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    rw [ENNReal.toReal_zero] at this
    exact this
  have hq : Tendsto (fun r => ((expectG M ρ Pr B 0 h).toReal - (expectG M ρ Pr B r h).toReal) / r)
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : 0 < r := hr
      exact div_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono (hEfin 0 le_rfl).ne
        (hmono r hr'.le))) hr'.le
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : 0 < r := hr
      have hIZ : ∫⁻ ω, Z r ω ∂Pr ≠ ⊤ :=
        ne_top_of_le_ne_top hW.ne (lintegral_mono (fun ω => hZW r hr' ω))
      have hEr := (hEfin r hr'.le).ne
      have h1 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hEr, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIZ⟩) (hineq r hr')
      rw [ENNReal.toReal_add hEr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIZ),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hr'.le] at h1
      rw [div_le_iff₀ hr']
      linarith
  have hT : Tendsto (slope (fun r => phiRep M ρ Pr B r h) 0) (𝓝[>] 0) (𝓝 0) := by
    have := hq.const_mul M.beta
    rw [mul_zero] at this
    apply this.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [slope_def_field]
    unfold phiRep
    rw [sub_zero]
    ring
  have hD : HasDerivWithinAt (fun r => phiRep M ρ Pr B r h) 0 (Ici 0) 0 := by
    have hdiff : Ici (0:ℝ) \ {0} = Ioi 0 := by
      ext x
      simp only [mem_diff, mem_Ici, mem_singleton_iff, mem_Ioi]
      constructor
      · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 (Ne.symm h2)
      · intro hx; exact ⟨hx.le, hx.ne'⟩
    rw [hasDerivWithinAt_iff_tendsto_slope, hdiff]
    exact hT
  unfold pd2₁
  exact hD.derivWithin (uniqueDiffWithinAt_Ici 0)

end BenchmarkTracking.Verification.NH

namespace BenchmarkTracking.Verification.RS

/-- grid points `s_i = T i / (n+1)` -/
noncomputable def grid (T : ℝ) (n i : ℕ) : ℝ := T * i / (n + 1)

theorem grid_zero (T : ℝ) (n : ℕ) : grid T n 0 = 0 := by simp [grid]

theorem grid_nonneg {T : ℝ} (hT : 0 ≤ T) (n i : ℕ) : 0 ≤ grid T n i := by
  unfold grid; positivity

theorem grid_le {T : ℝ} (hT : 0 ≤ T) {n i : ℕ} (hi : i ≤ n + 1) : grid T n i ≤ T := by
  unfold grid
  rw [div_le_iff₀ (by positivity)]
  have : (i:ℝ) ≤ n + 1 := by exact_mod_cast hi
  nlinarith

/-- the step function of a Riemann–Stieltjes sum on `[0, T]`, including the atom at `0` -/
noncomputable def stepf (g : ℝ → ℝ≥0∞) (T : ℝ) (n : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ({0} : Set ℝ).indicator (fun _ => g 0) s +
    ∑ i ∈ Finset.range (n + 1),
      (Ioc (grid T n i) (grid T n (i + 1))).indicator (fun _ => g (grid T n (i + 1))) s

/-- the Riemann–Stieltjes sum -/
noncomputable def rsum (ν : Measure ℝ) (g : ℝ → ℝ≥0∞) (T : ℝ) (n : ℕ) : ℝ≥0∞ :=
  g 0 * ν {0} + ∑ i ∈ Finset.range (n + 1),
    g (grid T n (i + 1)) * ν (Ioc (grid T n i) (grid T n (i + 1)))

theorem stepf_meas (g : ℝ → ℝ≥0∞) (T : ℝ) (n : ℕ) : Measurable (stepf g T n) := by
  unfold stepf
  exact (measurable_const.indicator (measurableSet_singleton 0)).add
    (Finset.measurable_sum _ (fun i _ => measurable_const.indicator measurableSet_Ioc))

theorem stepf_integral (ν : Measure ℝ) (g : ℝ → ℝ≥0∞) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    ∫⁻ s in Icc 0 T, stepf g T n s ∂ν = rsum ν g T n := by
  unfold stepf rsum
  rw [lintegral_add_left (measurable_const.indicator (measurableSet_singleton 0)),
    lintegral_finset_sum _ (fun i _ => measurable_const.indicator measurableSet_Ioc),
    lintegral_indicator_const (measurableSet_singleton 0),
    Measure.restrict_apply (measurableSet_singleton 0),
    inter_eq_left.mpr (show ({0} : Set ℝ) ⊆ Icc 0 T from singleton_subset_iff.mpr ⟨le_rfl, hT⟩)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [lintegral_indicator_const measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr]
  intro x hx
  have hi' : i + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  exact ⟨(grid_nonneg hT n i).trans hx.1.le, hx.2.trans (grid_le hT hi')⟩

theorem mem_cell {T : ℝ} (hT : 0 < T) (n i : ℕ) (s : ℝ) :
    s ∈ Ioc (grid T n i) (grid T n (i + 1)) ↔ ⌈s * (n + 1) / T⌉₊ = i + 1 := by
  have hn : (0:ℝ) < n + 1 := by positivity
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero i)]
  simp only [mem_Ioc, grid]
  push_cast
  rw [div_lt_iff₀ hn, le_div_iff₀ hn, div_le_iff₀ hT, lt_div_iff₀ hT]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith

theorem stepf_eval (g : ℝ → ℝ≥0∞) {T : ℝ} (hT : 0 < T) (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    stepf g T n s = g (grid T n ⌈s * (n + 1) / T⌉₊) := by
  unfold stepf
  rcases hs.1.eq_or_lt with h0 | h0
  · subst h0
    rw [indicator_of_mem (mem_singleton 0), Finset.sum_eq_zero, add_zero]
    · simp [grid]
    · intro i _
      apply indicator_of_notMem
      intro hx
      exact (not_lt.mpr (grid_nonneg hT.le n i)) hx.1
  · rw [indicator_of_notMem (by simpa using h0.ne'), zero_add]
    have hk : 1 ≤ ⌈s * (n + 1) / T⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
    have hkn : ⌈s * (n + 1) / T⌉₊ ≤ n + 1 := by
      rw [Nat.ceil_le]; push_cast
      rw [div_le_iff₀ hT]; nlinarith [hs.2]
    set k := ⌈s * (n + 1) / T⌉₊ with hkdef
    rw [Finset.sum_eq_single (k - 1)]
    · rw [indicator_of_mem]
      · congr 2; omega
      · rw [mem_cell hT]; omega
    · intro i _ hi
      apply indicator_of_notMem
      rw [mem_cell hT]; omega
    · intro h; exfalso; apply h; rw [Finset.mem_range]; omega

theorem grid_ceil_tendsto {T : ℝ} (hT : 0 < T) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => grid T n ⌈s * (n + 1) / T⌉₊) atTop (𝓝 s) := by
  have hlow : ∀ n : ℕ, s ≤ grid T n ⌈s * (n + 1) / T⌉₊ := by
    intro n
    have hn : (0:ℝ) < n + 1 := by positivity
    unfold grid
    rw [le_div_iff₀ hn]
    have := Nat.le_ceil (s * (n + 1) / T)
    rw [div_le_iff₀ hT] at this
    nlinarith
  have hup : ∀ n : ℕ, grid T n ⌈s * (n + 1) / T⌉₊ ≤ s + T * (1 / ((n:ℝ) + 1)) := by
    intro n
    have hn : (0:ℝ) < n + 1 := by positivity
    have hc := Nat.ceil_lt_add_one (show 0 ≤ s * (n + 1) / T by positivity)
    unfold grid
    rw [div_le_iff₀ hn]
    have e : (s + T * (1 / ((n:ℝ) + 1))) * (n + 1) = s * (n + 1) + T := by field_simp
    rw [e]
    have : T * (⌈s * (↑n + 1) / T⌉₊ : ℝ) < T * (s * (↑n + 1) / T + 1) :=
      mul_lt_mul_of_pos_left hc hT
    have e2 : T * (s * (↑n + 1) / T + 1) = s * (n + 1) + T := by field_simp
    linarith
  have h2 : Tendsto (fun n : ℕ => s + T * (1 / ((n:ℝ) + 1))) atTop (𝓝 s) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul T).const_add s
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 hlow hup

theorem rsum_tendsto (ν : Measure ℝ) {g : ℝ → ℝ≥0∞} (hg : Continuous g) (hg1 : ∀ s, g s ≤ 1)
    {T : ℝ} (hT : 0 < T) (hν : ν (Icc 0 T) ≠ ⊤) :
    Tendsto (fun n => rsum ν g T n) atTop (𝓝 (∫⁻ s in Icc 0 T, g s ∂ν)) := by
  have e : (fun n => rsum ν g T n) = fun n => ∫⁻ s in Icc 0 T, stepf g T n s ∂ν := by
    funext n; rw [stepf_integral ν g hT.le n]
  rw [e]
  apply tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => stepf_meas g T n)
  · intro n
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    exact ae_of_all _ (fun s hs => by rw [stepf_eval g hT n hs]; exact hg1 _)
  · rw [lintegral_one, Measure.restrict_apply_univ]; exact hν
  · rw [ae_restrict_iff' measurableSet_Icc]
    refine ae_of_all _ (fun s hs => ?_)
    have e2 : (fun n => stepf g T n s) = fun n => g (grid T n ⌈s * (n + 1) / T⌉₊) := by
      funext n; exact stepf_eval g hT n hs
    rw [e2]
    exact (hg.tendsto s).comp (grid_ceil_tendsto hT hs.1)


/-! ## Expectation of a pathwise Stieltjes integral with independent integrand -/

theorem zext_nonneg {A : ℝ → ℝ} (hA : Monotone (zeroExt A)) (t : ℝ) : 0 ≤ zeroExt A t := by
  have h1 : zeroExt A (min t (-1)) ≤ zeroExt A t := hA (min_le_left _ _)
  have h2 : zeroExt A (min t (-1)) = 0 := by
    unfold zeroExt; rw [if_neg (by linarith [min_le_right t (-1)])]
  linarith

theorem zext_leftLim_zero {A : ℝ → ℝ} (h1 : Monotone (zeroExt A))
    (h2 : ∀ x, ContinuousWithinAt (zeroExt A) (Ici x) x) :
    leftLim (StieltjesFunction.mk _ h1 h2) 0 = 0 := by
  apply leftLim_eq_of_tendsto
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  show 0 = zeroExt A t
  unfold zeroExt; rw [if_neg (not_le.mpr (show t < 0 from ht))]

theorem zext_meas_singleton {A : ℝ → ℝ} (h1 : Monotone (zeroExt A))
    (h2 : ∀ x, ContinuousWithinAt (zeroExt A) (Ici x) x) :
    (StieltjesFunction.mk _ h1 h2).measure {0} = ENNReal.ofReal (zeroExt A 0) := by
  rw [StieltjesFunction.measure_singleton, zext_leftLim_zero h1 h2, sub_zero]

theorem zext_meas_Icc {A : ℝ → ℝ} (h1 : Monotone (zeroExt A))
    (h2 : ∀ x, ContinuousWithinAt (zeroExt A) (Ici x) x) (T : ℝ) :
    (StieltjesFunction.mk _ h1 h2).measure (Icc 0 T) = ENNReal.ofReal (zeroExt A T) := by
  rw [StieltjesFunction.measure_Icc, zext_leftLim_zero h1 h2, sub_zero]

theorem zext_meas_Ioc {A : ℝ → ℝ} (h1 : Monotone (zeroExt A))
    (h2 : ∀ x, ContinuousWithinAt (zeroExt A) (Ici x) x) (a b : ℝ) :
    (StieltjesFunction.mk _ h1 h2).measure (Ioc a b) =
      ENNReal.ofReal (zeroExt A b - zeroExt A a) := by
  rw [StieltjesFunction.measure_Ioc]

theorem zext_eval_meas (t : ℝ) : Measurable (fun x : ℝ → ℝ => zeroExt x t) := by
  unfold zeroExt
  split_ifs
  · exact measurable_pi_apply t
  · exact measurable_const

theorem rsum_le (ν : Measure ℝ) {g : ℝ → ℝ≥0∞} (hg1 : ∀ s, g s ≤ 1) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    rsum ν g T n ≤ ν (Icc 0 T) := by
  rw [← stepf_integral ν g hT.le n, ← setLIntegral_one]
  apply setLIntegral_mono' measurableSet_Icc
  intro s hs; rw [stepf_eval g hT n hs]; exact hg1 _

theorem lintegral_Ici_eq_iSup (ν : Measure ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s in Ici 0, g s ∂ν = ⨆ N : ℕ, ∫⁻ s in Icc 0 ((N:ℝ) + 1), g s ∂ν := by
  have e : ∀ N : ℕ, ∫⁻ s in Icc 0 ((N:ℝ) + 1), g s ∂ν =
      ∫⁻ s in Ici 0, (Iic ((N:ℝ) + 1)).indicator g s ∂ν := by
    intro N
    rw [setLIntegral_indicator measurableSet_Iic, Iic_inter_Ici]
  simp_rw [e]
  rw [← lintegral_iSup (fun N => hg.indicator measurableSet_Iic)]
  · congr 1; funext s
    apply le_antisymm
    · obtain ⟨N, hN⟩ := exists_nat_ge s
      exact le_iSup_of_le N (by rw [indicator_of_mem (show s ∈ Iic ((N:ℝ) + 1) by
        simp only [mem_Iic]; linarith)])
    · exact iSup_le (fun N => indicator_le_self _ _ s)
  · intro m n hmn s
    apply indicator_le_indicator_of_subset (Iic_subset_Iic.mpr (by exact_mod_cast
      (by linarith [show (m:ℝ) ≤ n by exact_mod_cast hmn] : (m:ℝ) + 1 ≤ n + 1))) (fun _ => zero_le)

section indep
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem indep_stieltjes {X Y : Ω → ℝ → ℝ} (hXm : Measurable X) (hYm : Measurable Y)
    (hXY : IndepFun X Y P)
    (hA : ∀ ω, Monotone (zeroExt (X ω)) ∧ ∀ x, ContinuousWithinAt (zeroExt (X ω)) (Ici x) x)
    (hAi : ∀ t, Integrable (fun ω => X ω t) P)
    {F : ℝ → (ℝ → ℝ) → ℝ≥0∞} (hF1 : ∀ s y, F s y ≤ 1) (hFm : ∀ s, Measurable (F s))
    (hFc : ∀ ω, Continuous (fun s => F s (Y ω))) :
    ∫⁻ ω, stieltjesLIntegral (X ω) (fun s => F s (Y ω)) ∂P =
      stieltjesLIntegral (fun t => ∫ ω, X ω t ∂P) (fun s => ∫⁻ ω, F s (Y ω) ∂P) := by
  -- the integrated objects
  set μ : Ω → Measure ℝ := fun ω => (StieltjesFunction.mk _ (hA ω).1 (hA ω).2).measure with hμ
  set m : ℝ → ℝ := fun t => ∫ ω, X ω t ∂P with hmdef
  have hzX : ∀ t, Measurable (fun ω => zeroExt (X ω) t) := fun t => (zext_eval_meas t).comp hXm
  have hzXi : ∀ t, Integrable (fun ω => zeroExt (X ω) t) P := by
    intro t; unfold zeroExt; split_ifs
    · exact hAi t
    · exact integrable_const 0
  have hzm : ∀ t, zeroExt m t = ∫ ω, zeroExt (X ω) t ∂P := by
    intro t; unfold zeroExt; split_ifs
    · rfl
    · simp
  have hmok : Monotone (zeroExt m) ∧ ∀ x, ContinuousWithinAt (zeroExt m) (Ici x) x := by
    constructor
    · intro a b hab
      rw [hzm a, hzm b]
      exact integral_mono (hzXi a) (hzXi b) (fun ω => (hA ω).1 hab)
    · intro x
      have e : zeroExt m = fun t => ∫ ω, zeroExt (X ω) t ∂P := funext hzm
      rw [e]
      apply continuousWithinAt_of_dominated (bound := fun ω => zeroExt (X ω) (x + 1))
      · exact Eventually.of_forall (fun t => (hzX t).aestronglyMeasurable)
      · filter_upwards [Ico_mem_nhdsGE (show x < x + 1 by linarith)] with t ht
        refine ae_of_all _ (fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (zext_nonneg (hA ω).1 t)]
        exact (hA ω).1 ht.2.le
      · exact hzXi (x + 1)
      · exact ae_of_all _ (fun ω => (hA ω).2 x)
  set μb : Measure ℝ := (StieltjesFunction.mk _ hmok.1 hmok.2).measure with hμb
  set f : Ω → ℝ → ℝ≥0∞ := fun ω s => F s (Y ω) with hf
  set Ef : ℝ → ℝ≥0∞ := fun s => ∫⁻ ω, F s (Y ω) ∂P with hEf
  have hFY : ∀ s, Measurable (fun ω => F s (Y ω)) := fun s => (hFm s).comp hYm
  have hEf1 : ∀ s, Ef s ≤ 1 := by
    intro s
    calc Ef s ≤ ∫⁻ _ω, 1 ∂P := lintegral_mono (fun ω => hF1 s (Y ω))
      _ = 1 := by simp
  have hEfc : Continuous Ef := by
    rw [continuous_iff_continuousAt]
    intro s
    unfold ContinuousAt
    have := tendsto_lintegral_filter_of_dominated_convergence (μ := P) (l := 𝓝 s)
      (F := fun s' ω => F s' (Y ω)) (f := fun ω => F s (Y ω)) (fun _ => 1)
      (Eventually.of_forall (fun s' => hFY s')) (Eventually.of_forall (fun s' =>
        ae_of_all _ (fun ω => hF1 s' (Y ω)))) (by simp)
      (ae_of_all _ (fun ω => (hFc ω).tendsto s))
    exact this
  -- expectations of the cell masses
  have hEIoc : ∀ a b, a ≤ b → ∫⁻ ω, μ ω (Ioc a b) ∂P = μb (Ioc a b) := by
    intro a b hab
    simp only [hμ, hμb, zext_meas_Ioc]
    rw [hzm b, hzm a, ← integral_sub (hzXi b) (hzXi a)]
    exact (ofReal_integral_eq_lintegral_ofReal (f := fun ω => zeroExt (X ω) b - zeroExt (X ω) a)
      ((hzXi b).sub (hzXi a)) (ae_of_all _ (fun ω => sub_nonneg.mpr ((hA ω).1 hab)))).symm
  have hE0 : ∫⁻ ω, μ ω {0} ∂P = μb {0} := by
    simp only [hμ, hμb, zext_meas_singleton]
    rw [hzm 0]
    exact (ofReal_integral_eq_lintegral_ofReal (hzXi 0)
      (ae_of_all _ (fun ω => zext_nonneg (hA ω).1 0))).symm
  -- independence of integrand values and cell masses
  have hind : ∀ (s : ℝ) (ψ : (ℝ → ℝ) → ℝ≥0∞), Measurable ψ →
      ∫⁻ ω, F s (Y ω) * ψ (X ω) ∂P = Ef s * ∫⁻ ω, ψ (X ω) ∂P := by
    intro s ψ hψ
    have h := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun ((hFm s).comp hYm)
      (hψ.comp hXm) (hXY.symm.comp (hFm s) hψ)
    exact h
  have hcellψ : ∀ a b, Measurable (fun x : ℝ → ℝ => ENNReal.ofReal (zeroExt x b - zeroExt x a)) :=
    fun a b => ENNReal.measurable_ofReal.comp ((zext_eval_meas b).sub (zext_eval_meas a))
  have hgrid_mono : ∀ (T : ℝ), 0 < T → ∀ n i : ℕ, grid T n i ≤ grid T n (i + 1) := by
    intro T hT n i; unfold grid
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast; nlinarith
  have hErsum : ∀ T, 0 < T → ∀ n, ∫⁻ ω, rsum (μ ω) (f ω) T n ∂P = rsum μb Ef T n := by
    intro T hT n
    unfold rsum
    have hm1 : Measurable (fun ω => f ω 0 * μ ω {0}) := by
      simp only [hf, hμ, zext_meas_singleton]
      exact (hFY 0).mul (ENNReal.measurable_ofReal.comp (hzX 0))
    have hm2 : ∀ i ∈ Finset.range (n + 1), Measurable (fun ω =>
        f ω (grid T n (i + 1)) * μ ω (Ioc (grid T n i) (grid T n (i + 1)))) := by
      intro i _
      simp only [hf, hμ, zext_meas_Ioc]
      exact (hFY _).mul (ENNReal.measurable_ofReal.comp ((hzX _).sub (hzX _)))
    rw [lintegral_add_left hm1, lintegral_finset_sum _ hm2]
    congr 1
    · rw [← hE0]
      simp only [hf, hμ, zext_meas_singleton]
      exact hind 0 _ (ENNReal.measurable_ofReal.comp (zext_eval_meas 0))
    · apply Finset.sum_congr rfl
      intro i _
      rw [← hEIoc _ _ (hgrid_mono T hT n i)]
      simp only [hf, hμ, zext_meas_Ioc]
      exact hind _ _ (hcellψ _ _)
  -- the truncated identity
  have hμfin : ∀ ω T, μ ω (Icc 0 T) ≠ ⊤ := by
    intro ω T; simp only [hμ, zext_meas_Icc]; exact ENNReal.ofReal_ne_top
  have hlimω : ∀ T, 0 < T → ∀ ω,
      Tendsto (fun n => rsum (μ ω) (f ω) T n) atTop (𝓝 (∫⁻ s in Icc 0 T, f ω s ∂μ ω)) :=
    fun T hT ω => rsum_tendsto (μ ω) (hFc ω) (fun s => hF1 s (Y ω)) hT (hμfin ω T)
  have hrsum_meas : ∀ T n, Measurable (fun ω => rsum (μ ω) (f ω) T n) := by
    intro T n
    unfold rsum
    simp only [hf, hμ, zext_meas_singleton, zext_meas_Ioc]
    exact ((hFY 0).mul (ENNReal.measurable_ofReal.comp (hzX 0))).add
      (Finset.measurable_sum _ (fun i _ =>
        (hFY _).mul (ENNReal.measurable_ofReal.comp ((hzX _).sub (hzX _)))))
  have htrunc_meas : ∀ T, 0 < T → Measurable (fun ω => ∫⁻ s in Icc 0 T, f ω s ∂μ ω) :=
    fun T hT => measurable_of_tendsto_metrizable (hrsum_meas T)
      (tendsto_pi_nhds.mpr (hlimω T hT))
  have htrunc : ∀ T, 0 < T →
      ∫⁻ ω, ∫⁻ s in Icc 0 T, f ω s ∂μ ω ∂P = ∫⁻ s in Icc 0 T, Ef s ∂μb := by
    intro T hT
    have h1 : Tendsto (fun n => ∫⁻ ω, rsum (μ ω) (f ω) T n ∂P) atTop
        (𝓝 (∫⁻ ω, ∫⁻ s in Icc 0 T, f ω s ∂μ ω ∂P)) := by
      apply tendsto_lintegral_of_dominated_convergence (fun ω => μ ω (Icc 0 T))
        (hrsum_meas T)
      · intro n; exact ae_of_all _ (fun ω => rsum_le (μ ω) (fun s => hF1 s (Y ω)) hT n)
      · simp only [hμ, zext_meas_Icc]
        rw [← ofReal_integral_eq_lintegral_ofReal (hzXi T)
          (ae_of_all _ (fun ω => zext_nonneg (hA ω).1 T))]
        exact ENNReal.ofReal_ne_top
      · exact ae_of_all _ (hlimω T hT)
    have h2 : Tendsto (fun n => rsum μb Ef T n) atTop (𝓝 (∫⁻ s in Icc 0 T, Ef s ∂μb)) :=
      rsum_tendsto μb hEfc hEf1 hT (by rw [hμb, zext_meas_Icc]; exact ENNReal.ofReal_ne_top)
    have h1' : Tendsto (fun n => rsum μb Ef T n) atTop
        (𝓝 (∫⁻ ω, ∫⁻ s in Icc 0 T, f ω s ∂μ ω ∂P)) := by
      have e : (fun n => ∫⁻ ω, rsum (μ ω) (f ω) T n ∂P) = fun n => rsum μb Ef T n :=
        funext (hErsum T hT)
      rw [e] at h1; exact h1
    exact tendsto_nhds_unique h1' h2
  -- letting `T → ∞`
  have hL : ∀ ω, stieltjesLIntegral (X ω) (fun s => F s (Y ω)) =
      ⨆ N : ℕ, ∫⁻ s in Icc 0 ((N:ℝ) + 1), f ω s ∂μ ω := by
    intro ω
    unfold stieltjesLIntegral
    rw [dif_pos (hA ω)]
    exact lintegral_Ici_eq_iSup _ (hFc ω).measurable
  have hR : stieltjesLIntegral (fun t => ∫ ω, X ω t ∂P) (fun s => ∫⁻ ω, F s (Y ω) ∂P) =
      ⨆ N : ℕ, ∫⁻ s in Icc 0 ((N:ℝ) + 1), Ef s ∂μb := by
    unfold stieltjesLIntegral
    rw [dif_pos hmok]
    exact lintegral_Ici_eq_iSup _ hEfc.measurable
  simp_rw [hL]
  rw [hR, lintegral_iSup (fun N => htrunc_meas _ (by positivity))]
  · congr 1; funext N
    exact htrunc _ (by positivity)
  · intro M N hMN ω
    apply lintegral_mono_set
    apply Icc_subset_Icc le_rfl
    have : (M:ℝ) ≤ N := by exact_mod_cast hMN
    linarith

end indep

end BenchmarkTracking.Verification.RS

namespace BenchmarkTracking.Verification.NH

theorem regG_nonneg {d : ℕ} (M : Params d) {Ω : Type*} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (h t : ℝ) (ω : Ω) : 0 ≤ regG M B h t ω := by
  unfold regG RankBasedSDI.LoadBalancing.skorokhodReg
  apply Real.sSup_nonneg
  rintro x ⟨s, -, rfl⟩
  exact le_max_right _ _

theorem regG_le_regG0 {d : ℕ} (M : Params d) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω)
    {h t T : ℝ} (hh : 0 ≤ h) (hT : 0 ≤ T) (htT : t ≤ T) :
    regG M B h t ω ≤ regG M B 0 T ω := by
  rcases lt_or_ge t 0 with ht | ht
  · have : regG M B h t ω = 0 := by
      unfold regG RankBasedSDI.LoadBalancing.skorokhodReg
      rw [Icc_eq_empty (not_le.mpr ht), image_empty, Real.sSup_empty]
    rw [this]; exact regG_nonneg M 0 T ω
  · rw [regG_eq M B ω h t, regG_eq M B ω 0 T, reg_eq (gB_cont M hc ω) h t ht,
      reg_eq (gB_cont M hc ω) 0 T hT]
    apply max_le_max _ le_rfl
    have := runMax_mono (gB_cont M hc ω) htT
    linarith

theorem regG_integrable {d : ℕ} (M : Params d) (hM : M.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (Pr : Measure Ω) [IsProbabilityMeasure Pr] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hB : EthierKurtz.IsStandardBrownian Pr B) {h : ℝ} (hh : 0 ≤ h) (t : ℝ) :
    Integrable (fun ω => regG M B h t ω) Pr := by
  have hm := hB.1
  have hc := hB.2.1
  have hT : 0 < max t 1 := lt_of_lt_of_le one_pos (le_max_right t 1)
  have hint0 : Integrable (fun ω => regG M B 0 (max t 1) ω) Pr := by
    refine ⟨(regG_meas M hm hc 0 _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun ω => regG_nonneg M 0 (max t 1) ω))]
    refine lt_of_le_of_lt (E_regG_le M hM.2.2.2.2.1 hB hT) ?_
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
        ENNReal.ofReal_lt_top⟩))⟩
  refine hint0.mono' (regG_meas M hm hc h t).aestronglyMeasurable (ae_of_all _ (fun ω => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (regG_nonneg M h t ω)]
  exact regG_le_regG0 M hc ω hh hT.le (le_max_left t 1)

theorem eq_3_21' {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ∀ r h : ℝ, 0 ≤ r → 0 ≤ h →
      phiRep M ρ Pr B r h = -M.beta * (stieltjesLIntegral (fun t => ∫ ω, regG M B h t ω ∂Pr)
        (fun s => ∫⁻ ω, ENNReal.ofReal (Real.exp (-ρ * s - procR M ρ B r s ω)) ∂Pr)).toReal := by
  intro r h hr hh
  have hm := hB.1
  have hc := hB.2.1
  set F : ℝ → (ℝ → ℝ) → ℝ≥0∞ := fun s y =>
    ENNReal.ofReal (Real.exp (-ρ * max s 0 - max (y (max s 0)) 0)) with hF
  have hFeq : ∀ ω s, 0 ≤ s → F s (fun t => procR M ρ B r t ω) =
      ENNReal.ofReal (Real.exp (-ρ * s - procR M ρ B r s ω)) := by
    intro ω s hs
    simp only [hF, max_eq_left hs, max_eq_left (procR_nonneg M ρ hc ω r hs)]
  have hF1 : ∀ s y, F s y ≤ 1 := by
    intro s y
    simp only [hF]
    apply ENNReal.ofReal_le_one.mpr
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg hρ0.le (le_max_right s 0), le_max_right (y (max s 0)) 0]
  have hFm : ∀ s, Measurable (F s) := by
    intro s
    simp only [hF]
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.sub ((measurable_pi_apply _).max measurable_const)))
  have hFc : ∀ ω, Continuous (fun s => F s (fun t => procR M ρ B r t ω)) := by
    intro ω
    simp only [hF]
    exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_id.max continuous_const)).sub
        ((procRmax_cont M ρ hc ω r).max continuous_const)))
  have key := RS.indep_stieltjes (P := Pr) (X := fun ω t => regG M B h t ω)
    (Y := fun ω t => procR M ρ B r t ω)
    (measurable_pi_lambda _ (fun t => regG_meas M hm hc h t))
    (measurable_pi_lambda _ (fun t => procR_meas M ρ hm hc r t))
    (lemma_3_3_indep M ρ Pr B hB r h hr hh)
    (fun ω => by rw [regG_fun_eq M B ω h]; exact stieltjes_ok (gB_cont M hc ω) h)
    (fun t => regG_integrable M hM Pr hB hh t) hF1 hFm hFc
  have hE : expectG M ρ Pr B r h = stieltjesLIntegral (fun t => ∫ ω, regG M B h t ω ∂Pr)
      (fun s => ∫⁻ ω, ENNReal.ofReal (Real.exp (-ρ * s - procR M ρ B r s ω)) ∂Pr) := by
    unfold expectG
    calc ∫⁻ ω, stieltjesLIntegral (fun s => regG M B h s ω)
          (fun s => ENNReal.ofReal (Real.exp (-ρ * s - procR M ρ B r s ω))) ∂Pr
        = ∫⁻ ω, stieltjesLIntegral (fun t => regG M B h t ω)
          (fun s => F s (fun t => procR M ρ B r t ω)) ∂Pr := by
          apply lintegral_congr; intro ω
          apply stieltjes_congr; intro s hs; exact (hFeq ω s hs).symm
      _ = _ := key
      _ = _ := by
          apply stieltjes_congr; intro s hs
          apply lintegral_congr; intro ω; exact hFeq ω s hs
  unfold phiRep
  rw [hE]

end BenchmarkTracking.Verification.NH

/-! ## The running maximum of a drifted Brownian motion has no atom at a positive level -/

namespace BenchmarkTracking.Verification.NH

/-- the drifted path `u ↦ a u + σ X_u` -/
noncomputable def dpath {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (a σ : ℝ) (ω : Ω) (u : ℝ) : ℝ :=
  a * u + σ * X u.toNNReal ω

theorem dpath_cont {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous fun t => X t ω)
    (a σ : ℝ) (ω : Ω) : Continuous (dpath X a σ ω) :=
  (continuous_const.mul continuous_id).add
    (continuous_const.mul ((hc ω).comp continuous_real_toNNReal))

theorem runMax_congr {g₁ g₂ : ℝ → ℝ} (h : ∀ u, 0 ≤ u → g₁ u = g₂ u) (t : ℝ) :
    runMax g₁ t = runMax g₂ t := by
  unfold runMax
  congr 1
  apply image_congr
  intro u hu; exact h u hu.1

theorem runMax_zero (g : ℝ → ℝ) : runMax g 0 = g 0 := by
  unfold runMax; rw [max_self, Icc_self, image_singleton, csSup_singleton]

/-- countable-supremum form of the running maximum -/
noncomputable def runMaxC (g : ℝ → ℝ) (t : ℝ) : ℝ := ⨆ i : C (max t 0), g i

theorem runMax_eq_C {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) : runMax g t = runMaxC g t := by
  unfold runMax runMaxC
  rw [sSup_image_C hg.continuousOn, sSup_image']

theorem dpath_runMax_meas {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, Continuous fun t => X t ω) (a σ t : ℝ) :
    Measurable (fun ω => runMax (dpath X a σ ω) t) := by
  have e : (fun ω => runMax (dpath X a σ ω) t) = fun ω => runMaxC (dpath X a σ ω) t := by
    funext ω; exact runMax_eq_C (dpath_cont hc a σ ω) t
  rw [e]
  haveI : Countable (C (max t 0)) := (C_countable _).to_subtype
  unfold runMaxC dpath
  exact Measurable.iSup (fun i => measurable_const.add (measurable_const.mul (hm _)))

theorem runMax_split {g : ℝ → ℝ} (hg : Continuous g) {p q c : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (h : runMax g q = c) :
    runMax g p = c ∨ g p + runMax (fun v => g (p + v) - g p) (q - p) = c := by
  have hq : 0 ≤ q := hp.trans hpq
  have hK : IsCompact (g '' Icc 0 q) := isCompact_Icc.image hg
  have hne : (g '' Icc 0 q).Nonempty := (nonempty_Icc.mpr hq).image g
  have hmem := hK.sSup_mem hne
  have hrq : runMax g q = sSup (g '' Icc 0 q) := by unfold runMax; rw [max_eq_left hq]
  rw [← hrq, h] at hmem
  obtain ⟨u, hu, hgu⟩ := hmem
  have hle : ∀ v ∈ Icc 0 q, g v ≤ c := by
    intro v hv; rw [← h, hrq]; exact le_csSup hK.bddAbove (mem_image_of_mem g hv)
  rcases le_total u p with hup | hup
  · left
    apply le_antisymm
    · rw [← h]; exact runMax_mono hg hpq
    · rw [← hgu]; unfold runMax; rw [max_eq_left hp]
      exact le_csSup (isCompact_Icc.image hg).bddAbove (mem_image_of_mem g ⟨hu.1, hup⟩)
  · right
    have hqp : 0 ≤ q - p := by linarith
    have hg' : Continuous (fun v => g (p + v) - g p) :=
      (hg.comp (continuous_const.add continuous_id)).sub continuous_const
    have hval : runMax (fun v => g (p + v) - g p) (q - p) = c - g p := by
      unfold runMax; rw [max_eq_left hqp]
      apply le_antisymm
      · apply csSup_le ((nonempty_Icc.mpr hqp).image _)
        rintro _ ⟨v, hv, rfl⟩
        have := hle (p + v) ⟨by linarith [hv.1], by linarith [hv.2]⟩
        dsimp only; linarith
      · apply le_csSup (isCompact_Icc.image hg').bddAbove
        refine ⟨u - p, ⟨by linarith, by linarith [hu.2]⟩, ?_⟩
        have e : p + (u - p) = u := by ring
        dsimp only; rw [e, hgu]
    rw [hval]; ring

section noatom
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem shift_sum_null {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, Continuous fun t => X t ω) (a σ : ℝ) (hσ : 0 < σ)
    {p : ℝ} (hp : 0 < p) (T c : ℝ) :
    P {ω | dpath X a σ ω p +
      runMax (fun v => dpath X a σ ω (p + v) - dpath X a σ ω p) T = c} = 0 := by
  set p' : ℝ≥0 := p.toNNReal with hp'
  have hp'0 : p' ≠ 0 := (Real.toNNReal_pos.mpr hp).ne'
  set Z : Ω → ℝ≥0 → ℝ := fun ω t => X (p' + t) ω - X p' ω with hZ
  set V : Ω → (Iic p' → ℝ) := fun ω t => X t ω with hV
  have hind : IndepFun Z V P := hX.toIsPreBrownianReal.indepFun_shift p'
  set Φ : (ℝ≥0 → ℝ) → ℝ := fun z => runMaxC (fun u => a * u + σ * z u.toNNReal) T with hΦdef
  set φ : (Iic p' → ℝ) → ℝ := fun v => a * p + σ * v ⟨p', mem_Iic.mpr le_rfl⟩ with hφdef
  have hΦ : Measurable Φ := by
    haveI : Countable (C (max T 0)) := (C_countable _).to_subtype
    simp only [hΦdef, runMaxC]
    exact Measurable.iSup (fun i => measurable_const.add
      (measurable_const.mul (measurable_pi_apply _)))
  have hφ : Measurable φ := measurable_const.add (measurable_const.mul (measurable_pi_apply _))
  have hind2 : IndepFun (Φ ∘ Z) (φ ∘ V) P := hind.comp hΦ hφ
  have hZc : ∀ ω, Continuous (fun u : ℝ => a * u + σ * Z ω u.toNNReal) := by
    intro ω
    have h1 : Continuous (fun t : ℝ≥0 => Z ω t) :=
      ((hc ω).comp (continuous_const.add continuous_id)).sub continuous_const
    exact (continuous_const.mul continuous_id).add
      (continuous_const.mul (h1.comp continuous_real_toNNReal))
  have hev : {ω | dpath X a σ ω p +
      runMax (fun v => dpath X a σ ω (p + v) - dpath X a σ ω p) T = c} =
      {ω | (φ ∘ V) ω + (Φ ∘ Z) ω = c} := by
    ext ω
    simp only [mem_setOf_eq, comp]
    have e1 : dpath X a σ ω p = φ (V ω) := by simp [dpath, hφdef, hV, hp']
    have e2 : runMax (fun v => dpath X a σ ω (p + v) - dpath X a σ ω p) T = Φ (Z ω) := by
      rw [runMax_congr (g₂ := fun u => a * u + σ * Z ω u.toNNReal) _ T]
      · exact runMax_eq_C (hZc ω) T
      · intro u hu
        simp only [dpath, hZ, hp']
        rw [Real.toNNReal_add hp.le hu]
        ring
    rw [e2, e1]
  rw [hev]
  have hmZ : Measurable (Φ ∘ Z) :=
    hΦ.comp (measurable_pi_lambda _ (fun t => (hm _).sub (hm _)))
  have hmV : Measurable (φ ∘ V) := hφ.comp (measurable_pi_lambda _ (fun t => hm _))
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hmZ.aemeasurable hmV.aemeasurable).mp hind2
  set S : Set (ℝ × ℝ) := {x | x.2 + x.1 = c} with hSdef
  have hS : MeasurableSet S :=
    measurableSet_eq_fun (measurable_snd.add measurable_fst) measurable_const
  have hpre : {ω | (φ ∘ V) ω + (Φ ∘ Z) ω = c} = (fun ω => ((Φ ∘ Z) ω, (φ ∘ V) ω)) ⁻¹' S := rfl
  rw [hpre, ← Measure.map_apply (hmZ.prodMk hmV) hS, hprod, Measure.prod_apply hS]
  have hslice : ∀ y, (P.map (φ ∘ V)) (Prod.mk y ⁻¹' S) = 0 := by
    intro y
    have hsl : Prod.mk y ⁻¹' S = {c - y} := by
      ext x; simp only [hSdef, mem_preimage, mem_setOf_eq, mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [hsl, Measure.map_apply hmV (measurableSet_singleton _)]
    have hpre2 : (φ ∘ V) ⁻¹' {c - y} = X p' ⁻¹' {(c - y - a * p) / σ} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, comp, hφdef, hV]
      rw [eq_div_iff hσ.ne']
      constructor <;> intro h <;> linarith
    rw [hpre2, ← Measure.map_apply (hm p') (measurableSet_singleton _),
      (hX.toIsPreBrownianReal.hasLaw_eval p').map_eq]
    haveI := nullSingletonClass_gaussianReal (μ := 0) hp'0
    exact measure_singleton _
  simp [hslice]

theorem runMax_no_atom {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, Continuous fun t => X t ω) (a σ : ℝ) (hσ : 0 < σ)
    {c : ℝ} (hc0 : 0 < c) {q : ℝ} (hq : 0 ≤ q) :
    P {ω | runMax (dpath X a σ ω) q = c} = 0 := by
  have h0 := hX.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hnull0 : P {ω | c ≤ dpath X a σ ω 0} = 0 := by
    rw [ae_iff] at h0
    apply measure_mono_null _ h0
    intro ω hω hX0
    simp only [mem_setOf_eq, dpath, Real.toNNReal_zero] at hω
    rw [hX0] at hω
    linarith
  rcases hq.eq_or_lt with hq0 | hq'
  · subst hq0
    apply measure_mono_null _ hnull0
    intro ω hω
    simp only [mem_setOf_eq, runMax_zero] at hω ⊢
    exact hω.ge
  · set pn : ℕ → ℝ := fun n => q / ((n:ℝ) + 1) with hpn
    have hpn0 : ∀ n, 0 < pn n := fun n => by simp only [hpn]; positivity
    have hpnq : ∀ n, pn n ≤ q := fun n => by
      simp only [hpn]
      exact div_le_self hq (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    have hbound : ∀ n, P {ω | runMax (dpath X a σ ω) q = c} ≤
        P {ω | c ≤ runMax (dpath X a σ ω) (pn n)} := by
      intro n
      calc P {ω | runMax (dpath X a σ ω) q = c}
          ≤ P ({ω | c ≤ runMax (dpath X a σ ω) (pn n)} ∪ {ω | dpath X a σ ω (pn n) +
              runMax (fun v => dpath X a σ ω (pn n + v) - dpath X a σ ω (pn n)) (q - pn n) = c}) := by
            apply measure_mono
            intro ω hω
            rcases runMax_split (dpath_cont hc a σ ω) (hpn0 n).le (hpnq n) hω with h | h
            · left; exact h.ge
            · right; exact h
        _ ≤ P {ω | c ≤ runMax (dpath X a σ ω) (pn n)} + P {ω | dpath X a σ ω (pn n) +
              runMax (fun v => dpath X a σ ω (pn n + v) - dpath X a σ ω (pn n)) (q - pn n) = c} :=
            measure_union_le _ _
        _ = P {ω | c ≤ runMax (dpath X a σ ω) (pn n)} := by
            rw [shift_sum_null hX hm hc a σ hσ (hpn0 n), add_zero]
    set s : ℕ → Set Ω := fun n => {ω | c ≤ runMax (dpath X a σ ω) (pn n)} with hs
    have hanti : Antitone s := by
      intro m n hmn ω hω
      simp only [hs, mem_setOf_eq] at hω ⊢
      refine hω.trans (runMax_mono (dpath_cont hc a σ ω) ?_)
      simp only [hpn]
      apply div_le_div_of_nonneg_left hq (by positivity)
      have : (m:ℝ) ≤ n := by exact_mod_cast hmn
      linarith
    have hlim := tendsto_measure_iInter_atTop (μ := P) (fun n =>
      (measurableSet_le measurable_const (dpath_runMax_meas hm hc a σ _)).nullMeasurableSet)
      hanti ⟨0, measure_ne_top _ _⟩
    have hpn_lim : Tendsto pn atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul q
      simp only [mul_zero] at this
      convert this using 2 with n
      simp only [hpn]; ring
    have hInter : P (⋂ n, s n) = 0 := by
      apply measure_mono_null _ hnull0
      intro ω hω
      simp only [mem_iInter, hs, mem_setOf_eq] at hω
      have ht : Tendsto (fun n => runMax (dpath X a σ ω) (pn n)) atTop
          (𝓝 (runMax (dpath X a σ ω) 0)) :=
        ((runMax_continuous (dpath_cont hc a σ ω)).tendsto 0).comp hpn_lim
      rw [runMax_zero] at ht
      exact ge_of_tendsto ht (Eventually.of_forall hω)
    rw [hInter] at hlim
    exact le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hbound)) zero_le

theorem no_flat {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, Continuous fun t => X t ω) (a σ : ℝ) (hσ : 0 < σ)
    {c : ℝ} (hc0 : 0 < c) :
    ∀ᵐ ω ∂P, ∀ q : ℚ, 0 ≤ (q:ℝ) → runMax (dpath X a σ ω) q ≠ c := by
  rw [ae_all_iff]
  intro q
  by_cases hq : 0 ≤ (q:ℝ)
  · rw [ae_iff]
    apply measure_mono_null _ (runMax_no_atom hX hm hc a σ hσ hc0 hq)
    intro ω hω
    simp only [mem_setOf_eq, not_forall, not_not] at hω ⊢
    exact hω.2
  · exact ae_of_all _ (fun ω h => absurd h hq)

end noatom

end BenchmarkTracking.Verification.NH

/-! ## (3.16b): `φ_h(r,h) = β E[e^{-ρη_h - R^r_{η_h}}; η_h < ∞]` -/

namespace BenchmarkTracking.Verification.NH

theorem le_runMax {g : ℝ → ℝ} (hg : Continuous g) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    g s ≤ runMax g t := by
  unfold runMax
  apply le_csSup ((isCompact_Icc.image hg).bddAbove)
  exact mem_image_of_mem g ⟨hs, hst.trans (le_max_left t 0)⟩

theorem runMax_le {g : ℝ → ℝ} {t c : ℝ} (ht : 0 ≤ t) (h : ∀ s, 0 ≤ s → s ≤ t → g s ≤ c) :
    runMax g t ≤ c := by
  unfold runMax
  rw [max_eq_left ht]
  apply csSup_le ((nonempty_Icc.mpr ht).image g)
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs.1 hs.2

theorem Dp_zero {g : ℝ → ℝ} (hg : Continuous g) {h t : ℝ} (hh : 0 ≤ h)
    (hm : ∀ s, 0 ≤ s → s ≤ t → g s ≤ 0) : zeroExt (Dp g h) t = 0 := by
  rcases lt_or_ge t 0 with ht | ht
  · exact Dp_neg ht
  rw [Dp_zext hg h]
  simp only [if_pos ht]
  have := runMax_le ht hm
  rw [max_eq_right this, max_eq_right (by linarith : runMax g t - h ≤ 0)]; ring

theorem st_Iic_null (F : StieltjesFunction ℝ) {a : ℝ} (h0 : ∀ t, t ≤ a → F t = 0) :
    F.measure (Iic a) = 0 := by
  have ht : Tendsto F atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot a] with t ht
    exact (h0 t ht).symm
  rw [F.measure_Iic ht, h0 a le_rfl, sub_zero, ENNReal.ofReal_zero]

theorem Ioi_eq_iUnion (b : ℝ) : Ioi b = ⋃ N : ℕ, Ioc b (b + N) := by
  ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
  constructor
  · intro ht; obtain ⟨N, hN⟩ := exists_nat_ge (t - b); exact ⟨N, ht, by linarith⟩
  · rintro ⟨N, h1, -⟩; exact h1

theorem st_Ioi_null (F : StieltjesFunction ℝ) {b c : ℝ} (hc : ∀ t, b ≤ t → F t = c) :
    F.measure (Ioi b) = 0 := by
  rw [Ioi_eq_iUnion b]
  apply measure_iUnion_null
  intro N
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  rw [F.measure_Ioc, hc _ (by linarith), hc b le_rfl, sub_self, ENNReal.ofReal_zero]

theorem st_Ioi_le (F : StieltjesFunction ℝ) {a c : ℝ} (h0 : ∀ t, t ≤ a → F t = 0)
    (hc : ∀ t, F t ≤ c) : F.measure (Ioi a) ≤ ENNReal.ofReal c := by
  rw [Ioi_eq_iUnion a]
  calc F.measure (⋃ N : ℕ, Ioc a (a + N)) = ⨆ N : ℕ, F.measure (Ioc a (a + N)) := by
        apply Monotone.measure_iUnion
        intro m n hmn
        have : (m:ℝ) ≤ n := by exact_mod_cast hmn
        exact Ioc_subset_Ioc le_rfl (by linarith)
    _ ≤ _ := by
        apply iSup_le; intro N
        rw [F.measure_Ioc, h0 a le_rfl, sub_zero]
        exact ENNReal.ofReal_le_ofReal (hc _)

/-- a Stieltjes measure that is `0` up to `a` and `c` from `b` on is carried by `(a, b]` -/
theorem st_conc (F : StieltjesFunction ℝ) {a b c : ℝ} (ha : 0 ≤ a)
    (h0 : ∀ t, t ≤ a → F t = 0) (hc : ∀ t, b ≤ t → F t = c) {f : ℝ → ℝ≥0∞} {lo hi : ℝ≥0∞}
    (hf : ∀ t, a < t → t ≤ b → lo ≤ f t ∧ f t ≤ hi) :
    ENNReal.ofReal c * lo ≤ ∫⁻ t in Ici 0, f t ∂F.measure ∧
      ∫⁻ t in Ici 0, f t ∂F.measure ≤ ENNReal.ofReal c * hi := by
  have hIoc : F.measure (Ioc a b) = ENNReal.ofReal c := by
    rcases le_total a b with hab | hab
    · rw [F.measure_Ioc, hc b le_rfl, h0 a le_rfl, sub_zero]
    · rw [Ioc_eq_empty (not_lt.mpr hab), measure_empty, ← hc a hab, h0 a le_rfl,
        ENNReal.ofReal_zero]
  have hae : ∀ᵐ t ∂F.measure, t ∈ Ioc a b := by
    rw [ae_iff]
    apply measure_mono_null _ (measure_union_null (st_Iic_null F h0) (st_Ioi_null F hc))
    intro t ht
    simp only [mem_setOf_eq, mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with ht | ht
    · left; exact ht
    · right; exact ht
  have hres : F.measure.restrict (Ioc a b) = F.measure := Measure.restrict_eq_self_of_ae_mem hae
  constructor
  · calc ENNReal.ofReal c * lo = ∫⁻ t in Ioc a b, lo ∂F.measure := by
          rw [setLIntegral_const, hIoc, mul_comm]
      _ ≤ ∫⁻ t in Ioc a b, f t ∂F.measure :=
          setLIntegral_mono' measurableSet_Ioc (fun t ht => (hf t ht.1 ht.2).1)
      _ ≤ _ := lintegral_mono_set (fun t ht => mem_Ici.mpr (ha.trans ht.1.le))
  · calc ∫⁻ t in Ici 0, f t ∂F.measure ≤ ∫⁻ t, f t ∂F.measure := setLIntegral_le_lintegral _ _
      _ = ∫⁻ t in Ioc a b, f t ∂F.measure := by rw [hres]
      _ ≤ ∫⁻ t in Ioc a b, hi ∂F.measure :=
          setLIntegral_mono' measurableSet_Ioc (fun t ht => (hf t ht.1 ht.2).2)
      _ = _ := by rw [setLIntegral_const, hIoc, mul_comm]

/-- a Stieltjes measure that is `0` up to `a` and bounded by `c` has its mass `≤ c` in `(a,∞)` -/
theorem st_upper (F : StieltjesFunction ℝ) {a c : ℝ} (h0 : ∀ t, t ≤ a → F t = 0)
    (hc : ∀ t, F t ≤ c) {f : ℝ → ℝ≥0∞} {K : ℝ≥0∞} (hf : ∀ t, a < t → f t ≤ K) :
    ∫⁻ t in Ici 0, f t ∂F.measure ≤ K * ENNReal.ofReal c := by
  have hae : ∀ᵐ t ∂F.measure, t ∈ Ioi a := by
    rw [ae_iff]
    apply measure_mono_null _ (st_Iic_null F h0)
    intro t ht; simp only [mem_setOf_eq, mem_Ioi, not_lt] at ht; exact ht
  calc ∫⁻ t in Ici 0, f t ∂F.measure ≤ ∫⁻ t, f t ∂F.measure := setLIntegral_le_lintegral _ _
    _ = ∫⁻ t in Ioi a, f t ∂F.measure := by rw [Measure.restrict_eq_self_of_ae_mem hae]
    _ ≤ ∫⁻ t in Ioi a, K ∂F.measure := setLIntegral_mono' measurableSet_Ioi (fun t ht => hf t ht)
    _ = K * F.measure (Ioi a) := by rw [setLIntegral_const]
    _ ≤ K * ENNReal.ofReal c := by gcongr; exact st_Ioi_le F h0 hc

/-- the hitting set `{s ≥ 0 : g s = h}`; its infimum is the hitting time `η_h` -/
def hitSet (g : ℝ → ℝ) (h : ℝ) : Set ℝ := {s | 0 ≤ s ∧ g s = h}

theorem hit_facts {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (hg0 : g 0 ≤ h)
    (hne : (hitSet g h).Nonempty) :
    0 ≤ sInf (hitSet g h) ∧ g (sInf (hitSet g h)) = h ∧
      ∀ s, 0 ≤ s → s < sInf (hitSet g h) → g s < h := by
  have hcl : IsClosed (hitSet g h) := by
    have := (isClosed_Ici (a := (0:ℝ))).inter (isClosed_eq hg (continuous_const (y := h)))
    exact this
  have hbdd : BddBelow (hitSet g h) := ⟨0, fun s hs => hs.1⟩
  have hmem := hcl.csInf_mem hne hbdd
  refine ⟨hmem.1, hmem.2, fun s hs hlt => ?_⟩
  by_contra hcon
  push_neg at hcon
  obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc hs hg.continuousOn ⟨hg0, hcon⟩
  have : sInf (hitSet g h) ≤ u := csInf_le hbdd ⟨hu.1, hgu⟩
  linarith [hu.2]

theorem hit_empty {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (hg0 : g 0 ≤ h)
    (he : ¬ (hitSet g h).Nonempty) : ∀ s, 0 ≤ s → g s < h := by
  intro s hs
  by_contra hcon; push_neg at hcon
  obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc hs hg.continuousOn ⟨hg0, hcon⟩
  exact he ⟨u, hu.1, hgu⟩

theorem gap_of_lt {g : ℝ → ℝ} (hg : Continuous g) {h T : ℝ} (hT : 0 ≤ T)
    (hlt : ∀ s, 0 ≤ s → s ≤ T → g s < h) : ∃ κ > 0, ∀ s, 0 ≤ s → s ≤ T → g s ≤ h - κ := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hg.continuousOn
  refine ⟨h - g x, by linarith [hlt x hx.1 hx.2], fun s hs hsT => ?_⟩
  have := isMaxOn_iff.mp hmax s ⟨hs, hsT⟩
  linarith

open Classical in
/-- the value `f(η_h) 1{η_h < ∞}` -/
noncomputable def hitVal (g : ℝ → ℝ) (h : ℝ) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  if (hitSet g h).Nonempty then f (sInf (hitSet g h)) else 0

/-- pathwise right derivative: `(1/ε) ∫ f d(G^h − G^{h+ε}) → f(η_h) 1{η_h<∞}` -/
theorem right_lim {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (hg0 : g 0 ≤ h)
    (hR : (hitSet g h).Nonempty →
      ∀ δ : ℝ, 0 < δ → ∃ s, 0 ≤ s ∧ s < sInf (hitSet g h) + δ ∧ h < g s)
    {f : ℝ → ℝ≥0∞} (hf : ∀ x, 0 ≤ x → ContinuousWithinAt f (Ici 0) x)
    (hf1 : ∀ x, 0 ≤ x → f x ≤ 1) :
    Tendsto (fun ε => stieltjesLIntegral (Dp (fun s => g s - h) ε) f / ENNReal.ofReal ε)
      (𝓝[>] 0) (𝓝 (hitVal g h f)) := by
  have hg' : Continuous (fun s => g s - h) := hg.sub continuous_const
  unfold hitVal
  split_ifs with hne
  · obtain ⟨hη0, hgη, hbefore⟩ := hit_facts hg hg0 hne
    set η := sInf (hitSet g h) with hηdef
    have hL : f η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hf1 η hη0)
    apply ENNReal.tendsto_nhds_of_Icc
    intro e he
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhdsWithin_iff.mp (hf η hη0 (ENNReal.Icc_mem_nhds hL he.ne'))
    obtain ⟨s1, hs1, hs1δ, hgs1⟩ := hR hne δ hδ
    have hηs1 : η ≤ s1 := by
      by_contra hcon; push_neg at hcon
      linarith [hbefore s1 hs1 hcon]
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0:ℝ) < g s1 - h)] with ε hε
    have hε0 : 0 ≤ ε := hε.1.le
    set F := StieltjesFunction.mk _ (Dp_ok hg' hε0).1 (Dp_ok hg' hε0).2 with hF
    have h0 : ∀ t, t ≤ η → F t = 0 := by
      intro t ht
      show zeroExt (Dp (fun s => g s - h) ε) t = 0
      apply Dp_zero hg' hε0
      intro s hs hst
      rcases lt_or_eq_of_le (hst.trans ht) with hlt | heq
      · linarith [hbefore s hs hlt]
      · rw [heq]; linarith [hgη]
    have hc : ∀ t, s1 ≤ t → F t = ε := by
      intro t ht
      show zeroExt (Dp (fun s => g s - h) ε) t = ε
      exact Dp_val hg' hε0 (hs1.trans ht)
        ((show ε ≤ (fun s => g s - h) s1 by dsimp only; linarith [hε.2]).trans
          (le_runMax hg' hs1 ht))
    have hfb : ∀ t, η < t → t ≤ s1 → f η - e ≤ f t ∧ f t ≤ f η + e := by
      intro t ht1 ht2
      have hb : t ∈ Metric.ball η δ ∩ Ici 0 := by
        refine ⟨?_, mem_Ici.mpr (hη0.trans ht1.le)⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      exact hball hb
    obtain ⟨hlo, hhi⟩ := st_conc F hη0 h0 hc hfb
    have hJ : stieltjesLIntegral (Dp (fun s => g s - h) ε) f =
        ∫⁻ t in Ici 0, f t ∂F.measure := by
      unfold stieltjesLIntegral; rw [dif_pos (Dp_ok hg' hε0)]
    have hne0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε.1).ne'
    rw [hJ]
    constructor
    · rw [ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hlo
    · apply ENNReal.div_le_of_le_mul; rw [mul_comm]; exact hhi
  · have hlt := hit_empty hg hg0 hne
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 ≤ (ε:ℝ) := le_of_lt hε
    set F := StieltjesFunction.mk _ (Dp_ok hg' hε0).1 (Dp_ok hg' hε0).2 with hF
    have h0 : ∀ t, F t = 0 := by
      intro t
      show zeroExt (Dp (fun s => g s - h) ε) t = 0
      apply Dp_zero hg' hε0
      intro s hs _; linarith [hlt s hs]
    have hup := st_upper F (a := 0) (c := 0) (fun t _ => h0 t) (fun t => (h0 t).le) (f := f)
      (K := 1) (fun t ht => hf1 t ht.le)
    have hJ : stieltjesLIntegral (Dp (fun s => g s - h) ε) f = 0 := by
      unfold stieltjesLIntegral; rw [dif_pos (Dp_ok hg' hε0)]
      apply le_antisymm _ zero_le
      simpa using hup
    rw [hJ, ENNReal.zero_div]

/-- pathwise left derivative: `(1/ε) ∫ f d(G^{h−ε} − G^h) → f(η_h) 1{η_h<∞}` -/
theorem left_lim {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (hg0 : g 0 < h)
    {f : ℝ → ℝ≥0∞} (hf : ∀ x, 0 ≤ x → ContinuousWithinAt f (Ici 0) x)
    {ρ : ℝ} (hρ : 0 < ρ) (hdec : ∀ x, 0 ≤ x → f x ≤ ENNReal.ofReal (Real.exp (-ρ * x))) :
    Tendsto (fun ε => stieltjesLIntegral (Dp (fun s => g s - (h - ε)) ε) f / ENNReal.ofReal ε)
      (𝓝[>] 0) (𝓝 (hitVal g h f)) := by
  have hg'ε : ∀ ε : ℝ, Continuous (fun s => g s - (h - ε)) := fun ε => hg.sub continuous_const
  unfold hitVal
  split_ifs with hne
  · obtain ⟨hη0, hgη, hbefore⟩ := hit_facts hg hg0.le hne
    set η := sInf (hitSet g h) with hηdef
    have hηpos : 0 < η := by
      rcases lt_or_eq_of_le hη0 with h1 | h1
      · exact h1
      · rw [← h1] at hgη; linarith
    have hL : f η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdec η hη0)
    apply ENNReal.tendsto_nhds_of_Icc
    intro e he
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhdsWithin_iff.mp (hf η hη0 (ENNReal.Icc_mem_nhds hL he.ne'))
    set a := max (η - δ / 2) 0 with ha
    have ha0 : 0 ≤ a := le_max_right _ _
    have haη : a < η := max_lt (by linarith) hηpos
    have haδ : η - δ / 2 ≤ a := le_max_left _ _
    obtain ⟨κ, hκ, hgap⟩ :=
      gap_of_lt hg ha0 (fun s hs hsa => hbefore s hs (lt_of_le_of_lt hsa haη))
    filter_upwards [Ioo_mem_nhdsGT hκ] with ε hε
    have hε0 : 0 ≤ ε := hε.1.le
    set F := StieltjesFunction.mk _ (Dp_ok (hg'ε ε) hε0).1 (Dp_ok (hg'ε ε) hε0).2 with hF
    have h0 : ∀ t, t ≤ a → F t = 0 := by
      intro t ht
      show zeroExt (Dp (fun s => g s - (h - ε)) ε) t = 0
      apply Dp_zero (hg'ε ε) hε0
      intro s hs hst
      linarith [hgap s hs (hst.trans ht), hε.2]
    have hc : ∀ t, η ≤ t → F t = ε := by
      intro t ht
      show zeroExt (Dp (fun s => g s - (h - ε)) ε) t = ε
      exact Dp_val (hg'ε ε) hε0 (hη0.trans ht)
        ((show ε ≤ (fun s => g s - (h - ε)) η by dsimp only; linarith [hgη]).trans
          (le_runMax (hg'ε ε) hη0 ht))
    have hfb : ∀ t, a < t → t ≤ η → f η - e ≤ f t ∧ f t ≤ f η + e := by
      intro t ht1 ht2
      have hb : t ∈ Metric.ball η δ ∩ Ici 0 := by
        refine ⟨?_, mem_Ici.mpr (ha0.trans ht1.le)⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      exact hball hb
    obtain ⟨hlo, hhi⟩ := st_conc F ha0 h0 hc hfb
    have hJ : stieltjesLIntegral (Dp (fun s => g s - (h - ε)) ε) f =
        ∫⁻ t in Ici 0, f t ∂F.measure := by
      unfold stieltjesLIntegral; rw [dif_pos (Dp_ok (hg'ε ε) hε0)]
    have hne0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε.1).ne'
    rw [hJ]
    constructor
    · rw [ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hlo
    · apply ENNReal.div_le_of_le_mul; rw [mul_comm]; exact hhi
  · have hlt := hit_empty hg hg0.le hne
    rw [ENNReal.tendsto_nhds_zero]
    intro e he
    have hT0 : Tendsto (fun T : ℝ => Real.exp (-ρ * T)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hρ)
      refine this.congr (fun T => ?_)
      simp [neg_mul]
    have hT : Tendsto (fun T : ℝ => ENNReal.ofReal (Real.exp (-ρ * T))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal hT0; rwa [ENNReal.ofReal_zero] at this
    obtain ⟨T, hT0', hTe⟩ :=
      ((eventually_ge_atTop 0).and (hT.eventually (eventually_le_nhds he))).exists
    obtain ⟨κ, hκ, hgap⟩ := gap_of_lt hg hT0' (fun s hs _ => hlt s hs)
    filter_upwards [Ioo_mem_nhdsGT hκ] with ε hε
    have hε0 : 0 ≤ ε := hε.1.le
    set F := StieltjesFunction.mk _ (Dp_ok (hg'ε ε) hε0).1 (Dp_ok (hg'ε ε) hε0).2 with hF
    have h0 : ∀ t, t ≤ T → F t = 0 := by
      intro t ht
      show zeroExt (Dp (fun s => g s - (h - ε)) ε) t = 0
      apply Dp_zero (hg'ε ε) hε0
      intro s hs hst
      linarith [hgap s hs (hst.trans ht), hε.2]
    have hcF : ∀ t, F t ≤ ε := fun t => Dp_le (hg'ε ε) hε0 t
    have hfK : ∀ t, T < t → f t ≤ ENNReal.ofReal (Real.exp (-ρ * T)) := by
      intro t ht
      refine (hdec t (by linarith)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      nlinarith
    have hup := st_upper F h0 hcF hfK
    have hJ : stieltjesLIntegral (Dp (fun s => g s - (h - ε)) ε) f =
        ∫⁻ t in Ici 0, f t ∂F.measure := by
      unfold stieltjesLIntegral; rw [dif_pos (Dp_ok (hg'ε ε) hε0)]
    rw [hJ]
    apply ENNReal.div_le_of_le_mul
    calc _ ≤ _ := hup
      _ ≤ e * ENNReal.ofReal ε := by gcongr

theorem fRmax_cont {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω)) (r : ℝ)
    (ω : Ω) :
    Continuous (fun t : ℝ => ENNReal.ofReal (Real.exp (-ρ * t - procR M ρ B r (max t 0) ω))) := by
  set X : ℝ → ℝ := fun u => -((M.alpha ^ 2 / 2 - ρ) * u + M.alpha * bm B 1 u ω) with hX
  have hXc : Continuous X :=
    ((continuous_const.mul continuous_id).add (continuous_const.mul (bm_cont hc 1 ω))).neg
  have e : (fun t : ℝ => procR M ρ B r (max t 0) ω) =
      fun t => max r (runMax X (max t 0)) - X (max t 0) := by
    funext t; exact procR_closed M ρ hc ω r (le_max_right t 0)
  have hc2 : Continuous (fun t : ℝ => procR M ρ B r (max t 0) ω) := by
    rw [e]
    exact (continuous_const.max ((runMax_continuous hXc).comp
      (continuous_id.max continuous_const))).sub (hXc.comp (continuous_id.max continuous_const))
  exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
    ((continuous_const.mul continuous_id).sub hc2))

theorem fR_contWithin {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω)) (r : ℝ)
    (ω : Ω) (x : ℝ) (hx : 0 ≤ x) : ContinuousWithinAt (fR M ρ B r ω) (Ici 0) x := by
  refine (fRmax_cont M ρ hc r ω).continuousWithinAt.congr (fun y hy => ?_) ?_
  · simp only [fR, max_eq_left (mem_Ici.mp hy)]
  · simp only [fR, max_eq_left hx]

theorem fR_decay {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω)) (r : ℝ)
    (ω : Ω) (x : ℝ) (hx : 0 ≤ x) : fR M ρ B r ω x ≤ ENNReal.ofReal (Real.exp (-ρ * x)) := by
  unfold fR
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith [procR_nonneg M ρ hc ω r hx]

theorem Dp_shift_split {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω)) (r : ℝ)
    (ω : Ω) (c ε : ℝ) (hε : 0 ≤ ε) :
    stieltjesLIntegral (fun t => regG M B c t ω) (fR M ρ B r ω) =
      stieltjesLIntegral (fun t => regG M B (c + ε) t ω) (fR M ρ B r ω) +
        stieltjesLIntegral (Dp (fun s => gB M B ω s - c) ε) (fR M ρ B r ω) := by
  have e1 : (fun t => regG M B c t ω) =
      fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => 0 - (gB M B ω s - c)) t := by
    funext t; rw [regG_eq]; congr 1; funext s; ring
  have e2 : (fun t => regG M B (c + ε) t ω) =
      fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => ε - (gB M B ω s - c)) t := by
    funext t; rw [regG_eq]; congr 1; funext s; ring
  rw [e1, e2]
  exact Dp_split ((gB_cont M hc ω).sub continuous_const) hε _

theorem Jc_meas {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (r c : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    Measurable (fun ω => stieltjesLIntegral (Dp (fun s => gB M B ω s - c) ε) (fR M ρ B r ω)) := by
  have e1 : (fun ω => stieltjesLIntegral (Dp (fun s => gB M B ω s - c) ε) (fR M ρ B r ω)) =
      fun ω => stieltjesLIntegral (Dp (fun s => gB M B ω s - c) ε)
        (fun t => ENNReal.ofReal (Real.exp (-ρ * t - procR M ρ B r (max t 0) ω))) := by
    funext ω; apply stieltjes_congr; intro t ht; simp only [fR, max_eq_left ht]
  rw [e1]
  apply stieltjesLIntegral_measurable (A := fun ω => Dp (fun s => gB M B ω s - c) ε)
  · intro ω; exact Dp_ok ((gB_cont M hc ω).sub continuous_const) hε
  · intro t
    have : (fun ω => Dp (fun s => gB M B ω s - c) ε t) =
        fun ω => regG M B c t ω - regG M B (c + ε) t ω := by
      funext ω
      rw [regG_eq, regG_eq]
      show RankBasedSDI.LoadBalancing.skorokhodReg (fun s => 0 - (gB M B ω s - c)) t -
        RankBasedSDI.LoadBalancing.skorokhodReg (fun s => ε - (gB M B ω s - c)) t = _
      congr 2 <;> funext s <;> ring
    rw [this]; exact (regG_meas M hm hc c t).sub (regG_meas M hm hc (c + ε) t)
  · exact (fRmax_meas M ρ hm hc r).comp measurable_swap

theorem hitVal_le_one {d : ℕ} (M : Params d) {ρ : ℝ} (hρ : 0 < ρ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω))
    (r h : ℝ) (ω : Ω) : hitVal (gB M B ω) h (fR M ρ B r ω) ≤ 1 := by
  unfold hitVal
  split_ifs with hne
  · exact fR_le_one M hρ hc r ω _ (le_csInf hne (fun s hs => hs.1))
  · exact zero_le

/-- (3.16b) in pathwise-limit form: `φ_h(r,h) = β E[f(η_h) 1{η_h<∞}]` -/
theorem phi_h_formula' {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hσB : M.sigmaB ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B)
    (r h : ℝ) (hr : 0 ≤ r) (hh : 0 ≤ h) :
    HasDerivWithinAt (fun y => phiRep M ρ Pr B r y)
      (M.beta * (∫⁻ ω, hitVal (gB M B ω) h (fR M ρ B r ω) ∂Pr).toReal) (Ici 0) h := by
  have hm := hB.1
  have hc := hB.2.1
  have hbr := hB.2.2.1
  have hσ : 0 < M.sigmaB := lt_of_le_of_ne hM.2.2.2.2.1 (Ne.symm hσB)
  set L : Ω → ℝ≥0∞ := fun ω => hitVal (gB M B ω) h (fR M ρ B r ω) with hLdef
  set φ : ℝ → ℝ := fun y => phiRep M ρ Pr B r y with hφ
  set J : ℝ → ℝ → Ω → ℝ≥0∞ := fun c ε ω =>
    stieltjesLIntegral (Dp (fun s => gB M B ω s - c) ε) (fR M ρ B r ω) with hJ
  -- the path starts at 0
  have hstart : ∀ᵐ ω ∂Pr, gB M B ω 0 = 0 := by
    filter_upwards [(hbr 0).toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
    have hb : bm B 0 0 ω = 0 := by simp only [bm, Real.toNNReal_zero]; exact hω
    simp only [gB, hb]; ring
  -- finiteness and splitting of the expectations
  have hEfin : ∀ c, 0 ≤ c → expectG M ρ Pr B r c ≠ ⊤ := fun c hc0 =>
    ((expectG_le M ρ Pr hc hr hc0).trans_lt (expectG_zero_finite M hM hρ0 Pr hB)).ne
  have hsplit : ∀ c ε, 0 ≤ ε →
      expectG M ρ Pr B r c = expectG M ρ Pr B r (c + ε) + ∫⁻ ω, J c ε ω ∂Pr := by
    intro c ε hε
    calc expectG M ρ Pr B r c
        = ∫⁻ ω, (stieltjesLIntegral (fun s => regG M B (c + ε) s ω) (fR M ρ B r ω) + J c ε ω)
            ∂Pr := by
          show ∫⁻ ω, stieltjesLIntegral (fun s => regG M B c s ω) (fR M ρ B r ω) ∂Pr = _
          apply lintegral_congr; intro ω
          exact Dp_shift_split M ρ hc r ω c ε hε
      _ = expectG M ρ Pr B r (c + ε) + ∫⁻ ω, J c ε ω ∂Pr :=
          lintegral_add_left (F_meas M ρ hm hc r (c + ε)) _
  -- difference quotient of φ in terms of `∫ J`
  have hdiff : ∀ c ε, 0 ≤ c → 0 ≤ ε →
      φ (c + ε) - φ c = M.beta * (∫⁻ ω, J c ε ω ∂Pr).toReal := by
    intro c ε hc0 hε
    have hs := hsplit c ε hε
    have hJf : ∫⁻ ω, J c ε ω ∂Pr ≠ ⊤ := by
      have : ∫⁻ ω, J c ε ω ∂Pr ≤ expectG M ρ Pr B r c := by rw [hs]; exact le_add_self
      exact ne_top_of_le_ne_top (hEfin c hc0) this
    have hreal : (expectG M ρ Pr B r c).toReal =
        (expectG M ρ Pr B r (c + ε)).toReal + (∫⁻ ω, J c ε ω ∂Pr).toReal := by
      rw [hs, ENNReal.toReal_add (hEfin _ (by linarith)) hJf]
    simp only [hφ, phiRep]
    rw [hreal]; ring
  have hL1 : ∀ ω, L ω ≤ 1 := fun ω => hitVal_le_one M hρ0 hc r h ω
  have hLfin : ∫⁻ ω, L ω ∂Pr ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := ∫⁻ _ω, (1 : ℝ≥0∞) ∂Pr) (by simp)
    exact lintegral_mono hL1
  -- generic dominated convergence for the normalised increments
  have hslope : ∀ (c : ℝ → ℝ), (∀ᶠ ε in 𝓝[>] (0:ℝ), 0 ≤ c ε) →
      (∀ᵐ ω ∂Pr, Tendsto (fun ε => J (c ε) ε ω / ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 (L ω))) →
      Tendsto (fun ε => (∫⁻ ω, J (c ε) ε ω ∂Pr).toReal / ε) (𝓝[>] 0)
        (𝓝 (∫⁻ ω, L ω ∂Pr).toReal) := by
    intro c hc0 hae
    have hlimI : Tendsto (fun ε => ∫⁻ ω, J (c ε) ε ω / ENNReal.ofReal ε ∂Pr) (𝓝[>] 0)
        (𝓝 (∫⁻ ω, L ω ∂Pr)) := by
      apply tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact (Jc_meas M ρ hm hc r (c ε) (le_of_lt hε)).div_const _
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        refine ae_of_all _ (fun ω => ENNReal.div_le_of_le_mul ?_)
        rw [one_mul]
        exact Dp_int_le ((gB_cont M hc ω).sub continuous_const) (le_of_lt hε)
          (fR_le_one M hρ0 hc r ω)
      · simp
      · exact hae
    have h1 := (ENNReal.tendsto_toReal hLfin).comp hlimI
    apply h1.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    simp only [Function.comp]
    rw [show ∫⁻ ω, J (c ε) ε ω / ENNReal.ofReal ε ∂Pr = (∫⁻ ω, J (c ε) ε ω ∂Pr) / ENNReal.ofReal ε by
      simp only [div_eq_mul_inv]
      exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hε').ne'),
      ENNReal.toReal_div, ENNReal.toReal_ofReal hε'.le]
  -- pathwise ingredients
  have hfc : ∀ ω x, 0 ≤ x → ContinuousWithinAt (fR M ρ B r ω) (Ici 0) x :=
    fun ω x hx => fR_contWithin M ρ hc r ω x hx
  -- the right-hand hypothesis of `right_lim`, almost surely
  have hRhyp : ∀ᵐ ω ∂Pr, (hitSet (gB M B ω) h).Nonempty → ∀ δ : ℝ, 0 < δ →
      ∃ s, 0 ≤ s ∧ s < sInf (hitSet (gB M B ω) h) + δ ∧ h < gB M B ω s := by
    rcases eq_or_lt_of_le hh with hh0 | hhpos
    · have h1 := drifted_immediately_positive (hbr 0)
        (fun t => (PiLp.continuous_apply 2 _ 0).measurable.comp (hm t))
        (fun ω => (PiLp.continuous_apply 2 _ 0).comp (hc ω)) M.muB M.sigmaB hσ
      filter_upwards [h1] with ω hω1 hne δ hδ
      obtain ⟨s, hs, hpos⟩ := hω1 (δ / 2) (by linarith)
      have hinf : 0 ≤ sInf (hitSet (gB M B ω) h) := le_csInf hne (fun s hs => hs.1)
      refine ⟨s, s.2, by linarith, ?_⟩
      rw [← hh0]
      simp only [gB, bm, Real.toNNReal_coe]; exact hpos
    · have h1 := no_flat (hbr 0)
        (fun t => (PiLp.continuous_apply 2 _ 0).measurable.comp (hm t))
        (fun ω => (PiLp.continuous_apply 2 _ 0).comp (hc ω)) M.muB M.sigmaB hσ hhpos
      filter_upwards [h1, hstart] with ω hω1 hω0 hne δ hδ
      have hgc := gB_cont M hc ω
      have hdp : dpath (fun t ω => B t ω 0) M.muB M.sigmaB ω = gB M B ω := by
        funext u; rfl
      rw [hdp] at hω1
      obtain ⟨hη0, hgη, -⟩ := hit_facts hgc (by rw [hω0]; exact hh) hne
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : sInf (hitSet (gB M B ω) h) <
        sInf (hitSet (gB M B ω) h) + δ)
      have hq0 : (0:ℝ) ≤ q := hη0.trans hq1.le
      have hge : h ≤ runMax (gB M B ω) q := hgη ▸ le_runMax hgc hη0 hq1.le
      have hgt : h < runMax (gB M B ω) q := lt_of_le_of_ne hge (Ne.symm (hω1 q hq0))
      by_contra hcon
      push_neg at hcon
      have : runMax (gB M B ω) q ≤ h :=
        runMax_le hq0 (fun s hs hsq => hcon s hs (lt_of_le_of_lt hsq hq2))
      linarith
  -- right difference quotients
  have hright : Tendsto (fun ε => (φ (h + ε) - φ h) / ε) (𝓝[>] 0)
      (𝓝 (M.beta * (∫⁻ ω, L ω ∂Pr).toReal)) := by
    have hae : ∀ᵐ ω ∂Pr, Tendsto (fun ε => J h ε ω / ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 (L ω)) := by
      filter_upwards [hRhyp, hstart] with ω hω hω0
      exact right_lim (gB_cont M hc ω) (by rw [hω0]; exact hh) hω (hfc ω)
        (fun x hx => fR_le_one M hρ0 hc r ω x hx)
    have := (hslope (fun _ => h) (Eventually.of_forall (fun _ => hh)) hae).const_mul M.beta
    apply this.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hdiff h ε hh (le_of_lt hε)]; ring
  -- left difference quotients
  have hleft : 0 < h → Tendsto (fun ε => (φ (h - ε) - φ h) / (-ε)) (𝓝[>] 0)
      (𝓝 (M.beta * (∫⁻ ω, L ω ∂Pr).toReal)) := by
    intro hpos
    have hae : ∀ᵐ ω ∂Pr, Tendsto (fun ε => J (h - ε) ε ω / ENNReal.ofReal ε) (𝓝[>] 0)
        (𝓝 (L ω)) := by
      filter_upwards [hstart] with ω hω0
      exact left_lim (gB_cont M hc ω) (by rw [hω0]; exact hpos) (hfc ω) hρ0
        (fun x hx => fR_decay M ρ hc r ω x hx)
    have hc0 : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 ≤ h - ε := by
      filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε; linarith [hε.2]
    have := (hslope (fun ε => h - ε) hc0 hae).const_mul M.beta
    apply this.congr'
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    have e := hdiff (h - ε) ε (by linarith [hε.2]) hε.1.le
    rw [sub_add_cancel] at e
    rw [div_neg, ← neg_div, neg_sub, e]; ring
  have hmapR : Tendsto (fun y => y - h) (𝓝[>] h) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := (continuous_sub_right h).tendsto h
      rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy; exact sub_pos.mpr (mem_Ioi.mp hy)
  have hDR : HasDerivWithinAt φ (M.beta * (∫⁻ ω, L ω ∂Pr).toReal) (Ici h) h := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hdiffset : Ici h \ {h} = Ioi h := by
      ext x; simp only [mem_diff, mem_Ici, mem_singleton_iff, mem_Ioi]
      constructor
      · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 (Ne.symm h2)
      · intro hx; exact ⟨hx.le, hx.ne'⟩
    rw [hdiffset]
    apply (hright.comp hmapR).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [Function.comp, slope_def_field]
    rw [show h + (y - h) = y by ring]
  rcases eq_or_lt_of_le hh with hh0 | hhpos
  · rw [← hh0] at hDR ⊢; exact hDR
  · have hmapL : Tendsto (fun y => h - y) (𝓝[<] h) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have := (continuous_sub_left h).tendsto h
        rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy; exact sub_pos.mpr (mem_Iio.mp hy)
    have hDL : HasDerivWithinAt φ (M.beta * (∫⁻ ω, L ω ∂Pr).toReal) (Iic h) h := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have hdiffset : Iic h \ {h} = Iio h := by
        ext x; simp only [mem_diff, mem_Iic, mem_singleton_iff, mem_Iio]
        constructor
        · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 h2
        · intro hx; exact ⟨hx.le, hx.ne⟩
      rw [hdiffset]
      apply ((hleft hhpos).comp hmapL).congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [Function.comp, slope_def_field]
      rw [show h - (h - y) = y by ring, show -(h - y) = y - h by ring]
    have h2 := hDL.union hDR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h2
    exact h2.hasDerivWithinAt

end BenchmarkTracking.Verification.NH

/-! ## (3.16a): `φ_r(r,h) = β E ∫_0^{τ_r} e^{-ρs-R^r_s} dG^h_s` -/

namespace BenchmarkTracking.Verification.NH

/-- `p_{r₁,r₂}(s) = e^{-ρs-R^{r₁}_s} − e^{-ρs-R^{r₂}_s}` -/
noncomputable def pR {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (r₁ r₂ : ℝ) (ω : Ω) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-ρ * s - procR M ρ B r₁ (max s 0) ω) -
    Real.exp (-ρ * s - procR M ρ B r₂ (max s 0) ω))

theorem pR_cont {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω))
    (r₁ r₂ : ℝ) (ω : Ω) : Continuous (pR M ρ B r₁ r₂ ω) :=
  ENNReal.continuous_ofReal.comp
    ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub
      (procRmax_cont M ρ hc ω r₁))).sub
     (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub
      (procRmax_cont M ρ hc ω r₂))))

theorem pR_meas {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (r₁ r₂ : ℝ) :
    Measurable (uncurry fun (ω : Ω) (s : ℝ) => pR M ρ B r₁ r₂ ω s) := by
  have hu : Measurable (uncurry fun (s : ℝ) (ω : Ω) => pR M ρ B r₁ r₂ ω s) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro ω; exact pR_cont M ρ hc r₁ r₂ ω
    · intro s
      exact ENNReal.measurable_ofReal.comp
        ((Real.measurable_exp.comp (measurable_const.sub (procR_meas M ρ hm hc r₁ (max s 0)))).sub
         (Real.measurable_exp.comp (measurable_const.sub (procR_meas M ρ hm hc r₂ (max s 0)))))
  exact hu.comp measurable_swap

theorem fR_split {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω))
    (ω : Ω) {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂) {s : ℝ} (hs : 0 ≤ s) :
    fR M ρ B r₁ ω s = fR M ρ B r₂ ω s + pR M ρ B r₁ r₂ ω s := by
  unfold fR pR
  rw [max_eq_left hs]
  have hle : Real.exp (-ρ * s - procR M ρ B r₂ s ω) ≤ Real.exp (-ρ * s - procR M ρ B r₁ s ω) :=
    Real.exp_le_exp.mpr (by linarith [procR_mono' M ρ hc ω h12 hs])
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by linarith)]
  congr 1; ring

theorem pR_le {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω))
    (ω : Ω) {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂) {s : ℝ} (hs : 0 ≤ s) :
    pR M ρ B r₁ r₂ ω s ≤ ENNReal.ofReal ((r₂ - r₁) * Real.exp (-ρ * s)) := by
  unfold pR
  rw [max_eq_left hs]
  apply ENNReal.ofReal_le_ofReal
  have ha := procR_nonneg M ρ hc ω r₁ hs
  have hb := procR_nonneg M ρ hc ω r₂ hs
  have hab := procR_mono' M ρ hc ω h12 hs
  have hba : procR M ρ B r₂ s ω - procR M ρ B r₁ s ω ≤ r₂ - r₁ := by
    rw [procR_closed' M ρ hc ω r₁ hs, procR_closed' M ρ hc ω r₂ hs]
    have : max r₂ (runMax (Xp M ρ B ω) s) ≤ max r₁ (runMax (Xp M ρ B ω) s) + (r₂ - r₁) :=
      max_le (by linarith [le_max_left r₁ (runMax (Xp M ρ B ω) s)])
        (by linarith [le_max_right r₁ (runMax (Xp M ρ B ω) s)])
    linarith
  set a := procR M ρ B r₁ s ω
  set b := procR M ρ B r₂ s ω
  have hlip := exp_lip ha hb
  rw [abs_of_nonpos (by linarith : a - b ≤ 0)] at hlip
  have e1 : Real.exp (-ρ * s - a) - Real.exp (-ρ * s - b) =
      Real.exp (-ρ * s) * (Real.exp (-a) - Real.exp (-b)) := by
    rw [sub_eq_add_neg (-ρ * s) a, sub_eq_add_neg (-ρ * s) b, Real.exp_add, Real.exp_add]; ring
  rw [e1]
  have he := Real.exp_pos (-ρ * s)
  calc Real.exp (-ρ * s) * (Real.exp (-a) - Real.exp (-b)) ≤ Real.exp (-ρ * s) * (b - a) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) he.le
    _ ≤ Real.exp (-ρ * s) * (r₂ - r₁) := mul_le_mul_of_nonneg_left hba he.le
    _ = _ := by ring

theorem pR_div_le {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω))
    (ω : Ω) {r₁ r₂ ε : ℝ} (h12 : r₁ ≤ r₂) (hd : r₂ - r₁ ≤ ε) (hε : 0 < ε) {s : ℝ}
    (hs : 0 ≤ s) : pR M ρ B r₁ r₂ ω s / ENNReal.ofReal ε ≤ ENNReal.ofReal (Real.exp (-ρ * s)) := by
  apply ENNReal.div_le_of_le_mul
  calc pR M ρ B r₁ r₂ ω s ≤ ENNReal.ofReal ((r₂ - r₁) * Real.exp (-ρ * s)) := pR_le M ρ hc ω h12 hs
    _ ≤ ENNReal.ofReal (ε * Real.exp (-ρ * s)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le)
    _ = _ := by rw [mul_comm, ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem stieltjes_add {A : ℝ → ℝ} {f g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    stieltjesLIntegral A (fun s => f s + g s) = stieltjesLIntegral A f + stieltjesLIntegral A g := by
  unfold stieltjesLIntegral
  split_ifs
  · exact lintegral_add_right _ hg
  · simp

theorem stieltjes_div {A : ℝ → ℝ} {f : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ⊤) :
    stieltjesLIntegral A (fun s => f s / c) = stieltjesLIntegral A f / c := by
  unfold stieltjesLIntegral
  split_ifs
  · simp only [div_eq_mul_inv]
    exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hc)
  · exact (ENNReal.top_div_of_ne_top hct).symm

theorem exp_slope1 : Tendsto (fun ε : ℝ => (Real.exp ε - 1) / ε) (𝓝[>] 0) (𝓝 1) := by
  have h := Real.hasDerivAt_exp 0
  rw [hasDerivAt_iff_tendsto_slope, Real.exp_zero] at h
  apply (h.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [slope_def_field, Real.exp_zero, sub_zero]

theorem exp_slope2 : Tendsto (fun ε : ℝ => (1 - Real.exp (-ε)) / ε) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun ε : ℝ => Real.exp (-ε)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun ε : ℝ => Real.exp (-ε)) := Real.continuous_exp.comp continuous_neg
    have h := hc.tendsto 0
    simp only [neg_zero, Real.exp_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have := h1.mul exp_slope1
  rw [one_mul] at this
  apply this.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [mul_div_assoc', mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem pt_right (c m x r : ℝ) :
    Tendsto (fun ε => (Real.exp (c - (max r m - x)) - Real.exp (c - (max (r + ε) m - x))) / ε)
      (𝓝[>] 0) (𝓝 (if m ≤ r then Real.exp (c - (max r m - x)) else 0)) := by
  split_ifs with hm
  · have := exp_slope2.const_mul (Real.exp (c - (max r m - x)))
    rw [mul_one] at this
    apply this.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    rw [max_eq_left hm, max_eq_left (by linarith : m ≤ r + ε)]
    have e : Real.exp (c - (r + ε - x)) = Real.exp (c - (r - x)) * Real.exp (-ε) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]; ring
  · push_neg at hm
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0:ℝ) < m - r)] with ε hε
    rw [max_eq_right hm.le, max_eq_right (by linarith [hε.2] : r + ε ≤ m), sub_self, zero_div]

theorem pt_left (c m x r : ℝ) :
    Tendsto (fun ε => (Real.exp (c - (max (r - ε) m - x)) - Real.exp (c - (max r m - x))) / ε)
      (𝓝[>] 0) (𝓝 (if m < r then Real.exp (c - (max r m - x)) else 0)) := by
  split_ifs with hm
  · have := exp_slope1.const_mul (Real.exp (c - (max r m - x)))
    rw [mul_one] at this
    apply this.congr'
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0:ℝ) < r - m)] with ε hε
    rw [max_eq_left hm.le, max_eq_left (by linarith [hε.2] : m ≤ r - ε)]
    have e : Real.exp (c - (r - ε - x)) = Real.exp (c - (r - x)) * Real.exp ε := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]; ring
  · push_neg at hm
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    rw [max_eq_right hm, max_eq_right (by linarith : r - ε ≤ m), sub_self, zero_div]

theorem pR_right_pt {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω))
    (ω : Ω) (r : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun ε => pR M ρ B r (r + ε) ω s / ENNReal.ofReal ε) (𝓝[>] 0)
      (𝓝 (if runMax (Xp M ρ B ω) s ≤ r then fR M ρ B r ω s else 0)) := by
  have h := ENNReal.tendsto_ofReal (pt_right (-ρ * s) (runMax (Xp M ρ B ω) s) (Xp M ρ B ω s) r)
  have e0 : ENNReal.ofReal (if runMax (Xp M ρ B ω) s ≤ r then
      Real.exp (-ρ * s - (max r (runMax (Xp M ρ B ω) s) - Xp M ρ B ω s)) else 0) =
      (if runMax (Xp M ρ B ω) s ≤ r then fR M ρ B r ω s else 0) := by
    split_ifs
    · unfold fR; rw [procR_closed' M ρ hc ω r hs]
    · exact ENNReal.ofReal_zero
  rw [e0] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  unfold pR
  rw [max_eq_left hs, procR_closed' M ρ hc ω r hs, procR_closed' M ρ hc ω (r + ε) hs,
    ENNReal.ofReal_div_of_pos hε']

theorem pR_left_pt {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω))
    (ω : Ω) (r : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun ε => pR M ρ B (r - ε) r ω s / ENNReal.ofReal ε) (𝓝[>] 0)
      (𝓝 (if runMax (Xp M ρ B ω) s < r then fR M ρ B r ω s else 0)) := by
  have h := ENNReal.tendsto_ofReal (pt_left (-ρ * s) (runMax (Xp M ρ B ω) s) (Xp M ρ B ω s) r)
  have e0 : ENNReal.ofReal (if runMax (Xp M ρ B ω) s < r then
      Real.exp (-ρ * s - (max r (runMax (Xp M ρ B ω) s) - Xp M ρ B ω s)) else 0) =
      (if runMax (Xp M ρ B ω) s < r then fR M ρ B r ω s else 0) := by
    split_ifs
    · unfold fR; rw [procR_closed' M ρ hc ω r hs]
    · exact ENNReal.ofReal_zero
  rw [e0] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  unfold pR
  rw [max_eq_left hs, procR_closed' M ρ hc ω r hs, procR_closed' M ρ hc ω (r - ε) hs,
    ENNReal.ofReal_div_of_pos hε']

theorem reg_zext_eq {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (hg0 : g 0 ≤ h) :
    zeroExt (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t) =
      fun t => max (runMax g t - h) 0 := by
  funext t
  unfold zeroExt
  split_ifs with ht
  · exact reg_eq hg h t ht
  · have : runMax g t = g 0 := by
      unfold runMax
      rw [max_eq_right (not_le.mp ht).le, Icc_self, image_singleton, csSup_singleton]
    rw [this]; exact (max_eq_right (by linarith)).symm

theorem reg_no_atom {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (hg0 : g 0 ≤ h) (x : ℝ) :
    (StieltjesFunction.mk _ (stieltjes_ok hg h).1 (stieltjes_ok hg h).2).measure {x} = 0 := by
  rw [StieltjesFunction.measure_singleton]
  have hcont : Continuous (fun t => max (runMax g t - h) 0) :=
    ((runMax_continuous hg).sub continuous_const).max continuous_const
  have hl : leftLim (StieltjesFunction.mk _ (stieltjes_ok hg h).1 (stieltjes_ok hg h).2) x =
      (StieltjesFunction.mk _ (stieltjes_ok hg h).1 (stieltjes_ok hg h).2) x := by
    apply leftLim_eq_of_tendsto
    show Tendsto (zeroExt (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t))
      (𝓝[<] x) (𝓝 (zeroExt (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t) x))
    rw [reg_zext_eq hg hg0]
    exact (hcont.tendsto x).mono_left nhdsWithin_le_nhds
  rw [hl, sub_self, ENNReal.ofReal_zero]

theorem flat_null {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (hg0 : g 0 ≤ h) {X : ℝ → ℝ} {r : ℝ}
    (H : ∀ s₁ s₂, 0 ≤ s₁ → s₁ < s₂ → runMax X s₁ = r → runMax X s₂ ≠ r) :
    (StieltjesFunction.mk _ (stieltjes_ok hg h).1 (stieltjes_ok hg h).2).measure
      {s | 0 ≤ s ∧ runMax X s = r} = 0 := by
  have hsub : ({s | 0 ≤ s ∧ runMax X s = r} : Set ℝ).Subsingleton := by
    intro x hx y hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hxy | hxy
    · exact H x y hx.1 hxy hx.2 hy.2
    · exact H y x hy.1 hxy hy.2 hx.2
  rcases hsub.eq_empty_or_singleton with he | ⟨x, hx⟩
  · rw [he, measure_empty]
  · rw [hx]; exact reg_no_atom hg hg0 x

theorem tau_iff {X : ℝ → ℝ} (hX : Continuous X) (hX0 : X 0 = 0) {r s : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) : runMax X s < r ↔ ∀ u ∈ Icc 0 s, X u ≠ r := by
  constructor
  · intro h u hu heq
    have := le_runMax hX hu.1 hu.2
    linarith
  · intro h
    by_contra hcon; push_neg at hcon
    obtain ⟨u, hu, hmax⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs) hX.continuousOn
    have hm : runMax X s ≤ X u := runMax_le hs (fun v hv hvs => isMaxOn_iff.mp hmax v ⟨hv, hvs⟩)
    obtain ⟨v, hv, hXv⟩ := intermediate_value_Icc hu.1 hX.continuousOn
      (⟨by rw [hX0]; exact hr, by linarith⟩ : r ∈ Icc (X 0) (X u))
    exact h v ⟨hv.1, hv.2.trans hu.2⟩ hXv

theorem Pdiv_meas {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (h r₁ r₂ : ℝ) (c : ℝ≥0∞) :
    Measurable (fun ω => stieltjesLIntegral (fun s => regG M B h s ω)
      (fun s => pR M ρ B r₁ r₂ ω s / c)) := by
  apply stieltjesLIntegral_measurable
  · intro ω
    rw [regG_fun_eq M B ω h]
    exact stieltjes_ok (gB_cont M hc ω) h
  · intro t; exact regG_meas M hm hc h t
  · exact (pR_meas M ρ hm hc r₁ r₂).div_const c

theorem W_meas {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (h : ℝ) :
    Measurable (fun ω => stieltjesLIntegral (fun s => regG M B h s ω)
      (fun s => ENNReal.ofReal (Real.exp (-ρ * s)))) := by
  apply stieltjesLIntegral_measurable
  · intro ω
    rw [regG_fun_eq M B ω h]
    exact stieltjes_ok (gB_cont M hc ω) h
  · intro t; exact regG_meas M hm hc h t
  · exact (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))).comp measurable_snd

/-- pathwise right quotient: `(1/ε)∫ p_{r,r+ε} dG^h → ∫ 1{s<τ_r} e^{-ρs-R^r_s} dG^h` -/
theorem inner_right {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω))
    (ω : Ω) {r h : ℝ} (hg0 : gB M B ω 0 ≤ h)
    (H : ∀ s₁ s₂, 0 ≤ s₁ → s₁ < s₂ → runMax (Xp M ρ B ω) s₁ = r → runMax (Xp M ρ B ω) s₂ ≠ r)
    (hfin : stieltjesLIntegral (fun s => regG M B h s ω)
      (fun s => ENNReal.ofReal (Real.exp (-ρ * s))) ≠ ⊤) :
    Tendsto (fun ε => stieltjesLIntegral (fun s => regG M B h s ω)
        (fun s => pR M ρ B r (r + ε) ω s / ENNReal.ofReal ε)) (𝓝[>] 0)
      (𝓝 (stieltjesLIntegral (fun s => regG M B h s ω)
        (fun s => if runMax (Xp M ρ B ω) s < r then fR M ρ B r ω s else 0))) := by
  rw [regG_fun_eq M B ω h] at hfin ⊢
  have P := stieltjes_ok (gB_cont M hc ω) h
  unfold stieltjesLIntegral at hfin ⊢
  simp only [dif_pos P] at hfin ⊢
  apply tendsto_lintegral_filter_of_dominated_convergence
    (fun s => ENNReal.ofReal (Real.exp (-ρ * s)))
  · exact Eventually.of_forall (fun ε => (pR_cont M ρ hc r (r + ε) ω).measurable.div_const _)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    rw [ae_restrict_iff' measurableSet_Ici]
    exact ae_of_all _ (fun s hs => pR_div_le M ρ hc ω (by linarith) (by linarith) hε' hs)
  · exact hfin
  · have hnull := flat_null (gB_cont M hc ω) hg0 H
    have hae : ∀ᵐ s ∂(StieltjesFunction.mk _ P.1 P.2).measure,
        ¬ (0 ≤ s ∧ runMax (Xp M ρ B ω) s = r) := by
      rw [ae_iff]; simp only [not_not]; exact hnull
    rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards [hae] with s hs hs0
    have hne : runMax (Xp M ρ B ω) s ≠ r := fun h' => hs ⟨hs0, h'⟩
    have := pR_right_pt M ρ hc ω r hs0
    convert this using 2
    by_cases h1 : runMax (Xp M ρ B ω) s < r
    · rw [if_pos h1, if_pos h1.le]
    · rw [if_neg h1, if_neg (fun h2 => h1 (lt_of_le_of_ne h2 hne))]

/-- pathwise left quotient: `(1/ε)∫ p_{r-ε,r} dG^h → ∫ 1{s<τ_r} e^{-ρs-R^r_s} dG^h` -/
theorem inner_left {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hc : ∀ ω, Continuous (fun t => B t ω))
    (ω : Ω) {r h : ℝ}
    (hfin : stieltjesLIntegral (fun s => regG M B h s ω)
      (fun s => ENNReal.ofReal (Real.exp (-ρ * s))) ≠ ⊤) :
    Tendsto (fun ε => stieltjesLIntegral (fun s => regG M B h s ω)
        (fun s => pR M ρ B (r - ε) r ω s / ENNReal.ofReal ε)) (𝓝[>] 0)
      (𝓝 (stieltjesLIntegral (fun s => regG M B h s ω)
        (fun s => if runMax (Xp M ρ B ω) s < r then fR M ρ B r ω s else 0))) := by
  rw [regG_fun_eq M B ω h] at hfin ⊢
  have P := stieltjes_ok (gB_cont M hc ω) h
  unfold stieltjesLIntegral at hfin ⊢
  simp only [dif_pos P] at hfin ⊢
  apply tendsto_lintegral_filter_of_dominated_convergence
    (fun s => ENNReal.ofReal (Real.exp (-ρ * s)))
  · exact Eventually.of_forall (fun ε => (pR_cont M ρ hc (r - ε) r ω).measurable.div_const _)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    rw [ae_restrict_iff' measurableSet_Ici]
    exact ae_of_all _ (fun s hs => pR_div_le M ρ hc ω (by linarith) (by linarith) hε' hs)
  · exact hfin
  · rw [ae_restrict_iff' measurableSet_Ici]
    exact ae_of_all _ (fun s hs0 => pR_left_pt M ρ hc ω r hs0)

/-- a.s. the running maximum of `X` is never flat at level `r ≥ 0` -/
theorem Xp_noflat {d : ℕ} (M : Params d) {ρ : ℝ} (hρ : 0 < ρ)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hB : EthierKurtz.IsStandardBrownian Pr B)
    {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ ω ∂Pr, ∀ s₁ s₂, 0 ≤ s₁ → s₁ < s₂ → runMax (Xp M ρ B ω) s₁ = r →
      runMax (Xp M ρ B ω) s₂ ≠ r := by
  have hm := hB.1
  have hc := hB.2.1
  have hbr := hB.2.2.1
  rcases hr.eq_or_lt with hr0 | hrpos
  · filter_upwards [Xp_pos M hρ Pr hB] with ω hω s₁ s₂ hs₁ h12 _ heq
    obtain ⟨s, hs, hsle, hpos⟩ := hω s₂ (by linarith)
    have := le_runMax (Xp_cont M ρ hc ω) hs hsle
    rw [heq, ← hr0] at this; linarith
  have hα0 : 0 ≤ M.alpha := by unfold Params.alpha; exact Real.sqrt_nonneg _
  rcases hα0.eq_or_lt with hα | hα
  · refine ae_of_all _ (fun ω s₁ s₂ hs₁ h12 h1 h2 => ?_)
    have hX : ∀ u, Xp M ρ B ω u = ρ * u := by intro u; simp only [Xp, ← hα]; ring
    have hle : runMax (Xp M ρ B ω) s₁ ≤ ρ * s₁ :=
      runMax_le hs₁ (fun u _ hu => by rw [hX]; nlinarith)
    have hge : ρ * s₂ ≤ runMax (Xp M ρ B ω) s₂ := by
      rw [← hX]; exact le_runMax (Xp_cont M ρ hc ω) (by linarith) le_rfl
    nlinarith
  · have hneg : IsBrownianReal (fun t ω => -(B t ω 1)) Pr := (hbr 1).neg
    have h1 := no_flat hneg
      (fun t => ((PiLp.continuous_apply 2 _ 1).measurable.comp (hm t)).neg)
      (fun ω => ((PiLp.continuous_apply 2 _ 1).comp (hc ω)).neg) (-(M.alpha ^ 2 / 2 - ρ))
      M.alpha hα hrpos
    filter_upwards [h1] with ω hω s₁ s₂ hs₁ h12 h1 h2
    have hdp : dpath (fun t ω => -(B t ω 1)) (-(M.alpha ^ 2 / 2 - ρ)) M.alpha ω = Xp M ρ B ω := by
      funext u; simp only [dpath, Xp, bm]; ring
    rw [hdp] at hω
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h12
    have hq0 : (0:ℝ) ≤ q := hs₁.trans hq1.le
    have a1 := runMax_mono (Xp_cont M ρ hc ω) hq1.le
    have a2 := runMax_mono (Xp_cont M ρ hc ω) hq2.le
    exact hω q hq0 (le_antisymm (by linarith) (by linarith))

/-- (3.16a) in pathwise form: `φ_r(r,h) = β E ∫ 1{m_s<r} e^{-ρs-R^r_s} dG^h_s` -/
theorem phi_r_formula' {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B)
    (r h : ℝ) (hr : 0 ≤ r) (hh : 0 ≤ h) :
    HasDerivWithinAt (fun y => phiRep M ρ Pr B y h)
      (M.beta * (∫⁻ ω, stieltjesLIntegral (fun s => regG M B h s ω)
        (fun s => if runMax (Xp M ρ B ω) s < r then fR M ρ B r ω s else 0) ∂Pr).toReal)
      (Ici 0) r := by
  have hm := hB.1
  have hc := hB.2.1
  have hbr := hB.2.2.1
  set Lim : Ω → ℝ≥0∞ := fun ω => stieltjesLIntegral (fun s => regG M B h s ω)
    (fun s => if runMax (Xp M ρ B ω) s < r then fR M ρ B r ω s else 0) with hLim
  set φ : ℝ → ℝ := fun y => phiRep M ρ Pr B y h with hφ
  set P : ℝ → ℝ → Ω → ℝ≥0∞ := fun r₁ r₂ ω =>
    stieltjesLIntegral (fun s => regG M B h s ω) (pR M ρ B r₁ r₂ ω) with hP
  set W : Ω → ℝ≥0∞ := fun ω => stieltjesLIntegral (fun s => regG M B 0 s ω)
    (fun s => ENNReal.ofReal (Real.exp (-ρ * s))) with hWdef
  have hW : ∫⁻ ω, W ω ∂Pr < ⊤ := expectW_finite M hM hρ0 Pr hB
  have hWfin : ∀ᵐ ω ∂Pr, W ω < ⊤ := ae_lt_top (W_meas M ρ hm hc 0) hW.ne
  have hWh : ∀ ω, W ω < ⊤ → stieltjesLIntegral (fun s => regG M B h s ω)
      (fun s => ENNReal.ofReal (Real.exp (-ρ * s))) ≠ ⊤ := by
    intro ω hω
    refine ne_top_of_le_ne_top hω.ne ?_
    simp only [hWdef]
    rw [regG_fun_eq M B ω h, regG_fun_eq M B ω 0]
    exact stieltjes_le (gB_cont M hc ω) hh (fun s _ => le_rfl)
  have hstart : ∀ᵐ ω ∂Pr, gB M B ω 0 = 0 := by
    filter_upwards [(hbr 0).toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
    have hb : bm B 0 0 ω = 0 := by simp only [bm, Real.toNNReal_zero]; exact hω
    simp only [gB, hb]; ring
  have hEfin : ∀ c, 0 ≤ c → expectG M ρ Pr B c h ≠ ⊤ := fun c hc0 =>
    ((expectG_le M ρ Pr hc hc0 hh).trans_lt (expectG_zero_finite M hM hρ0 Pr hB)).ne
  have hsplit : ∀ r₁ r₂, r₁ ≤ r₂ →
      expectG M ρ Pr B r₁ h = expectG M ρ Pr B r₂ h + ∫⁻ ω, P r₁ r₂ ω ∂Pr := by
    intro r₁ r₂ h12
    calc expectG M ρ Pr B r₁ h
        = ∫⁻ ω, (stieltjesLIntegral (fun s => regG M B h s ω) (fR M ρ B r₂ ω) + P r₁ r₂ ω)
            ∂Pr := by
          show ∫⁻ ω, stieltjesLIntegral (fun s => regG M B h s ω) (fR M ρ B r₁ ω) ∂Pr = _
          apply lintegral_congr; intro ω
          rw [stieltjes_congr (f₂ := fun s => fR M ρ B r₂ ω s + pR M ρ B r₁ r₂ ω s)
            (fun s hs => fR_split M ρ hc ω h12 hs)]
          exact stieltjes_add (pR_cont M ρ hc r₁ r₂ ω).measurable
      _ = _ := lintegral_add_left (F_meas M ρ hm hc r₂ h) _
  have hdiff : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ →
      φ r₂ - φ r₁ = M.beta * (∫⁻ ω, P r₁ r₂ ω ∂Pr).toReal := by
    intro r₁ r₂ h1 h12
    have hs := hsplit r₁ r₂ h12
    have hPf : ∫⁻ ω, P r₁ r₂ ω ∂Pr ≠ ⊤ := by
      have : ∫⁻ ω, P r₁ r₂ ω ∂Pr ≤ expectG M ρ Pr B r₁ h := by rw [hs]; exact le_add_self
      exact ne_top_of_le_ne_top (hEfin r₁ h1) this
    have hreal : (expectG M ρ Pr B r₁ h).toReal =
        (expectG M ρ Pr B r₂ h).toReal + (∫⁻ ω, P r₁ r₂ ω ∂Pr).toReal := by
      rw [hs, ENNReal.toReal_add (hEfin _ (by linarith)) hPf]
    simp only [hφ, phiRep]
    rw [hreal]; ring
  have hLfin : ∫⁻ ω, Lim ω ∂Pr ≠ ⊤ := by
    refine ne_top_of_le_ne_top hW.ne (lintegral_mono (fun ω => ?_))
    simp only [hLim, hWdef]
    rw [regG_fun_eq M B ω h, regG_fun_eq M B ω 0]
    apply stieltjes_le (gB_cont M hc ω) hh
    intro s hs
    split_ifs
    · exact fR_decay M ρ hc r ω s hs
    · exact zero_le
  have hslope : ∀ (a b : ℝ → ℝ), (∀ᶠ ε in 𝓝[>] (0:ℝ), a ε ≤ b ε ∧ b ε - a ε ≤ ε) →
      (∀ᵐ ω ∂Pr, Tendsto (fun ε => stieltjesLIntegral (fun s => regG M B h s ω)
        (fun s => pR M ρ B (a ε) (b ε) ω s / ENNReal.ofReal ε)) (𝓝[>] 0) (𝓝 (Lim ω))) →
      Tendsto (fun ε => (∫⁻ ω, P (a ε) (b ε) ω ∂Pr).toReal / ε) (𝓝[>] 0)
        (𝓝 (∫⁻ ω, Lim ω ∂Pr).toReal) := by
    intro a b hab hae
    have hlimI : Tendsto (fun ε => ∫⁻ ω, stieltjesLIntegral (fun s => regG M B h s ω)
        (fun s => pR M ρ B (a ε) (b ε) ω s / ENNReal.ofReal ε) ∂Pr) (𝓝[>] 0)
        (𝓝 (∫⁻ ω, Lim ω ∂Pr)) := by
      apply tendsto_lintegral_filter_of_dominated_convergence W
      · exact Eventually.of_forall (fun ε => Pdiv_meas M ρ hm hc h (a ε) (b ε) _)
      · filter_upwards [hab, self_mem_nhdsWithin] with ε hε hε0
        refine ae_of_all _ (fun ω => ?_)
        simp only [hWdef]
        rw [regG_fun_eq M B ω h, regG_fun_eq M B ω 0]
        exact stieltjes_le (gB_cont M hc ω) hh (fun s hs => pR_div_le M ρ hc ω hε.1 hε.2 hε0 hs)
      · exact hW.ne
      · exact hae
    have h1 := (ENNReal.tendsto_toReal hLfin).comp hlimI
    apply h1.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    have hne : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε').ne'
    have e1 : ∀ ω, stieltjesLIntegral (fun s => regG M B h s ω)
        (fun s => pR M ρ B (a ε) (b ε) ω s / ENNReal.ofReal ε) =
        P (a ε) (b ε) ω / ENNReal.ofReal ε := fun ω => stieltjes_div hne ENNReal.ofReal_ne_top
    simp only [Function.comp, e1]
    rw [show ∫⁻ ω, P (a ε) (b ε) ω / ENNReal.ofReal ε ∂Pr =
        (∫⁻ ω, P (a ε) (b ε) ω ∂Pr) / ENNReal.ofReal ε by
      simp only [div_eq_mul_inv]
      exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hne),
      ENNReal.toReal_div, ENNReal.toReal_ofReal hε'.le]
  -- right difference quotients
  have hright : Tendsto (fun ε => (φ (r + ε) - φ r) / ε) (𝓝[>] 0)
      (𝓝 (M.beta * (∫⁻ ω, Lim ω ∂Pr).toReal)) := by
    have hae : ∀ᵐ ω ∂Pr, Tendsto (fun ε => stieltjesLIntegral (fun s => regG M B h s ω)
        (fun s => pR M ρ B r (r + ε) ω s / ENNReal.ofReal ε)) (𝓝[>] 0) (𝓝 (Lim ω)) := by
      filter_upwards [hWfin, hstart, Xp_noflat M hρ0 Pr hB hr] with ω hω1 hω0 hH
      exact inner_right M ρ hc ω (by rw [hω0]; exact hh) hH (hWh ω hω1)
    have hab : ∀ᶠ ε in 𝓝[>] (0:ℝ), (fun _ => r) ε ≤ (fun ε => r + ε) ε ∧
        (fun ε => r + ε) ε - (fun _ => r) ε ≤ ε := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : (0:ℝ) < ε := hε
      exact ⟨by linarith, by linarith⟩
    have := (hslope (fun _ => r) (fun ε => r + ε) hab hae).const_mul M.beta
    apply this.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : (0:ℝ) < ε := hε
    rw [hdiff r (r + ε) hr (by linarith)]; ring
  -- left difference quotients
  have hleft : 0 < r → Tendsto (fun ε => (φ (r - ε) - φ r) / (-ε)) (𝓝[>] 0)
      (𝓝 (M.beta * (∫⁻ ω, Lim ω ∂Pr).toReal)) := by
    intro hpos
    have hae : ∀ᵐ ω ∂Pr, Tendsto (fun ε => stieltjesLIntegral (fun s => regG M B h s ω)
        (fun s => pR M ρ B (r - ε) r ω s / ENNReal.ofReal ε)) (𝓝[>] 0) (𝓝 (Lim ω)) := by
      filter_upwards [hWfin] with ω hω1
      exact inner_left M ρ hc ω (hWh ω hω1)
    have hab : ∀ᶠ ε in 𝓝[>] (0:ℝ), (fun ε => r - ε) ε ≤ (fun _ => r) ε ∧
        (fun _ => r) ε - (fun ε => r - ε) ε ≤ ε := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : (0:ℝ) < ε := hε
      exact ⟨by linarith, by linarith⟩
    have := (hslope (fun ε => r - ε) (fun _ => r) hab hae).const_mul M.beta
    apply this.congr'
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    have e := hdiff (r - ε) r (by linarith [hε.2]) (by linarith [hε.1])
    rw [div_neg, ← neg_div, neg_sub, e]; ring
  have hmapR : Tendsto (fun y => y - r) (𝓝[>] r) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := (continuous_sub_right r).tendsto r
      rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy; exact sub_pos.mpr (mem_Ioi.mp hy)
  have hDR : HasDerivWithinAt φ (M.beta * (∫⁻ ω, Lim ω ∂Pr).toReal) (Ici r) r := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hdiffset : Ici r \ {r} = Ioi r := by
      ext x; simp only [mem_diff, mem_Ici, mem_singleton_iff, mem_Ioi]
      constructor
      · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 (Ne.symm h2)
      · intro hx; exact ⟨hx.le, hx.ne'⟩
    rw [hdiffset]
    apply (hright.comp hmapR).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [Function.comp, slope_def_field]
    rw [show r + (y - r) = y by ring]
  rcases eq_or_lt_of_le hr with hr0 | hrpos
  · rw [← hr0] at hDR ⊢; exact hDR
  · have hmapL : Tendsto (fun y => r - y) (𝓝[<] r) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have := (continuous_sub_left r).tendsto r
        rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy; exact sub_pos.mpr (mem_Iio.mp hy)
    have hDL : HasDerivWithinAt φ (M.beta * (∫⁻ ω, Lim ω ∂Pr).toReal) (Iic r) r := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have hdiffset : Iic r \ {r} = Iio r := by
        ext x; simp only [mem_diff, mem_Iic, mem_singleton_iff, mem_Iio]
        constructor
        · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 h2
        · intro hx; exact ⟨hx.le, hx.ne⟩
      rw [hdiffset]
      apply ((hleft hrpos).comp hmapL).congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [Function.comp, slope_def_field]
      rw [show r - (r - y) = y by ring, show -(r - y) = y - r by ring]
    have h2 := hDL.union hDR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h2
    exact h2.hasDerivWithinAt

end BenchmarkTracking.Verification.NH

open BenchmarkTracking.Verification in
theorem solution {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ∀ r h : ℝ, 0 ≤ r → 0 ≤ h →
      pd2₁ (phiRep M ρ Pr B) (Ici 0) r h =
        M.beta * (∫⁻ ω, stieltjesLIntegral (fun s => regG M B h s ω)
          ({s : ℝ | ∀ u ∈ Icc 0 s, -M.alpha * bm B 1 u ω - (M.alpha ^ 2 / 2 - ρ) * u ≠ r}.indicator
            (fun s => ENNReal.ofReal (Real.exp (-ρ * s - procR M ρ B r s ω)))) ∂Pr).toReal := by
  intro r h hr hh
  have hD := NH.phi_r_formula' M hM ρ hρ0 Pr B hB r h hr hh
  unfold pd2₁
  rw [hD.derivWithin (uniqueDiffOn_Ici 0 r (mem_Ici.mpr hr))]
  congr 2
  apply lintegral_congr_ae
  filter_upwards [(hB.2.2.1 1).toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
  have hb : bm B 1 0 ω = 0 := by simp only [bm, Real.toNNReal_zero]; exact hω
  have hX0 : NH.Xp M ρ B ω 0 = 0 := by simp only [NH.Xp, hb]; ring
  apply NH.stieltjes_congr
  intro s hs
  have hXeq : ∀ u, -M.alpha * bm B 1 u ω - (M.alpha ^ 2 / 2 - ρ) * u = NH.Xp M ρ B ω u := by
    intro u; simp only [NH.Xp]; ring
  have key := NH.tau_iff (NH.Xp_cont M ρ hB.2.1 ω) hX0 hr hs
  classical
  simp only [Set.indicator_apply, mem_setOf_eq]
  by_cases h1 : NH.runMax (NH.Xp M ρ B ω) s < r
  · have hmem : ∀ u ∈ Icc 0 s, -M.alpha * bm B 1 u ω - (M.alpha ^ 2 / 2 - ρ) * u ≠ r :=
      fun u hu => by rw [hXeq]; exact key.mp h1 u hu
    rw [if_pos h1, if_pos hmem]; rfl
  · have hmem : ¬ ∀ u ∈ Icc 0 s, -M.alpha * bm B 1 u ω - (M.alpha ^ 2 / 2 - ρ) * u ≠ r :=
      fun hm => h1 (key.mpr (fun u hu => by rw [← hXeq]; exact hm u hu))
    rw [if_neg h1, if_neg hmem]
