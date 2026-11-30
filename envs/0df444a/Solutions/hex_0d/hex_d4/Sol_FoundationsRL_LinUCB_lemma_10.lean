-- Prove2me | solution 1 for FoundationsRL.LinUCB.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:29:17.770778+00:00
-- url     : https://prove2.me/submissions/94a79730-61fc-41dd-ade2-253a2eb56226

import Mathlib
import Definitions.hex_b4.hex_f7.Def_FoundationsRL_LinUCB_confidenceSet
import Definitions.hex_2f.hex_3f.Def_FoundationsRL_LinUCB_meanReward
import Theorems.hex_b5.hex_33.Thm_FoundationsRL_TailBounds_lemma_35

open MeasureTheory ProbabilityTheory FoundationsRL.LinUCB

theorem X10L.map_pair_eq_compProd {Ω B E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace B] [MeasurableSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (π : Ω → B) (hπ : Measurable π) (Y : Ω → E)
    (hY : Measurable Y) (κ : Kernel B E) [IsMarkovKernel κ]
    (hlaw : ∀ A, MeasurableSet A → ∀ S, MeasurableSet S →
      P (π ⁻¹' A ∩ Y ⁻¹' S) = ∫⁻ ω in π ⁻¹' A, κ (π ω) S ∂P) :
    P.map (fun ω => (π ω, Y ω)) = (P.map π) ⊗ₘ κ := by
  have hm : Measurable (fun ω => (π ω, Y ω)) := hπ.prodMk hY
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, S, hS, rfl⟩
    rw [Measure.map_apply hm (hA.prod hS), Measure.compProd_apply_prod hA hS,
      setLIntegral_map hA (κ.measurable_coe hS) hπ]
    rw [← hlaw A hA S hS]
    rfl
  · rw [Measure.map_apply hm MeasurableSet.univ, Measure.compProd_apply_univ,
      Measure.map_apply hπ MeasurableSet.univ]
    simp

theorem X10L.integral_pair {Ω B E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace B] [MeasurableSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (π : Ω → B) (hπ : Measurable π) (Y : Ω → E)
    (hY : Measurable Y) (κ : Kernel B E) [IsMarkovKernel κ]
    (hlaw : ∀ A, MeasurableSet A → ∀ S, MeasurableSet S →
      P (π ⁻¹' A ∩ Y ⁻¹' S) = ∫⁻ ω in π ⁻¹' A, κ (π ω) S ∂P)
    (h : B → E → ℝ) (hh : Measurable (Function.uncurry h)) (C : ℝ)
    (hC : ∀ b y, |h b y| ≤ C) :
    ∫ ω, h (π ω) (Y ω) ∂P = ∫ ω, ∫ y, h (π ω) y ∂(κ (π ω)) ∂P := by
  have hm : Measurable (fun ω => (π ω, Y ω)) := hπ.prodMk hY
  have hint : Integrable (Function.uncurry h) ((P.map π) ⊗ₘ κ) := by
    refine Integrable.of_bound hh.aestronglyMeasurable C (Filter.Eventually.of_forall ?_)
    intro z
    rw [Real.norm_eq_abs]
    exact hC z.1 z.2
  have e1 : ∫ ω, h (π ω) (Y ω) ∂P = ∫ z, Function.uncurry h z ∂(P.map (fun ω => (π ω, Y ω))) := by
    rw [integral_map hm.aemeasurable hh.aestronglyMeasurable]
    rfl
  rw [e1, X10L.map_pair_eq_compProd P π hπ Y hY κ hlaw, Measure.integral_compProd hint]
  have hsm : StronglyMeasurable (fun b => ∫ y, h b y ∂(κ b)) :=
    StronglyMeasurable.integral_kernel_prod_right hh.stronglyMeasurable
  exact integral_map hπ.aemeasurable hsm.aestronglyMeasurable

/-- The conditional-law identity: if `κ` is a conditional law of `Y` given `𝓗`, then for every
bounded `h` measurable for `𝓗 ⊗ 𝓔`, `∫ h(ω, Y ω) dP = ∫ ∫ h(ω, y) κ_ω(dy) dP`. -/
theorem X10L.condLaw_integral {Ω E : Type*} [MeasurableSpace E] {𝓗 : MeasurableSpace Ω}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → E}
    {κ : Ω → Measure E} (hκ : IsCondLaw 𝓗 P Y κ) (h𝓗 : 𝓗 ≤ mΩ) (hY : Measurable Y)
    (h : Ω → E → ℝ) (hh : Measurable[𝓗.prod ‹MeasurableSpace E›] (Function.uncurry h))
    (C : ℝ) (hC : ∀ ω y, |h ω y| ≤ C) :
    ∫ ω, h ω (Y ω) ∂P = ∫ ω, ∫ y, h ω y ∂(κ ω) ∂P := by
  have hκm : @Measurable Ω (Measure E) 𝓗 _ κ :=
    @Measure.measurable_of_measurable_coe E Ω _ 𝓗 κ hκ.measurable_apply
  let K : @Kernel Ω E 𝓗 _ := @Kernel.mk Ω E 𝓗 _ κ hκm
  have : @IsMarkovKernel Ω E 𝓗 _ K := @IsMarkovKernel.mk Ω E 𝓗 _ K (fun ω => hκ.isProb ω)
  have hid : @Measurable Ω Ω mΩ 𝓗 id := fun s hs => h𝓗 s hs
  exact @X10L.integral_pair Ω Ω E mΩ 𝓗 _ P _ id hid Y hY K this
    (fun A hA S hS => hκ.setLIntegral S hS A hA) h hh C hC
theorem X10L.int_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ᵐ ω ∂P, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (h.mono fun ω hω => by
    rw [Real.norm_eq_abs]; exact hω)

theorem X10L.setInt_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) {s : Set Ω}
    (hs : MeasurableSet s) (F : Ω → ℝ) :
    ∫ x in s, F x ∂P = ∫ x, s.indicator (fun _ => (1 : ℝ)) x * F x ∂P := by
  rw [← integral_indicator hs]
  congr 1
  funext x
  by_cases hx : x ∈ s <;> simp [hx]

theorem X10L.abs_indicator_le {Ω : Type*} (s : Set Ω) (x : Ω) :
    |s.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
  by_cases hx : x ∈ s <;> simp [hx]

/-- Abstract one-round computation: from the two "tower" identities, the martingale difference
`g - U` has zero conditional mean and conditional second moment at most `4 g`. -/
theorem X10L.round_condExp {Ω : Type*} (G : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (hG : G ≤ mΩ) (g U : Ω → ℝ)
    (hg : StronglyMeasurable[G] g) (hg0 : ∀ ω, 0 ≤ g ω) (hg1 : ∀ ω, g ω ≤ 1)
    (hU : Measurable U) (hUb : ∀ᵐ ω ∂P, |U ω| ≤ 1)
    (hU1 : ∀ φ : Ω → ℝ, StronglyMeasurable[G] φ → (∀ ω, |φ ω| ≤ 1) →
      ∫ ω, φ ω * U ω ∂P = ∫ ω, φ ω * g ω ∂P)
    (hU2 : ∀ s, MeasurableSet[G] s → ∫ ω in s, U ω ^ 2 ∂P ≤ 4 * ∫ ω in s, g ω ∂P) :
    P[fun ω => g ω - U ω | G] =ᵐ[P] 0 ∧
      P[fun ω => (g ω - U ω) ^ 2 | G] ≤ᵐ[P] fun ω => 4 * g ω := by
  have hgm : Measurable g := (hg.mono hG).measurable
  have hgb : ∀ᵐ ω ∂P, |g ω| ≤ 1 := Filter.Eventually.of_forall fun ω => by
    rw [abs_le]; constructor <;> linarith [hg0 ω, hg1 ω]
  have hgi : Integrable g P := X10L.int_bdd hgm 1 hgb
  have hUi : Integrable U P := X10L.int_bdd hU 1 hUb
  have hXi : Integrable (fun ω => g ω - U ω) P := hgi.sub hUi
  have hX2i : Integrable (fun ω => (g ω - U ω) ^ 2) P := by
    refine X10L.int_bdd ((hgm.sub hU).pow_const 2) 4 ?_
    filter_upwards [hUb] with ω hω
    have h1 := hg0 ω; have h2 := hg1 ω
    rw [abs_le] at hω
    rw [abs_le]; constructor <;> nlinarith
  -- indicator facts
  have hind : ∀ s, MeasurableSet[G] s →
      ∫ ω, s.indicator (fun _ => (1 : ℝ)) ω * U ω ∂P =
        ∫ ω, s.indicator (fun _ => (1 : ℝ)) ω * g ω ∂P := fun s hs =>
    hU1 _ ((stronglyMeasurable_const.indicator hs)) (X10L.abs_indicator_le s)
  constructor
  · symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hG hXi (fun s _ _ => integrableOn_zero)
      (fun s hs _ => ?_) aestronglyMeasurable_zero
    rw [X10L.setInt_eq P (hG s hs) (fun x => g x - U x)]
    have e : (fun x => s.indicator (fun _ => (1 : ℝ)) x * (g x - U x)) =
        fun x => s.indicator (fun _ => (1 : ℝ)) x * g x - s.indicator (fun _ => (1 : ℝ)) x * U x := by
      funext x; ring
    have hψ : Measurable (s.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator (hG s hs)
    have hψb : ∀ᵐ ω ∂P, |s.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 :=
      Filter.Eventually.of_forall (X10L.abs_indicator_le s)
    have i1 : Integrable (fun x => s.indicator (fun _ => (1 : ℝ)) x * g x) P :=
      X10L.int_bdd (hψ.mul hgm) 1 (by
        filter_upwards [hψb, hgb] with ω h1 h2
        rw [abs_mul]; nlinarith [abs_nonneg (s.indicator (fun _ => (1 : ℝ)) ω), abs_nonneg (g ω)])
    have i2 : Integrable (fun x => s.indicator (fun _ => (1 : ℝ)) x * U x) P :=
      X10L.int_bdd (hψ.mul hU) 1 (by
        filter_upwards [hψb, hUb] with ω h1 h2
        rw [abs_mul]; nlinarith [abs_nonneg (s.indicator (fun _ => (1 : ℝ)) ω), abs_nonneg (U ω)])
    rw [e, integral_sub i1 i2, hind s hs, sub_self]
    simp
  · -- second moment
    have key : ∀ s, MeasurableSet[G] s →
        ∫ x in s, (P[fun ω => (g ω - U ω) ^ 2 | G]) x ∂P ≤ ∫ x in s, 4 * g x ∂P := by
      intro s hs
      rw [setIntegral_condExp hG hX2i hs]
      have hs' := hG s hs
      set ψ := s.indicator (fun _ => (1 : ℝ)) with hψdef
      have hψ : Measurable ψ := measurable_const.indicator hs'
      have hψb : ∀ ω, |ψ ω| ≤ 1 := X10L.abs_indicator_le s
      have hψ0 : ∀ ω, 0 ≤ ψ ω := fun ω => by
        rw [hψdef]; by_cases hx : ω ∈ s <;> simp [hx]
      -- ∫ ψ g U = ∫ ψ g g
      have hgU : ∫ ω, (ψ ω * g ω) * U ω ∂P = ∫ ω, (ψ ω * g ω) * g ω ∂P := by
        refine hU1 _ ((stronglyMeasurable_const.indicator hs).mul hg) fun ω => ?_
        rw [abs_mul]
        have := hψb ω
        have h2 : |g ω| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hg0 ω, hg1 ω]
        nlinarith [abs_nonneg (ψ ω), abs_nonneg (g ω)]
      have hbound : ∀ᵐ ω ∂P, |U ω| ≤ 1 := hUb
      have ia : Integrable (fun ω => ψ ω * g ω ^ 2) P :=
        X10L.int_bdd (hψ.mul (hgm.pow_const 2)) 1 (Filter.Eventually.of_forall fun ω => by
          have := hψb ω; have := hg0 ω; have := hg1 ω
          rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ g ω ^ 2)]
          nlinarith [abs_nonneg (ψ ω)])
      have ib : Integrable (fun ω => (ψ ω * g ω) * U ω) P :=
        X10L.int_bdd ((hψ.mul hgm).mul hU) 1 (by
          filter_upwards [hUb] with ω hω
          have := hψb ω; have := hg0 ω; have := hg1 ω
          rw [abs_mul, abs_mul, abs_of_nonneg (hg0 ω)]
          have : |ψ ω| * g ω ≤ 1 := by nlinarith [abs_nonneg (ψ ω)]
          nlinarith [abs_nonneg (ψ ω), abs_nonneg (U ω), mul_nonneg (abs_nonneg (ψ ω)) (hg0 ω)])
      have ic : Integrable (fun ω => ψ ω * U ω ^ 2) P :=
        X10L.int_bdd (hψ.mul (hU.pow_const 2)) 1 (by
          filter_upwards [hUb] with ω hω
          have := hψb ω
          rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ U ω ^ 2)]
          have : U ω ^ 2 ≤ 1 := by
            have := abs_le.1 hω; nlinarith
          nlinarith [abs_nonneg (ψ ω), sq_nonneg (U ω)])
      have expand : ∫ ω in s, (g ω - U ω) ^ 2 ∂P =
          ∫ ω, ψ ω * g ω ^ 2 ∂P - 2 * ∫ ω, (ψ ω * g ω) * U ω ∂P + ∫ ω, ψ ω * U ω ^ 2 ∂P := by
        rw [X10L.setInt_eq P hs']
        have h0 : ∫ x, s.indicator (fun _ => (1 : ℝ)) x * (g x - U x) ^ 2 ∂P =
            ∫ x, ((ψ x * g x ^ 2 - 2 * ((ψ x * g x) * U x)) + ψ x * U x ^ 2) ∂P := by
          congr 1; funext x; rw [hψdef]; ring
        have i4 : Integrable (fun x => 2 * ((ψ x * g x) * U x)) P := ib.const_mul 2
        have i3 : Integrable (fun x => ψ x * g x ^ 2 - 2 * ((ψ x * g x) * U x)) P := ia.sub i4
        rw [h0, integral_add i3 ic, integral_sub ia i4, integral_const_mul]
      have e2 : ∫ ω, (ψ ω * g ω) * g ω ∂P = ∫ ω, ψ ω * g ω ^ 2 ∂P := by
        congr 1; funext ω; ring
      have hU2' := hU2 s hs
      rw [X10L.setInt_eq P hs', X10L.setInt_eq P hs'] at hU2'
      have hnn : 0 ≤ ∫ ω, ψ ω * g ω ^ 2 ∂P :=
        integral_nonneg fun ω => mul_nonneg (hψ0 ω) (sq_nonneg _)
      rw [expand, hgU, e2, X10L.setInt_eq P hs']
      have e3 : ∫ x, ψ x * (4 * g x) ∂P = 4 * ∫ x, ψ x * g x ∂P := by
        rw [← integral_const_mul]; congr 1; funext x; ring
      rw [e3]
      linarith
    have hi1 : Integrable (P[fun ω => (g ω - U ω) ^ 2 | G]) (P.trim hG) :=
      Integrable.trim hG integrable_condExp stronglyMeasurable_condExp
    have hi2 : Integrable (fun ω => 4 * g ω) (P.trim hG) :=
      Integrable.trim hG (hgi.const_mul 4) (hg.const_mul 4)
    have hle := ae_le_of_forall_setIntegral_le hi1 hi2 (fun s hs _ => by
      rw [← setIntegral_trim hG stronglyMeasurable_condExp hs,
        ← setIntegral_trim hG (hg.const_mul 4) hs]
      exact key s hs)
    exact ae_of_ae_trim hG hle

theorem X10L.meas_comp {Ω V E : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace E]
    (v : Ω → V) (hv : Measurable v) (G : V × E → ℝ) (hG : Measurable G) :
    Measurable (fun z : Ω × E => G (v z.1, z.2)) :=
  hG.comp ((hv.comp measurable_fst).prodMk measurable_snd)

theorem X10L.meas_triple {Ω X Act : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Act] (φ : Ω → ℝ) (x : Ω → X) (a : Ω → Act) (hφ : Measurable φ)
    (hx : Measurable x) (ha : Measurable a) : Measurable fun ω => (φ ω, (x ω, a ω)) :=
  hφ.prodMk (hx.prodMk ha)

theorem X10L.meas_pair {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (φ : Ω → ℝ) (x : Ω → X) (hφ : Measurable φ) (hx : Measurable x) :
    Measurable fun ω => (φ ω, x ω) :=
  hφ.prodMk hx

theorem X10L.sm_integral {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (κ : Ω → Measure E) (hκ : ∀ B, MeasurableSet B → Measurable fun ω => κ ω B)
    (hprob : ∀ ω, IsProbabilityMeasure (κ ω)) (h : Ω → E → ℝ)
    (hh : Measurable (Function.uncurry h)) :
    StronglyMeasurable (fun ω => ∫ y, h ω y ∂(κ ω)) := by
  let K : Kernel Ω E := ⟨κ, Measure.measurable_of_measurable_coe κ hκ⟩
  have : IsMarkovKernel K := ⟨hprob⟩
  exact StronglyMeasurable.integral_kernel_prod_right (κ := K) hh.stronglyMeasurable

/-- clamp to `[0,1]` -/
noncomputable def X10L.clamp (y : ℝ) : ℝ := max 0 (min 1 y)

theorem X10L.clamp_of_mem {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : X10L.clamp y = y := by
  unfold X10L.clamp; rw [min_eq_right hy.2, max_eq_right hy.1]

theorem X10L.clamp_mem (y : ℝ) : X10L.clamp y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold X10L.clamp
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem X10L.measurable_clamp : Measurable X10L.clamp := by
  unfold X10L.clamp; fun_prop

theorem X10L.sqdiff_bound {A B r : ℝ} (hA : A ∈ Set.Icc (0 : ℝ) 1) (hB : B ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : |(A - r) ^ 2 - (B - r) ^ 2| ≤ 1 := by
  obtain ⟨hA0, hA1⟩ := hA; obtain ⟨hB0, hB1⟩ := hB; obtain ⟨hr0, hr1⟩ := hr
  rw [abs_le]; constructor <;> nlinarith

theorem X10L.sqdiff_sq_le {A B r : ℝ} (hA : A ∈ Set.Icc (0 : ℝ) 1) (hB : B ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : ((A - r) ^ 2 - (B - r) ^ 2) ^ 2 ≤ 4 * (A - B) ^ 2 := by
  obtain ⟨hA0, hA1⟩ := hA; obtain ⟨hB0, hB1⟩ := hB; obtain ⟨hr0, hr1⟩ := hr
  have e : ((A - r) ^ 2 - (B - r) ^ 2) ^ 2 = (A - B) ^ 2 * (A + B - 2 * r) ^ 2 := by ring
  rw [e]
  have : (A + B - 2 * r) ^ 2 ≤ 4 := by nlinarith
  nlinarith [sq_nonneg (A - B)]

theorem X10L.inner_reward (κ : Measure ℝ) [IsProbabilityMeasure κ]
    (hκ : κ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (φ A B : ℝ) :
    ∫ y, φ * ((A - X10L.clamp y) ^ 2 - (B - X10L.clamp y) ^ 2) ∂κ =
      φ * ((A - B) * (A + B - 2 * ∫ y, y ∂κ)) := by
  have hae : ∀ᵐ y ∂κ, y ∈ Set.Icc (0 : ℝ) 1 := by
    have e : {y : ℝ | ¬ y ∈ Set.Icc (0 : ℝ) 1} = (Set.Icc 0 1)ᶜ := rfl
    rw [ae_iff, e]; exact hκ
  have hint : Integrable (fun y : ℝ => y) κ :=
    Integrable.of_bound measurable_id.aestronglyMeasurable 1 (hae.mono fun y hy => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hy.1, hy.2])
  have e : ∀ᵐ y ∂κ, φ * ((A - X10L.clamp y) ^ 2 - (B - X10L.clamp y) ^ 2) =
      φ * ((A - B) * (A + B)) - (2 * φ * (A - B)) * y := by
    filter_upwards [hae] with y hy
    rw [X10L.clamp_of_mem hy]; ring
  rw [integral_congr_ae e, integral_sub (integrable_const _) (hint.const_mul _),
    integral_const, integral_const_mul]
  simp; ring

/-- The square gap `D` on the expected scale. -/
noncomputable def X10L.gfun {Ω X Act : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    [MeasurableSpace Act] {P : Measure Ω} {Mstar : Kernel (X × Act) ℝ}
    (R : ContextualBanditRun P Mstar) (f fs : X → Act → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  ∫ b, (f (R.x i ω) b - fs (R.x i ω) b) ^ 2 ∂(R.p i ω)

/-- The excess square loss `U`. -/
def X10L.Ufun {Ω X Act : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    [MeasurableSpace Act] {P : Measure Ω} {Mstar : Kernel (X × Act) ℝ}
    (R : ContextualBanditRun P Mstar) (f fs : X → Act → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  (f (R.x i ω) (R.act i ω) - R.r i ω) ^ 2 - (fs (R.x i ω) (R.act i ω) - R.r i ω) ^ 2

section RoundFacts
set_option linter.unusedSectionVars false

variable {Ω X Act : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    [MeasurableSpace Act] {P : Measure Ω} [IsProbabilityMeasure P]
    {Mstar : Kernel (X × Act) ℝ} [IsMarkovKernel Mstar]

theorem X10L.r_mem (hreward : ∀ z, Mstar z (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (R : ContextualBanditRun P Mstar) (i : ℕ) :
    ∀ᵐ ω ∂P, R.r i ω ∈ Set.Icc (0 : ℝ) 1 := by
  have h := (R.reward_law i).setLIntegral ((Set.Icc (0 : ℝ) 1)ᶜ) measurableSet_Icc.compl
    Set.univ MeasurableSet.univ
  rw [Set.univ_inter] at h
  simp only [hreward, lintegral_zero] at h
  rw [ae_iff]
  exact h

theorem X10L.act_meas (R : ContextualBanditRun P Mstar) (i : ℕ) : Measurable (R.act i) :=
  (R.measurable_act i).mono (R.𝓖.le _) le_rfl

theorem X10L.x_meas (R : ContextualBanditRun P Mstar) (i : ℕ) : Measurable (R.x i) :=
  (R.measurable_x i).mono (R.𝓖.le _) le_rfl

theorem X10L.r_meas (R : ContextualBanditRun P Mstar) (i : ℕ) : Measurable (R.r i) :=
  (R.measurable_r i).mono (R.𝓖.le _) le_rfl

theorem X10L.g_sm (R : ContextualBanditRun P Mstar) (f fs : X → Act → ℝ)
    (hf : Measurable fun z : X × Act => f z.1 z.2) (hfs : Measurable fun z : X × Act => fs z.1 z.2)
    (i : ℕ) : StronglyMeasurable[R.𝓖 i] (X10L.gfun R f fs i) := by
  have hq : Measurable fun z : X × Act => (f z.1 z.2 - fs z.1 z.2) ^ 2 := (hf.sub hfs).pow_const 2
  have hh := @X10L.meas_comp Ω X Act (R.𝓖 i) _ _ (R.x i) (R.measurable_x i)
    (fun z : X × Act => (f z.1 z.2 - fs z.1 z.2) ^ 2) hq
  exact @X10L.sm_integral Ω Act (R.𝓖 i) _ (R.p i) (R.act_law i).measurable_apply
    (R.act_law i).isProb (fun ω b => (f (R.x i ω) b - fs (R.x i ω) b) ^ 2) hh

theorem X10L.g_bounds (R : ContextualBanditRun P Mstar) (f fs : X → Act → ℝ)
    (hf : Measurable fun z : X × Act => f z.1 z.2) (hfs : Measurable fun z : X × Act => fs z.1 z.2)
    (hfr : ∀ x a, f x a ∈ Set.Icc (0 : ℝ) 1) (hfsr : ∀ x a, fs x a ∈ Set.Icc (0 : ℝ) 1)
    (i : ℕ) (ω : Ω) : 0 ≤ X10L.gfun R f fs i ω ∧ X10L.gfun R f fs i ω ≤ 1 := by
  have := (R.act_law i).isProb ω
  unfold X10L.gfun
  refine ⟨integral_nonneg fun b => sq_nonneg _, ?_⟩
  have hm : Measurable fun b => (f (R.x i ω) b - fs (R.x i ω) b) ^ 2 :=
    ((hf.sub hfs).pow_const 2).comp (measurable_const.prodMk measurable_id)
  have hle : ∀ b, (f (R.x i ω) b - fs (R.x i ω) b) ^ 2 ≤ 1 := fun b => by
    have h1 := hfr (R.x i ω) b; have h2 := hfsr (R.x i ω) b
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  calc ∫ b, (f (R.x i ω) b - fs (R.x i ω) b) ^ 2 ∂(R.p i ω) ≤ ∫ b, (1 : ℝ) ∂(R.p i ω) :=
        integral_mono (Integrable.of_bound hm.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun b => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle b))
          (integrable_const _) hle
    _ = 1 := by simp

theorem X10L.U_meas (R : ContextualBanditRun P Mstar) (f fs : X → Act → ℝ)
    (hf : Measurable fun z : X × Act => f z.1 z.2) (hfs : Measurable fun z : X × Act => fs z.1 z.2)
    (i : ℕ) : Measurable (X10L.Ufun R f fs i) := by
  unfold X10L.Ufun
  have hxa : Measurable fun ω => (R.x i ω, R.act i ω) :=
    (X10L.x_meas R i).prodMk (X10L.act_meas R i)
  have h1 : Measurable fun ω => f (R.x i ω) (R.act i ω) := hf.comp hxa
  have h2 : Measurable fun ω => fs (R.x i ω) (R.act i ω) := hfs.comp hxa
  have h3 := X10L.r_meas R i
  fun_prop

/-- Step (act law): `∫ φ D = ∫ φ g` for bounded `𝓖 i`-measurable `φ`. -/
theorem X10L.act_step (R : ContextualBanditRun P Mstar) (f fs : X → Act → ℝ)
    (hf : Measurable fun z : X × Act => f z.1 z.2) (hfs : Measurable fun z : X × Act => fs z.1 z.2)
    (hfr : ∀ x a, f x a ∈ Set.Icc (0 : ℝ) 1) (hfsr : ∀ x a, fs x a ∈ Set.Icc (0 : ℝ) 1)
    (i : ℕ) (φ : Ω → ℝ) (hφ : Measurable[R.𝓖 i] φ) (hφb : ∀ ω, |φ ω| ≤ 1) :
    ∫ ω, φ ω * (f (R.x i ω) (R.act i ω) - fs (R.x i ω) (R.act i ω)) ^ 2 ∂P =
      ∫ ω, φ ω * X10L.gfun R f fs i ω ∂P := by
  have hq : Measurable fun z : X × Act => (f z.1 z.2 - fs z.1 z.2) ^ 2 := (hf.sub hfs).pow_const 2
  have hv := @X10L.meas_pair Ω X (R.𝓖 i) _ φ (R.x i) hφ (R.measurable_x i)
  have hh := @X10L.meas_comp Ω (ℝ × X) Act (R.𝓖 i) _ _ (fun ω => (φ ω, R.x i ω)) hv
    (fun z : (ℝ × X) × Act => z.1.1 * (f z.1.2 z.2 - fs z.1.2 z.2) ^ 2)
    (measurable_fst.fst.mul (hq.comp (measurable_fst.snd.prodMk measurable_snd)))
  have key := X10L.condLaw_integral (R.act_law i) (R.𝓖.le i) (X10L.act_meas R i)
    (fun ω b => φ ω * (f (R.x i ω) b - fs (R.x i ω) b) ^ 2) hh 1 (fun ω b => by
      have h1 := hfr (R.x i ω) b; have h2 := hfsr (R.x i ω) b
      have : (f (R.x i ω) b - fs (R.x i ω) b) ^ 2 ≤ 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
      rw [abs_mul, abs_of_nonneg (sq_nonneg (f (R.x i ω) b - fs (R.x i ω) b))]
      nlinarith [hφb ω, abs_nonneg (φ ω), sq_nonneg (f (R.x i ω) b - fs (R.x i ω) b)])
  rw [key]
  congr 1; funext ω
  unfold X10L.gfun
  rw [integral_const_mul]

/-- Step (reward law): `∫ φ U = ∫ φ D` for bounded `𝓖 i`-measurable `φ`. -/
theorem X10L.reward_step (hreward : ∀ z, Mstar z (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (R : ContextualBanditRun P Mstar) (f : X → Act → ℝ)
    (hf : Measurable fun z : X × Act => f z.1 z.2)
    (hfs : Measurable fun z : X × Act => meanReward Mstar z.1 z.2)
    (hfr : ∀ x a, f x a ∈ Set.Icc (0 : ℝ) 1)
    (hfsr : ∀ x a, meanReward Mstar x a ∈ Set.Icc (0 : ℝ) 1)
    (i : ℕ) (φ : Ω → ℝ) (hφ : Measurable[R.𝓖 i] φ) (hφb : ∀ ω, |φ ω| ≤ 1) :
    ∫ ω, φ ω * X10L.Ufun R f (meanReward Mstar) i ω ∂P =
      ∫ ω, φ ω * (f (R.x i ω) (R.act i ω) - meanReward Mstar (R.x i ω) (R.act i ω)) ^ 2 ∂P := by
  set fs := meanReward Mstar with hfsdef
  set H : MeasurableSpace Ω := R.𝓖 i ⊔ MeasurableSpace.comap (R.act i) inferInstance with hH
  have hHle : H ≤ mΩ := sup_le (R.𝓖.le i) (X10L.act_meas R i).comap_le
  have hφH : Measurable[H] φ := hφ.mono le_sup_left le_rfl
  have hxH : Measurable[H] (R.x i) := (R.measurable_x i).mono le_sup_left le_rfl
  have haH : Measurable[H] (R.act i) := (comap_measurable (R.act i)).mono le_sup_right le_rfl
  have hv := @X10L.meas_triple Ω X Act H _ _ φ (R.x i) (R.act i) hφH hxH haH
  have hG : Measurable fun z : (ℝ × (X × Act)) × ℝ =>
      z.1.1 * ((f z.1.2.1 z.1.2.2 - X10L.clamp z.2) ^ 2 - (fs z.1.2.1 z.1.2.2 - X10L.clamp z.2) ^ 2) := by
    have a1 : Measurable fun z : (ℝ × (X × Act)) × ℝ => f z.1.2.1 z.1.2.2 :=
      hf.comp (measurable_fst.snd.fst.prodMk measurable_fst.snd.snd)
    have a2 : Measurable fun z : (ℝ × (X × Act)) × ℝ => fs z.1.2.1 z.1.2.2 :=
      hfs.comp (measurable_fst.snd.fst.prodMk measurable_fst.snd.snd)
    have a3 : Measurable fun z : (ℝ × (X × Act)) × ℝ => X10L.clamp z.2 :=
      X10L.measurable_clamp.comp measurable_snd
    have a4 : Measurable fun z : (ℝ × (X × Act)) × ℝ => z.1.1 := measurable_fst.fst
    fun_prop
  have hh := @X10L.meas_comp Ω (ℝ × (X × Act)) ℝ H _ _ _ hv _ hG
  have key := X10L.condLaw_integral (R.reward_law i) hHle (X10L.r_meas R i)
    (fun ω y => φ ω * ((f (R.x i ω) (R.act i ω) - X10L.clamp y) ^ 2 -
      (fs (R.x i ω) (R.act i ω) - X10L.clamp y) ^ 2)) hh 1 (fun ω y => by
      rw [abs_mul]
      have := X10L.sqdiff_bound (hfr (R.x i ω) (R.act i ω)) (hfsr (R.x i ω) (R.act i ω))
        (X10L.clamp_mem y)
      nlinarith [hφb ω, abs_nonneg (φ ω), abs_nonneg ((f (R.x i ω) (R.act i ω) - X10L.clamp y) ^ 2 -
        (fs (R.x i ω) (R.act i ω) - X10L.clamp y) ^ 2)])
  have hae : (fun ω => φ ω * X10L.Ufun R f fs i ω) =ᵐ[P] fun ω => φ ω *
      ((f (R.x i ω) (R.act i ω) - X10L.clamp (R.r i ω)) ^ 2 -
        (fs (R.x i ω) (R.act i ω) - X10L.clamp (R.r i ω)) ^ 2) := by
    filter_upwards [X10L.r_mem hreward R i] with ω hω
    rw [X10L.clamp_of_mem hω]; rfl
  rw [integral_congr_ae hae, key]
  congr 1; funext ω
  rw [X10L.inner_reward _ (hreward _)]
  have hm : ∫ y, y ∂(Mstar (R.x i ω, R.act i ω)) = fs (R.x i ω) (R.act i ω) := rfl
  rw [hm]; ring

end RoundFacts

theorem X10L.U_meas_clean {Ω X Act : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Act] (x : Ω → X) (a : Ω → Act) (r : Ω → ℝ) (hx : Measurable x)
    (ha : Measurable a) (hr : Measurable r) (f fs : X → Act → ℝ)
    (hf : Measurable fun z : X × Act => f z.1 z.2) (hfs : Measurable fun z : X × Act => fs z.1 z.2) :
    Measurable fun ω => (f (x ω) (a ω) - r ω) ^ 2 - (fs (x ω) (a ω) - r ω) ^ 2 := by
  have h1 : Measurable fun ω => f (x ω) (a ω) := hf.comp (hx.prodMk ha)
  have h2 : Measurable fun ω => fs (x ω) (a ω) := hfs.comp (hx.prodMk ha)
  fun_prop

theorem X10L.sum_Icc_one (τ : ℕ) (F : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc 1 τ, F t = ∑ i ∈ Finset.range τ, F (i + 1) := by
  induction τ with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

section RoundFacts2
set_option linter.unusedSectionVars false

variable {Ω X Act : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    [MeasurableSpace Act] {P : Measure Ω} [IsProbabilityMeasure P]
    {Mstar : Kernel (X × Act) ℝ} [IsMarkovKernel Mstar]

theorem X10L.round_facts (hreward : ∀ z, Mstar z (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (R : ContextualBanditRun P Mstar) (f : X → Act → ℝ)
    (hf : Measurable fun z : X × Act => f z.1 z.2)
    (hfs : Measurable fun z : X × Act => meanReward Mstar z.1 z.2)
    (hfr : ∀ x a, f x a ∈ Set.Icc (0 : ℝ) 1)
    (hfsr : ∀ x a, meanReward Mstar x a ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    P[fun ω => X10L.gfun R f (meanReward Mstar) i ω - X10L.Ufun R f (meanReward Mstar) i ω |
        R.𝓖 i] =ᵐ[P] 0 ∧
      P[fun ω => (X10L.gfun R f (meanReward Mstar) i ω -
          X10L.Ufun R f (meanReward Mstar) i ω) ^ 2 | R.𝓖 i] ≤ᵐ[P]
        fun ω => 4 * X10L.gfun R f (meanReward Mstar) i ω := by
  set fs := meanReward Mstar with hfsdef
  have hgb := X10L.g_bounds R f fs hf hfs hfr hfsr i
  have hUm := X10L.U_meas R f fs hf hfs i
  have hD : Measurable fun ω => (f (R.x i ω) (R.act i ω) - fs (R.x i ω) (R.act i ω)) ^ 2 := by
    have hxa : Measurable fun ω => (R.x i ω, R.act i ω) :=
      (X10L.x_meas R i).prodMk (X10L.act_meas R i)
    exact ((hf.comp hxa).sub (hfs.comp hxa)).pow_const 2
  refine X10L.round_condExp (R.𝓖 i) P (R.𝓖.le i) _ _ (X10L.g_sm R f fs hf hfs i)
    (fun ω => (hgb ω).1) (fun ω => (hgb ω).2) hUm ?_ ?_ ?_
  · filter_upwards [X10L.r_mem hreward R i] with ω hω
    exact X10L.sqdiff_bound (hfr _ _) (hfsr _ _) hω
  · intro φ hφ hφb
    rw [X10L.reward_step hreward R f hf hfs hfr hfsr i φ hφ.measurable hφb]
    exact X10L.act_step R f fs hf hfs hfr hfsr i φ hφ.measurable hφb
  · intro s hs
    have hs' : MeasurableSet s := R.𝓖.le i s hs
    set ψ := s.indicator (fun _ => (1 : ℝ)) with hψdef
    have hψ : Measurable ψ := measurable_const.indicator hs'
    have hψ0 : ∀ ω, 0 ≤ ψ ω := fun ω => by rw [hψdef]; by_cases hx : ω ∈ s <;> simp [hx]
    have hψ1 : ∀ ω, ψ ω ≤ 1 := fun ω => by rw [hψdef]; by_cases hx : ω ∈ s <;> simp [hx]
    rw [X10L.setInt_eq P hs', X10L.setInt_eq P hs']
    have step := X10L.act_step R f fs hf hfs hfr hfsr i ψ
      (measurable_const.indicator hs) (X10L.abs_indicator_le s)
    rw [← step, ← integral_const_mul]
    have hDb : ∀ ω, (f (R.x i ω) (R.act i ω) - fs (R.x i ω) (R.act i ω)) ^ 2 ≤ 1 := fun ω => by
      have h1 := hfr (R.x i ω) (R.act i ω); have h2 := hfsr (R.x i ω) (R.act i ω)
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    refine integral_mono_ae ?_ ?_ ?_
    · refine X10L.int_bdd (hψ.mul (hUm.pow_const 2)) 1 ?_
      filter_upwards [X10L.r_mem hreward R i] with ω hω
      have hb := X10L.sqdiff_bound (hfr (R.x i ω) (R.act i ω)) (hfsr (R.x i ω) (R.act i ω)) hω
      have hU2 : X10L.Ufun R f fs i ω ^ 2 ≤ 1 := by
        have := abs_le.1 hb; unfold X10L.Ufun; nlinarith
      rw [abs_of_nonneg (mul_nonneg (hψ0 ω) (sq_nonneg _))]
      nlinarith [hψ0 ω, hψ1 ω, sq_nonneg (X10L.Ufun R f fs i ω)]
    · refine X10L.int_bdd (measurable_const.mul (hψ.mul hD)) 4
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [abs_of_nonneg (by have := hψ0 ω; positivity)]
      nlinarith [hψ0 ω, hψ1 ω, hDb ω, sq_nonneg (f (R.x i ω) (R.act i ω) - fs (R.x i ω) (R.act i ω))]
    · filter_upwards [X10L.r_mem hreward R i] with ω hω
      have := X10L.sqdiff_sq_le (hfr (R.x i ω) (R.act i ω)) (hfsr (R.x i ω) (R.act i ω)) hω
      have e : X10L.Ufun R f fs i ω = (f (R.x i ω) (R.act i ω) - R.r i ω) ^ 2 -
          (fs (R.x i ω) (R.act i ω) - R.r i ω) ^ 2 := rfl
      rw [e]
      nlinarith [hψ0 ω]

/-- Freedman's inequality (Lemma 35) applied to one function `f`, Eq. (3.16). -/
theorem X10L.freedman_f (hreward : ∀ z, Mstar z (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (R : ContextualBanditRun P Mstar) (f : X → Act → ℝ)
    (hf : Measurable fun z : X × Act => f z.1 z.2)
    (hfs : Measurable fun z : X × Act => meanReward Mstar z.1 z.2)
    (hfr : ∀ x a, f x a ∈ Set.Icc (0 : ℝ) 1)
    (hfsr : ∀ x a, meanReward Mstar x a ∈ Set.Icc (0 : ℝ) 1) (T : ℕ) (δ' : ℝ) (hδ' : 0 < δ') :
    P {ω | ∃ τ ≤ T, ∑ i ∈ Finset.range τ, X10L.Ufun R f (meanReward Mstar) i ω +
        8 * Real.log (1 / δ') <
          (1 / 2) * ∑ i ∈ Finset.range τ, X10L.gfun R f (meanReward Mstar) i ω} ≤
      ENNReal.ofReal δ' := by
  set fs := meanReward Mstar with hfsdef
  set Xf : ℕ → Ω → ℝ := fun t ω => X10L.gfun R f fs (t - 1) ω - X10L.Ufun R f fs (t - 1) ω
    with hXf
  have hX : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[R.𝓖 t] (Xf t) := by
    intro t ht
    obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by simp at ht; omega⟩
    have h1 : StronglyMeasurable[R.𝓖 (i + 1)] (X10L.gfun R f fs i) :=
      (X10L.g_sm R f fs hf hfs i).mono (R.𝓖.mono (Nat.le_succ i))
    have h2 : Measurable[R.𝓖 (i + 1)] (X10L.Ufun R f fs i) :=
      @X10L.U_meas_clean Ω X Act (R.𝓖 (i + 1)) _ _ (R.x i) (R.act i) (R.r i)
        ((R.measurable_x i).mono (R.𝓖.mono (Nat.le_succ i)) le_rfl)
        (R.measurable_act i) (R.measurable_r i) f fs hf hfs
    have e : Xf (i + 1) = fun ω => X10L.gfun R f fs i ω - X10L.Ufun R f fs i ω := by
      simp only [hXf, Nat.add_sub_cancel]
    rw [e]
    exact h1.sub h2.stronglyMeasurable
  have hmds : ∀ t ∈ Finset.Icc 1 T, P[Xf t | R.𝓖 (t - 1)] =ᵐ[P] 0 := by
    intro t ht
    obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by simp at ht; omega⟩
    have e : Xf (i + 1) = fun ω => X10L.gfun R f fs i ω - X10L.Ufun R f fs i ω := by
      simp only [hXf, Nat.add_sub_cancel]
    rw [e, Nat.add_sub_cancel]
    exact (X10L.round_facts hreward R f hf hfs hfr hfsr i).1
  have hbdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂P, |Xf t ω| ≤ 2 := by
    intro t _
    filter_upwards [X10L.r_mem hreward R (t - 1)] with ω hω
    have hb := X10L.sqdiff_bound (hfr (R.x (t - 1) ω) (R.act (t - 1) ω))
      (hfsr (R.x (t - 1) ω) (R.act (t - 1) ω)) hω
    have hg := X10L.g_bounds R f fs hf hfs hfr hfsr (t - 1) ω
    have e : Xf t ω = X10L.gfun R f fs (t - 1) ω - X10L.Ufun R f fs (t - 1) ω := rfl
    rw [e]
    have := abs_le.1 hb
    unfold X10L.Ufun
    rw [abs_le]; constructor <;> linarith [hg.1, hg.2]
  have hF := FoundationsRL.TailBounds.lemma_35 P R.𝓖 T Xf hX hmds 2 hbdd (1 / 8) (by norm_num)
    (by norm_num) δ' hδ'
  set S := {ω | ∀ T' ≤ T,
        ∑ t ∈ Finset.Icc 1 T', Xf t ω ≤
          1 / 8 * ∑ t ∈ Finset.Icc 1 T', (P[fun ω' => Xf t ω' ^ 2 | R.𝓖 (t - 1)]) ω
            + Real.log δ'⁻¹ / (1 / 8)} with hS
  have hXm : ∀ t, 1 ≤ t → Measurable (Xf t) := by
    intro t ht
    obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by omega⟩
    have e : Xf (i + 1) = fun ω => X10L.gfun R f fs i ω - X10L.Ufun R f fs i ω := by
      simp only [hXf, Nat.add_sub_cancel]
    rw [e]
    exact ((X10L.g_sm R f fs hf hfs i).mono (R.𝓖.le i)).measurable.sub
      (X10L.U_meas R f fs hf hfs i)
  have hSm : MeasurableSet S := by
    rw [hS, Set.ofPred_forall]
    refine MeasurableSet.iInter fun T' => ?_
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun _ => ?_
    refine measurableSet_le ?_ ?_
    · refine Finset.measurable_sum _ fun t ht => hXm t (by simp at ht; omega)
    · refine Measurable.add (Measurable.const_mul (Finset.measurable_sum _ fun t _ =>
        (stronglyMeasurable_condExp.mono (R.𝓖.le _)).measurable) _) measurable_const
  have hSc : P Sᶜ ≤ ENNReal.ofReal δ' := by
    rw [← ofReal_measureReal, probReal_compl_eq_one_sub hSm]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hae : ∀ᵐ ω ∂P, ∀ t ∈ Finset.Icc 1 T,
      (P[fun ω' => Xf t ω' ^ 2 | R.𝓖 (t - 1)]) ω ≤ 4 * X10L.gfun R f fs (t - 1) ω := by
    rw [Filter.eventually_all_finset]
    intro t ht
    obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by simp at ht; omega⟩
    have e : (fun ω' => Xf (i + 1) ω' ^ 2) =
        fun ω => (X10L.gfun R f fs i ω - X10L.Ufun R f fs i ω) ^ 2 := by
      simp only [hXf, Nat.add_sub_cancel]
    rw [e, Nat.add_sub_cancel]
    exact (X10L.round_facts hreward R f hf hfs hfr hfsr i).2
  set N := {ω | ¬ ∀ t ∈ Finset.Icc 1 T,
      (P[fun ω' => Xf t ω' ^ 2 | R.𝓖 (t - 1)]) ω ≤ 4 * X10L.gfun R f fs (t - 1) ω} with hN
  have hN0 : P N = 0 := by
    rw [ae_iff] at hae; exact hae
  refine le_trans (measure_mono (t := Sᶜ ∪ N) ?_) ((measure_union_le _ _).trans ?_)
  · intro ω hω
    by_contra hno
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hno
    obtain ⟨hωS, hωN⟩ := hno
    rw [hN] at hωN
    simp only [Set.mem_ofPred_eq, not_not] at hωN
    obtain ⟨τ, hτ, hlt⟩ := hω
    have h1 := hωS τ hτ
    rw [X10L.sum_Icc_one, X10L.sum_Icc_one] at h1
    have h2 : ∑ i ∈ Finset.range τ, (P[fun ω' => Xf (i + 1) ω' ^ 2 | R.𝓖 (i + 1 - 1)]) ω ≤
        ∑ i ∈ Finset.range τ, 4 * X10L.gfun R f fs i ω := by
      refine Finset.sum_le_sum fun i hi => ?_
      have := hωN (i + 1) (by simp at hi ⊢; omega)
      simpa using this
    have h3 : ∑ i ∈ Finset.range τ, Xf (i + 1) ω =
        ∑ i ∈ Finset.range τ, X10L.gfun R f fs i ω - ∑ i ∈ Finset.range τ, X10L.Ufun R f fs i ω := by
      rw [← Finset.sum_sub_distrib]
      rfl
    rw [h3] at h1
    rw [← Finset.mul_sum] at h2
    have hl : Real.log δ'⁻¹ / (1 / 8) = 8 * Real.log (1 / δ') := by
      rw [one_div]; ring_nf
    rw [hl] at h1
    linarith
  · rw [hN0, add_zero]; exact hSc

end RoundFacts2

theorem solution {Ω X Act : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    [MeasurableSpace Act] (P : Measure Ω) [IsProbabilityMeasure P]
    (Mstar : Kernel (X × Act) ℝ) [IsMarkovKernel Mstar]
    (hreward : ∀ z, Mstar z (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (F : Set (X → Act → ℝ)) (hF : F.Finite)
    (hmeas : ∀ f ∈ F, Measurable fun z : X × Act => f z.1 z.2)
    (hrange : ∀ f ∈ F, ∀ x a, f x a ∈ Set.Icc (0 : ℝ) 1)
    (hstar : meanReward Mstar ∈ F)
    (R : ContextualBanditRun P Mstar) (T : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (β : ℝ) (hβ : β = 8 * Real.log (F.ncard / δ)) :
    P {ω | (∃ t < T, meanReward Mstar ∉ confidenceSet F R β t ω) ∨
        ∃ τ < T, ∃ f ∈ confidenceSet F R β τ ω,
          4 * β < ∑ t ∈ Finset.range τ,
            ∫ a, (f (R.x t ω) a - meanReward Mstar (R.x t ω) a) ^ 2 ∂(R.p t ω)} ≤
      ENNReal.ofReal δ := by
  classical
  set fs := meanReward Mstar with hfsdef
  have hfs := hmeas _ hstar
  have hfsr := hrange _ hstar
  have hnpos : 0 < F.ncard := (Set.ncard_pos hF).2 ⟨_, hstar⟩
  have hn : (1 : ℝ) ≤ F.ncard := by exact_mod_cast hnpos
  set δ' := δ / F.ncard with hδ'def
  have hδ' : 0 < δ' := div_pos hδ0 (by linarith)
  have hlog : 8 * Real.log (1 / δ') = β := by
    rw [hβ, hδ'def, one_div_div]
  set B : (X → Act → ℝ) → Set Ω := fun f => {ω | ∃ τ ≤ T,
      ∑ i ∈ Finset.range τ, X10L.Ufun R f fs i ω + 8 * Real.log (1 / δ') <
        (1 / 2) * ∑ i ∈ Finset.range τ, X10L.gfun R f fs i ω} with hB
  have hBf : ∀ f ∈ F, P (B f) ≤ ENNReal.ofReal δ' := fun f hf =>
    X10L.freedman_f hreward R f (hmeas f hf) hfs (hrange f hf) hfsr T δ' hδ'
  have hUsum : ∀ f τ ω, ∑ i ∈ Finset.range τ, X10L.Ufun R f fs i ω =
      sqLoss R f τ ω - sqLoss R fs τ ω := by
    intro f τ ω
    unfold sqLoss X10L.Ufun
    rw [Finset.sum_sub_distrib]
  have hgnn : ∀ f ω τ, 0 ≤ ∑ i ∈ Finset.range τ, X10L.gfun R f fs i ω := fun f ω τ =>
    Finset.sum_nonneg fun i _ => integral_nonneg fun b => sq_nonneg _
  have hsub : {ω | (∃ t < T, fs ∉ confidenceSet F R β t ω) ∨
        ∃ τ < T, ∃ f ∈ confidenceSet F R β τ ω,
          4 * β < ∑ t ∈ Finset.range τ,
            ∫ a, (f (R.x t ω) a - fs (R.x t ω) a) ^ 2 ∂(R.p t ω)} ⊆
      ⋃ f ∈ hF.toFinset, B f := by
    intro ω hω
    by_contra hno
    simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, not_exists, hB, Set.mem_ofPred_eq,
      not_lt] at hno
    have good : ∀ f ∈ F, ∀ τ ≤ T, (1 / 2) * ∑ i ∈ Finset.range τ, X10L.gfun R f fs i ω ≤
        sqLoss R f τ ω - sqLoss R fs τ ω + β := by
      intro f hf τ hτ
      have h := hno f hf
      push Not at h
      have := h τ hτ
      rw [hUsum, hlog] at this
      exact this
    rcases hω with ⟨t, ht, hnot⟩ | ⟨τ, hτ, f, hfc, hlt⟩
    · apply hnot
      refine ⟨hstar, fun g hg => ?_⟩
      have := good g hg t ht.le
      have := hgnn g ω t
      linarith
    · obtain ⟨hfF, hfmin⟩ := hfc
      have h1 := good f hfF τ hτ.le
      have h2 := hfmin fs hstar
      have h3 : ∑ t ∈ Finset.range τ, ∫ a, (f (R.x t ω) a - fs (R.x t ω) a) ^ 2 ∂(R.p t ω) =
          ∑ i ∈ Finset.range τ, X10L.gfun R f fs i ω := rfl
      rw [h3] at hlt
      linarith
  calc _ ≤ P (⋃ f ∈ hF.toFinset, B f) := measure_mono hsub
    _ ≤ ∑ f ∈ hF.toFinset, P (B f) := measure_biUnion_finset_le _ _
    _ ≤ ∑ f ∈ hF.toFinset, ENNReal.ofReal δ' :=
        Finset.sum_le_sum fun f hf => hBf f (hF.mem_toFinset.1 hf)
    _ = ENNReal.ofReal δ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card F hF,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), hδ'def]
        congr 1
        field_simp
