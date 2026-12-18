-- Prove2me | solution 1 for SelectionBiasReg.claim_E_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:53:33.12223+00:00
-- url     : https://prove2.me/submissions/f35e0e89-7496-4bf5-8ed7-8517f10e1263

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical
import Definitions.hex_b7.hex_d4.Def_SelectionBiasReg_IPW

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

namespace L41

variable {X : Type*} [MeasurableSpace X]

lemma measurable_some' : Measurable (some : ℝ → Option ℝ) := fun _ h => h

lemma measurable_getD : Measurable (fun o : Option ℝ => o.getD 0) := fun _ hB => hB

lemma measurableSet_ne_none : MeasurableSet {o : Option ℝ | o ≠ none} := by
  show MeasurableSet (some ⁻¹' {o : Option ℝ | o ≠ none})
  convert MeasurableSet.univ (α := ℝ)
  ext y; simp

lemma measurableSet_N : MeasurableSet {z : X × Option ℝ | z.2 ≠ none} :=
  measurable_snd measurableSet_ne_none

lemma measurable_G : Measurable (fun z : X × Option ℝ => (z.1, z.2.getD 0)) :=
  measurable_fst.prodMk (measurable_getD.comp measurable_snd)

lemma measurable_reveal {f : X → ℝ} {s : X → ℝ → ℝ} (hf : Measurable f)
    (hs : Measurable (Function.uncurry s)) : Measurable (reveal f s) := by
  unfold reveal
  refine Measurable.prodMk (measurable_fst.comp measurable_fst) ?_
  have hY : Measurable (fun p : (X × ℝ) × ℝ => f p.1.1 + p.1.2) :=
    (hf.comp (measurable_fst.comp measurable_fst)).add (measurable_snd.comp measurable_fst)
  have hS : Measurable (fun p : (X × ℝ) × ℝ => s p.1.1 (f p.1.1 + p.1.2)) :=
    hs.comp ((measurable_fst.comp measurable_fst).prodMk hY)
  exact Measurable.ite (measurableSet_le measurable_snd hS) (measurable_some'.comp hY)
    measurable_const

/-- The observed (uncensored) part of a law on `X × (ℝ ∪ {∅})`, as a measure on `X × ℝ`. -/
noncomputable def obsPart (ρ : Measure (X × Option ℝ)) : Measure (X × ℝ) :=
  (ρ.restrict {z | z.2 ≠ none}).map (fun z => (z.1, z.2.getD 0))

lemma obsPart_apply (ρ : Measure (X × Option ℝ)) {E : Set (X × ℝ)} (hE : MeasurableSet E) :
    obsPart ρ E = ρ ((fun z : X × Option ℝ => (z.1, z.2.getD 0)) ⁻¹' E ∩
      {z | z.2 ≠ none}) := by
  rw [obsPart, Measure.map_apply measurable_G hE, Measure.restrict_apply (measurable_G hE)]

/-- A finite measure on `X × (ℝ ∪ {∅})` is determined by its `X`-marginal and its observed part. -/
lemma measure_formula (ρ : Measure (X × Option ℝ)) [IsFiniteMeasure ρ]
    {C : Set (X × Option ℝ)} (hC : MeasurableSet C) :
    ρ C = obsPart ρ ((fun p : X × ℝ => (p.1, some p.2)) ⁻¹' C) +
      ((ρ.map Prod.fst) ((fun x : X => (x, (none : Option ℝ))) ⁻¹' C) -
        obsPart ρ (((fun x : X => (x, (none : Option ℝ))) ⁻¹' C) ×ˢ Set.univ)) := by
  have hm1 : Measurable (fun p : X × ℝ => (p.1, some p.2)) :=
    measurable_fst.prodMk (measurable_some'.comp measurable_snd)
  have hm2 : Measurable (fun x : X => (x, (none : Option ℝ))) :=
    measurable_id.prodMk measurable_const
  set E := (fun p : X × ℝ => (p.1, some p.2)) ⁻¹' C with hEdef
  set A := (fun x : X => (x, (none : Option ℝ))) ⁻¹' C with hAdef
  have hE : MeasurableSet E := hm1 hC
  have hA : MeasurableSet A := hm2 hC
  set N := {z : X × Option ℝ | z.2 ≠ none}
  rw [obsPart_apply _ hE, obsPart_apply _ (hA.prod MeasurableSet.univ),
    Measure.map_apply measurable_fst hA]
  have h1 : C ∩ N = (fun z : X × Option ℝ => (z.1, z.2.getD 0)) ⁻¹' E ∩ N := by
    ext ⟨x, o⟩
    cases o with
    | none => simp [N]
    | some y => simp [N, E]
  have h2 : C \ N = Prod.fst ⁻¹' A \
      ((fun z : X × Option ℝ => (z.1, z.2.getD 0)) ⁻¹' (A ×ˢ Set.univ) ∩ N) := by
    ext ⟨x, o⟩
    cases o with
    | none => simp [N, A]
    | some y => simp [N]
  have h3 : (fun z : X × Option ℝ => (z.1, z.2.getD 0)) ⁻¹' (A ×ˢ Set.univ) ∩ N ⊆
      Prod.fst ⁻¹' A := by
    intro z hz; exact hz.1.1
  rw [← measure_inter_add_sdiff C measurableSet_N, h1, h2,
    measure_sdiff h3 ((measurable_G (hA.prod MeasurableSet.univ)).inter measurableSet_N).nullMeasurableSet
      (measure_ne_top _ _)]

lemma measure_ext_of (ρ₁ ρ₂ : Measure (X × Option ℝ)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h1 : ρ₁.map Prod.fst = ρ₂.map Prod.fst) (h2 : obsPart ρ₁ = obsPart ρ₂) : ρ₁ = ρ₂ := by
  ext C hC
  rw [measure_formula ρ₁ hC, measure_formula ρ₂ hC, h1, h2]

lemma noiseLaw_univ {q : ℝ → ℝ} (hq : IsProbDensity q) : noiseLaw q Set.univ = 1 := by
  rw [noiseLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hq.2.2]

lemma unifLaw_univ : unifLaw Set.univ = 1 := by
  simp [unifLaw]

lemma unifLaw_Iic {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : unifLaw (Set.Iic t) = ENNReal.ofReal t := by
  rw [unifLaw, Measure.restrict_apply measurableSet_Iic]
  apply le_antisymm
  · calc volume (Set.Iic t ∩ Set.Ioo 0 1) ≤ volume (Set.Icc 0 t) := by
          apply measure_mono
          intro u hu; exact ⟨hu.2.1.le, hu.1⟩
      _ = ENNReal.ofReal t := by simp
  · calc ENNReal.ofReal t = volume (Set.Ioo 0 t) := by simp
      _ ≤ volume (Set.Iic t ∩ Set.Ioo 0 1) := by
          apply measure_mono
          intro u hu; exact ⟨hu.2.le, hu.1, lt_of_lt_of_le hu.2 h1⟩

instance unifLaw_isProb : IsProbabilityMeasure unifLaw := ⟨unifLaw_univ⟩

lemma law_map_fst (θ : Tuple X) (h : θ.WellFormed) : θ.law.map Prod.fst = θ.D := by
  obtain ⟨hf, hs, hD, hq⟩ := h
  unfold Tuple.law censoredLaw
  rw [Measure.map_map measurable_fst (measurable_reveal hf hs.1)]
  have : (Prod.fst ∘ reveal θ.f θ.s) = (Prod.fst ∘ Prod.fst) := by funext p; rfl
  have hQ : IsFiniteMeasure (noiseLaw θ.q) := ⟨by rw [noiseLaw_univ hq]; exact ENNReal.one_lt_top⟩
  rw [this, ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
    unifLaw_univ, one_smul, Measure.map_fst_prod, noiseLaw_univ hq, one_smul]

lemma isFiniteMeasure_law (θ : Tuple X) (h : θ.WellFormed) : IsFiniteMeasure θ.law := by
  have hD := h.2.2.1
  constructor
  have h1 : θ.law Set.univ = θ.D Set.univ := by
    rw [← law_map_fst θ h, Measure.map_apply measurable_fst MeasurableSet.univ]
    rfl
  rw [h1]; exact measure_lt_top _ _

lemma kernel_nonneg (θ : Tuple X) (h : θ.WellFormed) (p : X × ℝ) : 0 ≤ θ.kernel p := by
  unfold Tuple.kernel obsKernel
  exact mul_nonneg (h.2.1.2 _ _).1 (h.2.2.2.2.1 _)

lemma measurable_kernel (θ : Tuple X) (h : θ.WellFormed) : Measurable θ.kernel := by
  unfold Tuple.kernel obsKernel
  have hq : Measurable θ.q := h.2.2.2.1
  exact h.2.1.1.mul (hq.comp (measurable_snd.sub (h.1.comp measurable_fst)))

lemma obsPart_law (θ : Tuple X) (h : θ.WellFormed) :
    obsPart θ.law = (θ.D.prod volume).withDensity (fun p => ENNReal.ofReal (θ.kernel p)) := by
  obtain ⟨hf, hs, hD, hq⟩ := h
  have hQ : IsFiniteMeasure (noiseLaw θ.q) := ⟨by rw [noiseLaw_univ hq]; exact ENNReal.one_lt_top⟩
  have hU : IsFiniteMeasure unifLaw := ⟨by rw [unifLaw_univ]; exact ENNReal.one_lt_top⟩
  ext E hE
  rw [obsPart_apply _ hE, withDensity_apply _ hE]
  unfold Tuple.law censoredLaw
  have hmeas := measurable_reveal hf hs.1
  rw [Measure.map_apply hmeas ((measurable_G hE).inter measurableSet_N)]
  set T : Set (X × ℝ) := {a | (a.1, θ.f a.1 + a.2) ∈ E} with hT
  have hTm : MeasurableSet T :=
    (measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)) hE
  set S : X × ℝ → ℝ := fun a => θ.s a.1 (θ.f a.1 + a.2) with hSdef
  have hSm : Measurable S :=
    hs.1.comp (measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd))
  have hset : reveal θ.f θ.s ⁻¹'
      ((fun z : X × Option ℝ => (z.1, z.2.getD 0)) ⁻¹' E ∩ {z | z.2 ≠ none}) =
      {p : (X × ℝ) × ℝ | p.1 ∈ T ∧ p.2 ≤ S p.1} := by
    ext p
    simp only [reveal, Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, T, S]
    split_ifs with hc
    · simp [hc]
    · simp [hc]
  rw [hset]
  have hmeasset : MeasurableSet {p : (X × ℝ) × ℝ | p.1 ∈ T ∧ p.2 ≤ S p.1} :=
    (measurable_fst hTm).inter (measurableSet_le measurable_snd (hSm.comp measurable_fst))
  rw [Measure.prod_apply hmeasset]
  have hsec : ∀ a : X × ℝ, unifLaw (Prod.mk a ⁻¹' {p : (X × ℝ) × ℝ | p.1 ∈ T ∧ p.2 ≤ S p.1}) =
      T.indicator (fun a => ENNReal.ofReal (S a)) a := by
    intro a
    by_cases ha : a ∈ T
    · rw [Set.indicator_of_mem ha]
      have : Prod.mk a ⁻¹' {p : (X × ℝ) × ℝ | p.1 ∈ T ∧ p.2 ≤ S p.1} = Set.Iic (S a) := by
        ext u; simp [ha]
      rw [this, unifLaw_Iic (hs.2 _ _).1 (hs.2 _ _).2]
    · rw [Set.indicator_of_notMem ha]
      have : Prod.mk a ⁻¹' {p : (X × ℝ) × ℝ | p.1 ∈ T ∧ p.2 ≤ S p.1} = ∅ := by
        ext u; simp [ha]
      rw [this, measure_empty]
  simp_rw [hsec]
  have hind : Measurable (T.indicator (fun a => ENNReal.ofReal (S a))) :=
    (ENNReal.measurable_ofReal.comp hSm).indicator hTm
  rw [lintegral_prod _ hind.aemeasurable]
  rw [← lintegral_indicator hE]
  have hk := measurable_kernel θ ⟨hf, hs, hD, hq⟩
  rw [lintegral_prod (E.indicator fun a => ENNReal.ofReal (θ.kernel a))
    (((ENNReal.measurable_ofReal.comp hk).indicator hE).aemeasurable)]
  apply lintegral_congr; intro x
  have hFm : Measurable (fun ξ => T.indicator (fun a => ENNReal.ofReal (S a)) (x, ξ)) :=
    hind.comp measurable_prodMk_left
  rw [noiseLaw, lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (fun t => ENNReal.ofReal (θ.q t)) from ENNReal.measurable_ofReal.comp hq.1) hFm]
  have htr := lintegral_add_left_eq_self (μ := (volume : Measure ℝ))
    (fun y => E.indicator (fun p => ENNReal.ofReal (θ.kernel p)) (x, y)) (θ.f x)
  beta_reduce at htr
  rw [← htr]
  apply lintegral_congr; intro ξ
  simp only [Pi.mul_apply, Function.comp]
  by_cases hm : (x, θ.f x + ξ) ∈ E
  · have hT' : (x, ξ) ∈ T := hm
    rw [Set.indicator_of_mem hT', Set.indicator_of_mem hm]
    simp only [Tuple.kernel, obsKernel, S, add_sub_cancel_left]
    rw [ENNReal.ofReal_mul (hs.2 _ _).1, mul_comm]
  · rw [Set.indicator_of_notMem (show (x, ξ) ∉ T from hm), Set.indicator_of_notMem hm, mul_zero]

lemma law_eq_of (θ θ' : Tuple X) (h : θ.WellFormed) (h' : θ'.WellFormed) (hD : θ.D = θ'.D)
    (hk : θ.kernel =ᵐ[θ.D.prod volume] θ'.kernel) : θ.law = θ'.law := by
  haveI := isFiniteMeasure_law θ h
  haveI := isFiniteMeasure_law θ' h'
  apply measure_ext_of
  · rw [law_map_fst θ h, law_map_fst θ' h', hD]
  · rw [obsPart_law θ h, obsPart_law θ' h', ← hD]
    apply withDensity_congr_ae
    filter_upwards [hk] with p hp
    rw [hp]

lemma of_law_eq (θ θ' : Tuple X) (h : θ.WellFormed) (h' : θ'.WellFormed) (hl : θ.law = θ'.law) :
    θ.D = θ'.D ∧ θ.kernel =ᵐ[θ.D.prod volume] θ'.kernel := by
  have hD : θ.D = θ'.D := by rw [← law_map_fst θ h, ← law_map_fst θ' h', hl]
  refine ⟨hD, ?_⟩
  have hw := obsPart_law θ h
  rw [hl, obsPart_law θ' h', ← hD] at hw
  haveI : IsProbabilityMeasure θ.D := h.2.2.1
  have hm1 : AEMeasurable (fun p => ENNReal.ofReal (θ'.kernel p)) (θ.D.prod volume) :=
    (ENNReal.measurable_ofReal.comp (measurable_kernel θ' h')).aemeasurable
  have hm2 : AEMeasurable (fun p => ENNReal.ofReal (θ.kernel p)) (θ.D.prod volume) :=
    (ENNReal.measurable_ofReal.comp (measurable_kernel θ h)).aemeasurable
  have := (withDensity_eq_iff_of_sigmaFinite hm1 hm2).1 hw
  filter_upwards [this] with p hp
  have := congrArg ENNReal.toReal hp
  simp only [ENNReal.toReal_ofReal (kernel_nonneg θ h p),
    ENNReal.toReal_ofReal (kernel_nonneg θ' h' p)] at this
  exact this.symm

end L41

namespace E1
open L41

variable {d : ℕ}

/-- the IPW score integrand as a function of `((x, e), u)` -/
noncomputable def G (s : Rd d → ℝ → ℝ) (β : Rd d) (z : (Rd d × ℝ) × ℝ) : Rd d :=
  ((Set.Iic (s z.1.1 (inner ℝ z.1.1 β + z.1.2))).indicator (1 : ℝ → ℝ) z.2 /
     s z.1.1 (inner ℝ z.1.1 β + z.1.2) * z.1.2) • z.1.1

lemma measurable_sel (s : Rd d → ℝ → ℝ) (β : Rd d) (hs : Measurable (Function.uncurry s)) :
    Measurable (fun z : (Rd d × ℝ) × ℝ => s z.1.1 (inner ℝ z.1.1 β + z.1.2)) :=
  hs.comp ((measurable_fst.comp measurable_fst).prodMk
    (((measurable_fst.comp measurable_fst).inner measurable_const).add
      (measurable_snd.comp measurable_fst)))

lemma measurable_G (s : Rd d → ℝ → ℝ) (β : Rd d) (hs : Measurable (Function.uncurry s)) :
    Measurable (G s β) := by
  have hy := measurable_sel s β hs
  have hset : MeasurableSet {z : (Rd d × ℝ) × ℝ | z.2 ≤ s z.1.1 (inner ℝ z.1.1 β + z.1.2)} :=
    measurableSet_le measurable_snd hy
  have hind : Measurable (fun z : (Rd d × ℝ) × ℝ =>
      (Set.Iic (s z.1.1 (inner ℝ z.1.1 β + z.1.2))).indicator (1 : ℝ → ℝ) z.2) := by
    have h2 : Measurable ({z : (Rd d × ℝ) × ℝ | z.2 ≤ s z.1.1 (inner ℝ z.1.1 β + z.1.2)}.indicator
        (fun _ => (1 : ℝ))) := measurable_const.indicator hset
    convert h2 using 1
    funext z
    by_cases h : z.2 ≤ s z.1.1 (inner ℝ z.1.1 β + z.1.2) <;> simp [Set.indicator, h]
  exact ((hind.div hy).mul (measurable_snd.comp measurable_fst)).smul
    (measurable_fst.comp measurable_fst)

lemma norm_G_le (s : Rd d → ℝ → ℝ) (β : Rd d) (α : ℝ) (h6 : Assumption6 s α)
    (z : (Rd d × ℝ) × ℝ) : ‖G s β z‖ ≤ 1 / α * (‖z.1.1‖ * |z.1.2|) := by
  set c := s z.1.1 (inner ℝ z.1.1 β + z.1.2)
  have hc : α ≤ c := h6.2 _ _
  have hc0 : 0 < c := lt_of_lt_of_le h6.1 hc
  have hind : |(Set.Iic c).indicator (1 : ℝ → ℝ) z.2| ≤ 1 := by
    by_cases h : z.2 ∈ Set.Iic c <;> simp [Set.indicator, h]
  rw [G, norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hc0]
  have h1 : |(Set.Iic c).indicator (1 : ℝ → ℝ) z.2| / c ≤ 1 / α := by
    calc _ ≤ 1 / c := by gcongr
      _ ≤ 1 / α := by gcongr; exact h6.1
  have := abs_nonneg z.1.2
  have := norm_nonneg z.1.1
  have := abs_nonneg ((Set.Iic c).indicator (1 : ℝ → ℝ) z.2)
  calc |(Set.Iic c).indicator (1 : ℝ → ℝ) z.2| / c * |z.1.2| * ‖z.1.1‖
      ≤ 1 / α * |z.1.2| * ‖z.1.1‖ := by gcongr
    _ = _ := by ring

lemma inner_integral (s : Rd d → ℝ → ℝ) (β : Rd d) (α : ℝ) (hs : IsSelector s)
    (h6 : Assumption6 s α) (p : Rd d × ℝ) :
    ∫ u, G s β (p, u) ∂unifLaw = p.2 • p.1 := by
  set c := s p.1 (inner ℝ p.1 β + p.2)
  have hc0 : 0 < c := lt_of_lt_of_le h6.1 (h6.2 _ _)
  have hc1 : c ≤ 1 := (hs.2 _ _).2
  show ∫ u, ((Set.Iic c).indicator (1 : ℝ → ℝ) u / c * p.2) • p.1 ∂unifLaw = p.2 • p.1
  rw [integral_smul_const, integral_mul_const, integral_div, integral_indicator_one measurableSet_Iic,
    measureReal_def, unifLaw_Iic hc0.le hc1, ENNReal.toReal_ofReal hc0.le, div_self hc0.ne', one_mul]

theorem main {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Rd d) (ξ U : Ω → ℝ) (s : Rd d → ℝ → ℝ) (β : Rd d) (α : ℝ)
    (hdraw : IPWDraw P X ξ U) (hs : IsSelector s) (h4 : Assumption4 P ξ)
    (h5 : Assumption5 P X) (h6 : Assumption6 s α) :
    ∫ ω, (ipwD s β X ξ U ω / s (X ω) (ipwY β X ξ ω) *
        (ipwY β X ξ ω - inner ℝ (X ω) β)) • X ω ∂P = 0 := by
  have hX := hdraw.measurable_X
  have hξ := hdraw.measurable_ξ
  have hU := hdraw.measurable_U
  have hint : (fun ω => (ipwD s β X ξ U ω / s (X ω) (ipwY β X ξ ω) *
      (ipwY β X ξ ω - inner ℝ (X ω) β)) • X ω) = fun ω => G s β ((X ω, ξ ω), U ω) := by
    funext ω
    unfold G ipwD ipwY
    rw [add_sub_cancel_left]
    by_cases h : U ω ≤ s (X ω) (inner ℝ (X ω) β + ξ ω) <;> simp [h, Set.indicator]
  rw [hint]
  have hV : Measurable (fun ω => ((X ω, ξ ω), U ω)) := (hX.prodMk hξ).prodMk hU
  have hGm := measurable_G s β hs.1
  rw [← integral_map hV.aemeasurable hGm.aestronglyMeasurable]
  have hlaw : P.map (fun ω => ((X ω, ξ ω), U ω)) =
      ((P.map X).prod (P.map ξ)).prod unifLaw := by
    rw [hdraw.indep_U.map_prod_eq_prod_map_map (hX.prodMk hξ).aemeasurable hU.aemeasurable,
      hdraw.law_U, hdraw.indep_X_ξ.map_prod_eq_prod_map_map hX.aemeasurable hξ.aemeasurable]
  rw [hlaw]
  -- integrability
  have hXL : MemLp X 2 P := (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).2 h5.1
  have hXi : Integrable (fun x : Rd d => ‖x‖) (P.map X) :=
    (integrable_map_measure measurable_norm.aestronglyMeasurable hX.aemeasurable).2
      (hXL.integrable one_le_two).norm
  have hξi : Integrable (fun e : ℝ => |e|) (P.map ξ) :=
    (integrable_map_measure measurable_norm.aestronglyMeasurable hξ.aemeasurable).2
      (h4.1.integrable one_le_two).norm
  have hprod : Integrable (fun p : Rd d × ℝ => ‖p.1‖ * |p.2|) ((P.map X).prod (P.map ξ)) :=
    hXi.mul_prod hξi
  have hGi : Integrable (G s β) (((P.map X).prod (P.map ξ)).prod unifLaw) := by
    refine Integrable.mono' ((hprod.const_mul (1 / α)).comp_fst unifLaw)
      hGm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => norm_G_le s β α h6 z)
  rw [integral_prod _ hGi]
  simp_rw [inner_integral s β α hs h6]
  have hSi : Integrable (fun p : Rd d × ℝ => p.2 • p.1) ((P.map X).prod (P.map ξ)) := by
    refine Integrable.mono' hprod
      ((measurable_snd.smul measurable_fst).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
  rw [integral_prod _ hSi]
  have h0 : ∫ e, e ∂(P.map ξ) = 0 := by
    rw [integral_map (f := fun e : ℝ => e) hξ.aemeasurable aestronglyMeasurable_id]
    exact h4.2.1
  simp_rw [integral_smul_const, h0, zero_smul, integral_zero]

end E1

end SelectionBiasReg

open SelectionBiasReg in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (X : Ω → Rd d) (ξ U : Ω → ℝ) (s : Rd d → ℝ → ℝ) (β : Rd d) (α : ℝ)
    (hdraw : IPWDraw P X ξ U) (hs : IsSelector s) (h4 : Assumption4 P ξ)
    (h5 : Assumption5 P X) (h6 : Assumption6 s α) :
    ∫ ω, (ipwD s β X ξ U ω / s (X ω) (ipwY β X ξ ω) *
        (ipwY β X ξ ω - inner ℝ (X ω) β)) • X ω ∂P = 0 :=
  SelectionBiasReg.E1.main P X ξ U s β α hdraw hs h4 h5 h6
