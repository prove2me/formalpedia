-- Prove2me | solution 1 for GMCPBandit.Regret.random_accuracy_next
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:17:33.535765+00:00
-- url     : https://prove2.me/submissions/707893f9-65f3-4afe-ac19-ec3294b7e9a8

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_ac.hex_35.Thm_GMCPBandit_Regret_random_estimate_accuracy_sq
import Theorems.hex_15.hex_5b.Thm_GMCPBandit_Regret_indep_lintegral_le

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret


private lemma rn_indep_rearrange {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} (hA : Measurable A) (hB : Measurable B)
    (hC : Measurable C) (h1 : IndepFun A (fun ω => (B ω, C ω)) P) (h2 : IndepFun B C P) :
    IndepFun (fun ω => (A ω, C ω)) B P := by
  have hAC : IndepFun A C P := h1.comp measurable_id measurable_snd
  rw [indepFun_iff_map_prod_eq_prod_map_map (hA.prodMk hC).aemeasurable hB.aemeasurable]
  have m1 := (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable
    (hB.prodMk hC).aemeasurable).mp h1
  have m2 := (indepFun_iff_map_prod_eq_prod_map_map hB.aemeasurable hC.aemeasurable).mp h2
  have m3 := (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hC.aemeasurable).mp hAC
  rw [m3]
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  set e : α × β × γ → (α × γ) × β := fun p => ((p.1, p.2.2), p.2.1) with he
  have hem : Measurable e :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)
  have hW : MeasurableSet (e ⁻¹' (s ×ˢ t)) := hem (hs.prod ht)
  have hABC : Measurable (fun ω => (A ω, (B ω, C ω))) := hA.prodMk (hB.prodMk hC)
  rw [Measure.map_apply ((hA.prodMk hC).prodMk hB) (hs.prod ht)]
  have : (fun ω => ((A ω, C ω), B ω)) ⁻¹' (s ×ˢ t) =
      (fun ω => (A ω, (B ω, C ω))) ⁻¹' (e ⁻¹' (s ×ˢ t)) := by ext ω; simp [he]
  rw [this, ← Measure.map_apply hABC hW, m1, m2, Measure.prod_apply hW]
  have hslice : ∀ a, Prod.mk a ⁻¹' (e ⁻¹' (s ×ˢ t)) = t ×ˢ (Prod.mk a ⁻¹' s) := by
    intro a; ext ⟨b, c⟩; simp [he, and_comm]
  simp_rw [hslice, Measure.prod_prod]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hs), Measure.prod_apply hs, mul_comm]

/-- one time's primitives -/
abbrev RnZ (d K : ℕ) := (Fin d → ℝ) × (Fin K → ℝ) × ℝ × Fin K

/-- the past before `t` (times `1 ≤ s < t`), default elsewhere -/
private noncomputable def rnPast {Ω : Type*} {d K : ℕ} [NeZero K] (X : ℕ → Ω → Fin d → ℝ)
    (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K) (t : ℕ) (ω : Ω) :
    ℕ → RnZ d K :=
  fun s => if 1 ≤ s ∧ s < t then (X s ω, R s ω, V s ω, A s ω) else (0, 0, 0, 0)

/-- the history at time `t`: the past and the current coins -/
private noncomputable def rnHist {Ω : Type*} {d K : ℕ} [NeZero K] (X : ℕ → Ω → Fin d → ℝ)
    (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K) (t : ℕ) (ω : Ω) :
    (ℕ → RnZ d K) × ℝ × Fin K :=
  (rnPast X R V A t ω, V t ω, A t ω)

private lemma rn_measurable_past {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} [NeZero K]
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hX : ∀ t, 1 ≤ t → Measurable (X t)) (hR : ∀ t, 1 ≤ t → Measurable (R t))
    (hV : ∀ t, 1 ≤ t → Measurable (V t)) (hA : ∀ t, 1 ≤ t → Measurable (A t)) (t : ℕ) :
    Measurable (rnPast X R V A t) := by
  refine measurable_pi_lambda _ fun s => ?_
  unfold rnPast
  by_cases hs : 1 ≤ s ∧ s < t
  · simp only [hs, and_self, if_true]
    exact (hX s hs.1).prodMk ((hR s hs.1).prodMk ((hV s hs.1).prodMk (hA s hs.1)))
  · simp only [hs, if_false]
    exact measurable_const

private lemma rn_indep_hist {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} [NeZero K]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ) (g : ℝ → ℝ → ℝ)
    (β : Fin K → Fin d → ℝ) (Rmax : ℝ)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A) (t : ℕ) (ht : 1 ≤ t) :
    IndepFun (rnHist X R V A t) (fun ω => (X t ω, R t ω)) P := by
  classical
  have hXm := hprim.measurable_X
  have hRm := hprim.measurable_R
  have hVm := hprim.coins.measurable_V
  have hAm := hprim.coins.measurable_A
  set Z : ℕ → Ω → RnZ d K := fun i ω => (X (i + 1) ω, R (i + 1) ω, V (i + 1) ω, A (i + 1) ω)
    with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i =>
    (hXm _ (by omega)).prodMk ((hRm _ (by omega)).prodMk ((hVm _ (by omega)).prodMk
      (hAm _ (by omega))))
  have hdis : Disjoint (Finset.range (t - 1)) {t - 1} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_range]; omega
  have hind := hprim.iIndep_time.indepFun_finset (Finset.range (t - 1)) {t - 1} hdis hZm
  -- the past as a function of the times in `range (t - 1)`
  set Φ : (Finset.range (t - 1) → RnZ d K) → ℕ → RnZ d K := fun f s =>
    if h : 1 ≤ s ∧ s < t then f ⟨s - 1, Finset.mem_range.mpr (by omega)⟩ else (0, 0, 0, 0)
    with hΦ
  have hΦm : Measurable Φ := by
    refine measurable_pi_lambda _ fun s => ?_
    by_cases h : 1 ≤ s ∧ s < t
    · simp only [hΦ, h, and_self, dif_pos]
      exact measurable_pi_apply _
    · simp only [hΦ, h, dif_neg, not_false_eq_true]
      exact measurable_const
  set Ψ : (({t - 1} : Finset ℕ) → RnZ d K) → ((Fin d → ℝ) × (Fin K → ℝ)) × (ℝ × Fin K) :=
    fun f => (((f ⟨t - 1, Finset.mem_singleton_self _⟩).1,
      (f ⟨t - 1, Finset.mem_singleton_self _⟩).2.1),
      ((f ⟨t - 1, Finset.mem_singleton_self _⟩).2.2.1,
      (f ⟨t - 1, Finset.mem_singleton_self _⟩).2.2.2))
    with hΨ
  have hΨm : Measurable Ψ := by
    have h0 : Measurable (fun f : ({t - 1} : Finset ℕ) → RnZ d K =>
        f ⟨t - 1, Finset.mem_singleton_self _⟩) := measurable_pi_apply _
    exact (h0.fst.prodMk h0.snd.fst).prodMk (h0.snd.snd.fst.prodMk h0.snd.snd.snd)
  have h1 := hind.comp hΦm hΨm
  have hpast : (Φ ∘ fun ω (i : Finset.range (t - 1)) => Z i ω) = rnPast X R V A t := by
    funext ω s
    simp only [Function.comp_apply, hΦ, rnPast, hZ]
    by_cases h : 1 ≤ s ∧ s < t
    · rw [dif_pos h, if_pos h]
      simp only [Nat.sub_add_cancel h.1]
    · rw [dif_neg h, if_neg h]
  have hcur : (Ψ ∘ fun ω (i : ({t - 1} : Finset ℕ)) => Z i ω) =
      fun ω => ((X t ω, R t ω), (V t ω, A t ω)) := by
    funext ω
    simp only [Function.comp_apply, hΨ, hZ, Nat.sub_add_cancel ht]
  rw [hpast, hcur] at h1
  have h2 := rn_indep_rearrange (rn_measurable_past X R V A hXm hRm hVm hAm t)
    ((hXm t ht).prodMk (hRm t ht)) ((hVm t ht).prodMk (hAm t ht)) h1 (hprim.indep_XR_VA t ht)
  exact h2


private lemma rn_sfinite {ν : Measure ℝ} {g : ℝ → ℝ → ℝ} {Rmax : ℝ} (hglm : IsGLMFamily ν g Rmax) :
    SFinite ν := by
  set f : ℝ → ENNReal := fun r => ENNReal.ofReal (g r 0) with hf
  have hfm : Measurable f :=
    ENNReal.measurable_ofReal.comp (hglm.measurable_g.comp (measurable_id.prodMk measurable_const))
  have hae : ∀ᵐ r ∂ν, r ∈ Set.Icc (-Rmax) Rmax := mem_ae_iff.mpr hglm.concentrated
  have hne0 : ∀ᵐ r ∂ν, f r ≠ 0 := hae.mono fun r hr => by
    simp only [hf, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hglm.pos r hr 0
  have hneT : ∀ᵐ r ∂ν, f r ≠ ⊤ := Filter.Eventually.of_forall fun r => ENNReal.ofReal_ne_top
  have hfin : IsFiniteMeasure (ν.withDensity f) :=
    isFiniteMeasure_withDensity_ofReal (hglm.integrable 0).2
  have hsig : SigmaFinite ((ν.withDensity f).withDensity (fun r => (f r)⁻¹)) := by
    refine SigmaFinite.withDensity_of_ne_top ?_
    have : ∀ᵐ r ∂(ν.withDensity f), f r ≠ 0 := (withDensity_absolutelyContinuous ν f).ae_le hne0
    exact this.mono fun r hr => ENNReal.inv_ne_top.mpr hr
  rw [withDensity_inv_same hfm hne0 hneT] at hsig
  infer_instance

private lemma rn_measurable_meanFn {ν : Measure ℝ} {g : ℝ → ℝ → ℝ} {Rmax : ℝ}
    (hglm : IsGLMFamily ν g Rmax) : Measurable (meanFn ν g) := by
  have := rn_sfinite hglm
  have hm : Measurable (Function.uncurry fun (η r : ℝ) => r * g r η) :=
    measurable_snd.mul (hglm.measurable_g.comp measurable_swap)
  exact (hm.stronglyMeasurable.integral_prod_right (ν := ν)).measurable

/-- piecewise definition over countably many measurable cases -/
private lemma rn_cases {α ι γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] [Countable ι]
    (c : α → ι) (hc : ∀ i, MeasurableSet {a | c a = i}) (G : ι → α → γ)
    (hG : ∀ i, Measurable (G i)) : Measurable (fun a => G (c a) a) := by
  intro B hB
  have : (fun a => G (c a) a) ⁻¹' B = ⋃ i, {a | c a = i} ∩ G i ⁻¹' B := by
    ext a; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h; exact ⟨c a, rfl, h⟩
    · rintro ⟨i, rfl, h⟩; exact h
  rw [this]
  exact MeasurableSet.iUnion fun i => (hc i).inter (hG i hB)

private lemma rn_filter_eq {α ι : Type*} [MeasurableSpace α] [DecidableEq ι] (F : Finset ι)
    (P : α → ι → Prop) [∀ a, DecidablePred (P a)] (hP : ∀ s, MeasurableSet {a | P a s})
    (S : Finset ι) : MeasurableSet {a | F.filter (P a) = S} := by
  have : {a | F.filter (P a) = S} = {a | ∀ s ∈ F, (P a s ↔ s ∈ S)} ∩ {_a | S ⊆ F} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨fun s hs => ?_, ?_⟩
      · rw [← h, Finset.mem_filter]; exact ⟨fun hp => ⟨hs, hp⟩, fun hp => hp.2⟩
      · rw [← h]; exact Finset.filter_subset _ _
    · rintro ⟨h1, h2⟩
      ext s
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hs, hp⟩; exact (h1 s hs).mp hp
      · intro hs; exact ⟨h2 hs, (h1 s (h2 hs)).mpr hs⟩
  rw [this]
  refine MeasurableSet.inter ?_ (MeasurableSet.const _)
  have : {a | ∀ s ∈ F, (P a s ↔ s ∈ S)} = ⋂ s ∈ F, {a | P a s ↔ s ∈ S} := by
    ext a; simp
  rw [this]
  refine Finset.measurableSet_biInter F fun s _ => ?_
  by_cases hs : s ∈ S
  · simpa [hs] using hP s
  · have : {a | P a s ↔ s ∈ S} = {a | P a s}ᶜ := by ext a; simp [hs]
    rw [this]; exact (hP s).compl

private lemma rn_twoStepEst {d : ℕ} (sel : WLSelector d) (hsel : ∀ n : ℕ,
    Measurable (fun p : (Fin n → (Fin d → ℝ) × ℝ) × (Fin d → ℝ) => sel n p.1 p.2))
    (lam a : ℝ) (n : ℕ) : Measurable (fun D : Fin n → (Fin d → ℝ) × ℝ => twoStepEst sel lam a n D) := by
  classical
  have h1 : Measurable (fun D : Fin n → (Fin d → ℝ) × ℝ => sel n D (fun _ => lam)) :=
    (hsel n).comp (measurable_id.prodMk measurable_const)
  have hw : Measurable (fun D : Fin n → (Fin d → ℝ) × ℝ => fun j : Fin d =>
      if sel n D (fun _ => lam) j ≠ 0 then mcpDeriv lam a |sel n D (fun _ => lam) j| else lam) := by
    refine measurable_pi_lambda _ fun j => ?_
    have hj : Measurable (fun D : Fin n → (Fin d → ℝ) × ℝ => sel n D (fun _ => lam) j) :=
      (measurable_pi_apply j).comp h1
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_singleton (0 : ℝ)).compl.preimage hj
    · unfold mcpDeriv
      exact measurable_const.max (measurable_const.sub (hj.abs.div_const _))
  unfold twoStepEst
  exact (hsel n).comp (measurable_id.prodMk hw)

private lemma rn_estOn {d : ℕ} (sel : WLSelector d) (hsel : ∀ n : ℕ,
    Measurable (fun p : (Fin n → (Fin d → ℝ) × ℝ) × (Fin d → ℝ) => sel n p.1 p.2))
    (lam a : ℝ) (S : Finset ℕ) :
    Measurable (fun p : (ℕ → Fin d → ℝ) × (ℕ → ℝ) => estOn sel lam a S p.1 p.2) := by
  unfold estOn
  split_ifs with hS
  · exact measurable_const
  · refine (rn_twoStepEst sel hsel lam a S.card).comp ?_
    refine measurable_pi_lambda _ fun i => ?_
    exact ((measurable_pi_apply _).comp measurable_fst).prodMk
      ((measurable_pi_apply _).comp measurable_snd)

private lemma rn_dot {α : Type*} [MeasurableSpace α] {d : ℕ} {f g : α → Fin d → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable (fun a => f a ⬝ᵥ g a) := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hf).mul
    ((measurable_pi_apply i).comp hg)


private lemma rn_estOn_congr {d : ℕ} (sel : WLSelector d) (lam a : ℝ) (S : Finset ℕ)
    (x x' : ℕ → Fin d → ℝ) (y y' : ℕ → ℝ) (h : ∀ s ∈ S, x s = x' s ∧ y s = y' s) :
    estOn sel lam a S x y = estOn sel lam a S x' y' := by
  unfold estOn
  split_ifs with hS
  · rfl
  · have : (fun i => (x (S.orderEmbOfFin rfl i), y (S.orderEmbOfFin rfl i))) =
        (fun i => (x' (S.orderEmbOfFin rfl i), y' (S.orderEmbOfFin rfl i))) := by
      funext i
      have hm := S.orderEmbOfFin_mem rfl i
      rw [(h _ hm).1, (h _ hm).2]
    rw [this]

end GMCPBandit.Regret

open GMCPBandit.Regret

universe u

theorem solution {d K : ℕ} [NeZero K] (hK : 2 ≤ K)
    (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) [IsFiniteMeasure PX] (hPX : PX 𝒳ᶜ = 0)
    (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (xmax b Rmax σ : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (hxmax : 0 ≤ xmax) (hb : 0 < b)
    (h𝒳 : ∀ x ∈ 𝒳, ∀ j, |x j| ≤ xmax) (hβ : ∀ k, l1 (β k) ≤ b)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax, Differentiable ℝ (fun η => negLogDens g r η) ∧
      ∀ η : ℝ, |η| ≤ b * xmax → |deriv (fun η => negLogDens g r η) η| ≤ σ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C0min C5max : ℝ, 0 < C5max ∧ ∀ C0 : ℝ, max 20 C0min ≤ C0 →
    ∀ C5 : ℝ, 0 < C5 → C5 ≤ C5max →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K),
      IsPrimitives P 𝒳 PX ν g β Rmax X R V A →
    ∀ sel : WLSelector d, IsWLSelector g Rmax b sel → ∀ a : ℝ, 0 < a →
    ∀ t : ℕ, 2 * (1 + Real.log (2 * C0 * K)) ≤ Real.log ((t : ℝ) + 1) →
      P.real {ω | ∃ j : Fin K,
        δ < |meanFn ν g (X (t + 1) ω ⬝ᵥ betaRandom sel (2 * C0 * K) C5 a X R V A j t ω) -
          meanFn ν g (X (t + 1) ω ⬝ᵥ β j)|} ≤ 2 * K / ((t : ℝ) + 1) ^ 2 := by
  classical
  obtain ⟨C0min, C5max, hC5max, hmain⟩ := random_estimate_accuracy_sq.{u} hK 𝒳 PX hPX ν g β xmax b
    Rmax σ hglm hxmax hb h𝒳 hβ hF δ hδ
  refine ⟨C0min, C5max, hC5max, ?_⟩
  intro C0 hC0 C5 hC5 hC5le Ω _ P _ X R V A hprim sel hsel a ha t ht
  have hmf := rn_measurable_meanFn hglm
  have hPXp : IsProbabilityMeasure PX := by
    rw [← hprim.law_X 1 le_rfl]
    exact Measure.isProbabilityMeasure_map (hprim.measurable_X 1 le_rfl).aemeasurable
  have hXm : Measurable (X (t + 1)) := hprim.measurable_X (t + 1) (by omega)
  have hj : ∀ j : Fin K, P.real {ω |
      δ < |meanFn ν g (X (t + 1) ω ⬝ᵥ betaRandom sel (2 * C0 * K) C5 a X R V A j t ω) -
        meanFn ν g (X (t + 1) ω ⬝ᵥ β j)|} ≤ 2 / ((t : ℝ) + 1) ^ 2 := by
    intro j
    have hacc := hmain C0 hC0 C5 hC5 hC5le Ω P X R V A hprim sel hsel a ha t ht j
    set t0 := 2 * C0 * (K : ℝ) with ht0
    set H : Ω → Fin d → ℝ := fun ω => betaRandom sel t0 C5 a X R V A j t ω with hH
    set Φ : (ℕ → RnZ d K) × ℝ × Fin K → (Fin d → ℝ) := fun q =>
      estOn sel (lam1 C5 d t) a (randomSet t0 (fun s => (q.1 s).2.2.1) (fun s => (q.1 s).2.2.2) j t)
        (fun s => (q.1 s).1) (fun s => (q.1 s).2.1 j) with hΦ
    have hqs : ∀ s, Measurable (fun q : (ℕ → RnZ d K) × ℝ × Fin K => q.1 s) := fun s =>
      (measurable_pi_apply s).comp measurable_fst
    have hΦm : Measurable Φ := by
      have hR : ∀ S, MeasurableSet {q : (ℕ → RnZ d K) × ℝ × Fin K |
          randomSet t0 (fun s => (q.1 s).2.2.1) (fun s => (q.1 s).2.2.2) j t = S} := by
        intro S
        unfold randomSet
        refine rn_filter_eq _ (fun (q : (ℕ → RnZ d K) × ℝ × Fin K) s =>
          explore t0 (fun s => (q.1 s).2.2.1) s ∧ (q.1 s).2.2.2 = j) (fun s => ?_) S
        unfold explore
        exact (measurableSet_le (hqs s).snd.snd.fst measurable_const).inter
          ((hqs s).snd.snd.snd (measurableSet_singleton j))
      have hxy : Measurable (fun q : (ℕ → RnZ d K) × ℝ × Fin K =>
          ((fun s => (q.1 s).1), (fun s => (q.1 s).2.1 j))) :=
        (measurable_pi_lambda _ fun s => (hqs s).fst).prodMk
          (measurable_pi_lambda _ fun s => (measurable_pi_apply j).comp (hqs s).snd.fst)
      exact rn_cases (fun q : (ℕ → RnZ d K) × ℝ × Fin K =>
          randomSet t0 (fun s => (q.1 s).2.2.1) (fun s => (q.1 s).2.2.2) j t) hR
        (fun S q => estOn sel (lam1 C5 d t) a S (fun s => (q.1 s).1) (fun s => (q.1 s).2.1 j))
        (fun S => (rn_estOn sel hsel.2 _ _ S).comp hxy)
    have hHΦ : H = Φ ∘ rnHist X R V A (t + 1) := by
      funext ω
      have hp : ∀ s, 1 ≤ s → s ≤ t →
          (rnHist X R V A (t + 1) ω).1 s = (X s ω, R s ω, V s ω, A s ω) := by
        intro s h1 h2
        have h3 : 1 ≤ s ∧ s < t + 1 := ⟨h1, by omega⟩
        simp [rnHist, rnPast, h3]
      have hRS : randomSet t0 (fun s => ((rnHist X R V A (t + 1) ω).1 s).2.2.1)
          (fun s => ((rnHist X R V A (t + 1) ω).1 s).2.2.2) j t =
          randomSet t0 (fun s => V s ω) (fun s => A s ω) j t := by
        unfold randomSet explore
        refine Finset.filter_congr fun s hs => ?_
        have := Finset.mem_Icc.mp hs
        simp only [hp s this.1 this.2]
      simp only [hH, hΦ, Function.comp, betaRandom]
      rw [hRS]
      refine rn_estOn_congr _ _ _ _ _ _ _ _ (fun s hs => ?_)
      have hs' : s ∈ Finset.Icc 1 t := by
        unfold randomSet at hs; exact (Finset.mem_filter.mp hs).1
      have := Finset.mem_Icc.mp hs'
      rw [hp s this.1 this.2]
      exact ⟨rfl, rfl⟩
    have hHm : Measurable H := by
      rw [hHΦ]
      exact hΦm.comp ((rn_measurable_past X R V A hprim.measurable_X hprim.measurable_R
        hprim.coins.measurable_V hprim.coins.measurable_A (t + 1)).prodMk
        ((hprim.coins.measurable_V (t + 1) (by omega)).prodMk
          (hprim.coins.measurable_A (t + 1) (by omega))))
    have hind : IndepFun H (X (t + 1)) P := by
      rw [hHΦ]
      exact (rn_indep_hist P 𝒳 PX ν g β Rmax X R V A hprim (t + 1) (by omega)).comp hΦm
        measurable_fst
    set S : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
      {p | δ < |meanFn ν g (p.2 ⬝ᵥ p.1) - meanFn ν g (p.2 ⬝ᵥ β j)|} with hSdef
    have hSm : MeasurableSet S :=
      measurableSet_lt measurable_const ((hmf.comp (rn_dot measurable_snd measurable_fst)).sub
        (hmf.comp (rn_dot measurable_snd measurable_const))).abs
    set F : (Fin d → ℝ) → (Fin d → ℝ) → ENNReal := fun h x =>
      S.indicator (fun _ => (1 : ENNReal)) (h, x) with hFdef
    have hFm : Measurable (Function.uncurry F) := by
      have : Function.uncurry F = S.indicator (fun _ => (1 : ENNReal)) := by
        funext p; rfl
      rw [this]; exact measurable_const.indicator hSm
    set B : (Fin d → ℝ) → ENNReal := fun h => PX (Prod.mk h ⁻¹' S) with hBdef
    have hBm : Measurable B := measurable_measure_prodMk_left hSm
    have hB : ∀ h, ∫⁻ x, F h x ∂(P.map (X (t + 1))) ≤ B h := by
      intro h
      rw [hprim.law_X (t + 1) (by omega)]
      apply le_of_eq
      have : (fun x => F h x) = (Prod.mk h ⁻¹' S).indicator 1 := by
        funext x; simp [hFdef, Set.indicator]
      rw [this, lintegral_indicator_one (measurable_prodMk_left hSm)]
    have key := indep_lintegral_le P H (X (t + 1)) hHm hXm hind F hFm B hBm hB
    have hL : ∫⁻ ω, F (H ω) (X (t + 1) ω) ∂P = P {ω |
        δ < |meanFn ν g (X (t + 1) ω ⬝ᵥ H ω) - meanFn ν g (X (t + 1) ω ⬝ᵥ β j)|} := by
      have : (fun ω => F (H ω) (X (t + 1) ω)) =
          ((fun ω => (H ω, X (t + 1) ω)) ⁻¹' S).indicator 1 := by
        funext ω; simp [hFdef, Set.indicator]
      rw [this, lintegral_indicator_one ((hHm.prodMk hXm) hSm)]
      rfl
    set Good := {ω | PX {x | δ < |meanFn ν g (x ⬝ᵥ H ω) - meanFn ν g (x ⬝ᵥ β j)|} = 0}
      with hGood
    have hGm : MeasurableSet Good := (hBm.comp hHm) (measurableSet_singleton 0)
    have hR : ∫⁻ ω, B (H ω) ∂P ≤ P Goodᶜ := by
      rw [← lintegral_indicator_one hGm.compl]
      refine lintegral_mono fun ω => ?_
      by_cases hω : ω ∈ Good
      · have : B (H ω) = 0 := hω
        simp [this]
      · rw [Set.indicator_of_mem hω]
        exact prob_le_one
    have hPE := (hL ▸ key).trans hR
    have hacc' : 1 - 2 / ((t : ℝ) + 1) ^ 2 ≤ P.real Good :=
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hacc
    calc P.real {ω | δ < |meanFn ν g (X (t + 1) ω ⬝ᵥ H ω) - meanFn ν g (X (t + 1) ω ⬝ᵥ β j)|}
        ≤ P.real Goodᶜ := ENNReal.toReal_mono (measure_ne_top _ _) hPE
      _ = 1 - P.real Good := by rw [measureReal_compl hGm, probReal_univ]
      _ ≤ 2 / ((t : ℝ) + 1) ^ 2 := by linarith
  have hU : {ω | ∃ j : Fin K,
        δ < |meanFn ν g (X (t + 1) ω ⬝ᵥ betaRandom sel (2 * C0 * K) C5 a X R V A j t ω) -
          meanFn ν g (X (t + 1) ω ⬝ᵥ β j)|} = ⋃ j : Fin K, {ω |
        δ < |meanFn ν g (X (t + 1) ω ⬝ᵥ betaRandom sel (2 * C0 * K) C5 a X R V A j t ω) -
          meanFn ν g (X (t + 1) ω ⬝ᵥ β j)|} := by
    ext ω; simp
  rw [hU]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq; ring

