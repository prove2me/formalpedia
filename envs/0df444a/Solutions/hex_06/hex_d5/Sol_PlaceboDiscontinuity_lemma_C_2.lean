-- Prove2me | solution 1 for PlaceboDiscontinuity.lemma_C_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:21:37.107096+00:00
-- url     : https://prove2.me/submissions/a90183ec-df48-47e3-9d41-51f4af84e83e

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace PDDC
open PlaceboDiscontinuity

lemma map_bind' {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {m : Measure α} {f : α → Measure β} (hf : AEMeasurable f m) {g : β → γ} (hg : Measurable g) :
    (m.bind f).map g = m.bind (fun a => (f a).map g) := by
  ext s hs
  rw [Measure.map_apply hg hs, Measure.bind_apply (hg hs) hf,
    Measure.bind_apply (f := fun a => (f a).map g) hs
      ((Measure.measurable_map g hg).comp_aemeasurable hf)]
  refine lintegral_congr fun a => ?_
  rw [Measure.map_apply hg hs]

variable {𝒵 𝒰 𝒲 Hy Hw Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model 𝒵 𝒰 𝒲 Hy Hw Ha)

/-- the kernel `u ↦ P((Z, η) | D = d, U = u)` -/
noncomputable def kDU (d : ℝ) : Kernel 𝒰 (𝒵 × (Hy × Hw × Ha)) :=
  (M.zGivenDU.comap (fun u => (d, u)) (measurable_const.prodMk measurable_id)) ⊗ₖ
    (M.noise.comap (fun p : 𝒰 × 𝒵 => (d, p.2, p.1)) (by fun_prop))

instance kDU_markov (d : ℝ) : IsMarkovKernel (kDU M d) := by unfold kDU; infer_instance

/-- the kernel `z ↦ P((Z, η) | ...)` at fixed `d, u` -/
lemma aemeas_noise_pair (d : ℝ) (u : 𝒰) (m : Measure 𝒵) :
    AEMeasurable (fun z => (M.noise (d, z, u)).map (fun η => (z, η))) m := by
  have : (fun z => (M.noise (d, z, u)).map (fun η => (z, η))) =
      ⇑(Kernel.id ×ₖ M.noise.comap (fun z : 𝒵 => (d, z, u)) (by fun_prop)) := by
    funext z
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Kernel.comap_apply]
  rw [this]
  exact (Kernel.measurable _).aemeasurable

lemma kDU_apply (d : ℝ) (u : 𝒰) : kDU M d u = M.lawDU d u := by
  ext s hs
  rw [kDU, Kernel.compProd_apply hs, Model.lawDU, Measure.bind_apply hs (aemeas_noise_pair M d u _)]
  simp only [Kernel.comap_apply]
  refine lintegral_congr fun z => ?_
  rw [Measure.map_apply (by fun_prop) hs]

instance lawDU_prob (d : ℝ) (u : 𝒰) : IsProbabilityMeasure (M.lawDU d u) := by
  rw [← kDU_apply]; infer_instance

lemma lawD_eq (d : ℝ) : M.lawD d = M.lawU d ⊗ₘ kDU M d := by
  rw [Measure.compProd_eq_comp_prod, Model.lawD]
  unfold Measure.bind
  congr 2
  funext u
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, kDU_apply, Model.lawDU,
    map_bind' (aemeas_noise_pair M d u _) (by fun_prop)]
  congr 2
  funext z
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

instance lawD_prob (d : ℝ) : IsProbabilityMeasure (M.lawD d) := by
  rw [lawD_eq]; infer_instance

/-! measurability of the observed maps -/

lemma Yof_eq (d : ℝ) (z : 𝒵) (u : 𝒰) (η : Hy × Hw × Ha) :
    M.Yof d z u η = if M.Aof d z u η = 1 then M.Y 1 d z u η.1 else M.Y 0 d z u η.1 := by
  unfold Model.Yof
  rcases M.A_binary d z u η.2.2 with h | h <;> simp [Model.Aof, h]

lemma Wof_eq (d : ℝ) (z : 𝒵) (u : 𝒰) (η : Hy × Hw × Ha) :
    M.Wof d z u η = if M.Aof d z u η = 1 then M.W 1 d z u η.2.1 else M.W 0 d z u η.2.1 := by
  unfold Model.Wof
  rcases M.A_binary d z u η.2.2 with h | h <;> simp [Model.Aof, h]

lemma meas_Aof (d : ℝ) : Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => M.Aof d p.1 p.2.1 p.2.2) :=
  (M.measurable_A d).comp
    (show Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => (p.1, p.2.1, p.2.2.2.2)) by fun_prop)

lemma meas_Yof (d : ℝ) : Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => M.Yof d p.1 p.2.1 p.2.2) := by
  classical
  have h1 := (M.measurable_Y 1 d).comp
    (show Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => (p.1, p.2.1, p.2.2.1)) by fun_prop)
  have h0 := (M.measurable_Y 0 d).comp
    (show Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => (p.1, p.2.1, p.2.2.1)) by fun_prop)
  have hs : MeasurableSet {p : 𝒵 × 𝒰 × (Hy × Hw × Ha) | M.Aof d p.1 p.2.1 p.2.2 = 1} :=
    meas_Aof M d (measurableSet_singleton 1)
  have := @Measurable.ite _ _ _ _ _ _ (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => M.Aof d p.1 p.2.1 p.2.2 = 1) (fun _ => inferInstance) hs h1 h0
  convert this using 1
  funext p
  rw [Yof_eq]; rfl

lemma meas_Wof (d : ℝ) : Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => M.Wof d p.1 p.2.1 p.2.2) := by
  classical
  have h1 := (M.measurable_W 1 d).comp
    (show Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => (p.1, p.2.1, p.2.2.2.1)) by fun_prop)
  have h0 := (M.measurable_W 0 d).comp
    (show Measurable (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => (p.1, p.2.1, p.2.2.2.1)) by fun_prop)
  have hs : MeasurableSet {p : 𝒵 × 𝒰 × (Hy × Hw × Ha) | M.Aof d p.1 p.2.1 p.2.2 = 1} :=
    meas_Aof M d (measurableSet_singleton 1)
  have := @Measurable.ite _ _ _ _ _ _ (fun p : 𝒵 × 𝒰 × (Hy × Hw × Ha) => M.Aof d p.1 p.2.1 p.2.2 = 1) (fun _ => inferInstance) hs h1 h0
  convert this using 1
  funext p
  rw [Wof_eq]; rfl

lemma meas_Wof_u (d : ℝ) (u : 𝒰) : Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => M.Wof d p.1 u p.2) :=
  (meas_Wof M d).comp (show Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => (p.1, u, p.2)) by fun_prop)


lemma ae_lawDU {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε) {d : ℝ}
    (hd : d ∈ Dnbhd M.dstar ε) (u : 𝒰) {P : 𝒵 × (Hy × Hw × Ha) → Prop}
    (hP : MeasurableSet {x | P x}) (h : ∀ z ∈ Zε, ∀ᵐ η ∂(M.noise (d, z, u)), P (z, η)) :
    ∀ᵐ p ∂(M.lawDU d u), P p := by
  rw [← kDU_apply, kDU]
  refine Kernel.ae_compProd_of_ae_ae hP ?_
  simp only [Kernel.comap_apply]
  have hz : ∀ᵐ z ∂(M.zGivenDU (d, u)), z ∈ Zε := by
    rw [ae_iff]; exact hZ.2 d hd u
  filter_upwards [hz] with z hz
  exact h z hz

lemma meas_Yr_u (a d : ℝ) (u : 𝒰) : Measurable (fun y : Hy => M.Yr a d u y) :=
  (M.measurable_Yr a d).comp (show Measurable (fun y : Hy => (u, y)) by fun_prop)

lemma meas_Yof_u (d : ℝ) (u : 𝒰) : Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => M.Yof d p.1 u p.2) :=
  (meas_Yof M d).comp (show Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => (p.1, u, p.2)) by fun_prop)

lemma meas_Aof_u (d : ℝ) (u : 𝒰) : Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => M.Aof d p.1 u p.2) :=
  (meas_Aof M d).comp (show Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => (p.1, u, p.2)) by fun_prop)



lemma tendsto_EYr {ε : ℝ} (h4 : M.Assumption4 ε) (φ : ℝ → ℝ)
    (hφ : ∀ e ∈ Ioo (0 : ℝ) ε, φ e ∈ Dnbhd M.dstar ε) (hφt : Tendsto φ (𝓝[>] 0) (𝓝 M.dstar))
    (hε : 0 < ε) (a : ℝ) (ha : a ∈ ({0, 1} : Set ℝ)) (u : 𝒰) :
    Tendsto (fun e => M.EYr_DU a (φ e) u) (𝓝[>] 0) (𝓝 (M.EYr_DU a M.dstar u)) := by
  have hc := (h4.1 a ha u) M.dstar (Or.inr rfl)
  refine hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hφt, ?_⟩)
  filter_upwards [Ioo_mem_nhdsGT hε] with e he
  exact Or.inl (hφ e he)

/-- pointwise limit of `E[Y | D = φ(e), U = u]` -/

lemma tendsto_plus (d : ℝ) : Tendsto (fun e : ℝ => d + e) (𝓝[>] 0) (𝓝 d) := by
  have : Tendsto (fun e : ℝ => d + e) (𝓝 0) (𝓝 (d + 0)) :=
    (continuous_const.add continuous_id).tendsto 0
  simpa using this.mono_left nhdsWithin_le_nhds

lemma tendsto_minus (d : ℝ) : Tendsto (fun e : ℝ => d - e) (𝓝[>] 0) (𝓝 d) := by
  have : Tendsto (fun e : ℝ => d - e) (𝓝 0) (𝓝 (d - 0)) :=
    (continuous_const.sub continuous_id).tendsto 0
  simpa using this.mono_left nhdsWithin_le_nhds

lemma plus_mem {ε d : ℝ} {e : ℝ} (he : e ∈ Ioo (0 : ℝ) ε) : d + e ∈ Dplus d ε := by
  unfold Dplus; constructor <;> linarith [he.1, he.2]

lemma minus_mem {ε d : ℝ} {e : ℝ} (he : e ∈ Ioo (0 : ℝ) ε) : d - e ∈ Dminus d ε := by
  unfold Dminus; constructor <;> linarith [he.1, he.2]


lemma integrable_Aof (d : ℝ) (u : 𝒰) :
    Integrable (fun p : 𝒵 × (Hy × Hw × Ha) => M.Aof d p.1 u p.2) (M.lawDU d u) := by
  refine Integrable.of_bound (C := 1) (meas_Aof_u M d u).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rcases M.A_binary d p.1 u p.2.2.2 with h | h <;> simp [Model.Aof, h]

lemma decompC {ε : ℝ} {Zε : Set 𝒵} (hZ : M.IsPlaceboSupport ε Zε) (hC2 : M.AssumptionC2 ε Zε)
    (hC3 : M.AssumptionC3 ε) (h4 : M.Assumption4 ε) {d : ℝ} (hd : d ∈ Dnbhd M.dstar ε) (u : 𝒰) :
    M.EY_DU d u = M.EYr_DU 0 d u + M.tau0 * M.EA_DU d u := by
  have hY : ∀ᵐ p ∂(M.lawDU d u), M.Yof d p.1 u p.2 =
      M.Aof d p.1 u p.2 * M.Yr 1 d u p.2.1 + (1 - M.Aof d p.1 u p.2) * M.Yr 0 d u p.2.1 := by
    refine ae_lawDU M hZ hd u ?_ (fun z hz => ?_)
    · have h1 := meas_Aof_u M d u
      have h2 := (meas_Yr_u M 1 d u).comp
        (show Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => p.2.1) by fun_prop)
      have h3 := (meas_Yr_u M 0 d u).comp
        (show Measurable (fun p : 𝒵 × (Hy × Hw × Ha) => p.2.1) by fun_prop)
      exact measurableSet_eq_fun (meas_Yof_u M d u) ((h1.mul h2).add ((measurable_const.sub h1).mul h3))
    · filter_upwards [hC2.2.2.2.1 d hd z hz u 1 (by simp), hC2.2.2.2.1 d hd z hz u 0 (by simp)]
        with η e1 e0
      unfold Model.Yof
      rcases M.A_binary d z u η.2.2 with h | h <;> simp [Model.Aof, h, e1, e0]
  have hT := hC3 d hd u
  have hI0 := h4.2.1 0 (by simp) d (Or.inl hd) u
  unfold Model.EY_DU Model.EYr_DU Model.EA_DU
  rw [← integral_const_mul, ← integral_add hI0 ((integrable_Aof M d u).const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [hY, hT] with p h1 h2
  rw [h1, ← h2]; ring

end PDDC

open PlaceboDiscontinuity

theorem solution {𝒵 𝒰 𝒲 Hy Hw Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model 𝒵 𝒰 𝒲 Hy Hw Ha) (ε : ℝ) (hε : 0 < ε)
    (Zε : Set 𝒵) (hZ : M.IsPlaceboSupport ε Zε) (hC1 : M.AssumptionC1) (hC2 : M.AssumptionC2 ε Zε)
    (hC3 : M.AssumptionC3 ε) (h4 : M.Assumption4 ε) :
    (∀ u, ∃ L, Tendsto (fun e => M.EY_DU (M.dstar + e) u - M.EY_DU (M.dstar - e) u)
      (𝓝[>] 0) (𝓝 L)) ∧
    ((∫ u, M.jumpA_U u ∂(M.lawU M.dstar)) ≠ 0 →
      M.tau0 = (∫ u, M.jumpY_U u ∂(M.lawU M.dstar)) / ∫ u, M.jumpA_U u ∂(M.lawU M.dstar)) := by
  have key : ∀ u, Tendsto (fun e => M.EY_DU (M.dstar + e) u - M.EY_DU (M.dstar - e) u)
      (𝓝[>] 0) (𝓝 (M.tau0 * M.jumpA_U u)) := by
    intro u
    obtain ⟨⟨am, ham⟩, ap, hap⟩ := hC1 u
    have hj : M.jumpA_U u = ap - am := (hap.sub ham).limUnder_eq
    have hφp : ∀ e ∈ Ioo (0 : ℝ) ε, M.dstar + e ∈ Dnbhd M.dstar ε :=
      fun e he => Or.inr (PDDC.plus_mem he)
    have hφm : ∀ e ∈ Ioo (0 : ℝ) ε, M.dstar - e ∈ Dnbhd M.dstar ε :=
      fun e he => Or.inl (PDDC.minus_mem he)
    have Tp := PDDC.tendsto_EYr M h4 _ hφp (PDDC.tendsto_plus _) hε 0 (by simp) u
    have Tm := PDDC.tendsto_EYr M h4 _ hφm (PDDC.tendsto_minus _) hε 0 (by simp) u
    have T := (Tp.add (hap.const_mul M.tau0)).sub (Tm.add (ham.const_mul M.tau0))
    rw [hj]
    convert T.congr' ?_ using 2
    · ring
    · filter_upwards [Ioo_mem_nhdsGT hε] with e he
      rw [PDDC.decompC M hZ hC2 hC3 h4 (hφp e he), PDDC.decompC M hZ hC2 hC3 h4 (hφm e he)]
  refine ⟨fun u => ⟨_, key u⟩, fun hne => ?_⟩
  have hY : (fun u => M.jumpY_U u) = fun u => M.tau0 * M.jumpA_U u := by
    funext u; exact (key u).limUnder_eq
  rw [hY, integral_const_mul]
  field_simp
