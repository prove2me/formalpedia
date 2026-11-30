-- Prove2me | solution 1 for IncoherentPurity.Adaptive.rejection_simulation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:45:40.054547+00:00
-- url     : https://prove2.me/submissions/29fa2bc8-e305-4af6-ae2c-e457d404da6d

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

/-- Deterministic sign machine: state after reading the signs of the first `j` responses. -/
def aux_rs_run {Sd X : Type*} (init : Sd → X) (tr : X → Bool → X) (s : Sd) (z : ℕ → ℝ) :
    ℕ → X
  | 0 => init s
  | j+1 => tr (aux_rs_run init tr s z j) (decide (0 ≤ z j))

/-- One-step transition operator of the sign machine at parameter `θ`. -/
def aux_rs_Mop {X : Type*} {D : ℕ} (q : X → Vec D) (tr : X → Bool → X) (θ : Vec D)
    (g : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (cdf (gaussianReal 0 1) (dot (q x) θ)) * g (tr x true) +
  ENNReal.ofReal (1 - cdf (gaussianReal 0 1) (dot (q x) θ)) * g (tr x false)


theorem aux_rsA_run_congr {Sd X : Type*} (init : Sd → X) (tr : X → Bool → X) (s : Sd)
    (z w : ℕ → ℝ) (j : ℕ) (h : ∀ i < j, z i = w i) :
    aux_rs_run init tr s z j = aux_rs_run init tr s w j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [aux_rs_run]
    rw [ih (fun i hi => h i (by omega)), h j (by omega)]

theorem aux_rsA_run_prefix {Sd X : Type*} (init : Sd → X) (tr : X → Bool → X) (s : Sd)
    {n : ℕ} (y : Fin n → ℝ) (j k : ℕ) (hjk : j ≤ k) :
    aux_rs_run init tr s (responsePrefix y k) j = aux_rs_run init tr s (responsePrefix y j) j := by
  apply aux_rsA_run_congr
  intro i hi
  unfold responsePrefix
  by_cases h : i < n
  · simp only [dif_pos h, if_pos hi, if_pos (lt_of_lt_of_le hi hjk)]
  · simp only [dif_neg h]

theorem aux_rsA_prefix_snoc {N : ℕ} (y : Fin N → ℝ) (a : ℝ) (j : ℕ) (hj : j ≤ N) :
    responsePrefix (Fin.snoc y a : Fin (N+1) → ℝ) j = responsePrefix y j := by
  funext i
  unfold responsePrefix
  by_cases hij : i < j
  · have hiN : i < N := lt_of_lt_of_le hij hj
    have hiN1 : i < N + 1 := by omega
    rw [dif_pos hiN1, dif_pos hiN, if_pos hij, if_pos hij]
    have : (⟨i, hiN1⟩ : Fin (N+1)) = Fin.castSucc ⟨i, hiN⟩ := rfl
    rw [this, Fin.snoc_castSucc]
  · by_cases h1 : i < N + 1
    · rw [dif_pos h1, if_neg hij]
      by_cases h2 : i < N
      · rw [dif_pos h2, if_neg hij]
      · rw [dif_neg h2]
    · have h2 : ¬ i < N := by omega
      rw [dif_neg h1, dif_neg h2]

@[fun_prop]
theorem aux_rsA_measurable_prefix {N : ℕ} (j : ℕ) :
    Measurable (fun y : Fin N → ℝ => responsePrefix y j) := by
  refine measurable_pi_lambda _ fun i => ?_
  unfold responsePrefix
  by_cases h1 : i < N
  · simp only [dif_pos h1]
    by_cases h2 : i < j
    · simp only [if_pos h2]; exact measurable_pi_apply _
    · simp only [if_neg h2]; exact measurable_const
  · simp only [dif_neg h1]; exact measurable_const

theorem aux_rsA_gauss_term_meas (g : ℕ → (ℕ → ℝ) → ℝ) (hg : ∀ j, Measurable (g j)) (N : ℕ)
    (j : Fin N) : Measurable (fun z : Fin N → ℝ =>
      ENNReal.ofReal (gaussianPDFReal (g j (responsePrefix z j)) 1 (z j))) := by
  have h1 : Measurable (fun z : Fin N → ℝ => g j (responsePrefix z j)) :=
    (hg (j : ℕ)).comp (aux_rsA_measurable_prefix (j : ℕ))
  have hgj : Measurable (g j) := hg j
  simp only [gaussianPDFReal_def]
  fun_prop

theorem aux_rsA_gauss_half (m : ℝ) :
    gaussianReal m 1 (Set.Ici 0) = ENNReal.ofReal (cdf (gaussianReal 0 1) m) := by
  have h := gaussianReal_map_const_sub (μ := 0) (v := 1) m
  rw [sub_zero] at h
  rw [ofReal_cdf, ← h, Measure.map_apply (by fun_prop) measurableSet_Ici]
  congr 1
  ext x
  simp

theorem aux_rsA_split (m : ℝ) (G : Bool → ℝ≥0∞) :
    ∫⁻ a, ENNReal.ofReal (gaussianPDFReal m 1 a) * G (decide (0 ≤ a)) =
      ENNReal.ofReal (cdf (gaussianReal 0 1) m) * G true +
      ENNReal.ofReal (1 - cdf (gaussianReal 0 1) m) * G false := by
  rw [← lintegral_add_compl _ (measurableSet_Ici (a := (0:ℝ)))]
  have h1 : ∫⁻ a in Set.Ici 0, ENNReal.ofReal (gaussianPDFReal m 1 a) * G (decide (0 ≤ a)) =
      ∫⁻ a in Set.Ici 0, ENNReal.ofReal (gaussianPDFReal m 1 a) * G true := by
    refine setLIntegral_congr_fun measurableSet_Ici (fun a ha => ?_)
    simp only [Set.mem_Ici] at ha
    simp [ha]
  have h2 : ∫⁻ a in (Set.Ici 0)ᶜ, ENNReal.ofReal (gaussianPDFReal m 1 a) * G (decide (0 ≤ a)) =
      ∫⁻ a in (Set.Ici 0)ᶜ, ENNReal.ofReal (gaussianPDFReal m 1 a) * G false := by
    refine setLIntegral_congr_fun measurableSet_Ici.compl (fun a ha => ?_)
    simp only [Set.mem_compl_iff, Set.mem_Ici] at ha
    simp [ha]
  have hpdf : Measurable fun a => ENNReal.ofReal (gaussianPDFReal m 1 a) := by
    simp only [gaussianPDFReal_def]; fun_prop
  rw [h1, h2, lintegral_mul_const _ hpdf, lintegral_mul_const _ hpdf]
  have e1 : ∫⁻ a in Set.Ici 0, ENNReal.ofReal (gaussianPDFReal m 1 a) =
      gaussianReal m 1 (Set.Ici 0) := by
    rw [gaussianReal_apply _ one_ne_zero]; rfl
  have e2 : ∫⁻ a in (Set.Ici 0)ᶜ, ENNReal.ofReal (gaussianPDFReal m 1 a) =
      gaussianReal m 1 (Set.Ici 0)ᶜ := by
    rw [gaussianReal_apply _ one_ne_zero]; rfl
  rw [e1, e2, prob_compl_eq_one_sub measurableSet_Ici, aux_rsA_gauss_half,
    ENNReal.ofReal_sub _ (cdf_nonneg _ _), ENNReal.ofReal_one]

theorem aux_rs_measurable_run {Sd X : Type*} [MeasurableSpace Sd] [MeasurableSpace X]
    (init : Sd → X) (hinit : Measurable init) (tr : X → Bool → X)
    (htr : ∀ b, Measurable (fun x => tr x b)) (j : ℕ) :
    Measurable (fun p : Sd × (ℕ → ℝ) => aux_rs_run init tr p.1 p.2 j) := by
  induction j with
  | zero => exact hinit.comp measurable_fst
  | succ j ih =>
    simp only [aux_rs_run]
    have hset : MeasurableSet {p : Sd × (ℕ → ℝ) | 0 ≤ p.2 j} :=
      measurableSet_le measurable_const ((measurable_pi_apply j).comp measurable_snd)
    have : (fun p : Sd × (ℕ → ℝ) => tr (aux_rs_run init tr p.1 p.2 j) (decide (0 ≤ p.2 j))) =
        fun p => if 0 ≤ p.2 j then tr (aux_rs_run init tr p.1 p.2 j) true
          else tr (aux_rs_run init tr p.1 p.2 j) false := by
      funext p; by_cases h : 0 ≤ p.2 j <;> simp [h]
    rw [this]
    exact Measurable.ite hset ((htr true).comp ih) ((htr false).comp ih)

theorem aux_rs_measurable_Mop {X : Type*} [MeasurableSpace X] {D : ℕ} (q : X → Vec D)
    (hq : Measurable q) (tr : X → Bool → X) (htr : ∀ b, Measurable (fun x => tr x b))
    (θ : Vec D) (g : X → ℝ≥0∞) (hg : Measurable g) : Measurable (aux_rs_Mop q tr θ g) := by
  have hd : Measurable (fun x => dot (q x) θ) := by
    unfold dot
    exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hq).mul measurable_const
  have hc : Measurable (fun x => cdf (gaussianReal 0 1) (dot (q x) θ)) :=
    (monotone_cdf (gaussianReal 0 1)).measurable.comp hd
  unfold aux_rs_Mop
  exact ((ENNReal.measurable_ofReal.comp hc).mul (hg.comp (htr true))).add
    ((ENNReal.measurable_ofReal.comp (measurable_const.sub hc)).mul (hg.comp (htr false)))

theorem aux_rsA_inner {Sd X : Type*} [MeasurableSpace X] {D : ℕ} (init : Sd → X)
    (q : X → Vec D) (hq : Measurable q) (tr : X → Bool → X)
    (htr : ∀ b, Measurable (fun x => tr x b)) (θ : Vec D) (s : Sd)
    (hrun : ∀ j, Measurable (fun z : ℕ → ℝ => aux_rs_run init tr s z j)) :
    ∀ (N : ℕ) (g : X → ℝ≥0∞), Measurable g →
      ∫⁻ y : Fin N → ℝ, (∏ j : Fin N, ENNReal.ofReal (gaussianPDFReal
        (dot (q (aux_rs_run init tr s (responsePrefix y j) j)) θ) 1 (y j))) *
        g (aux_rs_run init tr s (responsePrefix y N) N) =
      ((aux_rs_Mop q tr θ)^[N] g) (init s) := by
  have hdq : ∀ j : ℕ, Measurable (fun p : ℕ → ℝ => dot (q (aux_rs_run init tr s p j)) θ) := by
    intro j
    unfold dot
    exact Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp hq).comp (hrun j)).mul measurable_const
  intro N
  induction N with
  | zero =>
    intro g hg
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, aux_rs_run,
      Function.iterate_zero_apply, lintegral_const]
    rw [show (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 from Measure.pi_empty_univ _, mul_one]
  | succ N ih =>
    intro g hg
    rw [Function.iterate_succ_apply, ← ih _ (aux_rs_measurable_Mop q hq tr htr θ g hg)]
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (N+1) => ℝ) (Fin.last N)).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hvol : (volume : Measure (ℝ × (Fin N → ℝ))) = (volume : Measure ℝ).prod volume := rfl
    rw [hvol]
    have hF : Measurable (fun z : Fin (N+1) → ℝ => (∏ j : Fin (N+1), ENNReal.ofReal
        (gaussianPDFReal (dot (q (aux_rs_run init tr s (responsePrefix z j) j)) θ) 1 (z j))) *
        g (aux_rs_run init tr s (responsePrefix z (N+1)) (N+1))) := by
      refine (Finset.measurable_prod _ fun j _ => aux_rsA_gauss_term_meas _ hdq (N+1) j).mul ?_
      exact hg.comp ((hrun (N+1)).comp (aux_rsA_measurable_prefix (N+1)))
    have hsw := lintegral_prod_symm' (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin N → ℝ)))
      _ (hF.comp (MeasurableEquiv.measurable (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (N+1) => ℝ) (Fin.last N)).symm))
    simp only [Function.comp_def] at hsw
    rw [hsw]
    refine lintegral_congr fun y => ?_
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_last']
    have hlast : ∀ a : ℝ, aux_rs_run init tr s (responsePrefix (Fin.snoc y a : Fin (N+1) → ℝ)
        (N+1)) (N+1) = tr (aux_rs_run init tr s (responsePrefix y N) N) (decide (0 ≤ a)) := by
      intro a
      simp only [aux_rs_run]
      rw [aux_rsA_run_prefix init tr s _ N (N+1) (Nat.le_succ N), aux_rsA_prefix_snoc y a N le_rfl]
      congr 2
      simp only [responsePrefix, dif_pos (Nat.lt_succ_self N), if_pos (Nat.lt_succ_self N)]
      rw [show (⟨N, Nat.lt_succ_self N⟩ : Fin (N+1)) = Fin.last N from rfl, Fin.snoc_last]
    simp_rw [hlast]
    simp_rw [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
      Fin.val_last]
    have hpre : ∀ (a : ℝ) (j : Fin N), responsePrefix (Fin.snoc y a : Fin (N+1) → ℝ) (j : ℕ) =
        responsePrefix y j := fun a j => aux_rsA_prefix_snoc y a j (le_of_lt j.isLt)
    have hpreN : ∀ a : ℝ, responsePrefix (Fin.snoc y a : Fin (N+1) → ℝ) N = responsePrefix y N :=
      fun a => aux_rsA_prefix_snoc y a N le_rfl
    simp_rw [hpre, hpreN, mul_assoc]
    rw [lintegral_const_mul' _ _ (by
      exact (ENNReal.prod_lt_top fun j _ => ENNReal.ofReal_lt_top).ne)]
    congr 1
    exact aux_rsA_split _ (fun b => g (tr (aux_rs_run init tr s (responsePrefix y N) N) b))

/-- Law of the sign machine driven by Gaussian responses. -/
theorem aux_rs_lawA {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {X : Type*} [MeasurableSpace X]
    (S : QueryPolicy D Ω) (init : S.Seed → X) (hinit : Measurable init) (q : X → Vec D)
    (hq : Measurable q) (tr : X → Bool → X) (htr : ∀ b, Measurable (fun x => tr x b))
    (hS : ∀ j s z, S.query j (s, z) = q (aux_rs_run init tr s z j)) (θ : Vec D) (N : ℕ)
    (g : X → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g (aux_rs_run init tr x.1 (responsePrefix x.2 N) N) ∂(queryLawAt S N θ) =
      ∫⁻ s, ((aux_rs_Mop q tr θ)^[N] g) (init s) ∂S.seedLaw := by
  have := S.seed_probability
  have hq' : ∀ j : ℕ, Measurable (fun h : S.Seed × (ℕ → ℝ) => dot (S.query j h) θ) := by
    intro j
    unfold dot
    exact Finset.measurable_sum _ fun i _ => (S.measurable_query j i).mul measurable_const
  have hden : Measurable (fun h : S.Seed × (Fin N → ℝ) =>
      ENNReal.ofReal (conditionalDensity S N θ h)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold conditionalDensity
    refine Finset.measurable_prod _ fun j _ => ?_
    have h1 : Measurable (fun h : S.Seed × (Fin N → ℝ) =>
        dot (S.query j (h.1, responsePrefix h.2 j)) θ) :=
      (hq' j).comp (measurable_fst.prodMk ((aux_rsA_measurable_prefix (j : ℕ)).comp measurable_snd))
    have h2 : Measurable (fun h : S.Seed × (Fin N → ℝ) => h.2 j) :=
      (measurable_pi_apply j).comp measurable_snd
    simp only [gaussianPDFReal_def]
    fun_prop
  have hG : Measurable (fun x : S.Seed × (Fin N → ℝ) =>
      g (aux_rs_run init tr x.1 (responsePrefix x.2 N) N)) :=
    hg.comp ((aux_rs_measurable_run init hinit tr htr N).comp
      (measurable_fst.prodMk ((aux_rsA_measurable_prefix N).comp measurable_snd)))
  rw [queryLawAt, lintegral_withDensity_eq_lintegral_mul _ hden hG,
    lintegral_prod _ (hden.mul hG).aemeasurable]
  refine lintegral_congr fun s => ?_
  have hrun : ∀ j, Measurable (fun z : ℕ → ℝ => aux_rs_run init tr s z j) := fun j =>
    (aux_rs_measurable_run init hinit tr htr j).comp measurable_prodMk_left
  rw [← aux_rsA_inner init q hq tr htr θ s hrun N g hg]
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply, conditionalDensity, hS]
  rw [ENNReal.ofReal_prod_of_nonneg fun j _ => gaussianPDFReal_nonneg _ _ _]

/-- Weight of one input coin with value `b` when the coin has bias `p`. -/
def aux_rs_w (p : ℝ) (b : Bool) : ℝ≥0∞ := if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)

/-- After having read the coins `γ`, the factory stops with `true` (value `vT`), with `false`
(value `vF`), or continues (value `f ⟨ℓ, γ⟩`). -/
def aux_rs_res (F : CoinFactory) (σ : F.Seed) (vT vF : ℝ≥0∞)
    (f : (Σ ℓ : ℕ, Fin ℓ → Bool) → ℝ≥0∞) (ℓ : ℕ) (γ : Fin ℓ → Bool) : ℝ≥0∞ :=
  Sum.elim (fun _ => f ⟨ℓ, γ⟩) (fun b => if b then vT else vF) (F.decision ℓ (σ, γ))

/-- Dynamic-programming operator of the factory: one more coin costs `ρ0`. -/
def aux_rs_Op (F : CoinFactory) (σ : F.Seed) (p : ℝ) (ρ0 vT vF : ℝ≥0∞)
    (f : (Σ ℓ : ℕ, Fin ℓ → Bool) → ℝ≥0∞) (x : Σ ℓ : ℕ, Fin ℓ → Bool) : ℝ≥0∞ :=
  ρ0 + (aux_rs_w p true * aux_rs_res F σ vT vF f (x.1+1) (Fin.snoc x.2 true) +
    aux_rs_w p false * aux_rs_res F σ vT vF f (x.1+1) (Fin.snoc x.2 false))

/-- Value of a running factory (least fixed point of `aux_rs_Op`). -/
def aux_rs_FV (F : CoinFactory) (σ : F.Seed) (p : ℝ) (ρ0 vT vF : ℝ≥0∞) :
    (Σ ℓ : ℕ, Fin ℓ → Bool) → ℝ≥0∞ :=
  ⨆ j : ℕ, (aux_rs_Op F σ p ρ0 vT vF)^[j] 0

/-- Value of the factory at its start (before any coin). -/
def aux_rs_FStart (F : CoinFactory) (σ : F.Seed) (p : ℝ) (ρ0 vT vF : ℝ≥0∞) : ℝ≥0∞ :=
  aux_rs_res F σ vT vF (aux_rs_FV F σ p ρ0 vT vF) 0 Fin.elim0

/-- The factory has not stopped after reading `i` coins. -/
def aux_rs_live (F : CoinFactory) (i : ℕ) (h : F.Seed × (Fin i → Bool)) : Prop :=
  ∀ j (hj : j ≤ i), F.decision j (h.1, fun k => h.2 ⟨k, lt_of_lt_of_le k.isLt hj⟩) = Sum.inl ()

/-- Expected number of coins read (tail-sum form). -/
def aux_rs_EC (F : CoinFactory) (p : ℝ) : ℝ≥0∞ :=
  ∑' i : ℕ, (F.seedLaw.prod (Measure.pi fun _ : Fin i => coinLaw p)) {h | aux_rs_live F i h}


/-! ### Auxiliary lemmas -/

instance aux_rsF_msc {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] :
    MeasurableSingletonClass (α ⊕ β) :=
  ⟨fun x => by
    cases x with
    | inl a => rw [← Set.image_singleton]; exact (measurableSet_singleton a).inl_image
    | inr b => rw [← Set.image_singleton]; exact (measurableSet_singleton b).inr_image⟩

instance aux_rsF_coinFin (p : ℝ) : IsFiniteMeasure (coinLaw p) :=
  ⟨by simp [coinLaw, ENNReal.add_lt_top]⟩

theorem aux_rsF_res_iSup (F : CoinFactory) (σ : F.Seed) (vT vF : ℝ≥0∞)
    (g : ℕ → (Σ ℓ : ℕ, Fin ℓ → Bool) → ℝ≥0∞) (ℓ : ℕ) (γ : Fin ℓ → Bool) :
    aux_rs_res F σ vT vF (⨆ j, g j) ℓ γ = ⨆ j, aux_rs_res F σ vT vF (g j) ℓ γ := by
  unfold aux_rs_res
  cases F.decision ℓ (σ, γ) with
  | inl u => simp [iSup_apply]
  | inr b => simp

theorem aux_rsF_res_mono (F : CoinFactory) (σ : F.Seed) (vT vF : ℝ≥0∞)
    {f g : (Σ ℓ : ℕ, Fin ℓ → Bool) → ℝ≥0∞} (h : f ≤ g) (ℓ : ℕ) (γ : Fin ℓ → Bool) :
    aux_rs_res F σ vT vF f ℓ γ ≤ aux_rs_res F σ vT vF g ℓ γ := by
  unfold aux_rs_res
  cases F.decision ℓ (σ, γ) with
  | inl u => exact h _
  | inr b => exact le_rfl

theorem aux_rsF_Op_mono (F : CoinFactory) (σ : F.Seed) (p : ℝ) (ρ0 vT vF : ℝ≥0∞) :
    Monotone (aux_rs_Op F σ p ρ0 vT vF) := by
  intro f g h x
  unfold aux_rs_Op
  gcongr <;> exact aux_rsF_res_mono F σ vT vF h _ _

theorem aux_rsF_Op_iSup (F : CoinFactory) (σ : F.Seed) (p : ℝ) (ρ0 vT vF : ℝ≥0∞)
    (g : ℕ → (Σ ℓ : ℕ, Fin ℓ → Bool) → ℝ≥0∞) (hg : Monotone g) :
    aux_rs_Op F σ p ρ0 vT vF (⨆ j, g j) = ⨆ j, aux_rs_Op F σ p ρ0 vT vF (g j) := by
  funext x
  simp only [aux_rs_Op, iSup_apply, aux_rsF_res_iSup, ENNReal.mul_iSup]
  rw [ENNReal.iSup_add_iSup_of_monotone, ENNReal.add_iSup]
  · intro a b hab
    dsimp only
    gcongr
    exact aux_rsF_res_mono F σ vT vF (hg hab) _ _
  · intro a b hab
    dsimp only
    gcongr
    exact aux_rsF_res_mono F σ vT vF (hg hab) _ _

/-! Measurability -/

theorem aux_rsF_res_meas {α : Type*} [MeasurableSpace α] (F : CoinFactory) (s : α → F.Seed)
    (hs : Measurable s) (vT vF : α → ℝ≥0∞) (hT : Measurable vT) (hF : Measurable vF)
    (G : α → (Σ ℓ : ℕ, Fin ℓ → Bool) → ℝ≥0∞) (hG : ∀ y, Measurable fun a => G a y)
    (ℓ : ℕ) (γ : Fin ℓ → Bool) :
    Measurable fun a => aux_rs_res F (s a) (vT a) (vF a) (G a) ℓ γ := by
  have hd : Measurable fun a => F.decision ℓ (s a, γ) :=
    (F.measurable_decision ℓ).comp (hs.prodMk measurable_const)
  have : (fun a => aux_rs_res F (s a) (vT a) (vF a) (G a) ℓ γ) = fun a =>
      if F.decision ℓ (s a, γ) = Sum.inl () then G a ⟨ℓ, γ⟩
      else if F.decision ℓ (s a, γ) = Sum.inr true then vT a else vF a := by
    funext a
    unfold aux_rs_res
    rcases F.decision ℓ (s a, γ) with ⟨⟩ | b
    · simp
    · cases b <;> simp
  rw [this]
  exact Measurable.ite (hd (measurableSet_singleton _)) (hG _)
    (Measurable.ite (hd (measurableSet_singleton _)) hT hF)

theorem aux_rsF_iter_meas (F : CoinFactory) (ρ0 : ℝ≥0∞) (j : ℕ) (x : Σ ℓ : ℕ, Fin ℓ → Bool) :
    Measurable fun z : F.Seed × ℝ × ℝ≥0∞ × ℝ≥0∞ =>
      (aux_rs_Op F z.1 z.2.1 ρ0 z.2.2.1 z.2.2.2)^[j] 0 x := by
  induction j generalizing x with
  | zero => exact measurable_const
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    unfold aux_rs_Op
    have hw : ∀ b, Measurable fun z : F.Seed × ℝ × ℝ≥0∞ × ℝ≥0∞ => aux_rs_w z.2.1 b := by
      intro b
      cases b
      · simp only [aux_rs_w, Bool.false_eq_true, ↓reduceIte]
        exact ENNReal.measurable_ofReal.comp (measurable_const.sub (measurable_fst.comp measurable_snd))
      · simp only [aux_rs_w, ↓reduceIte]
        exact ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_snd)
    have hr : ∀ b, Measurable fun z : F.Seed × ℝ × ℝ≥0∞ × ℝ≥0∞ =>
        aux_rs_res F z.1 z.2.2.1 z.2.2.2 ((aux_rs_Op F z.1 z.2.1 ρ0 z.2.2.1 z.2.2.2)^[j] 0)
          (x.1 + 1) (Fin.snoc x.2 b) := fun b =>
      aux_rsF_res_meas (α := F.Seed × ℝ × ℝ≥0∞ × ℝ≥0∞) F (fun z => z.1) measurable_fst (fun z => z.2.2.1)
        (fun z => z.2.2.2) (measurable_fst.comp (measurable_snd.comp measurable_snd))
        (measurable_snd.comp (measurable_snd.comp measurable_snd)) _ ih _ _
    exact measurable_const.add (((hw true).mul (hr true)).add ((hw false).mul (hr false)))

/-! Explicit formula -/

def aux_rsF_W (p : ℝ) {k : ℕ} (δ : Fin k → Bool) : ℝ≥0∞ := ∏ i, aux_rs_w p (δ i)

open Classical in
def aux_rsF_Q (F : CoinFactory) (p : ℝ) {k : ℕ} (A : Set (F.Seed × (Fin k → Bool)))
    (σ : F.Seed) : ℝ≥0∞ :=
  ∑ δ : Fin k → Bool, if (σ, δ) ∈ A then aux_rsF_W p δ else 0

open Classical in
def aux_rsF_R (F : CoinFactory) (σ : F.Seed) (p : ℝ) (j : ℕ)
    (f : (Σ ℓ : ℕ, Fin ℓ → Bool) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ δ : Fin j → Bool, if aux_rs_live F j (σ, δ) then aux_rsF_W p δ * f ⟨j, δ⟩ else 0

def aux_rsF_T (F : CoinFactory) (σ : F.Seed) (p : ℝ) (vT vF : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  aux_rsF_Q F p {h : F.Seed × (Fin k → Bool) | stopsAt F k true h} σ * vT +
    aux_rsF_Q F p {h : F.Seed × (Fin k → Bool) | stopsAt F k false h} σ * vF

theorem aux_rsF_W_snoc (p : ℝ) {j : ℕ} (δ : Fin j → Bool) (c : Bool) :
    aux_rsF_W p (Fin.snoc δ c : Fin (j+1) → Bool) = aux_rsF_W p δ * aux_rs_w p c := by
  simp [aux_rsF_W, Fin.prod_univ_castSucc]

theorem aux_rsF_snoc_apply {j : ℕ} (δ : Fin j → Bool) (c : Bool) (k : ℕ) (hk : k < j+1)
    (hk' : k < j) : (Fin.snoc δ c : Fin (j+1) → Bool) ⟨k, hk⟩ = δ ⟨k, hk'⟩ := by
  simp [Fin.snoc, hk']

theorem aux_rsF_live_snoc (F : CoinFactory) (σ : F.Seed) {j : ℕ} (δ : Fin j → Bool) (c : Bool) :
    aux_rs_live F (j+1) (σ, Fin.snoc δ c) ↔
      aux_rs_live F j (σ, δ) ∧ F.decision (j+1) (σ, Fin.snoc δ c) = Sum.inl () := by
  unfold aux_rs_live
  constructor
  · intro h
    refine ⟨fun m hm => ?_, h (j+1) le_rfl⟩
    convert h m (by omega) using 3
    funext k
    exact (aux_rsF_snoc_apply δ c k _ _).symm
  · rintro ⟨h1, h2⟩ m hm
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · convert h1 m (by omega) using 3
      funext k
      exact aux_rsF_snoc_apply δ c k _ _
    · exact h2

theorem aux_rsF_stops_snoc (F : CoinFactory) (σ : F.Seed) {j : ℕ} (δ : Fin j → Bool) (c : Bool)
    (b : Bool) :
    stopsAt F (j+1) b (σ, Fin.snoc δ c) ↔
      aux_rs_live F j (σ, δ) ∧ F.decision (j+1) (σ, Fin.snoc δ c) = Sum.inr b := by
  unfold aux_rs_live stopsAt
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun m hm => ?_, h1⟩
    convert h2 m (by omega) using 3
    funext k
    exact (aux_rsF_snoc_apply δ c k _ _).symm
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun m hm => ?_⟩
    convert h1 m (by omega) using 3
    funext k
    exact aux_rsF_snoc_apply δ c k _ _

theorem aux_rsF_elim0 (g : Fin 0 → Bool) : g = Fin.elim0 := funext fun i => i.elim0

theorem aux_rsF_live_zero (F : CoinFactory) (σ : F.Seed) (g : Fin 0 → Bool) :
    aux_rs_live F 0 (σ, g) ↔ F.decision 0 (σ, Fin.elim0) = Sum.inl () := by
  unfold aux_rs_live
  constructor
  · intro h
    convert h 0 le_rfl using 3
  · intro h m hm
    obtain rfl : m = 0 := by omega
    convert h using 3

theorem aux_rsF_stops_zero (F : CoinFactory) (σ : F.Seed) (g : Fin 0 → Bool) (b : Bool) :
    stopsAt F 0 b (σ, g) ↔ F.decision 0 (σ, Fin.elim0) = Sum.inr b := by
  unfold stopsAt
  rw [aux_rsF_elim0 g]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, fun j hj => absurd hj (Nat.not_lt_zero _)⟩

theorem aux_rsF_base (F : CoinFactory) (σ : F.Seed) (p : ℝ) (vT vF : ℝ≥0∞)
    (f : (Σ ℓ : ℕ, Fin ℓ → Bool) → ℝ≥0∞) :
    aux_rs_res F σ vT vF f 0 Fin.elim0 = aux_rsF_T F σ p vT vF 0 + aux_rsF_R F σ p 0 f := by
  have hW : aux_rsF_W p (Fin.elim0 : Fin 0 → Bool) = 1 := by simp [aux_rsF_W]
  simp only [aux_rsF_T, aux_rsF_Q, aux_rsF_R, Fintype.sum_subsingleton _ (Fin.elim0 : Fin 0 → Bool),
    Set.mem_ofPred_eq, aux_rsF_stops_zero, aux_rsF_live_zero, hW]
  unfold aux_rs_res
  rcases F.decision 0 (σ, Fin.elim0) with ⟨⟩ | b
  · simp
  · cases b <;> simp

theorem aux_rsF_R_Op (F : CoinFactory) (σ : F.Seed) (p : ℝ) (ρ0 vT vF : ℝ≥0∞) (j : ℕ)
    (f : (Σ ℓ : ℕ, Fin ℓ → Bool) → ℝ≥0∞) :
    aux_rsF_R F σ p j (aux_rs_Op F σ p ρ0 vT vF f) =
      ρ0 * aux_rsF_Q F p {h | aux_rs_live F j h} σ + aux_rsF_T F σ p vT vF (j+1) +
        aux_rsF_R F σ p (j+1) f := by
  classical
  set H : (Fin (j+1) → Bool) → ℝ≥0∞ := fun γ =>
    (if aux_rs_live F (j+1) (σ, γ) then aux_rsF_W p γ * f ⟨j+1, γ⟩ else 0) +
      ((if stopsAt F (j+1) true (σ, γ) then aux_rsF_W p γ else 0) * vT +
        (if stopsAt F (j+1) false (σ, γ) then aux_rsF_W p γ else 0) * vF) with hH
  have hstep : ∀ (δ : Fin j → Bool) (c : Bool),
      (if aux_rs_live F j (σ, δ) then aux_rsF_W p δ * (aux_rs_w p c *
        aux_rs_res F σ vT vF f (j+1) (Fin.snoc δ c)) else 0) = H (Fin.snoc δ c) := by
    intro δ c
    simp only [hH, aux_rsF_live_snoc, aux_rsF_stops_snoc, aux_rsF_W_snoc]
    by_cases hl : aux_rs_live F j (σ, δ)
    · simp only [hl, true_and, if_true]
      unfold aux_rs_res
      rcases F.decision (j+1) (σ, Fin.snoc δ c) with ⟨⟩ | b
      · simp [mul_assoc]
      · cases b <;> simp [mul_assoc]
    · simp [hl]
  have hsum : ∑ δ : Fin j → Bool, ∑ c : Bool, H (Fin.snoc δ c) = ∑ γ, H γ := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.snocEquiv fun _ => Bool) _ _ (fun _ => rfl)
  have hR : aux_rsF_R F σ p j (aux_rs_Op F σ p ρ0 vT vF f) =
      ρ0 * aux_rsF_Q F p {h | aux_rs_live F j h} σ +
        ∑ δ : Fin j → Bool, ∑ c : Bool, H (Fin.snoc δ c) := by
    simp only [← hstep]
    unfold aux_rsF_R aux_rsF_Q
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun δ _ => ?_
    simp only [Set.mem_ofPred_eq, Fintype.sum_bool]
    split_ifs
    · simp only [aux_rs_Op]; ring
    · simp
  rw [hR, hsum, add_assoc]
  congr 1
  simp only [hH, Finset.sum_add_distrib, aux_rsF_T, aux_rsF_Q, aux_rsF_R, Finset.sum_mul,
    Set.mem_ofPred_eq]
  ring

theorem aux_rsF_expl (F : CoinFactory) (σ : F.Seed) (p : ℝ) (ρ0 vT vF : ℝ≥0∞) (j : ℕ)
    (f : (Σ ℓ : ℕ, Fin ℓ → Bool) → ℝ≥0∞) :
    aux_rs_res F σ vT vF ((aux_rs_Op F σ p ρ0 vT vF)^[j] f) 0 Fin.elim0 =
      ∑ i ∈ Finset.range j, ρ0 * aux_rsF_Q F p {h | aux_rs_live F i h} σ +
      ∑ k ∈ Finset.range (j+1), aux_rsF_T F σ p vT vF k + aux_rsF_R F σ p j f := by
  induction j generalizing f with
  | zero => simp [aux_rsF_base F σ p vT vF f]
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, aux_rsF_R_Op]
    simp only [Finset.sum_range_succ]
    ring

theorem aux_rsF_R_zero (F : CoinFactory) (σ : F.Seed) (p : ℝ) (j : ℕ) :
    aux_rsF_R F σ p j 0 = 0 := by
  simp [aux_rsF_R]

theorem aux_rsF_FStart_eq (F : CoinFactory) (σ : F.Seed) (p : ℝ) (ρ0 vT vF : ℝ≥0∞) :
    aux_rs_FStart F σ p ρ0 vT vF =
      ∑' i, ρ0 * aux_rsF_Q F p {h | aux_rs_live F i h} σ + ∑' k, aux_rsF_T F σ p vT vF k := by
  unfold aux_rs_FStart aux_rs_FV
  rw [aux_rsF_res_iSup]
  simp only [aux_rsF_expl, aux_rsF_R_zero, add_zero]
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat' (Filter.tendsto_add_atTop_nat 1),
    ENNReal.iSup_add_iSup_of_monotone]
  · exact fun a b hab => Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  · exact fun a b hab => Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

/-! Integration -/

theorem aux_rsF_pi_singleton (p : ℝ) {k : ℕ} (δ : Fin k → Bool) :
    Measure.pi (fun _ : Fin k => coinLaw p) {δ} = aux_rsF_W p δ := by
  rw [Measure.pi_singleton]
  unfold aux_rsF_W
  refine Finset.prod_congr rfl fun i _ => ?_
  cases δ i <;> simp [coinLaw, aux_rs_w]

theorem aux_rsF_Q_meas (F : CoinFactory) (p : ℝ) {k : ℕ} (A : Set (F.Seed × (Fin k → Bool)))
    (hA : MeasurableSet A) : Measurable (aux_rsF_Q F p A) := by
  unfold aux_rsF_Q
  exact Finset.measurable_sum _ fun δ _ =>
    Measurable.ite (measurable_prodMk_right hA) measurable_const measurable_const

theorem aux_rsF_int_Q (F : CoinFactory) (p : ℝ) {k : ℕ} (A : Set (F.Seed × (Fin k → Bool)))
    (hA : MeasurableSet A) :
    ∫⁻ σ, aux_rsF_Q F p A σ ∂F.seedLaw =
      (F.seedLaw.prod (Measure.pi fun _ : Fin k => coinLaw p)) A := by
  classical
  have := F.seed_probability
  rw [Measure.prod_apply_symm hA, lintegral_fintype (μ := Measure.pi fun _ : Fin k => coinLaw p)]
  unfold aux_rsF_Q
  rw [lintegral_finsetSum _ fun δ _ =>
    Measurable.ite (measurable_prodMk_right hA) measurable_const measurable_const]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [aux_rsF_pi_singleton]
  have : (fun σ => if (σ, δ) ∈ A then aux_rsF_W p δ else 0) =
      ((fun σ => (σ, δ)) ⁻¹' A).indicator (fun _ => aux_rsF_W p δ) := by
    funext σ
    by_cases h : (σ, δ) ∈ A <;> simp [h]
  rw [this, lintegral_indicator_const (measurable_prodMk_right hA), mul_comm]

theorem aux_rsF_meas_dec (F : CoinFactory) {k m : ℕ} (e : Fin m → Fin k) :
    Measurable fun h : F.Seed × (Fin k → Bool) => F.decision m (h.1, fun i => h.2 (e i)) :=
  (F.measurable_decision m).comp (measurable_fst.prodMk
    (measurable_pi_lambda _ fun i => (measurable_pi_apply (e i)).comp measurable_snd))

theorem aux_rsF_meas_live (F : CoinFactory) (k : ℕ) :
    MeasurableSet {h : F.Seed × (Fin k → Bool) | aux_rs_live F k h} := by
  unfold aux_rs_live
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun hm =>
    aux_rsF_meas_dec F (fun i : Fin m => (⟨i, lt_of_lt_of_le i.isLt hm⟩ : Fin k))
      (measurableSet_singleton _)

theorem aux_rsF_meas_stops (F : CoinFactory) (k : ℕ) (b : Bool) :
    MeasurableSet {h : F.Seed × (Fin k → Bool) | stopsAt F k b h} := by
  unfold stopsAt
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (F.measurable_decision k (measurableSet_singleton _)).inter
    (MeasurableSet.iInter fun m => MeasurableSet.iInter fun hm =>
      aux_rsF_meas_dec F (fun i : Fin m => (⟨i, lt_trans i.isLt hm⟩ : Fin k))
        (measurableSet_singleton _))

theorem aux_rsF_T_meas (F : CoinFactory) (p : ℝ) (vT vF : ℝ≥0∞) (k : ℕ) :
    Measurable fun σ => aux_rsF_T F σ p vT vF k := by
  unfold aux_rsF_T
  exact ((aux_rsF_Q_meas F p _ (aux_rsF_meas_stops F k true)).mul_const _).add
    ((aux_rsF_Q_meas F p _ (aux_rsF_meas_stops F k false)).mul_const _)

theorem aux_rsF_int_T (F : CoinFactory) (p : ℝ) (vT vF : ℝ≥0∞) (k : ℕ) :
    ∫⁻ σ, aux_rsF_T F σ p vT vF k ∂F.seedLaw =
      stopMass F p k true * vT + stopMass F p k false * vF := by
  unfold aux_rsF_T
  rw [lintegral_add_left ((aux_rsF_Q_meas F p _ (aux_rsF_meas_stops F k true)).mul_const _),
    lintegral_mul_const _ (aux_rsF_Q_meas F p _ (aux_rsF_meas_stops F k true)),
    lintegral_mul_const _ (aux_rsF_Q_meas F p _ (aux_rsF_meas_stops F k false)),
    aux_rsF_int_Q _ _ _ (aux_rsF_meas_stops F k true),
    aux_rsF_int_Q _ _ _ (aux_rsF_meas_stops F k false)]
  rfl

theorem aux_rsF_res_one (F : CoinFactory) (σ : F.Seed) (ℓ : ℕ) (γ : Fin ℓ → Bool) :
    aux_rs_res F σ 1 1 1 ℓ γ = 1 := by
  unfold aux_rs_res
  rcases F.decision ℓ (σ, γ) with ⟨⟩ | b
  · rfl
  · cases b <;> rfl

theorem aux_rsF_Op_one (F : CoinFactory) (σ : F.Seed) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    aux_rs_Op F σ p 0 1 1 1 = 1 := by
  funext x
  simp only [aux_rs_Op, aux_rsF_res_one, aux_rs_w, mul_one, zero_add, Pi.one_apply,
    Bool.false_eq_true, ↓reduceIte]
  rw [← ENNReal.ofReal_add hp0 (by linarith)]
  simp

theorem aux_rs_FV_fix (F : CoinFactory) (σ : F.Seed) (p : ℝ) (ρ0 vT vF : ℝ≥0∞) :
    aux_rs_Op F σ p ρ0 vT vF (aux_rs_FV F σ p ρ0 vT vF) = aux_rs_FV F σ p ρ0 vT vF := by
  have hmono : Monotone fun n => (aux_rs_Op F σ p ρ0 vT vF)^[n] 0 :=
    Monotone.monotone_iterate_of_le_map (aux_rsF_Op_mono F σ p ρ0 vT vF) (fun _ => zero_le)
  unfold aux_rs_FV
  rw [aux_rsF_Op_iSup F σ p ρ0 vT vF _ hmono]
  apply le_antisymm
  · refine iSup_le fun j => ?_
    rw [← Function.iterate_succ_apply' (aux_rs_Op F σ p ρ0 vT vF) j 0]
    exact le_iSup (fun n => (aux_rs_Op F σ p ρ0 vT vF)^[n] 0) (j+1)
  · refine iSup_le fun j => (hmono (Nat.le_succ j)).trans ?_
    dsimp only
    rw [Function.iterate_succ_apply']
    exact le_iSup (fun n => aux_rs_Op F σ p ρ0 vT vF ((aux_rs_Op F σ p ρ0 vT vF)^[n] 0)) j

theorem aux_rs_FStart_meas (F : CoinFactory) (ρ0 : ℝ≥0∞) :
    Measurable (fun z : F.Seed × ℝ × ℝ≥0∞ × ℝ≥0∞ =>
      aux_rs_FStart F z.1 z.2.1 ρ0 z.2.2.1 z.2.2.2) := by
  unfold aux_rs_FStart
  refine aux_rsF_res_meas (α := F.Seed × ℝ × ℝ≥0∞ × ℝ≥0∞) F (fun z => z.1) measurable_fst
    (fun z => z.2.2.1) (fun z => z.2.2.2) (measurable_fst.comp (measurable_snd.comp measurable_snd))
    (measurable_snd.comp (measurable_snd.comp measurable_snd)) _ (fun y => ?_) 0 Fin.elim0
  simp only [aux_rs_FV, iSup_apply]
  exact Measurable.iSup fun j => aux_rsF_iter_meas F ρ0 j y

theorem aux_rs_FStart_int (F : CoinFactory) (p : ℝ) (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1)
    (ρ0 vT vF : ℝ≥0∞) :
    ∫⁻ σ, aux_rs_FStart F σ p ρ0 vT vF ∂F.seedLaw =
      ρ0 * aux_rs_EC F p + (∑' k, stopMass F p k true) * vT +
        (∑' k, stopMass F p k false) * vF := by
  simp_rw [aux_rsF_FStart_eq]
  have hL : ∀ i, Measurable (aux_rsF_Q F p {h | aux_rs_live F i h}) := fun i =>
    aux_rsF_Q_meas F p _ (aux_rsF_meas_live F i)
  rw [lintegral_add_left (Measurable.tsum fun i => (hL i).const_mul ρ0),
    lintegral_tsum fun i => ((hL i).const_mul ρ0).aemeasurable,
    lintegral_tsum fun k => (aux_rsF_T_meas F p vT vF k).aemeasurable]
  simp only [lintegral_const_mul _ (hL _), aux_rsF_int_Q _ _ _ (aux_rsF_meas_live F _),
    aux_rsF_int_T]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
    add_assoc]
  rfl

theorem aux_rs_EC_eq (F : CoinFactory) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hT : factoryTerminates F p) : aux_rs_EC F p = factoryCost F p := by
  have := F.seed_probability
  set m : ℕ → ℝ≥0∞ := fun n => stopMass F p n false + stopMass F p n true with hm
  set P : ℕ → ℝ≥0∞ := fun i =>
    (F.seedLaw.prod (Measure.pi fun _ : Fin i => coinLaw p)) {h | aux_rs_live F i h} with hP
  -- pointwise identity
  have hpt : ∀ j σ, aux_rsF_Q F p {h | aux_rs_live F j h} σ +
      ∑ k ∈ Finset.range (j+1), aux_rsF_T F σ p 1 1 k = 1 := by
    intro j σ
    have h1 := aux_rsF_expl F σ p 0 1 1 j 1
    rw [Function.iterate_fixed (aux_rsF_Op_one F σ p hp0 hp1), aux_rsF_res_one] at h1
    have hR : aux_rsF_R F σ p j 1 = aux_rsF_Q F p {h | aux_rs_live F j h} σ := by
      simp [aux_rsF_R, aux_rsF_Q]
    rw [hR] at h1
    simp only [zero_mul, Finset.sum_const_zero, zero_add] at h1
    rw [add_comm]
    exact h1.symm
  have hj : ∀ j, P j + ∑ k ∈ Finset.range (j+1), m k = 1 := by
    intro j
    have h2 := congrArg (fun g => ∫⁻ σ, g σ ∂F.seedLaw) (funext (hpt j))
    simp only [lintegral_const, measure_univ, mul_one] at h2
    rw [lintegral_add_left (aux_rsF_Q_meas F p _ (aux_rsF_meas_live F j)),
      lintegral_finsetSum _ (fun k _ => aux_rsF_T_meas F p 1 1 k),
      aux_rsF_int_Q _ _ _ (aux_rsF_meas_live F j)] at h2
    simp only [aux_rsF_int_T, mul_one] at h2
    rw [← h2, hP, hm]
    simp only [add_comm (stopMass F p _ false)]
  have hPj : ∀ j, P j = ∑' n, if j < n then m n else 0 := by
    intro j
    have hsplit : ∑' n, m n = ∑ k ∈ Finset.range (j+1), m k + ∑' n, if j < n then m n else 0 := by
      have : ∀ n, m n = (if n < j + 1 then m n else 0) + (if j < n then m n else 0) := by
        intro n
        by_cases h : n < j + 1
        · rw [if_pos h, if_neg (by omega), add_zero]
        · rw [if_neg h, if_pos (by omega), zero_add]
      rw [tsum_congr this, ENNReal.tsum_add]
      congr 1
      rw [tsum_eq_sum (s := Finset.range (j+1))]
      · exact Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_range.1 hn)
      · intro n hn
        exact if_neg (fun h => hn (Finset.mem_range.2 h))
    have hT' : ∑' n, m n = 1 := hT
    have hfin : ∑ k ∈ Finset.range (j+1), m k ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((hj j) ▸ le_add_self)
    have := (hj j).trans (hT'.symm.trans hsplit)
    rw [add_comm] at this
    exact (ENNReal.add_right_inj hfin).1 this
  unfold aux_rs_EC factoryCost
  change ∑' i, P i = _
  simp_rw [hPj]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun n => ?_
  rw [tsum_eq_sum (s := Finset.range n)]
  · rw [Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.1 hj), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  · intro j hj
    exact if_neg (fun h => hj (Finset.mem_range.2 h))

section Tree
variable {d : ℕ} (P : Protocol d) (F : CoinFactory)

/-- Histories of the protocol. -/
abbrev aux_rs_Hist := P.Seed × (ℕ → (Unit ⊕ P.Outcome))
/-- Pre-sampled binary tree of candidates and factory seeds (`true` = accepted branch). -/
abbrev aux_rs_Tree := List Bool → P.Outcome × F.Seed

def aux_rs_upd (t : ℕ) (h : aux_rs_Hist P) (y : P.Outcome) : aux_rs_Hist P :=
  (h.1, fun i => if i = t then Sum.inr y else h.2 i)

theorem aux_rs_measurable_upd (t : ℕ) :
    Measurable (fun p : aux_rs_Hist P × P.Outcome => aux_rs_upd P t p.1 p.2) := by
  unfold aux_rs_upd
  refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_lambda _ fun i => ?_)
  by_cases hi : i = t
  · simp only [hi, if_true]; exact measurable_inr.comp measurable_snd
  · simp only [hi, if_false]; exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)

def aux_rs_sub (b : Bool) (T : aux_rs_Tree P F) : aux_rs_Tree P F := fun w => T (b :: w)

theorem aux_rs_measurable_sub (b : Bool) : Measurable (aux_rs_sub P F b) :=
  measurable_pi_lambda _ fun w => measurable_pi_apply (b :: w)

def aux_rs_graft (z : P.Outcome × ((aux_rs_Tree P F × aux_rs_Tree P F) × F.Seed)) :
    aux_rs_Tree P F
  | [] => (z.1, z.2.2)
  | true :: w => z.2.1.1 w
  | false :: w => z.2.1.2 w

theorem aux_rs_measurable_graft : Measurable (aux_rs_graft P F) := by
  refine measurable_pi_lambda _ fun w => ?_
  match w with
  | [] => exact measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  | true :: w => exact (measurable_pi_apply w).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
  | false :: w => exact (measurable_pi_apply w).comp (measurable_snd.comp (measurable_fst.comp measurable_snd))

@[simp] theorem aux_rs_sub_graft_true (z : P.Outcome × ((aux_rs_Tree P F × aux_rs_Tree P F) × F.Seed)) :
    aux_rs_sub P F true (aux_rs_graft P F z) = z.2.1.1 := rfl
@[simp] theorem aux_rs_sub_graft_false (z : P.Outcome × ((aux_rs_Tree P F × aux_rs_Tree P F) × F.Seed)) :
    aux_rs_sub P F false (aux_rs_graft P F z) = z.2.1.2 := rfl
@[simp] theorem aux_rs_graft_nil (z : P.Outcome × ((aux_rs_Tree P F × aux_rs_Tree P F) × F.Seed)) :
    aux_rs_graft P F z [] = (z.1, z.2.2) := rfl

def aux_rs_leaf (z : P.Outcome × F.Seed) : aux_rs_Tree P F := fun _ => z

theorem aux_rs_measurable_leaf : Measurable (aux_rs_leaf P F) :=
  measurable_pi_lambda _ fun _ => measurable_id

variable (κ₀ : ℕ → Kernel (aux_rs_Hist P) P.Outcome)

/-- Law of the pre-sampled tree of depth `r` rooted at step `t`. -/
def aux_rs_treeK : ℕ → ℕ → Kernel (aux_rs_Hist P) (aux_rs_Tree P F)
  | 0, t => (κ₀ t ×ₖ Kernel.const _ F.seedLaw).map (aux_rs_leaf P F)
  | r+1, t => (κ₀ t ⊗ₖ ((((aux_rs_treeK r (t+1)).comap
      (fun p : aux_rs_Hist P × P.Outcome => aux_rs_upd P t p.1 p.2) (aux_rs_measurable_upd P t)) ×ₖ
      ((aux_rs_treeK r t).comap Prod.fst measurable_fst)) ×ₖ
      Kernel.const _ F.seedLaw)).map (aux_rs_graft P F)

theorem aux_rs_treeK_markov (hκ : ∀ t, IsMarkovKernel (κ₀ t)) :
    ∀ r t, IsMarkovKernel (aux_rs_treeK P F κ₀ r t) := by
  have := F.seed_probability
  intro r
  induction r with
  | zero => intro t; have := hκ t; exact Kernel.IsMarkovKernel.map _ (aux_rs_measurable_leaf P F)
  | succ r ih =>
    intro t
    have := hκ t; have := ih t; have := ih (t+1)
    exact Kernel.IsMarkovKernel.map _ (aux_rs_measurable_graft P F)

theorem aux_rs_treeK_lintegral (hκ : ∀ t, IsMarkovKernel (κ₀ t)) (r t : ℕ) (h : aux_rs_Hist P)
    (G : aux_rs_Tree P F → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ T, G T ∂(aux_rs_treeK P F κ₀ (r+1) t h) =
      ∫⁻ y, ∫⁻ Ta, ∫⁻ Tr, ∫⁻ σ, G (aux_rs_graft P F (y, ((Ta, Tr), σ))) ∂F.seedLaw
        ∂(aux_rs_treeK P F κ₀ r t h) ∂(aux_rs_treeK P F κ₀ r (t+1) (aux_rs_upd P t h y))
        ∂(κ₀ t h) := by
  have := F.seed_probability
  have := hκ t
  have := aux_rs_treeK_markov P F κ₀ hκ r t
  have := aux_rs_treeK_markov P F κ₀ hκ r (t+1)
  have hm : Measurable (fun a => G (aux_rs_graft P F a)) := hG.comp (aux_rs_measurable_graft P F)
  rw [aux_rs_treeK, Kernel.lintegral_map _ (aux_rs_measurable_graft P F) _ hG,
    Kernel.lintegral_compProd _ _ _ hm]
  refine lintegral_congr fun y => ?_
  have hm1 : Measurable (fun c : (aux_rs_Tree P F × aux_rs_Tree P F) × F.Seed =>
      G (aux_rs_graft P F (y, c))) := hm.comp measurable_prodMk_left
  have hm2 : Measurable (fun c : aux_rs_Tree P F × aux_rs_Tree P F =>
      ∫⁻ σ, G (aux_rs_graft P F (y, (c, σ))) ∂F.seedLaw) :=
    (hm1.comp (f := fun p : (aux_rs_Tree P F × aux_rs_Tree P F) × F.Seed => p) measurable_id).lintegral_prod_right'
  rw [Kernel.lintegral_prod _ _ _ hm1]
  simp only [Kernel.const_apply]
  rw [Kernel.lintegral_prod _ _ _ hm2]
  simp only [Kernel.comap_apply]

end Tree

theorem aux_rs_lint_affine {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (a b : ℝ≥0∞) (f : α → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, (a + b * f x) ∂μ = a + b * ∫⁻ x, f x ∂μ := by
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ hf]

theorem aux_rs_measurable_Phi : Measurable (fun m : ℝ => cdf (gaussianReal 0 1) m) :=
  (monotone_cdf _).measurable

section Value
variable {d : ℕ} (P : Protocol d) (F : CoinFactory)
  (c : ℕ → aux_rs_Hist P × P.Outcome → Vec (gaussDim d)) (n : ℕ) (θ : Vec (gaussDim d))
  (ρ0 : ℝ≥0∞) (g : aux_rs_Hist P → ℝ≥0∞)

/-- Bias `Φ(⟨c,θ⟩)` of the sign coins for candidate `y` at step `t`. -/
def aux_rs_pr (t : ℕ) (h : aux_rs_Hist P) (y : P.Outcome) : ℝ :=
  cdf (gaussianReal 0 1) (dot (c t (h, y)) θ)

theorem aux_rs_pr_nonneg (t : ℕ) (h : aux_rs_Hist P) (y : P.Outcome) : 0 ≤ aux_rs_pr P c θ t h y :=
  cdf_nonneg _ _

theorem aux_rs_pr_le_one (t : ℕ) (h : aux_rs_Hist P) (y : P.Outcome) : aux_rs_pr P c θ t h y ≤ 1 :=
  cdf_le_one _ _

theorem aux_rs_measurable_dot {D : ℕ} (θ : Vec D) : Measurable (fun v : Vec D => dot v θ) := by
  unfold dot
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul measurable_const

theorem aux_rs_measurable_pr (hc : ∀ t, Measurable (c t)) (t : ℕ) :
    Measurable (fun p : aux_rs_Hist P × P.Outcome => aux_rs_pr P c θ t p.1 p.2) :=
  aux_rs_measurable_Phi.comp ((aux_rs_measurable_dot θ).comp (hc t))

/-- Value of a bookkeeping state with remaining tree depth `r`, at step `t`, history `h`:
running reward `ρ0` per query, terminal reward `g` once `n` steps are simulated. -/
def aux_rs_Vb : ℕ → aux_rs_Tree P F → ℕ → aux_rs_Hist P → ℝ≥0∞
  | 0, _, t, h => if n ≤ t then g h else 0
  | r+1, T, t, h => if n ≤ t then g h else
      ρ0 + aux_rs_FStart F (T []).2 (aux_rs_pr P c θ t h (T []).1) ρ0
        (aux_rs_Vb r (aux_rs_sub P F true T) (t+1) (aux_rs_upd P t h (T []).1))
        (aux_rs_Vb r (aux_rs_sub P F false T) t h)

attribute [irreducible] aux_rs_Vb

theorem aux_rs_measurable_Vb (hc : ∀ t, Measurable (c t)) (hg : Measurable g) :
    ∀ r t, Measurable (fun p : aux_rs_Tree P F × aux_rs_Hist P =>
      aux_rs_Vb P F c n θ ρ0 g r p.1 t p.2) := by
  intro r
  induction r with
  | zero =>
    intro t
    by_cases ht : n ≤ t
    · simp only [aux_rs_Vb, if_pos ht]; exact hg.comp measurable_snd
    · simp only [aux_rs_Vb, if_neg ht]; exact measurable_const
  | succ r ih =>
    intro t
    by_cases ht : n ≤ t
    · simp only [aux_rs_Vb, if_pos ht]; exact hg.comp measurable_snd
    · simp only [aux_rs_Vb, if_neg ht]
      have hroot : Measurable (fun p : aux_rs_Tree P F × aux_rs_Hist P => p.1 []) :=
        (measurable_pi_apply []).comp measurable_fst
      have h1 : Measurable (fun p : aux_rs_Tree P F × aux_rs_Hist P =>
          aux_rs_pr P c θ t p.2 (p.1 []).1) :=
        (aux_rs_measurable_pr P c θ hc t).comp (measurable_snd.prodMk (measurable_fst.comp hroot))
      have h2 : Measurable (fun p : aux_rs_Tree P F × aux_rs_Hist P =>
          aux_rs_Vb P F c n θ ρ0 g r (aux_rs_sub P F true p.1) (t+1) (aux_rs_upd P t p.2 (p.1 []).1)) :=
        (ih (t+1)).comp (((aux_rs_measurable_sub P F true).comp measurable_fst).prodMk
          ((aux_rs_measurable_upd P t).comp (measurable_snd.prodMk (measurable_fst.comp hroot))))
      have h3 : Measurable (fun p : aux_rs_Tree P F × aux_rs_Hist P =>
          aux_rs_Vb P F c n θ ρ0 g r (aux_rs_sub P F false p.1) t p.2) :=
        (ih t).comp (((aux_rs_measurable_sub P F false).comp measurable_fst).prodMk measurable_snd)
      have h5 := (measurable_snd.comp hroot).prodMk (h1.prodMk (h2.prodMk h3))
      have h4 := (aux_rs_FStart_meas F ρ0).comp h5
      exact measurable_const.add h4

variable (κ₀ : ℕ → Kernel (aux_rs_Hist P) P.Outcome)

/-- Tree-averaged value. -/
def aux_rs_Psi (r t : ℕ) (h : aux_rs_Hist P) : ℝ≥0∞ :=
  ∫⁻ T, aux_rs_Vb P F c n θ ρ0 g r T t h ∂(aux_rs_treeK P F κ₀ r t h)

theorem aux_rs_measurable_Psi (hκ : ∀ t, IsMarkovKernel (κ₀ t)) (hc : ∀ t, Measurable (c t))
    (hg : Measurable g) (r t : ℕ) : Measurable (aux_rs_Psi P F c n θ ρ0 g κ₀ r t) := by
  have := aux_rs_treeK_markov P F κ₀ hκ r t
  exact ((aux_rs_measurable_Vb P F c n θ ρ0 g hc hg r t).comp measurable_swap).lintegral_kernel_prod_right'

theorem aux_rs_Psi_done (hκ : ∀ t, IsMarkovKernel (κ₀ t)) (r t : ℕ) (ht : n ≤ t)
    (h : aux_rs_Hist P) : aux_rs_Psi P F c n θ ρ0 g κ₀ r t h = g h := by
  have := aux_rs_treeK_markov P F κ₀ hκ r t
  unfold aux_rs_Psi
  cases r with
  | zero => simp only [aux_rs_Vb, if_pos ht, lintegral_const, measure_univ, mul_one]
  | succ r => simp only [aux_rs_Vb, if_pos ht, lintegral_const, measure_univ, mul_one]

theorem aux_rs_Psi_zero (t : ℕ) (ht : t < n)
    (h : aux_rs_Hist P) : aux_rs_Psi P F c n θ ρ0 g κ₀ 0 t h = 0 := by
  unfold aux_rs_Psi
  simp only [aux_rs_Vb, if_neg (not_le.mpr ht), lintegral_const, zero_mul]

theorem aux_rs_Psi_succ (hκ : ∀ t, IsMarkovKernel (κ₀ t)) (hc : ∀ t, Measurable (c t))
    (hg : Measurable g) (r t : ℕ) (ht : t < n) (h : aux_rs_Hist P) :
    aux_rs_Psi P F c n θ ρ0 g κ₀ (r+1) t h =
      ∫⁻ y, (ρ0 + ρ0 * aux_rs_EC F (aux_rs_pr P c θ t h y) +
        (∑' k, stopMass F (aux_rs_pr P c θ t h y) k true) *
          aux_rs_Psi P F c n θ ρ0 g κ₀ r (t+1) (aux_rs_upd P t h y) +
        (∑' k, stopMass F (aux_rs_pr P c θ t h y) k false) *
          aux_rs_Psi P F c n θ ρ0 g κ₀ r t h) ∂(κ₀ t h) := by
  have := F.seed_probability
  have hVb := aux_rs_measurable_Vb P F c n θ ρ0 g hc hg
  unfold aux_rs_Psi
  rw [aux_rs_treeK_lintegral P F κ₀ hκ r t h (fun T => aux_rs_Vb P F c n θ ρ0 g (r+1) T t h)
    ((hVb (r+1) t).comp measurable_prodMk_right)]
  refine lintegral_congr fun y => ?_
  have h1 := aux_rs_treeK_markov P F κ₀ hκ r t
  have h2 := aux_rs_treeK_markov P F κ₀ hκ r (t+1)
  have e1 : ∀ Ta Tr, ∫⁻ σ, aux_rs_Vb P F c n θ ρ0 g (r+1)
      (aux_rs_graft P F (y, ((Ta, Tr), σ))) t h ∂F.seedLaw =
      (ρ0 + ρ0 * aux_rs_EC F (aux_rs_pr P c θ t h y) +
        (∑' k, stopMass F (aux_rs_pr P c θ t h y) k true) *
          aux_rs_Vb P F c n θ ρ0 g r Ta (t+1) (aux_rs_upd P t h y)) +
        (∑' k, stopMass F (aux_rs_pr P c θ t h y) k false) *
          aux_rs_Vb P F c n θ ρ0 g r Tr t h := by
    intro Ta Tr
    simp only [aux_rs_Vb, if_neg (not_le.mpr ht)]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    have := aux_rs_FStart_int F (aux_rs_pr P c θ t h y) (aux_rs_pr_nonneg P c θ t h y)
      (aux_rs_pr_le_one P c θ t h y) ρ0
      (aux_rs_Vb P F c n θ ρ0 g r Ta (t+1) (aux_rs_upd P t h y))
      (aux_rs_Vb P F c n θ ρ0 g r Tr t h)
    simp only [aux_rs_sub_graft_true, aux_rs_sub_graft_false, aux_rs_graft_nil]
    rw [this]; ring
  simp_rw [e1]
  have e2 : ∀ Ta, ∫⁻ Tr, ((ρ0 + ρ0 * aux_rs_EC F (aux_rs_pr P c θ t h y) +
        (∑' k, stopMass F (aux_rs_pr P c θ t h y) k true) *
          aux_rs_Vb P F c n θ ρ0 g r Ta (t+1) (aux_rs_upd P t h y)) +
        (∑' k, stopMass F (aux_rs_pr P c θ t h y) k false) *
          aux_rs_Vb P F c n θ ρ0 g r Tr t h) ∂(aux_rs_treeK P F κ₀ r t h) =
      (ρ0 + ρ0 * aux_rs_EC F (aux_rs_pr P c θ t h y) +
        (∑' k, stopMass F (aux_rs_pr P c θ t h y) k false) *
          aux_rs_Psi P F c n θ ρ0 g κ₀ r t h) +
        (∑' k, stopMass F (aux_rs_pr P c θ t h y) k true) *
          aux_rs_Vb P F c n θ ρ0 g r Ta (t+1) (aux_rs_upd P t h y) := by
    intro Ta
    rw [aux_rs_lint_affine _ _ _ (fun Tr => aux_rs_Vb P F c n θ ρ0 g r Tr t h)
      ((hVb r t).comp measurable_prodMk_right)]
    unfold aux_rs_Psi; ring
  simp_rw [e2]
  rw [aux_rs_lint_affine _ _ _ (fun Ta => aux_rs_Vb P F c n θ ρ0 g r Ta (t+1) (aux_rs_upd P t h y))
    ((hVb r (t+1)).comp measurable_prodMk_right)]
  unfold aux_rs_Psi; ring

end Value

theorem aux_rs_fac_facts (F : CoinFactory) (Cf : ℝ)
    (hF : ∀ m ∈ Set.Icc (-(1/2 : ℝ)) (1/2), factoryTerminates F (cdf (gaussianReal 0 1) m) ∧
      factoryTrue F (cdf (gaussianReal 0 1) m) = ENNReal.ofReal ((1 + m) / 2) ∧
      factoryCost F (cdf (gaussianReal 0 1) m) ≤ ENNReal.ofReal Cf)
    (m : ℝ) (hm : |m| ≤ 1/2) :
    aux_rs_EC F (cdf (gaussianReal 0 1) m) ≤ ENNReal.ofReal Cf ∧
    (∑' k, stopMass F (cdf (gaussianReal 0 1) m) k true) = ENNReal.ofReal ((1 + m) / 2) ∧
    (∑' k, stopMass F (cdf (gaussianReal 0 1) m) k false) = ENNReal.ofReal ((1 - m) / 2) := by
  have hm' : m ∈ Set.Icc (-(1/2 : ℝ)) (1/2) := ⟨by linarith [neg_abs_le m], by linarith [le_abs_self m]⟩
  obtain ⟨hT, htrue, hcost⟩ := hF m hm'
  refine ⟨?_, htrue, ?_⟩
  · rw [aux_rs_EC_eq F _ (cdf_nonneg _ _) (cdf_le_one _ _) hT]; exact hcost
  · unfold factoryTerminates at hT
    unfold factoryTrue at htrue
    rw [ENNReal.tsum_add, htrue] at hT
    have h1 : ENNReal.ofReal ((1 - m) / 2) + ENNReal.ofReal ((1 + m) / 2) = 1 := by
      rw [← ENNReal.ofReal_add (by linarith [le_abs_self m, neg_abs_le m])
        (by linarith [le_abs_self m, neg_abs_le m])]
      have : (1 - m) / 2 + (1 + m) / 2 = 1 := by ring
      rw [this, ENNReal.ofReal_one]
    rw [← h1] at hT
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp hT

section Bounds
variable {d : ℕ} (P : Protocol d) (F : CoinFactory)
  (c : ℕ → aux_rs_Hist P × P.Outcome → Vec (gaussDim d)) (n : ℕ) (θ : Vec (gaussDim d))
  (κ₀ : ℕ → Kernel (aux_rs_Hist P) P.Outcome)

/-- Expected number of queries: at most `4 (n - t) (1 + Cf)`. -/
theorem aux_rs_Psi_Y (Cf : ℝ) (hCf : 0 < Cf)
    (hF : ∀ m ∈ Set.Icc (-(1/2 : ℝ)) (1/2), factoryTerminates F (cdf (gaussianReal 0 1) m) ∧
      factoryTrue F (cdf (gaussianReal 0 1) m) = ENNReal.ofReal ((1 + m) / 2) ∧
      factoryCost F (cdf (gaussianReal 0 1) m) ≤ ENNReal.ofReal Cf)
    (hκ : ∀ t, IsMarkovKernel (κ₀ t)) (hc : ∀ t, Measurable (c t))
    (hθ : ∀ t x, |dot (c t x) θ| ≤ 1/2) :
    ∀ r t h, aux_rs_Psi P F c n θ 1 0 κ₀ r t h ≤
      ENNReal.ofReal (4 * ((n - t : ℕ) : ℝ) * (1 + Cf)) := by
  intro r
  induction r with
  | zero =>
    intro t h
    by_cases ht : n ≤ t
    · rw [aux_rs_Psi_done P F c n θ 1 0 κ₀ hκ 0 t ht]; exact zero_le
    · rw [aux_rs_Psi_zero P F c n θ 1 0 κ₀ t (not_le.mp ht)]; exact zero_le
  | succ r ih =>
    intro t h
    by_cases ht : n ≤ t
    · rw [aux_rs_Psi_done P F c n θ 1 0 κ₀ hκ _ t ht]; exact zero_le
    have ht' : t < n := not_le.mp ht
    rw [aux_rs_Psi_succ P F c n θ 1 0 κ₀ hκ hc measurable_const r t ht' h]
    have := hκ t
    have hk : ((n - t : ℕ) : ℝ) = ((n - (t+1) : ℕ) : ℝ) + 1 := by
      rw [show n - t = (n - (t+1)) + 1 by omega]; push_cast; ring
    calc _ ≤ ∫⁻ y, ENNReal.ofReal (4 * ((n - t : ℕ) : ℝ) * (1 + Cf)) ∂(κ₀ t h) := by
          refine lintegral_mono fun y => ?_
          obtain ⟨h1, h2, h3⟩ := aux_rs_fac_facts F Cf hF _ (hθ t (h, y))
          simp only [aux_rs_pr]
          rw [h2, h3]
          have e1 := ih (t+1) (aux_rs_upd P t h y)
          have e2 := ih t h
          set k : ℝ := ((n - (t+1) : ℕ) : ℝ) with hkdef
          have hk0 : 0 ≤ k := Nat.cast_nonneg _
          set m := dot (c t (h, y)) θ with hmdef
          have hm := hθ t (h, y)
          rw [← hmdef] at hm
          have hm1 : -(1/2) ≤ m := by linarith [neg_abs_le m]
          have hm2 : m ≤ 1/2 := by linarith [le_abs_self m]
          calc (1 : ℝ≥0∞) + 1 * aux_rs_EC F (cdf (gaussianReal 0 1) m) +
                ENNReal.ofReal ((1 + m) / 2) * aux_rs_Psi P F c n θ 1 0 κ₀ r (t + 1) (aux_rs_upd P t h y) +
                ENNReal.ofReal ((1 - m) / 2) * aux_rs_Psi P F c n θ 1 0 κ₀ r t h
              ≤ ENNReal.ofReal 1 + ENNReal.ofReal Cf +
                ENNReal.ofReal ((1 + m) / 2) * ENNReal.ofReal (4 * k * (1 + Cf)) +
                ENNReal.ofReal ((1 - m) / 2) * ENNReal.ofReal (4 * ((n - t : ℕ) : ℝ) * (1 + Cf)) := by
                rw [ENNReal.ofReal_one, one_mul]
                gcongr
            _ = ENNReal.ofReal (1 + Cf + (1 + m) / 2 * (4 * k * (1 + Cf)) +
                (1 - m) / 2 * (4 * ((n - t : ℕ) : ℝ) * (1 + Cf))) := by
                have hC1 : 0 ≤ 1 + Cf := by linarith
                have hA : 0 ≤ 4 * k * (1 + Cf) := mul_nonneg (mul_nonneg (by norm_num) hk0) hC1
                have hB : 0 ≤ 4 * ((n - t : ℕ) : ℝ) * (1 + Cf) :=
                  mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hC1
                rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
                  ← ENNReal.ofReal_add (by norm_num) hCf.le,
                  ← ENNReal.ofReal_add (by linarith) (mul_nonneg (by linarith) hA),
                  ← ENNReal.ofReal_add (by nlinarith) (mul_nonneg (by linarith) hB)]
            _ ≤ _ := by
                refine ENNReal.ofReal_le_ofReal ?_
                rw [hk]
                nlinarith
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]

end Bounds

theorem aux_rs_tilt_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    [IsProbabilityMeasure μ] (K κ : Kernel α β) [IsMarkovKernel K] [IsMarkovKernel κ]
    (f : α × β → ℝ≥0∞) (hf : Measurable f) (htilt : μ ⊗ₘ K = (μ ⊗ₘ κ).withDensity f)
    (G : α × β → ℝ≥0∞) (hG : Measurable G) :
    (fun a => ∫⁻ b, G (a, b) ∂K a) =ᵐ[μ] (fun a => ∫⁻ b, f (a, b) * G (a, b) ∂κ a) := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hG.lintegral_kernel_prod_right'
    (hf.mul hG).lintegral_kernel_prod_right' (fun s hs _ => ?_)
  have e1 := Measure.setLIntegral_compProd (μ := μ) (κ := K) hG hs MeasurableSet.univ
  have e2 := Measure.setLIntegral_compProd (μ := μ) (κ := κ) (hf.mul hG) hs MeasurableSet.univ
  simp only [Measure.restrict_univ, Pi.mul_apply] at e1 e2
  rw [← e1, ← e2, htilt, setLIntegral_withDensity_eq_setLIntegral_mul _ hf hG (hs.prod MeasurableSet.univ)]
  rfl

section Transcript
variable {d : ℕ} (P : Protocol d) (ρ : State d)

def aux_rs_K (t : ℕ) : Kernel (aux_rs_Hist P) P.Outcome :=
  (P.step t).comap (fun h => (ρ, h)) measurable_prodMk_left

instance aux_rs_K_markov (t : ℕ) : IsMarkovKernel (aux_rs_K P ρ t) := by
  have := P.step_markov t; unfold aux_rs_K; infer_instance

theorem aux_rs_transcript_prob (t : ℕ) : IsProbabilityMeasure (transcriptLaw P ρ t) := by
  induction t with
  | zero =>
    have := P.seed_probability
    exact Measure.isProbabilityMeasure_map (measurable_id.prodMk measurable_const).aemeasurable
  | succ t ih =>
    have hm : Measurable (fun h : aux_rs_Hist P =>
        (P.step t (ρ, h)).map (fun y => aux_rs_upd P t h y)) := by
      refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
      have hG := aux_rs_measurable_upd P t
      have : (fun h : aux_rs_Hist P => (P.step t (ρ, h)).map (fun y => aux_rs_upd P t h y) s) =
          fun h => aux_rs_K P ρ t h (Prod.mk h ⁻¹' ((fun p : aux_rs_Hist P × P.Outcome =>
            aux_rs_upd P t p.1 p.2) ⁻¹' s)) := by
        funext h
        simp only [aux_rs_K, Kernel.comap_apply]
        exact Measure.map_apply (hG.comp measurable_prodMk_left) hs
      rw [this]
      exact Kernel.measurable_kernel_prodMk_left (hG hs)
    constructor
    show ((transcriptLaw P ρ t).bind (fun h => (P.step t (ρ, h)).map (fun y => aux_rs_upd P t h y)))
      Set.univ = 1
    rw [Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
    have := P.step_markov t
    have h1 : ∀ h : aux_rs_Hist P, (P.step t (ρ, h)).map (fun y => aux_rs_upd P t h y) Set.univ = 1 := by
      intro h
      have hh : Measurable (fun y => aux_rs_upd P t h y) :=
        (aux_rs_measurable_upd P t).comp measurable_prodMk_left
      rw [Measure.map_apply hh MeasurableSet.univ]
      simp
    simp_rw [h1, lintegral_const, measure_univ, one_mul]

theorem aux_rs_transcript_map (t : ℕ) :
    transcriptLaw P ρ (t+1) = (transcriptLaw P ρ t ⊗ₘ aux_rs_K P ρ t).map
      (fun p => aux_rs_upd P t p.1 p.2) := by
  have := aux_rs_transcript_prob P ρ t
  have hG := aux_rs_measurable_upd P t
  have hm : Measurable (fun h : aux_rs_Hist P =>
      (P.step t (ρ, h)).map (fun y => aux_rs_upd P t h y)) := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    have : (fun h : aux_rs_Hist P => (P.step t (ρ, h)).map (fun y => aux_rs_upd P t h y) s) =
        fun h => aux_rs_K P ρ t h (Prod.mk h ⁻¹' ((fun p : aux_rs_Hist P × P.Outcome =>
          aux_rs_upd P t p.1 p.2) ⁻¹' s)) := by
      funext h
      simp only [aux_rs_K, Kernel.comap_apply]
      exact Measure.map_apply (hG.comp measurable_prodMk_left) hs
    rw [this]
    exact Kernel.measurable_kernel_prodMk_left (hG hs)
  ext s hs
  show ((transcriptLaw P ρ t).bind (fun h => (P.step t (ρ, h)).map (fun y => aux_rs_upd P t h y))) s = _
  rw [Measure.bind_apply hs hm.aemeasurable, Measure.map_apply hG hs,
    Measure.compProd_apply (hG hs)]
  refine lintegral_congr fun h => ?_
  simp only [aux_rs_K, Kernel.comap_apply]
  exact Measure.map_apply (hG.comp measurable_prodMk_left) hs

theorem aux_rs_lintegral_succ (t : ℕ) (f : aux_rs_Hist P → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ h, f h ∂(transcriptLaw P ρ (t+1)) =
      ∫⁻ h, ∫⁻ y, f (aux_rs_upd P t h y) ∂(aux_rs_K P ρ t h) ∂(transcriptLaw P ρ t) := by
  have := aux_rs_transcript_prob P ρ t
  have hh : Measurable (fun p : aux_rs_Hist P × P.Outcome => f (aux_rs_upd P t p.1 p.2)) :=
    hf.comp (aux_rs_measurable_upd P t)
  rw [aux_rs_transcript_map, lintegral_map hf (aux_rs_measurable_upd P t),
    Measure.lintegral_compProd hh]

theorem aux_rs_ae_succ (t : ℕ) (Q : aux_rs_Hist P → Prop)
    (hQ : ∀ᵐ h ∂(transcriptLaw P ρ (t+1)), Q h) :
    ∀ᵐ p ∂(transcriptLaw P ρ t ⊗ₘ aux_rs_K P ρ t), Q (aux_rs_upd P t p.1 p.2) := by
  rw [aux_rs_transcript_map] at hQ
  exact ae_of_ae_map (aux_rs_measurable_upd P t).aemeasurable hQ

/-- Continuation probability of `A` under the true protocol. -/
def aux_rs_Tgt (A : Set (aux_rs_Hist P)) : ℕ → ℕ → aux_rs_Hist P → ℝ≥0∞
  | 0, _, h => A.indicator 1 h
  | k+1, t, h => ∫⁻ y, aux_rs_Tgt A k (t+1) (aux_rs_upd P t h y) ∂(aux_rs_K P ρ t h)

theorem aux_rs_measurable_Tgt (A : Set (aux_rs_Hist P)) (hA : MeasurableSet A) :
    ∀ k t, Measurable (aux_rs_Tgt P ρ A k t) := by
  intro k
  induction k with
  | zero => intro t; exact measurable_one.indicator hA
  | succ k ih =>
    intro t
    exact ((ih (t+1)).comp (aux_rs_measurable_upd P t)).lintegral_kernel_prod_right'

theorem aux_rs_Tgt_int (A : Set (aux_rs_Hist P)) (hA : MeasurableSet A) :
    ∀ k t, ∫⁻ h, aux_rs_Tgt P ρ A k t h ∂(transcriptLaw P ρ t) = transcriptLaw P ρ (t+k) A := by
  intro k
  induction k with
  | zero => intro t; simp only [aux_rs_Tgt, add_zero]; exact lintegral_indicator_one hA
  | succ k ih =>
    intro t
    simp only [aux_rs_Tgt]
    rw [← aux_rs_lintegral_succ P ρ t _ (aux_rs_measurable_Tgt P ρ A hA k (t+1)), ih (t+1)]
    congr 2; omega

end Transcript


section Chain
variable {X : Type*} {D : ℕ} (q : X → Vec D) (tr : X → Bool → X) (θ : Vec D)

theorem aux_rs_Mop_mono {f g : X → ℝ≥0∞} (h : f ≤ g) :
    aux_rs_Mop q tr θ f ≤ aux_rs_Mop q tr θ g := by
  intro x
  unfold aux_rs_Mop
  gcongr
  · exact h _
  · exact h _

theorem aux_rs_Mop_iter_mono (N : ℕ) {f g : X → ℝ≥0∞} (h : f ≤ g) :
    (aux_rs_Mop q tr θ)^[N] f ≤ (aux_rs_Mop q tr θ)^[N] g := by
  induction N with
  | zero => simpa using h
  | succ N ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact aux_rs_Mop_mono q tr θ ih

theorem aux_rs_Mop_iter_add (N : ℕ) (f g : X → ℝ≥0∞) :
    (aux_rs_Mop q tr θ)^[N] (f + g) = (aux_rs_Mop q tr θ)^[N] f + (aux_rs_Mop q tr θ)^[N] g := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih]
    funext x
    simp only [aux_rs_Mop, Pi.add_apply]
    ring

theorem aux_rs_Mop_iter_one (N : ℕ) : (aux_rs_Mop q tr θ)^[N] 1 = 1 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    simp only [aux_rs_Mop, Pi.one_apply, mul_one]
    have h1 := cdf_le_one (gaussianReal 0 1) (dot (q x) θ)
    rw [← ENNReal.ofReal_add (cdf_nonneg _ _) (by linarith)]
    simp

/-- Super-solution bound. -/
theorem aux_rs_Mop_super (V g : X → ℝ≥0∞) (hV : aux_rs_Mop q tr θ V ≤ V) (hg : g ≤ V) (N : ℕ) :
    (aux_rs_Mop q tr θ)^[N] g ≤ V := by
  induction N with
  | zero => simpa using hg
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact (aux_rs_Mop_mono q tr θ ih).trans hV

/-- Markov/Lyapunov bound on the probability of still being live after `N` steps:
from `Σ_{j ≤ N} M^j L ≤ V` and `M^N L ≤ M^j L`. -/
theorem aux_rs_Mop_time (V L : X → ℝ≥0∞) (hV : ∀ x, aux_rs_Mop q tr θ V x + L x ≤ V x)
    (hL : aux_rs_Mop q tr θ L ≤ L) (N : ℕ) (x : X) :
    ((N : ℝ≥0∞) + 1) * (aux_rs_Mop q tr θ)^[N] L x ≤ V x := by
  set M := aux_rs_Mop q tr θ with hM
  -- monotone decrease of `M^j L`
  have hdec : ∀ j, M^[j + 1] L ≤ M^[j] L := by
    intro j
    rw [Function.iterate_succ_apply]
    exact aux_rs_Mop_iter_mono q tr θ j hL
  have hdec' : ∀ j k, j ≤ k → M^[k] L ≤ M^[j] L := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (hdec k).trans ih
  -- telescoping: `Σ_{j<k} M^j L + M^k V ≤ V`
  have hV' : M V + L ≤ V := fun y => hV y
  have htel : ∀ k, (∑ j ∈ Finset.range k, M^[j] L) + M^[k] V ≤ V := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : M^[k] (M V + L) ≤ M^[k] V := aux_rs_Mop_iter_mono q tr θ k hV'
      rw [aux_rs_Mop_iter_add, ← Function.iterate_succ_apply] at h1
      rw [Finset.sum_range_succ]
      calc (∑ j ∈ Finset.range k, M^[j] L) + M^[k] L + M^[k + 1] V
          = (∑ j ∈ Finset.range k, M^[j] L) + (M^[k + 1] V + M^[k] L) := by ring
        _ ≤ (∑ j ∈ Finset.range k, M^[j] L) + M^[k] V := by gcongr
        _ ≤ V := ih
  have h2 := htel (N + 1) x
  have h3 : (∑ j ∈ Finset.range (N + 1), M^[j] L) x ≤ V x :=
    le_trans (le_self_add) h2
  rw [Finset.sum_apply] at h3
  calc ((N : ℝ≥0∞) + 1) * M^[N] L x = ∑ j ∈ Finset.range (N + 1), M^[N] L x := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ j ∈ Finset.range (N + 1), M^[j] L x := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        exact hdec' j N (by simp at hj; omega) x
    _ ≤ V x := h3

/-- A function vanishing on states of rank > 0 is invisible for `j < rank` steps when the
rank drops by at most one per transition. -/
theorem aux_rs_Mop_fail (rk : X → ℕ) (hrk : ∀ x b, rk x ≤ rk (tr x b) + 1) (f : X → ℝ≥0∞)
    (hf : ∀ x, 0 < rk x → f x = 0) : ∀ j x, j < rk x → (aux_rs_Mop q tr θ)^[j] f x = 0 := by
  intro j
  induction j with
  | zero => intro x hx; exact hf x hx
  | succ j ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    simp only [aux_rs_Mop]
    rw [ih (tr x true) (by have := hrk x true; omega),
      ih (tr x false) (by have := hrk x false; omega)]
    simp

end Chain


/-- Discrete control: (step t, remaining tree depth r, phase: none = bookkeeping,
some ⟨ℓ,γ⟩ = factory running having read coins γ). -/
def aux_rs_Dd := ℕ × ℕ × Option (Σ ℓ : ℕ, Fin ℓ → Bool)
instance : MeasurableSpace aux_rs_Dd := ⊤
instance : Countable aux_rs_Dd :=
  inferInstanceAs (Countable (ℕ × ℕ × Option (Σ ℓ : ℕ, Fin ℓ → Bool)))
instance : MeasurableSingletonClass aux_rs_Dd := ⟨fun _ => trivial⟩

section Machine
variable {d : ℕ} (P : Protocol d) (F : CoinFactory)
  (c : ℕ → aux_rs_Hist P × P.Outcome → Vec (gaussDim d)) (n : ℕ)

/-- Machine state: (current subtree, current history) × control. -/
abbrev aux_rs_X := (aux_rs_Tree P F × aux_rs_Hist P) × aux_rs_Dd

/-- Resolve the factory decision after coins `γ` at the root node of `T`. -/
def aux_rs_R (T : aux_rs_Tree P F) (h : aux_rs_Hist P) (t r ℓ : ℕ) (γ : Fin ℓ → Bool) :
    aux_rs_X P F :=
  Sum.elim (fun _ => ((T, h), (t, r, some ⟨ℓ, γ⟩)))
    (fun b => if b then ((aux_rs_sub P F true T, aux_rs_upd P t h (T []).1), (t+1, r-1, none))
      else ((aux_rs_sub P F false T, h), (t, r-1, none)))
    (F.decision ℓ ((T []).2, γ))

/-- Transition on reading the sign `b` of the current response. States with `n ≤ t` (done)
or `r = 0` (failed) are absorbing. A bookkeeping query ignores its sign. -/
def aux_rs_tr (x : aux_rs_X P F) (b : Bool) : aux_rs_X P F :=
  if n ≤ x.2.1 ∨ x.2.2.1 = 0 then x else
  match x.2.2.2 with
  | none => aux_rs_R P F x.1.1 x.1.2 x.2.1 x.2.2.1 0 Fin.elim0
  | some γ => aux_rs_R P F x.1.1 x.1.2 x.2.1 x.2.2.1 (γ.1+1) (Fin.snoc γ.2 b)

/-- Query vector: zero (bookkeeping/absorbing) or `c t (h, y)` for the current candidate `y`. -/
def aux_rs_q (x : aux_rs_X P F) : Vec (gaussDim d) :=
  if n ≤ x.2.1 ∨ x.2.2.1 = 0 then 0 else
  match x.2.2.2 with
  | none => 0
  | some _ => c x.2.1 (x.1.2, (x.1.1 []).1)

/-- Value function on machine states. -/
def aux_rs_V (θ : Vec (gaussDim d)) (ρ0 : ℝ≥0∞) (g : aux_rs_Hist P → ℝ≥0∞)
    (x : aux_rs_X P F) : ℝ≥0∞ :=
  match x.2.2.2 with
  | none => aux_rs_Vb P F c n θ ρ0 g x.2.2.1 x.1.1 x.2.1 x.1.2
  | some γ => if n ≤ x.2.1 then g x.1.2 else
    match x.2.2.1 with
    | 0 => 0
    | r+1 => aux_rs_FV F (x.1.1 []).2 (aux_rs_pr P c θ x.2.1 x.1.2 (x.1.1 []).1) ρ0
        (aux_rs_Vb P F c n θ ρ0 g r (aux_rs_sub P F true x.1.1) (x.2.1+1)
          (aux_rs_upd P x.2.1 x.1.2 (x.1.1 []).1))
        (aux_rs_Vb P F c n θ ρ0 g r (aux_rs_sub P F false x.1.1) x.2.1 x.1.2) γ

/-- Indicator of live states (not done, not failed). -/
def aux_rs_liveI (x : aux_rs_X P F) : ℝ≥0∞ := if x.2.1 < n ∧ 0 < x.2.2.1 then 1 else 0

theorem aux_rsm_w1 (m : ℝ) :
    ENNReal.ofReal (cdf (gaussianReal 0 1) m) + ENNReal.ofReal (1 - cdf (gaussianReal 0 1) m) = 1 := by
  rw [← ENNReal.ofReal_add (cdf_nonneg _ _) (by linarith [cdf_le_one (gaussianReal 0 1) m])]
  simp

theorem aux_rsm_R_meas (t r ℓ : ℕ) (γ : Fin ℓ → Bool) :
    Measurable (fun x : aux_rs_Tree P F × aux_rs_Hist P => aux_rs_R P F x.1 x.2 t r ℓ γ) := by
  have hroot : Measurable (fun x : aux_rs_Tree P F × aux_rs_Hist P => x.1 []) :=
    (measurable_pi_apply []).comp measurable_fst
  have hdec : Measurable (fun x : aux_rs_Tree P F × aux_rs_Hist P =>
      F.decision ℓ ((x.1 []).2, γ)) :=
    (F.measurable_decision ℓ).comp ((measurable_snd.comp hroot).prodMk measurable_const)
  let G : (aux_rs_Tree P F × aux_rs_Hist P) × (Unit ⊕ Bool) → aux_rs_X P F := fun p =>
    Sum.elim (fun _ => ((p.1.1, p.1.2), ((t, r, some ⟨ℓ, γ⟩) : aux_rs_Dd)))
      (fun b => if b then ((aux_rs_sub P F true p.1.1, aux_rs_upd P t p.1.2 (p.1.1 []).1),
          ((t+1, r-1, none) : aux_rs_Dd))
        else ((aux_rs_sub P F false p.1.1, p.1.2), ((t, r-1, none) : aux_rs_Dd))) p.2
  have hG : Measurable G := by
    refine measurable_from_prod_countable_left (fun s => ?_)
    rcases s with u | b
    · exact (measurable_fst.prodMk measurable_snd).prodMk measurable_const
    · cases b
      · exact (((aux_rs_measurable_sub P F false).comp measurable_fst).prodMk
          measurable_snd).prodMk measurable_const
      · exact (((aux_rs_measurable_sub P F true).comp measurable_fst).prodMk
          ((aux_rs_measurable_upd P t).comp (measurable_snd.prodMk
            (measurable_fst.comp hroot)))).prodMk measurable_const
  exact hG.comp (measurable_id.prodMk hdec)

theorem aux_rsm_R_rk (T : aux_rs_Tree P F) (h : aux_rs_Hist P) (t r ℓ : ℕ) (γ : Fin ℓ → Bool) :
    r - 1 ≤ (aux_rs_R P F T h t r ℓ γ).2.2.1 := by
  unfold aux_rs_R
  rcases F.decision ℓ ((T []).2, γ) with u | b
  · simp
  · cases b <;> simp

theorem aux_rsm_tr_dead (x : aux_rs_X P F) (b : Bool) (hx : n ≤ x.2.1 ∨ x.2.2.1 = 0) :
    aux_rs_tr P F n x b = x := by
  unfold aux_rs_tr; rw [if_pos hx]

theorem aux_rsm_liveI_le (x : aux_rs_X P F) : aux_rs_liveI P F n x ≤ 1 := by
  unfold aux_rs_liveI; split_ifs <;> simp

theorem aux_rsm_V_R (θ : Vec (gaussDim d)) (ρ0 : ℝ≥0∞) (g : aux_rs_Hist P → ℝ≥0∞)
    (T : aux_rs_Tree P F) (h : aux_rs_Hist P) (t r ℓ : ℕ) (γ : Fin ℓ → Bool) (ht : ¬ n ≤ t) :
    aux_rs_V P F c n θ ρ0 g (aux_rs_R P F T h t (r+1) ℓ γ) =
      aux_rs_res F (T []).2
        (aux_rs_Vb P F c n θ ρ0 g r (aux_rs_sub P F true T) (t+1) (aux_rs_upd P t h (T []).1))
        (aux_rs_Vb P F c n θ ρ0 g r (aux_rs_sub P F false T) t h)
        (aux_rs_FV F (T []).2 (aux_rs_pr P c θ t h (T []).1) ρ0
          (aux_rs_Vb P F c n θ ρ0 g r (aux_rs_sub P F true T) (t+1) (aux_rs_upd P t h (T []).1))
          (aux_rs_Vb P F c n θ ρ0 g r (aux_rs_sub P F false T) t h)) ℓ γ := by
  unfold aux_rs_R aux_rs_res
  rcases F.decision ℓ ((T []).2, γ) with u | b
  · simp only [Sum.elim_inl]
    unfold aux_rs_V
    simp only [if_neg ht]
  · cases b
    · simp only [Sum.elim_inr, Bool.false_eq_true, if_false]
      unfold aux_rs_V
      simp
    · simp only [Sum.elim_inr, if_true]
      unfold aux_rs_V
      simp

theorem aux_rs_measurable_tr (b : Bool) : Measurable (fun x => aux_rs_tr P F n x b) := by
  refine measurable_from_prod_countable_left (fun y => ?_)
  obtain ⟨t, r, o⟩ := y
  show Measurable (fun x : aux_rs_Tree P F × aux_rs_Hist P => aux_rs_tr P F n (x, (t, r, o)) b)
  unfold aux_rs_tr
  by_cases hd : n ≤ t ∨ r = 0
  · simp only [if_pos hd]; exact measurable_id.prodMk measurable_const
  · simp only [if_neg hd]
    rcases o with _ | γ
    · exact aux_rsm_R_meas P F t r 0 Fin.elim0
    · exact aux_rsm_R_meas P F t r (γ.1+1) (Fin.snoc γ.2 b)

theorem aux_rs_measurable_q (hc : ∀ t, Measurable (c t)) : Measurable (aux_rs_q P F c n) := by
  refine measurable_from_prod_countable_left (fun y => ?_)
  obtain ⟨t, r, o⟩ := y
  show Measurable (fun x : aux_rs_Tree P F × aux_rs_Hist P => aux_rs_q P F c n (x, (t, r, o)))
  unfold aux_rs_q
  by_cases hd : n ≤ t ∨ r = 0
  · simp only [if_pos hd]; exact measurable_const
  · simp only [if_neg hd]
    rcases o with _ | γ
    · exact measurable_const
    · exact (hc t).comp (measurable_snd.prodMk
        (measurable_fst.comp ((measurable_pi_apply []).comp measurable_fst)))

theorem aux_rs_q_bound (hcb : ∀ t x, normSq (c t x) ≤ (d : ℝ)^2) (x : aux_rs_X P F) :
    normSq (aux_rs_q P F c n x) ≤ (d : ℝ)^2 := by
  have h0 : normSq (0 : Vec (gaussDim d)) ≤ (d : ℝ)^2 := by
    simp only [normSq, dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]; positivity
  unfold aux_rs_q
  split_ifs
  · exact h0
  · split
    · exact h0
    · exact hcb _ _

/-- Remaining depth decreases by at most one per transition. -/
theorem aux_rs_rk_tr (x : aux_rs_X P F) (b : Bool) : x.2.2.1 ≤ (aux_rs_tr P F n x b).2.2.1 + 1 := by
  unfold aux_rs_tr
  split_ifs
  · omega
  · split
    · have := aux_rsm_R_rk P F x.1.1 x.1.2 x.2.1 x.2.2.1 0 Fin.elim0; omega
    · rename_i γ _
      have := aux_rsm_R_rk P F x.1.1 x.1.2 x.2.1 x.2.2.1 (γ.1+1) (Fin.snoc γ.2 b); omega

/-- Non-live states are absorbing, so the live indicator is superharmonic. -/
theorem aux_rs_liveI_super (θ : Vec (gaussDim d)) (x : aux_rs_X P F) :
    aux_rs_Mop (aux_rs_q P F c n) (aux_rs_tr P F n) θ (aux_rs_liveI P F n) x ≤
      aux_rs_liveI P F n x := by
  unfold aux_rs_Mop
  by_cases hl : x.2.1 < n ∧ 0 < x.2.2.1
  · have h1 : aux_rs_liveI P F n x = 1 := by unfold aux_rs_liveI; rw [if_pos hl]
    rw [h1]
    calc _ ≤ ENNReal.ofReal (cdf (gaussianReal 0 1) (dot (aux_rs_q P F c n x) θ)) * 1 +
          ENNReal.ofReal (1 - cdf (gaussianReal 0 1) (dot (aux_rs_q P F c n x) θ)) * 1 := by
          gcongr <;> exact aux_rsm_liveI_le P F n _
      _ = 1 := by rw [mul_one, mul_one, aux_rsm_w1]
  · have hd : n ≤ x.2.1 ∨ x.2.2.1 = 0 := by omega
    rw [aux_rsm_tr_dead P F n x true hd, aux_rsm_tr_dead P F n x false hd, ← add_mul,
      aux_rsm_w1, one_mul]

/-- Exact dynamic-programming identity (use `aux_rs_FV_fix`; Φ ∈ [0,1] so the two coin
weights `ofReal Φ`, `ofReal (1-Φ)` sum to 1). -/
theorem aux_rs_V_eq (θ : Vec (gaussDim d)) (ρ0 : ℝ≥0∞) (g : aux_rs_Hist P → ℝ≥0∞)
    (x : aux_rs_X P F) :
    aux_rs_Mop (aux_rs_q P F c n) (aux_rs_tr P F n) θ (aux_rs_V P F c n θ ρ0 g) x +
      ρ0 * aux_rs_liveI P F n x = aux_rs_V P F c n θ ρ0 g x := by
  obtain ⟨⟨T, h⟩, t, r, o⟩ := x
  by_cases hd : n ≤ t ∨ r = 0
  · have hl : aux_rs_liveI P F n ((T, h), (t, r, o)) = 0 := by
      unfold aux_rs_liveI; rw [if_neg (by simp only; omega)]
    unfold aux_rs_Mop
    rw [aux_rsm_tr_dead P F n _ true hd, aux_rsm_tr_dead P F n _ false hd, ← add_mul,
      aux_rsm_w1, one_mul, hl, mul_zero, add_zero]
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have ht : ¬ n ≤ t := by omega
    have hl : aux_rs_liveI P F n ((T, h), (t, r'+1, o)) = 1 := by
      unfold aux_rs_liveI; rw [if_pos (by simp only; omega)]
    rw [hl, mul_one]
    unfold aux_rs_Mop
    rcases o with _ | γ
    · have hq : aux_rs_q P F c n ((T, h), (t, r'+1, none)) = 0 := by
        unfold aux_rs_q; rw [if_neg hd]
      have htr : ∀ b, aux_rs_tr P F n ((T, h), (t, r'+1, none)) b =
          aux_rs_R P F T h t (r'+1) 0 Fin.elim0 := by
        intro b; unfold aux_rs_tr; rw [if_neg hd]
      rw [htr, htr, ← add_mul, aux_rsm_w1, one_mul, aux_rsm_V_R P F c n θ ρ0 g T h t r' 0 _ ht]
      show _ = aux_rs_Vb P F c n θ ρ0 g (r'+1) T t h
      simp only [aux_rs_Vb, if_neg ht]
      rw [add_comm]
      rfl
    · have hq : aux_rs_q P F c n ((T, h), (t, r'+1, some γ)) = c t (h, (T []).1) := by
        unfold aux_rs_q; rw [if_neg hd]
      have htr : ∀ b, aux_rs_tr P F n ((T, h), (t, r'+1, some γ)) b =
          aux_rs_R P F T h t (r'+1) (γ.1+1) (Fin.snoc γ.2 b) := by
        intro b; unfold aux_rs_tr; rw [if_neg hd]
      rw [htr, htr, hq, aux_rsm_V_R P F c n θ ρ0 g T h t r' _ _ ht,
        aux_rsm_V_R P F c n θ ρ0 g T h t r' _ _ ht]
      have hV : aux_rs_V P F c n θ ρ0 g ((T, h), (t, r'+1, some γ)) =
          aux_rs_FV F (T []).2 (aux_rs_pr P c θ t h (T []).1) ρ0
            (aux_rs_Vb P F c n θ ρ0 g r' (aux_rs_sub P F true T) (t+1) (aux_rs_upd P t h (T []).1))
            (aux_rs_Vb P F c n θ ρ0 g r' (aux_rs_sub P F false T) t h) γ := by
        unfold aux_rs_V; simp only [if_neg ht]
      rw [hV, ← congrFun (aux_rs_FV_fix F (T []).2 (aux_rs_pr P c θ t h (T []).1) ρ0
            (aux_rs_Vb P F c n θ ρ0 g r' (aux_rs_sub P F true T) (t+1) (aux_rs_upd P t h (T []).1))
            (aux_rs_Vb P F c n θ ρ0 g r' (aux_rs_sub P F false T) t h)) γ]
      unfold aux_rs_Op aux_rs_w
      simp only [if_true, Bool.false_eq_true, if_false]
      rw [add_comm]
      rfl

end Machine


theorem aux_rsw_step {β : Type*} [MeasurableSpace β] (κ : Measure β) [IsProbabilityMeasure κ]
    (m : β → ℝ) (hmm : Measurable m) (hm : ∀ y, |m y| ≤ 1/2)
    (X Z : β → ℝ≥0∞) (hXm : Measurable X) (T W : ℝ≥0∞)
    (hK1 : ∫⁻ y, ENNReal.ofReal (1 + m y) ∂κ = 1)
    (hK2 : T = ∫⁻ y, ENNReal.ofReal (1 + m y) * X y ∂κ)
    (hX : ∀ᵐ y ∂κ, Z y ≤ X y) (hW : W ≤ T) :
    ∫⁻ y, ENNReal.ofReal ((1 + m y) / 2) * Z y + ENNReal.ofReal ((1 - m y) / 2) * W ∂κ ≤ T := by
  have hmle : ∀ y, -(1/2:ℝ) ≤ m y ∧ m y ≤ 1/2 := fun y => abs_le.1 (hm y)
  set a : β → ℝ≥0∞ := fun y => ENNReal.ofReal ((1 + m y) / 2) with ha
  set b : β → ℝ≥0∞ := fun y => ENNReal.ofReal ((1 - m y) / 2) with hb
  have ham : Measurable a :=
    ENNReal.measurable_ofReal.comp ((measurable_const.add hmm).div_const _)
  have hbm : Measurable b :=
    ENNReal.measurable_ofReal.comp ((measurable_const.sub hmm).div_const _)
  have h2a : ∀ y, ENNReal.ofReal (1 + m y) = 2 * a y := by
    intro y
    rw [ha, show (1 + m y) = 2 * ((1 + m y) / 2) by ring, ENNReal.ofReal_mul (by norm_num)]
    simp
  have hab : ∀ y, a y + b y = 1 := by
    intro y
    rw [ha, hb, ← ENNReal.ofReal_add (by linarith [hmle y]) (by linarith [hmle y])]
    rw [show (1 + m y) / 2 + (1 - m y) / 2 = 1 by ring, ENNReal.ofReal_one]
  set I := ∫⁻ y, a y * X y ∂κ with hI
  have haX : Measurable (fun y => a y * X y) := ham.mul hXm
  have hT : T = 2 * I := by
    rw [hK2, hI, ← lintegral_const_mul _ haX]
    refine lintegral_congr fun y => ?_
    rw [h2a, mul_assoc]
  have hJ : ∫⁻ y, a y ∂κ = 2⁻¹ := by
    have : 2 * ∫⁻ y, a y ∂κ = 1 := by
      rw [← lintegral_const_mul _ ham, ← hK1]
      exact lintegral_congr fun y => (h2a y).symm
    calc ∫⁻ y, a y ∂κ = 2⁻¹ * (2 * ∫⁻ y, a y ∂κ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ = 2⁻¹ := by rw [this, mul_one]
  have hB : ∫⁻ y, b y ∂κ = 2⁻¹ := by
    have : ∫⁻ y, a y ∂κ + ∫⁻ y, b y ∂κ = 1 := by
      rw [← lintegral_add_left ham]
      simp only [hab, lintegral_const, measure_univ, mul_one]
    rw [hJ, ← ENNReal.inv_two_add_inv_two] at this
    exact (ENNReal.add_right_inj (ENNReal.inv_ne_top.2 two_ne_zero)).1 this
  calc ∫⁻ y, a y * Z y + b y * W ∂κ ≤ ∫⁻ y, a y * X y + b y * T ∂κ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hX] with y hy
        gcongr
    _ = I + (∫⁻ y, b y ∂κ) * T := by
        rw [lintegral_add_left haX, lintegral_mul_const _ hbm]
    _ = T := by
        rw [hB, hT, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul, two_mul]

theorem aux_rs_Psi_W {d : ℕ} (P : Protocol d) (F : CoinFactory)
    (c : ℕ → aux_rs_Hist P × P.Outcome → Vec (gaussDim d)) (n : ℕ) (θ : Vec (gaussDim d))
    (κ₀ : ℕ → Kernel (aux_rs_Hist P) P.Outcome) (ρ : State d) (Cf : ℝ)
    (hF : ∀ m ∈ Set.Icc (-(1/2 : ℝ)) (1/2), factoryTerminates F (cdf (gaussianReal 0 1) m) ∧
      factoryTrue F (cdf (gaussianReal 0 1) m) = ENNReal.ofReal ((1 + m) / 2) ∧
      factoryCost F (cdf (gaussianReal 0 1) m) ≤ ENNReal.ofReal Cf)
    (hκ : ∀ t, IsMarkovKernel (κ₀ t)) (hc : ∀ t, Measurable (c t))
    (hθ : ∀ t x, |dot (c t x) θ| ≤ 1/2)
    (htilt : ∀ t, transcriptLaw P ρ t ⊗ₘ aux_rs_K P ρ t =
      (transcriptLaw P ρ t ⊗ₘ κ₀ t).withDensity (fun x => ENNReal.ofReal (1 + dot (c t x) θ)))
    (A : Set (aux_rs_Hist P)) (hA : MeasurableSet A) :
    ∀ r t, t ≤ n → ∀ᵐ h ∂(transcriptLaw P ρ t),
      aux_rs_Psi P F c n θ 0 (A.indicator 1) κ₀ r t h ≤ aux_rs_Tgt P ρ A (n - t) t h := by
  have hg : Measurable (A.indicator (1 : aux_rs_Hist P → ℝ≥0∞)) := measurable_one.indicator hA
  intro r
  induction r with
  | zero =>
    intro t ht
    refine ae_of_all _ fun h => ?_
    rcases ht.lt_or_eq with ht | ht
    · rw [aux_rs_Psi_zero P F c n θ 0 (A.indicator 1) κ₀ t ht h]; exact bot_le
    · rw [aux_rs_Psi_done P F c n θ 0 (A.indicator 1) κ₀ hκ 0 t (ge_of_eq ht) h,
        show n - t = 0 by omega]
      simp only [aux_rs_Tgt, le_refl]
  | succ r ih =>
    intro t ht
    rcases ht.lt_or_eq with ht | ht
    swap
    · refine ae_of_all _ fun h => ?_
      rw [aux_rs_Psi_done P F c n θ 0 (A.indicator 1) κ₀ hκ (r+1) t (ge_of_eq ht) h,
        show n - t = 0 by omega]
      simp only [aux_rs_Tgt, le_refl]
    obtain ⟨k, hk⟩ : ∃ k, n - t = k + 1 := ⟨n - t - 1, by omega⟩
    have := aux_rs_transcript_prob P ρ t
    have := hκ t
    set f : aux_rs_Hist P × P.Outcome → ℝ≥0∞ := fun x => ENNReal.ofReal (1 + dot (c t x) θ)
      with hfdef
    have hf : Measurable f :=
      ENNReal.measurable_ofReal.comp (measurable_const.add ((aux_rs_measurable_dot θ).comp (hc t)))
    have hTm := aux_rs_measurable_Tgt P ρ A hA
    -- (a)
    have h1 : ∀ᵐ h ∂(transcriptLaw P ρ t), ∀ᵐ y ∂(κ₀ t h),
        aux_rs_Psi P F c n θ 0 (A.indicator 1) κ₀ r (t+1) (aux_rs_upd P t h y) ≤
          aux_rs_Tgt P ρ A k (t+1) (aux_rs_upd P t h y) := by
      have hih := ih (t+1) (by omega)
      rw [show n - (t+1) = k by omega] at hih
      have hQ := aux_rs_ae_succ P ρ t _ hih
      rw [htilt t] at hQ
      have hac : transcriptLaw P ρ t ⊗ₘ κ₀ t ≪ (transcriptLaw P ρ t ⊗ₘ κ₀ t).withDensity f := by
        refine withDensity_absolutelyContinuous' hf.aemeasurable (ae_of_all _ fun x => ?_)
        have := abs_le.1 (hθ t x)
        exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
      exact Measure.ae_ae_of_ae_compProd (p := fun x =>
        aux_rs_Psi P F c n θ 0 (A.indicator 1) κ₀ r (t+1) (aux_rs_upd P t x.1 x.2) ≤
          aux_rs_Tgt P ρ A k (t+1) (aux_rs_upd P t x.1 x.2)) (hac.ae_le hQ)
    -- (b)
    have h2 := ih t ht.le
    rw [hk] at h2
    -- (c), (d)
    have h3 := aux_rs_tilt_ae (transcriptLaw P ρ t) (aux_rs_K P ρ t) (κ₀ t) f hf (htilt t)
      (fun _ => 1) measurable_const
    have h4 := aux_rs_tilt_ae (transcriptLaw P ρ t) (aux_rs_K P ρ t) (κ₀ t) f hf (htilt t)
      (fun p => aux_rs_Tgt P ρ A k (t+1) (aux_rs_upd P t p.1 p.2))
      ((hTm k (t+1)).comp (aux_rs_measurable_upd P t))
    filter_upwards [h1, h2, h3, h4] with h ha hb hc1 hd
    simp only [lintegral_const, measure_univ, mul_one, hfdef] at hc1 hd
    rw [hk, aux_rs_Psi_succ P F c n θ 0 (A.indicator 1) κ₀ hκ hc hg r t ht h]
    have hmm : Measurable (fun y => dot (c t (h, y)) θ) :=
      (aux_rs_measurable_dot θ).comp ((hc t).comp measurable_prodMk_left)
    have hcong : ∀ y, (0 + 0 * aux_rs_EC F (aux_rs_pr P c θ t h y) +
        (∑' k, stopMass F (aux_rs_pr P c θ t h y) k true) *
          aux_rs_Psi P F c n θ 0 (A.indicator 1) κ₀ r (t+1) (aux_rs_upd P t h y) +
        (∑' k, stopMass F (aux_rs_pr P c θ t h y) k false) *
          aux_rs_Psi P F c n θ 0 (A.indicator 1) κ₀ r t h) =
        ENNReal.ofReal ((1 + dot (c t (h, y)) θ) / 2) *
          aux_rs_Psi P F c n θ 0 (A.indicator 1) κ₀ r (t+1) (aux_rs_upd P t h y) +
        ENNReal.ofReal ((1 - dot (c t (h, y)) θ) / 2) *
          aux_rs_Psi P F c n θ 0 (A.indicator 1) κ₀ r t h := by
      intro y
      obtain ⟨-, e1, e2⟩ := aux_rs_fac_facts F Cf hF _ (hθ t (h, y))
      simp only [aux_rs_pr, e1, e2, zero_mul, zero_add]
    rw [lintegral_congr hcong]
    exact aux_rsw_step (κ₀ t h) _ hmm (fun y => hθ t (h, y))
      (fun y => aux_rs_Tgt P ρ A k (t+1) (aux_rs_upd P t h y)) _
      ((hTm k (t+1)).comp ((aux_rs_measurable_upd P t).comp measurable_prodMk_left)) _ _
      hc1.symm (by rw [← hd]; rfl) ha hb


section Policy
variable {d : ℕ} (P : Protocol d) (F : CoinFactory)
  (c : ℕ → aux_rs_Hist P × P.Outcome → Vec (gaussDim d)) (n N : ℕ)
  (κ₀ : ℕ → Kernel (aux_rs_Hist P) P.Outcome)

def aux_rs_h0 (r : P.Seed) : aux_rs_Hist P := (r, fun _ => Sum.inl ())

theorem aux_rs_measurable_h0 : Measurable (aux_rs_h0 P) := measurable_id.prodMk measurable_const

def aux_rs_init (s : P.Seed × aux_rs_Tree P F) : aux_rs_X P F :=
  ((s.2, aux_rs_h0 P s.1), (0, N+1, none))

theorem aux_rs_measurable_init : Measurable (aux_rs_init P F N) :=
  (measurable_snd.prodMk ((aux_rs_measurable_h0 P).comp measurable_fst)).prodMk measurable_const

def aux_rs_seedLaw : Measure (P.Seed × aux_rs_Tree P F) :=
  P.seedLaw ⊗ₘ (aux_rs_treeK P F κ₀ (N+1) 0).comap (aux_rs_h0 P) (aux_rs_measurable_h0 P)

theorem aux_rs_seedLaw_prob (hκ : ∀ t, IsMarkovKernel (κ₀ t)) :
    IsProbabilityMeasure (aux_rs_seedLaw P F N κ₀) := by
  have := P.seed_probability
  have := aux_rs_treeK_markov P F κ₀ hκ (N+1) 0
  unfold aux_rs_seedLaw; infer_instance

/-- The simulating query policy. -/
def aux_rs_S (hκ : ∀ t, IsMarkovKernel (κ₀ t)) (hc : ∀ t, Measurable (c t)) :
    QueryPolicy (gaussDim d) (aux_rs_Hist P) where
  Seed := P.Seed × aux_rs_Tree P F
  seedMS := inferInstance
  seedLaw := aux_rs_seedLaw P F N κ₀
  seed_probability := aux_rs_seedLaw_prob P F N κ₀ hκ
  query j sz := aux_rs_q P F c n (aux_rs_run (aux_rs_init P F N) (aux_rs_tr P F n) sz.1 sz.2 j)
  measurable_query j i := (measurable_pi_apply i).comp ((aux_rs_measurable_q P F c n hc).comp
    (aux_rs_measurable_run _ (aux_rs_measurable_init P F N) _ (aux_rs_measurable_tr P F n) j))
  output sz := (aux_rs_run (aux_rs_init P F N) (aux_rs_tr P F n) sz.1 sz.2 N).1.2
  measurable_output := (measurable_snd.comp measurable_fst).comp
    (aux_rs_measurable_run _ (aux_rs_measurable_init P F N) _ (aux_rs_measurable_tr P F n) N)

theorem aux_rs_Vb_done (θ : Vec (gaussDim d)) (ρ0 : ℝ≥0∞) (g : aux_rs_Hist P → ℝ≥0∞)
    (r : ℕ) (T : aux_rs_Tree P F) (t : ℕ) (h : aux_rs_Hist P) (ht : n ≤ t) :
    aux_rs_Vb P F c n θ ρ0 g r T t h = g h := by
  cases r <;> simp only [aux_rs_Vb, if_pos ht]

theorem aux_rs_V_done (θ : Vec (gaussDim d)) (ρ0 : ℝ≥0∞) (g : aux_rs_Hist P → ℝ≥0∞)
    (x : aux_rs_X P F) (ht : n ≤ x.2.1) : aux_rs_V P F c n θ ρ0 g x = g x.1.2 := by
  rcases x with ⟨⟨T, h⟩, ⟨t, r, ph⟩⟩
  cases ph with
  | none => exact aux_rs_Vb_done P F c n θ ρ0 g r T t h ht
  | some γ => simp only [aux_rs_V, if_pos ht]

theorem aux_rs_int_init (θ : Vec (gaussDim d)) (ρ0 : ℝ≥0∞) (g : aux_rs_Hist P → ℝ≥0∞)
    (hκ : ∀ t, IsMarkovKernel (κ₀ t)) (hc : ∀ t, Measurable (c t)) (hg : Measurable g) :
    ∫⁻ s, aux_rs_V P F c n θ ρ0 g (aux_rs_init P F N s) ∂(aux_rs_seedLaw P F N κ₀) =
      ∫⁻ r, aux_rs_Psi P F c n θ ρ0 g κ₀ (N+1) 0 (aux_rs_h0 P r) ∂P.seedLaw := by
  have := P.seed_probability
  have := aux_rs_treeK_markov P F κ₀ hκ (N+1) 0
  have hm : Measurable (fun s : P.Seed × aux_rs_Tree P F =>
      aux_rs_Vb P F c n θ ρ0 g (N+1) s.2 0 (aux_rs_h0 P s.1)) :=
    (aux_rs_measurable_Vb P F c n θ ρ0 g hc hg (N+1) 0).comp
      (measurable_snd.prodMk ((aux_rs_measurable_h0 P).comp measurable_fst))
  show ∫⁻ s, aux_rs_Vb P F c n θ ρ0 g (N+1) s.2 0 (aux_rs_h0 P s.1) ∂(aux_rs_seedLaw P F N κ₀) = _
  unfold aux_rs_seedLaw
  rw [Measure.lintegral_compProd hm]
  rfl

end Policy

theorem aux_rs_measurable_iter {X : Type*} [MeasurableSpace X] {D : ℕ} (q : X → Vec D)
    (hq : Measurable q) (tr : X → Bool → X) (htr : ∀ b, Measurable (fun x => tr x b))
    (θ : Vec D) (g : X → ℝ≥0∞) (hg : Measurable g) :
    ∀ j, Measurable ((aux_rs_Mop q tr θ)^[j] g) := by
  intro j
  induction j with
  | zero => exact hg
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact aux_rs_measurable_Mop q hq tr htr θ _ ih

theorem aux_rs_core (F : CoinFactory) (Cf : ℝ) (hCf : 0 < Cf)
    (hF : ∀ m ∈ Set.Icc (-(1/2 : ℝ)) (1/2), factoryTerminates F (cdf (gaussianReal 0 1) m) ∧
      factoryTrue F (cdf (gaussianReal 0 1) m) = ENNReal.ofReal ((1 + m) / 2) ∧
      factoryCost F (cdf (gaussianReal 0 1) m) ≤ ENNReal.ofReal Cf)
    {d : ℕ} (P : Protocol d) (n N : ℕ) (hN : 4 * (n : ℝ) * (1 + Cf) * 100 ≤ (N : ℝ) + 1)
    (κ₀ : ℕ → Kernel (aux_rs_Hist P) P.Outcome)
    (c : ℕ → aux_rs_Hist P × P.Outcome → Vec (gaussDim d))
    (hκ : ∀ t, IsMarkovKernel (κ₀ t)) (hc : ∀ t, Measurable (c t))
    (θ : Vec (gaussDim d)) (ρ : State d) (hθ : ∀ t x, |dot (c t x) θ| ≤ 1/2)
    (htilt : ∀ t, transcriptLaw P ρ t ⊗ₘ aux_rs_K P ρ t =
      (transcriptLaw P ρ t ⊗ₘ κ₀ t).withDensity (fun x => ENNReal.ofReal (1 + dot (c t x) θ))) :
    ∃ α : Measure (aux_rs_Hist P),
      α ≤ queryOutputLawAt (aux_rs_S P F c n N κ₀ hκ hc) N θ ∧ α ≤ transcriptLaw P ρ n ∧
      ENNReal.ofReal (99/100) ≤ α Set.univ := by
  set S := aux_rs_S P F c n N κ₀ hκ hc with hSdef
  set q := aux_rs_q P F c n
  set tr := aux_rs_tr P F n
  set init := aux_rs_init P F N
  set M := aux_rs_Mop q tr θ with hM
  have hinit : Measurable init := aux_rs_measurable_init P F N
  have hq : Measurable q := aux_rs_measurable_q P F c n hc
  have htr := aux_rs_measurable_tr P F n
  have hS : ∀ j s z, S.query j (s, z) = q (aux_rs_run init tr s z j) := fun _ _ _ => rfl
  set R : S.Seed × (Fin N → ℝ) → aux_rs_X P F :=
    fun x => aux_rs_run init tr x.1 (responsePrefix x.2 N) N with hR
  have hRm : Measurable R := (aux_rs_measurable_run init hinit tr htr N).comp
    (measurable_fst.prodMk ((aux_rsA_measurable_prefix N).comp measurable_snd))
  have hlaw : ∀ g : aux_rs_X P F → ℝ≥0∞, Measurable g →
      ∫⁻ x, g (R x) ∂(queryLawAt S N θ) = ∫⁻ s, (M^[N] g) (init s) ∂(aux_rs_seedLaw P F N κ₀) :=
    fun g hg => aux_rs_lawA S init hinit q hq tr htr hS θ N g hg
  have hsetD : ∀ G : Set aux_rs_Dd, MeasurableSet G := fun G => (Set.to_countable G).measurableSet
  set Dn : Set (aux_rs_X P F) := Prod.snd ⁻¹' {δ : aux_rs_Dd | n ≤ δ.1} with hDn
  have hDnm : MeasurableSet Dn := measurable_snd (hsetD _)
  set Out : S.Seed × (Fin N → ℝ) → aux_rs_Hist P := fun x => (R x).1.2 with hOutdef
  have hOut : Measurable Out := (measurable_snd.comp measurable_fst).comp hRm
  have := aux_rs_seedLaw_prob P F N κ₀ hκ
  have := P.seed_probability
  have hμ0 : transcriptLaw P ρ 0 = P.seedLaw.map (aux_rs_h0 P) := rfl
  refine ⟨((queryLawAt S N θ).restrict (R ⁻¹' Dn)).map Out, ?_, ?_, ?_⟩
  · exact Measure.map_mono Measure.restrict_le_self hOut
  · rw [Measure.le_iff]
    intro A hA
    set DA : Set (aux_rs_X P F) := Dn ∩ (fun y => y.1.2) ⁻¹' A with hDA
    have hDAm : MeasurableSet DA := hDnm.inter ((measurable_snd.comp measurable_fst) hA)
    rw [Measure.map_apply hOut hA, Measure.restrict_apply (hOut hA)]
    have e1 : Out ⁻¹' A ∩ R ⁻¹' Dn = R ⁻¹' DA := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, hDA, hOutdef]; tauto
    rw [e1, ← lintegral_indicator_one (hRm hDAm)]
    have e2 : ∫⁻ x, (R ⁻¹' DA).indicator 1 x ∂(queryLawAt S N θ) =
        ∫⁻ x, DA.indicator 1 (R x) ∂(queryLawAt S N θ) := rfl
    rw [e2, hlaw _ (measurable_one.indicator hDAm)]
    set VW := aux_rs_V P F c n θ 0 (A.indicator 1) with hVW
    have hVsup : M VW ≤ VW := fun x => by
      have := aux_rs_V_eq P F c n θ 0 (A.indicator 1) x
      rw [zero_mul, add_zero] at this; exact this.le
    have hgV : DA.indicator 1 ≤ VW := fun y => by
      by_cases hy : y ∈ DA
      · rw [Set.indicator_of_mem hy, hVW, aux_rs_V_done P F c n θ 0 _ y hy.1]
        have hy2 : y.1.2 ∈ A := hy.2
        rw [Set.indicator_of_mem hy2]; simp
      · rw [Set.indicator_of_notMem hy]; exact zero_le
    calc _ ≤ ∫⁻ s, VW (init s) ∂(aux_rs_seedLaw P F N κ₀) :=
          lintegral_mono fun s => aux_rs_Mop_super q tr θ VW _ hVsup hgV N (init s)
      _ = ∫⁻ r, aux_rs_Psi P F c n θ 0 (A.indicator 1) κ₀ (N+1) 0 (aux_rs_h0 P r) ∂P.seedLaw :=
          aux_rs_int_init P F c n N κ₀ θ 0 _ hκ hc (measurable_one.indicator hA)
      _ = ∫⁻ h, aux_rs_Psi P F c n θ 0 (A.indicator 1) κ₀ (N+1) 0 h ∂(transcriptLaw P ρ 0) := by
          rw [hμ0, lintegral_map (aux_rs_measurable_Psi P F c n θ 0 _ κ₀ hκ hc
            (measurable_one.indicator hA) (N+1) 0) (aux_rs_measurable_h0 P)]
      _ ≤ ∫⁻ h, aux_rs_Tgt P ρ A (n - 0) 0 h ∂(transcriptLaw P ρ 0) :=
          lintegral_mono_ae (aux_rs_Psi_W P F c n θ κ₀ ρ Cf hF hκ hc hθ htilt A hA (N+1) 0
            (Nat.zero_le _))
      _ = transcriptLaw P ρ n A := by
          rw [aux_rs_Tgt_int P ρ A hA (n - 0) 0]; congr 2; omega
  · rw [Measure.map_apply hOut MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, ← lintegral_indicator_one (hRm hDnm)]
    have e2 : ∫⁻ x, (R ⁻¹' Dn).indicator 1 x ∂(queryLawAt S N θ) =
        ∫⁻ x, Dn.indicator 1 (R x) ∂(queryLawAt S N θ) := rfl
    rw [e2, hlaw _ (measurable_one.indicator hDnm)]
    set Ld : aux_rs_X P F → ℝ≥0∞ := Dn.indicator 1 with hLd
    set Lv : aux_rs_X P F → ℝ≥0∞ := aux_rs_liveI P F n with hLv
    set Fs : Set (aux_rs_X P F) := Prod.snd ⁻¹' {δ : aux_rs_Dd | δ.1 < n ∧ δ.2.1 = 0} with hFs
    set Lf : aux_rs_X P F → ℝ≥0∞ := Fs.indicator 1 with hLf
    have hpart : Ld + Lv + Lf = 1 := by
      funext y
      simp only [Pi.add_apply, Pi.one_apply, hLd, hLv, hLf, hDn, hFs, aux_rs_liveI, Set.indicator,
        Set.mem_preimage, Set.mem_ofPred_eq]
      by_cases h1 : n ≤ y.2.1
      · have : ¬ y.2.1 < n := not_lt.mpr h1
        simp [h1, this]
      · have h1' : y.2.1 < n := not_le.mp h1
        by_cases h2 : y.2.2.1 = 0
        · simp [h1, h2]
        · have h2' : 0 < y.2.2.1 := Nat.pos_of_ne_zero h2
          simp [h1, h1', h2, h2']
    have hLf0 : ∀ x : aux_rs_X P F, 0 < x.2.2.1 → Lf x = 0 := by
      intro x hx
      refine Set.indicator_of_notMem ?_ _
      intro h
      have h2 : x.2.2.1 = 0 := h.2
      omega
    have hsum : ∀ s, (M^[N] Ld) (init s) + (M^[N] Lv) (init s) = 1 := by
      intro s
      have hone : (M^[N] (Ld + Lv + Lf)) (init s) = 1 := by
        rw [hpart]; exact congrFun (aux_rs_Mop_iter_one q tr θ N) (init s)
      rw [aux_rs_Mop_iter_add, aux_rs_Mop_iter_add] at hone
      have h0 : (M^[N] Lf) (init s) = 0 :=
        aux_rs_Mop_fail q tr θ (fun y => y.2.2.1) (fun x b => aux_rs_rk_tr P F n x b) Lf
          hLf0 N (init s) (by show N < N + 1; omega)
      rw [Pi.add_apply, Pi.add_apply, h0, add_zero] at hone; exact hone
    set VY := aux_rs_V P F c n θ 1 0 with hVY
    have hVY : ∀ x, M VY x + Lv x ≤ VY x := fun x => by
      have := aux_rs_V_eq P F c n θ 1 0 x
      rw [one_mul] at this; exact this.le
    have hbound : ∀ s, ((N : ℝ≥0∞) + 1) * (M^[N] Lv) (init s) ≤ VY (init s) :=
      fun s => aux_rs_Mop_time q tr θ VY Lv hVY (fun x => aux_rs_liveI_super P F c n θ x) N (init s)
    have hmLd := aux_rs_measurable_iter q hq tr htr θ Ld (measurable_one.indicator hDnm) N
    have hmLv := aux_rs_measurable_iter q hq tr htr θ Lv (by
      have : Lv = (Prod.snd ⁻¹' {δ : aux_rs_Dd | δ.1 < n ∧ 0 < δ.2.1}).indicator 1 := by
        funext y; simp only [hLv, aux_rs_liveI, Set.indicator, Set.mem_preimage, Set.mem_ofPred_eq]; rfl
      rw [this]; exact measurable_one.indicator (measurable_snd (hsetD _))) N
    set a := ∫⁻ s, (M^[N] Ld) (init s) ∂(aux_rs_seedLaw P F N κ₀) with ha
    set b := ∫⁻ s, (M^[N] Lv) (init s) ∂(aux_rs_seedLaw P F N κ₀) with hb
    have hab : a + b = 1 := by
      have hm1 : Measurable (fun s => (M^[N] Ld) (init s)) := hmLd.comp hinit
      rw [ha, hb, ← lintegral_add_left hm1]
      simp_rw [hsum]; simp
    have hbY : ((N : ℝ≥0∞) + 1) * b ≤ ENNReal.ofReal (4 * (n : ℝ) * (1 + Cf)) := by
      have hm2 : Measurable (fun s => (M^[N] Lv) (init s)) := hmLv.comp hinit
      rw [hb, ← lintegral_const_mul _ hm2]
      calc _ ≤ ∫⁻ s, VY (init s) ∂(aux_rs_seedLaw P F N κ₀) := lintegral_mono fun s => hbound s
        _ = ∫⁻ r, aux_rs_Psi P F c n θ 1 0 κ₀ (N+1) 0 (aux_rs_h0 P r) ∂P.seedLaw :=
            aux_rs_int_init P F c n N κ₀ θ 1 0 hκ hc measurable_const
        _ ≤ ∫⁻ r, ENNReal.ofReal (4 * ((n - 0 : ℕ) : ℝ) * (1 + Cf)) ∂P.seedLaw :=
            lintegral_mono fun r => aux_rs_Psi_Y P F c n θ κ₀ Cf hCf hF hκ hc hθ (N+1) 0 _
        _ = _ := by rw [lintegral_const, measure_univ, mul_one, Nat.sub_zero]
    have hb1 : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
    have ha1 : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
    have hreal : a.toReal + b.toReal = 1 := by
      rw [← ENNReal.toReal_add ha1 hb1, hab, ENNReal.toReal_one]
    have hbr : ((N : ℝ) + 1) * b.toReal ≤ 4 * (n : ℝ) * (1 + Cf) := by
      have h4 : 0 ≤ 4 * (n : ℝ) * (1 + Cf) := by
        have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have : 0 ≤ 1 + Cf := by linarith
        positivity
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbY
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal h4, ENNReal.toReal_add (by simp) (by simp),
        ENNReal.toReal_natCast, ENNReal.toReal_one] at this
    have hb0 : 0 ≤ b.toReal := ENNReal.toReal_nonneg
    have hbs : b.toReal ≤ 1/100 := by
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      by_contra hcon
      push Not at hcon
      nlinarith
    rw [← ENNReal.ofReal_toReal ha1]
    exact ENNReal.ofReal_le_ofReal (by linarith)

theorem solution (F : CoinFactory) (Cf : ℝ) (hCf : 0 < Cf)
    (hF : ∀ m ∈ Set.Icc (-(1/2 : ℝ)) (1/2), factoryTerminates F (cdf (gaussianReal 0 1) m) ∧
      factoryTrue F (cdf (gaussianReal 0 1) m) = ENNReal.ofReal ((1 + m) / 2) ∧
      factoryCost F (cdf (gaussianReal 0 1) m) ≤ ENNReal.ofReal Cf) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (E : Encoding d) (n : ℕ) (P : Protocol d)
      (κ₀ : ℕ → Kernel (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) P.Outcome)
      (c : ℕ → (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) × P.Outcome → Vec (gaussDim d)),
      (∀ t, IsMarkovKernel (κ₀ t)) → (∀ t, Measurable (c t)) →
      (∀ t x, normSq (c t x) ≤ (d : ℝ)^2) →
      ∃ S : QueryPolicy (gaussDim d) (P.Seed × (ℕ → (Unit ⊕ P.Outcome))),
        IsBoundedQuery S (d : ℝ) ∧
        ∀ θ (hρ : ProjectiveMeasurementEquilibration.IsDensityMatrix (encoded E θ)),
          (∀ t x, |dot (c t x) θ| ≤ 1/2) →
          (∀ t, (transcriptLaw P ⟨encoded E θ,hρ⟩ t) ⊗ₘ
              (P.step t).comap (fun h => ((⟨encoded E θ,hρ⟩ : State d), h)) measurable_prodMk_left =
            ((transcriptLaw P ⟨encoded E θ,hρ⟩ t) ⊗ₘ κ₀ t).withDensity
              (fun x => ENNReal.ofReal (1 + dot (c t x) θ))) →
          ∃ α : Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome))),
            α ≤ queryOutputLawAt S ⌈C*(n : ℝ)⌉₊ θ ∧ α ≤ transcriptLaw P ⟨encoded E θ,hρ⟩ n ∧
            ENNReal.ofReal (99/100) ≤ α Set.univ := by
  refine ⟨400 * (Cf + 1), by positivity, fun d E n P κ₀ c hκ hcm hcb => ?_⟩
  refine ⟨aux_rs_S P F c n ⌈400 * (Cf + 1) * (n : ℝ)⌉₊ κ₀ hκ hcm,
    ⟨Nat.cast_nonneg d, fun j h => aux_rs_q_bound P F c n hcb _⟩, fun θ hρ hθ htilt => ?_⟩
  have hN : 4 * (n : ℝ) * (1 + Cf) * 100 ≤ (⌈400 * (Cf + 1) * (n : ℝ)⌉₊ : ℝ) + 1 := by
    have := Nat.le_ceil (400 * (Cf + 1) * (n : ℝ))
    nlinarith
  exact aux_rs_core F Cf hCf hF P n _ hN κ₀ c hκ hcm θ ⟨encoded E θ, hρ⟩ hθ htilt
