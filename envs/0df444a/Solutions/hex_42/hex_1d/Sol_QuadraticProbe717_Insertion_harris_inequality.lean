-- Prove2me | solution 1 for QuadraticProbe717.Insertion.harris_inequality
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:11:32.396729+00:00
-- url     : https://prove2.me/submissions/df7b0c51-267b-4d27-8177-a44c595b2737

import Definitions.hex_10.hex_bd.Def_QuadraticProbe717_Insertion_association

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace QuadraticProbe717.Insertion

private lemma null_of_null_sections {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {s : Set (α × β)}
    (hs : NullMeasurableSet s (μ.prod ν)) (h : ∀ x, ν (Prod.mk x ⁻¹' s) = 0) :
    μ.prod ν s = 0 := by
  obtain ⟨t, ht, heq⟩ := hs
  rw [measure_congr heq, Measure.measure_prod_null ht]
  filter_upwards [Measure.ae_ae_of_ae_prod heq] with x hx
  have hsections : Prod.mk x ⁻¹' s =ᵐ[ν] Prod.mk x ⁻¹' t := hx
  change ν (Prod.mk x ⁻¹' t) = 0
  rw [← measure_congr hsections, h x]

-- Rational sections determine a monotone cut up to one possible boundary point.
-- At atoms of the real marginal we also use the exact section.
private lemma aemeasurable_of_monotone_sections {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (ν : Measure ℝ) [SFinite ν] (F : α → ℝ → ℝ)
    (hreal : ∀ x, Monotone (F x)) (hsections : ∀ t, AEMeasurable (fun x => F x t) μ) :
    AEMeasurable (fun z : α × ℝ => F z.1 z.2) (μ.prod ν) := by
  classical
  apply NullMeasurable.aemeasurable
  change Measurable (fun z : NullMeasurableSpace (α × ℝ) (μ.prod ν) => F z.1 z.2)
  apply measurable_of_Ioi
  intro c
  let atoms : Set ℝ := {t | 0 < ν {t}}
  have hatoms : atoms.Countable := by
    simpa only [atoms, id_eq, Set.ofPred_eq_eq_singleton] using
      (Measure.countable_meas_level_set_pos (μ := ν) (g := id) measurable_id)
  let L : Set (α × ℝ) := ⋃ q : ℚ, {x | c < F x q} ×ˢ Ioi (q : ℝ)
  let R : Set (α × ℝ) := ⋃ q : ℚ, {x | F x q ≤ c} ×ˢ Iio (q : ℝ)
  let A : Set (α × ℝ) := ⋃ t ∈ atoms, {x | c < F x t} ×ˢ {t}
  let B : Set (α × ℝ) := (L ∪ R)ᶜ \ (univ ×ˢ atoms)
  have hL : NullMeasurableSet L (μ.prod ν) :=
    .iUnion fun q => (nullMeasurableSet_lt aemeasurable_const (hsections q)).prod
      measurableSet_Ioi.nullMeasurableSet
  have hR : NullMeasurableSet R (μ.prod ν) :=
    .iUnion fun q => (nullMeasurableSet_le (hsections q) aemeasurable_const).prod
      measurableSet_Iio.nullMeasurableSet
  have hA : NullMeasurableSet A (μ.prod ν) :=
    .biUnion hatoms fun t _ => (nullMeasurableSet_lt aemeasurable_const (hsections t)).prod
      (measurableSet_singleton t).nullMeasurableSet
  have hB : μ.prod ν B = 0 := by
    apply null_of_null_sections ((hL.union hR).compl.diff
      (MeasurableSet.univ.prod hatoms.measurableSet).nullMeasurableSet)
    intro x
    let S : Set ℝ := Prod.mk x ⁻¹' B
    have noAtom : ∀ t ∈ S, ν {t} = 0 := by
      intro t ht
      change (x, t) ∈ B at ht
      exact nonpos_iff_eq_zero.mp (le_of_not_gt (fun ha => ht.2 ⟨mem_univ x, ha⟩))
    have notLt : ∀ a ∈ S, ∀ b ∈ S, ¬ a < b := by
      intro a ha b hb hab
      obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
      change (x, a) ∈ B at ha
      change (x, b) ∈ B at hb
      by_cases hq : c < F x q
      · exact hb.1 (Or.inl (mem_iUnion.2 ⟨q, hq, hqb⟩))
      · exact ha.1 (Or.inr (mem_iUnion.2 ⟨q, le_of_not_gt hq, haq⟩))
    change ν S = 0
    by_cases hS : S.Nonempty
    · obtain ⟨t, ht⟩ := hS
      exact measure_mono_null (fun a ha => mem_singleton_iff.2
        (le_antisymm (le_of_not_gt (notLt t ht a ha)) (le_of_not_gt (notLt a ha t ht))))
        (noAtom t ht)
    · simp [not_nonempty_iff_eq_empty.mp hS]
  change NullMeasurableSet _ (μ.prod ν)
  apply (hL.union hA).congr
  have hB' : ∀ᵐ z ∂μ.prod ν, z ∉ B := by
    rw [ae_iff]
    simpa using hB
  filter_upwards [hB'] with z hz
  change (z ∈ L ∪ A) = (c < F z.1 z.2)
  apply propext
  constructor
  · rintro (hzL | hzA)
    · obtain ⟨q, hq, hqz⟩ := mem_iUnion.1 hzL
      exact hq.trans_le (hreal z.1 hqz.le)
    · obtain ⟨t, hzA⟩ := mem_iUnion.1 hzA
      obtain ⟨_, ht, htz⟩ := mem_iUnion.1 hzA
      have he : z.2 = t := htz
      simpa [he] using ht
  · intro hf
    by_cases ht : z.2 ∈ atoms
    · exact Or.inr (mem_iUnion.2 ⟨z.2, mem_iUnion.2 ⟨ht, hf, rfl⟩⟩)
    · apply Or.inl
      by_contra hzL
      apply hz
      refine ⟨?_, fun h => ht h.2⟩
      rintro (hzL' | hzR)
      · exact hzL hzL'
      · obtain ⟨q, hq, hqz⟩ := mem_iUnion.1 hzR
        exact (not_lt_of_ge ((hreal z.1 hqz.le).trans hq)) hf

private lemma split_pi {n : ℕ} (μ : Fin (n + 1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun p : ℝ × (Fin n → ℝ) => Fin.cons p.1 p.2)
      ((μ 0).prod (Measure.pi (fun i => μ i.succ))) (Measure.pi μ) := by
  convert (measurePreserving_piFinSuccAbove μ 0).symm using 1
  · funext p
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  · simp

private lemma aemeasurable_monotone_pi {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {f : (Fin n → ℝ) → ℝ} (hf : Monotone f) :
    AEMeasurable f (Measure.pi μ) := by
  induction n with
  | zero =>
      have he : f = fun _ => f (fun i => i.elim0) := by
        funext x
        rw [Subsingleton.elim x (fun i => i.elim0)]
      rw [he]
      exact aemeasurable_const
  | succ n ih =>
      let ν := Measure.pi (fun i : Fin n => μ i.succ)
      have hp : AEMeasurable (fun p : (Fin n → ℝ) × ℝ => f (Fin.cons p.2 p.1))
          (ν.prod (μ 0)) := by
        apply aemeasurable_of_monotone_sections ν (μ 0) (fun x t => f (Fin.cons t x))
        · intro x t u htu
          exact hf (Fin.cons_le_cons.2 ⟨htu, le_rfl⟩)
        · intro t
          exact ih (fun i => μ i.succ) (fun x y hxy => hf (Fin.cons_le_cons.2 ⟨le_rfl, hxy⟩))
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hpres : MeasurePreserving (fun x => (e x).swap) (Measure.pi μ) (ν.prod (μ 0)) :=
        Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove μ 0)
      convert hp.comp_quasiMeasurePreserving hpres.quasiMeasurePreserving using 1
      funext x
      change f x = f (Fin.cons (e x).1 (e x).2)
      congr 1
      exact (Fin.cons_self_tail x).symm

private lemma integrable_of_abs_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEMeasurable f μ)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x)

private lemma covariance_formula {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    covariance f g μ = (∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  let a := ∫ x, f x ∂μ
  let b := ∫ x, g x ∂μ
  have h₁ := hf.mul_const b
  have h₂ := hg.const_mul a
  have h₃ : Integrable (fun _ : α => a * b) μ := integrable_const _
  change (∫ x, (f x - a) * (g x - b) ∂μ) = _
  simp only [sub_mul, mul_sub]
  erw [integral_sub (hfg.sub h₂) (h₁.sub h₃), integral_sub hfg h₂, integral_sub h₁ h₃]
  simp only [integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul]
  change (∫ x, f x * g x ∂μ) - a * b - (a * b - a * b) = _
  rw [sub_self, sub_zero]

-- Integrating the product of two differences against two independent copies.
private lemma integral_mul_ge_real (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfi : Integrable f μ) (hgi : Integrable g μ)
    (hfgi : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ := by
  have hsplit (z : ℝ × ℝ) :
      (f z.1 - f z.2) * (g z.1 - g z.2) =
        (f z.1 * g z.1 + f z.2 * g z.2) - f z.1 * g z.2 - g z.1 * f z.2 := by ring
  have hpos : 0 ≤ ∫ z : ℝ × ℝ, (f z.1 - f z.2) * (g z.1 - g z.2) ∂μ.prod μ := by
    apply integral_nonneg
    intro z
    rcases le_total z.1 z.2 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf h)) (sub_nonpos.mpr (hg h))
    · exact mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))
  have h1 := hfgi.comp_fst μ
  have h2 := hfgi.comp_snd μ
  have h3 := hfi.mul_prod hgi
  have h4 := hgi.mul_prod hfi
  simp_rw [hsplit] at hpos
  erw [integral_sub ((h1.add h2).sub h3) h4, integral_sub (h1.add h2) h3,
    integral_add h1 h2] at hpos
  rw [integral_fun_fst (fun x => f x * g x), integral_fun_snd (fun x => f x * g x),
    integral_prod_mul f g, integral_prod_mul g f] at hpos
  simp only [probReal_univ, one_smul] at hpos
  linarith only [hpos, mul_comm (∫ x, f x ∂μ) (∫ x, g x ∂μ)]

private lemma integral_pi_succ {n : ℕ} (μ : Fin (n + 1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : AEMeasurable f (Measure.pi μ)) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    (∫ x, f x ∂Measure.pi μ) =
      ∫ t, (∫ x, f (Fin.cons t x) ∂Measure.pi (fun i => μ i.succ)) ∂μ 0 := by
  have h := split_pi μ
  have hm := hf.comp_quasiMeasurePreserving h.quasiMeasurePreserving
  calc
    (∫ x, f x ∂Measure.pi μ) =
        ∫ p : ℝ × (Fin n → ℝ), f (Fin.cons p.1 p.2)
          ∂(μ 0).prod (Measure.pi (fun i => μ i.succ)) := by
      rw [← h.map_eq, integral_map h.measurable.aemeasurable]
      rw [h.map_eq]
      exact hf.aestronglyMeasurable
    _ = _ := integral_prod _ (integrable_of_abs_bound hm (fun p => hC (Fin.cons p.1 p.2)))

private lemma integral_mul_ge_pi_bounded {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {f g : (Fin n → ℝ) → ℝ}
    (hf : Monotone f) (hg : Monotone g) {Cf Cg : ℝ}
    (hCf : ∀ x, |f x| ≤ Cf) (hCg : ∀ x, |g x| ≤ Cg) :
    (∫ x, f x ∂Measure.pi μ) * (∫ x, g x ∂Measure.pi μ) ≤
      ∫ x, f x * g x ∂Measure.pi μ := by
  induction n with
  | zero =>
      let x₀ : Fin 0 → ℝ := fun i => i.elim0
      have hconst (v : (Fin 0 → ℝ) → ℝ) : v = fun _ => v x₀ := by
        funext x
        rw [Subsingleton.elim x x₀]
      rw [hconst f, hconst g]
      simp
  | succ n ih =>
      let ν := Measure.pi (fun i : Fin n => μ i.succ)
      let F (t : ℝ) := ∫ x, f (Fin.cons t x) ∂ν
      let G (t : ℝ) := ∫ x, g (Fin.cons t x) ∂ν
      let H (t : ℝ) := ∫ x, f (Fin.cons t x) * g (Fin.cons t x) ∂ν
      have section_mono {v : (Fin (n + 1) → ℝ) → ℝ} (hv : Monotone v) (t : ℝ) :
          Monotone (fun x : Fin n → ℝ => v (Fin.cons t x)) :=
        fun _ _ hxy => hv (Fin.cons_le_cons.2 ⟨le_rfl, hxy⟩)
      have average_mono {v : (Fin (n + 1) → ℝ) → ℝ} (hv : Monotone v)
          {C : ℝ} (hb : ∀ x, |v x| ≤ C) :
          Monotone (fun t : ℝ => ∫ x, v (Fin.cons t x) ∂ν) := by
        have hi (t : ℝ) : Integrable (fun x => v (Fin.cons t x)) ν :=
          integrable_of_abs_bound (aemeasurable_monotone_pi _ (section_mono hv t))
            (fun x => hb (Fin.cons t x))
        intro t u htu
        exact integral_mono (hi t) (hi u) (fun _ => hv (Fin.cons_le_cons.2 ⟨htu, le_rfl⟩))
      have hF : Monotone F := average_mono hf hCf
      have hG : Monotone G := average_mono hg hCg
      have hFb (t : ℝ) : |F t| ≤ Cf := by
        simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
          (norm_integral_le_of_norm_le_const (μ := ν) (C := Cf)
            (f := fun x => f (Fin.cons t x))
            (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hCf (Fin.cons t x)))
      have hGb (t : ℝ) : |G t| ≤ Cg := by
        simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
          (norm_integral_le_of_norm_le_const (μ := ν) (C := Cg)
            (f := fun x => g (Fin.cons t x))
            (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hCg (Fin.cons t x)))
      have mulBound {a b : ℝ} (ha : |a| ≤ Cf) (hb : |b| ≤ Cg) : |a * b| ≤ Cf * Cg := by
        rw [abs_mul]
        exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
      have hFm : AEMeasurable F (μ 0) := hF.measurable.aemeasurable
      have hGm : AEMeasurable G (μ 0) := hG.measurable.aemeasurable
      have hFGi := integrable_of_abs_bound (hFm.mul hGm) (fun t => mulBound (hFb t) (hGb t))
      have hfm := aemeasurable_monotone_pi μ hf
      have hgm := aemeasurable_monotone_pi μ hg
      have hfgb (x : Fin (n + 1) → ℝ) : |f x * g x| ≤ Cf * Cg := mulBound (hCf x) (hCg x)
      have hHi : Integrable H (μ 0) := by
        have hp := (hfm.mul hgm).comp_quasiMeasurePreserving (split_pi μ).quasiMeasurePreserving
        exact (integrable_of_abs_bound hp (fun p => hfgb (Fin.cons p.1 p.2))).integral_prod_left
      have hsections (t : ℝ) : F t * G t ≤ H t :=
        ih (fun i => μ i.succ) (section_mono hf t) (section_mono hg t)
          (fun x => hCf (Fin.cons t x)) (fun x => hCg (Fin.cons t x))
      calc
        (∫ x, f x ∂Measure.pi μ) * (∫ x, g x ∂Measure.pi μ) =
            (∫ t, F t ∂μ 0) * (∫ t, G t ∂μ 0) := by
          rw [integral_pi_succ μ hfm hCf, integral_pi_succ μ hgm hCg]
        _ ≤ ∫ t, F t * G t ∂μ 0 := integral_mul_ge_real _ hF hG
          (integrable_of_abs_bound hFm hFb) (integrable_of_abs_bound hGm hGb) hFGi
        _ ≤ ∫ t, H t ∂μ 0 := integral_mono hFGi hHi hsections
        _ = _ := (integral_pi_succ μ (hfm.mul hgm) hfgb).symm

private def clip (n : ℕ) (r : ℝ) : ℝ := max (-(n : ℝ)) (min (n : ℝ) r)

private lemma clip_monotone (n : ℕ) : Monotone (clip n) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

private lemma clip_abs_le (n : ℕ) (r : ℝ) : |clip n r| ≤ (n : ℝ) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clip_abs_contract (n : ℕ) (r : ℝ) : |clip n r| ≤ |r| := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hr : 0 ≤ |r| := abs_nonneg _
  exact abs_le.2 ⟨(le_min (by linarith) (neg_abs_le r)).trans (le_max_right _ _),
    max_le (by linarith) ((min_le_right _ _).trans (le_abs_self r))⟩

private lemma tendsto_clip (r : ℝ) : Tendsto (fun n => clip n r) atTop (𝓝 r) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |r|] with n hn
  rcases abs_le.1 hn with ⟨hl, hu⟩
  rw [clip, min_eq_right hu, max_eq_right hl]

private lemma integral_mul_ge_independent {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : ℕ) (Y : Fin s → Ω → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    {f g : (Fin s → ℝ) → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hex : CovarianceExists P (fun ω => f (fun i => Y i ω)) (fun ω => g (fun i => Y i ω))) :
    0 ≤ covariance (fun ω => f (fun i => Y i ω)) (fun ω => g (fun i => Y i ω)) P := by
  let X (ω : Ω) (i : Fin s) := Y i ω
  let μ (i : Fin s) := P.map (Y i)
  have (i : Fin s) : IsProbabilityMeasure (μ i) := Measure.isProbabilityMeasure_map (hY i).aemeasurable
  have hX : Measurable X := measurable_pi_iff.2 hY
  have hlaw : P.map X = Measure.pi μ := hind.map_fun_eq_pi_map (fun i => (hY i).aemeasurable)
  have law_integral {v : (Fin s → ℝ) → ℝ} (hv : AEMeasurable v (Measure.pi μ)) :
      (∫ x, v x ∂Measure.pi μ) = ∫ ω, v (X ω) ∂P := by
    rw [← hlaw, integral_map hX.aemeasurable]
    rw [hlaw]
    exact hv.aestronglyMeasurable
  let fN (n : ℕ) : (Fin s → ℝ) → ℝ := fun x => clip n (f x)
  let gN (n : ℕ) : (Fin s → ℝ) → ℝ := fun x => clip n (g x)
  let u (ω : Ω) := f (X ω)
  let v (ω : Ω) := g (X ω)
  have hfi : Integrable u P := hex.1
  have hgi : Integrable v P := hex.2.1
  have hfgi : Integrable (fun ω => u ω * v ω) P := hex.2.2
  have h_fN (n : ℕ) : Monotone (fN n) := (clip_monotone n).comp hf
  have h_gN (n : ℕ) : Monotone (gN n) := (clip_monotone n).comp hg
  have hineq (n : ℕ) :
      (∫ ω, clip n (u ω) ∂P) * (∫ ω, clip n (v ω) ∂P) ≤
        ∫ ω, clip n (u ω) * clip n (v ω) ∂P := by
    have hfm := aemeasurable_monotone_pi μ (h_fN n)
    have hgm := aemeasurable_monotone_pi μ (h_gN n)
    have h := integral_mul_ge_pi_bounded μ (h_fN n) (h_gN n)
      (fun x => clip_abs_le n (f x)) (fun x => clip_abs_le n (g x))
    have hfgm : AEMeasurable (fun x => fN n x * gN n x) (Measure.pi μ) := hfm.mul hgm
    rw [law_integral hfm, law_integral hgm, law_integral hfgm] at h
    exact h
  have hclip (n : ℕ) : Measurable (clip n) := (clip_monotone n).measurable
  have lim {w : Ω → ℝ} (hw : Integrable w P) :
      Tendsto (fun n => ∫ ω, clip n (w ω) ∂P) atTop (𝓝 (∫ ω, w ω ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω => |w ω|)
    · intro n
      exact ((hclip n).comp_aemeasurable hw.aemeasurable).aestronglyMeasurable
    · simpa only [Real.norm_eq_abs] using hw.norm
    · intro n
      exact Eventually.of_forall (fun ω => by simpa only [Real.norm_eq_abs] using clip_abs_contract n (w ω))
    · exact Eventually.of_forall (fun ω => tendsto_clip (w ω))
  have lim_mul : Tendsto (fun n => ∫ ω, clip n (u ω) * clip n (v ω) ∂P) atTop
      (𝓝 (∫ ω, u ω * v ω ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω => |u ω * v ω|)
    · intro n
      exact (((hclip n).comp_aemeasurable hfi.aemeasurable).mul
        ((hclip n).comp_aemeasurable hgi.aemeasurable)).aestronglyMeasurable
    · simpa only [Real.norm_eq_abs] using hfgi.norm
    · intro n
      apply Eventually.of_forall
      intro ω
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (clip_abs_contract n (u ω)) (clip_abs_contract n (v ω))
        (abs_nonneg _) (abs_nonneg _)
    · exact Eventually.of_forall (fun ω => (tendsto_clip (u ω)).mul (tendsto_clip (v ω)))
  exact (covariance_formula hfi hgi hfgi).symm ▸
    sub_nonneg.mpr (le_of_tendsto_of_tendsto ((lim hfi).mul (lim hgi)) lim_mul
      (Eventually.of_forall hineq))

end QuadraticProbe717.Insertion

open QuadraticProbe717.Insertion

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : ℕ) (Y : Fin s → Ω → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (f g : (Fin s → ℝ) → ℝ)
    (hmono : (Monotone f ∧ Monotone g) ∨ (Antitone f ∧ Antitone g))
    (hex : CovarianceExists P (fun ω => f (fun i => Y i ω))
      (fun ω => g (fun i => Y i ω))) :
    0 ≤ covariance (fun ω => f (fun i => Y i ω)) (fun ω => g (fun i => Y i ω)) P := by
  rcases hmono with ⟨hf, hg⟩ | ⟨hf, hg⟩
  · exact integral_mul_ge_independent P s Y hY hind hf hg hex
  · have hneg : CovarianceExists P (fun ω => -f (fun i => Y i ω))
        (fun ω => -g (fun i => Y i ω)) :=
      ⟨hex.1.neg, hex.2.1.neg, by simpa only [neg_mul_neg] using hex.2.2⟩
    have h := integral_mul_ge_independent P s Y hY hind (f := fun x => -f x) (g := fun x => -g x)
      (fun _ _ hxy => neg_le_neg (hf hxy)) (fun _ _ hxy => neg_le_neg (hg hxy)) hneg
    change 0 ≤ covariance (-(fun ω => f (fun i => Y i ω))) (-(fun ω => g (fun i => Y i ω))) P at h
    simpa only [covariance_neg_left, covariance_neg_right, neg_neg] using h
