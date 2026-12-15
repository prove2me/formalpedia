-- Prove2me | solution 1 for AffinePSD.Necessity.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:56:13.782221+00:00
-- url     : https://prove2.me/submissions/494e47f2-467d-4765-9203-683608536ed8

import Mathlib
import Definitions.hex_d5.hex_d4.Def_AffinePSD_Necessity_Cone
open AffinePSD.Necessity Filter Topology Matrix

lemma detA {d : ℕ} (x : Mat d) : AnalyticAt ℝ (fun M : Mat d => (Matrix.of M).det) x := by
  have : (fun M : Mat d => (Matrix.of M).det) =
      fun M => ∑ σ : Equiv.Perm (Fin d), (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i) := by
    funext M; rw [Matrix.det_apply']; rfl
  rw [this]
  refine Finset.analyticAt_fun_sum _ (fun σ _ => analyticAt_const.mul ?_)
  refine Finset.analyticAt_fun_prod _ (fun i _ => ?_)
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin d → ℝ) (σ i))).analyticAt x

lemma sym_apply {d : ℕ} (y : Mat d) (i j : Fin d) : sym y i j = (y i j + y j i) / 2 := by
  simp [sym, AffinePSD.Necessity.transpose]; ring

def Imat (d : ℕ) : Mat d := fun i j => if i = j then 1 else 0

lemma of_Imat (d : ℕ) : Matrix.of (Imat d) = 1 := by
  ext i j; simp [Imat, Matrix.one_apply]

lemma symI (d : ℕ) : sym (Imat d) = Imat d := by
  funext i j
  rw [sym_apply]
  by_cases h : i = j
  · subst h; simp [Imat]
  · simp [Imat, h, Ne.symm h]

lemma herm_sym {d : ℕ} (y : Mat d) : (Matrix.of (sym y)).IsHermitian := by
  ext i j; simp [sym_apply]; ring

lemma pd_nhds {d : ℕ} (A : Mat d) (hA : PD (sym A)) : ∀ᶠ y in 𝓝 A, PD (sym y) := by
  have hc : Continuous (fun p : Mat d × (Fin d → ℝ) => p.2 ⬝ᵥ (Matrix.of (sym p.1) *ᵥ p.2)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sym_apply]
    fun_prop
  have hK : IsCompact (Metric.sphere (0 : Fin d → ℝ) 1) := isCompact_sphere _ _
  have key : ∀ᶠ y in 𝓝 A, ∀ x ∈ Metric.sphere (0 : Fin d → ℝ) 1,
      0 < x ⬝ᵥ (Matrix.of (sym y) *ᵥ x) := by
    refine hK.eventually_forall_of_forall_eventually ?_
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h; simp [h] at hx
    have hpos : 0 < x ⬝ᵥ (Matrix.of (sym A) *ᵥ x) := by
      have := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hx0
      simpa using this
    exact hc.continuousAt.eventually (lt_mem_nhds hpos)
  filter_upwards [key] with y hy
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨herm_sym y, fun x hx => ?_⟩
  simp only [star_trivial]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set x' := ‖x‖⁻¹ • x
  have hx' : x' ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
    simp [x', norm_smul, hn.ne']
  have h1 := hy x' hx'
  have : x = ‖x‖ • x' := by simp [x', smul_smul, hn.ne']
  rw [this, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  positivity

lemma det_zero_of_le {d : ℕ} (A B : Mat d) (hA : PSD A) (hBA : PSD (B - A))
    (hB : (Matrix.of B).det = 0) : (Matrix.of A).det = 0 := by
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hB
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx0, ?_⟩
  have h1 : 0 ≤ star x ⬝ᵥ (Matrix.of (B - A) *ᵥ x) := hBA.dotProduct_mulVec_nonneg x
  have h2 : 0 ≤ star x ⬝ᵥ (Matrix.of A *ᵥ x) := hA.dotProduct_mulVec_nonneg x
  have h3 : Matrix.of (B - A) = Matrix.of B - Matrix.of A := rfl
  rw [h3, Matrix.sub_mulVec, dotProduct_sub, hx, dotProduct_zero] at h1
  exact (hA.dotProduct_mulVec_zero_iff x).mp (le_antisymm (by linarith) h2)

lemma sym_of_sym {d : ℕ} (w : Mat d) (hw : PSD w) : sym w = w := by
  funext i j; rw [sym_apply]
  have := hw.1.apply i j
  simp at this
  rw [this]; ring

lemma sym_sub {d : ℕ} (w y : Mat d) : sym (w - y) = sym w - sym y := by
  funext i j; simp only [sym_apply, Pi.sub_apply]; ring

theorem solution {d : ℕ} (ψ : ℝ → Mat d → Mat d)
    (hmaps : ∀ t : ℝ, 0 ≤ t → ∀ u : Mat d, PSD u → PSD (ψ t u))
    (h0 : ∀ u : Mat d, PSD u → ψ 0 u = u)
    (hflow : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ u : Mat d, PSD u → ψ (t + s) u = ψ s (ψ t u))
    (hmono : ∀ t : ℝ, 0 ≤ t → ∀ u v : Mat d, PSD u → PSD v → PSD (u - v) →
      PSD (ψ t u - ψ t v))
    (hcont : ContinuousOn (fun q : ℝ × Mat d => ψ q.1 q.2) (Set.Ici 0 ×ˢ {u | PSD u}))
    (hanal : ∀ t : ℝ, 0 ≤ t → AnalyticOnNhd ℝ (fun y => ψ t (sym y)) {y | PD (sym y)}) :
    ∀ t : ℝ, 0 ≤ t → ∀ u : Mat d, PD u → PD (ψ t u) := by
  set D : Mat d → ℝ := fun M => (Matrix.of M).det with hDdef
  have hIPD : PD (Imat d) := by
    show (Matrix.of (Imat d)).PosDef
    rw [of_Imat]; exact Matrix.PosDef.one
  have hIPSD : PSD (Imat d) := hIPD.posSemidef
  -- key identity-theorem step
  have key : ∀ t, 0 ≤ t → ∀ w, PD w → D (ψ t w) = 0 → D (ψ t (Imat d)) = 0 := by
    intro t ht w hw hD
    set U : Set (Mat d) := {y | PD (sym y)}
    have hwS : sym w = w := sym_of_sym w hw.posSemidef
    have hg : AnalyticOnNhd ℝ (fun y => D (ψ t (sym y))) U :=
      fun y hy => (detA _).comp (hanal t ht y hy)
    have hUc : Convex ℝ U := by
      intro y1 hy1 y2 hy2 a b ha hb hab
      have hs : sym (a • y1 + b • y2) = a • sym y1 + b • sym y2 := by
        funext i j; simp only [sym_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      show PD (sym (a • y1 + b • y2))
      rw [hs]
      rcases ha.eq_or_lt with ha0 | ha0
      · subst ha0; simp at hab; subst hab; have h2' : PD (sym y2) := hy2; simpa using h2'
      · show (Matrix.of (a • sym y1) + Matrix.of (b • sym y2)).PosDef
        exact (Matrix.PosDef.smul hy1 ha0).add_posSemidef
          (Matrix.PosSemidef.smul (Matrix.PosDef.posSemidef hy2) hb)
    set z0 : Mat d := (1/2 : ℝ) • w
    have hz0 : PD (sym z0) := by
      have : sym z0 = (1/2 : ℝ) • w := by
        funext i j
        have h3 := congrFun (congrFun hwS i) j
        rw [sym_apply] at h3
        simp only [z0, sym_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      rw [this]; exact Matrix.PosDef.smul (a := (1/2 : ℝ)) hw (by norm_num)
    have hev1 := pd_nhds z0 hz0
    have hev2 : ∀ᶠ y in 𝓝 z0, PD (sym (w - y)) := by
      have hc : ContinuousAt (fun y : Mat d => w - y) z0 := by fun_prop
      have : w - z0 = z0 := by simp only [z0]; module
      have h2 := pd_nhds (w - z0) (by rw [this]; exact hz0)
      exact hc.eventually h2
    have hzero : (fun y => D (ψ t (sym y))) =ᶠ[𝓝 z0] 0 := by
      filter_upwards [hev1, hev2] with y hy1 hy2
      rw [sym_sub, hwS] at hy2
      exact det_zero_of_le _ _ (hmaps t ht _ hy1.posSemidef)
        (hmono t ht w (sym y) hw.posSemidef hy1.posSemidef hy2.posSemidef) hD
    have := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc.isPreconnected hz0 hzero
    have hI : Imat d ∈ U := by show PD (sym (Imat d)); rw [symI]; exact hIPD
    have := this hI
    simpa [symI] using this
  -- the zero set
  set Z : Set ℝ := Set.Ici 0 ∩ (fun s => D (ψ s (Imat d))) ⁻¹' {0}
  have hZc : IsClosed Z := by
    have hc1 : ContinuousOn (fun s : ℝ => ψ s (Imat d)) (Set.Ici 0) := by
      have : ContinuousOn (fun s : ℝ => ((s, Imat d) : ℝ × Mat d)) (Set.Ici 0) := by fun_prop
      refine hcont.comp this ?_
      intro s hs; exact ⟨hs, hIPSD⟩
    have hc2 : ContinuousOn (fun s : ℝ => D (ψ s (Imat d))) (Set.Ici 0) :=
      (continuous_id.matrix_det.comp_continuousOn hc1 : _)
    exact hc2.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  intro t ht u hu
  by_contra hnot
  have hpsd : PSD (ψ t u) := hmaps t ht u hu.posSemidef
  have hDt : D (ψ t u) = 0 := by
    by_contra h
    exact hnot ((Matrix.PosSemidef.posDef_iff_det_ne_zero hpsd).mpr h)
  have htZ : t ∈ Z := ⟨ht, key t ht u hu hDt⟩
  have hbdd : BddBelow Z := ⟨0, fun s hs => hs.1⟩
  have hmem := hZc.csInf_mem ⟨t, htZ⟩ hbdd
  set t0 := sInf Z
  have ht0 : 0 ≤ t0 := hmem.1
  have ht0ne : t0 ≠ 0 := by
    intro h
    have h2 := hmem.2
    simp only [Set.mem_preimage, Set.mem_singleton_iff, h] at h2
    rw [h0 _ hIPSD] at h2
    simp [D, of_Imat] at h2
  have ht0pos : 0 < t0 := lt_of_le_of_ne ht0 (Ne.symm ht0ne)
  set r := t0 / 2
  have hr : 0 ≤ r := by positivity
  have hrZ : r ∉ Z := by
    intro h
    have := csInf_le hbdd h
    simp only [r, t0] at this ⊢
    linarith
  have hrPD : PD (ψ r (Imat d)) := by
    refine (Matrix.PosSemidef.posDef_iff_det_ne_zero (hmaps r hr _ hIPSD)).mpr ?_
    intro h; exact hrZ ⟨hr, h⟩
  have hflow' : ψ t0 (Imat d) = ψ r (ψ r (Imat d)) := by
    have := hflow r r hr hr (Imat d) hIPSD
    rw [show r + r = t0 by simp only [r]; ring] at this
    exact this
  have h2 : D (ψ t0 (Imat d)) = 0 := hmem.2
  rw [hflow'] at h2
  exact hrZ ⟨hr, key r hr _ hrPD h2⟩
