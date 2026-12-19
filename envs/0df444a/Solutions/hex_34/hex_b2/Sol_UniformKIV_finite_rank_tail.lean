-- Prove2me | solution 1 for UniformKIV.finite_rank_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:29:54.278288+00:00
-- url     : https://prove2.me/submissions/68d948bb-06e7-4b2d-a950-e3f393bc7f69

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

namespace UniformKIV.FRT

section Alg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma outer_apply' (x y v : E) : outer x y v = ⟪y, v⟫_ℝ • x := by
  simp [outer]

lemma norm_outer_le (x y : E) : ‖outer x y‖ ≤ ‖x‖ * ‖y‖ := by
  unfold outer
  rw [ContinuousLinearMap.norm_smulRight_apply]; simp [mul_comm]

lemma continuous_outer : Continuous (fun p : E × E => outer p.1 p.2) := by
  unfold outer; fun_prop

/-- Quadratic form of a diagonal family. -/
lemma quad_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (B : E →L[ℝ] E) (g : ι → E) (μ : ι → ℝ)
    (hB : ∀ l l', ⟪g l, B (g l')⟫_ℝ = if l = l' then μ l else 0) (c : ι → ℝ) :
    ⟪∑ l, c l • g l, B (∑ l, c l • g l)⟫_ℝ = ∑ l, c l ^ 2 * μ l := by
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_sum]
  simp only [map_smul, inner_smul_left, inner_smul_right, hB, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, conj_trivial]
  ring

lemma pyth {k : ℕ} {v : Fin k → E} (hv : Orthonormal ℝ v) (x : E) :
    ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 = ‖x‖ ^ 2 - ∑ j, ⟪v j, x⟫_ℝ ^ 2 := by
  have h1 : ⟪x, ∑ j, ⟪v j, x⟫_ℝ • v j⟫_ℝ = ∑ j, ⟪v j, x⟫_ℝ ^ 2 := by
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, real_inner_comm, sq]
  have h2 : ‖∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 = ∑ j, ⟪v j, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hv.inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [sq]
  rw [norm_sub_sq_real, h1, h2]; ring

lemma bessel_W (W : Submodule ℝ E) [W.HasOrthogonalProjection] {n : ℕ} {e : Fin n → E}
    (he : Orthonormal ℝ e) (heW : ∀ j, e j ∈ W) (x : E) :
    ∑ j, ⟪e j, x⟫_ℝ ^ 2 ≤ ‖(W.orthogonalProjectionOnto x : E)‖ ^ 2 := by
  have h : ∀ j, ⟪e j, x⟫_ℝ = ⟪e j, (W.orthogonalProjectionOnto x : E)⟫_ℝ := by
    intro j
    have := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := W) ⟨e j, heW j⟩ x
    exact this.symm
  have hb := he.sum_inner_products_le (x := (W.orthogonalProjectionOnto x : E))
    (s := Finset.univ)
  have e2 : ∑ j, ⟪e j, x⟫_ℝ ^ 2 =
      ∑ j, ‖⟪e j, (W.orthogonalProjectionOnto x : E)⟫_ℝ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h j, Real.norm_eq_abs, sq_abs]
  rw [e2]; exact hb

/-- Spectral decomposition of the compression of a symmetric operator to a finite-dimensional
subspace. -/
lemma spectral [CompleteSpace E] (A : E →L[ℝ] E) (hA : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] :
    ∃ (N : ℕ) (g : Fin N → E) (μ : Fin N → ℝ),
      Orthonormal ℝ g ∧ Antitone μ ∧
      (∀ l l', ⟪g l, A (g l')⟫_ℝ = if l = l' then μ l else 0) ∧
      ∀ x, ‖(W.orthogonalProjectionOnto x : E)‖ ^ 2 = ∑ l, ⟪g l, x⟫_ℝ ^ 2 := by
  classical
  let T : W →ₗ[ℝ] W := (W.orthogonalProjectionOnto ∘L A ∘L W.subtypeL).toLinearMap
  have hTa : ∀ y z : W, ⟪T y, z⟫_ℝ = ⟪A y, (z : E)⟫_ℝ := fun y z =>
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right z (A y)
  have hT : T.IsSymmetric := by
    intro y z
    calc ⟪T y, z⟫_ℝ = ⟪A y, (z : E)⟫_ℝ := hTa y z
      _ = ⟪(y : E), A z⟫_ℝ := hA _ _
      _ = ⟪A z, (y : E)⟫_ℝ := real_inner_comm _ _
      _ = ⟪T z, y⟫_ℝ := (hTa z y).symm
      _ = ⟪y, T z⟫_ℝ := real_inner_comm _ _
  let u := hT.eigenvectorBasis rfl
  refine ⟨Module.finrank ℝ W, fun l => (u l : E), hT.eigenvalues rfl, ?_, hT.eigenvalues_antitone rfl, ?_, ?_⟩
  · exact u.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  · intro l l'
    have h1 : ⟪(u l : E), A (u l')⟫_ℝ = ⟪u l, T (u l')⟫_ℝ :=
      (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (u l) (A (u l'))).symm
    rw [h1, hT.apply_eigenvectorBasis, inner_smul_right, orthonormal_iff_ite.1 u.orthonormal]
    split_ifs with h
    · subst h; simp
    · simp
  · intro x
    have h2 : ‖(W.orthogonalProjectionOnto x : E)‖ = ‖W.orthogonalProjectionOnto x‖ := rfl
    rw [h2, ← u.sum_sq_inner_right]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

/-- Courant–Fischer: a unit vector orthogonal to `V` in the span of the top `i+1` vectors. -/
lemma exists_unit (A : E →L[ℝ] E) {n : ℕ} {g : Fin n → E} (hg : Orthonormal ℝ g)
    {μ : Fin n → ℝ} (hμ : Antitone μ)
    (hdiag : ∀ l l', ⟪g l, A (g l')⟫_ℝ = if l = l' then μ l else 0) (i : Fin n)
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V < i + 1) :
    ∃ x : E, x ∈ Vᗮ ∧ ‖x‖ = 1 ∧ μ i ≤ ⟪x, A x⟫_ℝ := by
  classical
  have hk : (i : ℕ) + 1 ≤ n := i.2
  set g' : Fin ((i : ℕ) + 1) → E := fun l => g (Fin.castLE hk l) with hg'def
  have hg' : Orthonormal ℝ g' := hg.comp _ (Fin.castLE_injective hk)
  have hdiag' : ∀ l l', ⟪g' l, A (g' l')⟫_ℝ = if l = l' then μ (Fin.castLE hk l) else 0 := by
    intro l l'
    rw [hg'def]
    simp only
    rw [hdiag]
    by_cases h : l = l'
    · subst h; simp
    · rw [if_neg ((Fin.castLE_injective hk).ne h), if_neg h]
  let φ : (Fin ((i : ℕ) + 1) → ℝ) →ₗ[ℝ] V :=
    V.orthogonalProjectionOnto.toLinearMap ∘ₗ Fintype.linearCombination ℝ g'
  have hker : LinearMap.ker φ ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_fin_fun]; exact hV)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
  set y : E := ∑ l, c l • g' l with hy
  have hyV : y ∈ Vᗮ := by
    have : V.orthogonalProjectionOnto y = 0 := hc
    exact Submodule.orthogonalProjectionOnto_eq_zero_iff.1 this
  have hyy : ‖y‖ ^ 2 = ∑ l, c l ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hy, hg'.inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [sq]
  have hyA : ⟪y, A y⟫_ℝ = ∑ l, c l ^ 2 * μ (Fin.castLE hk l) :=
    quad_sum A g' (fun l => μ (Fin.castLE hk l)) hdiag' c
  obtain ⟨l0, hl0⟩ : ∃ l, c l ≠ 0 := by
    by_contra hcon; push_neg at hcon
    exact hc0 (funext hcon)
  have hs : 0 < ∑ l, c l ^ 2 :=
    lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun l => c l ^ 2)
      (fun l _ => sq_nonneg _) (Finset.mem_univ l0))
  have hyn : 0 < ‖y‖ := by
    rcases (norm_nonneg y).eq_or_lt with h | h
    · rw [← h] at hyy; nlinarith
    · exact h
  have hge : μ i * ∑ l, c l ^ 2 ≤ ⟪y, A y⟫_ℝ := by
    rw [hyA, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hle : Fin.castLE hk l ≤ i := by
      rw [Fin.le_iff_val_le_val, Fin.coe_castLE]; omega
    have := hμ hle
    nlinarith [sq_nonneg (c l)]
  refine ⟨‖y‖⁻¹ • y, Submodule.smul_mem _ _ hyV, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyn.ne']
  · rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
    have e1 : ‖y‖⁻¹ * (‖y‖⁻¹ * ⟪y, A y⟫_ℝ) = ⟪y, A y⟫_ℝ / ‖y‖ ^ 2 := by
      field_simp
    rw [e1, le_div_iff₀ (by positivity), hyy]
    exact hge

lemma cf (A : E →L[ℝ] E) {n : ℕ} {g : Fin n → E} (hg : Orthonormal ℝ g)
    {μ : Fin n → ℝ} (hμ : Antitone μ)
    (hdiag : ∀ l l', ⟪g l, A (g l')⟫_ℝ = if l = l' then μ l else 0) (i : Fin n) :
    μ i ≤ eigenvalue A (i + 1) := by
  classical
  unfold eigenvalue
  haveI : Nonempty {V : Submodule ℝ E //
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V + 1 ≤ (i : ℕ) + 1} :=
    ⟨⟨⊥, inferInstance, by simp⟩⟩
  refine le_ciInf fun V => ?_
  haveI := V.2.1
  obtain ⟨x, hxV, hx1, hxA⟩ := exists_unit A hg hμ hdiag i V.1 (by have := V.2.2; omega)
  have hbdd : BddAbove (Set.range fun x : {x : E // x ∈ V.1ᗮ ∧ ‖x‖ = 1} =>
      ⟪(x : E), A x⟫_ℝ) := by
    refine ⟨‖A‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    calc ⟪(x : E), A x⟫_ℝ ≤ ‖(x : E)‖ * ‖A x‖ := real_inner_le_norm _ _
      _ ≤ ‖(x : E)‖ * (‖A‖ * ‖(x : E)‖) :=
          mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ = ‖A‖ := by rw [x.2.2]; ring
  exact le_ciSup_of_le hbdd ⟨x, hxV, hx1⟩ hxA

/-- Greedy Ky Fan step: partial sums of Courant–Fischer eigenvalues of a positive operator are
dominated, up to `δ`, by the quadratic form summed over an orthonormal finite set. -/
lemma greedy [CompleteSpace E] (A : E →L[ℝ] E) (hpos : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) :
    ∀ N : ℕ, ∀ δ > (0 : ℝ), ∃ s : Finset E, Orthonormal ℝ (Subtype.val : ↥(s : Set E) → E) ∧
      s.card ≤ N ∧
      ∑ i ∈ Finset.range N, eigenvalue A (i + 1) ≤ ∑ v ∈ s, ⟪v, A v⟫_ℝ + δ := by
  classical
  have hsup0 : ∀ V : Submodule ℝ E,
      0 ≤ ⨆ x : {x : E // x ∈ Vᗮ ∧ ‖x‖ = 1}, ⟪(x : E), A x⟫_ℝ :=
    fun V => Real.iSup_nonneg fun x => hpos _
  intro N
  induction N with
  | zero =>
    intro δ hδ
    refine ⟨∅, ?_, by simp, ?_⟩
    · rw [orthonormal_subtype_iff_ite]; simp
    · simp; exact hδ.le
  | succ N ih =>
    intro δ hδ
    obtain ⟨s, hs, hcard, hsum⟩ := ih (δ / 2) (by positivity)
    set V : Submodule ℝ E := Submodule.span ℝ (s : Set E) with hV
    have hfr : Module.finrank ℝ V + 1 ≤ N + 1 := by
      have := finrank_span_finset_le_card (R := ℝ) s
      have : Module.finrank ℝ V ≤ s.card := this
      omega
    have hfd : FiniteDimensional ℝ V := FiniteDimensional.span_finset ℝ s
    set S := ⨆ x : {x : E // x ∈ Vᗮ ∧ ‖x‖ = 1}, ⟪(x : E), A x⟫_ℝ with hS
    have hνS : eigenvalue A (N + 1) ≤ S := by
      unfold eigenvalue
      refine ciInf_le ⟨0, ?_⟩ (⟨V, hfd, hfr⟩ :
        {V : Submodule ℝ E // FiniteDimensional ℝ V ∧ Module.finrank ℝ V + 1 ≤ N + 1})
      rintro _ ⟨W, rfl⟩
      exact hsup0 W.1
    rw [Finset.sum_range_succ]
    rcases isEmpty_or_nonempty {x : E // x ∈ Vᗮ ∧ ‖x‖ = 1} with he | hne
    · have hS0 : S ≤ 0 := Real.iSup_nonpos fun x => (he.false x).elim
      refine ⟨s, hs, by omega, ?_⟩
      linarith
    · have hbdd : BddAbove (Set.range fun x : {x : E // x ∈ Vᗮ ∧ ‖x‖ = 1} =>
          ⟪(x : E), A x⟫_ℝ) := by
        refine ⟨‖A‖, ?_⟩
        rintro _ ⟨x, rfl⟩
        calc ⟪(x : E), A x⟫_ℝ ≤ ‖(x : E)‖ * ‖A x‖ := real_inner_le_norm _ _
          _ ≤ ‖(x : E)‖ * (‖A‖ * ‖(x : E)‖) :=
              mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
          _ = ‖A‖ := by rw [x.2.2]; ring
      obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (show S - δ / 2 < S by linarith)
      have hxV : (x : E) ∈ Vᗮ := x.2.1
      have hx1 : ‖(x : E)‖ = 1 := x.2.2
      have horth : ∀ w ∈ s, ⟪w, (x : E)⟫_ℝ = 0 := fun w hw =>
        (Submodule.mem_orthogonal V _).1 hxV w (Submodule.subset_span hw)
      have hxs : (x : E) ∉ s := by
        intro hmem
        have := horth _ hmem
        rw [real_inner_self_eq_norm_sq, hx1] at this
        norm_num at this
      refine ⟨insert (x : E) s, ?_, ?_, ?_⟩
      · rw [orthonormal_subtype_iff_ite] at hs ⊢
        intro v hv w hw
        rw [Finset.coe_insert] at hv hw
        rcases hv with rfl | hv <;> rcases hw with rfl | hw
        · simp [real_inner_self_eq_norm_sq, hx1]
        · have hne : (x : E) ≠ w := fun h => hxs (h ▸ hw)
          rw [if_neg hne, real_inner_comm]; exact horth w hw
        · have hne : v ≠ (x : E) := fun h => hxs (h ▸ hv)
          rw [if_neg hne]; exact horth v hv
        · exact hs v hv w hw
      · rw [Finset.card_insert_of_notMem hxs]; omega
      · rw [Finset.sum_insert hxs]
        linarith


end Alg

section Meas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]

lemma int_inner_sq (ρ : Measure E) (hint2 : Integrable (fun x : E => ‖x‖ ^ 2) ρ) (h : E) :
    Integrable (fun x => ⟪h, x⟫_ℝ ^ 2) ρ := by
  refine (hint2.const_mul (‖h‖ ^ 2)).mono'
    (((innerSL ℝ h).continuous.pow 2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

lemma int_outer (ρ : Measure E) (hint2 : Integrable (fun x : E => ‖x‖ ^ 2) ρ) :
    Integrable (fun x : E => outer x x) ρ := by
  have hm : AEStronglyMeasurable (fun x : E => outer x x) ρ :=
    (continuous_outer.comp (continuous_id.prodMk continuous_id)).aestronglyMeasurable
  refine hint2.mono' hm (Filter.Eventually.of_forall fun x => ?_)
  exact (norm_outer_le _ _).trans (by rw [sq])

lemma quad2 (ρ : Measure E) (hint2 : Integrable (fun x : E => ‖x‖ ^ 2) ρ) (h g : E) :
    ⟪h, (∫ x, outer x x ∂ρ) g⟫_ℝ = ∫ x, ⟪h, x⟫_ℝ * ⟪g, x⟫_ℝ ∂ρ := by
  have hint := int_outer ρ hint2
  rw [ContinuousLinearMap.integral_apply hint]
  have hi : Integrable (fun x => outer x x g) ρ :=
    (ContinuousLinearMap.apply ℝ E g).integrable_comp hint
  rw [← integral_inner hi]
  congr 1; funext x
  rw [outer_apply', inner_smul_right, real_inner_comm g x, mul_comm]

lemma quad (ρ : Measure E) (hint2 : Integrable (fun x : E => ‖x‖ ^ 2) ρ) (h : E) :
    ⟪h, (∫ x, outer x x ∂ρ) h⟫_ℝ = ∫ x, ⟪h, x⟫_ℝ ^ 2 ∂ρ := by
  rw [quad2 ρ hint2]
  congr 1; funext x; rw [sq]

lemma hilbert_countable {w : Type*}
    (b : HilbertBasis w ℝ E) : Countable w := by
  have hdisj : Pairwise (fun i j : w =>
      Disjoint (Metric.ball (b i) (1 / 2)) (Metric.ball (b j) (1 / 2))) := by
    intro i j hij
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm]
    have h1 : ‖b i - b j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j,
        b.orthonormal.2 hij]; norm_num
    nlinarith [norm_nonneg (b i - b j)]
  exact Pairwise.countable_of_isOpen_disjoint hdisj (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)

lemma hasSum_sq {ι : Type*} (b : HilbertBasis ι ℝ E) (v : E) :
    HasSum (fun i => ⟪b i, v⟫_ℝ ^ 2) (‖v‖ ^ 2) := by
  have := b.hasSum_inner_mul_inner v v
  rw [real_inner_self_eq_norm_sq] at this
  have e : (fun i => ⟪b i, v⟫_ℝ ^ 2) = fun i => ⟪v, b i⟫_ℝ * ⟪b i, v⟫_ℝ := by
    funext i; rw [real_inner_comm (b i) v, sq]
  rw [e]; exact this

lemma lintegral_sq_norm {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ E)
    (Q : Measure E) :
    ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂Q = ∑' i, ∫⁻ z, ENNReal.ofReal (⟪b i, z⟫_ℝ ^ 2) ∂Q := by
  rw [← lintegral_tsum]
  · congr 1; funext z
    have h := hasSum_sq b z
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h.summable]
  · intro i
    have : AEStronglyMeasurable (fun z : E => ⟪b i, z⟫_ℝ) Q :=
      (innerSL ℝ (b i)).continuous.aestronglyMeasurable
    exact (this.pow 2).aemeasurable.ennreal_ofReal

lemma trunc (ρ : Measure E)
    (hint2 : Integrable (fun x : E => ‖x‖ ^ 2) ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (e : Fin n → E), Orthonormal ℝ e ∧
      ∫ x, ‖x‖ ^ 2 ∂ρ ≤ ∑ j, ∫ x, ⟪e j, x⟫_ℝ ^ 2 ∂ρ + ε := by
  classical
  rcases le_or_gt (∫ x, ‖x‖ ^ 2 ∂ρ) ε with h0 | h0
  · refine ⟨0, Fin.elim0, ?_, ?_⟩
    · rw [orthonormal_iff_ite]; intro i; exact i.elim0
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]; exact h0
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ E
  haveI : Countable w := hilbert_countable b
  set r := ∫ x, ‖x‖ ^ 2 ∂ρ - ε with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hlt : ENNReal.ofReal r < ∑' i, ∫⁻ x, ENNReal.ofReal (⟪b i, x⟫_ℝ ^ 2) ∂ρ := by
    rw [← lintegral_sq_norm b ρ, ← ofReal_integral_eq_lintegral_ofReal hint2
      (Filter.Eventually.of_forall fun x => by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hlt
  obtain ⟨F, hF⟩ := hlt
  set e := F.equivFin
  set v : Fin F.card → E := fun i => b (e.symm i : w) with hv
  have hvo : Orthonormal ℝ v :=
    b.orthonormal.comp _ (Subtype.val_injective.comp e.symm.injective)
  refine ⟨F.card, v, hvo, ?_⟩
  have hsum : ∑ i ∈ F, ∫⁻ x, ENNReal.ofReal (⟪b i, x⟫_ℝ ^ 2) ∂ρ =
      ENNReal.ofReal (∑ j, ∫ x, ⟪v j, x⟫_ℝ ^ 2 ∂ρ) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => integral_nonneg fun x => sq_nonneg _)]
    have h1 : ∑ j, ENNReal.ofReal (∫ x, ⟪v j, x⟫_ℝ ^ 2 ∂ρ) =
        ∑ j, ∫⁻ x, ENNReal.ofReal (⟪v j, x⟫_ℝ ^ 2) ∂ρ :=
      Finset.sum_congr rfl fun j _ => ofReal_integral_eq_lintegral_ofReal
        (int_inner_sq ρ hint2 (v j)) (Filter.Eventually.of_forall fun x => sq_nonneg _)
    rw [h1, ← Finset.sum_coe_sort F]
    exact (Equiv.sum_comp e.symm (fun x : F => ∫⁻ z, ENNReal.ofReal (⟪b x, z⟫_ℝ ^ 2) ∂ρ)).symm
  rw [hsum] at hF
  have := (ENNReal.ofReal_lt_ofReal_iff'.1 hF).1
  linarith

end Meas

end UniformKIV.FRT

open UniformKIV.FRT in
theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (ρ : Measure H) [IsProbabilityMeasure ρ] (a : ℝ) (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a)
    (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, k ≤ m ∧ ∃ v : Fin k → H, Orthonormal ℝ v ∧
      ∫ x, ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 ∂ρ ≤ localWidth (∫ x, outer x x ∂ρ) m ^ 2 + ε := by
  classical
  set A := ∫ x, outer x x ∂ρ with hAdef
  have hint2 : Integrable (fun x : H => ‖x‖ ^ 2) ρ := by
    refine (integrable_const (a ^ 2)).mono' (continuous_norm.pow 2).aestronglyMeasurable
      (ha.mono fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hq : ∀ h, ⟪h, A h⟫_ℝ = ∫ x, ⟪h, x⟫_ℝ ^ 2 ∂ρ := quad ρ hint2
  have hsym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := by
    intro x y
    calc ⟪A x, y⟫_ℝ = ⟪y, A x⟫_ℝ := real_inner_comm _ _
      _ = ∫ z, ⟪y, z⟫_ℝ * ⟪x, z⟫_ℝ ∂ρ := quad2 ρ hint2 y x
      _ = ∫ z, ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ ∂ρ := by congr 1; funext z; ring
      _ = ⟪x, A y⟫_ℝ := (quad2 ρ hint2 x y).symm
  have hpos : ∀ h, 0 ≤ ⟪h, A h⟫_ℝ := fun h => by
    rw [hq]; exact integral_nonneg fun x => sq_nonneg _
  have hν0 : ∀ s, 0 ≤ eigenvalue A s := fun s =>
    Real.iInf_nonneg fun V => Real.iSup_nonneg fun x => hpos _
  -- Bessel
  have hbessel : ∀ s : Finset H, Orthonormal ℝ (Subtype.val : ↥(s : Set H) → H) →
      ∑ v ∈ s, ⟪v, A v⟫_ℝ ≤ ∫ x, ‖x‖ ^ 2 ∂ρ := by
    intro s hs
    simp_rw [hq]
    rw [← integral_finset_sum s fun v _ => int_inner_sq ρ hint2 v]
    refine integral_mono (integrable_finset_sum s fun v _ => int_inner_sq ρ hint2 v) hint2
      fun x => ?_
    have hb := hs.sum_inner_products_le (x := x) (s := Finset.univ)
    have e : ∑ v ∈ s, ⟪v, x⟫_ℝ ^ 2 = ∑ i : (s : Set H), ‖⟪(i : H), x⟫_ℝ‖ ^ 2 := by
      rw [← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
    simp only
    rw [e]
    exact hb
  have hpart : ∀ n, ∑ i ∈ Finset.range n, eigenvalue A (i + 1) ≤ ∫ x, ‖x‖ ^ 2 ∂ρ := by
    intro n
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨s, hs, -, hsum⟩ := greedy A hpos n δ hδ
    have := hbessel s hs
    linarith
  set f : ℕ → ℝ := fun s => if m < s then eigenvalue A s else 0 with hf
  have hf0 : ∀ s, 0 ≤ f s := fun s => by
    simp only [hf]; split_ifs
    · exact hν0 s
    · exact le_rfl
  have hfle : ∀ s, f s ≤ eigenvalue A s := fun s => by
    simp only [hf]; split_ifs
    · exact le_rfl
    · exact hν0 s
  have hfsum : Summable f := by
    refine summable_of_sum_range_le hf0 (c := ∫ x, ‖x‖ ^ 2 ∂ρ) fun n => ?_
    have h1 : ∑ s ∈ Finset.range n, f s ≤ ∑ s ∈ Finset.range (n + 1), f s :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.le_succ n))
        (fun i _ _ => hf0 i)
    have h2 : ∑ s ∈ Finset.range (n + 1), f s = ∑ i ∈ Finset.range n, f (i + 1) := by
      rw [Finset.sum_range_succ']
      simp [hf]
    have h3 : ∑ i ∈ Finset.range n, f (i + 1) ≤ ∑ i ∈ Finset.range n, eigenvalue A (i + 1) :=
      Finset.sum_le_sum fun i _ => hfle _
    linarith [hpart n]
  have hLW : localWidth A m ^ 2 = ∑' s, f s := by
    unfold localWidth localWidthSq
    rw [Real.sq_sqrt (tsum_nonneg hf0)]
  -- truncation
  obtain ⟨n, e, he, htr⟩ := trunc ρ hint2 hε
  set W : Submodule ℝ H := Submodule.span ℝ (Set.range e) with hW
  haveI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
  have heW : ∀ j, e j ∈ W := fun j => Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨N, g, μ, hg, hμ, hdiag, hpars⟩ := spectral A hsym W
  have hμq : ∀ l, μ l = ∫ x, ⟪g l, x⟫_ℝ ^ 2 ∂ρ := fun l => by
    rw [← hq, hdiag, if_pos rfl]
  have hcap : ∫ x, ‖x‖ ^ 2 ∂ρ ≤ ∑ l, μ l + ε := by
    have h1 : ∑ j, ∫ x, ⟪e j, x⟫_ℝ ^ 2 ∂ρ ≤ ∑ l, μ l := by
      rw [← integral_finset_sum _ fun j _ => int_inner_sq ρ hint2 (e j)]
      simp_rw [hμq]
      rw [← integral_finset_sum _ fun l _ => int_inner_sq ρ hint2 (g l)]
      refine integral_mono (integrable_finset_sum _ fun j _ => int_inner_sq ρ hint2 (e j))
        (integrable_finset_sum _ fun l _ => int_inner_sq ρ hint2 (g l)) fun x => ?_
      simp only
      rw [← hpars]
      exact bessel_W W he heW x
    linarith
  have hkN : min m N ≤ N := min_le_right _ _
  set k := min m N with hk
  set v : Fin k → H := fun j => g (Fin.castLE hkN j) with hv
  have hvo : Orthonormal ℝ v := hg.comp _ (Fin.castLE_injective hkN)
  refine ⟨k, min_le_left _ _, v, hvo, ?_⟩
  have hres : ∫ x, ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 ∂ρ =
      ∫ x, ‖x‖ ^ 2 ∂ρ - ∑ j, μ (Fin.castLE hkN j) := by
    simp_rw [pyth hvo]
    rw [integral_sub hint2 (integrable_finset_sum _ fun j _ => int_inner_sq ρ hint2 (v j)),
      integral_finset_sum _ fun j _ => int_inner_sq ρ hint2 (v j)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hμq]
  rw [hres, hLW]
  -- index shuffling
  set Λ : ℕ → ℝ := fun i => if h : i < N then μ ⟨i, h⟩ else 0 with hΛ
  have hsN : ∑ l, μ l = ∑ i ∈ Finset.range N, Λ i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hΛ, dif_pos l.2]
  have hsk : ∑ j, μ (Fin.castLE hkN j) = ∑ i ∈ Finset.range k, Λ i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j : ℕ) < N := lt_of_lt_of_le j.2 hkN
    simp only [hΛ, dif_pos hj]
    rfl
  have hsplit : ∑ i ∈ Finset.range N, Λ i =
      ∑ i ∈ Finset.range k, Λ i + ∑ i ∈ Finset.Ico k N, Λ i :=
    (Finset.sum_range_add_sum_Ico Λ hkN).symm
  have htail : ∑ i ∈ Finset.Ico k N, Λ i ≤ ∑' s, f s := by
    calc ∑ i ∈ Finset.Ico k N, Λ i ≤ ∑ i ∈ Finset.Ico k N, f (i + 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_Ico] at hi
          have hiN : i < N := hi.2
          have hmi : m < i + 1 := by omega
          simp only [hΛ, hf, dif_pos hiN, if_pos hmi]
          exact cf A hg hμ hdiag ⟨i, hiN⟩
      _ = ∑ s ∈ (Finset.Ico k N).image (· + 1), f s := by
          rw [Finset.sum_image fun x _ y _ h => by simpa using h]
      _ ≤ ∑' s, f s := hfsum.sum_le_tsum _ (fun i _ => hf0 i)
  linarith
