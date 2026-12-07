-- Prove2me | solution 1 for WildeQIT.Compression.Supplement.theorem_11_8_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:18:39.894149+00:00
-- url     : https://prove2.me/submissions/ed98a375-f6e7-487e-b0ec-8a514698bbd0

import Mathlib
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator

open WildeQIT

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 11.8.1, p. 342.
-/

open scoped ComplexOrder


/-- **Theorem 11.8.1 (Monotonicity of Quantum Relative Entropy)** (Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, p. 342, (11.118)):
"Let `ρ ∈ D(H)`, `σ ∈ L(H)` be positive semi-definite, and `N : L(H) → L(H′)` be a quantum
channel. … `D(ρ‖σ) ≥ D(N(ρ)‖N(σ))`."

Formalization Note: `D` is the published `WildeQIT.QMemory.qRelEntropy` (`EReal`-valued, `+∞`
off support, Definition 11.8.2), the channel the published Kraus form `WildeQIT.QChannel`;
`H` and `H′` are indexed by independent finite types, so the channel may change dimension. -/
theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ σ : Matrix a a ℂ) (hρ : IsDensityOperator ρ) (hσ : σ.PosSemidef) (N : QChannel a b) :
    WildeQIT.QMemory.qRelEntropy (N.apply ρ) (N.apply σ) ≤ WildeQIT.QMemory.qRelEntropy ρ σ := by
      open Matrix in
      · have KEY : ∀ {n : Type} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ), ρ.PosSemidef → σ.PosSemidef →
          ∃ G Φ : ℝ → ℝ, (∀ T > 0, ∀ X : Matrix n n ℂ,
            2 * (Matrix.trace (ρ * X)).re - (Matrix.trace (Xᴴ * σ * X)).re - T * (Matrix.trace (X * ρ * Xᴴ)).re ≤ G T) ∧
          (∀ T > 0, ∃ X : Matrix n n ℂ,
            G T ≤ 2 * (Matrix.trace (ρ * X)).re - (Matrix.trace (Xᴴ * σ * X)).re - T * (Matrix.trace (X * ρ * Xᴴ)).re) ∧
          (∀ T > 0, HasDerivAt Φ (G T) T) ∧
          (LinearMap.ker (Matrix.toLin' σ) ≤ LinearMap.ker (Matrix.toLin' ρ) → ContinuousOn Φ (Set.Ici 0)) ∧
          Filter.Tendsto (fun T => Φ T - (Matrix.trace ρ).re * Real.log (1 + T)) Filter.atTop
            (nhds (Φ 0 + Real.log 2 * ((Matrix.trace (ρ * cfc (Real.logb 2) ρ)).re
              - (Matrix.trace (ρ * cfc (Real.logb 2) σ)).re))) := by
          intro n _ _ ρ σ hρ hσ
          have SPEC : ∀ (A : Matrix n n ℂ) (hA : A.IsHermitian), ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
              ∀ f : ℝ → ℝ, cfc f A = U * diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
            intro A hA
            refine ⟨(hA.eigenvectorUnitary : Matrix n n ℂ), ?_, ?_, ?_⟩
            · rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
            · rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
            · intro f
              rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
              rfl
          have SPEC0 : ∀ (A : Matrix n n ℂ) (hA : A.IsHermitian) (U : Matrix n n ℂ),
              (∀ f : ℝ → ℝ, cfc f A = U * diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * Uᴴ) →
              A = U * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
            intro A hA U h
            have := h id
            rw [cfc_id ℝ A hA.isSelfAdjoint] at this
            exact this
          have TRC : ∀ (U M : Matrix n n ℂ), Uᴴ * U = 1 → trace (U * M * Uᴴ) = trace M := by
            intro U M h
            rw [trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]
          obtain ⟨U, hU1, hU2, hUf⟩ := SPEC ρ hρ.1
          obtain ⟨V, hV1, hV2, hVf⟩ := SPEC σ hσ.1
          have hρU := SPEC0 ρ hρ.1 U hUf
          have hσV := SPEC0 σ hσ.1 V hVf
          set p := hρ.1.eigenvalues with hpdef
          set q := hσ.1.eigenvalues with hqdef
          have hp : ∀ i, 0 ≤ p i := hρ.eigenvalues_nonneg
          have hq : ∀ i, 0 ≤ q i := hσ.eigenvalues_nonneg
          set W := Uᴴ * V with hW
          have cU : ∀ Z : Matrix n n ℂ, Uᴴ * (U * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, hU1, Matrix.one_mul]
          have cV : ∀ Z : Matrix n n ℂ, Vᴴ * (V * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, hV1, Matrix.one_mul]
          have COORD : ∀ (T : ℝ) (Y : Matrix n n ℂ),
              2 * (trace (ρ * (V * Y * Uᴴ))).re - (trace ((V * Y * Uᴴ)ᴴ * σ * (V * Y * Uᴴ))).re
                - T * (trace ((V * Y * Uᴴ) * ρ * (V * Y * Uᴴ)ᴴ)).re
              = ∑ i, ∑ j, (2 * p i * (W i j * Y j i).re - (q j + T * p i) * Complex.normSq (Y j i)) := by
            intro T Y
            have e1 : ρ * (V * Y * Uᴴ) = U * (diagonal (fun i => ((p i : ℝ) : ℂ)) * (W * Y)) * Uᴴ := by
              rw [hρU]; simp only [hW, Matrix.mul_assoc]
            have e2 : (V * Y * Uᴴ)ᴴ * σ * (V * Y * Uᴴ) = U * (Yᴴ * diagonal (fun i => ((q i : ℝ) : ℂ)) * Y) * Uᴴ := by
              rw [hσV]; simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, cV]
            have e3 : (V * Y * Uᴴ) * ρ * (V * Y * Uᴴ)ᴴ = V * (Y * diagonal (fun i => ((p i : ℝ) : ℂ)) * Yᴴ) * Vᴴ := by
              rw [hρU]; simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, cU]
            rw [e1, e2, e3, TRC _ _ hU1, TRC _ _ hU1, TRC _ _ hV1]
            simp only [trace, diag, diagonal_mul]
            simp only [mul_apply, diagonal_apply, conjTranspose_apply, mul_ite, ite_mul, mul_zero,
              zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Complex.re_sum,
              Finset.mul_sum]
            rw [Finset.sum_comm (f := fun j i => T * (Y j i * ↑(p i) * star (Y j i)).re)]
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
              Complex.conj_im, Complex.normSq_apply, Complex.mul_im]
            ring
          have AMGM : ∀ (p q T : ℝ) (w y : ℂ), 0 ≤ p → 0 ≤ q → 0 < T →
              2 * p * (w * y).re - (q + T * p) * Complex.normSq y ≤ Complex.normSq w * p ^ 2 / (q + T * p) := by
            intro p q T w y hp hq hT
            rcases (add_nonneg hq (mul_nonneg hT.le hp)).eq_or_lt with h | h
            · have hp0 : p = 0 := by nlinarith [mul_nonneg hT.le hp]
              rw [← h]; simp [hp0]
            · rw [le_div_iff₀ h]
              simp only [Complex.mul_re, Complex.normSq_apply]
              nlinarith [sq_nonneg ((q+T*p)*y.re - p*w.re), sq_nonneg ((q+T*p)*y.im + p*w.im)]
          have EQ : ∀ (p q T : ℝ) (w : ℂ), 0 ≤ p → 0 ≤ q → 0 < T →
              2 * p * (w * (((p / (q + T * p) : ℝ) : ℂ) * star w)).re
                - (q + T * p) * Complex.normSq (((p / (q + T * p) : ℝ) : ℂ) * star w)
                = Complex.normSq w * p ^ 2 / (q + T * p) := by
            intro p q T w hp hq hT
            rcases (add_nonneg hq (mul_nonneg hT.le hp)).eq_or_lt with h | h
            · have hp0 : p = 0 := by nlinarith [mul_nonneg hT.le hp]
              rw [← h]; simp [hp0]
            · have key : (q + T * p) * (p / (q + T * p)) = p := mul_div_cancel₀ p h.ne'
              rw [show Complex.normSq w * p ^ 2 / (q + T * p) = Complex.normSq w * p * (p / (q + T * p)) by ring]
              simp only [Complex.mul_re, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im,
                Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_im]
              linear_combination (-(p / (q + T * p)) * (w.re^2 + w.im^2)) * key
          have cU' : ∀ Z : Matrix n n ℂ, U * (Uᴴ * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
          have cV' : ∀ Z : Matrix n n ℂ, V * (Vᴴ * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, hV2, Matrix.one_mul]
          have hrow : ∀ i, ∑ j, Complex.normSq (W i j) = 1 := by
            intro i
            have h : W * Wᴴ = 1 := by
              simp only [hW, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, cV', hU1]
            have := congrArg Complex.re (congrFun (congrFun h i) i)
            simp only [mul_apply, conjTranspose_apply, Complex.re_sum, one_apply_eq, Complex.one_re] at this
            rw [← this]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [Complex.normSq_apply, Complex.mul_re]
          have htr : (trace ρ).re = ∑ i, p i := by
            rw [hρU, TRC _ _ hU1]; simp [trace]
          have hlogρ : (trace (ρ * cfc (Real.logb 2) ρ)).re = ∑ i, p i * Real.logb 2 (p i) := by
            rw [hUf]
            conv_lhs => rw [hρU]
            have e : U * diagonal (fun i => ((p i : ℝ) : ℂ)) * Uᴴ * (U * diagonal (fun i => ((Real.logb 2 (p i) : ℝ) : ℂ)) * Uᴴ)
                = U * (diagonal (fun i => ((p i : ℝ) : ℂ)) * diagonal (fun i => ((Real.logb 2 (p i) : ℝ) : ℂ))) * Uᴴ := by
              simp only [Matrix.mul_assoc, cU]
            rw [e, TRC _ _ hU1, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
            simp
          have hlogσ : (trace (ρ * cfc (Real.logb 2) σ)).re
              = ∑ i, ∑ j, Complex.normSq (W i j) * p i * Real.logb 2 (q j) := by
            rw [hVf, hρU]
            have e : U * diagonal (fun i => ((p i : ℝ) : ℂ)) * Uᴴ * (V * diagonal (fun i => ((Real.logb 2 (q i) : ℝ) : ℂ)) * Vᴴ)
                = U * (diagonal (fun i => ((p i : ℝ) : ℂ)) * (W * (diagonal (fun i => ((Real.logb 2 (q i) : ℝ) : ℂ)) * Wᴴ))) * Uᴴ := by
              simp only [hW, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hU2, Matrix.mul_one]
            rw [e, TRC _ _ hU1]
            simp only [trace, diag, diagonal_mul]
            simp only [mul_apply, diagonal_apply, conjTranspose_apply, mul_ite, ite_mul, mul_zero,
              zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Complex.re_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
              Complex.conj_im, Complex.normSq_apply, Complex.mul_im]
            ring
          have SUPP : LinearMap.ker (toLin' σ) ≤ LinearMap.ker (toLin' ρ) →
              ∀ i j, q j = 0 → Complex.normSq (W i j) * p i = 0 := by
            intro hker i j hqj
            have hσVc : σ * V = V * diagonal (fun i => ((q i : ℝ) : ℂ)) := by
              rw [hσV]; simp only [Matrix.mul_assoc, hV1, Matrix.mul_one]
            have hcol : (fun k => V k j) ∈ LinearMap.ker (toLin' σ) := by
              rw [LinearMap.mem_ker, toLin'_apply]
              ext k
              have := congrFun (congrFun hσVc k) j
              simp only [mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
                if_true, hqj, Complex.ofReal_zero] at this
              simpa [mulVec, dotProduct] using this
            have hρcol := hker hcol
            rw [LinearMap.mem_ker, toLin'_apply] at hρcol
            have h0 : (Vᴴ * (ρ * V)) j j = 0 := by
              rw [mul_apply]
              apply Finset.sum_eq_zero
              intro k _
              have := congrFun hρcol k
              simp only [mulVec, dotProduct, Pi.zero_apply] at this
              simp [mul_apply, this]
            have e : Vᴴ * (ρ * V) = Wᴴ * (diagonal (fun i => ((p i : ℝ) : ℂ)) * W) := by
              rw [hρU]; simp only [hW, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
            rw [e] at h0
            have h1 := congrArg Complex.re h0
            simp only [mul_apply, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
              conjTranspose_apply, Complex.re_sum, Complex.zero_re] at h1
            have h2 : ∑ i, Complex.normSq (W i j) * p i = 0 := by
              rw [← h1]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
                Complex.conj_im, Complex.normSq_apply, Complex.mul_im]
              ring
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (Complex.normSq_nonneg _) (hp i))).1 h2 i
              (Finset.mem_univ _)
          refine ⟨fun T => ∑ i, ∑ j, Complex.normSq (W i j) * p i ^ 2 / (q j + T * p i),
            fun T => ∑ i, ∑ j, Complex.normSq (W i j) * p i * Real.log (q j + T * p i), ?_, ?_, ?_, ?_, ?_⟩
          · intro T hT X
            have hX : V * (Vᴴ * X * U) * Uᴴ = X := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, hU2, Matrix.mul_one, ← Matrix.mul_assoc, hV2, Matrix.one_mul]
            rw [← hX, COORD]
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact AMGM _ _ _ _ _ (hp i) (hq j) hT
          · intro T hT
            refine ⟨V * Matrix.of (fun j i => ((p i / (q j + T * p i) : ℝ) : ℂ) * star (W i j)) * Uᴴ, ?_⟩
            rw [COORD]
            refine le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
            rw [Matrix.of_apply]
            exact (EQ _ _ _ _ (hp i) (hq j) hT).symm
          · intro T hT
            apply HasDerivAt.fun_sum
            intro i _
            apply HasDerivAt.fun_sum
            intro j _
            by_cases hp0 : p i = 0
            · simpa [hp0] using hasDerivAt_const T (0:ℝ)
            · have hpi : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hp0)
              have hd : 0 < q j + T * p i := add_pos_of_nonneg_of_pos (hq j) (mul_pos hT hpi)
              have := (((hasDerivAt_id' T).mul_const (p i)).const_add (q j)).log hd.ne'
              exact (this.const_mul (Complex.normSq (W i j) * p i)).congr_deriv (by ring)
          · intro hker
            apply continuousOn_finsetSum
            intro i _
            apply continuousOn_finsetSum
            intro j _
            by_cases h : Complex.normSq (W i j) * p i = 0
            · simp only [h, zero_mul]; exact continuousOn_const
            · have hq0 : 0 < q j := lt_of_le_of_ne (hq j) (fun e => h (SUPP hker i j e.symm))
              refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) (fun x hx => ?_))
              exact (add_pos_of_pos_of_nonneg hq0 (mul_nonneg (Set.mem_Ici.1 hx) (hp i))).ne'
          · have hlim : Filter.Tendsto (fun T => ∑ i, ∑ j, Complex.normSq (W i j) * p i *
                Real.log ((q j + T * p i) / (1 + T))) Filter.atTop
                (nhds (∑ i, ∑ j, Complex.normSq (W i j) * p i * Real.log (p i))) := by
              apply tendsto_finsetSum
              intro i _
              apply tendsto_finsetSum
              intro j _
              by_cases hp0 : p i = 0
              · simp [hp0]
              apply Filter.Tendsto.const_mul
              apply ((Real.continuousAt_log hp0).tendsto).comp
              have e : (fun T : ℝ => (q j + T * p i) / (1 + T)) =ᶠ[Filter.atTop]
                  fun T => p i + (q j - p i) / (1 + T) := by
                filter_upwards [Filter.eventually_gt_atTop 0] with T hT
                have : (1 + T) ≠ 0 := by linarith
                field_simp
                ring
              rw [Filter.tendsto_congr' e]
              simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
                (Filter.tendsto_atTop_add_const_left Filter.atTop (1:ℝ) Filter.tendsto_id))
            have hval : (∑ i, ∑ j, Complex.normSq (W i j) * p i * Real.log (q j + 0 * p i)) + Real.log 2 *
                ((trace (ρ * cfc (Real.logb 2) ρ)).re - (trace (ρ * cfc (Real.logb 2) σ)).re)
                = ∑ i, ∑ j, Complex.normSq (W i j) * p i * Real.log (p i) := by
              rw [hlogρ, hlogσ]
              have e2 : ∑ i, p i * Real.logb 2 (p i) = ∑ i, ∑ j, Complex.normSq (W i j) * p i * Real.logb 2 (p i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_mul, ← Finset.sum_mul, hrow, one_mul]
              rw [e2, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hl2 : Real.log 2 ≠ 0 := by positivity
              simp only [Real.logb, zero_mul, add_zero]
              field_simp
              ring
            rw [hval]
            refine hlim.congr' ?_
            filter_upwards [Filter.eventually_gt_atTop 0] with T hT
            rw [htr, Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            have e3 : p i * Real.log (1 + T) = ∑ j, Complex.normSq (W i j) * p i * Real.log (1 + T) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, hrow, one_mul]
            rw [e3, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hp0 : p i = 0
            · simp [hp0]
            · have hpi : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hp0)
              rw [Real.log_div (add_pos_of_nonneg_of_pos (hq j) (mul_pos hT hpi)).ne' (by linarith)]
              ring
        have NPSD : ∀ S : Matrix a a ℂ, S.PosSemidef → (N.apply S).PosSemidef := by
          intro S hS
          unfold QChannel.apply
          exact posSemidef_sum _ fun i _ => hS.mul_mul_conjTranspose_same (N.K i)
        have NTR : ∀ S : Matrix a a ℂ, trace (N.apply S) = trace S := by
          intro S
          unfold QChannel.apply
          rw [trace_sum]
          have : ∀ i, trace (N.K i * S * (N.K i)ᴴ) = trace ((N.K i)ᴴ * N.K i * S) := fun i => by
            rw [trace_mul_comm, Matrix.mul_assoc]
          simp only [this]
          rw [← trace_sum, ← Finset.sum_mul, N.complete, Matrix.one_mul]
        have NDUAL : ∀ (S : Matrix a a ℂ) (X : Matrix b b ℂ),
            trace (N.apply S * X) = trace (S * ∑ i, (N.K i)ᴴ * X * N.K i) := by
          intro S X
          unfold QChannel.apply
          rw [Finset.sum_mul, Finset.mul_sum, trace_sum, trace_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show N.K i * S * (N.K i)ᴴ * X = N.K i * (S * (N.K i)ᴴ * X) by simp only [Matrix.mul_assoc],
            trace_mul_comm]
          simp only [Matrix.mul_assoc]
        have NDH : ∀ X : Matrix b b ℂ, (∑ i, (N.K i)ᴴ * Xᴴ * N.K i) = (∑ i, (N.K i)ᴴ * X * N.K i)ᴴ := by
          intro X
          rw [conjTranspose_sum]
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        have KS : ∀ (S : Matrix a a ℂ), S.PosSemidef → ∀ A : Matrix b b ℂ,
            (trace ((∑ i, (N.K i)ᴴ * A * N.K i) * S * (∑ i, (N.K i)ᴴ * A * N.K i)ᴴ)).re
              ≤ (trace (A * N.apply S * Aᴴ)).re := by
          intro S hS A
          set M := ∑ i, (N.K i)ᴴ * A * N.K i with hM
          have hpos : (∑ i, (A * N.K i - N.K i * M) * S * (A * N.K i - N.K i * M)ᴴ).PosSemidef :=
            posSemidef_sum _ fun i _ => hS.mul_mul_conjTranspose_same _
          have h0 := hpos.trace_nonneg
          have hexp : ∀ i, (A * N.K i - N.K i * M) * S * (A * N.K i - N.K i * M)ᴴ
              = A * N.K i * S * (N.K i)ᴴ * Aᴴ - A * N.K i * S * Mᴴ * (N.K i)ᴴ
                - N.K i * M * S * (N.K i)ᴴ * Aᴴ + N.K i * M * S * Mᴴ * (N.K i)ᴴ := by
            intro i
            simp only [conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
            abel
          simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, trace_add, trace_sub] at h0
          have h1 : ∑ i, A * N.K i * S * (N.K i)ᴴ * Aᴴ = A * N.apply S * Aᴴ := by
            unfold QChannel.apply
            rw [Finset.mul_sum, Finset.sum_mul]
            simp only [Matrix.mul_assoc]
          have h2 : trace (∑ i, A * N.K i * S * Mᴴ * (N.K i)ᴴ) = trace (M * S * Mᴴ) := by
            rw [trace_sum]
            have : ∀ i, trace (A * N.K i * S * Mᴴ * (N.K i)ᴴ) = trace ((N.K i)ᴴ * A * N.K i * (S * Mᴴ)) := by
              intro i; rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
            simp only [this]
            rw [← trace_sum, ← Finset.sum_mul, ← hM, Matrix.mul_assoc]
          have h3 : trace (∑ i, N.K i * M * S * (N.K i)ᴴ * Aᴴ) = trace (M * S * Mᴴ) := by
            rw [trace_sum]
            have : ∀ i, trace (N.K i * M * S * (N.K i)ᴴ * Aᴴ) = trace (M * S * ((N.K i)ᴴ * Aᴴ * N.K i)) := by
              intro i
              rw [show N.K i * M * S * (N.K i)ᴴ * Aᴴ = N.K i * (M * S * (N.K i)ᴴ * Aᴴ) by
                simp only [Matrix.mul_assoc], trace_mul_comm]
              simp only [Matrix.mul_assoc]
            simp only [this]
            rw [← trace_sum, ← Finset.mul_sum, hM, ← NDH]
          have h4 : trace (∑ i, N.K i * M * S * Mᴴ * (N.K i)ᴴ) = trace (M * S * Mᴴ) := by
            rw [trace_sum]
            have : ∀ i, trace (N.K i * M * S * Mᴴ * (N.K i)ᴴ) = trace ((N.K i)ᴴ * N.K i * (M * S * Mᴴ)) := by
              intro i; rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
            simp only [this]
            rw [← trace_sum, ← Finset.sum_mul, N.complete, Matrix.one_mul]
          rw [h1, h2, h3, h4] at h0
          have h5 := (Complex.nonneg_iff.1 h0).1
          simp only [Complex.add_re, Complex.sub_re, Complex.zero_re] at h5
          linarith
        have NSUPP : LinearMap.ker (toLin' σ) ≤ LinearMap.ker (toLin' ρ) →
            LinearMap.ker (toLin' (N.apply σ)) ≤ LinearMap.ker (toLin' (N.apply ρ)) := by
          intro hk v hv
          rw [LinearMap.mem_ker, toLin'_apply] at hv ⊢
          have quad : ∀ (S : Matrix a a ℂ) (B : Matrix b a ℂ),
              star v ⬝ᵥ (B * S * Bᴴ) *ᵥ v = star (Bᴴ *ᵥ v) ⬝ᵥ S *ᵥ (Bᴴ *ᵥ v) := by
            intro S B
            rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
          have hsum : ∑ i, star ((N.K i)ᴴ *ᵥ v) ⬝ᵥ σ *ᵥ ((N.K i)ᴴ *ᵥ v) = 0 := by
            simp only [← quad]
            rw [← dotProduct_sum]
            have : ∑ i, (N.K i * σ * (N.K i)ᴴ) *ᵥ v = N.apply σ *ᵥ v := by
              unfold QChannel.apply; rw [sum_mulVec]
            rw [this, hv, dotProduct_zero]
          have hz : ∀ i, σ *ᵥ ((N.K i)ᴴ *ᵥ v) = 0 := by
            intro i
            rw [← hσ.dotProduct_mulVec_zero_iff]
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hσ.dotProduct_mulVec_nonneg _)).1 hsum i (Finset.mem_univ _)
          have hz' : ∀ i, ρ *ᵥ ((N.K i)ᴴ *ᵥ v) = 0 := by
            intro i
            have := hk (show (N.K i)ᴴ *ᵥ v ∈ LinearMap.ker (toLin' σ) by
              rw [LinearMap.mem_ker, toLin'_apply]; exact hz i)
            rw [LinearMap.mem_ker, toLin'_apply] at this
            exact this
          unfold QChannel.apply
          rw [sum_mulVec]
          apply Finset.sum_eq_zero
          intro i _
          rw [← mulVec_mulVec, ← mulVec_mulVec, hz' i, mulVec_zero]
        have hNρ := NPSD ρ hρ.1
        have hNσ := NPSD σ hσ
        by_cases hk : LinearMap.ker (Matrix.toLin' σ) ≤ LinearMap.ker (Matrix.toLin' ρ)
        · have hk' := NSUPP hk
          simp only [WildeQIT.QMemory.qRelEntropy]
          split_ifs with h1 h2
          swap
          · exact absurd hk h2
          swap
          · exact absurd hk' h1
          swap
          · exact le_top
          rw [EReal.coe_le_coe_iff]
          obtain ⟨G1, Φ1, A1, B1, C1, D1, E1⟩ := KEY ρ σ hρ.1 hσ
          obtain ⟨G2, Φ2, A2, B2, C2, D2, E2⟩ := KEY (N.apply ρ) (N.apply σ) hNρ hNσ
          have hG : ∀ T > 0, G2 T ≤ G1 T := by
            intro T hT
            obtain ⟨X, hX⟩ := B2 T hT
            refine hX.trans (le_trans ?_ (A1 T hT (∑ i, (N.K i)ᴴ * X * N.K i)))
            have k1 := KS σ hσ Xᴴ
            have k2 := KS ρ hρ.1 X
            rw [NDH] at k1
            simp only [Matrix.conjTranspose_conjTranspose] at k1
            rw [NDUAL]
            nlinarith [mul_le_mul_of_nonneg_left k2 hT.le]
          have hmono : MonotoneOn (fun T => Φ1 T - Φ2 T) (Set.Ici 0) := by
            apply monotoneOn_of_deriv_nonneg (convex_Ici 0) ((D1 hk).sub (D2 hk'))
            · rw [interior_Ici]
              intro T hT
              exact ((C1 T hT).sub (C2 T hT)).differentiableAt.differentiableWithinAt
            · rw [interior_Ici]
              intro T hT
              rw [((C1 T hT).sub (C2 T hT)).deriv]
              exact sub_nonneg.2 (hG T hT)
          have hlim := le_of_tendsto_of_tendsto E2 (E1.add_const (Φ2 0 - Φ1 0)) (by
            filter_upwards [Filter.eventually_ge_atTop 0] with T hT
            have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hT) hT
            simp only at this
            rw [NTR]
            linarith)
          have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have : Real.log 2 * ((Matrix.trace (N.apply ρ * cfc (Real.logb 2) (N.apply ρ))).re
              - (Matrix.trace (N.apply ρ * cfc (Real.logb 2) (N.apply σ))).re)
              ≤ Real.log 2 * ((Matrix.trace (ρ * cfc (Real.logb 2) ρ)).re
              - (Matrix.trace (ρ * cfc (Real.logb 2) σ)).re) := by linarith
          convert le_of_mul_le_mul_left this hl2
          all_goals rfl
        · simp only [WildeQIT.QMemory.qRelEntropy]
          split_ifs
          all_goals first | exact le_top | (exfalso; contradiction)
