-- Prove2me | solution 1 for IncentiveFinNet.Supplement.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:13:34.417366+00:00
-- url     : https://prove2.me/submissions/49b930ab-cedd-4424-b088-36df36e152dc

import Mathlib
import Definitions.hex_8b.hex_e0.Def_IncentiveFinNet_NetworkSetting
import Definitions.hex_b7.hex_f7.Def_IncentiveFinNet_Supplement_lamMax
import Definitions.hex_d1.hex_f0.Def_IncentiveFinNet_Supplement_sampleCov

open Matrix Filter Topology MeasureTheory ProbabilityTheory

open IncentiveFinNet
open IncentiveFinNet.Supplement

/-- **Theorem 5 (Small Sample Sizes are Sufficient for Fast Convergence)**, Jalan, Chakrabarti,
Sarkar, arXiv:2212.06808v3, §2.3, p.16 (proved in A.10, pp.42–44): "Suppose that `‖Σ‖`, `‖Σ⁻¹‖`,
`‖Γ‖`, and `‖Γ⁻¹‖` are `O(1)` with respect to `n` and all edges are allowed. Also, suppose that each
sample column of `X_i` is drawn independently from a `N(0, Σ)` distribution, and let
`µ̂ = (1/m) Σ_i X_i` and `Σ̂_i := 1/(m − 1) Σ_i (X_i − µ̂)(X_i − µ̂)ᵀ`. Let `η̂*` be the maximum dampening
factor using `(Σ̂_i)_{i∈[n]}` as defined in Theorem 4. Let `η*` be the dampening factor if `Σ̂_i` were
replaced by `Σ` for all `i`. If `m = ⌈n log n⌉`, then for large enough `n`,
`η̂* ≥ (1 − o(1))η*` with probability at least `1 − exp(−Ω(n))`."

Stated uniformly: for every bound `C` there are `c > 0`, a sequence `ε_n → 0` and a threshold `N`
such that for every `n ≥ N`, every `Σ ≻ 0` and every `γ > 0` with `‖Σ‖, ‖Σ⁻¹‖ ≤ C` and
`γ_i, γ_i⁻¹ ≤ C`, with `m = ⌈n ln n⌉` samples per agent drawn independently from `N(0, Σ)`, the
probability that every `Σ̂_i` is positive definite and `η̂* ≥ (1 − ε_n) η*` is at least
`1 − exp(−c n)`.

**Formalization Note**
* "`O(1)` with respect to `n`" is a bound `C` uniform in `n`; the `o(1)` sequence, the `Ω(n)`
  constant `c` and the threshold "large enough `n`" depend only on `C`. This uniform reading implies
  the reading for one fixed sequence of settings.
* `‖·‖` is the spectral norm `opNorm2`; `‖Γ‖ = max_i γ_i` and `‖Γ⁻¹‖ = max_i γ_i⁻¹`.
* All edges are allowed (`J_i = [n]`); `η*` and `η̂*` are `2/λ_max` of Theorem 4 (`etaStarAll`).
* `log` is the natural logarithm. The samples of agent `i` are `x i k`, `k < m`; all `n·m` samples
  are independent (`dataLaw`). The event includes that every `Σ̂_i` is positive definite, which
  `η̂*` presupposes. -/
theorem solution :
    ∀ C : ℝ, ∃ c : ℝ, 0 < c ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ (Sig : Matrix (Fin n) (Fin n) ℝ) (γ : Fin n → ℝ) (hγ : ∀ i, 0 < γ i),
        Sig.PosDef → opNorm2 Sig ≤ C → opNorm2 Sig⁻¹ ≤ C → (∀ i, γ i ≤ C) → (∀ i, (γ i)⁻¹ ≤ C) →
        1 - Real.exp (-(c * n)) ≤
          (dataLaw n (sampleSize n) Sig
            {x | (∀ i, (sampleCov (x i)).PosDef) ∧
              (1 - ε n) * etaStarAll γ hγ (fun _ => Sig) ≤
                etaStarAll γ hγ (fun i => sampleCov (x i))}).toReal := by
                  set_option maxHeartbeats 4000000 in
                  · intro C
                    have lemD : ∀ (n : ℕ), 1 ≤ n → ∀ (Sig : Matrix (Fin n) (Fin n) ℝ) (γ : Fin n → ℝ) (hγ : ∀ i, 0 < γ i)
                        (Sigs : Fin n → Matrix (Fin n) (Fin n) ℝ) (δ : ℝ), 0 ≤ δ → δ ≤ 1/2 → Sig.PosDef →
                        (∀ i, (Sigs i).IsHermitian) →
                        (∀ i (v : Fin n → ℝ), (1 - δ) * (v ⬝ᵥ (Sig *ᵥ v)) ≤ v ⬝ᵥ (Sigs i *ᵥ v) ∧
                            v ⬝ᵥ (Sigs i *ᵥ v) ≤ (1 + δ) * (v ⬝ᵥ (Sig *ᵥ v))) →
                        (∀ i, (Sigs i).PosDef) ∧
                          (1 - δ) / (1 + δ) * etaStarAll γ hγ (fun _ => Sig) ≤ etaStarAll γ hγ Sigs := by
                      intro n hn Sig γ hγ Sigs δ hδ0 hδ1 hSig hH hb
                      have h1δ : 0 < 1 - δ := sub_pos.mpr (lt_of_le_of_lt hδ1 one_half_lt_one)
                      have hpδ : 0 < 1 + δ := add_pos_of_pos_of_nonneg one_pos hδ0
                      have G : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (K : Matrix ι ι ℝ) (l : ι → ℝ),
                          Kᵀ = K → (∀ p, 0 < l p) →
                          ∃ μ0 : ℝ, μ0 ∈ spectrum ℝ (diagonal (fun p => (l p)⁻¹) * K) ∧
                            (∀ μ ∈ spectrum ℝ (diagonal (fun p => (l p)⁻¹) * K), μ ≤ μ0) ∧
                            (∃ v : ι → ℝ, v ≠ 0 ∧ v ⬝ᵥ (K *ᵥ v) = μ0 * (v ⬝ᵥ (diagonal l *ᵥ v))) ∧
                            (∀ v : ι → ℝ, v ⬝ᵥ (K *ᵥ v) ≤ μ0 * (v ⬝ᵥ (diagonal l *ᵥ v))) ∧
                            ∀ v : ι → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (diagonal l *ᵥ v) := by
                        intro ι _ _ _ K l hK hl
                        set A := diagonal (fun p => (l p)⁻¹) * K with hA
                        have hsm : ∀ (μ : ℝ) (x : ι → ℝ), (algebraMap ℝ (Matrix ι ι ℝ) μ - A) *ᵥ x = μ • x - A *ᵥ x := by
                          intro μ x
                          rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
                        have E1 : ∀ μ : ℝ, ∀ u : ι → ℝ, u ≠ 0 → A *ᵥ u = μ • u → μ ∈ spectrum ℝ A := by
                          intro μ u hu hAu
                          rw [spectrum.mem_iff]; intro hU
                          rw [← Matrix.mulVec_injective_iff_isUnit] at hU
                          apply hu
                          apply hU
                          rw [hsm, hsm, hAu, sub_self, mulVec_zero, smul_zero, sub_zero]
                        have E2 : ∀ μ ∈ spectrum ℝ A, ∃ u : ι → ℝ, u ≠ 0 ∧ A *ᵥ u = μ • u := by
                          intro μ hμ
                          rw [spectrum.mem_iff, ← Matrix.mulVec_injective_iff_isUnit] at hμ
                          by_contra h
                          push Not at h
                          apply hμ
                          intro a b hab
                          by_contra hne
                          apply h (a - b) (sub_ne_zero.mpr hne)
                          have : (algebraMap ℝ (Matrix ι ι ℝ) μ - A) *ᵥ (a - b) = 0 := by
                            rw [mulVec_sub, hab, sub_self]
                          rw [hsm] at this
                          exact (sub_eq_zero.mp this).symm
                        have E3 : ∀ (μ : ℝ) (u : ι → ℝ), A *ᵥ u = μ • u →
                            u ⬝ᵥ (K *ᵥ u) = μ * (u ⬝ᵥ (diagonal l *ᵥ u)) := by
                          intro μ u hAu
                          have h1 : diagonal l *ᵥ (A *ᵥ u) = K *ᵥ u := by
                            rw [hA, mulVec_mulVec, ← Matrix.mul_assoc, diagonal_mul_diagonal]
                            have : (fun i => l i * (l i)⁻¹) = fun _ => (1:ℝ) := by
                              funext i; exact mul_inv_cancel₀ (hl i).ne'
                            rw [this, diagonal_one, Matrix.one_mul]
                          rw [← h1, hAu, mulVec_smul, dotProduct_smul, smul_eq_mul]
                        have E4 : ∀ u : ι → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (diagonal l *ᵥ u) := by
                          intro u hu
                          obtain ⟨p, hp⟩ : ∃ p, u p ≠ 0 := by
                            by_contra h; push Not at h; exact hu (funext h)
                          simp only [dotProduct, mulVec_diagonal]
                          apply Finset.sum_pos' (fun i _ => ?_) ⟨p, Finset.mem_univ _, ?_⟩
                          · rw [mul_left_comm]; exact mul_pos (hl p) (mul_self_pos.mpr hp)
                          · rw [mul_left_comm]; exact mul_nonneg (hl i).le (mul_self_nonneg _)
                        let d : ι → ℝ := fun p => (Real.sqrt (l p))⁻¹
                        have hd : ∀ p, d p * d p = (l p)⁻¹ := fun p => by
                          simp only [d]; rw [← mul_inv, Real.mul_self_sqrt (hl p).le]
                        have hdne : ∀ p, d p ≠ 0 := fun p => inv_ne_zero (Real.sqrt_pos.mpr (hl p)).ne'
                        set B := diagonal d * K * diagonal d with hB
                        have hBh : B.IsHermitian := by
                          rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hB, transpose_mul, transpose_mul,
                            diagonal_transpose, hK, Matrix.mul_assoc]
                        have hT := isSymmetric_toEuclideanLin_iff.mpr hBh
                        set T := toEuclideanLin B with hTdef
                        have hTx : ∀ x : EuclideanSpace ℝ ι, (T x).ofLp = B *ᵥ x.ofLp := fun x => rfl
                        have hev := hT.hasEigenvalue_iSup_of_finiteDimensional
                        set μ0 := ⨆ x : { x : EuclideanSpace ℝ ι // x ≠ 0 },
                          RCLike.re (inner ℝ (T x) (x : EuclideanSpace ℝ ι)) / ‖(x : EuclideanSpace ℝ ι)‖ ^ 2 with hμ0
                        have hbdd : BddAbove (Set.range fun x : {x : EuclideanSpace ℝ ι // x ≠ 0} =>
                            RCLike.re (inner ℝ (T x) (x : EuclideanSpace ℝ ι)) / ‖(x : EuclideanSpace ℝ ι)‖ ^ 2) := by
                          refine ⟨‖toEuclideanCLM (𝕜 := ℝ) B‖, ?_⟩
                          rintro _ ⟨x, rfl⟩
                          exact le_trans (le_abs_self _)
                            ((toEuclideanCLM (𝕜 := ℝ) B).rayleighQuotient_le_norm (x : EuclideanSpace ℝ ι))
                        have E5 : ∀ v : ι → ℝ, v ⬝ᵥ (K *ᵥ v) ≤ μ0 * (v ⬝ᵥ (diagonal l *ᵥ v)) := by
                          intro v
                          by_cases hv : v = 0
                          · subst hv; rw [zero_dotProduct, zero_dotProduct, mul_zero]
                          let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun p => Real.sqrt (l p) * v p)
                          have hdx : diagonal d *ᵥ x.ofLp = v := by
                            funext p
                            simp only [x, mulVec_diagonal, d]
                            rw [inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hl p)).ne']
                          have hdx' : x.ofLp ᵥ* diagonal d = v := by
                            funext p; rw [← hdx, vecMul_diagonal, mulVec_diagonal, mul_comm]
                          have hx : x ≠ 0 := by
                            intro h; apply hv; rw [← hdx, h, WithLp.ofLp_zero, mulVec_zero]
                          have h1 : RCLike.re (inner ℝ (T x) x) = v ⬝ᵥ (K *ᵥ v) := by
                            rw [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, hTx, hB, star_trivial,
                              ← mulVec_mulVec, ← mulVec_mulVec, hdx, dotProduct_mulVec x.ofLp (diagonal d), hdx']
                          have h2 : ‖x‖ ^ 2 = v ⬝ᵥ (diagonal l *ᵥ v) := by
                            rw [EuclideanSpace.real_norm_sq_eq]
                            simp only [x, dotProduct, mulVec_diagonal]
                            refine Finset.sum_congr rfl (fun p _ => ?_)
                            rw [mul_pow, Real.sq_sqrt (hl p).le]; ring
                          have h3 : RCLike.re (inner ℝ (T x) x) / ‖x‖ ^ 2 ≤ μ0 := le_ciSup hbdd ⟨x, hx⟩
                          rwa [h1, h2, div_le_iff₀ (E4 v hv)] at h3
                        obtain ⟨w, hw⟩ := hev.exists_hasEigenvector
                        have hw1 : T w = μ0 • w := Module.End.mem_eigenspace_iff.mp hw.1
                        have hBw : B *ᵥ w.ofLp = μ0 • w.ofLp := by rw [← hTx, hw1]; rfl
                        set u := diagonal d *ᵥ w.ofLp with hudef
                        have hu : u ≠ 0 := by
                          intro h; apply hw.2; ext p; have := congrFun h p
                          simp only [u, mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at this
                          simpa [hdne p] using this
                        have hdd : diagonal d * diagonal d = diagonal (fun p => (l p)⁻¹) := by
                          rw [diagonal_mul_diagonal]; congr; funext p; exact hd p
                        have hAu : A *ᵥ u = μ0 • u := by
                          have : A * diagonal d = diagonal d * B := by
                            rw [hA, hB]; simp only [← Matrix.mul_assoc, hdd]
                          rw [hudef, mulVec_mulVec, this, ← mulVec_mulVec, hBw, mulVec_smul]
                        refine ⟨μ0, E1 μ0 u hu hAu, fun μ hμ => ?_, ⟨u, hu, E3 μ0 u hAu⟩, E5, E4⟩
                        obtain ⟨u', hu', hAu'⟩ := E2 μ hμ
                        have h1 := E3 μ u' hAu'
                        have h2 := E5 u'
                        have h3 := E4 u' hu'
                        rw [h1] at h2
                        exact le_of_mul_le_mul_right h2 h3
                      have hPD : ∀ i, (Sigs i).PosDef := fun i => by
                        refine Matrix.PosDef.of_dotProduct_mulVec_pos (hH i) (fun x hx => ?_)
                        have h1 := (hb i x).1
                        have h2 := hSig.dotProduct_mulVec_pos hx
                        rw [star_trivial] at h2 ⊢
                        exact lt_of_lt_of_le (mul_pos h1δ h2) h1
                      have hPD0 : ∀ i : Fin n, ((fun _ : Fin n => Sig) i).PosDef := fun _ => hSig
                      refine ⟨hPD, ?_⟩
                      rw [etaStarAll, dif_pos hPD0, etaStarAll, dif_pos hPD]
                      have INV : ∀ {m : Type} [Fintype m] [DecidableEq m] (A B : Matrix m m ℝ) (c : ℝ), 0 ≤ c →
                          A.PosDef → B.PosDef → (∀ y, c * (y ⬝ᵥ (A *ᵥ y)) ≤ y ⬝ᵥ (B *ᵥ y)) →
                          ∀ x, c * (x ⬝ᵥ (B⁻¹ *ᵥ x)) ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) := by
                        intro m _ _ A B c hc hA hB hAB x
                        have hBy : B *ᵥ (B⁻¹ *ᵥ x) = x := by
                          rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det B).mp hB.isUnit), one_mulVec]
                        have hAz : A *ᵥ (A⁻¹ *ᵥ x) = x := by
                          rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
                        set y := B⁻¹ *ᵥ x
                        set z := A⁻¹ *ᵥ x
                        have hAt : Aᵀ = A := by
                          have := hA.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
                        have hzA : z ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
                          rw [dotProduct_mulVec, ← mulVec_transpose, hAt, hAz]
                        have hpsd := hA.posSemidef.dotProduct_mulVec_nonneg (c • y - z)
                        rw [star_trivial] at hpsd
                        simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
                          smul_dotProduct, smul_eq_mul, hAz, hzA] at hpsd
                        have h1 := mul_le_mul_of_nonneg_left (hAB y) hc
                        rw [hBy] at h1
                        have e1 : y ⬝ᵥ x = x ⬝ᵥ y := dotProduct_comm _ _
                        have e2 : z ⬝ᵥ x = x ⬝ᵥ z := dotProduct_comm _ _
                        rw [e1] at hpsd h1
                        rw [e2] at hpsd
                        linear_combination h1 + hpsd
                      have hPsiMul : ∀ (T : NetworkSetting n) r (x : Fin n → ℝ), T.Psi r *ᵥ x = fun a => x a.1 := by
                        intro T r x; funext a
                        simp only [NetworkSetting.Psi, mulVec, dotProduct, of_apply, ite_mul, one_mul, zero_mul,
                          Finset.sum_ite_eq', Finset.mem_univ, if_true]
                      have hPsiVec : ∀ (T : NetworkSetting n) r (y : {k // k ∈ T.J r} → ℝ) (k : Fin n)
                          (hk : k ∈ T.J r), (y ᵥ* T.Psi r) k = y ⟨k, hk⟩ := by
                        intro T r y k hk
                        simp only [vecMul, dotProduct, NetworkSetting.Psi, of_apply]
                        rw [Finset.sum_eq_single ⟨k, hk⟩]
                        · rw [if_pos rfl, mul_one]
                        · intro b _ hb
                          have : k ≠ b.1 := fun h => hb (Subtype.ext h.symm)
                          rw [if_neg this, mul_zero]
                        · intro h; exact absurd (Finset.mem_univ _) h
                      have hMPDg : ∀ {m : Type} [Fintype m] [DecidableEq m] (P : Matrix m (Fin n) ℝ),
                          Function.Injective P.vecMul → ∀ g : ℝ, 0 < g → ∀ S1 : Matrix (Fin n) (Fin n) ℝ, S1.PosDef →
                          (g • (P * S1 * Pᵀ)).PosDef := by
                        intro m _ _ P hP g hg S1 hS1
                        apply Matrix.PosDef.smul _ hg
                        have := hS1.mul_mul_conjTranspose_same hP
                        rwa [conjTranspose_eq_transpose_of_trivial] at this
                      have hPinj : ∀ (T : NetworkSetting n) r, Function.Injective (T.Psi r).vecMul := by
                        intro T r y1 y2 h; funext a; have := congrFun h a.1
                        change (y1 ᵥ* T.Psi r) a.1 = (y2 ᵥ* T.Psi r) a.1 at this
                        rw [hPsiVec T r y1 a.1 a.2, hPsiVec T r y2 a.1 a.2] at this; exact this
                      have hMPD : ∀ (T : NetworkSetting n) r,
                          ((2 * T.γ r) • (T.Psi r * T.Sig r * (T.Psi r)ᵀ)).PosDef := fun T r =>
                        hMPDg _ (hPinj T r) _ (mul_pos two_pos (T.γ_pos r)) _ (T.Sig_posDef r)
                      have hQPD : ∀ (T : NetworkSetting n), (∀ i k, k ∈ T.J i) → ∀ r, (Q T r).PosDef := by
                        intro T hJ r
                        have := (hMPD T r).inv.conjTranspose_mul_mul_same (B := T.Psi r) ?_
                        · rw [conjTranspose_eq_transpose_of_trivial] at this; exact this
                        · intro x1 x2 h; funext k; have := congrFun h ⟨k, hJ r k⟩
                          rw [hPsiMul, hPsiMul] at this; exact this
                      have hQcmp : ∀ {m : Type} [Fintype m] [DecidableEq m] (P : Matrix m (Fin n) ℝ),
                          Function.Injective P.vecMul → ∀ g : ℝ, 0 < g → ∀ S1 S2 : Matrix (Fin n) (Fin n) ℝ,
                          S1.PosDef → S2.PosDef → ∀ c : ℝ, 0 ≤ c →
                          (∀ y, c * (y ⬝ᵥ (S1 *ᵥ y)) ≤ y ⬝ᵥ (S2 *ᵥ y)) →
                          ∀ x, c * (x ⬝ᵥ ((Pᵀ * (g • (P * S2 * Pᵀ))⁻¹ * P) *ᵥ x)) ≤
                            x ⬝ᵥ ((Pᵀ * (g • (P * S1 * Pᵀ))⁻¹ * P) *ᵥ x) := by
                        intro m _ _ P hP g hg S1 S2 hS1 hS2 c hc hS x
                        have hQf : ∀ N : Matrix m m ℝ, x ⬝ᵥ ((Pᵀ * N * P) *ᵥ x) = (P *ᵥ x) ⬝ᵥ (N *ᵥ (P *ᵥ x)) := by
                          intro N; rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
                        have hMf : ∀ (S0 : Matrix (Fin n) (Fin n) ℝ) y, y ⬝ᵥ ((g • (P * S0 * Pᵀ)) *ᵥ y) =
                            g * ((y ᵥ* P) ⬝ᵥ (S0 *ᵥ (y ᵥ* P))) := by
                          intro S0 y
                          rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec,
                            mulVec_transpose, dotProduct_mulVec y P]
                        rw [hQf, hQf]
                        refine INV _ _ c hc (hMPDg P hP g hg S1 hS1) (hMPDg P hP g hg S2 hS2) (fun y => ?_) _
                        rw [hMf, hMf]
                        rw [mul_left_comm]
                        exact mul_le_mul_of_nonneg_left (hS (y ᵥ* P)) hg.le
                      have hK1 : ∀ (P : Matrix (Fin n) (Fin n) ℝ) (r : Fin n) (v : Fin n × Fin n → ℝ),
                          v ⬝ᵥ (kroneckerMap (· * ·) (vecMulVec (Pi.single r 1) (Pi.single r 1)) P *ᵥ v) =
                            (fun j => v (r, j)) ⬝ᵥ (P *ᵥ fun j => v (r, j)) := by
                        intro P r v
                        simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, vecMulVec_apply,
                          Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq',
                          Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
                      have hK2 : ∀ (P : Matrix (Fin n) (Fin n) ℝ) (r : Fin n) (v : Fin n × Fin n → ℝ),
                          v ⬝ᵥ (kroneckerMap (· * ·) P (vecMulVec (Pi.single r 1) (Pi.single r 1)) *ᵥ v) =
                            (fun i => v (i, r)) ⬝ᵥ (P *ᵥ fun i => v (i, r)) := by
                        intro P r v
                        simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, vecMulVec_apply,
                          Pi.single_apply, ite_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq',
                          Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
                      have hKform : ∀ (T : NetworkSetting n) (v : Fin n × Fin n → ℝ), v ⬝ᵥ (matK T *ᵥ v) =
                          ∑ r, ((fun j => v (r, j)) ⬝ᵥ (Q T r *ᵥ fun j => v (r, j)) +
                            (fun i => v (i, r)) ⬝ᵥ (Q T r *ᵥ fun i => v (i, r))) := by
                        intro T v
                        rw [matK, sum_mulVec, dotProduct_sum]
                        refine Finset.sum_congr rfl (fun r _ => ?_)
                        rw [add_mulVec, dotProduct_add, hK1, hK2]
                      have hKsymm : ∀ (T : NetworkSetting n), (∀ i k, k ∈ T.J i) → (matK T)ᵀ = matK T := by
                        intro T hJ
                        have hQt : ∀ r, (Q T r)ᵀ = Q T r := fun r => by
                          have := (hQPD T hJ r).isHermitian
                          rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
                        rw [matK, transpose_sum]
                        refine Finset.sum_congr rfl (fun r _ => ?_)
                        rw [transpose_add, ← kroneckerMap_transpose, ← kroneckerMap_transpose, transpose_vecMulVec, hQt]
                      have hspec : ∀ (T : NetworkSetting n) (hJ : ∀ x : Fin n × Fin n, x.2 ∈ T.J x.1),
                          spectrum ℝ (LKR T) = spectrum ℝ (matLpinv T * matK T) := by
                        intro T hJ
                        have : LKR T = reindexAlgEquiv ℝ ℝ (Equiv.subtypeUnivEquiv hJ).symm
                            (matLpinv T * matK T) := rfl
                        rw [this, AlgEquiv.spectrum_eq]
                      have hlam : ∀ T : NetworkSetting n, (∀ i k, k ∈ T.J i) → ∃ (μ : ℝ) (v : Fin n × Fin n → ℝ),
                          lamMax T = μ ∧ v ≠ 0 ∧ v ⬝ᵥ (matK T *ᵥ v) = μ * (v ⬝ᵥ (matL T *ᵥ v)) ∧
                          (∀ w, w ⬝ᵥ (matK T *ᵥ w) ≤ μ * (w ⬝ᵥ (matL T *ᵥ w))) ∧
                          (∀ w, w ≠ 0 → 0 < w ⬝ᵥ (matL T *ᵥ w)) := by
                        intro T hJ
                        have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
                        obtain ⟨μ, hμ, hmax, ⟨v, hv, hveq⟩, hbd, hLpos⟩ :=
                          G (matK T) (fun p => Q T p.1 p.2 p.2 + Q T p.2 p.1 p.1) (hKsymm T hJ)
                            (fun p => add_pos (hQPD T hJ _).diag_pos (hQPD T hJ _).diag_pos)
                        refine ⟨μ, v, ?_, hv, hveq, hbd, hLpos⟩
                        rw [lamMax, hspec T (fun x => hJ _ _)]
                        exact IsGreatest.csSup_eq ⟨hμ, hmax⟩
                      let S : NetworkSetting n := ⟨0, γ, fun _ => Sig, fun _ => Finset.univ, hγ, hPD0,
                        fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩⟩
                      let Sh : NetworkSetting n := ⟨0, γ, Sigs, fun _ => Finset.univ, hγ, hPD,
                        fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩⟩
                      show (1 - δ) / (1 + δ) * (2 / lamMax S) ≤ 2 / lamMax Sh
                      obtain ⟨μ, -, hμ, -, -, hbd, hLposS⟩ := hlam S (fun _ _ => Finset.mem_univ _)
                      obtain ⟨μh, v, hμh, hv, hveq, -, hLpos⟩ := hlam Sh (fun _ _ => Finset.mem_univ _)
                      rw [hμ, hμh]
                      have hQ1 : ∀ r x, (1 - δ) * (x ⬝ᵥ (Q Sh r *ᵥ x)) ≤ x ⬝ᵥ (Q S r *ᵥ x) :=
                        fun r x => hQcmp (S.Psi r) (hPinj S r) (2 * γ r) (mul_pos two_pos (hγ r)) Sig (Sigs r) hSig
                          (hPD r) (1 - δ) h1δ.le (fun y => (hb r y).1) x
                      have hQ2' : ∀ r x, (1 + δ)⁻¹ * (x ⬝ᵥ (Q S r *ᵥ x)) ≤ x ⬝ᵥ (Q Sh r *ᵥ x) :=
                        fun r x => hQcmp (S.Psi r) (hPinj S r) (2 * γ r) (mul_pos two_pos (hγ r)) (Sigs r) Sig (hPD r)
                          hSig (1 + δ)⁻¹ (inv_nonneg.mpr hpδ.le) (fun y => by
                            rw [inv_mul_le_iff₀ hpδ]; exact (hb r y).2) x
                      have hQ2 : ∀ r x, x ⬝ᵥ (Q S r *ᵥ x) ≤ (1 + δ) * (x ⬝ᵥ (Q Sh r *ᵥ x)) := by
                        intro r x; have := hQ2' r x; rwa [inv_mul_le_iff₀ hpδ] at this
                      have hd : ∀ (T : NetworkSetting n) r j, Q T r j j = Pi.single j 1 ⬝ᵥ (Q T r *ᵥ Pi.single j 1) := by
                        intro T r j; rw [single_dotProduct, one_mul, mulVec_single_one]; rfl
                      have hL : ∀ w, w ⬝ᵥ (matL S *ᵥ w) ≤ (1 + δ) * (w ⬝ᵥ (matL Sh *ᵥ w)) := by
                        intro w
                        simp only [matL, dotProduct, mulVec_diagonal, Finset.mul_sum]
                        apply Finset.sum_le_sum
                        intro p _
                        have e1 := hQ2 p.1 (Pi.single p.2 1)
                        have e2 := hQ2 p.2 (Pi.single p.1 1)
                        rw [← hd, ← hd] at e1 e2
                        have h0 : 0 ≤ w p * w p := mul_self_nonneg _
                        have := mul_le_mul_of_nonneg_right (add_le_add e1 e2) h0
                        linear_combination this
                      have hK : (1 - δ) * (v ⬝ᵥ (matK Sh *ᵥ v)) ≤ v ⬝ᵥ (matK S *ᵥ v) := by
                        rw [hKform, hKform, Finset.mul_sum]
                        apply Finset.sum_le_sum
                        intro r _
                        rw [mul_add]
                        exact add_le_add (hQ1 r (fun j => v (r, j))) (hQ1 r (fun i => v (i, r)))
                      have hnn : ∀ r x, 0 ≤ x ⬝ᵥ (Q Sh r *ᵥ x) := fun r x => by
                        have := (hQPD Sh (fun _ _ => Finset.mem_univ _) r).posSemidef.dotProduct_mulVec_nonneg x
                        rwa [star_trivial] at this
                      have hKpos : 0 < v ⬝ᵥ (matK Sh *ᵥ v) := by
                        obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
                          by_contra h; push Not at h; exact hv (funext h)
                        rw [hKform]
                        apply Finset.sum_pos' (fun r _ => add_nonneg (hnn _ _) (hnn _ _)) ⟨p.1, Finset.mem_univ _, ?_⟩
                        have hx : (fun j => v (p.1, j)) ≠ 0 := fun h => hp (congrFun h p.2)
                        have := (hQPD Sh (fun _ _ => Finset.mem_univ _) p.1).dotProduct_mulVec_pos hx
                        rw [star_trivial] at this
                        exact add_pos_of_pos_of_nonneg this (hnn p.1 (fun i => v (i, p.1)))
                      have hLh := hLpos v hv
                      have hLs := hLposS v hv
                      have hb1 := hbd v
                      have hL1 := hL v
                      have hμhpos : 0 < μh := pos_of_mul_pos_left (by rw [← hveq]; exact hKpos) hLh.le
                      have hμpos : 0 < μ :=
                        pos_of_mul_pos_left (lt_of_lt_of_le (lt_of_lt_of_le (mul_pos h1δ hKpos) hK) hb1) hLs.le
                      have key : (1 - δ) * μh ≤ (1 + δ) * μ := by
                        have h1 : (1 - δ) * μh * (v ⬝ᵥ (matL Sh *ᵥ v)) ≤ (1 + δ) * μ * (v ⬝ᵥ (matL Sh *ᵥ v)) := by
                          have e := mul_le_mul_of_nonneg_left hL1 hμpos.le
                          rw [mul_assoc, ← hveq]
                          linear_combination hK + hb1 + e
                        exact le_of_mul_le_mul_right h1 hLh
                      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hpδ hμpos) hμhpos]
                      linear_combination 2 * key
                    have lemN : ∀ n : ℕ, ∃ N : Finset (EuclideanSpace ℝ (Fin n)), N.card ≤ 9 ^ n ∧
                        (∀ w ∈ N, ‖w‖ = 1) ∧ ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ∃ w ∈ N, ‖v - w‖ ≤ 1/4 := by
                      intro n
                      -- good sets: unit vectors, pairwise separated by more than 1/4
                      let Good : Finset (EuclideanSpace ℝ (Fin n)) → Prop := fun F =>
                        (∀ w ∈ F, ‖w‖ = 1) ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 1/4 < ‖x - y‖
                      have hbound : ∀ F, Good F → F.card ≤ 9 ^ n := by
                        intro F hF
                        rcases Nat.eq_zero_or_pos n with hn | hn
                        · subst hn
                          -- no unit vectors in dimension 0
                          rcases F.eq_empty_or_nonempty with h | ⟨w, hw⟩
                          · simp [h]
                          · exfalso
                            have h1 := hF.1 w hw
                            have : w = 0 := Subsingleton.elim _ _
                            rw [this, norm_zero] at h1
                            norm_num at h1
                        have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
                          have : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
                            rw [finrank_euclideanSpace_fin]; exact hn
                          exact Module.nontrivial_of_finrank_pos this
                        have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
                        have hdisj : (F : Set (EuclideanSpace ℝ (Fin n))).PairwiseDisjoint
                            (fun w => Metric.ball w (1/8)) := by
                          intro x hx y hy hxy
                          rw [Function.onFun, Set.disjoint_left]
                          intro z hz1 hz2
                          have h := hF.2 x hx y hy hxy
                          rw [Metric.mem_ball] at hz1 hz2
                          have : ‖x - y‖ < 1/4 := by
                            rw [← dist_eq_norm]
                            calc dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
                              _ < 1/8 + 1/8 := by rw [dist_comm x z]; exact add_lt_add hz1 hz2
                              _ = 1/4 := by norm_num
                          linarith
                        have hsub : (⋃ w ∈ F, Metric.ball w (1/8)) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (9/8) := by
                          intro z hz
                          simp only [Set.mem_iUnion] at hz
                          obtain ⟨w, hw, hz⟩ := hz
                          rw [Metric.mem_ball] at hz ⊢
                          have h1 := hF.1 w hw
                          calc dist z 0 ≤ dist z w + dist w 0 := dist_triangle _ _ _
                            _ < 1/8 + 1 := by
                                rw [dist_zero_right, h1]; linarith
                            _ = 9/8 := by norm_num
                        have hmeas := measure_biUnion_finset (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
                          hdisj (fun b _ => measurableSet_ball)
                        have hle := measure_mono (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hsub
                        rw [hmeas] at hle
                        simp only [Measure.addHaar_ball _ _ (by norm_num : (0:ℝ) ≤ 1/8),
                          Measure.addHaar_ball _ _ (by norm_num : (0:ℝ) ≤ 9/8), hfr, Finset.sum_const,
                          nsmul_eq_mul] at hle
                        set V := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) with hV
                        have hV0 : V ≠ 0 := (Metric.measure_ball_pos _ _ (by norm_num)).ne'
                        have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
                        rw [← mul_assoc] at hle
                        have h2 := (ENNReal.mul_le_mul_iff_left hV0 hVt).mp hle
                        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
                          ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
                        have h3 : ((F.card : ℕ) : ℝ) ≤ (9 : ℝ) ^ n := by
                          have e : (9:ℝ) ^ n = (9/8 : ℝ) ^ n * 8 ^ n := by
                            rw [← mul_pow]; norm_num
                          have e2 : (F.card : ℝ) = (F.card : ℝ) * (1/8 : ℝ) ^ n * 8 ^ n := by
                            rw [mul_assoc, ← mul_pow]; norm_num
                          rw [e, e2]
                          exact mul_le_mul_of_nonneg_right h2 (by positivity)
                        exact_mod_cast h3
                      -- choose a good set of maximal cardinality
                      let S : Set ℕ := {k | ∃ F, Good F ∧ F.card = k}
                      have hS0 : (0 : ℕ) ∈ S := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
                      have hSb : BddAbove S := ⟨9 ^ n, by
                        rintro k ⟨F, hF, rfl⟩; exact hbound F hF⟩
                      obtain ⟨F, hF, hFc⟩ := Nat.sSup_mem ⟨0, hS0⟩ hSb
                      refine ⟨F, hbound F hF, hF.1, ?_⟩
                      intro v hv
                      by_contra hcon
                      push Not at hcon
                      have hvF : v ∉ F := by
                        intro h
                        have := hcon v h
                        rw [sub_self, norm_zero] at this
                        norm_num at this
                      have hG : Good (insert v F) := by
                        refine ⟨?_, ?_⟩
                        · intro w hw
                          rcases Finset.mem_insert.mp hw with rfl | hw
                          · exact hv
                          · exact hF.1 w hw
                        · intro x hx y hy hxy
                          rcases Finset.mem_insert.mp hx with hx' | hx' <;>
                            rcases Finset.mem_insert.mp hy with hy' | hy'
                          · exact absurd (hx'.trans hy'.symm) hxy
                          · rw [hx']; exact hcon y hy'
                          · rw [hy', ← norm_neg, neg_sub]; exact hcon x hx'
                          · exact hF.2 x hx' y hy' hxy
                      have hmem : (insert v F).card ∈ S := ⟨_, hG, rfl⟩
                      have := le_csSup hSb hmem
                      rw [Finset.card_insert_of_notMem hvF, ← hFc] at this
                      omega
                    have lemQ : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), Aᵀ = A →
                        ∀ (N : Finset (EuclideanSpace ℝ (Fin n))),
                        (∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ∃ w ∈ N, ‖v - w‖ ≤ 1/4) →
                        (∀ w ∈ N, ‖w‖ = 1) →
                        ∀ d : ℝ, 0 ≤ d → (∀ w ∈ N, |∑ a, ∑ b, w a * A a b * w b| ≤ d) →
                        ∀ v : EuclideanSpace ℝ (Fin n), |∑ a, ∑ b, v a * A a b * v b| ≤ 2 * d * ‖v‖ ^ 2 := by
                      intro n A hA N hN hN1 d hd hNd v
                      obtain ⟨B, hBdef⟩ : ∃ B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ,
                          ∀ x y, B x y = ∑ a, ∑ b, x a * A a b * y b := ⟨_, fun _ _ => rfl⟩
                      have hNd' : ∀ w ∈ N, |B w w| ≤ d := fun w hw => by rw [hBdef]; exact hNd w hw
                      rw [← hBdef]
                      have hadd_l : ∀ x y z, B (x + y) z = B x z + B y z := by
                        intro x y z
                        simp only [hBdef, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
                      have hsmul_l : ∀ (c : ℝ) x y, B (c • x) y = c * B x y := by
                        intro c x y
                        simp only [hBdef, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
                        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                        ring
                      have hsymm : ∀ x y, B x y = B y x := by
                        intro x y
                        rw [hBdef, hBdef, Finset.sum_comm]
                        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                        have h1 : A b a = A a b := by
                          have := congrFun (congrFun hA a) b
                          simpa [Matrix.transpose_apply] using this
                        rw [h1]; ring
                      have hadd_r : ∀ x y z, B z (x + y) = B z x + B z y := by
                        intro x y z; rw [hsymm, hadd_l, hsymm x, hsymm y]
                      have hsmul_r : ∀ (c : ℝ) x y, B y (c • x) = c * B y x := by
                        intro c x y; rw [hsymm, hsmul_l, hsymm]
                      have hsub : ∀ x y : EuclideanSpace ℝ (Fin n), x - y = x + (-1 : ℝ) • y := by
                        intro x y; rw [neg_one_smul, sub_eq_add_neg]
                      -- polarization
                      have hpol : ∀ x y, B (x + y) (x + y) - B (x - y) (x - y) = 4 * B x y := by
                        intro x y
                        rw [hsub, hadd_l, hadd_l, hadd_r, hadd_r, hadd_r, hadd_r, hsmul_l, hsmul_r, hsmul_l,
                          hsmul_r, hsymm y x]
                        ring
                      have hdiff : ∀ x y, B x x - B y y = B (x - y) (x + y) := by
                        intro x y
                        rw [hsub, hadd_l, hadd_r, hadd_r, hsmul_l, hsmul_l, hsymm y x]
                        ring
                      have hzero : ∀ y, B 0 y = 0 := by
                        intro y; have := hsmul_l 0 0 y; simpa using this
                      by_cases hv : v = 0
                      · subst hv; rw [hzero]; simp
                      -- maximizer on the unit sphere
                      have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := by
                        refine ⟨‖v‖⁻¹ • v, ?_⟩
                        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
                          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
                      have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) => |B x x| := by
                        have : (fun x : EuclideanSpace ℝ (Fin n) => |B x x|) =
                            fun x => |∑ a, ∑ b, x a * A a b * x b| := by
                          funext x; rw [hBdef]
                        rw [this]
                        fun_prop
                      obtain ⟨v0, hv0S, hv0max⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMaxOn
                        hne hcont.continuousOn
                      set M := |B v0 v0| with hM
                      have hv0 : ‖v0‖ = 1 := by simpa using hv0S
                      have hunit : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → |B x x| ≤ M := by
                        intro x hx
                        exact hv0max (by simpa using hx)
                      have hM0 : 0 ≤ M := abs_nonneg _
                      have hq : ∀ x, |B x x| ≤ M * ‖x‖ ^ 2 := by
                        intro x
                        by_cases hx : x = 0
                        · subst hx; rw [hzero]; simp
                        have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
                        have h1 := hunit (‖x‖⁻¹ • x) (by
                          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn])
                        rw [hsmul_l, hsmul_r, abs_mul, abs_mul, abs_inv, abs_norm] at h1
                        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
                        have : |B x x| = ‖x‖ ^ 2 * (‖x‖⁻¹ * (‖x‖⁻¹ * |B x x|)) := by
                          field_simp
                        rw [this]
                        have h2 : ‖x‖⁻¹ * (‖x‖⁻¹ * |B x x|) ≤ M := h1
                        nlinarith [sq_nonneg ‖x‖]
                      -- bilinear bound for unit vectors
                      have hbu : ∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → ‖y‖ = 1 → |B x y| ≤ M := by
                        intro x y hx hy
                        have h1 := hq (x + y)
                        have h2 := hq (x - y)
                        have hp := hpol x y
                        have e1 := norm_add_sq_real x y
                        have e2 := norm_sub_sq_real x y
                        rw [hx, hy] at e1 e2
                        have : |4 * B x y| ≤ |B (x + y) (x + y)| + |B (x - y) (x - y)| := by
                          rw [← hp]; exact abs_sub _ _
                        rw [abs_mul] at this
                        have h4 : |(4:ℝ)| = 4 := by norm_num
                        rw [h4] at this
                        nlinarith
                      have hb : ∀ x y : EuclideanSpace ℝ (Fin n), |B x y| ≤ M * ‖x‖ * ‖y‖ := by
                        intro x y
                        by_cases hx : x = 0
                        · subst hx; rw [hzero]; simp
                        by_cases hy : y = 0
                        · subst hy; rw [hsymm, hzero]; simp
                        have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
                        have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
                        have h1 := hbu (‖x‖⁻¹ • x) (‖y‖⁻¹ • y)
                          (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn])
                          (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyn])
                        rw [hsmul_l, hsmul_r, abs_mul, abs_mul, abs_inv, abs_norm, abs_inv, abs_norm] at h1
                        have : |B x y| = ‖x‖ * ‖y‖ * (‖x‖⁻¹ * (‖y‖⁻¹ * |B x y|)) := by
                          field_simp
                        rw [this]
                        have hp : 0 ≤ ‖x‖ * ‖y‖ := by positivity
                        calc ‖x‖ * ‖y‖ * (‖x‖⁻¹ * (‖y‖⁻¹ * |B x y|)) ≤ ‖x‖ * ‖y‖ * M :=
                              mul_le_mul_of_nonneg_left h1 hp
                          _ = M * ‖x‖ * ‖y‖ := by ring
                      -- M ≤ 2 d
                      obtain ⟨w, hwN, hvw⟩ := hN v0 hv0
                      have hw1 := hN1 w hwN
                      have hsum : ‖v0 + w‖ ≤ 2 := by
                        calc ‖v0 + w‖ ≤ ‖v0‖ + ‖w‖ := norm_add_le _ _
                          _ = 2 := by rw [hv0, hw1]; norm_num
                      have hd1 : |B v0 v0 - B w w| ≤ M / 2 := by
                        rw [hdiff]
                        calc |B (v0 - w) (v0 + w)| ≤ M * ‖v0 - w‖ * ‖v0 + w‖ := hb _ _
                          _ ≤ M * (1/4) * 2 := by
                              apply mul_le_mul (mul_le_mul_of_nonneg_left hvw hM0) hsum (norm_nonneg _)
                              positivity
                          _ = M / 2 := by ring
                      have hMd : M ≤ 2 * d := by
                        have h1 := hNd' w hwN
                        have h2 : |B v0 v0| ≤ |B v0 v0 - B w w| + |B w w| := by
                          have := abs_add_le (B v0 v0 - B w w) (B w w)
                          simpa using this
                        rw [← hM] at h2
                        linarith
                      calc |B v v| ≤ M * ‖v‖ ^ 2 := hq v
                        _ ≤ 2 * d * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hMd (by positivity)
                    have lemP1 : ∀ (n m : ℕ) (w : EuclideanSpace ℝ (Fin n)), ‖w‖ = 1 → ∀ S : Set (Fin m → ℝ),
                        MeasurableSet S →
                        (Measure.pi (fun _ : Fin m => stdGaussian (EuclideanSpace ℝ (Fin n))))
                          {z | (fun k => ∑ a, w a * z k a) ∈ S} = (Measure.pi (fun _ : Fin m => gaussianReal 0 1)) S := by
                      intro n m w hw S hS
                      obtain ⟨L, hLdef⟩ : ∃ L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)), L = innerSL ℝ w := ⟨_, rfl⟩
                      have hL : ∀ x : EuclideanSpace ℝ (Fin n), L x = ∑ a, w a * x a := by
                        intro x
                        rw [hLdef, innerSL_apply_apply, PiLp.inner_apply]
                        exact Finset.sum_congr rfl fun a _ => by rw [RCLike.inner_apply, conj_trivial, mul_comm]
                      have hmap : (stdGaussian (EuclideanSpace ℝ (Fin n))).map L = gaussianReal 0 1 := by
                        rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
                          variance_dual_stdGaussian]
                        congr 1
                        rw [hLdef, innerSL_apply_norm, hw]
                        simp
                      have hset : {z : Fin m → EuclideanSpace ℝ (Fin n) | (fun k => ∑ a, w a * z k a) ∈ S}
                          = (fun z k => L (z k)) ⁻¹' S := by
                        ext z; simp only [Set.mem_setOf_eq, Set.mem_preimage, hL]
                      have hmeas : Measurable (fun (z : Fin m → EuclideanSpace ℝ (Fin n)) k => L (z k)) := by
                        fun_prop
                      rw [hset, ← Measure.map_apply hmeas hS]
                      congr 1
                      rw [Measure.pi_map_pi (fun _ => L.continuous.aemeasurable)]
                      simp only [hmap]
                    have lemP1' : ∀ (n m : ℕ) (w : EuclideanSpace ℝ (Fin n)) (z : Fin m → EuclideanSpace ℝ (Fin n)),
                        ∑ a, ∑ b, w a * sampleCov z a b * w b =
                          ((m : ℝ) - 1)⁻¹ * ∑ k, ((∑ a, w a * z k a) - (m : ℝ)⁻¹ * ∑ j, (∑ a, w a * z j a)) ^ 2 := by
                      intro n m w z
                      have key : ∀ k, (∑ a, w a * z k a) - (m : ℝ)⁻¹ * ∑ j, (∑ a, w a * z j a)
                          = ∑ a, w a * (z k a - (m : ℝ)⁻¹ * ∑ j, z j a) := by
                        intro k
                        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
                        congr 1
                        rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
                      have hR : ∑ k : Fin m, ((∑ a, w a * z k a) - (m : ℝ)⁻¹ * ∑ j, (∑ a, w a * z j a)) ^ 2
                          = ∑ k : Fin m, ∑ a, ∑ b, (w a * (z k a - (m : ℝ)⁻¹ * ∑ j, z j a)) *
                              (w b * (z k b - (m : ℝ)⁻¹ * ∑ j, z j b)) := by
                        refine Finset.sum_congr rfl fun k _ => ?_
                        rw [key k, sq, Finset.sum_mul_sum]
                      rw [hR]
                      simp only [sampleCov, Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, smul_eq_mul,
                        Finset.mul_sum, Finset.sum_mul]
                      conv_rhs => rw [Finset.sum_comm]; enter [2, a]; rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun a _ => ?_
                      refine Finset.sum_congr rfl fun b _ => ?_
                      refine Finset.sum_congr rfl fun k _ => ?_
                      ring
                    have lemP2 : ∀ (m : ℕ) (d : ℝ), 0 < d → d ≤ 1 → 20 ≤ (m : ℝ) * d →
                        (Measure.pi (fun _ : Fin m => gaussianReal 0 1))
                          {y | d < |((m : ℝ) - 1)⁻¹ * ∑ k, (y k - (m : ℝ)⁻¹ * ∑ j, y j) ^ 2 - 1|} ≤
                          ENNReal.ofReal (6 * Real.exp (-((m : ℝ) * d ^ 2 / 100))) := by
                      intro m d hd0 hd1 hmd
                      have hdd : d ^ 2 ≤ d := by rw [sq]; exact mul_le_of_le_one_left hd0.le hd1
                      have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
                      have hgen : ∀ a b e : ℝ, 0 < b → Real.exp (2*(a+e)) ≤ b → Real.exp a * (√b)⁻¹ ≤ Real.exp (-e) := by
                        intro a b e hb h
                        have hsb : 0 < √b := Real.sqrt_pos.mpr hb
                        have hsq : Real.exp (a + e) ≤ √b := by
                          rw [← Real.sqrt_sq (Real.exp_pos _).le]
                          apply Real.sqrt_le_sqrt
                          rw [sq, ← Real.exp_add, ← two_mul]; exact h
                        rw [mul_inv_le_iff₀ hsb, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), ← Real.exp_add]
                        exact hsq
                      have hexpb : ∀ x : ℝ, |x| ≤ 1 → Real.exp x ≤ 1 + x + x^2 := by
                        intro x hx
                        have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
                        linear_combination this
                      have hU : Real.exp (-(d/16) * (1 + d/2)) * (√(1 - 2*(d/16)))⁻¹ ≤ Real.exp (-(d^2/100)) := by
                        refine hgen _ _ _ (by linear_combination (1/8) * hd1) ?_
                        have hw : 2 * (-(d/16) * (1 + d/2) + d^2/100) = -(d/8 + 17/400*d^2) := by ring
                        have hA0 : 0 ≤ d/8 + 17/400*d^2 := by linear_combination (1/8) * hd0.le + (17/400) * hd2
                        have hA1 : d/8 + 17/400*d^2 ≤ 67/400*d := by linear_combination (17/400) * hdd
                        have hAA := mul_le_mul hA1 hA1 hA0 (by linear_combination (67/400) * hd0.le)
                        rw [hw]
                        refine (hexpb _ ?_).trans ?_
                        · rw [abs_neg, abs_of_nonneg hA0]; linear_combination hA1 + (67/400) * hd1
                        · rw [neg_sq, sq]; linear_combination hAA + (2311/160000) * hd2
                      have hL : Real.exp (-(-(d/10)) * (1 - d/2)) * (√(1 - 2*(-(d/10))))⁻¹ ≤ Real.exp (-(d^2/100)) := by
                        refine hgen _ _ _ (by linear_combination (1/5) * hd0) ?_
                        have hw : 2 * (-(-(d/10)) * (1 - d/2) + d^2/100) = d/5 - 2/25*d^2 := by ring
                        have hA0 : 0 ≤ d/5 - 2/25*d^2 := by linear_combination (2/25) * hdd + (3/25) * hd0.le
                        have hA1 : d/5 - 2/25*d^2 ≤ 1/5*d := by linear_combination (2/25) * hd2
                        have hAA := mul_le_mul hA1 hA1 hA0 (by linear_combination (1/5) * hd0.le)
                        rw [hw]
                        refine (hexpb _ ?_).trans ?_
                        · rw [abs_of_nonneg hA0]; linear_combination hA1 + (1/5) * hd1
                        · rw [sq]; linear_combination hAA + (1/25) * hd2
                      have hr : √(d/2) ^ 2 = d/2 := Real.sq_sqrt (div_pos hd0 two_pos).le
                      have hM1 : Real.exp (-√(d/2) * √(d/2)) * Real.exp (√(d/2)^2/2) ≤ Real.exp (-(d^2/100)) := by
                        rw [← Real.exp_add, Real.exp_le_exp, neg_mul, ← sq, hr]; linear_combination (1/100) * hdd + (24/100) * hd0.le
                      have hM2 : Real.exp (-(-√(d/2)) * (-√(d/2))) * Real.exp ((-√(d/2))^2/2) ≤ Real.exp (-(d^2/100)) := by
                        rw [← Real.exp_add, Real.exp_le_exp, neg_sq, neg_neg, mul_neg, ← sq, hr]; linear_combination (1/100) * hdd + (24/100) * hd0.le
                      have hm20 : (20:ℝ) ≤ m := le_trans hmd (mul_le_of_le_one_right (Nat.cast_nonneg m) hd1)
                      have hm0 : (0:ℝ) < m := lt_of_lt_of_le (by norm_num) hm20
                      set μ := Measure.pi (fun _ : Fin m => gaussianReal 0 1) with hμ
                      have hsq : ∀ s : ℝ, s < 1/2 → ∫ x, Real.exp (s * x^2) ∂(gaussianReal 0 1) = (√(1 - 2*s))⁻¹ := by
                        intro s hs
                        rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
                        have : (fun x => gaussianPDFReal 0 1 x • Real.exp (s * x^2)) = fun x => (√(2*Real.pi))⁻¹ * Real.exp (-(1/2 - s) * x^2) := by
                          funext x; rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← Real.exp_add]; congr 2 <;> push_cast <;> ring_nf
                        rw [this, integral_const_mul, integral_gaussian]
                        have h1 : (0:ℝ) < 1 - 2*s := by linear_combination 2 * hs
                        have h2 : Real.pi / (1/2 - s) = (2 * Real.pi) / (1 - 2*s) := by
                          rw [show (1:ℝ) - 2*s = 2*(1/2 - s) by ring, mul_div_mul_left _ _ two_ne_zero]
                        rw [h2, Real.sqrt_div (mul_pos two_pos Real.pi_pos).le, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne', one_mul]
                      have hsq_int : ∀ s : ℝ, s < 1/2 → Integrable (fun x => Real.exp (s * x^2)) (gaussianReal 0 1) := by
                        intro s hs; apply Integrable.of_integral_ne_zero; rw [hsq s hs]
                        have : (0:ℝ) < 1 - 2*s := by linear_combination 2 * hs
                        exact (inv_pos.mpr (Real.sqrt_pos.mpr this)).ne'
                      have hlin : ∀ s : ℝ, ∫ x, Real.exp (s * x) ∂(gaussianReal 0 1) = Real.exp (s^2/2) := by
                        intro s; have := mgf_gaussianReal (p := gaussianReal 0 1) (X := id) (μ := 0) (v := 1) (by simp) s
                        simpa [mgf] using this
                      have hlin_int : ∀ s : ℝ, Integrable (fun x => Real.exp (s * x)) (gaussianReal 0 1) :=
                        fun s => integrable_exp_mul_gaussianReal s
                      have hprod : ∀ f : ℝ → ℝ, Integrable (fun x => Real.exp (f x)) (gaussianReal 0 1) →
                          Integrable (fun y : Fin m → ℝ => Real.exp (∑ k, f (y k))) μ ∧
                          ∫ y, Real.exp (∑ k, f (y k)) ∂μ = (∫ x, Real.exp (f x) ∂(gaussianReal 0 1)) ^ m := by
                        intro f hf
                        have e : (fun y : Fin m → ℝ => Real.exp (∑ k, f (y k))) = fun y => ∏ k, Real.exp (f (y k)) := by
                          funext y; exact Real.exp_sum _ _
                        rw [e, hμ]
                        exact ⟨Integrable.fintype_prod (f := fun _ x => Real.exp (f x)) (fun _ => hf),
                          by rw [integral_fintype_prod_eq_pow (fun x => Real.exp (f x))]; simp⟩
                      -- Chernoff upper
                      have hup : ∀ (g : ℝ → ℝ) (t ε : ℝ), 0 ≤ t → Integrable (fun x => Real.exp (t * g x)) (gaussianReal 0 1) →
                          μ.real {y | ε ≤ ∑ k, g (y k)} ≤ Real.exp (-t * ε) * (∫ x, Real.exp (t * g x) ∂(gaussianReal 0 1)) ^ m := by
                        intro g t ε ht hi
                        have := hprod (fun x => t * g x) hi
                        have e : (fun y : Fin m → ℝ => Real.exp (t * ∑ k, g (y k))) = fun y => Real.exp (∑ k, t * g (y k)) := by
                          funext y; rw [Finset.mul_sum]
                        have hP : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
                        refine (measure_ge_le_exp_mul_mgf (X := fun y : Fin m → ℝ => ∑ k, g (y k)) ε ht ?_).trans_eq ?_
                        · rw [e]; exact this.1
                        · rw [mgf, e, this.2]
                      have hlow : ∀ (g : ℝ → ℝ) (t ε : ℝ), t ≤ 0 → Integrable (fun x => Real.exp (t * g x)) (gaussianReal 0 1) →
                          μ.real {y | ∑ k, g (y k) ≤ ε} ≤ Real.exp (-t * ε) * (∫ x, Real.exp (t * g x) ∂(gaussianReal 0 1)) ^ m := by
                        intro g t ε ht hi
                        have := hprod (fun x => t * g x) hi
                        have e : (fun y : Fin m → ℝ => Real.exp (t * ∑ k, g (y k))) = fun y => Real.exp (∑ k, t * g (y k)) := by
                          funext y; rw [Finset.mul_sum]
                        have hP : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
                        refine (measure_le_le_exp_mul_mgf (X := fun y : Fin m → ℝ => ∑ k, g (y k)) ε ht ?_).trans_eq ?_
                        · rw [e]; exact this.1
                        · rw [mgf, e, this.2]
                      have hvar : ∀ y : Fin m → ℝ, ∑ k, (y k - (m : ℝ)⁻¹ * ∑ j, y j) ^ 2 = ∑ k, (y k)^2 - (m:ℝ)⁻¹ * (∑ j, y j)^2 := by
                        intro y
                        have : ∀ c : ℝ, ∑ k, (y k - c) ^ 2 = ∑ k, (y k)^2 - 2 * c * ∑ k, y k + m * c^2 := by
                          intro c
                          simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
                          ring
                        rw [this]; linear_combination ((m:ℝ)⁻¹ * (∑ j, y j)^2) * mul_inv_cancel₀ hm0.ne'
                      have hlift : ∀ a X c : ℝ, 0 ≤ X → Real.exp a * X ≤ Real.exp c → ∀ b : ℝ, b = (m:ℝ) * a →
                          Real.exp b * X ^ m ≤ Real.exp ((m:ℝ) * c) := by
                        intro a X c hX h b hb
                        rw [hb, Real.exp_nat_mul, Real.exp_nat_mul, ← mul_pow]
                        exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hX) h m
                      have hE : Real.exp ((m:ℝ) * (-(d^2/100))) = Real.exp (-((m : ℝ) * d ^ 2 / 100)) := by congr 1; ring
                      have hr0 : 0 ≤ √(d/2) := Real.sqrt_nonneg _
                      have hd16 : (0:ℝ) ≤ d/16 := by linear_combination (1/16) * hd0.le
                      have B1 : μ.real {y | (m:ℝ)*(1+d/2) ≤ ∑ k, (y k)^2} ≤ Real.exp (-((m : ℝ) * d ^ 2 / 100)) := by
                        have hs : d/16 < 1/2 := by linear_combination (1/16) * hd1
                        have h : μ.real {y | (m:ℝ)*(1+d/2) ≤ ∑ k, (y k)^2} ≤ Real.exp (-(d/16) * ((m:ℝ)*(1+d/2))) *
                            (∫ x, Real.exp (d/16 * x^2) ∂(gaussianReal 0 1)) ^ m :=
                          hup (fun x => x^2) (d/16) ((m:ℝ)*(1+d/2)) hd16 (hsq_int _ hs)
                        rw [hsq _ hs] at h
                        rw [← hE]; exact h.trans (hlift _ _ _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hU _ (by ring))
                      have B2 : μ.real {y | ∑ k, (y k)^2 ≤ (m:ℝ)*(1-d/2)} ≤ Real.exp (-((m : ℝ) * d ^ 2 / 100)) := by
                        have hs : -(d/10) < 1/2 := by linear_combination (1/10) * hd0
                        have h : μ.real {y | ∑ k, (y k)^2 ≤ (m:ℝ)*(1-d/2)} ≤ Real.exp (-(-(d/10)) * ((m:ℝ)*(1-d/2))) *
                            (∫ x, Real.exp (-(d/10) * x^2) ∂(gaussianReal 0 1)) ^ m :=
                          hlow (fun x => x^2) (-(d/10)) ((m:ℝ)*(1-d/2)) (by linear_combination (1/10) * hd0.le) (hsq_int _ hs)
                        rw [hsq _ hs] at h
                        rw [← hE]; exact h.trans (hlift _ _ _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hL _ (by ring))
                      have B3 : μ.real {y | (m:ℝ) * √(d/2) ≤ ∑ k, y k} ≤ Real.exp (-((m : ℝ) * d ^ 2 / 100)) := by
                        have h : μ.real {y | (m:ℝ) * √(d/2) ≤ ∑ k, y k} ≤ Real.exp (-√(d/2) * ((m:ℝ) * √(d/2))) *
                            (∫ x, Real.exp (√(d/2) * x) ∂(gaussianReal 0 1)) ^ m :=
                          hup (fun x => x) (√(d/2)) ((m:ℝ) * √(d/2)) hr0 (hlin_int _)
                        rw [hlin] at h
                        rw [← hE]; exact h.trans (hlift _ _ _ (Real.exp_pos _).le hM1 _ (by ring))
                      have B4 : μ.real {y | ∑ k, y k ≤ -((m:ℝ) * √(d/2))} ≤ Real.exp (-((m : ℝ) * d ^ 2 / 100)) := by
                        have h : μ.real {y | ∑ k, y k ≤ -((m:ℝ) * √(d/2))} ≤ Real.exp (-(-√(d/2)) * (-((m:ℝ) * √(d/2)))) *
                            (∫ x, Real.exp (-√(d/2) * x) ∂(gaussianReal 0 1)) ^ m :=
                          hlow (fun x => x) (-√(d/2)) (-((m:ℝ) * √(d/2))) (neg_nonpos.mpr hr0) (hlin_int _)
                        rw [hlin] at h
                        rw [← hE]; exact h.trans (hlift _ _ _ (Real.exp_pos _).le hM2 _ (by ring))
                      have arith : ∀ S1 S2 : ℝ, S2 < (m:ℝ)*(1+d/2) → (m:ℝ)*(1-d/2) < S2 → S1 < (m:ℝ) * √(d/2) →
                          -((m:ℝ) * √(d/2)) < S1 → |((m:ℝ)-1)⁻¹ * (S2 - (m:ℝ)⁻¹ * S1^2) - 1| ≤ d := by
                        intro S1 S2 h1 h2 h3 h4
                        have hS1sq : S1^2 < (m:ℝ)^2 * (d/2) := by rw [← hr, ← mul_pow]; exact sq_lt_sq' h4 h3
                        have hQ0 : 0 ≤ (m:ℝ)⁻¹ * S1^2 := mul_nonneg (inv_nonneg.mpr hm0.le) (sq_nonneg _)
                        have hQ1 : (m:ℝ)⁻¹ * S1^2 < (m:ℝ) * d / 2 := by
                          rw [inv_mul_lt_iff₀ hm0]; linear_combination hS1sq
                        have hm1 : (0:ℝ) < (m:ℝ) - 1 := by linear_combination hm20
                        have hV : ((m:ℝ)-1)⁻¹ * (S2 - (m:ℝ)⁻¹ * S1^2) - 1 =
                            ((m:ℝ)-1)⁻¹ * (S2 - (m:ℝ)⁻¹ * S1^2 - ((m:ℝ)-1)) := by
                          rw [mul_sub ((m:ℝ)-1)⁻¹ (S2 - (m:ℝ)⁻¹ * S1^2) ((m:ℝ)-1), inv_mul_cancel₀ hm1.ne']
                        rw [hV, abs_mul, abs_inv, abs_of_pos hm1, inv_mul_le_iff₀ hm1, abs_le]
                        constructor
                        · linear_combination h2 + hQ1 + hd1
                        · linear_combination h1 + hQ0 + (1/2) * hmd + hd1
                      have hsub : {y : Fin m → ℝ | d < |((m : ℝ) - 1)⁻¹ * ∑ k, (y k - (m : ℝ)⁻¹ * ∑ j, y j) ^ 2 - 1|} ⊆
                          {y | (m:ℝ)*(1+d/2) ≤ ∑ k, (y k)^2} ∪ {y | ∑ k, (y k)^2 ≤ (m:ℝ)*(1-d/2)} ∪
                          {y | (m:ℝ) * √(d/2) ≤ ∑ k, y k} ∪ {y | ∑ k, y k ≤ -((m:ℝ) * √(d/2))} := by
                        intro y hy
                        by_contra hcon
                        simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hcon
                        have := arith (∑ j, y j) (∑ k, (y k)^2) hcon.1.1.1 hcon.1.1.2 hcon.1.2 hcon.2
                        rw [← hvar y] at this
                        exact absurd hy (not_lt.mpr this)
                      have hfin : ∀ s, μ s ≠ ⊤ := fun s => measure_ne_top μ s
                      calc μ {y | d < |((m : ℝ) - 1)⁻¹ * ∑ k, (y k - (m : ℝ)⁻¹ * ∑ j, y j) ^ 2 - 1|}
                          ≤ μ ({y | (m:ℝ)*(1+d/2) ≤ ∑ k, (y k)^2} ∪ {y | ∑ k, (y k)^2 ≤ (m:ℝ)*(1-d/2)} ∪
                          {y | (m:ℝ) * √(d/2) ≤ ∑ k, y k} ∪ {y | ∑ k, y k ≤ -((m:ℝ) * √(d/2))}) := measure_mono hsub
                        _ ≤ μ {y | (m:ℝ)*(1+d/2) ≤ ∑ k, (y k)^2} + μ {y | ∑ k, (y k)^2 ≤ (m:ℝ)*(1-d/2)} +
                          μ {y | (m:ℝ) * √(d/2) ≤ ∑ k, y k} + μ {y | ∑ k, y k ≤ -((m:ℝ) * √(d/2))} := by
                            refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
                            refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
                            exact measure_union_le _ _
                        _ ≤ ENNReal.ofReal (Real.exp (-((m : ℝ) * d ^ 2 / 100))) + ENNReal.ofReal (Real.exp (-((m : ℝ) * d ^ 2 / 100))) +
                            ENNReal.ofReal (Real.exp (-((m : ℝ) * d ^ 2 / 100))) + ENNReal.ofReal (Real.exp (-((m : ℝ) * d ^ 2 / 100))) := by
                            rw [← ofReal_measureReal (hfin _), ← ofReal_measureReal (hfin _),
                              ← ofReal_measureReal (hfin _), ← ofReal_measureReal (hfin _)]
                            exact add_le_add (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal B1) (ENNReal.ofReal_le_ofReal B2))
                              (ENNReal.ofReal_le_ofReal B3)) (ENNReal.ofReal_le_ofReal B4)
                        _ = ENNReal.ofReal (4 * Real.exp (-((m : ℝ) * d ^ 2 / 100))) := by
                            have hE0 : 0 ≤ Real.exp (-((m : ℝ) * d ^ 2 / 100)) := (Real.exp_pos _).le
                            rw [← ENNReal.ofReal_add hE0 hE0, ← ENNReal.ofReal_add (add_nonneg hE0 hE0) hE0,
                              ← ENNReal.ofReal_add (add_nonneg (add_nonneg hE0 hE0) hE0) hE0]
                            congr 1; ring
                        _ ≤ ENNReal.ofReal (6 * Real.exp (-((m : ℝ) * d ^ 2 / 100))) :=
                            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le)
                    have lemT : ∀ (n m : ℕ) (R : Matrix (Fin n) (Fin n) ℝ) (z : Fin m → EuclideanSpace ℝ (Fin n)),
                        sampleCov (fun k => Matrix.toEuclideanCLM (𝕜 := ℝ) R (z k)) = R * sampleCov z * Rᵀ := by
                      intro n m R z
                      have hc : ∀ k, (fun a => (Matrix.toEuclideanCLM (𝕜 := ℝ) R (z k)) a -
                          (m : ℝ)⁻¹ * ∑ j, (Matrix.toEuclideanCLM (𝕜 := ℝ) R (z j)) a) =
                          R *ᵥ (fun a => z k a - (m : ℝ)⁻¹ * ∑ j, z j a) := by
                        intro k
                        have hR : ∀ (x : EuclideanSpace ℝ (Fin n)) a,
                            (Matrix.toEuclideanCLM (𝕜 := ℝ) R x) a = ∑ b, R a b * x b := fun x a => rfl
                        ext a
                        simp only [hR, mulVec, dotProduct, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
                        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
                          (f := fun j b => (m:ℝ)⁻¹ * (R a b * (z j) b))]
                        congr 1
                        refine Finset.sum_congr rfl fun j _ => ?_
                        refine Finset.sum_congr rfl fun b _ => ?_
                        ring
                      have hv : ∀ u : Fin n → ℝ, vecMulVec (R *ᵥ u) (R *ᵥ u) = R * vecMulVec u u * Rᵀ := by
                        intro u
                        rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
                      unfold sampleCov
                      simp only []
                      simp_rw [hc, hv, ← Finset.sum_mul, ← Finset.mul_sum, Matrix.mul_smul, Matrix.smul_mul]
                    have lemSym : ∀ (n m : ℕ) (z : Fin m → EuclideanSpace ℝ (Fin n)),
                        (sampleCov z)ᵀ = sampleCov z := by
                      intro n m z
                      unfold sampleCov
                      simp only [transpose_smul, transpose_sum, transpose_vecMulVec]
                    have lemP : ∀ (n m : ℕ) (w : EuclideanSpace ℝ (Fin n)), ‖w‖ = 1 → ∀ d : ℝ, 0 < d → d ≤ 1 →
                        20 ≤ (m : ℝ) * d →
                        (Measure.pi (fun _ : Fin m => stdGaussian (EuclideanSpace ℝ (Fin n))))
                          {z | d < |∑ a, ∑ b, w a * sampleCov z a b * w b - 1|} ≤
                          ENNReal.ofReal (6 * Real.exp (-((m : ℝ) * d ^ 2 / 100))) := by
                      intro n m w hw d hd0 hd1 hmd
                      have hS : MeasurableSet {y : Fin m → ℝ |
                          d < |((m : ℝ) - 1)⁻¹ * ∑ k, (y k - (m : ℝ)⁻¹ * ∑ j, y j) ^ 2 - 1|} := by
                        clear lemD lemN lemQ lemP1 lemP1' lemP2 lemT lemSym
                        apply measurableSet_lt measurable_const
                        fun_prop
                      have hset : {z : Fin m → EuclideanSpace ℝ (Fin n) |
                          d < |∑ a, ∑ b, w a * sampleCov z a b * w b - 1|} =
                          {z | (fun k => ∑ a, w a * z k a) ∈ {y : Fin m → ℝ |
                            d < |((m : ℝ) - 1)⁻¹ * ∑ k, (y k - (m : ℝ)⁻¹ * ∑ j, y j) ^ 2 - 1|}} := by
                        ext z
                        simp only [Set.mem_setOf_eq, lemP1']
                      rw [hset, lemP1 n m w hw _ hS]
                      exact lemP2 m d hd0 hd1 hmd
                    -- main construction
                    let dd : ℕ → ℝ := fun n => 40 / Real.sqrt (Real.log n)
                    have hdd : Tendsto dd atTop (𝓝 0) := by
                      have h1 : Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) atTop atTop :=
                        (Real.tendsto_sqrt_atTop).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
                      exact tendsto_const_nhds.div_atTop h1
                    refine ⟨1, one_pos, fun n => 1 - (1 - 2 * dd n) / (1 + 2 * dd n), ?_,
                      ⌈Real.exp 25600⌉₊ + 1, ?_⟩
                    · have : Tendsto (fun n => 1 - (1 - 2 * dd n) / (1 + 2 * dd n)) atTop
                          (𝓝 (1 - (1 - 2 * 0) / (1 + 2 * 0))) := by
                        apply Tendsto.sub tendsto_const_nhds
                        apply Tendsto.div
                        · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul hdd)
                        · exact tendsto_const_nhds.add (tendsto_const_nhds.mul hdd)
                        · norm_num
                      simpa using this
                    intro n hn Sig γ hγ hSig _ _ _ _
                    set m := sampleSize n with hmdef
                    have hlog : 25600 ≤ Real.log n := by
                      have h1 : Real.exp 25600 ≤ n := by
                        have : ⌈Real.exp 25600⌉₊ ≤ n := by omega
                        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
                      calc (25600 : ℝ) = Real.log (Real.exp 25600) := (Real.log_exp _).symm
                        _ ≤ Real.log n := Real.log_le_log (Real.exp_pos _) h1
                    have hn1 : 1 ≤ n := by omega
                    have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn1
                    set d := dd n with hddef
                    have hsq : 160 ≤ Real.sqrt (Real.log n) := by
                      rw [show (160:ℝ) = Real.sqrt (160 ^ 2) by rw [Real.sqrt_sq]; norm_num]
                      exact Real.sqrt_le_sqrt (by norm_num; linarith only [hlog])
                    have hd0 : 0 < d := div_pos (by norm_num) (by linarith only [hsq])
                    have hd1 : d ≤ 1 / 4 := by
                      rw [hddef, div_le_iff₀ (by linarith only [hsq])]; linarith only [hsq]
                    have hm : (n:ℝ) * Real.log n ≤ m := Nat.le_ceil _
                    have hdsq : d ^ 2 = 1600 / Real.log n := by
                      rw [hddef, div_pow, Real.sq_sqrt (by linarith only [hlog])]; norm_num
                    have hmd2 : 1600 * (n:ℝ) ≤ m * d ^ 2 := by
                      rw [hdsq]
                      calc 1600 * (n:ℝ) = n * Real.log n * (1600 / Real.log n) := by
                            field_simp
                        _ ≤ m * (1600 / Real.log n) :=
                            mul_le_mul_of_nonneg_right hm (div_nonneg (by norm_num) (by linarith only [hlog]))
                    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
                    have hmd : 20 ≤ (m:ℝ) * d := by
                      have : (m:ℝ) * d ^ 2 ≤ m * d * (1/4) := by
                        rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hd1 (mul_nonneg hm0 hd0.le)
                      linarith only [hmd2, this, hnR]
                    obtain ⟨NN, hcard, hunit, hcover⟩ := lemN n
                    have hmd2' : 16 * (n:ℝ) ≤ m * d ^ 2 / 100 := by linarith only [hmd2]
                    let E := EuclideanSpace ℝ (Fin n)
                    let P : Measure (Fin n → Fin m → E) := Measure.pi fun _ => Measure.pi fun _ => stdGaussian E
                    open scoped MatrixOrder in
                    obtain ⟨R, hRdef⟩ : ∃ R : Matrix (Fin n) (Fin n) ℝ, R = CFC.sqrt Sig := ⟨_, rfl⟩
                    let T := Matrix.toEuclideanCLM (𝕜 := ℝ) R
                    let F : (Fin n → Fin m → E) → (Fin n → Fin m → E) := fun z i k => T (z i k)
                    have hFm : Measurable F := by
                      apply measurable_pi_lambda; intro i; apply measurable_pi_lambda; intro k
                      exact T.continuous.measurable.comp ((measurable_pi_apply k).comp (measurable_pi_apply i))
                    haveI : IsProbabilityMeasure ((stdGaussian E).map T) :=
                      Measure.isProbabilityMeasure_map T.continuous.aemeasurable
                    have hTm : Measurable (fun (y : Fin m → E) k => T (y k)) := by
                      apply measurable_pi_lambda; intro k
                      exact T.continuous.measurable.comp (measurable_pi_apply k)
                    haveI : IsProbabilityMeasure ((Measure.pi fun _ : Fin m => stdGaussian E).map
                        (fun (y : Fin m → E) k => T (y k))) := Measure.isProbabilityMeasure_map hTm.aemeasurable
                    have hlaw : dataLaw n m Sig = P.map F := by
                      have h1 : (Measure.pi fun _ : Fin m => stdGaussian E).map (fun y k => T (y k)) =
                          Measure.pi fun _ => (stdGaussian E).map T :=
                        Measure.pi_map_pi (fun _ => T.continuous.aemeasurable)
                      have h2 : P.map F = Measure.pi fun i =>
                          (Measure.pi fun _ : Fin m => stdGaussian E).map (fun y k => T (y k)) :=
                        Measure.pi_map_pi (fun _ => hTm.aemeasurable)
                      rw [h2]
                      simp only [h1]
                      unfold dataLaw multivariateGaussian
                      simp only [zero_add]
                      rw [← hRdef]
                    haveI : IsProbabilityMeasure (P.map F) := Measure.isProbabilityMeasure_map hFm.aemeasurable
                    let B : E → Set (Fin m → E) := fun w => {z | d < |∑ a, ∑ b, w a * sampleCov z a b * w b - 1|}
                    let Bad : Set (Fin n → Fin m → E) := ⋃ i, ⋃ w ∈ NN, {z | z i ∈ B w}
                    have hmarg : ∀ (i : Fin n) (S : Set (Fin m → E)), P {z | z i ∈ S} ≤
                        (Measure.pi fun _ : Fin m => stdGaussian E) S := by
                      intro i S
                      calc P {z | z i ∈ S} ≤ P ((fun z => z i) ⁻¹'
                            toMeasurable (Measure.pi fun _ : Fin m => stdGaussian E) S) :=
                            measure_mono (fun z hz => subset_toMeasurable _ _ hz)
                        _ = (Measure.pi fun _ : Fin m => stdGaussian E)
                            (toMeasurable (Measure.pi fun _ : Fin m => stdGaussian E) S) :=
                            (measurePreserving_eval _ i).measure_preimage
                              (measurableSet_toMeasurable _ _).nullMeasurableSet
                        _ = _ := measure_toMeasurable S
                    have hreal : (n:ℝ) * NN.card * (6 * Real.exp (-((m:ℝ) * d ^ 2 / 100))) ≤
                        Real.exp (-(1 * (n:ℝ))) := by
                      clear lemD lemN lemQ lemP1 lemP1' lemP2 lemT lemSym lemP hmarg hlaw
                      have e1 : (n:ℝ) ≤ Real.exp n := by linarith only [Real.add_one_le_exp (n:ℝ)]
                      have h3 : (3:ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2:ℝ)]
                      have h9 : (9:ℝ) ≤ Real.exp 4 := by
                        rw [show (4:ℝ) = 2 + 2 by norm_num, Real.exp_add]
                        calc (9:ℝ) = 3 * 3 := by norm_num
                          _ ≤ _ := mul_le_mul h3 h3 (by norm_num) (by linarith only [h3])
                      have e9 : ((NN.card : ℕ) : ℝ) ≤ Real.exp (n * 4) := by
                        rw [Real.exp_nat_mul]
                        calc ((NN.card : ℕ) : ℝ) ≤ ((9 ^ n : ℕ) : ℝ) := Nat.cast_le.2 hcard
                          _ = (9:ℝ) ^ n := Nat.cast_pow 9 n
                          _ ≤ Real.exp 4 ^ n := pow_le_pow_left₀ (by norm_num) h9 n
                      have e6 : (6:ℝ) ≤ Real.exp 4 := by linarith only [h9]
                      have hexp : Real.exp (-((m:ℝ) * d ^ 2 / 100)) ≤ Real.exp (-(16 * n)) :=
                        Real.exp_le_exp.2 (neg_le_neg hmd2')
                      calc (n:ℝ) * NN.card * (6 * Real.exp (-((m:ℝ) * d ^ 2 / 100)))
                          ≤ Real.exp n * Real.exp (n * 4) * (Real.exp 4 * Real.exp (-(16 * n))) :=
                            mul_le_mul (mul_le_mul e1 e9 (Nat.cast_nonneg _) (Real.exp_pos _).le)
                              (mul_le_mul e6 hexp (Real.exp_pos _).le (Real.exp_pos _).le)
                              (mul_nonneg (by norm_num) (Real.exp_pos _).le)
                              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
                        _ = Real.exp (n + n * 4 + (4 + -(16 * n))) := by
                            rw [Real.exp_add, Real.exp_add, Real.exp_add]
                        _ ≤ Real.exp (-(1 * (n:ℝ))) := Real.exp_le_exp.2 (by linarith only [hnR])
                    have hbad : P Bad ≤ ENNReal.ofReal (Real.exp (-(1 * (n:ℝ)))) := by
                      calc P Bad ≤ ∑ i, P (⋃ w ∈ NN, {z | z i ∈ B w}) := measure_iUnion_fintype_le _ _
                        _ ≤ ∑ i : Fin n, ∑ w ∈ NN, P {z | z i ∈ B w} :=
                            Finset.sum_le_sum fun i _ => measure_biUnion_finset_le _ _
                        _ ≤ ∑ i : Fin n, ∑ w ∈ NN, ENNReal.ofReal (6 * Real.exp (-((m:ℝ) * d ^ 2 / 100))) := by
                            exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun w hw =>
                              (hmarg i _).trans (lemP n m w (hunit w hw) d hd0 (by linarith only [hd1]) hmd)
                        _ = ENNReal.ofReal ((n:ℝ) * NN.card * (6 * Real.exp (-((m:ℝ) * d ^ 2 / 100)))) := by
                            symm
                            rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
                              ENNReal.ofReal_mul (Nat.cast_nonneg _),
                              ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
                            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                            rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
                        _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
                    have hRsa : IsSelfAdjoint R := by
                      open scoped MatrixOrder in (rw [hRdef]; exact (CFC.sqrt_nonneg Sig).isSelfAdjoint)
                    have hRs : Rᵀ = R := by
                      have := hRsa.star_eq
                      rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
                    have hRR : R * R = Sig := by
                      open scoped MatrixOrder in (rw [hRdef]; exact CFC.sqrt_mul_sqrt_self Sig hSig.posSemidef.nonneg)
                    have qdot : ∀ (u : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ),
                        u ⬝ᵥ (S *ᵥ u) = ∑ a, ∑ b, u a * S a b * u b := by
                      intro u S
                      simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
                    have hq1 : ∀ (u : E) (S : Matrix (Fin n) (Fin n) ℝ),
                        ∑ a, ∑ b, u a * (S - 1) a b * u b = ∑ a, ∑ b, u a * S a b * u b - ‖u‖ ^ 2 := by
                      intro u S
                      rw [EuclideanSpace.norm_sq_eq]
                      simp only [Matrix.sub_apply, one_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite,
                        mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
                        Real.norm_eq_abs, sq, abs_mul_abs_self]
                    have hsub : Badᶜ ⊆ F ⁻¹' {x | (∀ i, (sampleCov (x i)).PosDef) ∧
                        (1 - (1 - (1 - 2 * dd n) / (1 + 2 * dd n))) * etaStarAll γ hγ (fun _ => Sig) ≤
                          etaStarAll γ hγ (fun i => sampleCov (x i))} := by
                      intro z hz
                      have hz' : ∀ i, ∀ w ∈ NN, |∑ a, ∑ b, w a * sampleCov (z i) a b * w b - 1| ≤ d := by
                        intro i w hw
                        by_contra hc
                        exact hz (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion₂.2 ⟨w, hw, not_le.1 hc⟩⟩)
                      have hq : ∀ i (v : Fin n → ℝ),
                          (1 - 2 * d) * (v ⬝ᵥ (Sig *ᵥ v)) ≤ v ⬝ᵥ (sampleCov (F z i) *ᵥ v) ∧
                          v ⬝ᵥ (sampleCov (F z i) *ᵥ v) ≤ (1 + 2 * d) * (v ⬝ᵥ (Sig *ᵥ v)) := by
                        intro i v
                        have hA : (sampleCov (z i) - 1)ᵀ = sampleCov (z i) - 1 := by
                          rw [transpose_sub, transpose_one, lemSym]
                        have hQ := lemQ n _ hA NN hcover hunit d hd0.le (fun w hw => by
                          rw [hq1, (hunit w hw), one_pow]; exact hz' i w hw) (WithLp.toLp 2 (R *ᵥ v))
                        rw [hq1] at hQ
                        have e1 : v ⬝ᵥ (sampleCov (F z i) *ᵥ v) =
                            ∑ a, ∑ b, (WithLp.toLp 2 (R *ᵥ v) : E) a * sampleCov (z i) a b *
                              (WithLp.toLp 2 (R *ᵥ v) : E) b := by
                          show v ⬝ᵥ (sampleCov (fun k => T (z i k)) *ᵥ v) = _
                          rw [lemT, hRs, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
                            ← mulVec_transpose, hRs, qdot]
                        have e2 : v ⬝ᵥ (Sig *ᵥ v) = ‖(WithLp.toLp 2 (R *ᵥ v) : E)‖ ^ 2 := by
                          rw [← hRR, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hRs,
                            EuclideanSpace.norm_sq_eq]
                          simp only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self]
                        rw [e1, e2]
                        rw [abs_le] at hQ
                        constructor <;> linarith only [hQ.1, hQ.2]
                      have hherm : ∀ i, (sampleCov (F z i)).IsHermitian := by
                        intro i
                        show (sampleCov (F z i))ᴴ = _
                        rw [conjTranspose_eq_transpose_of_trivial, lemSym]
                      obtain ⟨hpd, hη⟩ := lemD n hn1 Sig γ hγ (fun i => sampleCov (F z i)) (2 * d)
                        (by linarith only [hd0]) (by linarith only [hd1]) hSig hherm hq
                      refine ⟨hpd, ?_⟩
                      have e : 1 - (1 - (1 - 2 * dd n) / (1 + 2 * dd n)) = (1 - 2 * d) / (1 + 2 * d) := by
                        rw [hddef]; ring
                      rw [e]
                      exact hη
                    rw [hlaw]
                    have hle := Measure.le_map_apply hFm.aemeasurable (μ := P) {x | (∀ i, (sampleCov (x i)).PosDef) ∧
                        (1 - (1 - (1 - 2 * dd n) / (1 + 2 * dd n))) * etaStarAll γ hγ (fun _ => Sig) ≤
                          etaStarAll γ hγ (fun i => sampleCov (x i))}
                    have h1 : (1 : ENNReal) ≤ P Bad + (P.map F) {x | (∀ i, (sampleCov (x i)).PosDef) ∧
                        (1 - (1 - (1 - 2 * dd n) / (1 + 2 * dd n))) * etaStarAll γ hγ (fun _ => Sig) ≤
                          etaStarAll γ hγ (fun i => sampleCov (x i))} := by
                      calc (1 : ENNReal) = P Set.univ := measure_univ.symm
                        _ = P (Bad ∪ Badᶜ) := by rw [Set.union_compl_self]
                        _ ≤ P Bad + P Badᶜ := measure_union_le _ _
                        _ ≤ _ := add_le_add le_rfl ((measure_mono hsub).trans hle)
                    have hfin := measure_ne_top (P.map F) {x | (∀ i, (sampleCov (x i)).PosDef) ∧
                        (1 - (1 - (1 - 2 * dd n) / (1 + 2 * dd n))) * etaStarAll γ hγ (fun _ => Sig) ≤
                          etaStarAll γ hγ (fun i => sampleCov (x i))}
                    have hbfin : P Bad ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbad
                    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hbfin, hfin⟩) h1
                    rw [ENNReal.toReal_add hbfin hfin, ENNReal.toReal_one] at h2
                    have h3 : (P Bad).toReal ≤ Real.exp (-(1 * (n:ℝ))) :=
                      ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hbad
                    linarith only [h2, h3]
