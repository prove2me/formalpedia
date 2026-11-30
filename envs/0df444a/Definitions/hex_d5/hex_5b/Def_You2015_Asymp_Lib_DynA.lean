-- Prove2me | Definitions.hex_d5.hex_5b.Def_You2015_Asymp_Lib_DynA
-- name    : You2015_Asymp_Lib_DynA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:16:23.26783+00:00
-- url     : https://prove2.me/theorems/d55b105c-0226-40bc-ae45-6677c64246ac
-- title:
--   Support library for You et al. (2015): discrete Dynkin telescoping objects
-- statement:
--   Discrete objects for a stopped Dynkin (generalized Itô) inequality on the dyadic grid $t_k=kT/2^L$ for a hybrid SDE solution $x$ with Markov switching $r$. These are the weights $\chi_k=\mathbf 1\{t_k<\sigma\}$, the stopped state and the stopped martingale part, and the covariation integrals. They also include the six per-step terms of the telescoping sum
--   $$\sum_k\chi_k\big(U(x(t_{k+1}\wedge\sigma),r(t_{k+1}),t_{k+1})-U(x(t_k\wedge\sigma),r(t_k),t_k)\big).$$
--
--   Proved facts: the exact split of the telescoping sum into three mean-zero terms, a main Riemann-sum term, jump errors and Taylor errors; the second-order Taylor remainder bound; and $x(0)=x_0$, $r(0)=r_0$ almost surely. Used in the proof of Theorem 3.2 of the paper.
-- source:
--   S. You, Stabilization of Hybrid Systems by Feedback Control Based on Discrete-Time State Observations, PhD thesis, Univ. of Strathclyde, 2015, Ch. 4 (You, Liu, Lu, Mao, Qiu, SIAM J. Control Optim. 53(2) 2015), Section 3 (Theorems 3.1-3.2, Lemma 3.4, (3.15))

import Definitions.hex_fd.hex_ea.Def_You2015_Asymp_Lib_Mart
import Definitions.hex_3b.hex_6a.Def_You2015_Asymp_Lib_Jumps
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace You2015.Asymp.Lib
open You2015.Shared
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
theorem dyn_taylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} {V'' : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hV : ∀ y, HasFDerivAt V (V' y) y) (hV' : ∀ y, HasFDerivAt V' (V'' y) y)
    (a h : E) {ε : ℝ} (hε : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖V'' (a + θ • h) - V'' a‖ ≤ ε) :
    |V (a + h) - V a - V' a h - (1 / 2) * V'' a h h| ≤ ε * ‖h‖ ^ 2 := by
  have hε0 : 0 ≤ ε := by
    have := hε 0 ⟨le_rfl, zero_le_one⟩
    exact le_trans (by positivity) this
  set ψ : ℝ → ℝ := fun θ => V' (a + θ • h) h - θ * V'' a h h with hψ
  have hline : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => a + θ • h) h θ := by
    intro θ
    simpa using ((hasDerivAt_id θ).smul_const h).const_add a
  have hψd : ∀ θ : ℝ, HasDerivAt ψ (V'' (a + θ • h) h h - V'' a h h) θ := by
    intro θ
    have h1 : HasDerivAt (fun θ : ℝ => V' (a + θ • h)) (V'' (a + θ • h) h) θ :=
      (hV' _).comp_hasDerivAt θ (hline θ)
    have h2 : HasDerivAt (fun θ : ℝ => V' (a + θ • h) h) (V'' (a + θ • h) h h) θ := by
      have := h1.clm_apply (hasDerivAt_const θ h)
      simpa using this
    have h3 : HasDerivAt (fun θ : ℝ => θ * V'' a h h) (V'' a h h) θ := by
      simpa using (hasDerivAt_id θ).mul_const (V'' a h h)
    exact h2.sub h3
  have hψb : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖ψ θ - ψ 0‖ ≤ ε * ‖h‖ ^ 2 * (θ - 0) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment' (f := ψ)
      (fun θ _ => (hψd θ).hasDerivWithinAt) (fun θ hθ => ?_)
    have hθ' : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1, hθ.2.le⟩
    calc ‖V'' (a + θ • h) h h - V'' a h h‖ = ‖(V'' (a + θ • h) - V'' a) h h‖ := by simp
      _ ≤ ‖(V'' (a + θ • h) - V'' a) h‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖V'' (a + θ • h) - V'' a‖ * ‖h‖ * ‖h‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * ‖h‖ * ‖h‖ := by gcongr; exact hε θ hθ'
      _ = ε * ‖h‖ ^ 2 := by ring
  set φ : ℝ → ℝ := fun θ => V (a + θ • h) - θ * V' a h - θ ^ 2 / 2 * V'' a h h with hφ
  have hφd : ∀ θ : ℝ, HasDerivAt φ (ψ θ - ψ 0) θ := by
    intro θ
    have h1 : HasDerivAt (fun θ : ℝ => V (a + θ • h)) (V' (a + θ • h) h) θ :=
      (hV _).comp_hasDerivAt θ (hline θ)
    have h2 : HasDerivAt (fun θ : ℝ => θ * V' a h) (V' a h) θ := by
      simpa using (hasDerivAt_id θ).mul_const (V' a h)
    have h3 : HasDerivAt (fun θ : ℝ => θ ^ 2 / 2 * V'' a h h) (θ * V'' a h h) θ := by
      have := ((hasDerivAt_pow 2 θ).div_const 2).mul_const (V'' a h h)
      exact this.congr_deriv (by norm_num)
    exact ((h1.sub h2).sub h3).congr_deriv (by simp only [hψ]; simp; ring)
  have hφb := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ) (a := 0) (b := 1)
    (C := ε * ‖h‖ ^ 2) (fun θ _ => (hφd θ).hasDerivWithinAt)
    (fun θ hθ => (hψb θ ⟨hθ.1, hθ.2.le⟩).trans (by
      have : θ - 0 ≤ 1 := by linarith [hθ.2]
      have : 0 ≤ ε * ‖h‖ ^ 2 := by positivity
      nlinarith)) 1 ⟨zero_le_one, le_rfl⟩
  have e1 : φ 1 - φ 0 = V (a + h) - V a - V' a h - (1 / 2) * V'' a h h := by
    simp [hφ]; ring
  rw [e1, Real.norm_eq_abs] at hφb
  simpa using hφb
theorem dyn_init {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : HybridSetup P m N Γ r₀}
    {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
    {τ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {J : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsSol S f u g τ x₀ x J) : ∀ᵐ ω ∂P, x 0 ω = x₀ ∧ S.r 0 ω = r₀ := by
  have hJ0 : ∀ k, J k 0 =ᵐ[P] 0 := fun k => ito_zero_ae S.brownian (hx.ito k)
  filter_upwards [hx.eq 0, ae_all_iff.2 hJ0, S.init] with ω h1 h2 h3
  refine ⟨?_, h3⟩
  have hvol : (volume.restrict (Set.Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ))) = 0 := by
    rw [Measure.restrict_eq_zero]; simp
  rw [h1.2, hvol]
  simp [h2]
section Defs
variable {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N} {P : Measure Ω}
noncomputable def dynDt (T : ℝ≥0) (L : ℕ) : ℝ := ((T / 2 ^ L : ℝ≥0) : ℝ)
noncomputable def dynChi (σ : Ω → ℝ≥0) (T : ℝ≥0) (L k : ℕ) (ω : Ω) : ℝ :=
  if grid T L k < σ ω then 1 else 0
noncomputable def dynX (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (σ : Ω → ℝ≥0) (T : ℝ≥0)
    (L k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  x (min (grid T L k) (σ ω)) ω
noncomputable def dynM (S : HybridSetup P m N Γ r₀)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (τ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (σ : Ω → ℝ≥0) (T : ℝ≥0) (L k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  martC S f u τ x₀ x (min (grid T L k) (σ ω)) ω
noncomputable def dynIto (S : HybridSetup P m N Γ r₀)
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (σ : Ω → ℝ≥0) (T : ℝ≥0) (L k : ℕ) (ω : Ω)
    (a b : Fin n) : ℝ :=
  ∫ v in Set.Ioc ((grid T L k : ℝ≥0) : ℝ) (grid T L (k + 1)),
    (if v ≤ σ ω then
      ∑ c, (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c) a
        * (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal c) b
     else 0)
noncomputable def dynV (S : HybridSetup P m N Γ r₀) (U : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ)
    (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (σ : Ω → ℝ≥0) (T : ℝ≥0) (L k : ℕ) (ω : Ω) : ℝ :=
  U (dynX x σ T L k ω) (S.r (grid T L k) ω) (grid T L k)
noncomputable def dynS (S : HybridSetup P m N Γ r₀) (U : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ)
    (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (σ : Ω → ℝ≥0) (T : ℝ≥0) (L : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ L),
    dynChi σ T L k ω * (dynV S U x σ T L (k + 1) ω - dynV S U x σ T L k ω)
variable (S : HybridSetup P m N Γ r₀)
  (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
  (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
  (τ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
  (U : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ)
  (Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
  (Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 →
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
  (σ : Ω → ℝ≥0) (T : ℝ≥0)
noncomputable def dynA1 (L k : ℕ) (ω : Ω) : ℝ :=
  dynChi σ T L k ω *
    ((U (dynX x σ T L k ω) (S.r (grid T L (k + 1)) ω) (grid T L k)
        - U (dynX x σ T L k ω) (S.r (grid T L k) ω) (grid T L k))
      - ∑ j, (NormedSpace.exp (dynDt T L • Γ) (S.r (grid T L k) ω) j
          - (if S.r (grid T L k) ω = j then 1 else 0)) * U (dynX x σ T L k ω) j (grid T L k))
noncomputable def dynA2 (L k : ℕ) (ω : Ω) : ℝ :=
  dynChi σ T L k ω *
    Ux (dynX x σ T L k ω) (S.r (grid T L k) ω) (grid T L k)
      (dynM S f u τ x₀ x σ T L (k + 1) ω - dynM S f u τ x₀ x σ T L k ω)
noncomputable def dynA3 (L k : ℕ) (ω : Ω) : ℝ :=
  dynChi σ T L k ω * ((1 / 2) *
    (Uxx (dynX x σ T L k ω) (S.r (grid T L k) ω) (grid T L k)
        (dynM S f u τ x₀ x σ T L (k + 1) ω - dynM S f u τ x₀ x σ T L k ω)
        (dynM S f u τ x₀ x σ T L (k + 1) ω - dynM S f u τ x₀ x σ T L k ω)
      - ∑ a, ∑ b, Uxx (dynX x σ T L k ω) (S.r (grid T L k) ω) (grid T L k)
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) * dynIto S g x σ T L k ω a b))
noncomputable def dynZk (L k : ℕ) (ω : Ω) : ℝ :=
  dynChi σ T L k ω *
    (dynDt T L * ∑ j, Γ (S.r (grid T L k) ω) j * U (dynX x σ T L k ω) j (grid T L k)
      + (U (dynX x σ T L (k + 1) ω) (S.r (grid T L k) ω) (grid T L (k + 1))
          - U (dynX x σ T L (k + 1) ω) (S.r (grid T L k) ω) (grid T L k))
      + Ux (dynX x σ T L k ω) (S.r (grid T L k) ω) (grid T L k)
          ((dynX x σ T L (k + 1) ω - dynX x σ T L k ω)
            - (dynM S f u τ x₀ x σ T L (k + 1) ω - dynM S f u τ x₀ x σ T L k ω))
      + (1 / 2) * ∑ a, ∑ b, Uxx (dynX x σ T L k ω) (S.r (grid T L k) ω) (grid T L k)
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) * dynIto S g x σ T L k ω a b)
noncomputable def dynWJk (L k : ℕ) (ω : Ω) : ℝ :=
  dynChi σ T L k ω *
    (∑ j, (NormedSpace.exp (dynDt T L • Γ) (S.r (grid T L k) ω) j
          - (if S.r (grid T L k) ω = j then 1 else 0) - dynDt T L * Γ (S.r (grid T L k) ω) j)
        * U (dynX x σ T L k ω) j (grid T L k)
      + (U (dynX x σ T L (k + 1) ω) (S.r (grid T L (k + 1)) ω) (grid T L (k + 1))
        - U (dynX x σ T L k ω) (S.r (grid T L (k + 1)) ω) (grid T L k)
        - U (dynX x σ T L (k + 1) ω) (S.r (grid T L k) ω) (grid T L (k + 1))
        + U (dynX x σ T L k ω) (S.r (grid T L k) ω) (grid T L k)))
noncomputable def dynWRk (L k : ℕ) (ω : Ω) : ℝ :=
  dynChi σ T L k ω *
    ((1 / 2) *
        (Uxx (dynX x σ T L k ω) (S.r (grid T L k) ω) (grid T L k)
            (dynX x σ T L (k + 1) ω - dynX x σ T L k ω) (dynX x σ T L (k + 1) ω - dynX x σ T L k ω)
          - Uxx (dynX x σ T L k ω) (S.r (grid T L k) ω) (grid T L k)
            (dynM S f u τ x₀ x σ T L (k + 1) ω - dynM S f u τ x₀ x σ T L k ω)
            (dynM S f u τ x₀ x σ T L (k + 1) ω - dynM S f u τ x₀ x σ T L k ω))
      + (U (dynX x σ T L (k + 1) ω) (S.r (grid T L k) ω) (grid T L k)
          - U (dynX x σ T L k ω) (S.r (grid T L k) ω) (grid T L k)
          - Ux (dynX x σ T L k ω) (S.r (grid T L k) ω) (grid T L k)
              (dynX x σ T L (k + 1) ω - dynX x σ T L k ω)
          - (1 / 2) * Uxx (dynX x σ T L k ω) (S.r (grid T L k) ω) (grid T L k)
              (dynX x σ T L (k + 1) ω - dynX x σ T L k ω) (dynX x σ T L (k + 1) ω - dynX x σ T L k ω)))
noncomputable def dynZ (L : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ L), dynZk S f u g τ x₀ x U Ux Uxx σ T L k ω
noncomputable def dynWJ (L : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ L), dynWJk S x U σ T L k ω
noncomputable def dynWR (L : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ L), dynWRk S f u τ x₀ x U Ux Uxx σ T L k ω
end Defs
noncomputable def dynPs (p : ℝ≥0 → Ω → ℝ) (σ : Ω → ℝ≥0) (ω : Ω) : ℝ :=
  ∫ v in Set.Ico (0 : ℝ) (σ ω), p v.toNNReal ω
noncomputable def dynUs {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N} {P : Measure Ω}
    (S : HybridSetup P m N Γ r₀) (U : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ)
    (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (σ : Ω → ℝ≥0) (ω : Ω) : ℝ :=
  U (x (σ ω) ω) (S.r (σ ω) ω) (σ ω)
structure DynHyp {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    {P : Measure Ω} (S : HybridSetup P m N Γ r₀)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (K₁ K₂ K₃ : ℝ)
    (U Ut : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ)
    (Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (τ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (J : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (T R : ℝ≥0) (σ : Ω → ℝ≥0) (p q : ℝ≥0 → Ω → ℝ) : Prop where
  hΓ : IsGenerator Γ
  h21 : Assumption21 f g K₁ K₂
  h22 : Assumption22 u K₃
  hU : C21 U Ut Ux Uxx
  hτ : 0 < τ
  hx : IsSol S f u g τ x₀ x J
  hσ : IsStop S.𝓕 σ
  hσT : ∀ ω, σ ω ≤ T
  hT : 0 < T
  hR : ∀ᵐ ω ∂P, ∀ t ≤ σ ω, ‖x t ω‖ ≤ R
  hpm : Measurable (fun z : ℝ≥0 × Ω => p z.1 z.2)
  hqm : Measurable (fun z : ℝ≥0 × Ω => q z.1 z.2)
  hp0 : ∀ v ω, 0 ≤ p v ω
  hq0 : ∀ v ω, 0 ≤ q v ω
  hpb : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ v < σ ω, p v ω ≤ C
  hpq : ∀ᵐ ω ∂P, ∀ v < σ ω, LUs Γ S f u g τ x U Ut Ux Uxx v ω ≤ p v ω - q v ω
section Split
variable {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N} {P : Measure Ω}
  {S : HybridSetup P m N Γ r₀}
  {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
  {τ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
  {U : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ}
  {Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
  {Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 →
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
  {σ : Ω → ℝ≥0} {T : ℝ≥0}
theorem dyn_split_k (L k : ℕ) (ω : Ω) :
    dynChi σ T L k ω * (dynV S U x σ T L (k + 1) ω - dynV S U x σ T L k ω)
      = dynA1 S x U σ T L k ω + dynA2 S f u τ x₀ x Ux σ T L k ω
        + dynA3 S f u g τ x₀ x Uxx σ T L k ω + dynZk S f u g τ x₀ x U Ux Uxx σ T L k ω
        + dynWJk S x U σ T L k ω + dynWRk S f u τ x₀ x U Ux Uxx σ T L k ω := by
  simp only [dynA1, dynA2, dynA3, dynZk, dynWJk, dynWRk, dynV, map_sub,
    ContinuousLinearMap.sub_apply]
  have hs : ∀ (i : Fin N) (Xv : EuclideanSpace ℝ (Fin n)) (t : ℝ≥0),
      ∑ j, (NormedSpace.exp (dynDt T L • Γ) i j - (if i = j then 1 else 0)) * U Xv j t
        = dynDt T L * ∑ j, Γ i j * U Xv j t
          + ∑ j, (NormedSpace.exp (dynDt T L • Γ) i j - (if i = j then 1 else 0)
              - dynDt T L * Γ i j) * U Xv j t := by
    intro i Xv t
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs]
  ring
theorem dyn_split (L : ℕ) (ω : Ω) :
    dynS S U x σ T L ω
      = ∑ k ∈ Finset.range (2 ^ L), (dynA1 S x U σ T L k ω + dynA2 S f u τ x₀ x Ux σ T L k ω
          + dynA3 S f u g τ x₀ x Uxx σ T L k ω)
        + dynZ S f u g τ x₀ x U Ux Uxx σ T L ω + dynWJ S x U σ T L ω
        + dynWR S f u τ x₀ x U Ux Uxx σ T L ω := by
  simp only [dynS, dynZ, dynWJ, dynWR, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => dyn_split_k L k ω
end Split
end You2015.Asymp.Lib


