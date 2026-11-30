-- Prove2me | Definitions.hex_8a.hex_aa.Def_DRF_MartingaleData
-- name    : DRF_MartingaleData
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T08:48:52.598159+00:00
-- url     : https://prove2.me/theorems/8aaa0015-8077-5180-abd2-a8724f3ddbaa
-- title:
--   Martingale data on $[0,T]$: continuous martingale $M$ with $M^2-\int_0^\cdot a$ a martingale, $0\le a\le S$
-- statement:
--   Martingale data on a finite time interval $[0,T]$, the abstract setting of the martingale problem that defines admissible laws in the demand-response model of Aïd, Possamaï and Touzi.
--
--   Let $(\Omega,\mathcal F,Q)$ be a measure space with a filtration $(\mathcal F_t)_{t\in[0,T]}$. A structure `MD T 𝓕 Q` consists of
--
--   1. a process $M=(M_t)_{t\in[0,T]}$ with continuous paths which is an $(\mathcal F_t,Q)$-martingale;
--   2. a progressively measurable rate $a=(a_t)_{t\in[0,T]}$ with $0\le a_t\le S$ for a constant $S$;
--   3. such that $M_t^2-A_t$ is a martingale, where $$A_t=\int_0^t a_s\,ds .$$
--
--   In the model, $M_t=X_t-X_0+\int_0^t\alpha_s\cdot\mathbf 1\,ds$ and $a_t=|\sigma(\beta_t)|^2$, so $A$ is the quadratic variation of the consumption. The file also defines the projection of real times into $[0,T]$, the integrated rate $A_t$, the endpoints $0$ and $T$ as elements of $[0,T]$, and records elementary facts: $A$ is continuous, nondecreasing and $S$-Lipschitz in $t$, and $M_t$, $A_t$ are $\mathcal F_t$-measurable.
--
--   This is the interface on which exponential-martingale identities $E[e^{c(M_t-M_s)-\frac{c^2}{2}(A_t-A_s)}\mid\mathcal F_s]=1$ are proved, giving Gaussian exponential moments and verification arguments for exponential-utility control problems in the weak formulation.
-- source:
--   Aïd, Possamaï, Touzi, Optimal electricity demand response contracting with responsiveness incentives, arXiv:1810.09063v3, §2.1 (weak formulation of (2.1)), p. 7; Karatzas–Shreve, Brownian Motion and Stochastic Calculus, §5.4

import Mathlib

/-!
# Base layer: martingale data on `[0,T]` and the exponential-martingale identity

`MD T 𝓕 Q` packages a continuous `𝓕`-martingale `M` on `[0,T]` together with a progressive rate
`0 ≤ a ≤ S` such that `M² - ∫₀ᵗ a` is a martingale (the martingale problem of the paper).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DRF

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Martingale data on `[0,T]`. -/
structure MD (T : ℝ) (𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ) (Q : Measure Ω) where
  hT : 0 < T
  M : Set.Icc (0 : ℝ) T → Ω → ℝ
  a : Set.Icc (0 : ℝ) T → Ω → ℝ
  S : ℝ
  cont : ∀ ω, Continuous (fun t => M t ω)
  a_nonneg : ∀ t ω, 0 ≤ a t ω
  a_le : ∀ t ω, a t ω ≤ S
  a_prog : IsStronglyProgressive 𝓕 a
  mart : Martingale M 𝓕 Q
  mart2 : Martingale (fun t ω => M t ω ^ 2 -
    ∫ s in (0 : ℝ)..(t : ℝ), a (Set.projIcc 0 T hT.le s) ω) 𝓕 Q

namespace MD

variable {T : ℝ} {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ} {Q : Measure Ω}

/-- Projection of a real time into `[0,T]`. -/
noncomputable def pr (D : MD T 𝓕 Q) (s : ℝ) : Set.Icc (0 : ℝ) T := Set.projIcc 0 T D.hT.le s

/-- `A_t = ∫₀ᵗ a_s ds`. -/
noncomputable def A (D : MD T 𝓕 Q) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..t, D.a (D.pr s) ω

/-- `∫ₛᵗ φ_u² a_u du`. -/
noncomputable def qv (D : MD T 𝓕 Q) (φ : Set.Icc (0 : ℝ) T → Ω → ℝ) (s t : ℝ) (ω : Ω) : ℝ :=
  ∫ u in s..t, φ (D.pr u) ω ^ 2 * D.a (D.pr u) ω

/-- The initial time `0 ∈ [0,T]`. -/
def t0 (D : MD T 𝓕 Q) : Set.Icc (0 : ℝ) T := ⟨0, le_rfl, D.hT.le⟩

/-- The terminal time `T ∈ [0,T]`. -/
def tT (D : MD T 𝓕 Q) : Set.Icc (0 : ℝ) T := ⟨T, D.hT.le, le_rfl⟩

/-- Dyadic grid point `k T / 2ⁿ` (clamped into `[0,T]`). -/
noncomputable def grid (D : MD T 𝓕 Q) (n k : ℕ) : Set.Icc (0 : ℝ) T := D.pr (k * T / 2 ^ n)


/-! ### Helper lemmas for `lexp` -/

lemma lexp_mart_weight [IsFiniteMeasure Q] {X : Set.Icc (0:ℝ) T → Ω → ℝ} (hX : Martingale X 𝓕 Q)
    {u v : Set.Icc (0:ℝ) T} (huv : u ≤ v) {W : Ω → ℝ} (hW : StronglyMeasurable[𝓕 u] W)
    (hWX : Integrable (W * X v) Q) :
    ∫ ω, (W * X v) ω ∂Q = ∫ ω, (W * X u) ω ∂Q := by
  have h1 : Q[W * X v | 𝓕 u] =ᵐ[Q] W * Q[X v | 𝓕 u] :=
    condExp_mul_of_stronglyMeasurable_left hW hWX (hX.integrable v)
  have h2 := hX.condExp_ae_eq huv
  rw [← integral_condExp (𝓕.le u)]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with ω h1 h2
  rw [h1]
  simp [h2]

lemma lexp_pr_coe (D : MD T 𝓕 Q) (v : Set.Icc (0:ℝ) T) : D.pr (v : ℝ) = v := by
  simp [pr]

lemma lexp_pr_mono (D : MD T 𝓕 Q) : Monotone D.pr := Set.monotone_projIcc D.hT.le

lemma lexp_a_sec (D : MD T 𝓕 Q) (ω : Ω) : Measurable (fun r : ℝ => D.a (D.pr r) ω) := by
  let i : Set.Icc (0:ℝ) T := ⟨T, D.hT.le, le_rfl⟩
  have h := (D.a_prog i).measurable
  have hm : @Measurable _ _ _ (@MeasurableSpace.prod _ _ Subtype.instMeasurableSpace (𝓕 i))
      (fun r : Set.Icc (0:ℝ) T =>
        ((⟨r, show r ≤ i from Subtype.mk_le_mk.mpr r.2.2⟩ : Set.Iic i), ω)) :=
    by
      apply Measurable.prodMk
      · exact measurable_id.subtype_mk
      · exact measurable_const
  have h2 : Measurable (fun r : Set.Icc (0:ℝ) T => D.a r ω) := h.comp hm
  exact h2.comp (continuous_projIcc (h := D.hT.le)).measurable

lemma lexp_a_ii (D : MD T 𝓕 Q) (ω : Ω) (u v : ℝ) :
    IntervalIntegrable (fun r : ℝ => D.a (D.pr r) ω) MeasureTheory.volume u v := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => D.S) intervalIntegrable_const
    (lexp_a_sec D ω).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun r => ?_
  show ‖D.a (D.pr r) ω‖ ≤ D.S
  rw [Real.norm_eq_abs, abs_of_nonneg (D.a_nonneg _ _)]
  exact D.a_le _ _

lemma lexp_A_sub (D : MD T 𝓕 Q) (ω : Ω) (u v : ℝ) :
    D.A v ω - D.A u ω = ∫ r in u..v, D.a (D.pr r) ω := by
  unfold A
  rw [intervalIntegral.integral_interval_sub_left (lexp_a_ii D ω 0 v) (lexp_a_ii D ω 0 u)]

lemma lexp_A_mono (D : MD T 𝓕 Q) (ω : Ω) {u v : ℝ} (huv : u ≤ v) : D.A u ω ≤ D.A v ω := by
  have := lexp_A_sub D ω u v
  have h0 : 0 ≤ ∫ r in u..v, D.a (D.pr r) ω :=
    intervalIntegral.integral_nonneg huv fun r _ => D.a_nonneg _ _
  linarith

lemma lexp_A_lip (D : MD T 𝓕 Q) (ω : Ω) {u v : ℝ} (huv : u ≤ v) :
    D.A v ω - D.A u ω ≤ D.S * (v - u) := by
  rw [lexp_A_sub]
  have := intervalIntegral.integral_mono_on huv (lexp_a_ii D ω u v) intervalIntegrable_const
    (fun r _ => D.a_le (D.pr r) ω)
  simpa [mul_comm] using this

lemma lexp_A_cont (D : MD T 𝓕 Q) (ω : Ω) : Continuous (fun v => D.A v ω) := by
  unfold A
  exact intervalIntegral.continuous_primitive (fun u v => lexp_a_ii D ω u v) 0

lemma lexp_M_meas (D : MD T 𝓕 Q) (v : Set.Icc (0:ℝ) T) : StronglyMeasurable[𝓕 v] (D.M v) :=
  D.mart.1 v

lemma lexp_A_meas (D : MD T 𝓕 Q) (v : Set.Icc (0:ℝ) T) :
    StronglyMeasurable[𝓕 v] (D.A (v : ℝ)) := by
  have h1 := D.mart2.1 v
  have h2 := (lexp_M_meas D v).pow 2
  have : D.A (v : ℝ) = fun ω => D.M v ω ^ 2 - (D.M v ω ^ 2 - D.A (v:ℝ) ω) := by
    funext ω; ring
  rw [this]
  exact h2.sub h1



end MD

end DRF


