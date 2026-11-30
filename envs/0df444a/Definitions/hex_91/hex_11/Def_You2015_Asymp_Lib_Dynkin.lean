-- Prove2me | Definitions.hex_91.hex_11.Def_You2015_Asymp_Lib_Dynkin
-- name    : You2015_Asymp_Lib_Dynkin
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:45:29.91422+00:00
-- url     : https://prove2.me/theorems/9111d473-7a1f-53a9-970d-aa9894dbc4f9
-- title:
--   Support library for You et al. (2015): stopped Dynkin inequality for hybrid SDEs
-- statement:
--   Stopped Dynkin (generalized Itô) inequality for a solution $x$ of the sampled-data hybrid SDE with Markov switching $r$ and generator $\Gamma$ (You, Liu, Lu, Mao and Qiu, 2015).
--
--   Let $U\in C^{2,1}$, and let $\sigma\le T$ be a stopping time before which $|x|\le R$ almost surely. Let $p,q\ge0$ be jointly measurable with $p$ bounded before $\sigma$, and suppose the generator $LU$ of the sampled system satisfies $LU\le p-q$ before $\sigma$. Then
--   $$\mathbb E\,U(x(\sigma),r(\sigma),\sigma)+\mathbb E\int_0^\sigma q(s)\,ds\le U(x_0,r_0,0)+\mathbb E\int_0^\sigma p(s)\,ds .$$
--
--   This is the form of the generalized Itô formula used in the proof of Theorem 3.2 ($H_\infty$ stability) of the paper. It is derived by dyadic telescoping, without a general Itô formula.
-- source:
--   S. You, Stabilization of Hybrid Systems by Feedback Control Based on Discrete-Time State Observations, PhD thesis, Univ. of Strathclyde, 2015, Ch. 4 (You, Liu, Lu, Mao, Qiu, SIAM J. Control Optim. 53(2) 2015), Section 3 (Theorems 3.1-3.2, Lemma 3.4, (3.15))

import Definitions.hex_fd.hex_ea.Def_You2015_Asymp_Lib_Mart
import Definitions.hex_3b.hex_6a.Def_You2015_Asymp_Lib_Jumps
import Definitions.hex_32.hex_a3.Def_You2015_Asymp_Lib_DynC
import Definitions.hex_50.hex_96.Def_You2015_Asymp_Lib_DynD
import Definitions.hex_4e.hex_63.Def_You2015_Asymp_Lib_DynE
import Definitions.hex_32.hex_c9.Def_You2015_Asymp_Lib_DynR
import Definitions.hex_39.hex_20.Def_You2015_Asymp_Lib_DynF
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace You2015.Asymp.Lib
open You2015.Shared
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
theorem dynkin_le {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ : IsGenerator Γ) {r₀ : Fin N}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : HybridSetup P m N Γ r₀}
    {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
    {K₁ K₂ K₃ : ℝ} (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    {U Ut : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ}
    {Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hU : C21 U Ut Ux Uxx)
    {τ : ℝ≥0} (hτ : 0 < τ) {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {J : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsSol S f u g τ x₀ x J)
    {T R : ℝ≥0} {σ : Ω → ℝ≥0} (hσ : IsStop S.𝓕 σ) (hσT : ∀ ω, σ ω ≤ T)
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ σ ω, ‖x t ω‖ ≤ R)
    {p q : ℝ≥0 → Ω → ℝ} (hpm : Measurable (fun z : ℝ≥0 × Ω => p z.1 z.2))
    (hqm : Measurable (fun z : ℝ≥0 × Ω => q z.1 z.2))
    (hp0 : ∀ v ω, 0 ≤ p v ω) (hq0 : ∀ v ω, 0 ≤ q v ω)
    (hpb : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ v < σ ω, p v ω ≤ C)
    (hpq : ∀ᵐ ω ∂P, ∀ v < σ ω, LUs Γ S f u g τ x U Ut Ux Uxx v ω ≤ p v ω - q v ω) :
    ∫⁻ ω, ENNReal.ofReal (U (x (σ ω) ω) (S.r (σ ω) ω) (σ ω)) ∂P
      + ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), ENNReal.ofReal (q v.toNNReal ω) ∂volume ∂P
    ≤ ENNReal.ofReal (U x₀ r₀ 0)
      + ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), ENNReal.ofReal (p v.toNNReal ω) ∂volume ∂P := by
  rcases eq_zero_or_pos T with hT0 | hT
  · 
    have hσ0 : ∀ ω, σ ω = 0 := fun ω => le_antisymm (by simpa [hT0] using hσT ω) bot_le
    have h1 : ∀ ω, ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), ENNReal.ofReal (q v.toNNReal ω) = 0 := by
      intro ω; rw [hσ0 ω]; simp
    simp only [h1, lintegral_zero, add_zero]
    calc ∫⁻ ω, ENNReal.ofReal (U (x (σ ω) ω) (S.r (σ ω) ω) (σ ω)) ∂P
        = ∫⁻ _ω, ENNReal.ofReal (U x₀ r₀ 0) ∂P := by
          apply lintegral_congr_ae
          filter_upwards [dyn_init hx] with ω h
          rw [hσ0 ω, h.1, h.2]
      _ = ENNReal.ofReal (U x₀ r₀ 0) := by simp
      _ ≤ _ := le_self_add
  · have H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q :=
      ⟨hΓ, h21, h22, hU, hτ, hx, hσ, hσT, hT, hR, hpm, hqm, hp0, hq0, hpb, hpq⟩
    have hS : ∀ L, ∫ ω, dynS S U x σ T L ω ∂P
        = (∫ ω, dynZ S f u g τ x₀ x U Ux Uxx σ T L ω ∂P + ∫ ω, dynWJ S x U σ T L ω ∂P)
          + ∫ ω, dynWR S f u τ x₀ x U Ux Uxx σ T L ω ∂P := by
      intro L
      have hA : ∀ k, Integrable (fun ω => dynA1 S x U σ T L k ω + dynA2 S f u τ x₀ x Ux σ T L k ω
          + dynA3 S f u g τ x₀ x Uxx σ T L k ω) P := fun k =>
        ((dynB_int_A1 H L k).add (dynB_int_A2 H L k)).add (dynB_int_A3 H L k)
      have hA0 : ∀ k, ∫ ω, (dynA1 S x U σ T L k ω + dynA2 S f u τ x₀ x Ux σ T L k ω
          + dynA3 S f u g τ x₀ x Uxx σ T L k ω) ∂P = 0 := by
        intro k
        have i12 : Integrable (fun ω => dynA1 S x U σ T L k ω + dynA2 S f u τ x₀ x Ux σ T L k ω) P :=
          (dynB_int_A1 H L k).add (dynB_int_A2 H L k)
        rw [integral_add i12 (dynB_int_A3 H L k),
          integral_add (dynB_int_A1 H L k) (dynB_int_A2 H L k), dynC_A1 H, dynC_A2 H, dynC_A3 H]
        simp
      have hAs : Integrable (fun ω => ∑ k ∈ Finset.range (2 ^ L),
          (dynA1 S x U σ T L k ω + dynA2 S f u τ x₀ x Ux σ T L k ω
            + dynA3 S f u g τ x₀ x Uxx σ T L k ω)) P :=
        integrable_finsetSum _ fun k _ => hA k
      have hZ : Integrable (dynZ S f u g τ x₀ x U Ux Uxx σ T L) P := by
        unfold dynZ; exact integrable_finsetSum _ fun k _ => dynB_int_Zk H L k
      have hWJ : Integrable (dynWJ S x U σ T L) P := by
        unfold dynWJ; exact integrable_finsetSum _ fun k _ => dynB_int_WJk H L k
      have hWR : Integrable (dynWR S f u τ x₀ x U Ux Uxx σ T L) P := by
        unfold dynWR; exact integrable_finsetSum _ fun k _ => dynB_int_WRk H L k
      have hfun : dynS S U x σ T L = fun ω => ((∑ k ∈ Finset.range (2 ^ L),
          (dynA1 S x U σ T L k ω + dynA2 S f u τ x₀ x Ux σ T L k ω
            + dynA3 S f u g τ x₀ x Uxx σ T L k ω)
          + dynZ S f u g τ x₀ x U Ux Uxx σ T L ω) + dynWJ S x U σ T L ω)
          + dynWR S f u τ x₀ x U Ux Uxx σ T L ω := funext fun ω => dyn_split L ω
      have i1 : Integrable (fun ω => ∑ k ∈ Finset.range (2 ^ L),
          (dynA1 S x U σ T L k ω + dynA2 S f u τ x₀ x Ux σ T L k ω
            + dynA3 S f u g τ x₀ x Uxx σ T L k ω)
          + dynZ S f u g τ x₀ x U Ux Uxx σ T L ω) P := hAs.add hZ
      have i2 : Integrable (fun ω => (∑ k ∈ Finset.range (2 ^ L),
          (dynA1 S x U σ T L k ω + dynA2 S f u τ x₀ x Ux σ T L k ω
            + dynA3 S f u g τ x₀ x Uxx σ T L k ω)
          + dynZ S f u g τ x₀ x U Ux Uxx σ T L ω) + dynWJ S x U σ T L ω) P := i1.add hWJ
      rw [hfun, integral_add i2 hWR, integral_add i1 hWJ,
        integral_add hAs hZ, integral_finsetSum _ fun k _ => hA k]
      simp only [hA0, Finset.sum_const_zero, zero_add]
    have hlim := (dynF_lim H).congr (fun L => hS L)
    have hW := (dynE_main H).add (dynR_main H)
    have hZlim : Tendsto (fun L => ∫ ω, dynZ S f u g τ x₀ x U Ux Uxx σ T L ω ∂P) atTop
        (𝓝 (∫ ω, dynUs S U x σ ω ∂P - U x₀ r₀ 0)) := by
      have := hlim.sub hW
      rw [add_zero, sub_zero] at this
      exact this.congr fun L => by ring
    have key : ∫ ω, dynUs S U x σ ω ∂P - U x₀ r₀ 0 ≤ ∫ ω, (dynPs p σ ω - dynPs q σ ω) ∂P := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      exact le_of_tendsto hZlim (dynD_main H ε hε)
    rw [integral_sub (dynF_Ps_int H) (dynF_Qs_int H)] at key
    have hUs : ∫⁻ ω, ENNReal.ofReal (U (x (σ ω) ω) (S.r (σ ω) ω) (σ ω)) ∂P
        = ENNReal.ofReal (∫ ω, dynUs S U x σ ω ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (dynF_Us_int H)
        (Eventually.of_forall fun ω => hU.nonneg _ _ _)).symm
    have hUs0 : 0 ≤ ∫ ω, dynUs S U x σ ω ∂P := integral_nonneg fun ω => hU.nonneg _ _ _
    have hPs0 : ∀ r : ℝ≥0 → Ω → ℝ, (∀ v ω, 0 ≤ r v ω) → 0 ≤ ∫ ω, dynPs r σ ω ∂P :=
      fun r hr => integral_nonneg fun ω => setIntegral_nonneg measurableSet_Ico fun v _ => hr _ _
    rw [hUs, dynF_lint_q H, dynF_lint_p H, ← ENNReal.ofReal_add hUs0 (hPs0 q hq0),
      ← ENNReal.ofReal_add (hU.nonneg _ _ _) (hPs0 p hp0)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
end You2015.Asymp.Lib


