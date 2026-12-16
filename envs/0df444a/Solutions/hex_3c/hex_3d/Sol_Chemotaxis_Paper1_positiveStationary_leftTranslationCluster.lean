-- Prove2me | solution 1 for Chemotaxis.Paper1.positiveStationary_leftTranslationCluster
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:18:50.631116+00:00
-- url     : https://prove2.me/submissions/18d8d84e-6771-4d88-be9c-a6ceec64b6ad

import Definitions.hex_84.hex_d4.Def_Chemotaxis_Paper1_WavePaperTermConvergence
import Definitions.hex_41.hex_f9.Def_Chemotaxis_Paper1_WavePositiveLeftEndpoint
import Definitions.hex_a3.hex_7c.Def_Chemotaxis_Paper1_WavePositiveSelfStepSchauder
import Definitions.hex_72.hex_5e.Def_Chemotaxis_Paper1_WaveRotheSchauderData
import Mathlib
import Theorems.hex_db.hex_34.Thm_Chemotaxis_Paper1_deriv_diff_integral_split_le

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem LocallyUniformConverges.comp_strictMono
    {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {subseq : ℕ → ℕ}
    (h : LocallyUniformConverges fs f) (hsubseq : StrictMono subseq) :
    LocallyUniformConverges (fun n => fs (subseq n)) f := by
  intro R hR ε hε
  exact hsubseq.tendsto_atTop.eventually (h R hR ε hε)
theorem LocallyUniformConverges.le_of_forall_le
    {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {b x : ℝ}
    (h : LocallyUniformConverges fs f)
    (hle : ∀ n, fs n x ≤ b) :
    f x ≤ b :=
  le_of_tendsto' (h.tendsto_at x) hle
theorem LocallyUniformConverges.nonneg_of_forall_nonneg
    {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {x : ℝ}
    (h : LocallyUniformConverges fs f)
    (hnonneg : ∀ n, 0 ≤ fs n x) :
    0 ≤ f x :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds (h.tendsto_at x) hnonneg
end
end Chemotaxis.Paper1
end

section
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
/-- **Deliverable 2 — uniform Lipschitz of the step solution.**
If `W` is differentiable everywhere with `|W'| ≤ L` (`0 ≤ L`), then `W` is
`LipschitzWith (Real.toNNReal L)`.  Applied to the step solution with
`L = rotheC1Bound`, this gives the same Lipschitz constant for every `k`. -/
theorem crossImplicitStep_lipschitz {W : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hdiff : Differentiable ℝ W) (hderiv : ∀ x, |deriv W x| ≤ L) :
    LipschitzWith (Real.toNNReal L) W := by
  apply lipschitzWith_of_nnnorm_deriv_le hdiff
  intro x
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal _ hL]
  exact hderiv x
/-- A clean uniform-from-pointwise+equiLipschitz lemma (the bespoke finite-grid
`ε/3`).  We use an integer grid of spacing `η = ε/(3Λ)` (or any positive spacing
if `Λ = 0`); the `Int.floor` snaps each `x ∈ [−R,R]` to the nearest grid node. -/
theorem locallyUniform_of_pointwise_of_equiLipschitz
    {z : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hpt : ∀ x, Tendsto (fun k => z k x) atTop (𝓝 (f x)))
    (hzL : ∀ k, ∀ x y, |z k x - z k y| ≤ Λ * |x - y|)
    (hfL : ∀ x y, |f x - f y| ≤ Λ * |x - y|) :
    LocallyUniformConverges z f := by
  intro R hR ε hε
  -- grid spacing η > 0 with Λ·η ≤ ε/3
  set η : ℝ := ε / (3 * (Λ + 1)) with hη_def
  have hη_pos : 0 < η := by
    rw [hη_def]
    apply div_pos hε
    positivity
  have hΛη : Λ * η ≤ ε / 3 := by
    have h3 : (0:ℝ) < 3 * (Λ + 1) := by positivity
    have hηeq : η = ε / (3 * (Λ + 1)) := hη_def
    have hηval : Λ * η = Λ * ε / (3 * (Λ + 1)) := by rw [hηeq]; ring
    rw [hηval, div_le_iff₀ h3]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
    nlinarith [hΛ, hε]
  -- the finite set of grid nodes covering [−R,R]: g i = -R + i·η, i ∈ Finset.range (Nnode+1)
  obtain ⟨Nnode, hNnode⟩ := exists_nat_gt (2 * R / η)
  -- node positions
  set node : ℕ → ℝ := fun i => -R + (i : ℝ) * η with hnode_def
  -- every x ∈ [−R,R] is within η of some node i ≤ Nnode
  have hcover : ∀ x ∈ Set.Icc (-R) R, ∃ i : ℕ, i ≤ Nnode ∧ |x - node i| ≤ η := by
    intro x hx
    rw [Set.mem_Icc] at hx
    obtain ⟨hx1, hx2⟩ := hx
    -- i = ⌊(x+R)/η⌋
    set t : ℝ := (x + R) / η with ht_def
    have ht_nonneg : 0 ≤ t := by
      rw [ht_def]; apply div_nonneg _ hη_pos.le; linarith
    set i : ℕ := ⌊t⌋₊ with hi_def
    refine ⟨i, ?_, ?_⟩
    · -- i ≤ Nnode
      have hi_le_t : (i : ℝ) ≤ t := Nat.floor_le ht_nonneg
      have ht_le : t ≤ 2 * R / η := by
        rw [ht_def]
        have hnum : x + R ≤ 2 * R := by nlinarith [hx2]
        gcongr
      have hiR : (i : ℝ) < (Nnode : ℝ) := lt_of_le_of_lt (le_trans hi_le_t ht_le) hNnode
      have : i < Nnode := by exact_mod_cast hiR
      exact le_of_lt this
    · -- |x - node i| ≤ η : i = ⌊t⌋, so x+R ∈ [iη, (i+1)η)
      have hi_le_t : (i : ℝ) ≤ t := Nat.floor_le ht_nonneg
      have ht_lt : t < (i : ℝ) + 1 := Nat.lt_floor_add_one t
      have hlow : (i : ℝ) * η ≤ x + R := by
        have := mul_le_mul_of_nonneg_right hi_le_t hη_pos.le
        rwa [ht_def, div_mul_cancel₀ _ (ne_of_gt hη_pos)] at this
      have hhigh : x + R < ((i : ℝ) + 1) * η := by
        have := (mul_lt_mul_of_pos_right ht_lt hη_pos)
        rwa [ht_def, div_mul_cancel₀ _ (ne_of_gt hη_pos)] at this
      rw [hnode_def]
      rw [abs_le]
      constructor <;> [nlinarith [hlow]; nlinarith [hhigh]]
  -- For each node i ≤ Nnode, pointwise convergence gives N_i with |z k (node i) - f (node i)| < ε/3
  have hpt3 : ∀ i : ℕ, ∀ᶠ k in atTop, |z k (node i) - f (node i)| < ε / 3 := by
    intro i
    -- turn tendsto into |·| < ε/3
    have h2 := Metric.tendsto_atTop.mp (hpt (node i)) (ε/3) (by linarith)
    obtain ⟨N, hN⟩ := h2
    rw [eventually_atTop]
    exact ⟨N, fun k hk => by simpa [Real.dist_eq] using hN k hk⟩
  -- common N over the finite node set {0,…,Nnode}
  have hfin : ∀ᶠ k in atTop, ∀ i : ℕ, i ≤ Nnode → |z k (node i) - f (node i)| < ε / 3 := by
    have : ∀ᶠ k in atTop, ∀ i ∈ Finset.range (Nnode + 1),
        |z k (node i) - f (node i)| < ε / 3 := by
      apply (eventually_all_finset (Finset.range (Nnode + 1))).mpr
      intro i _; exact hpt3 i
    filter_upwards [this] with k hk i hi
    exact hk i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  -- finish: ε/3 triangle
  filter_upwards [hfin] with k hk x hx
  obtain ⟨i, hi_le, hxnode⟩ := hcover x hx
  have hnode_conv := hk i hi_le
  -- |z k x − f x| ≤ |z k x − z k node| + |z k node − f node| + |f node − f x|
  have hΛstep : Λ * |x - node i| ≤ ε / 3 :=
    le_trans (by gcongr) hΛη
  have hΛstep' : Λ * |node i - x| ≤ ε / 3 := by
    rw [abs_sub_comm]; exact hΛstep
  have hL1 : |z k x - z k (node i)| ≤ ε / 3 :=
    le_trans (hzL k x (node i)) hΛstep
  have hL3 : |f (node i) - f x| ≤ ε / 3 :=
    le_trans (hfL (node i) x) hΛstep'
  have htri1 : |z k x - f x|
      ≤ |z k x - z k (node i)| + |z k (node i) - f (node i)| + |f (node i) - f x| := by
    have e : z k x - f x
        = (z k x - z k (node i)) + (z k (node i) - f (node i)) + (f (node i) - f x) := by
      ring
    rw [e]
    calc |(z k x - z k (node i)) + (z k (node i) - f (node i)) + (f (node i) - f x)|
        ≤ |(z k x - z k (node i)) + (z k (node i) - f (node i))| + |f (node i) - f x| :=
          abs_add_le _ _
      _ ≤ |z k x - z k (node i)| + |z k (node i) - f (node i)| + |f (node i) - f x| := by
          have := abs_add_le (z k x - z k (node i)) (z k (node i) - f (node i))
          linarith
  have : |z k x - z k (node i)| + |z k (node i) - f (node i)| + |f (node i) - f x|
      < ε := by linarith [hL1, hL3, hnode_conv]
  linarith [htri1, this]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- **Loc-unif upgrade of the pointwise Helly limit (FULLY BUILT).**
Given a subsequence `gs ∘ subseq` converging pointwise to `g`, with the shared
uniform Lipschitz bound `Λ` on the iterates and on `g`, the committed
finite-grid lemma `locallyUniform_of_pointwise_of_equiLipschitz` upgrades the
convergence to local-uniform. -/
theorem locallyUniform_of_helly_pointwise
    {gs : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {subseq : ℕ → ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hpt : ∀ x, Tendsto (fun n => gs (subseq n) x) atTop (𝓝 (g x)))
    (hgsL : ∀ k, ∀ x y, |gs k x - gs k y| ≤ Λ * |x - y|)
    (hgL : ∀ x y, |g x - g y| ≤ Λ * |x - y|) :
    LocallyUniformConverges (fun n => gs (subseq n)) g :=
  locallyUniform_of_pointwise_of_equiLipschitz hΛ hpt
    (fun n => hgsL (subseq n)) hgL
end Chemotaxis.Paper1
end
end

section
open Filter Topology Set
namespace Chemotaxis.Paper1
/-- **Helly pointwise selection — PROVED.**
Discharges the carried `HellyPointwiseSelection Λ` hypothesis.  From any
uniformly `Λ`-Lipschitz, uniformly `Λ`-bounded sequence `gs`, a `StrictMono`
subsequence converges *pointwise at every real `x`* to a limit `g` inheriting the
Lipschitz bound `Λ`. -/
theorem helly_pointwise_selection (Λ : ℝ) : HellyPointwiseSelection Λ := by
  intro gs hLip hB
  -- diagonal subsequence converging at every rational
  obtain ⟨φ, hφ, f₀, hrat⟩ := helly_rational_diagonal gs hB
  -- a nonnegative Lipschitz constant is needed for the squeeze
  have hΛ0 : 0 ≤ Λ := le_trans (abs_nonneg _) (hB 0 0)
  -- STEP 1: the subsequence is `CauchySeq` at every real `x`
  have hcauchy : ∀ x : ℝ, CauchySeq (fun n => gs (φ n) x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    -- pick a rational `q` close to `x`: `|x - q| < ε / (4Λ + 4)`
    set δ : ℝ := ε / (4 * Λ + 4) with hδ
    have hden : (0 : ℝ) < 4 * Λ + 4 := by linarith
    have hδpos : 0 < δ := by positivity
    obtain ⟨q, hq⟩ := exists_rat_near x hδpos
    -- the rational sequence is itself Cauchy (it converges)
    have hqCauchy : CauchySeq (fun n => gs (φ n) (q : ℝ)) :=
      (hrat q).cauchySeq
    rw [Metric.cauchySeq_iff] at hqCauchy
    obtain ⟨N, hN⟩ := hqCauchy (ε / 3) (by linarith)
    refine ⟨N, ?_⟩
    intro m hm n hn
    -- the three-term Lipschitz squeeze
    have hxm : |gs (φ m) x - gs (φ m) (q : ℝ)| ≤ Λ * |x - q| := hLip (φ m) x q
    have hxn : |gs (φ n) x - gs (φ n) (q : ℝ)| ≤ Λ * |x - q| := hLip (φ n) x q
    have hmid : dist (gs (φ m) (q : ℝ)) (gs (φ n) (q : ℝ)) < ε / 3 := hN m hm n hn
    rw [Real.dist_eq] at hmid ⊢
    -- bound `Λ * |x - q|` by `ε / 4`
    have hLqbound : Λ * |x - q| ≤ ε / 4 := by
      have hqlt : |x - (q : ℝ)| < δ := hq
      have : Λ * |x - (q : ℝ)| ≤ Λ * δ := by
        apply mul_le_mul_of_nonneg_left (le_of_lt hqlt) hΛ0
      have hδeq : δ * (4 * Λ + 4) = ε := by
        rw [hδ]; field_simp
      have hΛδ : Λ * δ ≤ ε / 4 := by
        have hδ0 : 0 ≤ δ := hδpos.le
        nlinarith [hδeq, hδ0, hΛ0]
      linarith
    -- triangle inequality
    have htri : |gs (φ m) x - gs (φ n) x|
        ≤ |gs (φ m) x - gs (φ m) (q : ℝ)|
          + |gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ)|
          + |gs (φ n) (q : ℝ) - gs (φ n) x| := by
      calc |gs (φ m) x - gs (φ n) x|
          = |(gs (φ m) x - gs (φ m) (q : ℝ))
              + (gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ))
              + (gs (φ n) (q : ℝ) - gs (φ n) x)| := by ring_nf
        _ ≤ |(gs (φ m) x - gs (φ m) (q : ℝ))
              + (gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ))|
              + |gs (φ n) (q : ℝ) - gs (φ n) x| := abs_add_le _ _
        _ ≤ (|gs (φ m) x - gs (φ m) (q : ℝ)|
              + |gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ)|)
              + |gs (φ n) (q : ℝ) - gs (φ n) x| := by
              gcongr; exact abs_add_le _ _
    -- rewrite the last term as a flipped distance
    have hxn' : |gs (φ n) (q : ℝ) - gs (φ n) x| ≤ Λ * |x - q| := by
      rw [abs_sub_comm]; exact hxn
    have hmid' : |gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ)| < ε / 3 := hmid
    -- assemble: ≤ ε/4 + ε/3 + ε/4 < ε
    calc |gs (φ m) x - gs (φ n) x|
        ≤ |gs (φ m) x - gs (φ m) (q : ℝ)|
            + |gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ)|
            + |gs (φ n) (q : ℝ) - gs (φ n) x| := htri
      _ < ε / 4 + ε / 3 + ε / 4 := by
            have h1 : |gs (φ m) x - gs (φ m) (q : ℝ)| ≤ ε / 4 := le_trans hxm hLqbound
            have h3 : |gs (φ n) (q : ℝ) - gs (φ n) x| ≤ ε / 4 := le_trans hxn' hLqbound
            linarith
      _ ≤ ε := by linarith
  -- STEP 2: define the pointwise limit `g`
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  refine ⟨φ, hφ, g, hg, ?_⟩
  -- STEP 3: the Lipschitz bound passes to the limit
  intro x y
  have htend : Tendsto (fun n => |gs (φ n) x - gs (φ n) y|) atTop
      (𝓝 (|g x - g y|)) := by
    have := ((hg x).sub (hg y)).abs
    simpa using this
  refine le_of_tendsto htend ?_
  filter_upwards with n
  exact hLip (φ n) x y
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The frozen elliptic values obey the same exponential-kernel difference
bound as their derivatives. -/
theorem frozenElliptic_diff_abs_le
    (p : CMParams) {u v : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x)
    (hv : IsCUnifBdd v) (hv_nonneg : ∀ x, 0 ≤ v x) (x : ℝ) :
    |frozenElliptic p u x - frozenElliptic p v x| ≤
      1 / 2 * ∫ y, Real.exp (-|x - y|) *
        |(u y) ^ p.γ - (v y) ^ p.γ| := by
  have hgu : IsCUnifBdd (fun y => (u y) ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hu hu_nonneg
  have hgv : IsCUnifBdd (fun y => (v y) ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hv hv_nonneg
  have hintu : Integrable
      (fun y => Real.exp (-1 * |x - y|) * (u y) ^ p.γ) :=
    by simpa [Real.sqrt_one] using
      (Psi_kernel_integrable_of_isCUnifBdd one_pos hgu x)
  have hintv : Integrable
      (fun y => Real.exp (-1 * |x - y|) * (v y) ^ p.γ) :=
    by simpa [Real.sqrt_one] using
      (Psi_kernel_integrable_of_isCUnifBdd one_pos hgv x)
  have hdiff :
      frozenElliptic p u x - frozenElliptic p v x =
        1 / 2 * ∫ y, Real.exp (-|x - y|) *
          ((u y) ^ p.γ - (v y) ^ p.γ) := by
    rw [frozenElliptic_eq_kernel_integral,
      frozenElliptic_eq_kernel_integral, ← mul_sub]
    rw [← integral_sub hintu hintv]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    have hexp : Real.exp (-1 * |x - y|) = Real.exp (-|x - y|) := by
      congr 1
      ring
    rw [hexp]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hdiff_cunif :
      IsCUnifBdd (fun y => (u y) ^ p.γ - (v y) ^ p.γ) := by
    refine ⟨hgu.1.sub hgv.1, ?_⟩
    rcases hgu.2 with ⟨Bu, hBu⟩
    rcases hgv.2 with ⟨Bv, hBv⟩
    exact ⟨Bu + Bv, fun y =>
      le_trans (abs_sub _ _) (add_le_add (hBu y) (hBv y))⟩
  have habs_cunif :
      IsCUnifBdd (fun y => |(u y) ^ p.γ - (v y) ^ p.γ|) := by
    refine ⟨hdiff_cunif.1.abs, ?_⟩
    rcases hdiff_cunif.2 with ⟨B, hB⟩
    exact ⟨B, fun y => by simpa using hB y⟩
  have henv_int : Integrable
      (fun y => Real.exp (-|x - y|) *
        |(u y) ^ p.γ - (v y) ^ p.γ|) := by
    rcases habs_cunif.2 with ⟨B, hB⟩
    have hdom : Integrable (fun y => Real.exp (-|x - y|) * B) :=
      (exp_neg_abs_sub_integrable x).mul_const B
    have hmeas : AEStronglyMeasurable
        (fun y => Real.exp (-|x - y|) *
          |(u y) ^ p.γ - (v y) ^ p.γ|) volume :=
      ((by fun_prop : Continuous fun y : ℝ =>
          Real.exp (-|x - y|)).aestronglyMeasurable).mul
        habs_cunif.1.aestronglyMeasurable
    refine Integrable.mono' hdom hmeas (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
    exact mul_le_mul_of_nonneg_left (by simpa only [abs_abs] using hB y)
      (Real.exp_nonneg _)
  calc
    |∫ y, Real.exp (-|x - y|) *
        ((u y) ^ p.γ - (v y) ^ p.γ)|
        = ‖∫ y, Real.exp (-|x - y|) *
            ((u y) ^ p.γ - (v y) ^ p.γ)‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖Real.exp (-|x - y|) *
          ((u y) ^ p.γ - (v y) ^ p.γ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ y, Real.exp (-|x - y|) *
          |(u y) ^ p.γ - (v y) ^ p.γ| := by
        apply integral_congr_ae
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
namespace LocallyUniformConverges
theorem tendstoLocallyUniformlyOn_univ
    {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : LocallyUniformConverges fs f) :
    TendstoLocallyUniformlyOn fs f atTop (Set.univ : Set ℝ) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x _hx
  let R : ℝ := |x| + 1
  have hR : 0 < R := by
    dsimp [R]
    nlinarith [abs_nonneg x]
  refine ⟨Metric.ball x 1, ?_, ?_⟩
  · simpa [nhdsWithin_univ] using Metric.ball_mem_nhds x zero_lt_one
  filter_upwards [h R hR ε hε] with n hn
  intro y hy
  have hy_dist : |y - x| < 1 := by
    simpa [Real.dist_eq] using hy
  have hy_abs_lt : |y| < R := by
    have htri : |y| ≤ |y - x| + |x| := by
      calc
        |y| = |(y - x) + x| := by ring_nf
        _ ≤ |y - x| + |x| := abs_add_le _ _
    calc
      |y| ≤ |y - x| + |x| := htri
      _ < 1 + |x| := by linarith
      _ = R := by ring
  have hyR : y ∈ Set.Icc (-R) R := abs_le.mp hy_abs_lt.le
  simpa [Real.dist_eq, abs_sub_comm] using hn y hyR
theorem add {fs gs : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : LocallyUniformConverges fs f)
    (hg : LocallyUniformConverges gs g) :
    LocallyUniformConverges (fun n x => fs n x + gs n x)
      (fun x => f x + g x) := by
  intro R hR ε hε
  have hε2 : 0 < ε / 2 := by linarith
  filter_upwards [hf R hR (ε / 2) hε2, hg R hR (ε / 2) hε2] with n hfn hgn
  intro x hx
  have hf' := hfn x hx
  have hg' := hgn x hx
  calc
    |(fs n x + gs n x) - (f x + g x)|
        = |(fs n x - f x) + (gs n x - g x)| := by ring_nf
    _ ≤ |fs n x - f x| + |gs n x - g x| := abs_add_le _ _
    _ < ε := by linarith
theorem neg {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : LocallyUniformConverges fs f) :
    LocallyUniformConverges (fun n x => -fs n x) (fun x => -f x) := by
  intro R hR ε hε
  filter_upwards [hf R hR ε hε] with n hn
  intro x hx
  calc
    |-fs n x - -f x| = |-(fs n x - f x)| := by ring_nf
    _ = |fs n x - f x| := abs_neg _
    _ < ε := hn x hx
theorem sub {fs gs : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : LocallyUniformConverges fs f)
    (hg : LocallyUniformConverges gs g) :
    LocallyUniformConverges (fun n x => fs n x - gs n x)
      (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg
theorem const_mul (a : ℝ) {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : LocallyUniformConverges fs f) :
    LocallyUniformConverges (fun n x => a * fs n x) (fun x => a * f x) := by
  intro R hR ε hε
  let δ : ℝ := ε / (|a| + 1)
  have hden : 0 < |a| + 1 := by nlinarith [abs_nonneg a]
  have hδ : 0 < δ := div_pos hε hden
  filter_upwards [hf R hR δ hδ] with n hn
  intro x hx
  have hsmall := hn x hx
  have hle : |a| * |fs n x - f x| ≤ |a| * δ :=
    mul_le_mul_of_nonneg_left hsmall.le (abs_nonneg a)
  have hlt : |a| * δ < (|a| + 1) * δ :=
    mul_lt_mul_of_pos_right (by linarith) hδ
  calc
    |a * fs n x - a * f x| = |a| * |fs n x - f x| := by
      rw [← mul_sub, abs_mul]
    _ < (|a| + 1) * δ := lt_of_le_of_lt hle hlt
    _ = ε := by
      unfold δ
      field_simp [ne_of_gt hden]
theorem const_sub {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (a : ℝ)
    (hf : LocallyUniformConverges fs f) :
    LocallyUniformConverges (fun n x => a - fs n x) (fun x => a - f x) := by
  have hconst : LocallyUniformConverges (fun _ x => a) (fun x => a) := by
    intro R hR ε hε
    exact Eventually.of_forall fun _ x _ => by simpa using hε
  exact hconst.sub hf
end LocallyUniformConverges
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
namespace LocallyBoundedOnCompacts
theorem const (a : ℝ) : LocallyBoundedOnCompacts (fun _ => a) := by
  intro R hR
  exact ⟨|a|, abs_nonneg a, fun _ _ => le_rfl⟩
theorem add {f g : ℝ → ℝ}
    (hf : LocallyBoundedOnCompacts f) (hg : LocallyBoundedOnCompacts g) :
    LocallyBoundedOnCompacts (fun x => f x + g x) := by
  intro R hR
  obtain ⟨Bf, hBf0, hBf⟩ := hf R hR
  obtain ⟨Bg, hBg0, hBg⟩ := hg R hR
  refine ⟨Bf + Bg, by linarith, ?_⟩
  intro x hx
  calc
    |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ Bf + Bg := add_le_add (hBf x hx) (hBg x hx)
theorem neg {f : ℝ → ℝ} (hf : LocallyBoundedOnCompacts f) :
    LocallyBoundedOnCompacts (fun x => -f x) := by
  intro R hR
  obtain ⟨B, hB0, hB⟩ := hf R hR
  exact ⟨B, hB0, fun x hx => by simpa using hB x hx⟩
theorem sub {f g : ℝ → ℝ}
    (hf : LocallyBoundedOnCompacts f) (hg : LocallyBoundedOnCompacts g) :
    LocallyBoundedOnCompacts (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg
theorem const_mul (a : ℝ) {f : ℝ → ℝ}
    (hf : LocallyBoundedOnCompacts f) :
    LocallyBoundedOnCompacts (fun x => a * f x) := by
  intro R hR
  obtain ⟨B, hB0, hB⟩ := hf R hR
  refine ⟨|a| * B, mul_nonneg (abs_nonneg a) hB0, ?_⟩
  intro x hx
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hB x hx) (abs_nonneg a)
theorem mul {f g : ℝ → ℝ}
    (hf : LocallyBoundedOnCompacts f) (hg : LocallyBoundedOnCompacts g) :
    LocallyBoundedOnCompacts (fun x => f x * g x) := by
  intro R hR
  obtain ⟨Bf, hBf0, hBf⟩ := hf R hR
  obtain ⟨Bg, hBg0, hBg⟩ := hg R hR
  refine ⟨Bf * Bg, mul_nonneg hBf0 hBg0, ?_⟩
  intro x hx
  rw [abs_mul]
  exact mul_le_mul (hBf x hx) (hBg x hx) (abs_nonneg _) hBf0
theorem const_sub (a : ℝ) {f : ℝ → ℝ}
    (hf : LocallyBoundedOnCompacts f) :
    LocallyBoundedOnCompacts (fun x => a - f x) := by
  exact (LocallyBoundedOnCompacts.const a).sub hf
end LocallyBoundedOnCompacts
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
namespace LocallyUniformConverges
theorem mul {fs gs : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : LocallyUniformConverges fs f)
    (hg : LocallyUniformConverges gs g)
    (hfb : LocallyBoundedOnCompacts f)
    (hgb : LocallyBoundedOnCompacts g) :
    LocallyUniformConverges (fun n x => fs n x * gs n x)
      (fun x => f x * g x) := by
  intro R hR ε hε
  obtain ⟨Bf, hBf0, hBf⟩ := hfb R hR
  obtain ⟨Bg, hBg0, hBg⟩ := hgb R hR
  let δ : ℝ := ε / (2 * (Bg + Bf + 1))
  have hden : 0 < 2 * (Bg + Bf + 1) := by nlinarith
  have hδ : 0 < δ := div_pos hε hden
  filter_upwards [hf R hR δ hδ, hg R hR δ hδ, hg R hR 1 zero_lt_one]
    with n hfn hgn hg1
  intro x hx
  have hfsmall := hfn x hx
  have hgsmall := hgn x hx
  have hgsmall1 := hg1 x hx
  have hgs_bound : |gs n x| ≤ Bg + 1 := by
    calc
      |gs n x| = |g x + (gs n x - g x)| := by ring_nf
      _ ≤ |g x| + |gs n x - g x| := abs_add_le _ _
      _ ≤ Bg + 1 := by linarith [hBg x hx, hgsmall1.le]
  have hmain :
      |fs n x * gs n x - f x * g x|
        ≤ |fs n x - f x| * |gs n x| + |f x| * |gs n x - g x| := by
    calc
      |fs n x * gs n x - f x * g x|
          = |(fs n x - f x) * gs n x + f x * (gs n x - g x)| := by ring_nf
      _ ≤ |(fs n x - f x) * gs n x| + |f x * (gs n x - g x)| :=
        abs_add_le _ _
      _ = |fs n x - f x| * |gs n x| + |f x| * |gs n x - g x| := by
        rw [abs_mul, abs_mul]
  have hterm₁ :
      |fs n x - f x| * |gs n x| ≤ δ * (Bg + 1) :=
    mul_le_mul hfsmall.le hgs_bound (abs_nonneg _) hδ.le
  have hterm₂ : |f x| * |gs n x - g x| ≤ Bf * δ :=
    mul_le_mul (hBf x hx) hgsmall.le (abs_nonneg _) hBf0
  have hsum :
      δ * (Bg + 1) + Bf * δ ≤ δ * (Bg + Bf + 1) := by
    ring_nf
    exact le_rfl
  calc
    |fs n x * gs n x - f x * g x|
        ≤ |fs n x - f x| * |gs n x| + |f x| * |gs n x - g x| := hmain
    _ ≤ δ * (Bg + 1) + Bf * δ := add_le_add hterm₁ hterm₂
    _ ≤ δ * (Bg + Bf + 1) := hsum
    _ < ε := by
      unfold δ
      have hpos : 0 < Bg + Bf + 1 := by nlinarith
      field_simp [ne_of_gt hden]
      nlinarith
end LocallyUniformConverges
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem paperWaveOperator_eq_terms
    (p : CMParams) (c : ℝ) (u W : ℝ → ℝ) :
    paperWaveOperator p c u W =
      fun x =>
        paperWaveD2Term W x + paperWaveDriftTerm c W x
          + paperWaveChemTerm p u W x + paperWaveReactionTerm p u W x := by
  funext x
  unfold paperWaveOperator paperWaveD2Term paperWaveDriftTerm
    paperWaveChemTerm paperWaveChemCore paperWaveReactionTerm
    paperWaveReactionBracket
  ring_nf
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
namespace LocallyBoundedOnCompacts
theorem of_global_bound {f : ℝ → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ x, |f x| ≤ B) :
    LocallyBoundedOnCompacts f := by
  intro R hR
  exact ⟨B, hB0, fun x _ => hB x⟩
end LocallyBoundedOnCompacts
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
namespace LocallyUniformConverges
theorem rpow_of_nonneg_le
    {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a M : ℝ}
    (ha : 0 ≤ a) (_hM : 0 ≤ M)
    (h : LocallyUniformConverges fs f)
    (hfs0 : ∀ n x, 0 ≤ fs n x) (hfsM : ∀ n x, fs n x ≤ M)
    (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M) :
    LocallyUniformConverges
      (fun n x => (fs n x) ^ a) (fun x => (f x) ^ a) := by
  intro R hR ε hε
  have hcont : Continuous (fun s : ℝ => s ^ a) :=
    Real.continuous_rpow_const ha
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Set.Icc (0 : ℝ) M) hcont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδpow⟩ := huc ε hε
  filter_upwards [h R hR δ hδ] with n hn
  intro x hx
  have hfs_mem : fs n x ∈ Set.Icc (0 : ℝ) M :=
    ⟨hfs0 n x, hfsM n x⟩
  have hf_mem : f x ∈ Set.Icc (0 : ℝ) M :=
    ⟨hf0 x, hfM x⟩
  have hdist : dist (fs n x) (f x) < δ := by
    simpa [Real.dist_eq] using hn x hx
  have hpow := hδpow (fs n x) hfs_mem (f x) hf_mem hdist
  simpa [Real.dist_eq] using hpow
end LocallyUniformConverges
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem paperStepRBoundFromLambda_nonneg
    {c lam Λ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) :
    0 ≤ paperStepRBoundFromLambda c lam Λ := by
  unfold paperStepRBoundFromLambda
  have hD : 0 < 2 * (greenDelta c lam)⁻¹ :=
    mul_pos (by norm_num) (inv_pos.mpr (greenDelta_pos (c := c) hlam))
  exact div_nonneg hΛ hD.le
theorem paperStepC2Bound_nonneg
    {c lam M Λ : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) :
    0 ≤ paperStepC2Bound c lam M Λ := by
  unfold paperStepC2Bound
  have hR := paperStepRBoundFromLambda_nonneg (c := c) (lam := lam) hlam hΛ
  have hc : 0 ≤ |c| * Λ := mul_nonneg (abs_nonneg c) hΛ
  have hl : 0 ≤ |lam| * M := mul_nonneg (abs_nonneg lam) hM
  linarith
theorem paperStep_R_abs_le_from_lambda
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (hlam : 0 < lam)
    (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    ∀ y, |ha.R y| ≤ paperStepRBoundFromLambda c lam Λ := by
  obtain ⟨B, hB, hΛeq⟩ := ha.R_bound
  let D : ℝ := 2 * (greenDelta c lam)⁻¹
  have hDpos : 0 < D := by
    dsimp [D]
    exact mul_pos (by norm_num) (inv_pos.mpr (greenDelta_pos (c := c) hlam))
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have hBeq : B = Λ / D := by
    rw [eq_div_iff hDne]
    rw [hΛeq]
    ring
  intro y
  simpa [paperStepRBoundFromLambda, D, hBeq] using hB y
theorem paperStep_hasDerivAt_value
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    ∀ x, HasDerivAt W (deriv W x) x := by
  intro x
  have hgc := greenConv_hasDerivAt
    (c := c) (lam := lam) ha.R_cont ha.R_hi ha.R_lo x
  rw [ha.green_repr]
  simpa [hgc.deriv] using hgc
theorem paperStep_hasDerivAt_deriv
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    ∀ x,
      HasDerivAt (fun y => deriv W y) (iteratedDeriv 2 W x) x := by
  intro x
  have hderiv_fun :
      (fun y => deriv W y) = fun y => greenConvDeriv c lam ha.R y := by
    funext y
    have hgc := greenConv_hasDerivAt
      (c := c) (lam := lam) ha.R_cont ha.R_hi ha.R_lo y
    have hrepr := congrArg (fun f : ℝ → ℝ => deriv f y) ha.green_repr
    have hrepr' : deriv W y = deriv (fun x => greenConv c lam ha.R x) y := by
      simpa using hrepr
    rw [hrepr', hgc.deriv]
  have hgc2 := greenConvDeriv_hasDerivAt
    (c := c) (lam := lam) ha.R_cont ha.R_hi ha.R_lo x
  have hiter : iteratedDeriv 2 W x = greenConvDeriv2 c lam ha.R x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    change deriv (fun y => deriv W y) x = greenConvDeriv2 c lam ha.R x
    rw [hderiv_fun]
    exact hgc2.deriv
  rw [hderiv_fun, hiter]
  exact hgc2
theorem paperStep_second_deriv_le
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (hlam : 0 < lam) (_hM : 0 ≤ M) (_hΛ : 0 ≤ Λ)
    (hW : ∀ x, |W x| ≤ M)
    (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    ∀ x, |iteratedDeriv 2 W x| ≤ paperStepC2Bound c lam M Λ := by
  intro x
  have hEq := paperStep_iteratedDeriv_two_eq (c := c) (lam := lam) hlam ha x
  have hR := paperStep_R_abs_le_from_lambda (c := c) (lam := lam) hlam ha x
  have hD := paperStep_deriv_le (c := c) (lam := lam) hlam ha x
  have hDmul : |c| * |deriv W x| ≤ |c| * Λ :=
    mul_le_mul_of_nonneg_left hD (abs_nonneg c)
  have hWmul : |lam| * |W x| ≤ |lam| * M :=
    mul_le_mul_of_nonneg_left (hW x) (abs_nonneg lam)
  rw [hEq]
  have htri₁ :
      |-ha.R x - c * deriv W x + lam * W x|
        ≤ |-ha.R x - c * deriv W x| + |lam * W x| :=
    abs_add_le _ _
  have htri₂ :
      |-ha.R x - c * deriv W x| ≤ |-ha.R x| + |-(c * deriv W x)| :=
    abs_add_le _ _
  calc
    |-ha.R x - c * deriv W x + lam * W x|
        ≤ |-ha.R x - c * deriv W x| + |lam * W x| := htri₁
    _ ≤ (|-ha.R x| + |-(c * deriv W x)|) + |lam * W x| := by
      exact add_le_add htri₂ le_rfl
    _ = |ha.R x| + |c| * |deriv W x| + |lam| * |W x| := by
      rw [abs_neg, abs_neg, abs_mul, abs_mul]
    _ ≤ paperStepC2Bound c lam M Λ := by
      unfold paperStepC2Bound
      linarith
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem frozenEllipticDependence_of_nonneg_le
    (p : CMParams) {M : ℝ} (hM : 0 ≤ M)
    {seq : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (hsn_cunif : ∀ n, IsCUnifBdd (seq n))
    (hsn_nn : ∀ n x, 0 ≤ seq n x) (hsn_le : ∀ n x, seq n x ≤ M)
    (hu_cunif : IsCUnifBdd u) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_le : ∀ x, u x ≤ M)
    (hconv : LocallyUniformConverges seq u) :
    LocallyUniformConverges (fun n => frozenElliptic p (seq n))
      (frozenElliptic p u) := by
  set L := rpowLip p.γ M
  have hL0 : 0 ≤ L := rpowLip_nonneg p.hγ hM
  intro R hR ε hε
  set K : ℝ := 2 * M ^ p.γ * Real.exp R
  have hexp0 : Tendsto (fun R' : ℝ => Real.exp (-R')) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have htail_small : ∀ᶠ R' : ℝ in atTop,
      K * Real.exp (-R') < ε / 2 := by
    have hKtail : Tendsto (fun R' : ℝ => K * Real.exp (-R')) atTop (𝓝 0) := by
      simpa using hexp0.const_mul K
    exact hKtail.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨R', htailR', hRR'⟩ :=
    (htail_small.and (eventually_ge_atTop R)).exists
  have hR'0 : 0 < R' := lt_of_lt_of_le hR hRR'
  have hLp1 : 0 < L + 1 := by linarith
  let s0 : ℝ := ε / (2 * (L + 1))
  have hs0 : 0 < s0 := by dsimp [s0]; positivity
  filter_upwards [hconv R' hR'0 s0 hs0] with n hn
  intro x hx
  have hs_bd : ∀ y ∈ Set.Icc (-R') R', |seq n y - u y| ≤ s0 :=
    fun y hy => (hn y hy).le
  have habs := frozenElliptic_diff_abs_le p
    (hsn_cunif n) (hsn_nn n) hu_cunif hu_nn x
  have hsplit := deriv_diff_integral_split_le p
    (M := M) (R := R) (R' := R') (s := s0)
    hM (hsn_nn n) (hsn_le n) hu_nn hu_le hs_bd hR hRR' hx
    (hsn_cunif n) hu_cunif
  have hchain :
      |frozenElliptic p (seq n) x - frozenElliptic p u x| ≤
        L * s0 + K * Real.exp (-R') := by
    refine le_trans habs ?_
    have h2 := mul_le_mul_of_nonneg_left hsplit
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc
      1 / 2 * ∫ y, Real.exp (-|x - y|) *
            |(seq n y) ^ p.γ - (u y) ^ p.γ| ≤
          1 / 2 * (2 * (rpowLip p.γ M * s0) +
            4 * (M ^ p.γ * (Real.exp R * Real.exp (-R')))) := h2
      _ = L * s0 + K * Real.exp (-R') := by dsimp [L, K]; ring
  have hinner_le : L * s0 ≤ ε / 2 := by
    have hstep : L * s0 ≤ (L + 1) * s0 :=
      mul_le_mul_of_nonneg_right (by linarith) hs0.le
    have heq : (L + 1) * s0 = ε / 2 := by
      dsimp [s0]
      field_simp [ne_of_gt hLp1]
    linarith
  calc
    |frozenElliptic p (seq n) x - frozenElliptic p u x| ≤
        L * s0 + K * Real.exp (-R') := hchain
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring
theorem frozenEllipticDerivDependence_of_nonneg_le
    (p : CMParams) {M : ℝ} (hM : 0 ≤ M)
    {seq : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (hsn_cunif : ∀ n, IsCUnifBdd (seq n))
    (hsn_nn : ∀ n x, 0 ≤ seq n x) (hsn_le : ∀ n x, seq n x ≤ M)
    (hu_cunif : IsCUnifBdd u) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_le : ∀ x, u x ≤ M)
    (hconv : LocallyUniformConverges seq u) :
    LocallyUniformConverges
      (fun n x => deriv (frozenElliptic p (seq n)) x)
      (fun x => deriv (frozenElliptic p u) x) := by
  set L := rpowLip p.γ M
  have hL0 : 0 ≤ L := rpowLip_nonneg p.hγ hM
  intro R hR ε hε
  set K : ℝ := 2 * M ^ p.γ * Real.exp R
  have hexp0 : Tendsto (fun R' : ℝ => Real.exp (-R')) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have htail_small : ∀ᶠ R' : ℝ in atTop,
      K * Real.exp (-R') < ε / 2 := by
    have hKtail : Tendsto (fun R' : ℝ => K * Real.exp (-R')) atTop (𝓝 0) := by
      simpa using hexp0.const_mul K
    exact hKtail.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨R', htailR', hRR'⟩ :=
    (htail_small.and (eventually_ge_atTop R)).exists
  have hR'0 : 0 < R' := lt_of_lt_of_le hR hRR'
  have hLp1 : 0 < L + 1 := by linarith
  let s0 : ℝ := ε / (2 * (L + 1))
  have hs0 : 0 < s0 := by dsimp [s0]; positivity
  filter_upwards [hconv R' hR'0 s0 hs0] with n hn
  intro x hx
  have hs_bd : ∀ y ∈ Set.Icc (-R') R', |seq n y - u y| ≤ s0 :=
    fun y hy => (hn y hy).le
  have habs := frozenElliptic_deriv_diff_abs_le p
    (hsn_cunif n) (hsn_nn n) hu_cunif hu_nn x
  have hsplit := deriv_diff_integral_split_le p
    (M := M) (R := R) (R' := R') (s := s0)
    hM (hsn_nn n) (hsn_le n) hu_nn hu_le hs_bd hR hRR' hx
    (hsn_cunif n) hu_cunif
  have hchain :
      |deriv (frozenElliptic p (seq n)) x - deriv (frozenElliptic p u) x| ≤
        L * s0 + K * Real.exp (-R') := by
    refine le_trans habs ?_
    have h2 : (1 : ℝ) / 2 * (∫ y, Real.exp (-|x - y|) *
        |(seq n y) ^ p.γ - (u y) ^ p.γ|) ≤
      1 / 2 * (2 * (L * s0) +
        4 * (M ^ p.γ * (Real.exp R * Real.exp (-R')))) :=
      mul_le_mul_of_nonneg_left hsplit (by norm_num)
    refine le_trans h2 (le_of_eq ?_)
    dsimp [K]
    ring
  have hinner_le : L * s0 ≤ ε / 2 := by
    have hstep : L * s0 ≤ (L + 1) * s0 :=
      mul_le_mul_of_nonneg_right (by linarith) hs0.le
    have heq : (L + 1) * s0 = ε / 2 := by
      dsimp [s0]
      field_simp [ne_of_gt hLp1]
    linarith
  calc
    |deriv (frozenElliptic p (seq n)) x - deriv (frozenElliptic p u) x| ≤
        L * s0 + K * Real.exp (-R') := hchain
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
@[simp] theorem paperPositiveSelfStepMap_eq
    {p : CMParams} {c D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c (kappa c)
      (positiveBranchTailCap p c) (MChi p))
    (s : Paper1PositiveLocalStepScalarData p c D) {u : ℝ → ℝ}
    (hu : InLowerPinnedC1UniformModulusWaveTrap (kappa c) (MChi p)
      (paperPositiveSelfStepModulus s)
      (lowerBarrierPlateau (kappa c) (positiveBranchTailCap p c) D) u) :
    paperPositiveSelfStepMap hcond s u =
      (paperPositiveSelfStepData hcond s hu).fixed.W := by
  simp [paperPositiveSelfStepMap, hu]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
theorem frozenElliptic_deriv_comp_add_const
    (p : CMParams) {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hU0 : ∀ x, 0 ≤ U x) (a x : ℝ) :
    deriv (frozenElliptic p (fun y => U (y + a))) x =
      deriv (frozenElliptic p U) (x + a) := by
  rw [frozenElliptic_comp_add_const_fun p hU hU0 a]
  exact deriv_comp_add_const (frozenElliptic p U) a x
/-- Translation covariance of the expanded diagonal paper operator. -/
theorem paperWaveOperator_self_comp_add_const
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hU0 : ∀ x, 0 ≤ U x) (a x : ℝ) :
    paperWaveOperator p c (fun y => U (y + a)) (fun y => U (y + a)) x =
      paperWaveOperator p c U U (x + a) := by
  unfold paperWaveOperator
  simp only
  rw [congrFun (iteratedDeriv_comp_add_const 2 U a) x,
    deriv_comp_add_const U a x,
    frozenElliptic_comp_add_const p hU hU0 a x,
    frozenElliptic_deriv_comp_add_const p hU hU0 a x]
/-- The positive plateau pin makes every left translation cluster uniformly
positive by the same explicit constant. -/
theorem lowerPinned_leftTranslationCluster_lower
    {κ κtilde D : ℝ} {U W : ℝ → ℝ} {a : ℕ → ℝ}
    (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D)
    (hlower : ∀ x, lowerBarrierPlateau κ κtilde D x ≤ U x)
    (ha : ∀ n, a n < -(n : ℝ))
    (hconv : LocallyUniformConverges (fun n x => U (x + a n)) W) :
    ∀ x, lowerBarrierRaw κ κtilde D
        (lowerBarrierXPlus κ κtilde D) ≤ W x := by
  intro x
  let d := lowerBarrierRaw κ κtilde D
    (lowerBarrierXPlus κ κtilde D)
  have hpos : 0 < d := lowerBarrierRaw_pos_at_xplus hκ hgap hD
  obtain ⟨N, hN⟩ := exists_nat_gt (x - lowerBarrierXPlus κ κtilde D)
  have hev : ∀ᶠ n : ℕ in atTop, d ≤ U (x + a n) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hxleft : x + a n ≤ lowerBarrierXPlus κ κtilde D := by
      have han := ha n
      have hN' : x - lowerBarrierXPlus κ κtilde D < (N : ℝ) := hN
      linarith
    simpa [d, lowerBarrierPlateau_eq_const_of_le hxleft] using
      hlower (x + a n)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (hconv.tendsto_at x) hev
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Set Topology Real
open Chemotaxis

theorem solution
    (p : CMParams) {c lam κ M κtilde D Λ : ℝ} {U : ℝ → ℝ}
    (hM : 0 < M) (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D)
    (hU : InLowerPinnedC1UniformModulusWaveTrap κ M
      (max 1 Λ) (lowerBarrierPlateau κ κtilde D) U)
    (A : PaperStepAnalytic p c lam M κ Λ U U U)
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ)
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0)
    {a : ℕ → ℝ} (ha : ∀ n, a n < -(n : ℝ)) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∃ W,
      LocallyUniformConverges (fun n x => U (x + a (sub n))) W ∧
      IsCUnifBdd W ∧ (∀ x, 0 ≤ W x) ∧ (∀ x, W x ≤ M) ∧
      (∀ x, lowerBarrierRaw κ κtilde D
        (lowerBarrierXPlus κ κtilde D) ≤ W x) ∧
      ContDiff ℝ 2 W ∧
      (∀ x, frozenWaveOperator p c W W x = 0) := by
  let us : ℕ → ℝ → ℝ := fun n x => U (x + a n)
  let Q : ℝ := max M (max 1 Λ)
  have hQ0 : 0 ≤ Q := le_trans hM.le (le_max_left M (max 1 Λ))
  have husLip : ∀ n x y, |us n x - us n y| ≤ Q * |x - y| := by
    intro n x y
    calc
      |us n x - us n y| ≤ max 1 Λ * |(x + a n) - (y + a n)| :=
        hU.modulus (x + a n) (y + a n)
      _ = max 1 Λ * |x - y| := by congr 2; ring
      _ ≤ Q * |x - y| := mul_le_mul_of_nonneg_right
        (le_max_right M (max 1 Λ)) (abs_nonneg _)
  have husBdd : ∀ n x, |us n x| ≤ Q := by
    intro n x
    rw [abs_of_nonneg (hU.bare.nonneg (x + a n))]
    exact (hU.bare.le_M (x + a n)).trans (le_max_left M (max 1 Λ))
  obtain ⟨sub₁, hsub₁, W, hpoint, hWQ⟩ :=
    helly_pointwise_selection Q us husLip husBdd
  have hval₁ : LocallyUniformConverges (fun n => us (sub₁ n)) W :=
    locallyUniform_of_helly_pointwise hQ0 hpoint husLip hWQ
  have hW0 : ∀ x, 0 ≤ W x := fun x =>
    hval₁.nonneg_of_forall_nonneg
      (fun n => hU.bare.nonneg (x + a (sub₁ n)))
  have hWM : ∀ x, W x ≤ M := fun x =>
    hval₁.le_of_forall_le (fun n => hU.bare.le_M (x + a (sub₁ n)))
  have hWcont : Continuous W := continuous_of_locallyUniform
    (fun n => (isCUnifBdd_comp_add_const hU.bare.cunif_bdd
      (a (sub₁ n))).1) hval₁
  have hWbdd : IsCUnifBdd W := by
    refine ⟨hWcont, ⟨M, fun x => ?_⟩⟩
    rw [abs_of_nonneg (hW0 x)]
    exact hWM x
  let C2 : ℝ := paperStepC2Bound c lam M Λ
  have hC20 : 0 ≤ C2 := paperStepC2Bound_nonneg hlam hM.le hΛ
  let ds : ℕ → ℝ → ℝ := fun n x => deriv U (x + a (sub₁ n))
  have hdsHas : ∀ n x,
      HasDerivAt (ds n) (iteratedDeriv 2 U (x + a (sub₁ n))) x := by
    intro n x
    refine ((paperStep_hasDerivAt_deriv A (x + a (sub₁ n))).comp x
      ((hasDerivAt_id x).add_const (a (sub₁ n)))).congr_deriv ?_
    simp only [mul_one]
  have hdsBound : ∀ n x, |ds n x| ≤ Λ := by
    intro n x
    exact paperStep_deriv_le hlam A (x + a (sub₁ n))
  have hddsBound : ∀ n x,
      |iteratedDeriv 2 U (x + a (sub₁ n))| ≤ C2 := by
    intro n x
    exact paperStep_second_deriv_le hlam hM.le hΛ
      (fun y => by
        rw [abs_of_nonneg (hU.bare.nonneg y)]
        exact hU.bare.le_M y) A (x + a (sub₁ n))
  have hdsLip : ∀ n x y, |ds n x - ds n y| ≤ C2 * |x - y| := by
    intro n x y
    have hlip : LipschitzWith (Real.toNNReal C2) (ds n) :=
      crossImplicitStep_lipschitz hC20
        (fun z => (hdsHas n z).differentiableAt)
        (fun z => by rw [(hdsHas n z).deriv]; exact hddsBound n z)
    have hdxy := hlip.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hC20] at hdxy
    exact hdxy
  let Qd : ℝ := max Λ C2
  have hQd0 : 0 ≤ Qd := le_trans hΛ (le_max_left Λ C2)
  have hdsLipQ : ∀ n x y, |ds n x - ds n y| ≤ Qd * |x - y| := by
    intro n x y
    exact (hdsLip n x y).trans (mul_le_mul_of_nonneg_right
      (le_max_right Λ C2) (abs_nonneg _))
  have hdsBddQ : ∀ n x, |ds n x| ≤ Qd := fun n x =>
    (hdsBound n x).trans (le_max_left Λ C2)
  obtain ⟨sub₂, hsub₂, P, hdpoint, hPQ⟩ :=
    helly_pointwise_selection Qd ds hdsLipQ hdsBddQ
  have hderiv : LocallyUniformConverges (fun n => ds (sub₂ n)) P :=
    locallyUniform_of_helly_pointwise hQd0 hdpoint hdsLipQ hPQ
  let sub : ℕ → ℕ := sub₁ ∘ sub₂
  have hsub : StrictMono sub := hsub₁.comp hsub₂
  let vs : ℕ → ℝ → ℝ := fun n => us (sub n)
  let dvs : ℕ → ℝ → ℝ := fun n => ds (sub₂ n)
  have hval : LocallyUniformConverges vs W := by
    simpa [vs, sub, Function.comp_apply] using hval₁.comp_strictMono hsub₂
  have hdval : LocallyUniformConverges dvs P := by simpa [dvs] using hderiv
  have hvsHas : ∀ n x, HasDerivAt (vs n) (dvs n x) x := by
    intro n x
    dsimp [vs, dvs, us, ds, sub]
    refine ((paperStep_hasDerivAt_value A (x + a (sub₁ (sub₂ n)))).comp x
      ((hasDerivAt_id x).add_const (a (sub₁ (sub₂ n))))).congr_deriv ?_
    simp only [mul_one]
  have hWhas : ∀ x, HasDerivAt W (P x) x := by
    intro x
    exact hasDerivAt_of_tendstoLocallyUniformlyOn
      (𝕜 := ℝ) (l := atTop) (s := (Set.univ : Set ℝ))
      (f := vs) (g := W) (f' := dvs) (g' := P)
      isOpen_univ hdval.tendstoLocallyUniformlyOn_univ
      (Eventually.of_forall fun n y _ => hvsHas n y)
      (fun y _ => hval.tendsto_at y) (Set.mem_univ x)
  have hWderiv : deriv W = P := by
    funext x
    exact (hWhas x).deriv
  have hvsDeriv : ∀ n, deriv (vs n) = dvs n := by
    intro n
    funext x
    dsimp [vs, dvs, us, ds, sub]
    exact deriv_comp_add_const U (a (sub₁ (sub₂ n))) x
  have hvsC : ∀ n, IsCUnifBdd (vs n) := fun n =>
    isCUnifBdd_comp_add_const hU.bare.cunif_bdd (a (sub n))
  have hvs0 : ∀ n x, 0 ≤ vs n x := fun n x =>
    hU.bare.nonneg (x + a (sub n))
  have hvsM : ∀ n x, vs n x ≤ M := fun n x =>
    hU.bare.le_M (x + a (sub n))
  have hV : LocallyUniformConverges
      (fun n => frozenElliptic p (vs n)) (frozenElliptic p W) :=
    frozenEllipticDependence_of_nonneg_le p hM.le hvsC hvs0 hvsM
      hWbdd hW0 hWM hval
  have hVd : LocallyUniformConverges
      (fun n x => deriv (frozenElliptic p (vs n)) x)
      (fun x => deriv (frozenElliptic p W) x) :=
    frozenEllipticDerivDependence_of_nonneg_le p hM.le hvsC hvs0 hvsM
      hWbdd hW0 hWM hval
  have hPbound : ∀ x, |P x| ≤ Qd := fun x =>
    le_of_tendsto (hdval.tendsto_at x).abs
      (Eventually.of_forall fun n => hdsBddQ (sub₂ n) x)
  have hbW : LocallyBoundedOnCompacts W :=
    LocallyBoundedOnCompacts.of_global_bound hM.le (fun x => by
      rw [abs_of_nonneg (hW0 x)]; exact hWM x)
  have hbP : LocallyBoundedOnCompacts P :=
    LocallyBoundedOnCompacts.of_global_bound hQd0 hPbound
  have hMγ0 : 0 ≤ M ^ p.γ := Real.rpow_nonneg hM.le _
  have hVbound : ∀ x, |frozenElliptic p W x| ≤ M ^ p.γ := by
    intro x
    rw [abs_of_nonneg (frozenElliptic_nonneg p hW0 x)]
    exact frozenElliptic_le_of_rpow_le p hMγ0 hWcont hW0
      (fun y => Real.rpow_le_rpow (hW0 y) (hWM y)
        (le_trans zero_le_one p.hγ)) x
  have hVdbound : ∀ x, |deriv (frozenElliptic p W) x| ≤ M ^ p.γ := fun x =>
    (frozenElliptic_deriv_abs_le p hWbdd hW0 x).trans
      (by simpa [abs_of_nonneg (frozenElliptic_nonneg p hW0 x)] using hVbound x)
  have hbV := LocallyBoundedOnCompacts.of_global_bound hMγ0 hVbound
  have hbVd := LocallyBoundedOnCompacts.of_global_bound hMγ0 hVdbound
  have hm10 : 0 ≤ p.m - 1 := by linarith [p.hm]
  have hpowM1 : LocallyUniformConverges
      (fun n x => (vs n x) ^ (p.m - 1))
      (fun x => (W x) ^ (p.m - 1)) :=
    hval.rpow_of_nonneg_le hm10 hM.le hvs0 hvsM hW0 hWM
  have hpowA : LocallyUniformConverges
      (fun n x => (vs n x) ^ p.α) (fun x => (W x) ^ p.α) :=
    hval.rpow_of_nonneg_le (le_trans zero_le_one p.hα) hM.le
      hvs0 hvsM hW0 hWM
  have hpowMG : LocallyUniformConverges
      (fun n x => (vs n x) ^ (p.m + p.γ - 1))
      (fun x => (W x) ^ (p.m + p.γ - 1)) :=
    hval.rpow_of_nonneg_le (by linarith [p.hm, p.hγ]) hM.le
      hvs0 hvsM hW0 hWM
  have hMpow0 : 0 ≤ M ^ (p.m - 1) := Real.rpow_nonneg hM.le _
  have hpowBound : ∀ x, |(W x) ^ (p.m - 1)| ≤ M ^ (p.m - 1) := by
    intro x
    rw [abs_of_nonneg (Real.rpow_nonneg (hW0 x) _)]
    exact Real.rpow_le_rpow (hW0 x) (hWM x) hm10
  have hbPow := LocallyBoundedOnCompacts.of_global_bound hMpow0 hpowBound
  have hpowVd := hpowM1.mul hVd hbPow hbVd
  have hbPowVd := hbPow.mul hbVd
  have hchemCore := hpowVd.mul hdval hbPowVd hbP
  have hchem : LocallyUniformConverges
      (fun n => paperWaveChemTerm p (vs n) (vs n))
      (paperWaveChemTerm p W W) := by
    have hseq : (fun n => paperWaveChemTerm p (vs n) (vs n)) =
        fun n x => (-p.χ * p.m) *
          (((vs n x) ^ (p.m - 1) *
            deriv (frozenElliptic p (vs n)) x) * dvs n x) := by
      funext n x
      unfold paperWaveChemTerm paperWaveChemCore
      rw [congrFun (hvsDeriv n) x]
      ring
    have hlim : paperWaveChemTerm p W W = fun x =>
        (-p.χ * p.m) * (((W x) ^ (p.m - 1) *
          deriv (frozenElliptic p W) x) * P x) := by
      funext x
      unfold paperWaveChemTerm paperWaveChemCore
      rw [congrFun hWderiv x]
      ring
    rw [hseq, hlim]
    simpa [mul_assoc] using hchemCore.const_mul (-p.χ * p.m)
  have hpowV := hpowM1.mul hV hbPow hbV
  have hbPowV := hbPow.mul hbV
  have hleft := (hpowV.const_mul p.χ).const_sub 1
  have hright := hpowA.sub (hpowMG.const_mul p.χ)
  have hbracket : LocallyUniformConverges
      (fun n => paperWaveReactionBracket p (vs n) (vs n))
      (paperWaveReactionBracket p W W) := by
    have hsimpa := hleft.sub hright
    exact hsimpa
  have hbLeft := (hbPowV.const_mul p.χ).const_sub 1
  have hMα0 : 0 ≤ M ^ p.α := Real.rpow_nonneg hM.le _
  have hMmg0 : 0 ≤ M ^ (p.m + p.γ - 1) := Real.rpow_nonneg hM.le _
  have hbA := LocallyBoundedOnCompacts.of_global_bound hMα0 (fun x => by
    rw [abs_of_nonneg (Real.rpow_nonneg (hW0 x) _)]
    exact Real.rpow_le_rpow (hW0 x) (hWM x) (le_trans zero_le_one p.hα))
  have hbMG := LocallyBoundedOnCompacts.of_global_bound hMmg0 (fun x => by
    rw [abs_of_nonneg (Real.rpow_nonneg (hW0 x) _)]
    exact Real.rpow_le_rpow (hW0 x) (hWM x) (by linarith [p.hm, p.hγ]))
  have hbRight := hbA.sub (hbMG.const_mul p.χ)
  have hbBracket := hbLeft.sub hbRight
  have hreaction : LocallyUniformConverges
      (fun n => paperWaveReactionTerm p (vs n) (vs n))
      (paperWaveReactionTerm p W W) := by
    have hsimpa := hval.mul hbracket hbW hbBracket
    exact hsimpa
  have hdrift : LocallyUniformConverges
      (fun n => paperWaveDriftTerm c (vs n))
      (paperWaveDriftTerm c W) := by
    have hseq : (fun n => paperWaveDriftTerm c (vs n)) =
        fun n x => c * dvs n x := by
      funext n x
      unfold paperWaveDriftTerm
      rw [congrFun (hvsDeriv n) x]
    have hlim : paperWaveDriftTerm c W = fun x => c * P x := by
      funext x
      unfold paperWaveDriftTerm
      rw [congrFun hWderiv x]
    rw [hseq, hlim]
    exact hdval.const_mul c
  let lower : ℕ → ℝ → ℝ := fun n x =>
    paperWaveDriftTerm c (vs n) x + paperWaveChemTerm p (vs n) (vs n) x +
      paperWaveReactionTerm p (vs n) (vs n) x
  let lowerLim : ℝ → ℝ := fun x =>
    paperWaveDriftTerm c W x + paperWaveChemTerm p W W x +
      paperWaveReactionTerm p W W x
  have hlowerConv : LocallyUniformConverges lower lowerLim := by
    simpa [lower, lowerLim, add_assoc] using (hdrift.add hchem).add hreaction
  let rhs : ℕ → ℝ → ℝ := fun n x => -lower n x
  let rhsLim : ℝ → ℝ := fun x => -lowerLim x
  have hrhs : LocallyUniformConverges rhs rhsLim := by
    simpa [rhs, rhsLim] using hlowerConv.neg
  have hpaperU : ∀ x, paperWaveOperator p c U U x = 0 := by
    intro x
    rw [paperWaveOperator_eq_frozenWaveOperator_at_fixed_point p x
      hU.bare.cunif_bdd hU.bare.nonneg
      (paperStep_hasDerivAt_value A x).differentiableAt
      (frozenElliptic_deriv_differentiableAt p hU.bare.cunif_bdd
        hU.bare.nonneg x)
      ((paperStep_hasDerivAt_value A x).rpow_const (Or.inr p.hm)).differentiableAt]
    exact hstat x
  have hpaperVs : ∀ n x, paperWaveOperator p c (vs n) (vs n) x = 0 := by
    intro n x
    dsimp [vs, us, sub]
    rw [paperWaveOperator_self_comp_add_const p hU.bare.cunif_bdd
      hU.bare.nonneg]
    exact hpaperU (x + a (sub₁ (sub₂ n)))
  have hsecondStep : ∀ n x, HasDerivAt (dvs n) (rhs n x) x := by
    intro n x
    have hbase := hdsHas (sub₂ n) x
    have hdd : iteratedDeriv 2 U (x + a (sub₁ (sub₂ n))) = rhs n x := by
      have hop := hpaperVs n x
      have hterms := congrFun (paperWaveOperator_eq_terms p c (vs n) (vs n)) x
      rw [hop] at hterms
      have hd2 : paperWaveD2Term (vs n) x =
          iteratedDeriv 2 U (x + a (sub₁ (sub₂ n))) := by
        unfold paperWaveD2Term
        dsimp [vs, us, sub]
        exact congrFun (iteratedDeriv_comp_add_const 2 U
          (a (sub₁ (sub₂ n)))) x
      dsimp [rhs, lower]
      rw [hd2] at hterms
      linarith
    exact hbase.congr_deriv hdd
  have hPhas : ∀ x, HasDerivAt P (rhsLim x) x := by
    intro x
    exact hasDerivAt_of_tendstoLocallyUniformlyOn
      (𝕜 := ℝ) (l := atTop) (s := (Set.univ : Set ℝ))
      (f := dvs) (g := P) (f' := rhs) (g' := rhsLim)
      isOpen_univ hrhs.tendstoLocallyUniformlyOn_univ
      (Eventually.of_forall fun n y _ => hsecondStep n y)
      (fun y _ => hdval.tendsto_at y) (Set.mem_univ x)
  have hPdiff : Differentiable ℝ P := fun x => (hPhas x).differentiableAt
  have hLowerCont : Continuous lowerLim := by
    have hPcont : Continuous P := hPdiff.continuous
    have hVcont := frozenElliptic_continuous p hWbdd hW0
    have hVdcont : Continuous (deriv (frozenElliptic p W)) :=
      continuous_iff_continuousAt.mpr fun x =>
        (frozenElliptic_deriv_differentiableAt p hWbdd hW0 x).continuousAt
    have hWm1cont : Continuous (fun x => (W x) ^ (p.m - 1)) :=
      hWcont.rpow_const (fun _ => Or.inr hm10)
    have hWAcont : Continuous (fun x => (W x) ^ p.α) :=
      hWcont.rpow_const (fun _ => Or.inr (le_trans zero_le_one p.hα))
    have hWMGcont : Continuous (fun x => (W x) ^ (p.m + p.γ - 1)) :=
      hWcont.rpow_const (fun _ => Or.inr (by linarith [p.hm, p.hγ]))
    have hchemCont : Continuous (fun x =>
        -(p.χ * p.m) * ((W x) ^ (p.m - 1) *
          (deriv (frozenElliptic p W) x * P x))) :=
      continuous_const.mul (hWm1cont.mul (hVdcont.mul hPcont))
    have hbracketCont : Continuous (fun x =>
        1 - p.χ * ((W x) ^ (p.m - 1) * frozenElliptic p W x) -
          ((W x) ^ p.α - p.χ * (W x) ^ (p.m + p.γ - 1))) :=
      (continuous_const.sub
        (continuous_const.mul (hWm1cont.mul hVcont))).sub
          (hWAcont.sub (continuous_const.mul hWMGcont))
    dsimp [lowerLim, paperWaveDriftTerm, paperWaveChemTerm, paperWaveChemCore,
      paperWaveReactionTerm, paperWaveReactionBracket]
    rw [hWderiv]
    refine (((continuous_const (y := c)).mul hPcont).add hchemCont).add
        (hWcont.mul hbracketCont) |>.congr ?_
    intro x
    simp [mul_assoc]
  have hW2 : ContDiff ℝ 2 W := by
    have hWdiff : Differentiable ℝ W := fun x => (hWhas x).differentiableAt
    have hP1 : ContDiff ℝ 1 P := by
      rw [contDiff_one_iff_deriv]
      exact ⟨hPdiff, by
        have hrhsDeriv : deriv P = rhsLim := by funext x; exact (hPhas x).deriv
        rw [hrhsDeriv]
        exact hLowerCont.neg⟩
    have hW2' : ContDiff ℝ ((1 : ℕ∞) + 1) W := by
      rw [contDiff_succ_iff_deriv]
      exact ⟨hWdiff, by simp, by simpa [hWderiv] using hP1⟩
    have hsimpa := hW2'
    simp only [WithTop.coe_one] at hsimpa ⊢; exact hsimpa
  have hpaperW : ∀ x, paperWaveOperator p c W W x = 0 := by
    intro x
    have hPd := (hPhas x).deriv
    have hD2 : paperWaveD2Term W x = rhsLim x := by
      unfold paperWaveD2Term
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
        iteratedDeriv_one, hWderiv]
      exact hPd
    have hterms := congrFun (paperWaveOperator_eq_terms p c W W) x
    rw [hterms, hD2]
    dsimp [rhsLim, lowerLim]
    ring
  have hstatW : ∀ x, frozenWaveOperator p c W W x = 0 := by
    intro x
    rw [← paperWaveOperator_eq_frozenWaveOperator_at_fixed_point p x
      hWbdd hW0 (hW2.differentiable (by norm_num) x)
      (frozenElliptic_deriv_differentiableAt p hWbdd hW0 x)
      ((hW2.differentiable (by norm_num) x).rpow_const (Or.inr p.hm))]
    exact hpaperW x
  have haSub : ∀ n, a (sub n) < -(n : ℝ) := by
    intro n
    have hid : n ≤ sub n := StrictMono.id_le hsub n
    have hcast : (n : ℝ) ≤ (sub n : ℝ) := by exact_mod_cast hid
    exact lt_of_lt_of_le (ha (sub n)) (by linarith)
  have hclusterLower := lowerPinned_leftTranslationCluster_lower
    hκ hgap hD hU.lower haSub (by simpa [vs] using hval)
  exact ⟨sub, hsub, W, by simpa [vs] using hval, hWbdd, hW0, hWM,
    hclusterLower, hW2, hstatW⟩
