-- Prove2me | Definitions.hex_9d.hex_f1.Def_PayPersuade_PPA_BelB
-- name    : PayPersuade_PPA_BelB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:46:26.959494+00:00
-- url     : https://prove2.me/theorems/9df1d601-1c9a-5bb9-8977-1f910ab8032e
-- title:
--   Paying and Persuading: Bellman decompositions and law identities
-- statement:
--   Bellman decompositions and law identities for the formal proof of *Paying and Persuading* (general Markov environment).
--
--   1. Explicit one-step forms of the transition kernel at on-path and off-path histories, and of the path, continuation and history laws as iterated binds (Ionescu-Tulcea trajectories).
--   2. Measurability of continuation laws and of all value functions; almost-sure statements (on-path histories are non-deviated; a.s. the period-$s$ history extends the period-$n$ history, when singletons of the public-signal space are measurable).
--   3. Bounds $|V_R|\le\|u\|+C$, $|V_S|\le\|v\|+kC$, $0\le T\le C$ for the Receiver, Sender and transfer values.
--   4. The Bellman equations
--   $$
--   V_n(h)=(1-\delta)\,\mathbb E[\text{flow}_n]+\delta\,\mathbb E[V_{n+1}(h_{n+1})\mid h]
--   $$
--   for the Receiver's value under any strategy, the Sender's value and the transfer value, together with the closed forms of the obedient values in terms of the stage law of recommendations.
--
--   These identities are used by the one-shot deviation principle, the squeezing construction of Lemma 3 and the pullback constructions of Lemmas 2 and 5.
-- source:
--   Chen, Paying and Persuading (arXiv:2503.06007v6), Appendix A-B

import Definitions.hex_8c.hex_d9.Def_PayPersuade_PPA_Defs
import Definitions.hex_b3.hex_b7.Def_PayPersuade_PPA_BelA
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace PayPersuade
namespace PPA
namespace BelB
variable {Θ A S : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MeasurableSpace S]
theorem measurable_bind_kernel {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (κ : Kernel X Y) [IsSFiniteKernel κ] (g : X × Y → Measure Z)
    (hg : Measurable g) : Measurable fun x => (κ x).bind (fun y => g (x, y)) := by
  refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
  have : (fun x => ((κ x).bind (fun y => g (x, y))) s) = fun x => ∫⁻ y, g (x, y) s ∂κ x := by
    funext x
    exact Measure.bind_apply hs ((hg.comp measurable_prodMk_left : Measurable fun y => g (x, y))).aemeasurable
  rw [this]
  exact ((Measure.measurable_coe hs).comp hg).lintegral_kernel_prod_right'
theorem measurable_map_kernel {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (κ : Kernel X Y) [IsSFiniteKernel κ] (G : X → Y → Z)
    (hG : Measurable (Function.uncurry G)) : Measurable fun x => (κ x).map (G x) := by
  refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
  have : (fun x => ((κ x).map (G x)) s) = fun x => κ x (Prod.mk x ⁻¹' (Function.uncurry G ⁻¹' s)) := by
    funext x
    exact Measure.map_apply ((hG.comp measurable_prodMk_left : Measurable (G x))) hs
  rw [this]
  exact Kernel.measurable_kernel_prodMk_left (hG hs)
theorem integral_bind_of_bdd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (g : X → Measure Y) (hg : Measurable g)
    (hgp : ∀ x, IsProbabilityMeasure (g x)) (f : Y → ℝ) (hf : Measurable f) (B : ℝ)
    (hB : ∀ y, |f y| ≤ B) :
    ∫ y, f y ∂(μ.bind g) = ∫ x, ∫ y, f y ∂(g x) ∂μ := by
  let η : Kernel X Y := ⟨g, hg⟩
  have : IsMarkovKernel η := ⟨fun x => hgp x⟩
  have h1 : μ.bind g = (η ∘ₖ Kernel.const Unit μ) () := by
    rw [Kernel.comp_apply, Kernel.const_apply]; rfl
  rw [h1, Kernel.integral_comp]
  · rfl
  · refine Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall fun y => ?_)
    simpa [Real.norm_eq_abs] using hB y
theorem bind_map_eq {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (f : X → Y) (hf : Measurable f) (g : Y → Measure Z) (hg : Measurable g) :
    (μ.map f).bind g = μ.bind (g ∘ f) := by
  unfold Measure.bind
  rw [Measure.map_map hg hf]
theorem append_eq_IicProdIoc {n : ℕ} (h : Hist Θ A S n) (r : Rec Θ A S) :
    h.append r = IicProdIoc (X := fun _ => Rec Θ A S) n (n + 1)
      (h, MeasurableEquiv.piSingleton (X := fun _ => Rec Θ A S) n r) := by
  funext i
  simp only [Hist.append, IicProdIoc_def]
  split_ifs with hi
  · rfl
  · simp [MeasurableEquiv.piSingleton]
theorem partialTraj_succ_apply (κ : (n : ℕ) → Kernel (Hist Θ A S n) (Rec Θ A S))
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) (h : Hist Θ A S n) :
    Kernel.partialTraj (X := fun _ => Rec Θ A S) κ n (n + 1) h = (κ n h).map (fun r => h.append r) := by
  rw [Kernel.partialTraj_succ_self, Kernel.map_apply, Kernel.prod_apply,
    Kernel.id_apply, Kernel.map_apply, Measure.dirac_prod,
    Measure.map_map, Measure.map_map]
  rotate_left
  · exact measurable_IicProdIoc.comp measurable_prodMk_left
  · exact (MeasurableEquiv.measurable _)
  · exact measurable_IicProdIoc
  · exact measurable_prodMk_left
  · exact (MeasurableEquiv.measurable _)
  · exact measurable_IicProdIoc
  congr 1
  funext r
  exact (append_eq_IicProdIoc h r).symm
section Step
variable (E : Env Θ A S)
theorem measurable_inner_fun :
    Measurable fun p : (Belief Θ × A) × A => ((E.signalKernel p.1.1).prod
      (volume : Measure unitInterval)).map (fun y => (p.1.1, p.1.2, p.2, y.1, y.2)) := by
  have := measurable_map_kernel ((E.signalKernel.comap (fun p : (Belief Θ × A) × A => p.1.1)
    (measurable_fst.comp measurable_fst)) ×ₖ
    Kernel.const _ (volume : Measure unitInterval))
    (fun (p : (Belief Θ × A) × A) (y : S × unitInterval) => ((p.1.1, p.1.2, p.2, y.1, y.2) : Rec Θ A S))
    (by fun_prop)
  convert this using 2 with p
  rw [Kernel.prod_apply, Kernel.const_apply, Kernel.comap_apply]
theorem step_eq {H : Type*} [MeasurableSpace H] (K1 : Kernel H (Belief Θ × A)) [IsSFiniteKernel K1]
    (act : Kernel (H × (Belief Θ × A)) A) [IsSFiniteKernel act] (h : H) :
    ((((K1 ⊗ₖ act) ⊗ₖ (E.signalKernel.comap (fun x : H × ((Belief Θ × A) × A) => x.2.1.1)
      (measurable_fst.comp (measurable_fst.comp measurable_snd)))) ×ₖ
      Kernel.const H (volume : Measure unitInterval)).map
        (fun x => (x.1.1.1.1, x.1.1.1.2, x.1.1.2, x.1.2, x.2) : _ → Rec Θ A S)) h =
      (K1 h).bind (fun z => (act (h, z)).bind (fun b =>
        ((E.signalKernel z.1).prod (volume : Measure unitInterval)).map
          (fun y => (z.1, z.2, b, y.1, y.2)))) := by
  have hin := measurable_inner_fun E
  have hg1 : Measurable fun z : Belief Θ × A => (act (h, z)).bind (fun b =>
        ((E.signalKernel z.1).prod (volume : Measure unitInterval)).map
          (fun y => (z.1, z.2, b, y.1, y.2))) :=
    by
    have := measurable_bind_kernel (act.comap (Prod.mk h) measurable_prodMk_left)
      (fun p : (Belief Θ × A) × A => ((E.signalKernel p.1.1).prod
      (volume : Measure unitInterval)).map (fun y => ((p.1.1, p.1.2, p.2, y.1, y.2) : Rec Θ A S))) hin
    simpa only [Kernel.comap_apply] using this
  ext s hs
  have hF : Measurable (fun x : (((Belief Θ × A) × A) × S) × unitInterval =>
    ((x.1.1.1.1, x.1.1.1.2, x.1.1.2, x.1.2, x.2) : Rec Θ A S)) := by fun_prop
  rw [Kernel.map_apply' _ hF _ hs, Kernel.prod_apply, Kernel.const_apply,
    Measure.prod_apply (hF hs), Measure.bind_apply hs hg1.aemeasurable]
  have hm1 := measurable_measure_prodMk_left (ν := (volume : Measure unitInterval)) (hF hs)
  rw [Kernel.lintegral_compProd _ _ _ hm1]
  rw [Kernel.lintegral_compProd K1 act h]
  swap
  · exact (hm1.comp (measurable_fst.prodMk measurable_snd)).lintegral_kernel_prod_right''
  refine lintegral_congr fun z => ?_
  have hg2 : Measurable fun b : A => ((E.signalKernel z.1).prod
      (volume : Measure unitInterval)).map (fun y => (z.1, z.2, b, y.1, y.2)) :=
    hin.comp measurable_prodMk_left
  rw [Measure.bind_apply hs hg2.aemeasurable]
  refine lintegral_congr fun b => ?_
  rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply ((by fun_prop : Measurable _) hs)]
  rfl
theorem measurable_outer {H : Type*} [MeasurableSpace H]
    (act : Kernel (H × (Belief Θ × A)) A) [IsSFiniteKernel act] (h : H) :
    Measurable fun z : Belief Θ × A => (act (h, z)).bind (fun b =>
        ((E.signalKernel z.1).prod (volume : Measure unitInterval)).map
          (fun y => ((z.1, z.2, b, y.1, y.2) : Rec Θ A S))) := by
  have := measurable_bind_kernel (act.comap (Prod.mk h) measurable_prodMk_left)
    (fun p : (Belief Θ × A) × A => ((E.signalKernel p.1.1).prod
    (volume : Measure unitInterval)).map (fun y => ((p.1.1, p.1.2, p.2, y.1, y.2) : Rec Θ A S)))
    (measurable_inner_fun E)
  simpa only [Kernel.comap_apply] using this
end Step
section Gen
variable (κ : (n : ℕ) → Kernel (Hist Θ A S n) (Rec Θ A S)) [∀ n, IsMarkovKernel (κ n)]
theorem traj_eq_bind (n : ℕ) (h : Hist Θ A S n) :
    Kernel.traj (X := fun _ => Rec Θ A S) κ n h =
      (κ n h).bind (fun r => Kernel.traj (X := fun _ => Rec Θ A S) κ (n + 1) (h.append r)) := by
  rw [← Kernel.traj_comp_partialTraj (X := fun _ => Rec Θ A S) (κ := κ) (Nat.le_succ n),
    Kernel.comp_apply, partialTraj_succ_apply,
    bind_map_eq _ (fun r => h.append r) ((measurable_append n).comp measurable_prodMk_left) _
      (Kernel.measurable _)]
  rfl
theorem abs_integral_le_of_bdd {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (M : ℝ) (hf : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂μ| ≤ M := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := M)
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hf x)
  simpa [Real.norm_eq_abs] using this
theorem summable_disc {δ M : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (c : ℕ → ℝ) (hc : ∀ j, |c j| ≤ M) :
    Summable fun j => δ ^ j * c j := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one h0 h1).mul_right M) ?_
  intro j
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (hc j) (pow_nonneg h0 j)
theorem abs_disc_le {δ M : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (c : ℕ → ℝ) (hc : ∀ j, |c j| ≤ M) :
    |(1 - δ) * ∑' j, δ ^ j * c j| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 0)
  have hs := summable_disc h0 h1 c hc
  have hsn : Summable fun j => ‖δ ^ j * c j‖ := by
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
      ((summable_geometric_of_lt_one h0 h1).mul_right M)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (hc j) (pow_nonneg h0 j)
  have h2 : ‖∑' j, δ ^ j * c j‖ ≤ ∑' j, δ ^ j * M := by
    refine (norm_tsum_le_tsum_norm hsn).trans ?_
    refine Summable.tsum_le_tsum (fun j => ?_) hsn ((summable_geometric_of_lt_one h0 h1).mul_right M)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (hc j) (pow_nonneg h0 j)
  rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1, Real.norm_eq_abs] at h2
  rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - δ)]
  calc (1 - δ) * |∑' j, δ ^ j * c j| ≤ (1 - δ) * ((1 - δ)⁻¹ * M) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = M := by field_simp [show (1 - δ) ≠ 0 by linarith]
theorem measurable_disc {X : Type*} [MeasurableSpace X] {δ M : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (c : ℕ → X → ℝ) (hc : ∀ j x, |c j x| ≤ M) (hm : ∀ j, Measurable (c j)) :
    Measurable fun x => (1 - δ) * ∑' j, δ ^ j * c j x := by
  refine Measurable.const_mul ?_ _
  refine measurable_of_tendsto_metrizable (f := fun N x => ∑ j ∈ Finset.range N, δ ^ j * c j x)
    (fun N => Finset.measurable_sum _ (fun j _ => (hm j).const_mul _)) ?_
  rw [tendsto_pi_nhds]
  intro x
  exact (summable_disc h0 h1 (fun j => c j x) (fun j => hc j x)).hasSum.tendsto_sum_nat
noncomputable def W (δ : ℝ) (F : ℕ → Path Θ A S → ℝ) (n : ℕ) (h : Hist Θ A S n) : ℝ :=
  (1 - δ) * ∑' j : ℕ, δ ^ j * ∫ x, F (n + j) x ∂(Kernel.traj (X := fun _ => Rec Θ A S) κ n h)
theorem measurable_integral_traj (F : Path Θ A S → ℝ) (hF : Measurable F) (m : ℕ) :
    Measurable fun g : Hist Θ A S m => ∫ x, F x ∂(Kernel.traj (X := fun _ => Rec Θ A S) κ m g) :=
  (hF.stronglyMeasurable.integral_kernel (κ := Kernel.traj (X := fun _ => Rec Θ A S) κ m)).measurable
variable {κ}
theorem W_abs_le {δ M : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (F : ℕ → Path Θ A S → ℝ)
    (hF : ∀ k x, |F k x| ≤ M) (n : ℕ) (h : Hist Θ A S n) : |W κ δ F n h| ≤ M :=
  abs_disc_le h0 h1 _ (fun j => abs_integral_le_of_bdd _ _ _ (hF (n + j)))
theorem W_measurable {δ M : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (F : ℕ → Path Θ A S → ℝ)
    (hF : ∀ k x, |F k x| ≤ M) (hFm : ∀ k, Measurable (F k)) (n : ℕ) :
    Measurable (W κ δ F n) :=
  measurable_disc h0 h1 _ (fun j x => abs_integral_le_of_bdd _ _ _ (hF (n + j)))
    (fun j => measurable_integral_traj κ _ (hFm (n + j)) n)
theorem updateFinset_hist {n : ℕ} (x : Path Θ A S) (h : Hist Θ A S n) (r : Rec Θ A S) :
    Path.hist (Function.updateFinset x (Finset.Iic (n + 1)) (h.append r)) n = h := by
  funext i
  have hi : (i : ℕ) ≤ n := Finset.mem_Iic.1 i.2
  simp [Path.hist, Preorder.frestrictLe, Function.updateFinset, Hist.append, hi, Nat.le_succ_of_le hi]
theorem updateFinset_rec {n : ℕ} (x : Path Θ A S) (h : Hist Θ A S n) (r : Rec Θ A S) :
    Path.rec (Function.updateFinset x (Finset.Iic (n + 1)) (h.append r)) n = r := by
  simp [Path.rec, Function.updateFinset, Hist.append]
theorem W_succ {δ M : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (F : ℕ → Path Θ A S → ℝ)
    (hF : ∀ k x, |F k x| ≤ M) (hFm : ∀ k, Measurable (F k))
    (φ : (k : ℕ) → Hist Θ A S k → Rec Θ A S → ℝ)
    (hloc : ∀ k x, F k x = φ k (x.hist k) (x.rec k))
    (hφ : ∀ k (h : Hist Θ A S k), Measurable (φ k h)) (n : ℕ) (h : Hist Θ A S n) :
    W κ δ F n h = ∫ r, ((1 - δ) * φ n h r + δ * W κ δ F (n + 1) (h.append r)) ∂(κ n h) := by
  have hφb : ∀ r, |φ n h r| ≤ M := by
    intro r
    have := hF n (Function.updateFinset (fun _ => r) (Finset.Iic (n + 1)) (h.append r))
    rwa [hloc, updateFinset_hist, updateFinset_rec] at this
  have hstep : ∀ k, ∫ x, F k x ∂(Kernel.traj (X := fun _ => Rec Θ A S) κ n h) =
      ∫ r, ∫ x, F k x ∂(Kernel.traj (X := fun _ => Rec Θ A S) κ (n + 1) (h.append r))
        ∂(κ n h) := by
    intro k
    rw [traj_eq_bind κ n h]
    exact integral_bind_of_bdd _
      (fun r => Kernel.traj (X := fun _ => Rec Θ A S) κ (n + 1) (h.append r))
      ((Kernel.measurable _).comp ((measurable_append n).comp measurable_prodMk_left))
      (fun r => inferInstance) _ (hFm k) M (hF k)
  have hzero : ∀ r, ∫ x, F n x ∂(Kernel.traj (X := fun _ => Rec Θ A S) κ (n + 1) (h.append r)) =
      φ n h r := by
    intro r
    rw [Kernel.integral_traj (h.append r) (hFm n).aestronglyMeasurable]
    simp_rw [hloc, updateFinset_hist, updateFinset_rec]
    simp
  set B : ℕ → Rec Θ A S → ℝ := fun j r =>
    ∫ x, F (n + 1 + j) x ∂(Kernel.traj (X := fun _ => Rec Θ A S) κ (n + 1) (h.append r)) with hBdef
  have hBb : ∀ j r, |B j r| ≤ M := fun j r => abs_integral_le_of_bdd _ _ _ (hF _)
  have hBm : ∀ j, Measurable (B j) := fun j =>
    (measurable_integral_traj κ _ (hFm _) (n + 1)).comp
      ((measurable_append n).comp measurable_prodMk_left)
  have hA : ∀ j, ∫ x, F (n + (j + 1)) x ∂(Kernel.traj (X := fun _ => Rec Θ A S) κ n h) =
      ∫ r, B j r ∂(κ n h) := by
    intro j
    rw [hstep, show n + (j + 1) = n + 1 + j by omega]
  unfold W
  have hsum := summable_disc h0 h1
    (fun j => ∫ x, F (n + j) x ∂(Kernel.traj (X := fun _ => Rec Θ A S) κ n h))
    (fun j => abs_integral_le_of_bdd _ _ _ (hF (n + j)))
  rw [hsum.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, Nat.add_zero, pow_succ]
  rw [hstep n]
  simp_rw [hzero, hA]
  have hint : ∑' j, δ ^ j * δ * ∫ r, B j r ∂(κ n h) =
      δ * ∫ r, ∑' j, δ ^ j * B j r ∂(κ n h) := by
    rw [← integral_tsum_of_summable_integral_norm]
    · rw [← tsum_mul_left]
      congr 1; funext j
      rw [integral_const_mul]; ring
    · intro j
      exact Integrable.of_bound ((hBm j).const_mul _).aestronglyMeasurable (δ ^ j * M)
        (Filter.Eventually.of_forall fun r => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0]
          exact mul_le_mul_of_nonneg_left (hBb j r) (pow_nonneg h0 j))
    · refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _)
        (fun j => ?_) ((summable_geometric_of_lt_one h0 h1).mul_right M)
      have : ∀ r, ‖δ ^ j * B j r‖ ≤ δ ^ j * M := fun r => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_left (hBb j r) (pow_nonneg h0 j)
      calc ∫ r, ‖δ ^ j * B j r‖ ∂(κ n h) ≤ ∫ r, δ ^ j * M ∂(κ n h) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall this)
        _ = δ ^ j * M := by simp
  rw [hint]
  have hi1 : Integrable (fun r => (1 - δ) * φ n h r) (κ n h) :=
    Integrable.of_bound ((hφ n h).const_mul _).aestronglyMeasurable (|1 - δ| * M)
      (Filter.Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hφb r) (abs_nonneg _))
  have hi2 : Integrable (fun r => δ * ((1 - δ) * ∑' j, δ ^ j * B j r)) (κ n h) := by
    refine Integrable.of_bound ?_ (|δ| * M) (Filter.Eventually.of_forall fun r => ?_)
    · exact ((measurable_disc h0 h1 B hBb hBm).const_mul _).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_disc_le h0 h1 _ (fun j => hBb j r)) (abs_nonneg _)
  have heq : (fun r => (1 - δ) * φ n h r + δ * ((1 - δ) *
      ∑' j, δ ^ j * ∫ x, F (n + 1 + j) x
        ∂(Kernel.traj (X := fun _ => Rec Θ A S) κ (n + 1) (h.append r)))) =
      fun r => (1 - δ) * φ n h r + δ * ((1 - δ) * ∑' j, δ ^ j * B j r) := rfl
  rw [heq, integral_add hi1 hi2, integral_const_mul, integral_const_mul, integral_const_mul]
  ring
end Gen
end BelB
variable {Θ A S : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MeasurableSpace S]
section Laws
variable {E : Env Θ A S} {μ₀ : Belief Θ}
instance BelB.instProbInitLaw : IsProbabilityMeasure (initLaw E μ₀) := by
  unfold initLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)
instance BelB.instProbPathLaw (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S) :
    IsProbabilityMeasure (pathLaw c pen σR) := by
  unfold pathLaw; infer_instance
open Classical in
theorem stepKernel_notDeviated (c : Contract E μ₀) (pen : PenalCode Θ A S)
    (σR : RStrategy Θ A S) (n : ℕ) (h : Hist Θ A S n) (hd : ¬ Deviated h) :
    stepKernel c pen σR n h =
      (c.stage n h).bind (fun z => ((σR.act n (h, z)).bind (fun b =>
        ((E.signalKernel z.1).prod (volume : Measure unitInterval)).map
          (fun y => (z.1, z.2, b, y.1, y.2))))) := by
  unfold stepKernel
  dsimp only
  rw [BelB.step_eq E, Kernel.piecewise_apply]
  simp only [Set.mem_ofPred_eq, hd, if_false]
open Classical in
theorem stepKernel_deviated (c : Contract E μ₀) (pen : PenalCode Θ A S)
    (σR : RStrategy Θ A S) (n : ℕ) (h : Hist Θ A S n) (hd : Deviated h) :
    stepKernel c pen σR n h =
      (pen.exper n h).bind (fun μ => ((σR.act n (h, (μ, defaultAction A))).bind (fun b =>
        ((E.signalKernel μ).prod (volume : Measure unitInterval)).map
          (fun y => (μ, defaultAction A, b, y.1, y.2))))) := by
  unfold stepKernel
  dsimp only
  rw [BelB.step_eq E, Kernel.piecewise_apply]
  simp only [Set.mem_ofPred_eq, hd, if_true]
  have hf : Measurable fun μ : Belief Θ => (μ, defaultAction A) := by fun_prop
  rw [Kernel.map_apply _ hf, BelB.bind_map_eq _ _ hf _ (BelB.measurable_outer E (σR.act n) h)]
  rfl
theorem stepKernel_obey (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ) (h : Hist Θ A S n)
    (hd : ¬ Deviated h) :
    stepKernel c pen RStrategy.obey n h =
      (c.stage n h).bind (fun z =>
        ((E.signalKernel z.1).prod (volume : Measure unitInterval)).map
          (fun y => (z.1, z.2, z.2, y.1, y.2))) := by
  rw [stepKernel_notDeviated c pen _ n h hd]
  congr 1
  funext z
  have hm : Measurable fun b : A => ((E.signalKernel z.1).prod
      (volume : Measure unitInterval)).map (fun y => ((z.1, z.2, b, y.1, y.2) : Rec Θ A S)) :=
    (BelB.measurable_inner_fun E).comp measurable_prodMk_left
  change (Measure.dirac z.2).bind _ = _
  rw [Measure.dirac_bind hm]
theorem contLaw_eq_bind (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (n : ℕ) (h : Hist Θ A S n) :
    contLaw c pen σR n h =
      (stepKernel c pen σR n h).bind (fun r => contLaw c pen σR (n + 1) (h.append r)) := by
  unfold contLaw
  rw [← Kernel.traj_comp_partialTraj (X := fun _ => Rec Θ A S) (κ := stepKernel c pen σR)
    (Nat.le_succ n),
    Kernel.comp_apply, BelB.partialTraj_succ_apply,
    BelB.bind_map_eq _ (fun r => h.append r) ((measurable_append n).comp measurable_prodMk_left) _
      (Kernel.measurable _)]
  rfl
theorem contLaw_hist (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (n : ℕ) (h : Hist Θ A S n) :
    (contLaw c pen σR n h).map (fun x => x.hist n) = Measure.dirac h := by
  unfold contLaw
  rw [show (fun x : Path Θ A S => x.hist n) = Preorder.frestrictLe n from rfl,
    Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply]
theorem measurable_contLaw (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (n : ℕ) : Measurable (contLaw c pen σR n) := (Kernel.traj _ n).measurable
theorem isProbabilityMeasure_contLaw (c : Contract E μ₀) (pen : PenalCode Θ A S)
    (σR : RStrategy Θ A S) (n : ℕ) (h : Hist Θ A S n) :
    IsProbabilityMeasure (contLaw c pen σR n h) := by
  unfold contLaw; infer_instance
theorem pathLaw_eq_bind (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (n : ℕ) :
    pathLaw c pen σR =
      ((pathLaw c pen σR).map (fun x => x.hist n)).bind (contLaw c pen σR n) := by
  have h1 : (pathLaw c pen σR).map (fun x => x.hist n) =
      Kernel.partialTraj (X := fun _ => Rec Θ A S) (stepKernel c pen σR) 0 n ∘ₘ
        ((initLaw E μ₀).map (MeasurableEquiv.piUnique
          (fun _ : Finset.Iic 0 => Rec Θ A S)).symm) := by
    unfold pathLaw Kernel.trajMeasure
    rw [show (fun x : Path Θ A S => x.hist n) = Preorder.frestrictLe n from rfl,
      Measure.map_comp _ _ (Preorder.measurable_frestrictLe n), Kernel.traj_map_frestrictLe]
  rw [h1]
  have h2 : contLaw c pen σR n = ⇑(Kernel.traj (X := fun _ => Rec Θ A S) (stepKernel c pen σR) n) := by
    funext h; rfl
  rw [h2, Measure.comp_assoc, Kernel.traj_comp_partialTraj (Nat.zero_le n)]
  rfl
theorem histLaw_zero (c : Contract E μ₀) (pen : PenalCode Θ A S) :
    histLaw c pen 0 = (initLaw E μ₀).map (fun r => fun _ : Finset.Iic 0 => r) := by
  unfold histLaw pathLaw Kernel.trajMeasure
  rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp]
  rfl
theorem histLaw_succ (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ) :
    histLaw c pen (n + 1) =
      ((histLaw c pen n) ⊗ₘ (stepKernel c pen RStrategy.obey n)).map
        (fun p => p.1.append p.2) := by
  unfold histLaw
  rw [pathLaw, Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    Measure.map_map (measurable_append n) (by fun_prop)]
  congr 1
  funext x
  exact hist_succ x n
theorem isProbabilityMeasure_histLaw (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ) :
    IsProbabilityMeasure (histLaw c pen n) := by
  unfold histLaw
  exact Measure.isProbabilityMeasure_map (Preorder.measurable_frestrictLe n).aemeasurable
theorem BelB.ae_bind_of_forall {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (g : X → Measure Y) (hg : Measurable g) {p : Y → Prop}
    (hp : MeasurableSet {y | p y}) (h : ∀ x, ∀ᵐ y ∂(g x), p y) : ∀ᵐ y ∂(μ.bind g), p y := by
  have hs : MeasurableSet {y | ¬ p y} := hp.compl
  rw [ae_iff, Measure.bind_apply hs hg.aemeasurable]
  have : ∀ x, g x {y | ¬ p y} = 0 := fun x => ae_iff.1 (h x)
  simp [this]
theorem BelB.measurableSet_obeyRec : MeasurableSet {r : Rec Θ A S | r.recAct = r.act} := by
  have hm : Measurable fun r : Rec Θ A S => (r.recAct, r.act) :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  exact hm measurableSet_diagonal
theorem BelB.ae_step_obey (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ)
    (g : Hist Θ A S n) :
    ∀ᵐ r ∂(stepKernel c pen RStrategy.obey n g), ¬ Deviated g → r.recAct = r.act := by
  by_cases hd : Deviated g
  · exact Filter.Eventually.of_forall fun r h => absurd hd h
  rw [stepKernel_obey c pen n g hd]
  have hin := BelB.measurable_inner_fun E
  have hg : Measurable fun z : Belief Θ × A => ((E.signalKernel z.1).prod
      (volume : Measure unitInterval)).map (fun y => ((z.1, z.2, z.2, y.1, y.2) : Rec Θ A S)) :=
    hin.comp (measurable_id.prodMk measurable_snd)
  refine BelB.ae_bind_of_forall _ _ hg ?_ (fun z => ?_)
  · have := (BelB.measurableSet_obeyRec (Θ := Θ) (A := A) (S := S))
    have h2 : {r : Rec Θ A S | ¬ Deviated g → r.recAct = r.act} = {r | r.recAct = r.act} := by
      ext r; simp [hd]
    rw [h2]; exact this
  · rw [ae_map_iff (Measurable.aemeasurable (by fun_prop))]
    · exact Filter.Eventually.of_forall fun y _ => rfl
    · have h2 : {r : Rec Θ A S | ¬ Deviated g → r.recAct = r.act} = {r | r.recAct = r.act} := by
        ext r; simp [hd]
      rw [h2]; exact BelB.measurableSet_obeyRec
theorem ae_notDeviated_histLaw (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ) :
    ∀ᵐ h ∂histLaw c pen n, ¬ Deviated h := by
  induction n with
  | zero =>
    have hs : MeasurableSet {h : Hist Θ A S 0 | ¬ Deviated h} := (measurableSet_deviated 0).compl
    rw [histLaw_zero, initLaw, Measure.map_map (by fun_prop) (by fun_prop),
      ae_map_iff (Measurable.aemeasurable (by fun_prop)) hs]
    refine Filter.Eventually.of_forall fun p => ?_
    rintro ⟨i, hi⟩
    exact hi rfl
  | succ n ih =>
    have := isProbabilityMeasure_histLaw c pen n
    have hs : MeasurableSet {h : Hist Θ A S (n + 1) | ¬ Deviated h} :=
      (measurableSet_deviated (n + 1)).compl
    rw [histLaw_succ, ae_map_iff (measurable_append n).aemeasurable hs]
    refine Measure.ae_compProd_of_ae_ae ?_ ?_
    · exact (measurable_append n) hs
    · filter_upwards [ih] with h hh
      filter_upwards [BelB.ae_step_obey c pen n h] with r hr
      rw [deviated_append]
      push Not
      exact ⟨hh, hr hh⟩
theorem BelB.not_deviated_restrict {s n : ℕ} (hsn : s ≤ n) (h : Hist Θ A S n)
    (hd : ¬ Deviated h) : ¬ Deviated (Preorder.frestrictLe₂ (π := fun _ => Rec Θ A S) hsn h) := by
  rintro ⟨i, hi⟩
  exact hd ⟨⟨i, Finset.mem_Iic.2 ((Finset.mem_Iic.1 i.2).trans hsn)⟩, hi⟩
theorem ae_notDeviated_contLaw (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ)
    (h : Hist Θ A S n) (hd : ¬ Deviated h) (s : ℕ) :
    ∀ᵐ x ∂contLaw c pen RStrategy.obey n h, ¬ Deviated (x.hist s) := by
  induction s with
  | zero =>
    have hle : 0 ≤ n := Nat.zero_le n
    have key : ∀ᵐ g ∂((contLaw c pen RStrategy.obey n h).map (fun x => x.hist n)),
        ¬ Deviated (Preorder.frestrictLe₂ (π := fun _ => Rec Θ A S) hle g) := by
      rw [contLaw_hist, ae_dirac_iff]
      · exact BelB.not_deviated_restrict hle h hd
      · exact (Preorder.measurable_frestrictLe₂ (X := fun _ => Rec Θ A S) hle) (measurableSet_deviated 0).compl
    have := ae_of_ae_map (Preorder.measurable_frestrictLe n).aemeasurable key
    filter_upwards [this] with x hx
    have e : x.hist 0 = Preorder.frestrictLe₂ (π := fun _ => Rec Θ A S) hle (x.hist n) :=
      (congrFun (Preorder.frestrictLe₂_comp_frestrictLe hle) x).symm
    rw [e]; exact hx
  | succ j ih =>
    by_cases hjn : j + 1 ≤ n
    · have key : ∀ᵐ g ∂((contLaw c pen RStrategy.obey n h).map (fun x => x.hist n)),
          ¬ Deviated (Preorder.frestrictLe₂ (π := fun _ => Rec Θ A S) hjn g) := by
        rw [contLaw_hist, ae_dirac_iff]
        · exact BelB.not_deviated_restrict hjn h hd
        · exact (Preorder.measurable_frestrictLe₂ (X := fun _ => Rec Θ A S) hjn) (measurableSet_deviated (j + 1)).compl
      have := ae_of_ae_map (Preorder.measurable_frestrictLe n).aemeasurable key
      filter_upwards [this] with x hx
      have e : x.hist (j + 1) = Preorder.frestrictLe₂ (π := fun _ => Rec Θ A S) hjn (x.hist n) :=
        (congrFun (Preorder.frestrictLe₂_comp_frestrictLe hjn) x).symm
      rw [e]; exact hx
    · have hnj : n ≤ j := by omega
      have hlaw := Kernel.partialTraj_compProd_eq_map_traj (X := fun _ => Rec Θ A S) (κ := stepKernel c pen RStrategy.obey)
        hnj (x₀ := h)
      have key : ∀ᵐ p ∂(Kernel.partialTraj (X := fun _ => Rec Θ A S)
          (stepKernel c pen RStrategy.obey) n j h ⊗ₘ stepKernel c pen RStrategy.obey j),
          ¬ Deviated p.1 → p.2.recAct = p.2.act := by
        refine Measure.ae_compProd_of_ae_ae ?_ (Filter.Eventually.of_forall fun g =>
          BelB.ae_step_obey c pen j g)
        have : {p : Hist Θ A S j × Rec Θ A S | ¬ Deviated p.1 → p.2.recAct = p.2.act} =
            (Prod.fst ⁻¹' {g | Deviated g}) ∪ (Prod.snd ⁻¹' {r | r.recAct = r.act}) := by
          ext p; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage]; tauto
        rw [this]
        exact (measurable_fst (measurableSet_deviated j)).union
          (measurable_snd BelB.measurableSet_obeyRec)
      rw [hlaw] at key
      have key2 := ae_of_ae_map (by fun_prop) key
      unfold contLaw
      filter_upwards [ih, key2] with x hx hx2
      rw [hist_succ, deviated_append]
      push Not
      exact ⟨hx, hx2 hx⟩
theorem ae_notDeviated_pathLaw (c : Contract E μ₀) (pen : PenalCode Θ A S) (s : ℕ) :
    ∀ᵐ x ∂pathLaw c pen RStrategy.obey, ¬ Deviated (x.hist s) :=
  ae_of_ae_map (Preorder.measurable_frestrictLe s).aemeasurable (ae_notDeviated_histLaw c pen s)
theorem BelB.mscHist [MeasurableSingletonClass S] (n : ℕ) :
    MeasurableSingletonClass (Hist Θ A S n) := by
  have : ∀ _ : Finset.Iic n, MeasurableSingletonClass (Rec Θ A S) := fun _ => inferInstance
  exact @Pi.instMeasurableSingletonClass _ (fun _ => Rec Θ A S) (fun _ => inferInstance) _ this
theorem ae_extends_contLaw [MeasurableSingletonClass S] (c : Contract E μ₀)
    (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (n : ℕ) (h : Hist Θ A S n) (s : ℕ) (hs : n ≤ s) :
    ∀ᵐ x ∂contLaw c pen σR n h, Extends (x.hist s) h := by
  have := BelB.mscHist (Θ := Θ) (A := A) (S := S) n
  have key : ∀ᵐ g ∂((contLaw c pen σR n h).map (fun x => x.hist n)), g = h := by
    rw [contLaw_hist, ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  have := ae_of_ae_map (Preorder.measurable_frestrictLe n).aemeasurable key
  filter_upwards [this] with x hx
  refine ⟨hs, ?_⟩
  rw [← hx]
  exact congrFun (Preorder.frestrictLe₂_comp_frestrictLe hs) x
theorem BelB.measurableSingletonClass_of_isSubsetOfStandardBorel (hS : IsSubsetOfStandardBorel S) :
    MeasurableSingletonClass S := by
  obtain ⟨Y, mY, hY, f, hf, hm⟩ := hS
  refine ⟨fun x => ?_⟩
  have : ({x} : Set S) = f ⁻¹' {f x} := by
    ext y; simp [hf.eq_iff]
  rw [this, hm]
  exact ⟨{f x}, measurableSet_singleton _, rfl⟩
end Laws
section Values
variable {E : Env Θ A S} {μ₀ : Belief Θ}
theorem BelB.abs_receiverFlow_le (c : Contract E μ₀) (k : ℕ) (x : Path Θ A S) :
    |receiverFlow c k x| ≤ supNorm E.u + E.C := by
  unfold receiverFlow
  refine (abs_add_le _ _).trans (add_le_add (abs_expU_le _ _ _) ?_)
  rw [abs_of_nonneg (paidTransfer_nonneg _ _ _ _)]
  exact paidTransfer_le _ _ _ _
theorem BelB.abs_senderFlow_le (c : Contract E μ₀) (k : ℕ) (x : Path Θ A S) :
    |senderFlow c k x| ≤ supNorm E.v + E.k * E.C := by
  unfold senderFlow
  refine (abs_sub _ _).trans (add_le_add (abs_expV_le _ _ _) ?_)
  rw [abs_mul, abs_of_pos E.k_pos, abs_of_nonneg (paidTransfer_nonneg _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (paidTransfer_le _ _ _ _) E.k_pos.le
theorem BelB.abs_transferFlow_le (c : Contract E μ₀) (k : ℕ) (x : Path Θ A S) :
    |transferFlow c k x| ≤ E.C := by
  unfold transferFlow
  rw [abs_of_nonneg (paidTransfer_nonneg _ _ _ _)]
  exact paidTransfer_le _ _ _ _
theorem BelB.measurable_post_act : Measurable fun r : Rec Θ A S => (r.post, r.act) :=
  measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))
theorem BelB.recValueAt_eq_W (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (n : ℕ) (h : Hist Θ A S n) :
    recValueAt c pen σR n h = BelB.W (stepKernel c pen σR) E.δ (receiverFlow c) n h := rfl
theorem BelB.senValueAt_eq_W (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ)
    (h : Hist Θ A S n) :
    senValueAt c pen n h = BelB.W (stepKernel c pen RStrategy.obey) E.δ (senderFlow c) n h := rfl
theorem BelB.transferValueAt_eq_W (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ)
    (h : Hist Θ A S n) :
    transferValueAt c pen n h =
      BelB.W (stepKernel c pen RStrategy.obey) E.δ (transferFlow c) n h := rfl
theorem measurable_recValueAt (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (n : ℕ) : Measurable (recValueAt c pen σR n) :=
  BelB.W_measurable E.δ_pos.le E.δ_lt_one _ (BelB.abs_receiverFlow_le c)
    (measurable_receiverFlow c) n
theorem measurable_senValueAt (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ) :
    Measurable (senValueAt c pen n) :=
  BelB.W_measurable E.δ_pos.le E.δ_lt_one _ (BelB.abs_senderFlow_le c)
    (measurable_senderFlow c) n
theorem measurable_transferValueAt (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ) :
    Measurable (transferValueAt c pen n) :=
  BelB.W_measurable E.δ_pos.le E.δ_lt_one _ (BelB.abs_transferFlow_le c)
    (measurable_transferFlow c) n
theorem abs_recValueAt_le (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (n : ℕ) (h : Hist Θ A S n) : |recValueAt c pen σR n h| ≤ supNorm E.u + E.C :=
  BelB.W_abs_le E.δ_pos.le E.δ_lt_one _ (BelB.abs_receiverFlow_le c) n h
theorem abs_senValueAt_le (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ)
    (h : Hist Θ A S n) : |senValueAt c pen n h| ≤ supNorm E.v + E.k * E.C :=
  BelB.W_abs_le E.δ_pos.le E.δ_lt_one _ (BelB.abs_senderFlow_le c) n h
theorem transferValueAt_le (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ)
    (h : Hist Θ A S n) : transferValueAt c pen n h ≤ E.C :=
  (le_abs_self _).trans (BelB.W_abs_le E.δ_pos.le E.δ_lt_one _ (BelB.abs_transferFlow_le c) n h)
theorem transferValueAt_nonneg (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ)
    (h : Hist Θ A S n) : 0 ≤ transferValueAt c pen n h := by
  unfold transferValueAt discounted
  refine mul_nonneg (by linarith [E.δ_lt_one]) (tsum_nonneg fun j => ?_)
  exact mul_nonneg (pow_nonneg E.δ_pos.le j)
    (integral_nonneg fun x => paidTransfer_nonneg _ _ _ _)
theorem recValueAt_succ (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (n : ℕ) (h : Hist Θ A S n) :
    recValueAt c pen σR n h =
      ∫ r, ((1 - E.δ) * (E.expU r.post r.act + paidTransfer c n h r) +
        E.δ * recValueAt c pen σR (n + 1) (h.append r)) ∂(stepKernel c pen σR n h) :=
  BelB.W_succ E.δ_pos.le E.δ_lt_one _ (BelB.abs_receiverFlow_le c) (measurable_receiverFlow c)
    (fun k g r => E.expU r.post r.act + paidTransfer c k g r) (fun k x => rfl)
    (fun k g => ((measurable_expU E).comp BelB.measurable_post_act).add
      ((measurable_paidTransfer c k).comp measurable_prodMk_left)) n h
theorem senValueAt_succ (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ) (h : Hist Θ A S n) :
    senValueAt c pen n h =
      ∫ r, ((1 - E.δ) * (E.expV r.post r.act - E.k * paidTransfer c n h r) +
        E.δ * senValueAt c pen (n + 1) (h.append r)) ∂(stepKernel c pen RStrategy.obey n h) :=
  BelB.W_succ E.δ_pos.le E.δ_lt_one _ (BelB.abs_senderFlow_le c) (measurable_senderFlow c)
    (fun k g r => E.expV r.post r.act - E.k * paidTransfer c k g r) (fun k x => rfl)
    (fun k g => ((measurable_expV E).comp BelB.measurable_post_act).sub
      (((measurable_paidTransfer c k).comp measurable_prodMk_left).const_mul _)) n h
theorem transferValueAt_succ (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ)
    (h : Hist Θ A S n) :
    transferValueAt c pen n h =
      ∫ r, ((1 - E.δ) * paidTransfer c n h r +
        E.δ * transferValueAt c pen (n + 1) (h.append r))
          ∂(stepKernel c pen RStrategy.obey n h) :=
  BelB.W_succ E.δ_pos.le E.δ_lt_one _ (BelB.abs_transferFlow_le c) (measurable_transferFlow c)
    (fun k g r => paidTransfer c k g r) (fun k x => rfl)
    (fun k g => (measurable_paidTransfer c k).comp measurable_prodMk_left) n h
theorem BelB.abs_comb_le (δ a b : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    |(1 - δ) * a + δ * b| ≤ |a| + |b| := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - δ)]
    nlinarith [abs_nonneg a]
  · rw [abs_mul, abs_of_nonneg h0]
    nlinarith [abs_nonneg b]
theorem BelB.integral_step_obey (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ)
    (h : Hist Θ A S n) (hd : ¬ Deviated h) (Φ : Rec Θ A S → ℝ) (hΦ : Measurable Φ) (M : ℝ)
    (hb : ∀ r, |Φ r| ≤ M) :
    ∫ r, Φ r ∂(stepKernel c pen RStrategy.obey n h) =
      ∫ z, ∫ y, Φ (z.1, z.2, z.2, y.1, y.2)
        ∂((E.signalKernel z.1).prod (volume : Measure unitInterval)) ∂(c.stage n h) := by
  have hg : Measurable fun z : Belief Θ × A => ((E.signalKernel z.1).prod
      (volume : Measure unitInterval)).map (fun y => ((z.1, z.2, z.2, y.1, y.2) : Rec Θ A S)) :=
    (BelB.measurable_inner_fun E).comp (measurable_id.prodMk measurable_snd)
  rw [stepKernel_obey c pen n h hd,
    BelB.integral_bind_of_bdd _ _ hg (fun z => Measure.isProbabilityMeasure_map
      (Measurable.aemeasurable (by fun_prop))) Φ hΦ M hb]
  congr 1; funext z
  rw [integral_map (Measurable.aemeasurable (by fun_prop)) hΦ.aestronglyMeasurable]
theorem BelB.integral_const_add_mul (z : Belief Θ) (a δ : ℝ) (f : S × unitInterval → ℝ)
    (hf : Measurable f) (M : ℝ) (hb : ∀ y, |f y| ≤ M) :
    ∫ y, (a + δ * f y) ∂((E.signalKernel z).prod (volume : Measure unitInterval)) =
      a + δ * ∫ y, f y ∂((E.signalKernel z).prod (volume : Measure unitInterval)) := by
  have hi : Integrable f ((E.signalKernel z).prod (volume : Measure unitInterval)) :=
    Integrable.of_bound hf.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hb y)
  rw [integral_add (integrable_const _) (hi.const_mul δ), integral_const_mul]
  simp
theorem BelB.paidTransfer_obey (c : Contract E μ₀) (n : ℕ) (h : Hist Θ A S n)
    (hd : ¬ Deviated h) (z : Belief Θ × A) (y : S × unitInterval) :
    paidTransfer c n h (z.1, z.2, z.2, y.1, y.2) = c.transfer n (h, z.1, z.2) := by
  unfold paidTransfer
  simp [hd, Rec.recAct, Rec.act, Rec.post]
theorem BelB.measurable_append_obey (n : ℕ) (h : Hist Θ A S n) (z : Belief Θ × A) :
    Measurable fun y : S × unitInterval => h.append (z.1, z.2, z.2, y.1, y.2) :=
  (measurable_append n).comp (measurable_const.prodMk (by fun_prop))
theorem recValueAt_obey_eq (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ)
    (h : Hist Θ A S n) (hd : ¬ Deviated h) :
    recValueAt c pen RStrategy.obey n h = ∫ z, obeyValue c pen n h z.1 z.2 ∂(c.stage n h) := by
  have hV := measurable_recValueAt c pen RStrategy.obey (n + 1)
  rw [recValueAt_succ, BelB.integral_step_obey c pen n h hd _ ?_ ((supNorm E.u + E.C) +
    (supNorm E.u + E.C)) ?_]
  · congr 1; funext z
    simp only [Rec.post, Rec.act, BelB.paidTransfer_obey c n h hd]
    unfold obeyValue
    exact BelB.integral_const_add_mul z.1 _ _ _ (hV.comp (BelB.measurable_append_obey n h z))
      _ (fun y => abs_recValueAt_le c pen _ _ _)
  · exact (((measurable_expU E).comp BelB.measurable_post_act).add
      ((measurable_paidTransfer c n).comp measurable_prodMk_left)).const_mul _ |>.add
      ((hV.comp ((measurable_append n).comp measurable_prodMk_left)).const_mul _)
  · intro r
    refine (BelB.abs_comb_le _ _ _ E.δ_pos.le E.δ_lt_one.le).trans (add_le_add ?_ ?_)
    · refine (abs_add_le _ _).trans (add_le_add (abs_expU_le _ _ _) ?_)
      rw [abs_of_nonneg (paidTransfer_nonneg _ _ _ _)]; exact paidTransfer_le _ _ _ _
    · exact abs_recValueAt_le c pen _ _ _
theorem senValueAt_eq (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ) (h : Hist Θ A S n)
    (hd : ¬ Deviated h) :
    senValueAt c pen n h = ∫ z, senObey c pen n h z.1 z.2 ∂(c.stage n h) := by
  have hV := measurable_senValueAt c pen (n + 1)
  rw [senValueAt_succ, BelB.integral_step_obey c pen n h hd _ ?_ ((supNorm E.v + E.k * E.C) +
    (supNorm E.v + E.k * E.C)) ?_]
  · congr 1; funext z
    simp only [Rec.post, Rec.act, BelB.paidTransfer_obey c n h hd]
    unfold senObey
    exact BelB.integral_const_add_mul z.1 _ _ _ (hV.comp (BelB.measurable_append_obey n h z))
      _ (fun y => abs_senValueAt_le c pen _ _)
  · exact (((measurable_expV E).comp BelB.measurable_post_act).sub
      (((measurable_paidTransfer c n).comp measurable_prodMk_left).const_mul _)).const_mul _ |>.add
      ((hV.comp ((measurable_append n).comp measurable_prodMk_left)).const_mul _)
  · intro r
    refine (BelB.abs_comb_le _ _ _ E.δ_pos.le E.δ_lt_one.le).trans (add_le_add ?_ ?_)
    · refine (abs_sub _ _).trans (add_le_add (abs_expV_le _ _ _) ?_)
      rw [abs_mul, abs_of_pos E.k_pos, abs_of_nonneg (paidTransfer_nonneg _ _ _ _)]
      exact mul_le_mul_of_nonneg_left (paidTransfer_le _ _ _ _) E.k_pos.le
    · exact abs_senValueAt_le c pen _ _
theorem transferValueAt_eq (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ)
    (h : Hist Θ A S n) (hd : ¬ Deviated h) :
    transferValueAt c pen n h = ∫ z, trObey c pen n h z.1 z.2 ∂(c.stage n h) := by
  have hV := measurable_transferValueAt c pen (n + 1)
  have hTb : ∀ g : Hist Θ A S (n + 1), |transferValueAt c pen (n + 1) g| ≤ E.C := fun g => by
    rw [abs_of_nonneg (transferValueAt_nonneg _ _ _ _)]; exact transferValueAt_le _ _ _ _
  rw [transferValueAt_succ, BelB.integral_step_obey c pen n h hd _ ?_ (E.C + E.C) ?_]
  · congr 1; funext z
    simp only [BelB.paidTransfer_obey c n h hd]
    unfold trObey
    exact BelB.integral_const_add_mul z.1 _ _ _ (hV.comp (BelB.measurable_append_obey n h z))
      _ (fun y => hTb _)
  · exact ((measurable_paidTransfer c n).comp measurable_prodMk_left).const_mul _ |>.add
      ((hV.comp ((measurable_append n).comp measurable_prodMk_left)).const_mul _)
  · intro r
    refine (BelB.abs_comb_le _ _ _ E.δ_pos.le E.δ_lt_one.le).trans (add_le_add ?_ (hTb _))
    rw [abs_of_nonneg (paidTransfer_nonneg _ _ _ _)]; exact paidTransfer_le _ _ _ _
theorem BelB.measurable_integral_sig {X : Type*} [MeasurableSpace X] (proj : X → Belief Θ)
    (hproj : Measurable proj) (f : X × (S × unitInterval) → ℝ) (hf : Measurable f) :
    Measurable fun x => ∫ y, f (x, y) ∂((E.signalKernel (proj x)).prod
      (volume : Measure unitInterval)) := by
  let κ' : Kernel X (S × unitInterval) :=
    (E.signalKernel.comap proj hproj) ×ₖ Kernel.const X (volume : Measure unitInterval)
  have hκ : ∀ x, κ' x = (E.signalKernel (proj x)).prod (volume : Measure unitInterval) := by
    intro x
    simp only [κ']
    rw [Kernel.prod_apply, Kernel.comap_apply, Kernel.const_apply]
  have := (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := κ')).measurable
  simpa only [hκ] using this
theorem measurable_obeyValue (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ) :
    Measurable fun p : Hist Θ A S n × Belief Θ × A => obeyValue c pen n p.1 p.2.1 p.2.2 := by
  unfold obeyValue
  refine ((((measurable_expU E).comp measurable_snd).add
    (c.transfer_measurable n)).const_mul _).add (Measurable.const_mul ?_ _)
  refine BelB.measurable_integral_sig (E := E) (fun p : Hist Θ A S n × Belief Θ × A => p.2.1)
    (measurable_fst.comp measurable_snd) (fun q => recValueAt c pen RStrategy.obey (n + 1)
      (q.1.1.append (q.1.2.1, q.1.2.2, q.1.2.2, q.2.1, q.2.2))) ?_
  have hq : Measurable fun q : (Hist Θ A S n × Belief Θ × A) × (S × unitInterval) =>
      (q.1.1, ((q.1.2.1, q.1.2.2, q.1.2.2, q.2.1, q.2.2) : Rec Θ A S)) := by fun_prop
  exact (measurable_recValueAt c pen _ (n + 1)).comp ((measurable_append n).comp hq)
theorem measurable_senObey (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ) :
    Measurable fun p : Hist Θ A S n × Belief Θ × A => senObey c pen n p.1 p.2.1 p.2.2 := by
  unfold senObey
  refine ((((measurable_expV E).comp measurable_snd).sub
    ((c.transfer_measurable n).const_mul _)).const_mul _).add (Measurable.const_mul ?_ _)
  refine BelB.measurable_integral_sig (E := E) (fun p : Hist Θ A S n × Belief Θ × A => p.2.1)
    (measurable_fst.comp measurable_snd) (fun q => senValueAt c pen (n + 1)
      (q.1.1.append (q.1.2.1, q.1.2.2, q.1.2.2, q.2.1, q.2.2))) ?_
  have hq : Measurable fun q : (Hist Θ A S n × Belief Θ × A) × (S × unitInterval) =>
      (q.1.1, ((q.1.2.1, q.1.2.2, q.1.2.2, q.2.1, q.2.2) : Rec Θ A S)) := by fun_prop
  exact (measurable_senValueAt c pen (n + 1)).comp ((measurable_append n).comp hq)
theorem BelB.disc_path (c : Contract E μ₀) (pen : PenalCode Θ A S) (F : ℕ → Path Θ A S → ℝ)
    (M : ℝ) (hF : ∀ k x, |F k x| ≤ M) (hFm : ∀ k, Measurable (F k)) :
    discounted E.δ (pathLaw c pen RStrategy.obey) F 0 =
      ∫ h, discounted E.δ (contLaw c pen RStrategy.obey 0 h) F 0 ∂(histLaw c pen 0) := by
  have h0 := E.δ_pos.le
  have h1 := E.δ_lt_one
  have := isProbabilityMeasure_histLaw c pen 0
  have hP : pathLaw c pen RStrategy.obey =
      (histLaw c pen 0).bind (contLaw c pen RStrategy.obey 0) :=
    pathLaw_eq_bind c pen _ 0
  have hj : ∀ j, ∫ x, F j x ∂(pathLaw c pen RStrategy.obey) =
      ∫ h, ∫ x, F j x ∂(contLaw c pen RStrategy.obey 0 h) ∂(histLaw c pen 0) := by
    intro j
    rw [hP]
    exact BelB.integral_bind_of_bdd _ _ (measurable_contLaw c pen _ 0)
      (fun h => isProbabilityMeasure_contLaw c pen _ 0 h) _ (hFm j) M (hF j)
  have hb : ∀ j h, |∫ x, F j x ∂(contLaw c pen RStrategy.obey 0 h)| ≤ M := fun j h =>
    @BelB.abs_integral_le_of_bdd _ _ _ (isProbabilityMeasure_contLaw c pen _ 0 h) _ _ (hF j)
  have hm : ∀ j, Measurable fun h => ∫ x, F j x ∂(contLaw c pen RStrategy.obey 0 h) := fun j =>
    BelB.measurable_integral_traj (stepKernel c pen RStrategy.obey) _ (hFm j) 0
  unfold discounted
  simp only [zero_add]
  simp_rw [hj]
  have hint : ∀ j, Integrable (fun h => E.δ ^ j * ∫ x, F j x ∂(contLaw c pen RStrategy.obey 0 h))
      (histLaw c pen 0) := fun j =>
    Integrable.of_bound ((hm j).const_mul _).aestronglyMeasurable (E.δ ^ j * M)
      (Filter.Eventually.of_forall fun h => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_left (hb j h) (pow_nonneg h0 j))
  have hsum : Summable fun j => ∫ h, ‖E.δ ^ j * ∫ x, F j x ∂(contLaw c pen RStrategy.obey 0 h)‖
      ∂(histLaw c pen 0) := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _)
      (fun j => ?_) ((summable_geometric_of_lt_one h0 h1).mul_right M)
    have : ∀ h, ‖E.δ ^ j * ∫ x, F j x ∂(contLaw c pen RStrategy.obey 0 h)‖ ≤ E.δ ^ j * M :=
      fun h => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_left (hb j h) (pow_nonneg h0 j)
    calc _ ≤ ∫ h, E.δ ^ j * M ∂(histLaw c pen 0) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall this)
      _ = E.δ ^ j * M := by simp
  rw [integral_const_mul]
  congr 1
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  congr 1; funext j; rw [integral_const_mul]
theorem senValue_eq_integral (c : Contract E μ₀) (pen : PenalCode Θ A S) :
    senValue c pen = ∫ h, senValueAt c pen 0 h ∂(histLaw c pen 0) :=
  BelB.disc_path c pen _ _ (BelB.abs_senderFlow_le c) (measurable_senderFlow c)
theorem recValue_eq_integral (c : Contract E μ₀) (pen : PenalCode Θ A S) :
    recValue c pen = ∫ h, recValueAt c pen RStrategy.obey 0 h ∂(histLaw c pen 0) :=
  BelB.disc_path c pen _ _ (BelB.abs_receiverFlow_le c) (measurable_receiverFlow c)
theorem recValueAt_eq_tsum (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (n : ℕ) (h : Hist Θ A S n) :
    recValueAt c pen σR n h = (1 - E.δ) * ∑' j : ℕ, E.δ ^ j *
      ∫ x, receiverFlow c (n + j) x ∂(contLaw c pen σR n h) := rfl
theorem ae_histLaw_zero_eq (c : Contract E μ₀) (pen : PenalCode Θ A S) :
    ∀ᵐ h ∂histLaw c pen 0, ¬ Deviated h := ae_notDeviated_histLaw c pen 0
end Values
end PPA
end PayPersuade


