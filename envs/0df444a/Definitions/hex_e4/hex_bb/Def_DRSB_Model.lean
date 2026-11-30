-- Prove2me | Definitions.hex_e4.hex_bb.Def_DRSB_Model
-- name    : DRSB_Model
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:33:33.926617+00:00
-- url     : https://prove2.me/theorems/e4bba093-e85f-5da5-a05a-e0dc0d1efea7
-- title:
--   Martingale data of an admissible pair and step controls
-- statement:
--   The martingale data $(M,a)=(X-X_0+\int_0^\cdot\alpha\cdot\mathbf 1,\ |\sigma(\beta)|^2)$ of an admissible pair, and deterministic dyadic step controls.
--
--   Part of the Lean library proving the second-best value formula of Proposition 3.2.
-- source:
--   Aïd, Possamaï, Touzi, Optimal electricity demand response contracting with responsiveness incentives, arXiv:1810.09063v3, Proposition 3.2 (p. 11) and Appendix A.3 (pp. 28-31)

import Definitions.hex_a5.hex_ae.Def_DRSB_Defs
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DemandResponse.SecondBest
namespace DRX
variable {N d : ℕ}
section model_helpers
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
theorem model_prog_comp {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {u : Set.Icc (0 : ℝ) T → Ω → β} (hu : IsStronglyProgressive 𝓕 u) {g : ℝ × β → ℝ}
    (hg : Measurable g) :
    IsStronglyProgressive 𝓕 (fun t ω => g ((t : ℝ), u t ω)) := by
  intro i
  have h1 := (hu i).measurable
  exact (hg.comp ((measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
    h1)).stronglyMeasurable
theorem model_prog_det {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β] {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {g : ℝ → β} (hg : Measurable g) :
    IsStronglyProgressive 𝓕 (fun t (_ : Ω) => g (t : ℝ)) := by
  intro i
  exact (hg.comp (measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)))
    |>.stronglyMeasurable
theorem model_section {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ} (hT : 0 ≤ T)
    {u : Set.Icc (0 : ℝ) T → Ω → β} (hu : IsStronglyProgressive 𝓕 u) (ω : Ω) :
    Measurable (fun s : ℝ => u (Set.projIcc 0 T hT s) ω) := by
  have h1 := (hu ⟨T, hT, le_rfl⟩).measurable
  have h3 : Measurable (fun p : Set.Iic (⟨T, hT, le_rfl⟩ : Set.Icc (0 : ℝ) T) => u p ω) :=
    h1.comp measurable_prodMk_right
  have h2 : Measurable (fun s : ℝ =>
      (⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).2.2⟩ : Set.Iic (⟨T, hT, le_rfl⟩ :
        Set.Icc (0 : ℝ) T))) := by
    refine Measurable.subtype_mk ?_
    exact (continuous_projIcc).measurable
  exact h3.comp h2
theorem model_ii {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ s, |f s| ≤ B) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := B)).mono_fun hf.aestronglyMeasurable
    (ae_of_all _ fun s => ?_)
  simp only [Real.norm_eq_abs]
  exact (hb s).trans (le_abs_self B)
end model_helpers
theorem model_sigmaSq_nonneg (P : Params N d) {b : Fin d → ℝ} (hb : b ∈ EffB P) :
    0 ≤ sigmaSq P b := by
  unfold sigmaSq
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) (le_trans P.hε.le (hb j).1)
theorem model_sigmaSq_le (P : Params N d) {b : Fin d → ℝ} (hb : b ∈ EffB P) :
    sigmaSq P b ≤ ∑ j, P.σ j ^ 2 := by
  unfold sigmaSq
  exact Finset.sum_le_sum fun j _ => by
    have := (hb j).2
    nlinarith [sq_nonneg (P.σ j)]
theorem model_sum_alpha_abs (P : Params N d) {a : Fin N → ℝ} (ha : a ∈ EffA P) :
    |∑ i, a i| ≤ ∑ i, P.μ i * P.Amax := by
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => (ha i).1)]
  exact Finset.sum_le_sum fun i _ => (ha i).2
theorem model_measurable_sigmaSq (P : Params N d) :
    Measurable (fun b : Fin d → ℝ => sigmaSq P b) := by
  unfold sigmaSq; fun_prop
theorem model_cont (P : Params N d) (ν : Control P) (ω : PathSpace P.T) :
    Continuous (fun t : Set.Icc (0 : ℝ) P.T => driftCompensated P ν t ω) := by
  unfold driftCompensated
  have hm : Measurable (fun s : ℝ => ∑ i, ν.α (clampT P s) ω i) := by
    have := model_section (𝓕 := canonFilt P.T) P.hT.le
      (model_prog_comp (g := fun x : ℝ × (Fin N → ℝ) => ∑ i, x.2 i) ν.α_prog (by fun_prop)) ω
    exact this
  have hint : ∀ a b, IntervalIntegrable (fun s : ℝ => ∑ i, ν.α (clampT P s) ω i) volume a b :=
    model_ii hm (fun s => model_sum_alpha_abs P (ν.α_mem _ _))
  have hc := intervalIntegral.continuous_primitive hint 0
  refine (ω.continuous.sub continuous_const).add ?_
  exact hc.comp continuous_subtype_val
noncomputable def mdOf (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) : DRS.MD P.T (canonFilt P.T) Q where
  hT := P.hT
  M := driftCompensated P ν
  a := fun t ω => sigmaSq P (ν.β t ω)
  S := ∑ j, P.σ j ^ 2
  cont := model_cont P ν
  a_nonneg := fun t ω => model_sigmaSq_nonneg P (ν.β_mem t ω)
  a_le := fun t ω => model_sigmaSq_le P (ν.β_mem t ω)
  a_prog := model_prog_comp (g := fun x : ℝ × (Fin d → ℝ) => sigmaSq P x.2) ν.β_prog
    ((model_measurable_sigmaSq P).comp measurable_snd)
  mart := h.2.2.1
  mart2 := h.2.2.2
theorem model_measurable_cellIdx (T : ℝ) (n : ℕ) : Measurable (cellIdx T n) := by
  unfold cellIdx
  exact (measurable_from_nat (f := fun k : ℕ => k - 1)).comp
    (Measurable.nat_ceil (by fun_prop))
noncomputable def stepControl (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ)
    (b : ℕ → Fin d → ℝ) (ha : ∀ k, a k ∈ EffA P) (hb : ∀ k, b k ∈ EffB P) : Control P where
  α t _ := a (cellIdx P.T n t)
  β t _ := b (cellIdx P.T n t)
  α_mem _ _ := ha _
  β_mem _ _ := hb _
  α_prog := model_prog_det (g := fun t => a (cellIdx P.T n t))
    ((measurable_from_nat (f := a)).comp (model_measurable_cellIdx P.T n))
  β_prog := model_prog_det (g := fun t => b (cellIdx P.T n t))
    ((measurable_from_nat (f := b)).comp (model_measurable_cellIdx P.T n))
end DRX
end DemandResponse.SecondBest


