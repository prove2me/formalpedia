-- Prove2me | Definitions.hex_2e.hex_01.Def_BauerleRiederMDP_PartialObs_TWLib
-- name    : BauerleRiederMDP_PartialObs_TWLib
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T08:49:31.036693+00:00
-- url     : https://prove2.me/theorems/2e014c36-1ec5-4868-b756-5c8122736dfa
-- title:
--   Support library: filter property, extended expectations and no-arbitrage geometry for Theorem 6.1.1
-- statement:
--   Support library for Theorem 6.1.1 of Bäuerle and Rieder, which concerns terminal wealth under partial observation.
--
--   It defines the predictive law $\bar Q(\rho)=\int Q^R(\cdot\mid y)\,\rho(dy)$ and the one-step operator $Q v(x,\rho,a)=\int v\big((1+i)(x+a\cdot z),\Phi(\rho,z)\big)\,\bar Q(\rho)(dz)$. It also defines the Bellman value functions $W_0=U$ and $W_{n+1}(x,\rho)=\sup_{a\in D(x)}Q W_n(x,\rho,a)$. Two further objects are the relaxed admissible set $\bar D(x)=\{a: x+a\cdot R\ge0\ \text{a.s.}\}$ and a projection along the redundant directions $\{a: a\cdot R=0\ \text{a.s.}\}$.
--
--   The library proves:
--
--   1. Measurability of the Bayes operator, the filter and the predictive law in the Giry $\sigma$-algebra.
--   2. The filter property: the market law of the returns equals their law in the filtered model.
--   3. Calculus for extended expectations $\int f^+-\int f^-$: Tonelli, monotone and reverse Fatou limits.
--   4. Consequences of Assumption (FM): no arbitrage gives compactness of $\bar D(x)$ modulo redundant directions and the backward admissibility step.
--
--   These results reduce the partially observed portfolio problem to a Bellman equation in wealth and filter.
-- source:
--   Bäuerle & Rieder, Markov Decision Processes with Applications to Finance (2011), §5.2–5.3 (pp.151–159) and §6.1 (pp.175–177), Theorem 6.1.1

import Mathlib
import Definitions.hex_64.hex_0a.Def_BauerleRiederMDP_PartialObs_FM61
import Definitions.hex_c4.hex_5c.Def_BauerleRiederMDP_PartialObs_IsUtility
import Definitions.hex_86.hex_d1.Def_BauerleRiederMDP_PartialObs_J
import Definitions.hex_7e.hex_eb.Def_BauerleRiederMDP_PartialObs_twValue
import Definitions.hex_44.hex_00.Def_BauerleRiederMDP_PartialObs_IsMaximizer
import Definitions.hex_f4.hex_3d.Def_BauerleRiederMDP_PartialObs_markovStrategy
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix
namespace BauerleRiederMDP.PartialObs.TW
open BauerleRiederMDP.RegimeSwitching (eint)
variable {EY : Type*} [MeasurableSpace EY] {d : ℕ}
noncomputable def pred (M : Market EY d) (ρ : ProbabilityMeasure EY) : Measure (Fin d → ℝ) :=
  (ρ : Measure EY).bind M.QR
noncomputable def Qp (M : Market EY d) (i : ℝ) (v : ℝ → ProbabilityMeasure EY → EReal)
    (x : ℝ) (ρ : ProbabilityMeasure EY) (a : Fin d → ℝ) : EReal :=
  eint (pred M ρ) (fun z => v ((1 + i) * (x + a ⬝ᵥ z)) (M.Phi ρ z))
noncomputable def W (M : Market EY d) (i : ℝ) (domU : Set ℝ) (U : ℝ → ℝ) :
    ℕ → ℝ → ProbabilityMeasure EY → EReal
  | 0 => fun x _ => ((U x : ℝ) : EReal)
  | n + 1 => fun x ρ => ⨆ a ∈ Dset M i domU x, Qp M i (W M i domU U n) x ρ a
noncomputable def Wt (M : Market EY d) (i : ℝ) (domU : Set ℝ) (U : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (ρ : ProbabilityMeasure EY) : EReal :=
  domU.indicator (fun x' => W M i domU U n x' ρ) x
noncomputable def c0 (domU : Set ℝ) (U : ℝ → ℝ) : EReal := ⨅ x ∈ domU, ((U x : ℝ) : EReal)
noncomputable def Wb (M : Market EY d) (i : ℝ) (domU : Set ℝ) (U : ℝ → ℝ) (n : ℕ) (w : ℝ)
    (ρ : ProbabilityMeasure EY) : EReal :=
  if 0 < w then W M i domU U n w ρ else if w = 0 then c0 domU U else ⊥
def Dbar (M : Market EY d) (x : ℝ) : Set (Fin d → ℝ) :=
  {a | ∀ y, ∀ᵐ z ∂M.QR y, 0 ≤ x + a ⬝ᵥ z}
noncomputable def Qb (M : Market EY d) (i : ℝ) (domU : Set ℝ) (U : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (ρ : ProbabilityMeasure EY) (a : Fin d → ℝ) : EReal :=
  eint (pred M ρ) (fun z => Wb M i domU U n ((1 + i) * (x + a ⬝ᵥ z)) (M.Phi ρ z))
def kerL (M : Market EY d) : Submodule ℝ (Fin d → ℝ) where
  carrier := {a | ∀ y, ∀ᵐ z ∂M.QR y, a ⬝ᵥ z = 0}
  add_mem' := by
    intro a b ha hb y
    filter_upwards [ha y, hb y] with z h1 h2
    simp [add_dotProduct, h1, h2]
  zero_mem' := by
    intro y
    exact Filter.Eventually.of_forall (fun z => by simp)
  smul_mem' := by
    intro c a ha y
    filter_upwards [ha y] with z h1
    simp [smul_dotProduct, h1]
noncomputable def kerC (M : Market EY d) : Submodule ℝ (Fin d → ℝ) :=
  Classical.choose (Submodule.exists_isCompl (kerL M))
theorem isCompl_kerL (M : Market EY d) : IsCompl (kerL M) (kerC M) :=
  Classical.choose_spec (Submodule.exists_isCompl (kerL M))
noncomputable def prj (M : Market EY d) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  (kerC M).subtype ∘ₗ Submodule.linearProjOfIsCompl (kerC M) (kerL M) (isCompl_kerL M).symm
structure Hyp (M : Market EY d) (i : ℝ) (domU : Set ℝ) (U : ℝ → ℝ) : Prop where
  hi : 0 ≤ i
  hdomU : domU = Set.Ici 0 ∨ domU = Set.Ioi 0
  hU : IsUtility domU U
  hFM : FM61 M
  hD : ∀ (x : ℝ) (y y' : EY),
      {a : Fin d → ℝ | ∀ᵐ z ∂M.QR y, (1 + i) * (x + a ⬝ᵥ z) ∈ domU} =
        {a : Fin d → ℝ | ∀ᵐ z ∂M.QR y', (1 + i) * (x + a ⬝ᵥ z) ∈ domU}
structure WGood (M : Market EY d) (i : ℝ) (domU : Set ℝ) (U : ℝ → ℝ) (n : ℕ) : Prop where
  fin : ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY,
    W M i domU U n x ρ ≠ ⊥ ∧ W M i domU U n x ρ ≠ ⊤
  lower : ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY,
    ((U ((1 + i) ^ n * x) : ℝ) : EReal) ≤ W M i domU U n x ρ
  upper : ∃ A B : ℝ, 0 ≤ B ∧ ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY,
    W M i domU U n x ρ ≤ ((A + B * x : ℝ) : EReal)
  meas : Measurable (fun p : ℝ × ProbabilityMeasure EY => Wt M i domU U n p.1 p.2)
  mono : ∀ ρ : ProbabilityMeasure EY, StrictMonoOn (fun x => W M i domU U n x ρ) domU
  conc : ∀ ρ : ProbabilityMeasure EY,
    StrictConcaveOn ℝ domU (fun x => (W M i domU U n x ρ).toReal)
  cont : ∀ ρ : ProbabilityMeasure EY, ContinuousOn (fun x => W M i domU U n x ρ) domU
  lim0 : ∀ ρ : ProbabilityMeasure EY,
    Tendsto (fun x => W M i domU U n x ρ) (𝓝[>] 0) (𝓝 (c0 domU U))
  zero : domU = Set.Ici 0 → ∀ ρ : ProbabilityMeasure EY, W M i domU U n 0 ρ = ((U 0 : ℝ) : EReal)
end BauerleRiederMDP.PartialObs.TW

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix
namespace BauerleRiederMDP.PartialObs.TW
variable {EY : Type*} [MeasurableSpace EY] {d : ℕ}
theorem A_measurable_G (M : Market EY d) :
    Measurable (fun q : (ProbabilityMeasure EY × (Fin d → ℝ)) × EY =>
      ∫⁻ y, M.qR y q.1.2 * M.qY y q.2 ∂(q.1.1 : Measure EY)) := by
  let κ : Kernel ((ProbabilityMeasure EY × (Fin d → ℝ)) × EY) EY :=
    ⟨fun q => (q.1.1 : Measure EY), measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)⟩
  have : IsMarkovKernel κ := ⟨fun q => by simp only [κ]; exact q.1.1.2⟩
  have hF : Measurable (Function.uncurry fun (q : (ProbabilityMeasure EY × (Fin d → ℝ)) × EY)
      (y : EY) => M.qR y q.1.2 * M.qY y q.2) := by
    have h1 := M.measurable_qR
    have h2 := M.measurable_qY
    refine Measurable.mul ?_ ?_
    · exact h1.comp (measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst)))
    · exact h2.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  exact hF.lintegral_kernel_prod_right (κ := κ)
noncomputable def A_cst (M : Market EY d) (ρ : ProbabilityMeasure EY) (z : Fin d → ℝ) : ℝ≥0∞ :=
  ∫⁻ y', ∫⁻ y, M.qR y z * M.qY y y' ∂(ρ : Measure EY) ∂M.nu
theorem A_Phi_pos (M : Market EY d) (ρ : ProbabilityMeasure EY) (z : Fin d → ℝ)
    (h : A_cst M ρ z ≠ 0 ∧ A_cst M ρ z ≠ ⊤) :
    (M.Phi ρ z : Measure EY) = (A_cst M ρ z)⁻¹ •
      M.nu.withDensity (fun y' => ∫⁻ y, M.qR y z * M.qY y y' ∂(ρ : Measure EY)) := by
  have e : M.Phi ρ z = _ := dif_pos h
  rw [e]
  rfl
theorem A_Phi_neg (M : Market EY d) (ρ : ProbabilityMeasure EY) (z : Fin d → ℝ)
    (h : ¬ (A_cst M ρ z ≠ 0 ∧ A_cst M ρ z ≠ ⊤)) : M.Phi ρ z = ρ := by
  unfold Market.Phi
  unfold A_cst at h
  exact dif_neg h
theorem measurable_Phi (M : Market EY d) :
    Measurable (fun p : ProbabilityMeasure EY × (Fin d → ℝ) => M.Phi p.1 p.2) := by
  have hG := A_measurable_G M
  have hc : Measurable (fun p : ProbabilityMeasure EY × (Fin d → ℝ) =>
      ∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) := by
    have := M.sigmaFinite_nu
    exact hG.lintegral_prod_right'
  have hcoe : Measurable (fun p : ProbabilityMeasure EY × (Fin d → ℝ) =>
      ((M.Phi p.1 p.2 : ProbabilityMeasure EY) : Measure EY)) := by
    classical
    refine Measure.measurable_of_measurable_coe _ (fun C hC => ?_)
    have hS : MeasurableSet {p : ProbabilityMeasure EY × (Fin d → ℝ) |
        (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) ≠ 0 ∧
        (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) ≠ ⊤} :=
      (hc (measurableSet_singleton 0).compl).inter (hc (measurableSet_singleton ⊤).compl)
    have hI : Measurable (fun p : ProbabilityMeasure EY × (Fin d → ℝ) =>
        ∫⁻ y' in C, ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) := by
      have := M.sigmaFinite_nu
      exact hG.lintegral_prod_right'
    have heq : (fun p : ProbabilityMeasure EY × (Fin d → ℝ) =>
        ((M.Phi p.1 p.2 : ProbabilityMeasure EY) : Measure EY) C) =
        Set.piecewise {p : ProbabilityMeasure EY × (Fin d → ℝ) |
        (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) ≠ 0 ∧
        (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) ≠ ⊤}
          (fun p => (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu)⁻¹ *
            ∫⁻ y' in C, ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu)
          (fun p => (p.1 : Measure EY) C) := by
      funext p
      by_cases h : A_cst M p.1 p.2 ≠ 0 ∧ A_cst M p.1 p.2 ≠ ⊤
      · unfold Set.piecewise
        rw [if_pos (by exact h), A_Phi_pos M _ _ h, Measure.smul_apply, withDensity_apply _ hC,
          smul_eq_mul]
        rfl
      · unfold Set.piecewise
        rw [if_neg (by exact h), A_Phi_neg M _ _ h]
    rw [heq]
    refine Measurable.piecewise hS ((hc.inv).mul hI) ?_
    exact (Measure.measurable_coe hC).comp (measurable_subtype_coe.comp measurable_fst)
  exact hcoe.subtype_mk
theorem measurable_filter (M : Market EY d) (n : ℕ) :
    Measurable (fun p : ProbabilityMeasure EY × (Fin n → Fin d → ℝ) => M.filter p.1 n p.2) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    have hinit : Measurable (fun r : Fin (n + 1) → Fin d → ℝ => Fin.init r) :=
      measurable_pi_lambda _ (fun k => measurable_pi_apply _)
    have : Measurable (fun p : ProbabilityMeasure EY × (Fin (n + 1) → Fin d → ℝ) =>
        (M.filter p.1 n (Fin.init p.2), p.2 (Fin.last n))) :=
      (ih.comp (measurable_fst.prodMk (hinit.comp measurable_snd))).prodMk
        ((measurable_pi_apply _).comp measurable_snd)
    exact (measurable_Phi M).comp this
theorem filter_cons (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) (z : Fin d → ℝ)
    (r : Fin n → Fin d → ℝ) : M.filter ρ (n + 1) (Fin.cons z r) = M.filter (M.Phi ρ z) n r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show M.Phi (M.filter ρ (n + 1) (Fin.init (Fin.cons z r : Fin (n+2) → Fin d → ℝ))) ((Fin.cons z r : Fin (n+2) → Fin d → ℝ) (Fin.last (n + 1))) =
      M.Phi (M.filter (M.Phi ρ z) n (Fin.init r)) (r (Fin.last n))
    have h1 : (Fin.init (Fin.cons z r : Fin (n+2) → Fin d → ℝ) : Fin (n+1) → Fin d → ℝ) = (Fin.cons z (Fin.init r) : Fin (n+1) → Fin d → ℝ) := by
      ext k : 1
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [Fin.init]
      · simp [Fin.init]
    rw [h1, ih, Fin.cons_last]
instance isProbabilityMeasure_pred (M : Market EY d) (ρ : ProbabilityMeasure EY) :
    IsProbabilityMeasure (pred M ρ) := by
  constructor
  rw [pred, Measure.bind_apply MeasurableSet.univ M.QR.measurable.aemeasurable]
  simp
theorem measurable_pred (M : Market EY d) :
    Measurable (fun ρ : ProbabilityMeasure EY => pred M ρ) :=
  (Measure.measurable_bind' M.QR.measurable).comp measurable_subtype_coe
noncomputable def predK (M : Market EY d) : Kernel (ProbabilityMeasure EY) (Fin d → ℝ) :=
  ⟨fun ρ => pred M ρ, measurable_pred M⟩
instance (M : Market EY d) : IsMarkovKernel (predK M) :=
  ⟨fun ρ => isProbabilityMeasure_pred M ρ⟩
theorem predK_apply (M : Market EY d) (ρ : ProbabilityMeasure EY) : predK M ρ = pred M ρ := rfl
theorem measurable_lintegral_pred (M : Market EY d) {α : Type*} [MeasurableSpace α]
    {F : α → (Fin d → ℝ) → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    {g : α → ProbabilityMeasure EY} (hg : Measurable g) :
    Measurable (fun a => ∫⁻ z, F a z ∂pred M (g a)) :=
  hF.lintegral_kernel_prod_right (κ := (predK M).comap g hg)
theorem pred_apply (M : Market EY d) (ρ : ProbabilityMeasure EY) {S : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) : pred M ρ S = ∫⁻ y, M.QR y S ∂(ρ : Measure EY) :=
  Measure.bind_apply hS M.QR.measurable.aemeasurable
theorem ae_pred_iff (M : Market EY d) (ρ : ProbabilityMeasure EY) {S : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) :
    (∀ᵐ z ∂pred M ρ, z ∈ S) ↔ ∀ᵐ y ∂(ρ : Measure EY), ∀ᵐ z ∂M.QR y, z ∈ S := by
  rw [ae_iff]
  have h1 : {a | ¬ a ∈ S} = Sᶜ := rfl
  rw [h1, pred_apply M ρ hS.compl,
    lintegral_eq_zero_iff (Kernel.measurable_coe M.QR hS.compl)]
  simp only [Filter.EventuallyEq, Pi.zero_apply]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun y => ?_)
  rw [ae_iff]
  rfl
theorem ae_pred_of_forall (M : Market EY d) (ρ : ProbabilityMeasure EY) {S : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) (h : ∀ y, ∀ᵐ z ∂M.QR y, z ∈ S) : ∀ᵐ z ∂pred M ρ, z ∈ S :=
  (ae_pred_iff M ρ hS).2 (Filter.Eventually.of_forall h)
theorem exists_of_ae_pred (M : Market EY d) (ρ : ProbabilityMeasure EY) {S : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) (h : ∀ᵐ z ∂pred M ρ, z ∈ S) : ∃ y, ∀ᵐ z ∂M.QR y, z ∈ S :=
  ((ae_pred_iff M ρ hS).1 h).exists
theorem lintegral_pred (M : Market EY d) (ρ : ProbabilityMeasure EY) {f : (Fin d → ℝ) → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ z, f z ∂pred M ρ = ∫⁻ y, ∫⁻ z, f z ∂M.QR y ∂(ρ : Measure EY) :=
  Measure.lintegral_bind M.QR.measurable.aemeasurable hf.aemeasurable
theorem A_measurable_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α β) [IsSFiniteKernel κ] {g : α → β → γ}
    (hg : Measurable (Function.uncurry g)) : Measurable (fun a => (κ a).map (g a)) := by
  refine Measure.measurable_of_measurable_coe _ (fun S hS => ?_)
  have hga : ∀ a, Measurable (g a) := fun a => hg.comp measurable_prodMk_left
  have : (fun a => (κ a).map (g a) S) = fun a => ∫⁻ b, S.indicator 1 (g a b) ∂κ a := by
    funext a
    rw [Measure.map_apply (hga a) hS, ← lintegral_indicator_one (hga a hS)]
    rfl
  rw [this]
  exact Measurable.lintegral_kernel_prod_right (f := fun a b => S.indicator 1 (g a b))
    ((measurable_one.indicator hS).comp hg)
theorem A_measurable_snoc (n : ℕ) :
    Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin d → ℝ) =>
      (Fin.snoc p.1 p.2 : Fin (n + 1) → Fin d → ℝ)) := by
  refine measurable_pi_lambda _ (fun k => ?_)
  induction k using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact measurable_snd
  | cast j => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst
theorem A_measurable_cons (n : ℕ) :
    Measurable (fun p : (Fin d → ℝ) × (Fin n → Fin d → ℝ) =>
      (Fin.cons p.1 p.2 : Fin (n + 1) → Fin d → ℝ)) := by
  refine measurable_pi_lambda _ (fun k => ?_)
  induction k using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact measurable_fst
  | succ j => simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd
theorem A_measurable_snoc_r (n : ℕ) (r : Fin n → Fin d → ℝ) :
    Measurable (fun w : Fin d → ℝ => (Fin.snoc r w : Fin (n + 1) → Fin d → ℝ)) :=
  (A_measurable_snoc n).comp (measurable_const.prodMk measurable_id)
theorem A_measurable_cons_z (n : ℕ) (z : Fin d → ℝ) :
    Measurable (fun r : Fin n → Fin d → ℝ => (Fin.cons z r : Fin (n + 1) → Fin d → ℝ)) :=
  (A_measurable_cons n).comp (measurable_const.prodMk measurable_id)
theorem A_measurable_filter_r (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) :
    Measurable (fun r : Fin n → Fin d → ℝ => M.filter ρ n r) :=
  (measurable_filter M n).comp (measurable_const.prodMk measurable_id)
theorem A_measurable_stepKernel (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) :
    Measurable (fun r : Fin n → Fin d → ℝ =>
      (pred M (M.filter ρ n r)).map (fun w => (Fin.snoc r w : Fin (n + 1) → Fin d → ℝ))) :=
  A_measurable_map ((predK M).comap _ (A_measurable_filter_r M ρ n))
    (g := fun r w => (Fin.snoc r w : Fin (n + 1) → Fin d → ℝ)) (A_measurable_snoc n)
theorem A_filteredLaw_succ (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) :
    M.filteredLaw ρ (n + 1) = (M.filteredLaw ρ n).bind (fun r =>
      (pred M (M.filter ρ n r)).map (fun w => (Fin.snoc r w : Fin (n + 1) → Fin d → ℝ))) := rfl
theorem A_lintegral_snoc (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ)
    {f : (Fin (n + 1) → Fin d → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r, f r ∂M.filteredLaw ρ (n + 1) =
      ∫⁻ r, ∫⁻ w, f (Fin.snoc r w) ∂pred M (M.filter ρ n r) ∂M.filteredLaw ρ n := by
  rw [A_filteredLaw_succ, Measure.lintegral_bind (A_measurable_stepKernel M ρ n).aemeasurable
    hf.aemeasurable]
  refine lintegral_congr (fun r => ?_)
  rw [lintegral_map hf (A_measurable_snoc_r n r)]
instance isProbabilityMeasure_filteredLaw (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) :
    IsProbabilityMeasure (M.filteredLaw ρ n) := by
  induction n with
  | zero =>
    show IsProbabilityMeasure (Measure.dirac _)
    infer_instance
  | succ n ih =>
    constructor
    rw [A_filteredLaw_succ, Measure.bind_apply MeasurableSet.univ
      (A_measurable_stepKernel M ρ n).aemeasurable]
    have : ∀ r : Fin n → Fin d → ℝ, ((pred M (M.filter ρ n r)).map
        (fun w => (Fin.snoc r w : Fin (n + 1) → Fin d → ℝ))) Set.univ = 1 := by
      intro r
      rw [Measure.map_apply (A_measurable_snoc_r n r) MeasurableSet.univ]
      simp
    simp only [this, lintegral_const, measure_univ, mul_one]
theorem measurable_filteredLaw (M : Market EY d) (n : ℕ) :
    Measurable (fun ρ : ProbabilityMeasure EY => M.filteredLaw ρ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine Measure.measurable_of_measurable_coe _ (fun S hS => ?_)
    let K : Kernel (ProbabilityMeasure EY) (Fin n → Fin d → ℝ) := ⟨fun ρ => M.filteredLaw ρ n, ih⟩
    have : IsMarkovKernel K := ⟨fun ρ => isProbabilityMeasure_filteredLaw M ρ n⟩
    have hval : (fun ρ => M.filteredLaw ρ (n + 1) S) = fun ρ =>
        ∫⁻ r, ∫⁻ w, S.indicator 1 (Fin.snoc r w : Fin (n + 1) → Fin d → ℝ)
          ∂pred M (M.filter ρ n r) ∂K ρ := by
      funext ρ
      rw [← lintegral_indicator_one hS, A_lintegral_snoc M ρ n (measurable_one.indicator hS)]
      rfl
    rw [hval]
    have hin : Measurable (fun q : ProbabilityMeasure EY × (Fin n → Fin d → ℝ) =>
        ∫⁻ w, S.indicator 1 (Fin.snoc q.2 w : Fin (n + 1) → Fin d → ℝ) ∂pred M (M.filter q.1 n q.2)) := by
      refine measurable_lintegral_pred M (F := fun q w =>
        S.indicator 1 (Fin.snoc q.2 w : Fin (n + 1) → Fin d → ℝ)) ?_ (measurable_filter M n)
      exact (measurable_one.indicator hS).comp ((A_measurable_snoc n).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact hin.lintegral_kernel_prod_right' (κ := K)
noncomputable def A_flK (M : Market EY d) (n : ℕ) :
    Kernel (ProbabilityMeasure EY) (Fin n → Fin d → ℝ) :=
  ⟨fun ρ => M.filteredLaw ρ n, measurable_filteredLaw M n⟩
instance (M : Market EY d) (n : ℕ) : IsMarkovKernel (A_flK M n) :=
  ⟨fun ρ => isProbabilityMeasure_filteredLaw M ρ n⟩
theorem A_measurable_Phi_z (M : Market EY d) (ρ : ProbabilityMeasure EY) :
    Measurable (fun z : Fin d → ℝ => M.Phi ρ z) :=
  (measurable_Phi M).comp (measurable_const.prodMk measurable_id)
theorem measurable_consKernel (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) :
    Measurable (fun z : Fin d → ℝ => (M.filteredLaw (M.Phi ρ z) n).map
        (fun r : Fin n → Fin d → ℝ => (Fin.cons z r : Fin (n + 1) → Fin d → ℝ))) :=
  A_measurable_map ((A_flK M n).comap _ (A_measurable_Phi_z M ρ))
    (g := fun z r => (Fin.cons z r : Fin (n + 1) → Fin d → ℝ)) (A_measurable_cons n)
theorem A_lintegral_cons (M : Market EY d) (n : ℕ) : ∀ (ρ : ProbabilityMeasure EY)
    (f : (Fin (n + 1) → Fin d → ℝ) → ℝ≥0∞), Measurable f →
    ∫⁻ r, f r ∂M.filteredLaw ρ (n + 1) =
      ∫⁻ z, ∫⁻ r, f (Fin.cons z r) ∂M.filteredLaw (M.Phi ρ z) n ∂pred M ρ := by
  induction n with
  | zero =>
    intro ρ f hf
    rw [A_lintegral_snoc M ρ 0 hf]
    show ∫⁻ r, _ ∂Measure.dirac _ = ∫⁻ z, ∫⁻ r, _ ∂Measure.dirac _ ∂pred M ρ
    simp only [lintegral_dirac]
    refine lintegral_congr (fun w => ?_)
    congr 1
    funext k
    have : k = Fin.last 0 := Fin.ext (by have := k.isLt; simp only [Fin.val_last]; omega)
    subst this
    rfl
  | succ n ih =>
    intro ρ f hf
    have hH : Measurable (fun r : Fin (n + 1) → Fin d → ℝ =>
        ∫⁻ w, f (Fin.snoc r w) ∂pred M (M.filter ρ (n + 1) r)) :=
      measurable_lintegral_pred M (F := fun r w => f (Fin.snoc r w))
        (hf.comp (A_measurable_snoc (n + 1))) (A_measurable_filter_r M ρ (n + 1))
    rw [A_lintegral_snoc M ρ (n + 1) hf, ih ρ _ hH]
    refine lintegral_congr (fun z => ?_)
    rw [A_lintegral_snoc M (M.Phi ρ z) n (f := fun r => f (Fin.cons z r))
      (hf.comp (A_measurable_cons_z _ z))]
    refine lintegral_congr (fun r' => ?_)
    rw [filter_cons]
    refine lintegral_congr (fun w => ?_)
    rw [Fin.cons_snoc_eq_snoc_cons]
theorem filteredLaw_succ_cons (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) :
    M.filteredLaw ρ (n + 1) =
      (pred M ρ).bind (fun z => (M.filteredLaw (M.Phi ρ z) n).map
        (fun r : Fin n → Fin d → ℝ => (Fin.cons z r : Fin (n + 1) → Fin d → ℝ))) := by
  refine Measure.ext_of_lintegral _ (fun f hf => ?_)
  rw [A_lintegral_cons M n ρ f hf, Measure.lintegral_bind
    (measurable_consKernel M ρ n).aemeasurable hf.aemeasurable]
  refine lintegral_congr (fun z => ?_)
  rw [lintegral_map hf (A_measurable_cons_z n z)]
theorem A_meas_qRy (M : Market EY d) (y : EY) : Measurable (M.qR y) :=
  M.measurable_qR.comp measurable_prodMk_left
theorem A_meas_qYy (M : Market EY d) (y : EY) : Measurable (M.qY y) :=
  M.measurable_qY.comp measurable_prodMk_left
theorem A_meas_qR_z (M : Market EY d) (z : Fin d → ℝ) : Measurable (fun y => M.qR y z) :=
  M.measurable_qR.comp (measurable_id.prodMk measurable_const)
theorem A_cst_eq (M : Market EY d) (ρ : ProbabilityMeasure EY) (z : Fin d → ℝ) :
    A_cst M ρ z = ∫⁻ y, M.qR y z ∂(ρ : Measure EY) := by
  have := M.sigmaFinite_nu
  unfold A_cst
  have hm : Measurable (fun p : EY × EY => M.qR p.2 z * M.qY p.2 p.1) :=
    ((A_meas_qR_z M z).comp measurable_snd).mul (M.measurable_qY.comp measurable_swap)
  rw [lintegral_lintegral_swap (by exact hm.aemeasurable)]
  refine lintegral_congr (fun y => ?_)
  rw [lintegral_const_mul _ (A_meas_qYy M y)]
  have h1 : ∫⁻ y', M.qY y y' ∂M.nu = 1 := by
    have h2 := congrArg (fun μ : Measure EY => μ Set.univ) (M.QY_eq y)
    simp only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
    exact h2.symm
  rw [h1, mul_one]
theorem A_measurable_cst (M : Market EY d) (ρ : ProbabilityMeasure EY) :
    Measurable (fun z => A_cst M ρ z) := by
  have : (fun z => A_cst M ρ z) = fun z => ∫⁻ y, M.qR y z ∂(ρ : Measure EY) := by
    funext z; exact A_cst_eq M ρ z
  rw [this]
  exact (M.measurable_qR.comp measurable_swap).lintegral_prod_right'
theorem A_QR_univ (M : Market EY d) (y : EY) : ∫⁻ z, M.qR y z ∂M.lam = 1 := by
  have h2 := congrArg (fun μ : Measure (Fin d → ℝ) => μ Set.univ) (M.QR_eq y)
  simp only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
  exact h2.symm
theorem A_ae_cst_lt_top (M : Market EY d) (ρ : ProbabilityMeasure EY) :
    ∀ᵐ z ∂M.lam, A_cst M ρ z < ⊤ := by
  have := M.sigmaFinite_lam
  refine ae_lt_top (A_measurable_cst M ρ) ?_
  have : ∫⁻ z, A_cst M ρ z ∂M.lam = 1 := by
    simp_rw [A_cst_eq]
    rw [lintegral_lintegral_swap (by exact (M.measurable_qR.comp measurable_swap).aemeasurable)]
    simp [A_QR_univ]
  rw [this]; exact ENNReal.one_ne_top
noncomputable def A_postK (M : Market EY d) (ρ : ProbabilityMeasure EY) : Kernel (Fin d → ℝ) EY :=
  ⟨fun z => (M.Phi ρ z : Measure EY), measurable_subtype_coe.comp (A_measurable_Phi_z M ρ)⟩
instance (M : Market EY d) (ρ : ProbabilityMeasure EY) : IsMarkovKernel (A_postK M ρ) :=
  ⟨fun z => (M.Phi ρ z).2⟩
theorem A_bayes (M : Market EY d) (ρ : ProbabilityMeasure EY)
    {h : (Fin d → ℝ) × EY → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, ∫⁻ q, h q ∂(M.QR y).prod (M.QY y) ∂(ρ : Measure EY) =
      ∫⁻ z, ∫⁻ y', h (z, y') ∂(M.Phi ρ z : Measure EY) ∂pred M ρ := by
  have := M.sigmaFinite_lam
  have := M.sigmaFinite_nu
  have hF : Measurable (fun p : (EY × (Fin d → ℝ)) × EY =>
      M.qR p.1.1 p.1.2 * M.qY p.1.1 p.2 * h (p.1.2, p.2)) :=
    ((M.measurable_qR.comp measurable_fst).mul
      (M.measurable_qY.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
      (hh.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hL : ∀ y, ∫⁻ q, h q ∂(M.QR y).prod (M.QY y) =
      ∫⁻ z, ∫⁻ y', M.qR y z * M.qY y y' * h (z, y') ∂M.nu ∂M.lam := by
    intro y
    rw [lintegral_prod _ hh.aemeasurable, M.QR_eq y,
      lintegral_withDensity_eq_lintegral_mul _ (A_meas_qRy M y)
        (hh.lintegral_prod_right' (ν := M.QY y))]
    refine lintegral_congr (fun z => ?_)
    simp only [Pi.mul_apply]
    rw [M.QY_eq y, lintegral_withDensity_eq_lintegral_mul _
      (A_meas_qYy M y) (show Measurable (fun y' => h (z, y')) from hh.comp measurable_prodMk_left),
      ← lintegral_const_mul _ ((A_meas_qYy M y).mul
        (show Measurable (fun y' => h (z, y')) from hh.comp measurable_prodMk_left))]
    refine lintegral_congr (fun y' => ?_)
    simp only [Pi.mul_apply]
    ring
  simp_rw [hL]
  rw [lintegral_lintegral_swap (by exact hF.lintegral_prod_right'.aemeasurable)]
  have hL2 : ∀ z, ∫⁻ y, ∫⁻ y', M.qR y z * M.qY y y' * h (z, y') ∂M.nu ∂(ρ : Measure EY) =
      ∫⁻ y', (∫⁻ y, M.qR y z * M.qY y y' ∂(ρ : Measure EY)) * h (z, y') ∂M.nu := by
    intro z
    have hm : Measurable (fun p : EY × EY => M.qR p.1 z * M.qY p.1 p.2 * h (z, p.2)) :=
      (((A_meas_qR_z M z).comp measurable_fst).mul M.measurable_qY).mul
        (hh.comp (measurable_const.prodMk measurable_snd))
    rw [lintegral_lintegral_swap (by exact hm.aemeasurable)]
    refine lintegral_congr (fun y' => ?_)
    rw [lintegral_mul_const _ (show Measurable (fun y => M.qR y z * M.qY y y') from
      (A_meas_qR_z M z).mul (M.measurable_qY.comp (measurable_id.prodMk measurable_const)))]
  simp_rw [hL2]
  have hΨ : Measurable (fun z => ∫⁻ y', h (z, y') ∂(M.Phi ρ z : Measure EY)) :=
    Measurable.lintegral_kernel_prod_right (κ := A_postK M ρ) (f := fun z y' => h (z, y')) hh
  rw [lintegral_pred M ρ hΨ]
  have hR : ∀ y, ∫⁻ z, ∫⁻ y', h (z, y') ∂(M.Phi ρ z : Measure EY) ∂M.QR y =
      ∫⁻ z, M.qR y z * ∫⁻ y', h (z, y') ∂(M.Phi ρ z : Measure EY) ∂M.lam := by
    intro y
    rw [M.QR_eq y, lintegral_withDensity_eq_lintegral_mul _ (A_meas_qRy M y) hΨ]
    rfl
  simp_rw [hR]
  conv_rhs => rw [lintegral_lintegral_swap (by
    exact (M.measurable_qR.mul (hΨ.comp measurable_snd)).aemeasurable)]
  refine lintegral_congr_ae ?_
  filter_upwards [A_ae_cst_lt_top M ρ] with z hz
  rw [lintegral_mul_const _ (A_meas_qR_z M z), ← A_cst_eq]
  have hGm : Measurable (fun y' => ∫⁻ y, M.qR y z * M.qY y y' ∂(ρ : Measure EY)) :=
    (((A_meas_qR_z M z).comp measurable_snd).mul (M.measurable_qY.comp measurable_swap)
      ).lintegral_prod_right'
  by_cases h0 : A_cst M ρ z = 0
  · rw [h0, zero_mul]
    have hG0 : ∀ᵐ y' ∂M.nu, ∫⁻ y, M.qR y z * M.qY y y' ∂(ρ : Measure EY) = 0 := by
      have := (lintegral_eq_zero_iff hGm).1 (by unfold A_cst at h0; exact h0)
      exact this
    rw [lintegral_congr_ae (g := fun _ => 0) (by
      filter_upwards [hG0] with y' hy'
      rw [hy', zero_mul])]
    simp
  · have hpos : A_cst M ρ z ≠ 0 ∧ A_cst M ρ z ≠ ⊤ := ⟨h0, hz.ne⟩
    rw [A_Phi_pos M ρ z hpos, lintegral_smul_measure,
      lintegral_withDensity_eq_lintegral_mul _ hGm
        (show Measurable (fun y' => h (z, y')) from hh.comp measurable_prodMk_left)]
    rw [smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hpos.1 hpos.2, one_mul]
    rfl
noncomputable def A_filterK (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) :
    Kernel (Fin n → Fin d → ℝ) EY :=
  ⟨fun r => (M.filter ρ n r : Measure EY), measurable_subtype_coe.comp (A_measurable_filter_r M ρ n)⟩
instance (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) : IsMarkovKernel (A_filterK M ρ n) :=
  ⟨fun r => (M.filter ρ n r).2⟩
noncomputable def A_QQK (M : Market EY d) (n : ℕ) :
    Kernel ((Fin n → Fin d → ℝ) × EY) ((Fin d → ℝ) × EY) :=
  (M.QR ×ₖ M.QY).comap Prod.snd measurable_snd
instance (M : Market EY d) (n : ℕ) : IsMarkovKernel (A_QQK M n) := by
  unfold A_QQK; infer_instance
theorem A_QQK_apply (M : Market EY d) (n : ℕ) (p : (Fin n → Fin d → ℝ) × EY) :
    A_QQK M n p = (M.QR p.2).prod (M.QY p.2) := by
  simp [A_QQK, Kernel.prod_apply]
theorem A_lintegral_joint (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) :
    ∀ (f : (Fin n → Fin d → ℝ) × EY → ℝ≥0∞), Measurable f →
    ∫⁻ p, f p ∂M.jointLaw ρ n =
      ∫⁻ r, ∫⁻ y, f (r, y) ∂(M.filter ρ n r : Measure EY) ∂M.filteredLaw ρ n := by
  induction n with
  | zero =>
    intro f hf
    show ∫⁻ p, f p ∂(ρ : Measure EY).map _ = ∫⁻ r, _ ∂Measure.dirac _
    rw [lintegral_map hf (show Measurable (fun y : EY => ((fun k : Fin 0 => k.elim0 : Fin 0 → Fin d → ℝ), y))
      from measurable_const.prodMk measurable_id), lintegral_dirac]
    rfl
  | succ n ih =>
    intro f hf
    have hg : Measurable (fun pq : ((Fin n → Fin d → ℝ) × EY) × ((Fin d → ℝ) × EY) =>
        ((Fin.snoc pq.1.1 pq.2.1 : Fin (n + 1) → Fin d → ℝ), pq.2.2)) :=
      ((A_measurable_snoc n).comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd)
    have hκ : Measurable (fun p : (Fin n → Fin d → ℝ) × EY =>
        ((M.QR p.2).prod (M.QY p.2)).map
          (fun q => ((Fin.snoc p.1 q.1 : Fin (n + 1) → Fin d → ℝ), q.2))) := by
      have := A_measurable_map (A_QQK M n)
        (g := fun p q => ((Fin.snoc p.1 q.1 : Fin (n + 1) → Fin d → ℝ), q.2)) hg
      simp only [A_QQK_apply] at this
      exact this
    have hF : Measurable (fun p : (Fin n → Fin d → ℝ) × EY =>
        ∫⁻ q, f ((Fin.snoc p.1 q.1 : Fin (n + 1) → Fin d → ℝ), q.2) ∂(M.QR p.2).prod (M.QY p.2)) := by
      have := Measurable.lintegral_kernel_prod_right (κ := A_QQK M n)
        (f := fun p q => f ((Fin.snoc p.1 q.1 : Fin (n + 1) → Fin d → ℝ), q.2)) (hf.comp hg)
      simp only [A_QQK_apply] at this
      exact this
    show ∫⁻ p, f p ∂(M.jointLaw ρ n).bind _ = _
    rw [Measure.lintegral_bind hκ.aemeasurable hf.aemeasurable]
    have h1 : ∀ p : (Fin n → Fin d → ℝ) × EY, ∫⁻ x, f x ∂((M.QR p.2).prod (M.QY p.2)).map
          (fun q => ((Fin.snoc p.1 q.1 : Fin (n + 1) → Fin d → ℝ), q.2)) =
        ∫⁻ q, f ((Fin.snoc p.1 q.1 : Fin (n + 1) → Fin d → ℝ), q.2) ∂(M.QR p.2).prod (M.QY p.2) := by
      intro p
      exact lintegral_map hf (hg.comp measurable_prodMk_left)
    simp_rw [h1]
    rw [ih _ hF]
    have hG : Measurable (fun r' : Fin (n + 1) → Fin d → ℝ =>
        ∫⁻ y, f (r', y) ∂(M.filter ρ (n + 1) r' : Measure EY)) :=
      Measurable.lintegral_kernel_prod_right (κ := A_filterK M ρ (n + 1))
        (f := fun r' y => f (r', y)) hf
    rw [A_lintegral_snoc M ρ n hG]
    refine lintegral_congr (fun r => ?_)
    rw [A_bayes M (M.filter ρ n r) (h := fun q => f ((Fin.snoc r q.1 : Fin (n + 1) → Fin d → ℝ), q.2))
      (hf.comp ((A_measurable_snoc n |>.comp (measurable_const.prodMk measurable_fst)).prodMk
        measurable_snd))]
    refine lintegral_congr (fun w => ?_)
    have : M.filter ρ (n + 1) (Fin.snoc r w) = M.Phi (M.filter ρ n r) w := by
      show M.Phi (M.filter ρ n (Fin.init (Fin.snoc r w : Fin (n + 1) → Fin d → ℝ)))
        ((Fin.snoc r w : Fin (n + 1) → Fin d → ℝ) (Fin.last n)) = _
      rw [Fin.init_snoc, Fin.snoc_last]
    rw [this]
theorem returnLaw_eq_filteredLaw (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) :
    M.returnLaw ρ n = M.filteredLaw ρ n := by
  refine Measure.ext_of_lintegral _ (fun g hg => ?_)
  show ∫⁻ r, g r ∂(M.jointLaw ρ n).map Prod.fst = _
  rw [lintegral_map hg measurable_fst, A_lintegral_joint M ρ n (fun p => g p.1) (hg.comp measurable_fst)]
  refine lintegral_congr (fun r => ?_)
  simp
end BauerleRiederMDP.PartialObs.TW

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace BauerleRiederMDP.PartialObs.TW
open BauerleRiederMDP.RegimeSwitching (eint)
section
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
theorem B_toENNReal_sub_neg (c : EReal) :
    ((c.toENNReal : ℝ≥0∞) : EReal) - (((-c).toENNReal : ℝ≥0∞) : EReal) = c := by
  rw [EReal.coe_toENNReal_eq_max, EReal.coe_toENNReal_eq_max]
  rcases le_total 0 c with h | h
  · rw [max_eq_right h, max_eq_left (by simpa using h)]
    simp
  · rw [max_eq_left h, max_eq_right (by simpa using h)]
    simp
theorem B_coe_add_sub_coe_add (P Q m : ℝ≥0∞) (hm : m ≠ ⊤) :
    ((P + m : ℝ≥0∞) : EReal) - ((Q + m : ℝ≥0∞) : EReal) = (P : EReal) - (Q : EReal) := by
  rw [EReal.coe_ennreal_add, EReal.coe_ennreal_add, ← EReal.coe_ennreal_toReal hm,
    EReal.add_sub_add_comm (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _)),
    EReal.sub_self (EReal.coe_ne_top _) (EReal.coe_ne_bot _), add_zero]
theorem B_measurable_sub {f g : Ω → EReal} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω => f ω - g ω) := by
  have : (fun ω => f ω - g ω) = fun ω => f ω + -g ω := by
    funext ω; exact sub_eq_add_neg _ _
  rw [this]
  exact hf.add hg.neg
theorem eint_mono_ae {μ : Measure Ω} {f g : Ω → EReal} (h : ∀ᵐ ω ∂μ, f ω ≤ g ω) :
    eint μ f ≤ eint μ g := by
  unfold eint
  apply EReal.sub_le_sub
  · exact_mod_cast lintegral_mono_ae (h.mono fun ω hω => EReal.toENNReal_le_toENNReal hω)
  · exact_mod_cast lintegral_mono_ae
      (h.mono fun ω hω => EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 hω))
theorem eint_congr_ae {μ : Measure Ω} {f g : Ω → EReal} (h : ∀ᵐ ω ∂μ, f ω = g ω) :
    eint μ f = eint μ g :=
  le_antisymm (eint_mono_ae (h.mono fun _ h => h.le)) (eint_mono_ae (h.mono fun _ h => h.ge))
theorem eint_const (μ : Measure Ω) [IsProbabilityMeasure μ] (c : EReal) :
    eint μ (fun _ => c) = c := by
  unfold eint
  simp only [lintegral_const, measure_univ, mul_one]
  exact B_toENNReal_sub_neg c
theorem eint_dirac [MeasurableSingletonClass Ω] (f : Ω → EReal) (ω : Ω) :
    eint (Measure.dirac ω) f = f ω := by
  unfold eint
  rw [lintegral_dirac, lintegral_dirac]
  exact B_toENNReal_sub_neg _
theorem eint_map (μ : Measure Ω) {g : Ω → Ω'} (hg : Measurable g) {f : Ω' → EReal}
    (hf : Measurable f) : eint (μ.map g) f = eint μ (fun ω => f (g ω)) := by
  unfold eint
  rw [lintegral_map hf.ereal_toENNReal hg,
    lintegral_map (f := fun ω' => (-f ω').toENNReal) hf.neg.ereal_toENNReal hg]
theorem eint_le_lintegral_pos (μ : Measure Ω) (f : Ω → EReal) :
    eint μ f ≤ ((∫⁻ ω, (f ω).toENNReal ∂μ : ℝ≥0∞) : EReal) := by
  unfold eint
  calc _ ≤ ((∫⁻ ω, (f ω).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((0 : ℝ≥0∞) : EReal) :=
        EReal.sub_le_sub le_rfl (by exact_mod_cast (bot_le : (⊥ : ℝ≥0∞) ≤ _))
    _ = _ := by simp
theorem eint_ne_top {μ : Measure Ω} {f : Ω → EReal} (h : ∫⁻ ω, (f ω).toENNReal ∂μ ≠ ⊤) :
    eint μ f ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (eint_le_lintegral_pos μ f)
  simpa using h
theorem eint_bind (μ : Measure Ω) {κ : Ω → Measure Ω'} (hκ : Measurable κ) {f : Ω' → EReal}
    (hf : Measurable f) (hfin : ∫⁻ ω', (f ω').toENNReal ∂(μ.bind κ) ≠ ⊤) :
    eint (μ.bind κ) f = eint μ (fun ω => eint (κ ω) f) := by
  have hf1 : Measurable fun ω' => (f ω').toENNReal := hf.ereal_toENNReal
  have hf2 : Measurable fun ω' => (-f ω').toENNReal := hf.neg.ereal_toENNReal
  set a : Ω → ℝ≥0∞ := fun ω => ∫⁻ ω', (f ω').toENNReal ∂κ ω with ha_def
  set b : Ω → ℝ≥0∞ := fun ω => ∫⁻ ω', (-f ω').toENNReal ∂κ ω with hb_def
  have ha : Measurable a := (Measure.measurable_lintegral hf1).comp hκ
  have hb : Measurable b := (Measure.measurable_lintegral hf2).comp hκ
  have h1 : ∫⁻ ω', (f ω').toENNReal ∂(μ.bind κ) = ∫⁻ ω, a ω ∂μ :=
    Measure.lintegral_bind hκ.aemeasurable hf1.aemeasurable
  have h2 : ∫⁻ ω', (-f ω').toENNReal ∂(μ.bind κ) = ∫⁻ ω, b ω ∂μ :=
    Measure.lintegral_bind hκ.aemeasurable hf2.aemeasurable
  have hafin : ∫⁻ ω, a ω ∂μ ≠ ⊤ := h1 ▸ hfin
  have hae : ∀ᵐ ω ∂μ, a ω ≠ ⊤ := (ae_lt_top ha hafin).mono fun ω h => h.ne
  have e1 : ∀ ω, ((a ω : EReal) - (b ω : EReal)).toENNReal = a ω - b ω := fun ω => by
    rw [EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _), EReal.toENNReal_coe,
      EReal.toENNReal_coe]
  have e2 : ∀ᵐ ω ∂μ, (-((a ω : EReal) - (b ω : EReal))).toENNReal = b ω - a ω :=
    hae.mono fun ω h => by
      rw [EReal.neg_sub (Or.inl (EReal.coe_ennreal_ne_bot _)) (Or.inl (by simpa using h)),
        add_comm, ← sub_eq_add_neg, EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _),
        EReal.toENNReal_coe, EReal.toENNReal_coe]
  show ((∫⁻ ω', (f ω').toENNReal ∂(μ.bind κ) : ℝ≥0∞) : EReal) -
      ((∫⁻ ω', (-f ω').toENNReal ∂(μ.bind κ) : ℝ≥0∞) : EReal) =
    ((∫⁻ ω, ((a ω : EReal) - (b ω : EReal)).toENNReal ∂μ : ℝ≥0∞) : EReal) -
      ((∫⁻ ω, (-((a ω : EReal) - (b ω : EReal))).toENNReal ∂μ : ℝ≥0∞) : EReal)
  rw [h1, h2, lintegral_congr (fun ω => e1 ω), lintegral_congr_ae e2]
  have hmin : Measurable fun ω => min (a ω) (b ω) := ha.min hb
  have hA : ∫⁻ ω, a ω ∂μ = ∫⁻ ω, (a ω - b ω) ∂μ + ∫⁻ ω, min (a ω) (b ω) ∂μ := by
    rw [← lintegral_add_right _ hmin]
    exact lintegral_congr fun ω => (tsub_add_min).symm
  have hB : ∫⁻ ω, b ω ∂μ = ∫⁻ ω, (b ω - a ω) ∂μ + ∫⁻ ω, min (a ω) (b ω) ∂μ := by
    rw [← lintegral_add_right _ hmin]
    exact lintegral_congr fun ω => by rw [min_comm]; exact (tsub_add_min).symm
  have hm : ∫⁻ ω, min (a ω) (b ω) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top hafin (lintegral_mono fun ω => min_le_left _ _)
  rw [hA, hB, B_coe_add_sub_coe_add _ _ _ hm]
theorem measurable_eint_kernel (κ : Kernel Ω Ω') [IsSFiniteKernel κ] {F : Ω → Ω' → EReal}
    (hF : Measurable (Function.uncurry F)) : Measurable (fun ω => eint (κ ω) (F ω)) := by
  unfold eint
  have h1 : Measurable (Function.uncurry fun ω ω' => (F ω ω').toENNReal) :=
    hF.ereal_toENNReal
  have h2 : Measurable (Function.uncurry fun ω ω' => (-F ω ω').toENNReal) :=
    hF.neg.ereal_toENNReal
  exact B_measurable_sub (h1.lintegral_kernel_prod_right).coe_ereal_ennreal
    (h2.lintegral_kernel_prod_right).coe_ereal_ennreal
open Classical in
theorem eint_coe_eq (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hpos : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≠ ⊤) :
    eint μ (fun ω => ((f ω : ℝ) : EReal)) =
      if Integrable f μ then (((∫ ω, f ω ∂μ : ℝ)) : EReal) else ⊥ := by
  have e2 : ∀ ω, (-((f ω : ℝ) : EReal)).toENNReal = ENNReal.ofReal (-f ω) := fun ω => by
    rw [← EReal.coe_neg]; rfl
  unfold eint
  simp only [EReal.real_coe_toENNReal, e2]
  split_ifs with hint
  · have hneg : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ ≠ ⊤ := by
      refine ne_top_of_le_ne_top hint.2.ne (lintegral_mono fun ω => ?_)
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, EReal.coe_sub,
      EReal.coe_ennreal_toReal hpos, EReal.coe_ennreal_toReal hneg]
  · have hneg : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ = ⊤ := by
      by_contra hneg
      apply hint
      refine ⟨hf, ?_⟩
      show ∫⁻ ω, ‖f ω‖ₑ ∂μ < ⊤
      calc ∫⁻ ω, ‖f ω‖ₑ ∂μ ≤ ∫⁻ ω, (ENNReal.ofReal (f ω) + ENNReal.ofReal (-f ω)) ∂μ := by
            refine lintegral_mono fun ω => ?_
            rw [Real.enorm_eq_ofReal_abs]
            rcases le_total 0 (f ω) with h | h
            · rw [abs_of_nonneg h]; exact le_self_add
            · rw [abs_of_nonpos h]; exact le_add_self
        _ = ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ + ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ :=
            lintegral_add_left' hf.aemeasurable.ennreal_ofReal _
        _ < ⊤ := ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hpos, lt_top_iff_ne_top.2 hneg⟩
    rw [hneg, EReal.coe_ennreal_top, EReal.sub_top]
theorem eint_limsup_le (μ : Measure Ω) {f : ℕ → Ω → EReal} {g : Ω → EReal} {h : Ω → ℝ}
    (hfm : ∀ k, Measurable (f k)) (hgm : Measurable g)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => f k ω) atTop (𝓝 (g ω)))
    (hbd : ∀ k, ∀ᵐ ω ∂μ, f k ω ≤ ((h ω : ℝ) : EReal)) (hint : Integrable h μ) :
    limsup (fun k => eint μ (f k)) atTop ≤ eint μ g := by
  set P : ℕ → ℝ≥0∞ := fun k => ∫⁻ ω, (f k ω).toENNReal ∂μ with hP
  set N : ℕ → ℝ≥0∞ := fun k => ∫⁻ ω, (-f k ω).toENNReal ∂μ with hN
  have hPlim : Tendsto P atTop (𝓝 (∫⁻ ω, (g ω).toENNReal ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun ω => ENNReal.ofReal (h ω))
      (fun k => (hfm k).ereal_toENNReal) (fun k => (hbd k).mono fun ω hω => ?_)
      hint.lintegral_lt_top.ne (hlim.mono fun ω hω => ?_)
    · exact (EReal.toENNReal_le_toENNReal hω).trans (by simp)
    · exact (EReal.continuous_toENNReal.tendsto _).comp hω
  have hNle : ∫⁻ ω, (-g ω).toENNReal ∂μ ≤ liminf N atTop := by
    calc ∫⁻ ω, (-g ω).toENNReal ∂μ = ∫⁻ ω, liminf (fun k => (-f k ω).toENNReal) atTop ∂μ := by
          refine lintegral_congr_ae (hlim.mono fun ω hω => ?_)
          exact (((EReal.continuous_toENNReal.comp continuous_neg).tendsto _).comp hω).liminf_eq.symm
      _ ≤ liminf N atTop := lintegral_liminf_le fun k => (hfm k).neg.ereal_toENNReal
  have hPfin : ∫⁻ ω, (g ω).toENNReal ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top hint.lintegral_lt_top.ne ?_
    refine le_of_tendsto' hPlim fun k => lintegral_mono_ae ((hbd k).mono fun ω hω => ?_)
    exact (EReal.toENNReal_le_toENNReal hω).trans (by simp)
  have hu : Tendsto (fun k => ((P k : ℝ≥0∞) : EReal)) atTop
      (𝓝 ((∫⁻ ω, (g ω).toENNReal ∂μ : ℝ≥0∞) : EReal)) :=
    (continuous_coe_ennreal_ereal.tendsto _).comp hPlim
  have hcoeN : ((liminf N atTop : ℝ≥0∞) : EReal) = liminf (fun k => ((N k : ℝ≥0∞) : EReal)) atTop :=
    Monotone.map_liminf_of_continuousAt (f := fun x : ℝ≥0∞ => (x : EReal))
      (fun a b hab => EReal.coe_ennreal_le_coe_ennreal_iff.2 hab) N
      continuous_coe_ennreal_ereal.continuousAt
  have hsplit : (fun k => eint μ (f k)) =
      (fun k => ((P k : ℝ≥0∞) : EReal)) + (fun k => -((N k : ℝ≥0∞) : EReal)) := by
    funext k; exact sub_eq_add_neg _ _
  rw [hsplit]
  have hlu : limsup (fun k => ((P k : ℝ≥0∞) : EReal)) atTop =
      ((∫⁻ ω, (g ω).toENNReal ∂μ : ℝ≥0∞) : EReal) := hu.limsup_eq
  have hfinE : ((∫⁻ ω, (g ω).toENNReal ∂μ : ℝ≥0∞) : EReal) ≠ ⊤ := by simpa using hPfin
  have hbotE : ((∫⁻ ω, (g ω).toENNReal ∂μ : ℝ≥0∞) : EReal) ≠ ⊥ := EReal.coe_ennreal_ne_bot _
  refine (EReal.limsup_add_le (Or.inl (hlu ▸ hbotE)) (Or.inl (hlu ▸ hfinE))).trans ?_
  rw [hlu]
  show _ + limsup (-fun k => ((N k : ℝ≥0∞) : EReal)) atTop ≤ _
  rw [EReal.limsup_neg, ← hcoeN]
  unfold eint
  rw [sub_eq_add_neg]
  gcongr
  exact EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hNle)
theorem eint_tendsto_of_antitone (μ : Measure Ω) {f : ℕ → Ω → EReal} {g : Ω → EReal}
    (hfm : ∀ k, Measurable (f k))
    (hanti : ∀ᵐ ω ∂μ, Antitone (fun k => f k ω))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => f k ω) atTop (𝓝 (g ω)))
    (hfin : ∫⁻ ω, (f 0 ω).toENNReal ∂μ ≠ ⊤) :
    Tendsto (fun k => eint μ (f k)) atTop (𝓝 (eint μ g)) := by
  have hPlim : Tendsto (fun k => ∫⁻ ω, (f k ω).toENNReal ∂μ) atTop
      (𝓝 (∫⁻ ω, (g ω).toENNReal ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun ω => (f 0 ω).toENNReal)
      (fun k => (hfm k).ereal_toENNReal) (fun k => hanti.mono fun ω hω => ?_)
      hfin (hlim.mono fun ω hω => ?_)
    · exact EReal.toENNReal_le_toENNReal (hω (Nat.zero_le k))
    · exact (EReal.continuous_toENNReal.tendsto _).comp hω
  have hNlim : Tendsto (fun k => ∫⁻ ω, (-f k ω).toENNReal ∂μ) atTop
      (𝓝 (∫⁻ ω, (-g ω).toENNReal ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun k => (hfm k).neg.ereal_toENNReal.aemeasurable) (hanti.mono fun ω hω => ?_)
      (hlim.mono fun ω hω => ?_)
    · intro a b hab
      exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (hω hab))
    · exact ((EReal.continuous_toENNReal.comp continuous_neg).tendsto _).comp hω
  have hPfin : ∫⁻ ω, (g ω).toENNReal ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfin ?_
    refine le_of_tendsto' hPlim fun k => ?_
    exact lintegral_mono_ae (hanti.mono fun ω hω => EReal.toENNReal_le_toENNReal (hω (Nat.zero_le k)))
  have hu := (continuous_coe_ennreal_ereal.tendsto _).comp hPlim
  have hv := ((continuous_neg.tendsto _).comp ((continuous_coe_ennreal_ereal.tendsto _).comp hNlim))
  have hc := (EReal.continuousAt_add (p := (((∫⁻ ω, (g ω).toENNReal ∂μ : ℝ≥0∞) : EReal),
      -(((∫⁻ ω, (-g ω).toENNReal ∂μ : ℝ≥0∞) : EReal))))
    (Or.inl (by simpa using hPfin)) (Or.inl (EReal.coe_ennreal_ne_bot _))).tendsto.comp
    (hu.prodMk_nhds hv)
  unfold eint
  simp only [sub_eq_add_neg]
  exact hc
theorem eint_lt_of_lt (μ : Measure Ω) {f g : Ω → EReal} (hfm : Measurable f) (hgm : Measurable g)
    (hle : ∀ᵐ ω ∂μ, f ω ≤ g ω) (hlt : μ {ω | f ω < g ω} ≠ 0) (hf : eint μ f ≠ ⊥)
    (hg : ∫⁻ ω, (g ω).toENNReal ∂μ ≠ ⊤) : eint μ f < eint μ g := by
  have hNf : ∫⁻ ω, (-f ω).toENNReal ∂μ ≠ ⊤ := by
    intro h
    apply hf
    unfold eint
    rw [h, EReal.coe_ennreal_top, EReal.sub_top]
  have hPf : ∫⁻ ω, (f ω).toENNReal ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top hg (lintegral_mono_ae (hle.mono fun ω h => EReal.toENNReal_le_toENNReal h))
  have hNg : ∫⁻ ω, (-g ω).toENNReal ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top hNf (lintegral_mono_ae (hle.mono fun ω h =>
      EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 h)))
  have fin : ∀ {u : Ω → EReal}, Measurable u → ∫⁻ ω, (u ω).toENNReal ∂μ ≠ ⊤ →
      ∫⁻ ω, (-u ω).toENNReal ∂μ ≠ ⊤ → ∀ᵐ ω ∂μ, u ω ≠ ⊤ ∧ u ω ≠ ⊥ := by
    intro u hu h1 h2
    filter_upwards [ae_lt_top hu.ereal_toENNReal h1, ae_lt_top hu.neg.ereal_toENNReal h2]
      with ω a b
    exact ⟨fun h => by simp [h] at a, fun h => by simp [h] at b⟩
  have hfe := fin hfm hPf hNf
  have hge := fin hgm hg hNg
  set F : Ω → ℝ := fun ω => (f ω).toReal
  set G : Ω → ℝ := fun ω => (g ω).toReal
  have hFm : Measurable F := hfm.ereal_toReal
  have hGm : Measurable G := hgm.ereal_toReal
  have pe : ∀ {u : Ω → EReal}, (∀ᵐ ω ∂μ, u ω ≠ ⊤ ∧ u ω ≠ ⊥) →
      (∫⁻ ω, (u ω).toENNReal ∂μ = ∫⁻ ω, ENNReal.ofReal (u ω).toReal ∂μ) ∧
      (∫⁻ ω, (-u ω).toENNReal ∂μ = ∫⁻ ω, ENNReal.ofReal (-(u ω).toReal) ∂μ) := by
    intro u hu
    refine ⟨lintegral_congr_ae (hu.mono fun ω h => EReal.toENNReal_of_ne_top h.1),
      lintegral_congr_ae (hu.mono fun ω h => ?_)⟩
    show (-u ω).toENNReal = ENNReal.ofReal (-(u ω).toReal)
    rw [EReal.toENNReal_of_ne_top (x := -u ω) (by simpa using h.2), EReal.toReal_neg_eq]
  obtain ⟨pF, nF⟩ := pe hfe
  obtain ⟨pG, nG⟩ := pe hge
  have posF : ∫⁻ ω, ENNReal.ofReal (F ω) ∂μ ≠ ⊤ := pF ▸ hPf
  have posG : ∫⁻ ω, ENNReal.ofReal (G ω) ∂μ ≠ ⊤ := pG ▸ hg
  have negF : ∫⁻ ω, ENNReal.ofReal (-F ω) ∂μ ≠ ⊤ := nF ▸ hNf
  have negG : ∫⁻ ω, ENNReal.ofReal (-G ω) ∂μ ≠ ⊤ := nG ▸ hNg
  have intg : ∀ {H : Ω → ℝ}, Measurable H → ∫⁻ ω, ENNReal.ofReal (H ω) ∂μ ≠ ⊤ →
      ∫⁻ ω, ENNReal.ofReal (-H ω) ∂μ ≠ ⊤ → Integrable H μ := by
    intro H hH h1 h2
    refine ⟨hH.aestronglyMeasurable, ?_⟩
    show ∫⁻ ω, ‖H ω‖ₑ ∂μ < ⊤
    calc ∫⁻ ω, ‖H ω‖ₑ ∂μ ≤ ∫⁻ ω, (ENNReal.ofReal (H ω) + ENNReal.ofReal (-H ω)) ∂μ := by
          refine lintegral_mono fun ω => ?_
          rw [Real.enorm_eq_ofReal_abs]
          rcases le_total 0 (H ω) with h | h
          · rw [abs_of_nonneg h]; exact le_self_add
          · rw [abs_of_nonpos h]; exact le_add_self
      _ = ∫⁻ ω, ENNReal.ofReal (H ω) ∂μ + ∫⁻ ω, ENNReal.ofReal (-H ω) ∂μ :=
          lintegral_add_left' hH.ennreal_ofReal.aemeasurable _
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 h1, lt_top_iff_ne_top.2 h2⟩
  have iF := intg hFm posF negF
  have iG := intg hGm posG negG
  have eF : eint μ f = ((∫ ω, F ω ∂μ : ℝ) : EReal) := by
    unfold eint
    rw [pF, nF, integral_eq_lintegral_pos_part_sub_lintegral_neg_part iF, EReal.coe_sub,
      EReal.coe_ennreal_toReal posF, EReal.coe_ennreal_toReal negF]
  have eG : eint μ g = ((∫ ω, G ω ∂μ : ℝ) : EReal) := by
    unfold eint
    rw [pG, nG, integral_eq_lintegral_pos_part_sub_lintegral_neg_part iG, EReal.coe_sub,
      EReal.coe_ennreal_toReal posG, EReal.coe_ennreal_toReal negG]
  rw [eF, eG, EReal.coe_lt_coe_iff, ← sub_pos, ← integral_sub iG iF,
    integral_pos_iff_support_of_nonneg_ae]
  · refine pos_iff_ne_zero.2 (fun h0 => hlt (measure_mono_null_ae ?_ h0))
    filter_upwards [hfe, hge] with ω a b hω
    replace hω : f ω < g ω := hω
    show (G ω - F ω) ≠ 0
    rw [ne_eq, sub_eq_zero]
    intro hc
    rw [← EReal.coe_toReal a.1 a.2, ← EReal.coe_toReal b.1 b.2] at hω
    simp only [F, G] at hc
    rw [hc] at hω
    exact lt_irrefl _ hω
  · filter_upwards [hle, hfe, hge] with ω h a b
    simp only [Pi.zero_apply, sub_nonneg, F, G]
    exact EReal.toReal_le_toReal h a.2 b.1
  · exact iG.sub iF
end
end BauerleRiederMDP.PartialObs.TW

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix
namespace BauerleRiederMDP.PartialObs.TW
variable {EY : Type*} [MeasurableSpace EY] {d : ℕ} {M : Market EY d} {i : ℝ} {domU : Set ℝ}
  {U : ℝ → ℝ}
theorem C_one_add_pos (hH : Hyp M i domU U) : 0 < 1 + i := by linarith [hH.hi]
theorem C_pos_mem (hH : Hyp M i domU U) {x : ℝ} (hx : 0 < x) : x ∈ domU := by
  rcases hH.hdomU with h | h <;> rw [h]
  · exact Set.mem_Ici.2 hx.le
  · exact hx
theorem C_mem_of_le (hH : Hyp M i domU U) {x y : ℝ} (hx : x ∈ domU) (hxy : x ≤ y) : y ∈ domU := by
  rcases hH.hdomU with h | h <;> rw [h] at hx ⊢
  · exact le_trans hx hxy
  · exact lt_of_lt_of_le hx hxy
theorem C_convex (hH : Hyp M i domU U) : Convex ℝ domU := by
  rcases hH.hdomU with h | h <;> rw [h]
  · exact convex_Ici 0
  · exact convex_Ioi 0
theorem C_mul_mem_iff (hH : Hyp M i domU U) {u c : ℝ} (hc : 0 < c) : c * u ∈ domU ↔ u ∈ domU := by
  rcases hH.hdomU with h | h <;> rw [h]
  · simp only [Set.mem_Ici]; exact mul_nonneg_iff_of_pos_left hc
  · simp only [Set.mem_Ioi]; exact mul_pos_iff_of_pos_left hc
theorem C_nonempty (M : Market EY d) : Nonempty EY :=
  nonempty_of_isProbabilityMeasure (M.Q0 : Measure EY)
theorem C_cont_dot_right (a : Fin d → ℝ) : Continuous (fun z : Fin d → ℝ => a ⬝ᵥ z) := by
  simp only [dotProduct]; fun_prop
theorem C_cont_dot_left (z : Fin d → ℝ) : Continuous (fun a : Fin d → ℝ => a ⬝ᵥ z) := by
  simp only [dotProduct]; fun_prop
theorem C_ae_closed (hH : Hyp M i domU U) {F : Set (Fin d → ℝ)} (hF : IsClosed F) {y : EY}
    (h : ∀ᵐ z ∂M.QR y, z ∈ F) (y' : EY) : ∀ᵐ z ∂M.QR y', z ∈ F := by
  rw [ae_iff] at h ⊢
  exact (hH.hFM.support_indep y y' F hF).1 h
theorem C_NA_strict (hH : Hyp M i domU U) (y : EY) (b : Fin d → ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ᵐ z ∂M.QR y, c ≤ b ⬝ᵥ z) : False := by
  have h0 : ∀ᵐ z ∂M.QR y, 0 ≤ b ⬝ᵥ z := h.mono fun z hz => le_trans hc.le hz
  have h1 := hH.hFM.noArbitrage y b h0
  obtain ⟨z, hz1, hz2⟩ := (h.and h1).exists
  linarith
theorem measurableSet_domU (hH : Hyp M i domU U) : MeasurableSet domU := by
  rcases hH.hdomU with h | h <;> rw [h]
  · exact measurableSet_Ici
  · exact measurableSet_Ioi
theorem domU_nonneg (hH : Hyp M i domU U) {x : ℝ} (hx : x ∈ domU) : 0 ≤ x := by
  rcases hH.hdomU with h | h <;> rw [h] at hx
  · exact hx
  · exact le_of_lt hx
theorem mul_mem_domU (hH : Hyp M i domU U) {x c : ℝ} (hx : x ∈ domU) (hc : 0 < c) :
    c * x ∈ domU := (C_mul_mem_iff hH hc).2 hx
theorem measurable_indicator_U (hH : Hyp M i domU U) : Measurable (domU.indicator U) := by
  classical
  rw [← Set.piecewise_eq_indicator]
  exact hH.hU.2.2.measurable_piecewise continuousOn_const (measurableSet_domU hH)
theorem U_affine (hH : Hyp M i domU U) : ∃ A s : ℝ, 0 ≤ s ∧ ∀ w ∈ domU, U w ≤ A + s * w := by
  have h1 : (1 : ℝ) ∈ domU := C_pos_mem hH one_pos
  have h2 : (1 / 2 : ℝ) ∈ domU := C_pos_mem hH (by norm_num)
  have hlt : U (1 / 2) < U 1 := hH.hU.1 h2 h1 (by norm_num)
  refine ⟨U 1, 2 * (U 1 - U (1 / 2)), by linarith, fun w hw => ?_⟩
  have hw0 := domU_nonneg hH hw
  rcases le_or_gt w 1 with hw1 | hw1
  · have : U w ≤ U 1 := hH.hU.1.monotoneOn hw h1 hw1
    nlinarith
  · 
    have hne : w - 1 / 2 ≠ 0 := by linarith
    have hab : (w - 1) / (w - 1 / 2) + (1 / 2) / (w - 1 / 2) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hne]; ring
    have key := hH.hU.2.1.concaveOn.2 h2 hw
      (div_nonneg (by linarith : (0:ℝ) ≤ w - 1) (by linarith : (0:ℝ) ≤ w - 1 / 2))
      (div_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2) (by linarith : (0:ℝ) ≤ w - 1 / 2)) hab
    simp only [smul_eq_mul] at key
    have hcomb : (w - 1) / (w - 1 / 2) * (1 / 2 : ℝ) + (1 / 2) / (w - 1 / 2) * w = 1 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hne]; ring
    rw [hcomb] at key
    have hpos : 0 < w - 1 / 2 := by linarith
    have : (w - 1) * U (1 / 2) + (1 / 2) * U w ≤ (w - 1 / 2) * U 1 := by
      have := mul_le_mul_of_nonneg_left key hpos.le
      have e : (w - 1 / 2) * ((w - 1) / (w - 1 / 2) * U (1 / 2) + 1 / 2 / (w - 1 / 2) * U w) =
          (w - 1) * U (1 / 2) + (1 / 2) * U w := by
        field_simp; exact mul_div_cancel_left₀ _ (by linarith)
      linarith
    nlinarith
theorem c0_le (hH : Hyp M i domU U) {w : ℝ} (hw : w ∈ domU) :
    c0 domU U ≤ ((U w : ℝ) : EReal) := iInf₂_le w hw
theorem c0_ne_top (hH : Hyp M i domU U) : c0 domU U ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (c0_le hH (C_pos_mem hH one_pos))
theorem c0_Ici (hH : Hyp M i domU U) (h : domU = Set.Ici 0) : c0 domU U = ((U 0 : ℝ) : EReal) := by
  have h0 : (0 : ℝ) ∈ domU := by rw [h]; exact Set.mem_Ici.2 le_rfl
  refine le_antisymm (c0_le hH h0) (le_iInf₂ fun x hx => ?_)
  exact EReal.coe_le_coe_iff.2 (hH.hU.1.monotoneOn h0 hx (domU_nonneg hH hx))
theorem tendsto_U_c0 (hH : Hyp M i domU U) :
    Tendsto (fun x => ((U x : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (c0 domU U)) := by
  rcases hH.hdomU with h | h
  · rw [c0_Ici hH h]
    have h0 : (0 : ℝ) ∈ domU := by rw [h]; exact Set.mem_Ici.2 le_rfl
    have hc : ContinuousWithinAt U domU 0 := hH.hU.2.2 0 h0
    rw [h] at hc
    have : Tendsto U (𝓝[>] 0) (𝓝 (U 0)) := hc.tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
    exact (continuous_coe_real_ereal.tendsto _).comp this
  · rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact lt_of_lt_of_le ha (c0_le hH (by rw [h]; exact hx))
    · intro a ha
      obtain ⟨x0, hx0, hlt⟩ : ∃ x0 ∈ domU, ((U x0 : ℝ) : EReal) < a := by
        by_contra hne
        push Not at hne
        exact absurd (le_iInf₂ hne : a ≤ c0 domU U) (not_le.2 ha)
      have hx0' : 0 < x0 := by rw [h] at hx0; exact hx0
      filter_upwards [Ioo_mem_nhdsGT hx0'] with x hx
      refine lt_of_le_of_lt ?_ hlt
      exact EReal.coe_le_coe_iff.2 (hH.hU.1.monotoneOn (by rw [h]; exact hx.1) hx0 hx.2.le)
theorem exists_moment (hH : Hyp M i domU U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y, ∫⁻ z, ‖z‖ₑ ∂M.QR y ≤ ENNReal.ofReal K := by
  obtain ⟨K, hK, hle⟩ := hH.hFM.moment
  exact ⟨K.toReal, ENNReal.toReal_nonneg, fun y => by rw [ENNReal.ofReal_toReal hK]; exact hle y⟩
theorem lintegral_norm_pred_le {K : ℝ} (hK : ∀ y, ∫⁻ z, ‖z‖ₑ ∂M.QR y ≤ ENNReal.ofReal K)
    (ρ : ProbabilityMeasure EY) : ∫⁻ z, ‖z‖ₑ ∂pred M ρ ≤ ENNReal.ofReal K := by
  rw [lintegral_pred M ρ (by fun_prop)]
  calc ∫⁻ y, ∫⁻ z, ‖z‖ₑ ∂M.QR y ∂(ρ : Measure EY) ≤ ∫⁻ _, ENNReal.ofReal K ∂(ρ : Measure EY) :=
        lintegral_mono hK
    _ = ENNReal.ofReal K := by simp
theorem dot_le_norm (a z : Fin d → ℝ) : a ⬝ᵥ z ≤ d * ‖a‖ * ‖z‖ := by
  simp only [dotProduct]
  calc ∑ k, a k * z k ≤ ∑ _k : Fin d, ‖a‖ * ‖z‖ := by
        refine Finset.sum_le_sum fun k _ => ?_
        calc a k * z k ≤ |a k * z k| := le_abs_self _
          _ = ‖a k‖ * ‖z k‖ := by rw [abs_mul]; rfl
          _ ≤ ‖a‖ * ‖z‖ := mul_le_mul (norm_le_pi_norm a k) (norm_le_pi_norm z k)
              (norm_nonneg _) (norm_nonneg _)
    _ = d * ‖a‖ * ‖z‖ := by simp [Finset.sum_const, mul_assoc]
theorem isClosed_Dbar (M : Market EY d) (x : ℝ) : IsClosed (Dbar M x) := by
  refine IsSeqClosed.isClosed fun {a} {b} ha hab => ?_
  intro y
  have h := ae_all_iff.2 (fun k => ha k y)
  filter_upwards [h] with z hz
  have ht : Tendsto (fun k => x + a k ⬝ᵥ z) atTop (𝓝 (x + b ⬝ᵥ z)) :=
    tendsto_const_nhds.add (((C_cont_dot_left z).tendsto b).comp hab)
  exact ge_of_tendsto' ht hz
theorem C_comb_eq (x x' t : ℝ) (a a' z : Fin d → ℝ) :
    (1 - t) * x + t * x' + ((1 - t) • a + t • a') ⬝ᵥ z =
      (1 - t) * (x + a ⬝ᵥ z) + t * (x' + a' ⬝ᵥ z) := by
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
theorem Dbar_comb {x x' : ℝ} {a a' : Fin d → ℝ} (ha : a ∈ Dbar M x) (ha' : a' ∈ Dbar M x')
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • a + t • a' ∈ Dbar M ((1 - t) * x + t * x') := by
  intro y
  filter_upwards [ha y, ha' y] with z h1 h2
  rw [C_comb_eq]
  have : 0 ≤ 1 - t := by linarith
  positivity
theorem Dset_comb (hH : Hyp M i domU U) {x x' : ℝ} {a a' : Fin d → ℝ}
    (ha : a ∈ Dset M i domU x) (ha' : a' ∈ Dset M i domU x') {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : (1 - t) • a + t • a' ∈ Dset M i domU ((1 - t) * x + t * x') := by
  intro y
  filter_upwards [ha y, ha' y] with z h1 h2
  rw [C_comb_eq]
  have e : (1 + i) * ((1 - t) * (x + a ⬝ᵥ z) + t * (x' + a' ⬝ᵥ z)) =
      (1 - t) • ((1 + i) * (x + a ⬝ᵥ z)) + t • ((1 + i) * (x' + a' ⬝ᵥ z)) := by
    simp only [smul_eq_mul]; ring
  rw [e]
  exact C_convex hH h1 h2 (by linarith) ht0 (by ring)
theorem Dset_subset_Dbar (hH : Hyp M i domU U) (x : ℝ) : Dset M i domU x ⊆ Dbar M x := by
  intro a ha y
  filter_upwards [ha y] with z hz
  exact (mul_nonneg_iff_of_pos_left (C_one_add_pos hH)).1 (domU_nonneg hH hz)
theorem Dset_eq_Dbar_of_Ici (hH : Hyp M i domU U) (h : domU = Set.Ici 0) (x : ℝ) :
    Dset M i domU x = Dbar M x := by
  refine Set.Subset.antisymm (Dset_subset_Dbar hH x) fun a ha y => ?_
  filter_upwards [ha y] with z hz
  rw [h]
  exact mul_nonneg (C_one_add_pos hH).le hz
theorem mem_Dset_Ioi_iff (hH : Hyp M i domU U) (h : domU = Set.Ioi 0) (x : ℝ)
    (a : Fin d → ℝ) : a ∈ Dset M i domU x ↔ ∀ y, ∀ᵐ z ∂M.QR y, 0 < x + a ⬝ᵥ z := by
  have e : ∀ u : ℝ, (1 + i) * u ∈ domU ↔ 0 < u := fun u => by
    rw [h]; exact mul_pos_iff_of_pos_left (C_one_add_pos hH)
  constructor
  · intro ha y; filter_upwards [ha y] with z hz; exact (e _).1 hz
  · intro ha y; filter_upwards [ha y] with z hz; exact (e _).2 hz
theorem zero_mem_Dset (hH : Hyp M i domU U) {x : ℝ} (hx : x ∈ domU) :
    (0 : Fin d → ℝ) ∈ Dset M i domU x := by
  intro y
  refine Eventually.of_forall fun z => ?_
  simp only [zero_dotProduct, add_zero]
  exact mul_mem_domU hH hx (C_one_add_pos hH)
theorem Dset_mono (hH : Hyp M i domU U) {x x' : ℝ} (h : x ≤ x') :
    Dset M i domU x ⊆ Dset M i domU x' := by
  intro a ha y
  filter_upwards [ha y] with z hz
  exact C_mem_of_le hH hz (mul_le_mul_of_nonneg_left (by linarith) (C_one_add_pos hH).le)
theorem smul_mem_Dset_iff (hH : Hyp M i domU U) {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (a : Fin d → ℝ) : t • a ∈ Dset M i domU (t * x) ↔ a ∈ Dset M i domU x := by
  have e : ∀ z, (1 + i) * (t * x + (t • a) ⬝ᵥ z) = t * ((1 + i) * (x + a ⬝ᵥ z)) := fun z => by
    simp only [smul_dotProduct, smul_eq_mul]; ring
  constructor
  · intro ha y; filter_upwards [ha y] with z hz; rw [e] at hz; exact (C_mul_mem_iff hH ht).1 hz
  · intro ha y; filter_upwards [ha y] with z hz; show _ ∈ domU; rw [e]; exact (C_mul_mem_iff hH ht).2 hz
theorem smul_mem_Dset_of_Dbar (hH : Hyp M i domU U) {x : ℝ} (hx : 0 < x) {a : Fin d → ℝ}
    (ha : a ∈ Dbar M x) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : t • a ∈ Dset M i domU x := by
  intro y
  filter_upwards [ha y] with z hz
  apply C_pos_mem hH
  have e : x + (t • a) ⬝ᵥ z = (1 - t) * x + t * (x + a ⬝ᵥ z) := by
    simp only [smul_dotProduct, smul_eq_mul]; ring
  rw [e]
  have : 0 < (1 - t) * x := mul_pos (by linarith) hx
  have : 0 ≤ t * (x + a ⬝ᵥ z) := mul_nonneg ht0 hz
  have := C_one_add_pos hH
  positivity
theorem simplex_mem_Dset (hH : Hyp M i domU U) {x : ℝ} (hx : 0 < x) (β : Fin d → ℝ)
    (hβ : ∀ k, 0 ≤ β k) (hβs : ∑ k, β k ≤ 1 / 2) :
    x • β ∈ Dset M i domU x ∧ ∀ y, ∀ᵐ z ∂M.QR y, x / 2 ≤ x + (x • β) ⬝ᵥ z := by
  have hb : ∀ y, ∀ᵐ z ∂M.QR y, x / 2 ≤ x + (x • β) ⬝ᵥ z := by
    intro y
    filter_upwards [M.relRisk_gt y] with z hz
    have h1 : -(∑ k, β k) ≤ β ⬝ᵥ z := by
      simp only [dotProduct]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun k _ => by nlinarith [hβ k, hz k]
    simp only [smul_dotProduct, smul_eq_mul]
    nlinarith
  refine ⟨fun y => ?_, hb⟩
  filter_upwards [hb y] with z hz
  exact C_pos_mem hH (mul_pos (C_one_add_pos hH) (by linarith))
theorem C_measurableSet_lin (hH : Hyp M i domU U) (x : ℝ) (a : Fin d → ℝ) :
    MeasurableSet {z : Fin d → ℝ | (1 + i) * (x + a ⬝ᵥ z) ∈ domU} :=
  ((continuous_const.mul (continuous_const.add (C_cont_dot_right a))).measurable)
    (measurableSet_domU hH)
theorem C_measurableSet_Dbar (x : ℝ) (a : Fin d → ℝ) :
    MeasurableSet {z : Fin d → ℝ | 0 ≤ x + a ⬝ᵥ z} :=
  measurableSet_le measurable_const (continuous_const.add (C_cont_dot_right a)).measurable
theorem ae_pred_of_mem_Dset (hH : Hyp M i domU U) (ρ : ProbabilityMeasure EY) {x : ℝ}
    {a : Fin d → ℝ} (ha : a ∈ Dset M i domU x) :
    ∀ᵐ z ∂pred M ρ, (1 + i) * (x + a ⬝ᵥ z) ∈ domU :=
  ae_pred_of_forall M ρ (C_measurableSet_lin hH x a) ha
theorem ae_pred_of_mem_Dbar (ρ : ProbabilityMeasure EY) {x : ℝ} {a : Fin d → ℝ}
    (ha : a ∈ Dbar M x) : ∀ᵐ z ∂pred M ρ, 0 ≤ x + a ⬝ᵥ z :=
  ae_pred_of_forall M ρ (C_measurableSet_Dbar x a) ha
theorem mem_domU_of_ae_pred (hH : Hyp M i domU U) (ρ : ProbabilityMeasure EY) (x : ℝ)
    (a : Fin d → ℝ) (h : ∀ᵐ z ∂pred M ρ, (1 + i) * (x + a ⬝ᵥ z) ∈ domU) :
    x ∈ domU ∧ a ∈ Dset M i domU x := by
  obtain ⟨y0, hy0⟩ := exists_of_ae_pred M ρ (C_measurableSet_lin hH x a) h
  refine ⟨?_, fun y => ?_⟩
  · by_contra hx
    have hx' : x ≤ 0 := by
      by_contra hpos; exact hx (C_pos_mem hH (lt_of_not_ge hpos))
    rcases hH.hdomU with hd | hd
    · have hxlt : x < 0 := by
        rcases lt_or_eq_of_le hx' with h' | h'
        · exact h'
        · exact absurd (by rw [hd, h']; exact Set.mem_Ici.2 le_rfl) hx
      refine C_NA_strict hH y0 a (c := -x) (by linarith) ?_
      filter_upwards [hy0] with z hz
      rw [hd] at hz
      have := (mul_nonneg_iff_of_pos_left (C_one_add_pos hH)).1 hz
      linarith
    · have h0 : ∀ᵐ z ∂M.QR y0, 0 ≤ a ⬝ᵥ z := by
        filter_upwards [hy0] with z hz
        rw [hd] at hz
        have := (mul_pos_iff_of_pos_left (C_one_add_pos hH)).1 hz
        linarith
      have h1 := hH.hFM.noArbitrage y0 a h0
      obtain ⟨z, hz1, hz2⟩ := (hy0.and h1).exists
      rw [hd] at hz1
      have := (mul_pos_iff_of_pos_left (C_one_add_pos hH)).1 hz1
      linarith
  · have : a ∈ {a : Fin d → ℝ | ∀ᵐ z ∂M.QR y0, (1 + i) * (x + a ⬝ᵥ z) ∈ domU} := hy0
    rw [hH.hD x y0 y] at this
    exact this
theorem Dbar_of_neg (hH : Hyp M i domU U) {x : ℝ} (hx : x < 0) : Dbar M x = ∅ := by
  obtain ⟨y⟩ := C_nonempty M
  refine Set.eq_empty_of_forall_notMem fun a ha => ?_
  refine C_NA_strict hH y a (c := -x) (by linarith) ?_
  filter_upwards [ha y] with z hz
  linarith
theorem mem_Dbar_zero_iff (hH : Hyp M i domU U) (a : Fin d → ℝ) :
    a ∈ Dbar M 0 ↔ a ∈ kerL M := by
  constructor
  · intro ha y
    exact hH.hFM.noArbitrage y a ((ha y).mono fun z hz => by simpa using hz)
  · intro ha y
    filter_upwards [ha y] with z hz
    simp [hz]
theorem not_ae_eq_of_ne (hH : Hyp M i domU U) (ρ : ProbabilityMeasure EY) {x x' : ℝ}
    (hxx : x ≠ x') (a a' : Fin d → ℝ) : ¬ (∀ᵐ z ∂pred M ρ, x + a ⬝ᵥ z = x' + a' ⬝ᵥ z) := by
  intro h
  have hS : MeasurableSet {z : Fin d → ℝ | x + a ⬝ᵥ z = x' + a' ⬝ᵥ z} :=
    measurableSet_eq_fun (continuous_const.add (C_cont_dot_right a)).measurable
      (continuous_const.add (C_cont_dot_right a')).measurable
  obtain ⟨y, hy⟩ := exists_of_ae_pred M ρ hS h
  rcases lt_or_gt_of_ne hxx with hlt | hlt
  · refine C_NA_strict hH y (a - a') (c := x' - x) (by linarith) ?_
    filter_upwards [hy] with z hz
    have hz' : x + a ⬝ᵥ z = x' + a' ⬝ᵥ z := hz
    rw [sub_dotProduct]; linarith
  · refine C_NA_strict hH y (a' - a) (c := x - x') (by linarith) ?_
    filter_upwards [hy] with z hz
    have hz' : x + a ⬝ᵥ z = x' + a' ⬝ᵥ z := hz
    rw [sub_dotProduct]; linarith
theorem C_prj_eq (a : Fin d → ℝ) :
    prj M a = (kerC M).projection (kerL M) (isCompl_kerL M).symm a := rfl
theorem C_sub_prj_mem (a : Fin d → ℝ) : a - prj M a ∈ kerL M := by
  rw [C_prj_eq, ← Submodule.projection_eq_self_sub_projection]
  exact Submodule.projection_apply_mem _ _
theorem C_prj_mem (a : Fin d → ℝ) : prj M a ∈ kerC M := by
  rw [C_prj_eq]; exact Submodule.projection_apply_mem _ _
theorem prj_dot_ae (M : Market EY d) (a : Fin d → ℝ) (y : EY) :
    ∀ᵐ z ∂M.QR y, prj M a ⬝ᵥ z = a ⬝ᵥ z := by
  filter_upwards [C_sub_prj_mem (M := M) a y] with z hz
  rw [sub_dotProduct] at hz; linarith
theorem prj_prj (M : Market EY d) (a : Fin d → ℝ) : prj M (prj M a) = prj M a := by
  rw [C_prj_eq (prj M a), Submodule.projection_eq_self_iff]
  exact C_prj_mem a
theorem prj_eq_iff (M : Market EY d) (a b : Fin d → ℝ) : prj M a = prj M b ↔ a - b ∈ kerL M := by
  rw [← sub_eq_zero, ← map_sub, C_prj_eq, Submodule.projection_apply_eq_zero_iff]
theorem prj_mem_Dbar_iff (M : Market EY d) {x : ℝ} (a : Fin d → ℝ) :
    prj M a ∈ Dbar M x ↔ a ∈ Dbar M x := by
  constructor
  · intro ha y; filter_upwards [ha y, prj_dot_ae M a y] with z h1 h2; rwa [h2] at h1
  · intro ha y; filter_upwards [ha y, prj_dot_ae M a y] with z h1 h2; rwa [h2]
theorem prj_mem_Dset_iff (M : Market EY d) {x : ℝ} (a : Fin d → ℝ) :
    prj M a ∈ Dset M i domU x ↔ a ∈ Dset M i domU x := by
  constructor
  · intro ha y; filter_upwards [ha y, prj_dot_ae M a y] with z h1 h2; rwa [h2] at h1
  · intro ha y; filter_upwards [ha y, prj_dot_ae M a y] with z h1 h2; show _ ∈ domU; rwa [h2]
theorem C_mem_kerL_of_ae (hH : Hyp M i domU U) {b : Fin d → ℝ} {y0 : EY}
    (h : ∀ᵐ z ∂M.QR y0, b ⬝ᵥ z = 0) : b ∈ kerL M := by
  intro y
  have hF : IsClosed {z : Fin d → ℝ | b ⬝ᵥ z = 0} :=
    isClosed_eq (C_cont_dot_right b) continuous_const
  exact C_ae_closed hH hF h y
theorem not_ae_eq_of_prj_ne (hH : Hyp M i domU U) (ρ : ProbabilityMeasure EY) {a b : Fin d → ℝ}
    (h : prj M a ≠ prj M b) : ¬ (∀ᵐ z ∂pred M ρ, a ⬝ᵥ z = b ⬝ᵥ z) := by
  intro hab
  have hS : MeasurableSet {z : Fin d → ℝ | a ⬝ᵥ z = b ⬝ᵥ z} :=
    measurableSet_eq_fun (C_cont_dot_right a).measurable (C_cont_dot_right b).measurable
  obtain ⟨y, hy⟩ := exists_of_ae_pred M ρ hS hab
  refine h ((prj_eq_iff M a b).2 (C_mem_kerL_of_ae hH (y0 := y) ?_))
  filter_upwards [hy] with z hz
  have hz' : a ⬝ᵥ z = b ⬝ᵥ z := hz
  rw [sub_dotProduct]; linarith
theorem exists_prj_bound (hH : Hyp M i domU U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → ∀ a ∈ Dbar M x, ‖prj M a‖ ≤ C * x := by
  by_contra hcon
  push Not at hcon
  have hseq : ∀ k : ℕ, ∃ x : ℝ, 0 ≤ x ∧ ∃ a ∈ Dbar M x, (k : ℝ) * x < ‖prj M a‖ :=
    fun k => by
      obtain ⟨x, hx, a, ha, hlt⟩ := hcon k (Nat.cast_nonneg k)
      exact ⟨x, hx, a, ha, hlt⟩
  choose x hx a ha hlt using hseq
  set p : ℕ → Fin d → ℝ := fun k => prj M (a k) with hp
  have hpn : ∀ k, 0 < ‖p k‖ := fun k =>
    lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) (hx k)) (hlt k)
  set b : ℕ → Fin d → ℝ := fun k => ‖p k‖⁻¹ • p k with hb
  have hbn : ∀ k, ‖b k‖ = 1 := fun k => by
    rw [hb]; simp only; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpn k).ne']
  have hbC : ∀ k, b k ∈ kerC M := fun k => (kerC M).smul_mem _ (C_prj_mem (a k))
  set S : Set (Fin d → ℝ) := Metric.sphere 0 1 ∩ (kerC M : Set (Fin d → ℝ)) with hS
  have hScomp : IsCompact S :=
    (isCompact_sphere 0 1).inter_right (Submodule.closed_of_finiteDimensional _)
  have hbS : ∀ k, b k ∈ S := fun k => ⟨by simp [hbn k], hbC k⟩
  obtain ⟨c, hcS, φ, hφ, hlim⟩ := hScomp.tendsto_subseq hbS
  set r : ℕ → ℝ := fun k => x k / ‖p k‖ with hr
  have hr0 : ∀ k, 0 ≤ r k := fun k => div_nonneg (hx k) (hpn k).le
  have hr1 : ∀ k, 1 ≤ k → r k ≤ 1 / (k : ℝ) := by
    intro k hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    rw [hr]; simp only
    rw [div_le_div_iff₀ (hpn k) hkpos]
    have := hlt k
    linarith
  have hrlim : Tendsto (r ∘ φ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_atTop_nhds_zero_nat (Eventually.of_forall fun k => hr0 _) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hφk : k ≤ φ k := hφ.id_le k
    calc (r ∘ φ) k ≤ 1 / (φ k : ℝ) := hr1 (φ k) (le_trans hk hφk)
      _ ≤ 1 / (k : ℝ) := by
        apply one_div_le_one_div_of_le (by exact_mod_cast hk) (by exact_mod_cast hφk)
  obtain ⟨y⟩ := C_nonempty M
  have hall : ∀ᵐ z ∂M.QR y, ∀ k, 0 ≤ x k + p k ⬝ᵥ z :=
    ae_all_iff.2 fun k => (prj_mem_Dbar_iff M (a k)).2 (ha k) y
  have hc0 : ∀ᵐ z ∂M.QR y, 0 ≤ c ⬝ᵥ z := by
    filter_upwards [hall] with z hz
    have hdiv : ∀ k, 0 ≤ r k + b k ⬝ᵥ z := by
      intro k
      have e : r k + b k ⬝ᵥ z = ‖p k‖⁻¹ * (x k + p k ⬝ᵥ z) := by
        rw [hr, hb]; simp only [smul_dotProduct, smul_eq_mul]; rw [div_eq_inv_mul]; ring
      rw [e]; exact mul_nonneg (inv_nonneg.2 (hpn k).le) (hz k)
    have ht : Tendsto (fun k => r (φ k) + b (φ k) ⬝ᵥ z) atTop (𝓝 (0 + c ⬝ᵥ z)) :=
      hrlim.add (((C_cont_dot_left z).tendsto c).comp hlim)
    rw [zero_add] at ht
    exact ge_of_tendsto' ht fun k => hdiv (φ k)
  have hcL : c ∈ kerL M := C_mem_kerL_of_ae hH (hH.hFM.noArbitrage y c hc0)
  have hc0' : c = 0 := (Submodule.disjoint_def.1 (isCompl_kerL M).disjoint) c hcL hcS.2
  have : ‖c‖ = 1 := by simpa using hcS.1
  rw [hc0', norm_zero] at this
  exact zero_ne_one this
theorem exists_dot_bound (hH : Hyp M i domU U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → ∀ a ∈ Dbar M x, ∀ y,
      ∀ᵐ z ∂M.QR y, a ⬝ᵥ z ≤ C * x * ‖z‖ := by
  obtain ⟨C, hC, hb⟩ := exists_prj_bound hH
  refine ⟨d * C, by positivity, fun x hx a ha y => ?_⟩
  filter_upwards [prj_dot_ae M a y] with z hz
  rw [← hz]
  calc prj M a ⬝ᵥ z ≤ d * ‖prj M a‖ * ‖z‖ := dot_le_norm _ _
    _ ≤ d * (C * x) * ‖z‖ := by
        gcongr
        exact hb x hx a ha
    _ = d * C * x * ‖z‖ := by ring
end BauerleRiederMDP.PartialObs.TW


