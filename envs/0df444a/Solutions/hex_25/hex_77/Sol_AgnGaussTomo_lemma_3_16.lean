-- Prove2me | solution 1 for AgnGaussTomo.lemma_3_16
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-08T21:45:38.042587+00:00
-- url     : https://prove2.me/submissions/0e14a791-ab9f-489b-bd03-05c9c997d66c

import Mathlib
import Definitions.hex_93.hex_6a.Def_AgnGaussTomo_Succeeds
import Definitions.hex_ea.hex_0b.Def_AgnGaussTomo_IsSeededProjective
import Theorems.hex_7d.hex_8e.Thm_BosonicLearn_fockPOVM_of_effect
import Theorems.hex_fa.hex_31.Thm_LogLogJam_Supplement_nonadaptive_transcript_product
import Definitions.hex_5e.hex_05.Def_AgnGaussTomo_psi
import Theorems.hex_43.hex_3e.Thm_AgnGaussTomo_lemma_3_10
import Definitions.hex_63.hex_e9.Def_AgnGaussTomo_fobj
import Theorems.hex_df.hex_d2.Thm_AgnGaussTomo_lemma_3_11

/-!
# Direct gradient estimation by a four-phase Fourier measurement

The discrete projectors recover the vacuum column of a density operator from
recorded single-copy projective measurements. In the chart of one- and two-photon
vectors, the adjoint Bargmann differential maps the estimate to the gradient.
The finite Hilbert-valued sample mean obeys McDiarmid concentration.

Arulandu, Chen, Chen, Li and Ma, *Finding Gaussian Structure in Bosonic States*,
Lemma 3.16, equations (37)–(40), arXiv:2610.06810.
-/
/-!
The following three modules adapt the Apache-2.0 proof of McDiarmid's inequality
in StatLean/Stat-Lean, revision b972a0814e305fc132179660e3b2f9f1bfaf5b92.
The compatibility edits adapt Lean 4.35 elaboration to Lean 4.33.1.
Source: https://github.com/StatLean/Stat-Lean/tree/b972a0814e305fc132179660e3b2f9f1bfaf5b92
-/
section
/- Source module StatLean.ConcentrationInequalities.McDiarmid.CondHoeffding -/

/-!
# Conditional Hoeffding MGF lemma

Junwei Lu, *Big Data Analysis*, Springer Nature Switzerland, 2025
(ISBN 978-3-032-03160-0), Chapter 4 (Concentration Inequalities), §4.2
(Sub-Gaussian Random Variables), Theorem 4.7 (Hoeffding Inequality): for a real random variable `Z`
that is conditionally bounded in an interval of length `c = b − a` given a
sub-σ-algebra `m`, the conditional MGF of the centered random variable
`Z − E[Z|m]` is bounded by `exp(λ² c² / 8)` almost surely. This is the
per-step MGF estimate underpinning McDiarmid's bounded differences inequality
(Lu, *Big Data Analysis*, Chapter 5 §5.1, Theorem 5.1 (McDiarmid Inequality)).

The proof builds a `ProbabilityTheory.HasCondSubgaussianMGF` witness for
`W := Z − E[Z|m]` with parameter `((b − a)/2)² = c²/4`, by applying Mathlib's
unconditional Hoeffding lemma `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`
fiber-by-fiber against the conditional-expectation kernel `condExpKernel μ m`.
The fiber hypotheses (per-fiber boundedness, integrability, zero mean) are
transported from their global statements via `Measure.ae_ae_of_ae_comp`,
`Measure.ae_integrable_of_integrable_comp`, and
`condExp_ae_eq_trim_integral_condExpKernel` (plus `MeasureTheory.condExp_sub`
and `condExp_of_stronglyMeasurable` to identify `μ[W|m] = 0` a.s.). The bound
then follows from `HasCondSubgaussianMGF.ae_condExp_le`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace StatLean.ConcentrationInequalities

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [StandardBorelSpace Ω] {μ : Measure Ω}

/-- **Conditional Hoeffding MGF lemma** (Lu-BDA Chapter 4 §4.2 Sub-Gaussian Random Variables,
Theorem 4.7 (Hoeffding Inequality); per-step estimate for the McDiarmid Inequality, Chapter 5 §5.1
Theorem 5.1).

If a real random variable `Z` satisfies, almost surely,
`Z − E[Z|m] ∈ Set.Icc a b` for fixed reals `a, b`, then for every `λ : ℝ` the
conditional MGF obeys
`E[exp(λ (Z − E[Z|m])) | m] ≤ exp(λ² (b − a)² / 8)` almost surely.

The proof goes via the per-fiber unconditional Hoeffding lemma applied to the
conditional-expectation kernel `condExpKernel μ m`. -/
theorem condExp_hoeffding_mgf [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {Z : Ω → ℝ} {a b : ℝ}
    -- USER-INPUT: Z is integrable w.r.t. μ; Lu-BDA §4.2 (regularity, implicit in the book).
    (hZ_int : Integrable Z μ)
    -- USER-INPUT: Z − E[Z|m] ∈ [a,b] almost surely (length b−a = McDiarmid constant); Lu-BDA §4.2.
    (hbound : ∀ᵐ ω ∂μ, Z ω - (μ[Z | m]) ω ∈ Set.Icc a b)
    (lam : ℝ) :
    ∀ᵐ ω ∂μ, (μ[fun ω' => Real.exp (lam * (Z ω' - (μ[Z | m]) ω')) | m]) ω
      ≤ Real.exp (lam ^ 2 * (b - a) ^ 2 / 8) := by
  -- Centered variable `W := Z - μ[Z | m]` (pointwise).
  -- LEAN-ONLY: integrability and a.e. measurability of W.
  have hW_int : Integrable (fun ω => Z ω - (μ[Z | m]) ω) μ :=
    hZ_int.sub integrable_condExp
  have hW_aem : AEMeasurable (fun ω => Z ω - (μ[Z | m]) ω) μ :=
    hW_int.1.aemeasurable
  -- Step 1: `μ[W|m] = 0` a.e. (μ) — via `condExp_sub` and the fact that the inner
  -- `μ[Z | m]` is itself `m`-strongly-measurable hence its own conditional expectation.
  have h_inner : (μ[(μ[Z | m]) | m]) = (μ[Z | m]) := by
    refine condExp_of_stronglyMeasurable hm ?_ integrable_condExp
    exact stronglyMeasurable_condExp
  have h_sub :
      μ[fun ω => Z ω - (μ[Z | m]) ω | m]
        =ᵐ[μ] (μ[Z | m]) - μ[(μ[Z | m]) | m] :=
    condExp_sub hZ_int integrable_condExp m
  have h_condExp_W_zero :
      μ[fun ω => Z ω - (μ[Z | m]) ω | m] =ᵐ[μ] (0 : Ω → ℝ) := by
    filter_upwards [h_sub] with ω hω
    have : ((μ[Z | m]) - μ[(μ[Z | m]) | m]) ω = (μ[Z | m]) ω - (μ[(μ[Z | m]) | m]) ω := rfl
    rw [hω, this, h_inner]
    simp
  -- Step 1': lift to `μ.trim hm` via `m`-strong measurability.
  have h_condExp_W_zero_trim :
      μ[fun ω => Z ω - (μ[Z | m]) ω | m] =ᵐ[μ.trim hm] (0 : Ω → ℝ) :=
    stronglyMeasurable_condExp.ae_eq_trim_of_stronglyMeasurable hm
      stronglyMeasurable_zero h_condExp_W_zero
  -- Step 2: condExpKernel disintegration.
  have h_disint :
      μ[fun ω => Z ω - (μ[Z | m]) ω | m] =ᵐ[μ.trim hm]
        fun ω' => ∫ y, (Z y - (μ[Z | m]) y) ∂((condExpKernel μ m) ω') :=
    condExp_ae_eq_trim_integral_condExpKernel hm hW_int
  -- Per-fiber zero mean.
  have h_fiber_zero : ∀ᵐ ω' ∂(μ.trim hm),
      ∫ y, (Z y - (μ[Z | m]) y) ∂((condExpKernel μ m) ω') = 0 := by
    filter_upwards [h_disint.symm.trans h_condExp_W_zero_trim] with ω' h
    simpa using h
  -- Step 3: per-fiber boundedness.
  have hμ_eq : (condExpKernel μ m) ∘ₘ (μ.trim hm) = μ := condExpKernel_comp_trim hm
  have h_fiber_bound : ∀ᵐ ω' ∂(μ.trim hm),
      ∀ᵐ ω ∂((condExpKernel μ m) ω'), Z ω - (μ[Z | m]) ω ∈ Set.Icc a b := by
    refine Measure.ae_ae_of_ae_comp ?_
    rw [hμ_eq]; exact hbound
  -- Per-fiber AEMeasurable of W.
  have h_fiber_aem : ∀ᵐ ω' ∂(μ.trim hm),
      AEMeasurable (fun ω => Z ω - (μ[Z | m]) ω) ((condExpKernel μ m) ω') := by
    have h1 : Integrable (fun ω => Z ω - (μ[Z | m]) ω)
        ((condExpKernel μ m) ∘ₘ (μ.trim hm)) := by
      rw [hμ_eq]; exact hW_int
    filter_upwards [Measure.ae_integrable_of_integrable_comp h1] with ω' hI
    exact hI.aestronglyMeasurable.aemeasurable
  -- Step 4: assemble `Kernel.HasSubgaussianMGF` witness, i.e. `HasCondSubgaussianMGF`.
  have hCS : HasCondSubgaussianMGF m hm (fun ω => Z ω - (μ[Z | m]) ω)
      ((‖b - a‖₊ / 2) ^ 2) μ := by
    refine ⟨?_, ?_⟩
    · intro t
      rw [hμ_eq]
      exact integrable_exp_mul_of_mem_Icc hW_aem hbound
    · filter_upwards [h_fiber_bound, h_fiber_zero, h_fiber_aem]
        with ω' h_bd h_mean h_aem t
      have h_subg :
          HasSubgaussianMGF (fun ω => Z ω - (μ[Z | m]) ω)
            ((‖b - a‖₊ / 2) ^ 2) ((condExpKernel μ m) ω') :=
        hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero h_aem h_bd h_mean
      exact h_subg.mgf_le t
  -- Step 5: extract conditional MGF bound; convert the constant.
  have hAE := hCS.ae_condExp_le lam
  -- `(((‖b - a‖₊ / 2)^2 : ℝ≥0) : ℝ) = (b - a)^2 / 4`.
  have h_const : ((((‖b - a‖₊ : ℝ≥0) / 2) ^ 2 : ℝ≥0) : ℝ) = (b - a) ^ 2 / 4 := by
    push_cast
    rw [Real.norm_eq_abs, div_pow, sq_abs]
    ring
  filter_upwards [hAE] with ω hω
  refine hω.trans (le_of_eq ?_)
  apply congr_arg Real.exp
  rw [h_const]
  ring

end StatLean.ConcentrationInequalities

end

section
/- Source module StatLean.ConcentrationInequalities.McDiarmid.DoobDecomposition -/

/-! # Doob-martingale MGF bound (Lu-BDA §5.1, Theorem 5.1, McDiarmid Inequality)

We prove that McDiarmid's bounded-differences function satisfies
`HasSubgaussianMGF (f(X) − E[f(X)]) (∑ₖ (‖cₖ‖₊/2)²) μ`
by building the Doob martingale Mₖ = E[f(X) | σ(X₀,...,Xₖ₋₁)] and applying
Mathlib's Azuma–Hoeffding tower theorem `HasSubgaussianMGF.sum_of_hasCondSubgaussianMGF`.

MGF bound: `∀ λ, E[exp(λ(f(X) − E[f(X)]))] ≤ exp(λ² ∑ₖ cₖ²/8)`.

**Architecture:**
1. `allVars`, `natFiltration`, `doobMartingale`, `doobIncrement` — the core objects.
2. Independence-factorization machinery (`§5.1`): `projVars`/`combineAt`/`condMean`,
   `condDistrib_eq_const_of_indepFun` (independence ⇒ conditional law = marginal),
   `condExpKernel_ae_eq_const_of_measurable` (fiber-constancy), `increment_factorization`
   (`Mⱼ = condMean` of the prefix block), `condMean_update_le` (oscillation `≤ cₖ`).
3. `increment_bounded_of_bounded_differences` — the per-increment `[−cₖ, cₖ]` / fiber-wise
   `[a, a+cₖ]` bounds, assembled from the §5.1 machinery.
4. `increment_hasCondSubgaussianMGF` — proved by wrapping `condExp_hoeffding_mgf`
   (CondHoeffding.lean) fiber-by-fiber.
5. `mgf_sub_expectation_le` — proved rigorously via
   `HasSubgaussianMGF.sum_of_hasCondSubgaussianMGF`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace StatLean.ConcentrationInequalities

section FiberConstancy

-- Variable order `{m} [mΩ]` keeps `mΩ` as the canonical `MeasurableSpace Ω` instance for
-- `Measure Ω`, while exposing the sub-σ-algebra `m` as a hypothesis (cf. Mathlib's
-- `condExpKernel` API). This block is `β`-free, so it lives outside `DoobDecomposition`.
variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {α : Type*} [MeasurableSpace α] [MeasurableEq α]

/-- **Helper.** Any `m`-measurable function is a.e. constant (equal to its value at `ω'`) on the
fiber `condExpKernel μ m ω'`. Proof: under `μ.trim hm ⊗ₘ condExpKernel μ m` the pair `(ω', ω)`
is supported on the diagonal, so `g ω = g ω'` a.e. -/
private lemma condExpKernel_ae_eq_const_of_measurable (hm : m ≤ mΩ)
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → α} (hg : Measurable[m] g) :
    ∀ᵐ ω' ∂(μ.trim hm), ∀ᵐ ω ∂(condExpKernel μ m ω'), g ω = g ω' := by
  have : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  have hcompProd :
      ∀ᵐ p ∂((μ.trim hm) ⊗ₘ condExpKernel μ m), g p.2 = g p.1 := by
    rw [compProd_trim_condExpKernel hm]
    have hdiag : @AEMeasurable Ω (Ω × Ω) (m.prod mΩ) mΩ (fun ω => (id ω, id ω)) μ :=
      @Measurable.aemeasurable Ω (Ω × Ω) mΩ (m.prod mΩ) (fun ω => (id ω, id ω)) μ
        (@Measurable.prodMk Ω mΩ Ω Ω m mΩ id id (measurable_id'' hm) measurable_id)
    have hset : MeasurableSet[m.prod mΩ] {p : Ω × Ω | g p.2 = g p.1} :=
      measurableSet_eq_fun ((hg.mono hm le_rfl).comp measurable_snd) (hg.comp measurable_fst)
    exact (@ae_map_iff Ω (Ω × Ω) mΩ (m.prod mΩ) μ (fun ω => (id ω, id ω))
      hdiag (fun p => g p.2 = g p.1) hset).mpr (ae_of_all _ (fun ω => rfl))
  exact Measure.ae_ae_of_ae_compProd hcompProd

end FiberConstancy

section DoobDecomposition

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {β : Fin n → Type*} [(i : Fin n) → MeasurableSpace (β i)]
  -- LEAN-ONLY: standard-Borel coordinate spaces; needed for condDistrib / condExpKernel
  -- disintegration of the per-coordinate conditional laws. Polish/finite/countable
  -- coordinate spaces all qualify, so this is a mild standard restriction.
  [∀ i, StandardBorelSpace (β i)] [∀ i, Nonempty (β i)]

/-! ### §1 Objects -/

/-- Pack `n` random variables into a product-valued map.
    Constitutive (Lu-BDA §5.1): the joint observable. -/
def allVars (X : ∀ i : Fin n, Ω → β i) : Ω → Π i : Fin n, β i :=
  fun ω i => X i ω

/-- Natural filtration Fₖ = σ(X₀,...,Xₖ₋₁).
    Constitutive (Lu-BDA §5.1): reveals coordinates one at a time. -/
noncomputable def natFiltration
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i)) :
    Filtration ℕ mΩ where
  seq k := ⨆ j : {j : Fin n // (j : ℕ) < k}, MeasurableSpace.comap (X j.1) inferInstance
  mono' {_ _} hkl := iSup_le fun ⟨j, hj⟩ => le_iSup_of_le ⟨j, hj.trans_le hkl⟩ le_rfl
  -- LEAN-ONLY: after destructuring {j : Fin n // j.val < k}, j : Fin n so hX j applies.
  le' _ := iSup_le fun ⟨j, _⟩ => measurable_iff_comap_le.mp (hX j)

/-- Doob martingale Mₖ = E[f(X) | Fₖ]. -/
noncomputable def doobMartingale
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (μ : Measure Ω) : ℕ → Ω → ℝ :=
  fun k => μ[f ∘ allVars X | (natFiltration X hX) k]

/-- Doob increment: Δ₀ = 0, Δₖ₊₁ = Mₖ₊₁ − Mₖ. -/
noncomputable def doobIncrement
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (μ : Measure Ω) : ℕ → Ω → ℝ
  | 0 => 0
  | k + 1 => doobMartingale X hX f μ (k + 1) - doobMartingale X hX f μ k

/-! ### §2 Structural lemmas -/

private lemma natFiltration_zero_eq_bot
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i)) :
    (natFiltration X hX) 0 = ⊥ := by
  change (⨆ j : {j : Fin n // (j : ℕ) < 0},
        MeasurableSpace.comap (X j.1) inferInstance) = ⊥
  exact le_antisymm
    (iSup_le (fun ⟨_, hj⟩ => absurd hj (Nat.not_lt_zero _)))
    bot_le

private lemma natFiltration_n_stronglyMeasurable
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (hf : Measurable f) :
    StronglyMeasurable[(natFiltration X hX) n] (f ∘ allVars X) := by
  -- Override the ambient MeasurableSpace Ω with (natFiltration X hX) n so that
  -- standard lemmas (measurable_pi_lambda, measurable_iff_comap_le) produce the
  -- correct domain sigma-algebra without explicit @ annotations.
  let : MeasurableSpace Ω := (natFiltration X hX) n
  suffices h : Measurable (f ∘ allVars X) from h.stronglyMeasurable
  apply hf.comp
  apply measurable_pi_lambda _
  intro i
  -- X i is measurable w.r.t. (natFiltration X hX) n because
  -- comap (X i) inferInstance ≤ ⨆ j, comap (X j) inferInstance = (natFiltration X hX) n.
  exact measurable_iff_comap_le.mpr
    (le_iSup_of_le (⟨i, i.isLt⟩ : {j : Fin n // (j : ℕ) < n}) le_rfl)

private lemma doobMartingale_zero_eq_mean
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) {μ : Measure Ω} [IsProbabilityMeasure μ] :
    doobMartingale X hX f μ 0 = fun _ => ∫ ω', f (allVars X ω') ∂μ := by
  simp only [doobMartingale]
  rw [show (natFiltration X hX) 0 = ⊥ from natFiltration_zero_eq_bot X hX]
  simp [condExp_bot, Function.comp]

private lemma doobMartingale_n_eq_f
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (hf : Measurable f) {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hf_int : Integrable (f ∘ allVars X) μ) :
    doobMartingale X hX f μ n = f ∘ allVars X := by
  simp only [doobMartingale]
  exact condExp_of_stronglyMeasurable ((natFiltration X hX).le n)
    (natFiltration_n_stronglyMeasurable X hX f hf) hf_int

private lemma sum_doobIncrement_telescope
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (μ : Measure Ω)
    (k : ℕ) (ω : Ω) :
    ∑ i ∈ Finset.range (k + 1), doobIncrement X hX f μ i ω =
      doobMartingale X hX f μ k ω - doobMartingale X hX f μ 0 ω := by
  induction k with
  | zero => simp [doobIncrement]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [doobIncrement, Pi.sub_apply]
    ring

private lemma doobIncrement_stronglyAdapted
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] :
    StronglyAdapted (natFiltration X hX) (doobIncrement X hX f μ) := by
  intro k
  match k with
  | 0 => exact stronglyMeasurable_const
  | k + 1 =>
    -- Unfold to: StronglyMeasurable[(natFiltration X hX) (k+1)]
    --   (μ[f ∘ allVars X | (natFiltration X hX) (k+1)] - μ[f ∘ allVars X | (natFiltration X hX) k])
    simp only [doobIncrement, doobMartingale]
    exact stronglyMeasurable_condExp.sub
      (stronglyMeasurable_condExp.mono ((natFiltration X hX).mono' (Nat.le_succ k)))

/-! ### §3 Sub-Gaussian parameter book-keeping -/

private noncomputable def doobCY (c : Fin n → ℝ) : ℕ → ℝ≥0
  | 0 => 0
  | k + 1 => if hk : k < n then (‖c ⟨k, hk⟩‖₊ / 2) ^ 2 else 0

private lemma doobCY_zero (c : Fin n → ℝ) : doobCY c 0 = 0 := rfl

private lemma doobCY_succ (c : Fin n → ℝ) (k : ℕ) (hk : k < n) :
    doobCY c (k + 1) = (‖c ⟨k, hk⟩‖₊ / 2) ^ 2 := by simp [doobCY, hk]

private lemma sum_doobCY_eq (c : Fin n → ℝ) :
    ∑ i ∈ Finset.range (n + 1), doobCY c i = ∑ k : Fin n, (‖c k‖₊ / 2) ^ 2 := by
  -- sum_range_succ' rewrites ∑_{i<n+1} = ∑_{i<n} f(i+1) + f(0).
  rw [Finset.sum_range_succ', doobCY_zero, add_zero]
  -- sum_fin_eq_sum_range rewrites ∑_{k:Fin n} = ∑_{i<n} if h:i<n then f⟨i,h⟩ else 0.
  rw [Finset.sum_fin_eq_sum_range]
  -- Both sums now over range n; each term equals doobCY c (i+1) = if h:i<n then ... else 0.
  -- congr 1 closes by definitional equality of doobCY.
  congr 1

/-! ### §5.1 Independence factorization machinery -/

/-- Coordinates of `X` in the index set `S`, with coordinates outside `S` replaced by an
    arbitrary fixed value. LEAN-ONLY: packages the `σ(Xᵢ : i ∈ S)`-measurable "block" of
    `allVars X` as a single map into the (standard-Borel) product space, so we can feed it
    to `condDistrib` / `condExp_prod_ae_eq_integral_condDistrib`. -/
private noncomputable def projVars (X : ∀ i : Fin n, Ω → β i) (S : Finset (Fin n)) :
    Ω → Π i : Fin n, β i :=
  fun ω i => if i ∈ S then X i ω else Classical.arbitrary (β i)

/-- Reassemble a product value from its `S`-block (`w`) and `Sᶜ`-block (`v`). -/
private def combineAt (S : Finset (Fin n)) (w v : Π i : Fin n, β i) : Π i : Fin n, β i :=
  fun i => if i ∈ S then w i else v i

/-- The prefix index set `{i : Fin n | (i : ℕ) < j}`, generating the filtration level `Fⱼ`. -/
private def headSet (j : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => (i : ℕ) < j)

private lemma measurable_projVars (X : ∀ i : Fin n, Ω → β i)
    (hX : ∀ i : Fin n, Measurable (X i)) (S : Finset (Fin n)) :
    Measurable (projVars X S) := by
  apply measurable_pi_lambda _
  intro i
  by_cases h : i ∈ S
  · simp only [projVars, h, ite_true]; exact hX i
  · simp only [projVars, h, ite_false]; exact measurable_const

private lemma measurable_combineAt (S : Finset (Fin n)) :
    Measurable (fun p : (Π i : Fin n, β i) × (Π i : Fin n, β i) => combineAt S p.1 p.2) := by
  apply measurable_pi_lambda _
  intro i
  by_cases h : i ∈ S
  · simp only [combineAt, h, ite_true]; exact (measurable_pi_apply i).comp measurable_fst
  · simp only [combineAt, h, ite_false]; exact (measurable_pi_apply i).comp measurable_snd

/-- On the `S`-block / `Sᶜ`-block decomposition, recombining reproduces `allVars X`. -/
private lemma combineAt_projVars (X : ∀ i : Fin n, Ω → β i) (S : Finset (Fin n)) (ω : Ω) :
    combineAt S (projVars X S ω) (projVars X Sᶜ ω) = allVars X ω := by
  funext i
  by_cases h : i ∈ S
  · simp only [combineAt, projVars, h, ite_true, allVars]
  · have hc : i ∈ Sᶜ := Finset.mem_compl.mpr h
    simp only [combineAt, projVars, h, ite_false, hc, ite_true, allVars]

/-- **Helper (STEP 1).** If `W` and `Z` are independent, the conditional distribution of `Z`
given `W` is a.e. the constant kernel returning `Z`'s marginal law `μ.map Z`. -/
private lemma condDistrib_eq_const_of_indepFun
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {γ : Type*} [MeasurableSpace γ]
    {δ : Type*} [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
    {W : α → γ} {Z : α → δ} (hW : Measurable W) (hZ : Measurable Z)
    (h : IndepFun W Z μ) :
    condDistrib Z W μ =ᵐ[μ.map W] Kernel.const γ (μ.map Z) := by
  have h2 : μ.map (fun a => (W a, Z a)) = (μ.map W) ⊗ₘ (Kernel.const γ (μ.map Z)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable hZ.aemeasurable).1 h,
        Measure.compProd_const]
  exact condDistrib_ae_eq_of_measure_eq_compProd W hZ.aemeasurable h2

/-- The σ-algebra generated by the prefix block `projVars X (headSet j)` is exactly the
filtration level `Fⱼ = σ(X₀,...,Xⱼ₋₁)`. -/
private lemma comap_projVars_headSet
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i)) (j : ℕ) :
    MeasurableSpace.comap (projVars X (headSet j)) inferInstance = (natFiltration X hX) j := by
  apply le_antisymm
  · -- `comap ≤ Fⱼ`: `projVars X (headSet j)` is `Fⱼ`-measurable.
    let : MeasurableSpace Ω := (natFiltration X hX) j
    refine measurable_iff_comap_le.mp ?_
    refine measurable_pi_lambda _ (fun i => ?_)
    by_cases h : i ∈ headSet j
    · have hij : (i : ℕ) < j := by simpa [headSet, Finset.mem_filter] using h
      simp only [projVars, h, ite_true]
      exact measurable_iff_comap_le.mpr
        (le_iSup_of_le (⟨i, hij⟩ : {l : Fin n // (l : ℕ) < j}) le_rfl)
    · simp only [projVars, h, ite_false]; exact measurable_const
  · -- `Fⱼ ≤ comap`: each generator `comap (X l)` (with `l < j`) factors through `projVars`.
    refine iSup_le ?_
    rintro ⟨l, hl⟩
    have hxl : X l = (fun w : Π i : Fin n, β i => w l) ∘ (projVars X (headSet j)) := by
      funext ω
      have hmem : l ∈ headSet j := by simp [headSet, Finset.mem_filter, hl]
      simp only [Function.comp_apply, projVars, hmem, ite_true]
    calc MeasurableSpace.comap (X l) inferInstance
        = MeasurableSpace.comap (projVars X (headSet j))
            (MeasurableSpace.comap (fun w : Π i : Fin n, β i => w l) inferInstance) := by
          rw [hxl, ← MeasurableSpace.comap_comp]
      _ ≤ MeasurableSpace.comap (projVars X (headSet j)) inferInstance :=
          MeasurableSpace.comap_mono (le_iSup (fun a => MeasurableSpace.comap
            (fun w : Π i : Fin n, β i => w a) inferInstance) l)

/-- The prefix block `projVars X S` and its complement `projVars X Sᶜ` are independent,
inherited from the mutual independence of the family `X`. -/
private lemma indepFun_projVars (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    {μ : Measure Ω} (hX_indep : iIndepFun X μ) (S : Finset (Fin n)) :
    IndepFun (projVars X S) (projVars X Sᶜ) μ := by
  classical
  -- Fill a `T`-indexed tuple back into the full product (others arbitrary).
  let fill : ∀ (T : Finset (Fin n)), (Π i : T, β i) → (Π i : Fin n, β i) :=
    fun _ t i => if h : i ∈ _ then t ⟨i, h⟩ else Classical.arbitrary (β i)
  have hfill : ∀ T, Measurable (fill T) := by
    intro T
    refine measurable_pi_lambda _ (fun i => ?_)
    by_cases h : i ∈ T
    · simp only [fill, h, dif_pos]; exact measurable_pi_apply _
    · simp only [fill, h, dif_neg, not_false_iff]; exact measurable_const
  have hcomp : ∀ T, projVars X T = (fill T) ∘ (fun a (i : T) => X i a) := by
    intro T; funext ω i
    by_cases h : i ∈ T
    · simp only [projVars, h, ite_true, Function.comp, fill, dif_pos]
    · simp only [projVars, h, ite_false, Function.comp, fill, dif_neg, not_false_iff]
  rw [hcomp S, hcomp Sᶜ]
  exact (hX_indep.indepFun_finset S Sᶜ disjoint_compl_right hX).comp (hfill S) (hfill Sᶜ)

/-- The "future-averaged conditional mean": for a prefix value `w` (the `S`-block), integrate `f`
over the `Sᶜ`-block against its marginal law. This is the function `g` in McDiarmid's argument:
`Mⱼ = condMean … (Fⱼ-block of X)`. -/
private noncomputable def condMean (X : ∀ i : Fin n, Ω → β i) (f : (Π i : Fin n, β i) → ℝ)
    (μ : Measure Ω) (S : Finset (Fin n)) (w : Π i : Fin n, β i) : ℝ :=
  ∫ v, f (combineAt S w v) ∂(μ.map (projVars X Sᶜ))

/-- **Helper (factorization).** Under independence, the Doob martingale `Mⱼ = E[f(X) | Fⱼ]` equals
`condMean` evaluated at the `Fⱼ`-block of `X`. Proof: `condExp_prod_ae_eq_integral_condDistrib`
turns the conditional expectation into an integral against `condDistrib`, then `STEP 1`
(`condDistrib_eq_const_of_indepFun`) replaces that kernel by the `Sᶜ`-block marginal. -/
private lemma increment_factorization
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (hf : Measurable f)
    (hf_int : Integrable (f ∘ allVars X) μ)
    (hX_indep : iIndepFun X μ) (j : ℕ) :
    doobMartingale X hX f μ j =ᵐ[μ] condMean X f μ (headSet j) ∘ projVars X (headSet j) := by
  set S := headSet j with hS
  set W := projVars X S with hW_def
  set V := projVars X Sᶜ with hV_def
  set F : (Π i : Fin n, β i) × (Π i : Fin n, β i) → ℝ :=
    fun p => f (combineAt S p.1 p.2) with hF_def
  have hW : Measurable W := measurable_projVars X hX S
  have hV : Measurable V := measurable_projVars X hX Sᶜ
  have hF : StronglyMeasurable F := (hf.comp (measurable_combineAt S)).stronglyMeasurable
  have hFWV : (fun ω => F (W ω, V ω)) = f ∘ allVars X := by
    funext ω; simp only [hF_def, Function.comp_apply, hW_def, hV_def, combineAt_projVars]
  have hFint : Integrable (fun ω => F (W ω, V ω)) μ := by rw [hFWV]; exact hf_int
  have hce := condExp_prod_ae_eq_integral_condDistrib (μ := μ) hW hV.aemeasurable hF hFint
  have hfilt : (natFiltration X hX) j = MeasurableSpace.comap W inferInstance :=
    (comap_projVars_headSet X hX j).symm
  have hindep : IndepFun W V μ := indepFun_projVars X hX hX_indep S
  have hcd := condDistrib_eq_const_of_indepFun hW hV hindep
  have hpull : (fun ω => ∫ v, F (W ω, v) ∂(condDistrib V W μ (W ω)))
      =ᵐ[μ] (fun ω => ∫ v, F (W ω, v) ∂(μ.map V)) := by
    have hΦΨ : (fun a => ∫ v, F (a, v) ∂(condDistrib V W μ a))
        =ᵐ[μ.map W] (fun a => ∫ v, F (a, v) ∂(μ.map V)) := by
      filter_upwards [hcd] with a ha
      rw [ha, Kernel.const_apply]
    exact ae_eq_comp hW.aemeasurable hΦΨ
  have hdoob : doobMartingale X hX f μ j
      = μ[fun a => F (W a, V a) | MeasurableSpace.comap W inferInstance] := by
    simp only [doobMartingale]; rw [hfilt, ← hFWV]
  have hlast : (fun ω => ∫ v, F (W ω, v) ∂(μ.map V)) = condMean X f μ S ∘ projVars X S := by
    funext ω; simp only [condMean, Function.comp_apply, hF_def, hV_def, hW_def]
  calc doobMartingale X hX f μ j
      =ᵐ[μ] (fun ω => ∫ v, F (W ω, v) ∂(condDistrib V W μ (W ω))) := by rw [hdoob]; exact hce
    _ =ᵐ[μ] (fun ω => ∫ v, F (W ω, v) ∂(μ.map V)) := hpull
    _ = condMean X f μ S ∘ projVars X S := hlast

private lemma measurable_combineAt_right (S : Finset (Fin n)) (w : Π i : Fin n, β i) :
    Measurable (fun v : Π i : Fin n, β i => combineAt S w v) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  by_cases h : i ∈ S
  · simp only [combineAt, h, ite_true]; exact measurable_const
  · simp only [combineAt, h, ite_false]; exact measurable_pi_apply i

/-- Updating coordinate `i₀ ∈ S` in the `S`-block commutes with recombining. -/
private lemma combineAt_update (S : Finset (Fin n)) {i0 : Fin n} (hi0 : i0 ∈ S)
    (w v : Π i : Fin n, β i) (y : β i0) :
    combineAt S (Function.update w i0 y) v = Function.update (combineAt S w v) i0 y := by
  funext i
  by_cases hik : i = i0
  · subst hik; simp only [combineAt, hi0, ite_true, Function.update_self]
  · rw [Function.update_of_ne hik]
    by_cases h : i ∈ S
    · simp only [combineAt, h, ite_true, Function.update_of_ne hik]
    · simp only [combineAt, h, ite_false]

/-- **Helper (oscillation).** `condMean` has oscillation `≤ b` in any single coordinate `i₀ ∈ S`,
where `b` bounds the corresponding bounded difference of `f`. (If the integrals diverge, both
`condMean` values are `0`, so the bound holds trivially.) -/
private lemma condMean_update_le
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (hf : Measurable f)
    {i0 : Fin n} {b : ℝ}
    (hb : ∀ x : Π i : Fin n, β i, ∀ z : β i0, |f x - f (Function.update x i0 z)| ≤ b)
    (S : Finset (Fin n)) (hi0 : i0 ∈ S) (w : Π i : Fin n, β i) (y : β i0) :
    |condMean X f μ S w - condMean X f μ S (Function.update w i0 y)| ≤ b := by
  classical
  have : IsProbabilityMeasure (μ.map (projVars X Sᶜ)) :=
    μ.isProbabilityMeasure_map (measurable_projVars X hX Sᶜ).aemeasurable
  have ha_meas : Measurable (fun v => f (combineAt S w v)) :=
    hf.comp (measurable_combineAt_right S w)
  have hb_meas : Measurable (fun v => f (Function.update (combineAt S w v) i0 y)) := by
    refine hf.comp (measurable_pi_lambda _ (fun i => ?_))
    by_cases hik : i = i0
    · subst hik; simp only [Function.update_self]; exact measurable_const
    · simp only [Function.update_of_ne hik]; exact (measurable_combineAt_right S w).eval
  have hgbound : ∀ v, |f (combineAt S w v) - f (Function.update (combineAt S w v) i0 y)| ≤ b :=
    fun v => hb (combineAt S w v) y
  have hg_int : Integrable (fun v => f (combineAt S w v)
      - f (Function.update (combineAt S w v) i0 y)) (μ.map (projVars X Sᶜ)) :=
    Integrable.mono' (integrable_const b)
      (ha_meas.aestronglyMeasurable.sub hb_meas.aestronglyMeasurable)
      (ae_of_all _ (fun v => by rw [Real.norm_eq_abs]; exact hgbound v))
  have hrw : condMean X f μ S (Function.update w i0 y)
      = ∫ v, f (Function.update (combineAt S w v) i0 y) ∂(μ.map (projVars X Sᶜ)) := by
    unfold condMean
    refine integral_congr_ae (ae_of_all _ (fun v => ?_))
    change f (combineAt S (Function.update w i0 y) v) = f (Function.update (combineAt S w v) i0 y)
    rw [combineAt_update S hi0 w v y]
  rw [hrw, show condMean X f μ S w
      = ∫ v, f (combineAt S w v) ∂(μ.map (projVars X Sᶜ)) from rfl]
  by_cases hint : Integrable (fun v => f (combineAt S w v)) (μ.map (projVars X Sᶜ))
  · have hbb_int : Integrable (fun v => f (Function.update (combineAt S w v) i0 y))
        (μ.map (projVars X Sᶜ)) := by
      refine (hint.sub hg_int).congr (ae_of_all _ (fun v => ?_))
      simp only [Pi.sub_apply]; ring
    rw [← integral_sub hint hbb_int]
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ v, |f (combineAt S w v) - f (Function.update (combineAt S w v) i0 y)|
            ∂(μ.map (projVars X Sᶜ))
        ≤ ∫ _, b ∂(μ.map (projVars X Sᶜ)) :=
          integral_mono hg_int.abs (integrable_const b) hgbound
      _ = b := by simp
  · have hbb_nint : ¬ Integrable (fun v => f (Function.update (combineAt S w v) i0 y))
        (μ.map (projVars X Sᶜ)) := fun hbb => hint (by
          refine (hbb.add hg_int).congr (ae_of_all _ (fun v => ?_))
          simp only [Pi.add_apply]; ring)
    rw [integral_undef hint, integral_undef hbb_nint, sub_zero, abs_zero]
    exact (abs_nonneg _).trans (hb (Classical.arbitrary _) (Classical.arbitrary _))

/-- **Helper (tower).** On the trim measure, `Mₖ` is the `condExpKernel`-fiber average of
`Mₖ₊₁`, via the tower property `Mₖ = E[Mₖ₊₁ | Fₖ]`. -/
private lemma doobMartingale_eq_integral_condExpKernel
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (k : ℕ) :
    doobMartingale X hX f μ k =ᵐ[μ.trim ((natFiltration X hX).le k)]
      fun ω' => ∫ ω, doobMartingale X hX f μ (k + 1) ω
        ∂(condExpKernel μ ((natFiltration X hX) k) ω') := by
  have hm := (natFiltration X hX).le k
  have htower : doobMartingale X hX f μ k =ᵐ[μ]
      μ[doobMartingale X hX f μ (k + 1) | (natFiltration X hX) k] := by
    simp only [doobMartingale]
    exact (Filtration.condExp_condExp (f ∘ allVars X) (natFiltration X hX) (Nat.le_succ k)).symm
  have htower_trim : doobMartingale X hX f μ k =ᵐ[μ.trim hm]
      μ[doobMartingale X hX f μ (k + 1) | (natFiltration X hX) k] := by
    refine StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable hm ?_
      stronglyMeasurable_condExp htower
    simp only [doobMartingale]; exact stronglyMeasurable_condExp
  exact htower_trim.trans (condExp_ae_eq_trim_integral_condExpKernel hm integrable_condExp)

/-! ### §4 Conditional sub-Gaussianity of each increment -/

/-- Under `iIndepFun X μ` and the bounded-differences condition, the Doob increment
    `Δₖ₊₁ = Mₖ₊₁ − Mₖ` is globally a.e. bounded in `[−cₖ, cₖ]` and fiber-wise a.e. bounded in an
    interval of length exactly `cₖ`.

    Proof: by `increment_factorization`, `Mₖ₊₁ = condMean (Fₖ₊₁-block)`; on a `Fₖ`-fiber the past
    coordinates are frozen (`condExpKernel_ae_eq_const_of_measurable`), so `Mₖ₊₁` reduces to a
    function `φ` of `Xₖ` whose oscillation is `≤ cₖ` (`condMean_update_le`). Subtracting the
    fiber-constant `Mₖ` lands `Δₖ₊₁` in `[inf φ − Mₖ, inf φ − Mₖ + cₖ]`; since `Mₖ` is the fiber
    average of `Mₖ₊₁` (`doobMartingale_eq_integral_condExpKernel`) it lies in `[inf φ, inf φ + cₖ]`,
    so the lower endpoint is in `[−cₖ, 0]`, yielding the global bound by transfer back to `μ`. -/
private lemma increment_bounded_of_bounded_differences
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (hf : Measurable f)
    (hf_int : Integrable (f ∘ allVars X) μ)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    -- USER-INPUT: bounded differences Dᵢf ≤ cᵢ; Lu-BDA §5.1.
    (hbd : ∀ k : Fin n, ∀ x : Π i : Fin n, β i, ∀ y : β k,
        |f x - f (Function.update x k y)| ≤ c k)
    -- USER-INPUT: independence of (X i); Lu-BDA §5.1.
    (hX_indep : iIndepFun X μ)
    (k : ℕ) (hk : k < n) :
    -- Global a.e. bound (used for integrable_exp_mul).
    (∀ᵐ ω ∂μ, doobIncrement X hX f μ (k + 1) ω ∈ Set.Icc (-(c ⟨k, hk⟩)) (c ⟨k, hk⟩)) ∧
    -- Fiber-wise bound of length cₖ (used for the tight MGF constant).
    (∀ᵐ ω' ∂(μ.trim ((natFiltration X hX).le k)),
      ∃ a : ℝ, ∀ᵐ ω ∂(condExpKernel μ ((natFiltration X hX) k) ω'),
        doobIncrement X hX f μ (k + 1) ω ∈ Set.Icc a (a + c ⟨k, hk⟩)) := by
  classical
  set i0 : Fin n := ⟨k, hk⟩ with hi0_def
  set S : Finset (Fin n) := headSet (k + 1) with hS_def
  set Sp : Finset (Fin n) := headSet k with hSp_def
  have hi0val : (i0 : ℕ) = k := rfl
  have hi0S : i0 ∈ S := by
    rw [hS_def]
    simp only [headSet, Finset.mem_filter, Finset.mem_univ, true_and, hi0val]; omega
  -- Factorization of Mₖ₊₁ as `condMean` of the prefix block.
  have hfact : doobMartingale X hX f μ (k + 1) =ᵐ[μ]
      fun ω => condMean X f μ S (projVars X S ω) := by
    have h := increment_factorization X hX f hf hf_int hX_indep (k + 1)
    rw [← hS_def] at h; exact h
  -- Pointwise: the (≤k)-block equals the (<k)-block with coordinate `i0` reset to `Xₖ`.
  have hWW' : ∀ ω, projVars X S ω = Function.update (projVars X Sp ω) i0 (X i0 ω) := by
    intro ω; funext i
    by_cases hii0 : i = i0
    · subst hii0; simp only [projVars, Function.update_self, if_pos hi0S]
    · rw [Function.update_of_ne hii0]
      have hval : (i : ℕ) ≠ k := fun h => hii0 (by rw [hi0_def]; exact Fin.ext h)
      by_cases hiS : i ∈ S
      · have hiSp : i ∈ Sp := by
          simp only [hS_def, headSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
          simp only [hSp_def, headSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        simp only [projVars, if_pos hiS, if_pos hiSp]
      · have hiSp : i ∉ Sp := by
          simp only [hS_def, headSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
          simp only [hSp_def, headSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        simp only [projVars, if_neg hiS, if_neg hiSp]
  -- The (<k)-block is `Fₖ`-measurable.
  have hW'meas : Measurable[(natFiltration X hX) k] (projVars X Sp) := by
    rw [measurable_iff_comap_le, hSp_def]; exact le_of_eq (comap_projVars_headSet X hX k)
  -- `MeasurableEq` on the (standard-Borel) product space, for the fiber-constancy of the past.
  have hMEq : MeasurableEq (Π i : Fin n, β i) := by
    infer_instance
  have hconst_W' := condExpKernel_ae_eq_const_of_measurable (μ := μ)
    ((natFiltration X hX).le k) hW'meas
  have hM0meas : Measurable[(natFiltration X hX) k] (doobMartingale X hX f μ k) := by
    simp only [doobMartingale]; exact stronglyMeasurable_condExp.measurable
  have hconst_M0 := condExpKernel_ae_eq_const_of_measurable (μ := μ)
    ((natFiltration X hX).le k) hM0meas
  have hfact_fiber : ∀ᵐ ω' ∂(μ.trim ((natFiltration X hX).le k)),
      ∀ᵐ ω ∂(condExpKernel μ ((natFiltration X hX) k) ω'),
        doobMartingale X hX f μ (k + 1) ω = condMean X f μ S (projVars X S ω) :=
    Measure.ae_ae_of_ae_comp
      (by rw [condExpKernel_comp_trim ((natFiltration X hX).le k)]; exact hfact)
  have hM0_int := doobMartingale_eq_integral_condExpKernel (μ := μ) X hX f k
  have hM1_int_fiber : ∀ᵐ ω' ∂(μ.trim ((natFiltration X hX).le k)),
      Integrable (doobMartingale X hX f μ (k + 1))
        (condExpKernel μ ((natFiltration X hX) k) ω') := by
    have h1 : Integrable (doobMartingale X hX f μ (k + 1))
        (condExpKernel μ ((natFiltration X hX) k) ∘ₘ μ.trim ((natFiltration X hX).le k)) := by
      rw [condExpKernel_comp_trim ((natFiltration X hX).le k)]; exact integrable_condExp
    exact Measure.ae_integrable_of_integrable_comp h1
  -- Core per-fiber claim: a length-`cₖ` interval `[a, a+cₖ]` with `a ∈ [−cₖ, 0]`.
  have hcore : ∀ᵐ ω' ∂(μ.trim ((natFiltration X hX).le k)), ∃ a : ℝ,
      a ∈ Set.Icc (-(c i0)) 0 ∧ ∀ᵐ ω ∂(condExpKernel μ ((natFiltration X hX) k) ω'),
        doobIncrement X hX f μ (k + 1) ω ∈ Set.Icc a (a + c i0) := by
    filter_upwards [hconst_W', hconst_M0, hfact_fiber, hM0_int, hM1_int_fiber]
      with ω' hcW' hcM0 hfacω' hM0eq hM1int
    set φ : β i0 → ℝ := fun y => condMean X f μ S (Function.update (projVars X Sp ω') i0 y)
      with hφ_def
    have hosc : ∀ y y' : β i0, |φ y - φ y'| ≤ c i0 := by
      intro y y'
      simp only [hφ_def]
      have h := condMean_update_le (μ := μ) X hX f hf (fun x z => hbd i0 x z) S hi0S
        (Function.update (projVars X Sp ω') i0 y) y'
      rwa [Function.update_idem] at h
    have hbdd : BddBelow (Set.range φ) :=
      ⟨φ (Classical.arbitrary (β i0)) - c i0, by
        rintro z ⟨y, rfl⟩
        have h := abs_le.mp (hosc (Classical.arbitrary (β i0)) y); linarith [h.2]⟩
    have hsinf_le : ∀ y, sInf (Set.range φ) ≤ φ y := fun y => csInf_le hbdd ⟨y, rfl⟩
    have hle_sinf : ∀ y, φ y ≤ sInf (Set.range φ) + c i0 := by
      intro y
      have hlb : φ y - c i0 ≤ sInf (Set.range φ) :=
        le_csInf (Set.range_nonempty φ) (by
          rintro z ⟨y', rfl⟩
          have h := abs_le.mp (hosc y y'); linarith [h.2])
      linarith
    -- On the fiber, `Mₖ₊₁ = φ(Xₖ)`.
    have hM1φ : ∀ᵐ ω ∂(condExpKernel μ ((natFiltration X hX) k) ω'),
        doobMartingale X hX f μ (k + 1) ω = φ (X i0 ω) := by
      filter_upwards [hfacω', hcW'] with ω hfa hcw
      rw [hfa, hWW' ω, hcw]
    -- `Mₖ(ω')` is the fiber average of `Mₖ₊₁`, hence in `[inf φ, inf φ + cₖ]`.
    have hM0_mem : doobMartingale X hX f μ k ω' ∈
        Set.Icc (sInf (Set.range φ)) (sInf (Set.range φ) + c i0) := by
      rw [hM0eq]
      have hbound_fiber : ∀ᵐ ω ∂(condExpKernel μ ((natFiltration X hX) k) ω'),
          sInf (Set.range φ) ≤ doobMartingale X hX f μ (k + 1) ω ∧
          doobMartingale X hX f μ (k + 1) ω ≤ sInf (Set.range φ) + c i0 := by
        filter_upwards [hM1φ] with ω hM1; rw [hM1]; exact ⟨hsinf_le _, hle_sinf _⟩
      refine ⟨?_, ?_⟩
      · calc sInf (Set.range φ)
            = ∫ _, sInf (Set.range φ) ∂(condExpKernel μ ((natFiltration X hX) k) ω') := by simp
          _ ≤ _ := integral_mono_ae (integrable_const _) hM1int
              (hbound_fiber.mono (fun ω h => h.1))
      · calc ∫ ω, doobMartingale X hX f μ (k + 1) ω ∂(condExpKernel μ ((natFiltration X hX) k) ω')
            ≤ ∫ _, sInf (Set.range φ) + c i0 ∂(condExpKernel μ ((natFiltration X hX) k) ω') :=
              integral_mono_ae hM1int (integrable_const _) (hbound_fiber.mono (fun ω h => h.2))
          _ = sInf (Set.range φ) + c i0 := by simp
    refine ⟨sInf (Set.range φ) - doobMartingale X hX f μ k ω', ?_, ?_⟩
    · rw [Set.mem_Icc]; exact ⟨by linarith [hM0_mem.2], by linarith [hM0_mem.1]⟩
    · filter_upwards [hM1φ, hcM0] with ω hM1 hcm0
      have hΔval : doobIncrement X hX f μ (k + 1) ω
          = φ (X i0 ω) - doobMartingale X hX f μ k ω' := by
        simp only [doobIncrement, Pi.sub_apply]; rw [hM1, hcm0]
      rw [hΔval, Set.mem_Icc]
      exact ⟨by linarith [hsinf_le (X i0 ω)], by linarith [hle_sinf (X i0 ω)]⟩
  refine ⟨?_, ?_⟩
  · -- Global bound: transfer the fiber inclusion `[a,a+cₖ] ⊆ [−cₖ,cₖ]` back to `μ`.
    have hglobal_fiber : ∀ᵐ ω' ∂(μ.trim ((natFiltration X hX).le k)),
        ∀ᵐ ω ∂(condExpKernel μ ((natFiltration X hX) k) ω'),
          doobIncrement X hX f μ (k + 1) ω ∈ Set.Icc (-(c i0)) (c i0) := by
      filter_upwards [hcore] with ω' h
      obtain ⟨a, ha_mem, ha_bd⟩ := h
      rw [Set.mem_Icc] at ha_mem
      filter_upwards [ha_bd] with ω hω
      rw [Set.mem_Icc] at hω ⊢
      exact ⟨le_trans ha_mem.1 hω.1, le_trans hω.2 (by linarith [ha_mem.2])⟩
    have hΔmeas : Measurable (doobIncrement X hX f μ (k + 1)) := by
      have h1 : Measurable (doobMartingale X hX f μ (k + 1)) := by
        simp only [doobMartingale]
        exact (stronglyMeasurable_condExp.mono ((natFiltration X hX).le (k + 1))).measurable
      have h2 : Measurable (doobMartingale X hX f μ k) := by
        simp only [doobMartingale]
        exact (stronglyMeasurable_condExp.mono ((natFiltration X hX).le k)).measurable
      simp only [doobIncrement]; exact h1.sub h2
    have hres := Measure.ae_comp_of_ae_ae (hΔmeas measurableSet_Icc) hglobal_fiber
    rwa [condExpKernel_comp_trim ((natFiltration X hX).le k)] at hres
  · -- Fiber bound: drop the `a ∈ [−cₖ,0]` witness.
    filter_upwards [hcore] with ω' h
    obtain ⟨a, _, ha_bd⟩ := h
    exact ⟨a, ha_bd⟩

/-- Each Doob increment `Δₖ₊₁ = Mₖ₊₁ − Mₖ` satisfies `HasCondSubgaussianMGF` w.r.t. `Fₖ`
    with parameter `(‖cₖ‖₊/2)²`.

    **Proof:** The tower property `E[Mₖ₊₁|Fₖ] = Mₖ` gives zero conditional mean.
    The bounded-differences bound gives the fiber-wise range. Apply
    `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero` fiber-by-fiber. -/
lemma increment_hasCondSubgaussianMGF
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (hf : Measurable f)
    (hf_int : Integrable (f ∘ allVars X) μ)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    -- USER-INPUT: bounded differences; Lu-BDA §5.1.
    (hbd : ∀ k : Fin n, ∀ x : Π i : Fin n, β i, ∀ y : β k,
        |f x - f (Function.update x k y)| ≤ c k)
    -- USER-INPUT: independence of (X i); Lu-BDA §5.1.
    (hX_indep : iIndepFun X μ)
    (k : ℕ) (hk : k < n) :
    HasCondSubgaussianMGF ((natFiltration X hX) k) ((natFiltration X hX).le k)
      (doobIncrement X hX f μ (k + 1)) ((‖c ⟨k, hk⟩‖₊ / 2) ^ 2) μ := by
  -- hm_k is a proof term, not a MeasurableSpace instance; safe to use `have`.
  have hm_k : (natFiltration X hX) k ≤ mΩ := (natFiltration X hX).le k
  -- Δ : Ω → ℝ, not a typeclass — `let` is fine.
  let Δ := doobIncrement X hX f μ (k + 1)
  -- Integrability: Δ = Mₖ₊₁ − Mₖ, both integrable as conditional expectations.
  have h_int_k1 : Integrable (doobMartingale X hX f μ (k + 1)) μ := integrable_condExp
  have h_int_k : Integrable (doobMartingale X hX f μ k) μ := integrable_condExp
  have hΔ_int : Integrable Δ μ := h_int_k1.sub h_int_k
  have hΔ_aem : AEMeasurable Δ μ := hΔ_int.1.aemeasurable
  -- Tower: μ[Δ | Fₖ] = 0 a.e.
  -- condExp_sub gives μ[Mₖ₊₁ − Mₖ | Fₖ] = μ[Mₖ₊₁|Fₖ] − μ[Mₖ|Fₖ].
  have h_sub : μ[Δ | (natFiltration X hX) k] =ᵐ[μ]
      μ[doobMartingale X hX f μ (k + 1) | (natFiltration X hX) k] -
      μ[doobMartingale X hX f μ k | (natFiltration X hX) k] :=
    condExp_sub h_int_k1 h_int_k ((natFiltration X hX) k)
  -- Tower: μ[Mₖ₊₁ | Fₖ] = μ[μ[f∘X|Fₖ₊₁] | Fₖ] = μ[f∘X|Fₖ] = Mₖ.
  have htower :
      μ[doobMartingale X hX f μ (k + 1) | (natFiltration X hX) k] =ᵐ[μ]
      doobMartingale X hX f μ k :=
    Filtration.condExp_condExp (f ∘ allVars X) (natFiltration X hX) (Nat.le_succ k)
  -- Mₖ is Fₖ-measurable, so μ[Mₖ | Fₖ] = Mₖ (plain eq, lifted to ae).
  have hMk :
      μ[doobMartingale X hX f μ k | (natFiltration X hX) k] =ᵐ[μ]
      doobMartingale X hX f μ k :=
    ae_of_all μ (congr_fun
      (condExp_of_stronglyMeasurable hm_k stronglyMeasurable_condExp h_int_k))
  have h_condExp_zero : μ[Δ | (natFiltration X hX) k] =ᵐ[μ] (0 : Ω → ℝ) := by
    filter_upwards [h_sub, htower, hMk] with ω h1 h2 h3
    simp only [Pi.sub_apply, Pi.zero_apply] at *
    linarith
  -- Disintegration: condExp via kernel integral.
  have hμ_eq :
      condExpKernel μ ((natFiltration X hX) k) ∘ₘ μ.trim hm_k = μ :=
    condExpKernel_comp_trim hm_k
  have h_condExp_zero_trim :
      μ[Δ | (natFiltration X hX) k] =ᵐ[μ.trim hm_k] (0 : Ω → ℝ) :=
    stronglyMeasurable_condExp.ae_eq_trim_of_stronglyMeasurable hm_k
      stronglyMeasurable_zero h_condExp_zero
  have h_disint :
      μ[Δ | (natFiltration X hX) k] =ᵐ[μ.trim hm_k]
      fun ω' => ∫ y, Δ y ∂(condExpKernel μ ((natFiltration X hX) k) ω') :=
    condExp_ae_eq_trim_integral_condExpKernel hm_k hΔ_int
  -- Per-fiber zero mean.
  have h_fiber_zero : ∀ᵐ ω' ∂(μ.trim hm_k),
      ∫ y, Δ y ∂(condExpKernel μ ((natFiltration X hX) k) ω') = 0 := by
    filter_upwards [h_disint.symm.trans h_condExp_zero_trim] with ω' h
    simpa using h
  -- Per-fiber AEMeasurable.
  have h_fiber_aem : ∀ᵐ ω' ∂(μ.trim hm_k),
      AEMeasurable Δ (condExpKernel μ ((natFiltration X hX) k) ω') := by
    have h1 : Integrable Δ (condExpKernel μ ((natFiltration X hX) k) ∘ₘ μ.trim hm_k) := by
      rw [hμ_eq]; exact hΔ_int
    filter_upwards [Measure.ae_integrable_of_integrable_comp h1] with ω' hI
    exact hI.aestronglyMeasurable.aemeasurable
  -- Bounded differences → global bound + fiber-wise bound.
  obtain ⟨h_global, h_fiber_bound⟩ :=
    increment_bounded_of_bounded_differences X hX f hf hf_int c hc hbd hX_indep k hk
  -- Build HasCondSubgaussianMGF = Kernel.HasSubgaussianMGF.
  refine ⟨?_, ?_⟩
  · -- integrable_exp_mul: use global bound [−cₖ, cₖ].
    intro t
    rw [hμ_eq]
    exact integrable_exp_mul_of_mem_Icc hΔ_aem h_global
  · -- mgf_le: fiber-by-fiber, tight interval [a, a + cₖ].
    filter_upwards [h_fiber_bound, h_fiber_zero, h_fiber_aem] with ω' h_bd_ex h_mean h_aem
    obtain ⟨a, h_bd⟩ := h_bd_ex
    intro t
    -- Apply Hoeffding fiber-by-fiber; interval length exactly cₖ.
    have h_subg : HasSubgaussianMGF Δ ((‖c ⟨k, hk⟩‖₊ / 2) ^ 2)
        (condExpKernel μ ((natFiltration X hX) k) ω') := by
      have h' := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero h_aem h_bd h_mean
      rwa [show ‖(a + c ⟨k, hk⟩) - a‖₊ = ‖c ⟨k, hk⟩‖₊ from by congr 1; ring] at h'
    exact h_subg.mgf_le t

/-! ### §5 Main theorem: McDiarmid MGF bound -/

/-- **Doob-martingale MGF bound for McDiarmid** (Lu-BDA §5.1, Theorem 5.1 (McDiarmid
Inequality)).

Reference: Junwei Lu, *Big Data Analysis*, Springer Nature Switzerland, 2025
(ISBN 978-3-032-03160-0).

For `n` independent random variables `X = (X₀,...,Xₙ₋₁)` and a function `f` satisfying the
bounded-differences condition with constants `c : Fin n → ℝ`, the centered evaluation
`f(X) − E[f(X)]` is sub-Gaussian with parameter `∑ₖ (‖cₖ‖₊/2)²`:

  `HasSubgaussianMGF (f(X) − E[f(X)]) (∑ₖ (‖cₖ‖₊/2)²) μ`

MGF bound: `∀ λ, E[exp(λ(f(X) − E[f(X)]))] ≤ exp((∑ₖ cₖ²/4) · λ²/2) = exp(λ² ∑ₖ cₖ²/8)`.

The proof uses Mathlib's `HasSubgaussianMGF.sum_of_hasCondSubgaussianMGF` (Azuma tower
theorem), feeding `increment_hasCondSubgaussianMGF` for each step. -/
theorem mgf_sub_expectation_le
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (hf : Measurable f)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    -- USER-INPUT: bounded differences; Lu-BDA §5.1.
    (hbd : ∀ k : Fin n, ∀ x : Π i : Fin n, β i, ∀ y : β k,
        |f x - f (Function.update x k y)| ≤ c k)
    -- USER-INPUT: independence of (X i); Lu-BDA §5.1.
    (hX_indep : iIndepFun X μ)
    -- USER-INPUT: f(X) integrable; Lu-BDA §5.1 (implicit regularity).
    (hf_int : Integrable (f ∘ allVars X) μ) :
    HasSubgaussianMGF (fun ω => f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ)
      (∑ k : Fin n, (‖c k‖₊ / 2) ^ 2) μ := by
  -- Step 1: Apply Azuma tower theorem to doobIncrement / doobCY.
  -- Provide `cY := doobCY c` explicitly; Lean cannot infer it from a per-point constraint.
  have h_sum : HasSubgaussianMGF
      (fun ω => ∑ i ∈ Finset.range (n + 1), doobIncrement X hX f μ i ω)
      (∑ i ∈ Finset.range (n + 1), doobCY c i) μ := by
    apply HasSubgaussianMGF.sum_of_hasCondSubgaussianMGF (cY := doobCY c)
      (doobIncrement_stronglyAdapted X hX f μ) HasSubgaussianMGF.zero (n + 1)
    intro i hi
    rw [doobCY_succ c i (by omega)]
    exact increment_hasCondSubgaussianMGF X hX f hf hf_int c hc hbd hX_indep i (by omega)
  -- Step 2: Simplify the parameter sum.
  rw [sum_doobCY_eq] at h_sum
  -- Step 3: Identify ∑ doobIncrement = f(X) − E[f(X)] pointwise.
  have h_eq : (fun ω => ∑ i ∈ Finset.range (n + 1), doobIncrement X hX f μ i ω) =
      fun ω => f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ := by
    funext ω
    -- Telescope: ∑ Δᵢ = M_n − M_0.
    rw [sum_doobIncrement_telescope X hX f μ n ω]
    -- M_n = f ∘ allVars X (a.e., here pointwise via condExp_of_stronglyMeasurable).
    have hn := congr_fun (doobMartingale_n_eq_f X hX f hf hf_int) ω
    -- M_0 = fun _ => E[f(X)].
    have h0 := congr_fun (doobMartingale_zero_eq_mean (μ := μ) X hX f) ω
    simp only [Function.comp] at hn
    simp only [h0, hn]
  rwa [h_eq] at h_sum

end DoobDecomposition

end StatLean.ConcentrationInequalities

end

section
/- Source module StatLean.ConcentrationInequalities.McDiarmid.McDiarmid -/

/-!
# McDiarmid's bounded-differences inequality

Let $X = (X_0, \dots, X_{n-1})$ be $n$ independent random variables and let
$f$ be a real-valued function satisfying the **bounded-differences condition**
with constants $c_0, \dots, c_{n-1} \ge 0$: changing the $k$-th coordinate of the
argument changes the value of $f$ by at most $c_k$, i.e.
$$\bigl|f(x) - f(x_{-k}, y)\bigr| \le c_k \quad\text{for all } x \text{ and all } y,$$
where $(x_{-k}, y)$ denotes $x$ with its $k$-th coordinate replaced by $y$. Then the
centered evaluation $f(X) - \mathbb{E}[f(X)]$ has the Gaussian-style upper tail, for
every $t \ge 0$,
$$\mathbb{P}\bigl(f(X) - \mathbb{E}[f(X)] > t\bigr) \le \exp\!\left(\frac{-2 t^2}{\sum_{k}
c_k^2}\right),$$ and the corresponding two-sided form
$$\mathbb{P}\bigl(\bigl|f(X) - \mathbb{E}[f(X)]\bigr| > t\bigr)
\le 2\,\exp\!\left(\frac{-2 t^2}{\sum_{k} c_k^2}\right).$$

Two alignments with the Lean statement. First, the book states the bound for $t > 0$; the
Lean statement uses the weaker hypothesis $t \ge 0$, which is strictly stronger (the $t = 0$
case is trivial). Second, the bounded-differences constants are taken nonnegative; this is a
harmless normalization, since a difference bound is vacuous for negative $c_k$.

**Reference.** Junwei Lu, *Big Data Analysis*, Springer Nature Switzerland, 2025
(ISBN 978-3-032-03160-0), Chapter 5 (Sub-exponential Random Variables), §5.1,
Theorem 5.1 (McDiarmid Inequality).

**Proof formalization notes.** The proof is a pure Chernoff bound on the sub-Gaussian MGF
already established in `StatLean/ConcentrationInequalities/McDiarmid/DoobDecomposition.lean`:
`mgf_sub_expectation_le` gives `HasSubgaussianMGF (f(X) − E[f(X)]) σ² μ` with proxy
`σ² = ∑ₖ (‖cₖ‖₊/2)² = (∑ₖ cₖ²)/4`. Mathlib's
`ProbabilityTheory.HasSubgaussianMGF.measure_ge_le` then yields the right-tail bound
`μ.real {t ≤ ·} ≤ exp(−t²/(2σ²))`, and `−t²/(2σ²) = −t²/(2·(∑cₖ²)/4) = −2t²/(∑cₖ²)`.
The `μ.real → ENNReal` bridge mirrors
`StatLean/ConcentrationInequalities/SubGaussian/TailBounds.lean`. For the two-sided form, `t < |Y|`
splits as `t < Y ∨ t < −Y`; the left tail is the right tail of `−Y` via `HasSubgaussianMGF.neg`, and
the two are combined by `measure_union_le`.

The strict inequality `<` on the event is faithful to the book; the brick gives `≤`, and
the slack is absorbed via the inclusion `{t < y} ⊆ {t ≤ y}`.

**Bibliographic comments.** The independent bounded-differences inequality is due to
C. McDiarmid, "On the method of bounded differences", in *Surveys in Combinatorics, 1989*
(J. Siemons, ed.), London Mathematical Society Lecture Note Series 141, Cambridge University
Press, 1989, pp. 148–188 (the inequality is stated there as Lemma (1.2)). The underlying
technique — controlling the Doob martingale of $f(X)$ via a martingale exponential bound —
goes back to W. Hoeffding, "Probability inequalities for sums of bounded random variables",
*Journal of the American Statistical Association* **58** (1963), 13–30, and to K. Azuma,
"Weighted sums of certain dependent random variables", *Tôhoku Mathematical Journal* **19**
(1967), 357–367; for this reason the result is often called the Azuma–Hoeffding bounded-
differences inequality.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace StatLean.ConcentrationInequalities

section McDiarmid

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {β : Fin n → Type*} [(i : Fin n) → MeasurableSpace (β i)]
  -- LEAN-ONLY: standard-Borel coordinate spaces; threaded to `mgf_sub_expectation_le`.
  [∀ i, StandardBorelSpace (β i)] [∀ i, Nonempty (β i)]

/-- The Doob sub-Gaussian proxy `∑ₖ (‖cₖ‖₊/2)²` (an `ℝ≥0`) coerces to `(∑ₖ cₖ²)/4` as a real,
using `‖cₖ‖ = |cₖ| = cₖ` for the nonnegative constants `cₖ`. -/
private lemma coe_doob_proxy (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ((∑ k : Fin n, (‖c k‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (∑ k : Fin n, c k ^ 2) / 4 := by
  rw [NNReal.coe_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  push_cast
  rw [Real.norm_eq_abs, abs_of_nonneg (hc k)]
  ring

/-- The McDiarmid right-tail exponent rewrite: with proxy `σ² = ∑ₖ (‖cₖ‖₊/2)²`,
`−t²/(2σ²) = −2t²/(∑ₖ cₖ²)`. Holds unconditionally — both sides degenerate to `0`
when `∑ₖ cₖ² = 0` (Lean's `x/0 = 0`). -/
private lemma doob_exp_eq (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (t : ℝ) :
    Real.exp (-t ^ 2 / (2 * ((∑ k : Fin n, (‖c k‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)))
      = Real.exp (-2 * t ^ 2 / (∑ k : Fin n, c k ^ 2)) := by
  congr 1
  rw [coe_doob_proxy c hc]
  ring

/-- **McDiarmid's bounded-differences inequality** (Lu-BDA Ch5 §5.1, Theorem 5.1
(McDiarmid Inequality)), one-sided upper tail.

For `n` independent random variables `X = (X₀,…,Xₙ₋₁)` and `f` satisfying the
bounded-differences condition with constants `c : Fin n → ℝ`, the centered evaluation has
the upper tail bound, for `0 ≤ t`,

  `μ {ω | t < f(X ω) − ∫ f(X) dμ} ≤ exp(−2 t² / (∑ₖ cₖ²))`.

Proof: Chernoff on the sub-Gaussian MGF `mgf_sub_expectation_le` (proxy `(∑cₖ²)/4`) via
`HasSubgaussianMGF.measure_ge_le`, then `−t²/(2σ²) = −2t²/(∑cₖ²)`. -/
theorem McDiarmid
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (hf : Measurable f)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    -- USER-INPUT: bounded differences Dᵢf ≤ cᵢ; Lu-BDA §5.1.
    (hbd : ∀ k : Fin n, ∀ x : Π i : Fin n, β i, ∀ y : β k,
        |f x - f (Function.update x k y)| ≤ c k)
    -- USER-INPUT: independence of (X i); Lu-BDA §5.1.
    (hX_indep : iIndepFun X μ)
    -- USER-INPUT: f(X) integrable; Lu-BDA §5.1 (implicit regularity).
    (hf_int : Integrable (f ∘ allVars X) μ)
    -- USER-INPUT: 0 ≤ t (book: t > 0); Lu-BDA §5.1.
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | t < f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ}
      ≤ ENNReal.ofReal (Real.exp (-2 * t ^ 2 / (∑ k : Fin n, c k ^ 2))) := by
  have hsg : HasSubgaussianMGF (fun ω => f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ)
      (∑ k : Fin n, (‖c k‖₊ / 2) ^ 2) μ :=
    mgf_sub_expectation_le X hX f hf c hc hbd hX_indep hf_int
  -- Mathlib Chernoff brick, then rewrite the exponent to the book form.
  have hbrick := hsg.measure_ge_le ht
  rw [doob_exp_eq c hc t] at hbrick
  -- {t < ·} ⊆ {t ≤ ·}; bridge μ.real → ENNReal exactly as in TailBounds.
  have hsub : {ω | t < f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ}
      ⊆ {ω | t ≤ f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ} := by
    intro ω hω
    have hω' : t < f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ := hω
    exact hω'.le
  calc μ {ω | t < f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ}
      ≤ μ {ω | t ≤ f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ} := measure_mono hsub
    _ ≤ ENNReal.ofReal (Real.exp (-2 * t ^ 2 / (∑ k : Fin n, c k ^ 2))) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal hbrick

/-- **McDiarmid's bounded-differences inequality** (Lu-BDA Ch5 §5.1, Theorem 5.1
(McDiarmid Inequality)), two-sided form.

For `0 ≤ t`,

  `μ {ω | t < |f(X ω) − ∫ f(X) dμ|} ≤ 2 · exp(−2 t² / (∑ₖ cₖ²))`.

Proof: `t < |Y|` splits as `t < Y ∨ t < −Y` (`lt_abs`); apply the one-sided Chernoff bound
to `Y := f(X) − E[f(X)]` (right tail) and to `−Y` via `HasSubgaussianMGF.neg` (left tail),
then combine with `measure_union_le`. -/
theorem McDiarmid_abs
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ∀ i : Fin n, Ω → β i) (hX : ∀ i : Fin n, Measurable (X i))
    (f : (Π i : Fin n, β i) → ℝ) (hf : Measurable f)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    -- USER-INPUT: bounded differences Dᵢf ≤ cᵢ; Lu-BDA §5.1.
    (hbd : ∀ k : Fin n, ∀ x : Π i : Fin n, β i, ∀ y : β k,
        |f x - f (Function.update x k y)| ≤ c k)
    -- USER-INPUT: independence of (X i); Lu-BDA §5.1.
    (hX_indep : iIndepFun X μ)
    -- USER-INPUT: f(X) integrable; Lu-BDA §5.1 (implicit regularity).
    (hf_int : Integrable (f ∘ allVars X) μ)
    -- USER-INPUT: 0 ≤ t (book: t > 0); Lu-BDA §5.1.
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | t < |f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ|}
      ≤ ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2 / (∑ k : Fin n, c k ^ 2))) := by
  have hsg : HasSubgaussianMGF (fun ω => f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ)
      (∑ k : Fin n, (‖c k‖₊ / 2) ^ 2) μ :=
    mgf_sub_expectation_le X hX f hf c hc hbd hX_indep hf_int
  -- Right tail.
  have hbrickR := hsg.measure_ge_le ht
  rw [doob_exp_eq c hc t] at hbrickR
  -- Left tail via negation.
  have hbrickL := hsg.neg.measure_ge_le ht
  rw [doob_exp_eq c hc t] at hbrickL
  simp only [Pi.neg_apply] at hbrickL
  -- Bridge each tail μ.real → ENNReal.
  have hR : μ {ω | t ≤ f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ}
      ≤ ENNReal.ofReal (Real.exp (-2 * t ^ 2 / (∑ k : Fin n, c k ^ 2))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hbrickR
  have hL : μ {ω | t ≤ -(f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ)}
      ≤ ENNReal.ofReal (Real.exp (-2 * t ^ 2 / (∑ k : Fin n, c k ^ 2))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hbrickL
  have hexp_nn : 0 ≤ Real.exp (-2 * t ^ 2 / (∑ k : Fin n, c k ^ 2)) := (Real.exp_pos _).le
  have hsub : {ω | t < |f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ|}
      ⊆ {ω | t ≤ f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ}
        ∪ {ω | t ≤ -(f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ)} := by
    intro ω hω
    have hω' : t < |f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ| := hω
    rcases lt_abs.mp hω' with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  calc μ {ω | t < |f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ|}
      ≤ μ ({ω | t ≤ f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ}
            ∪ {ω | t ≤ -(f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ)}) := measure_mono hsub
    _ ≤ μ {ω | t ≤ f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ}
          + μ {ω | t ≤ -(f (allVars X ω) - ∫ ω', f (allVars X ω') ∂μ)} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-2 * t ^ 2 / (∑ k : Fin n, c k ^ 2)))
          + ENNReal.ofReal (Real.exp (-2 * t ^ 2 / (∑ k : Fin n, c k ^ 2))) := add_le_add hR hL
    _ = ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2 / (∑ k : Fin n, c k ^ 2))) := by
        rw [← ENNReal.ofReal_add hexp_nn hexp_nn]
        ring_nf

end McDiarmid

end StatLean.ConcentrationInequalities

end


/-
Original upstream license
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship made available under
      the License, as indicated by a copyright notice that is included in
      or attached to the work (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean, as submitted to the Licensor for inclusion
      in the Work by the copyright owner or by an individual or Legal Entity
      authorized to submit on behalf of the copyright owner. For the purposes
      of this definition, "submitted" means any form of electronic, verbal,
      or written communication sent to the Licensor or its representatives,
      including but not limited to communication on electronic mailing lists,
      source code control systems, and issue tracking systems that are managed
      by, or on behalf of, the Licensor for the purpose of discussing and
      improving the Work, but excluding communication that is conspicuously
      marked or otherwise designated in writing by the copyright owner as
      "Not a Contribution."

      "Contributor" shall mean Licensor and any Legal Entity on behalf of
      whom a Contribution has been received by the Licensor and subsequently
      incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a cross-claim
      or counterclaim in a lawsuit) alleging that the Work or any
      Contribution embodied within the Work constitutes direct or contributory
      patent infringement, then any patent licenses granted to You under
      this License for that Work shall terminate as of the date such
      litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or Derivative Works
          a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, You must include a readable copy of the attribution
          notices contained within such NOTICE file, in at least one of the
          following places: within a NOTICE text file distributed as part of
          the Derivative Works; within the Source form or documentation, if
          provided along with the Derivative Works; or, within a display
          generated by the Derivative Works, if and wherever such third-party
          notices normally appear. The contents of the NOTICE file are for
          informational purposes only and do not modify the License. You may
          add Your own attribution notices within Derivative Works that You
          distribute, alongside or as an addendum to the NOTICE text from the
          Work, provided that such additional attribution notices cannot be
          construed as modifying the License.

      You may add Your own license statement for Your modifications and
      may provide additional grant of rights to use, copy, modify, merge,
      publish, distribute, sublicense, and/or sell copies of the Work,
      as permitted under this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or reproducing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or exemplary damages of any character arising as a result
      of this License or out of the use or inability to use the Work
      (including but not limited to damages for loss of goodwill, work
      stoppage, computer failure or malfunction, or all other commercial
      damages or losses), even if such Contributor has been advised of the
      possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer, and
      charge a fee for, acceptance of support, warranty, indemnity, or
      other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may offer only
      conditions consistent with this License. You may add additional
      exclusion of warranty clauses, if such exclusions conflict with this
      License, or if required to do so for any reason. You should read all
      applicable laws and regulations before distributing your Work.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format in question. You may also add
      additional terms or conditions for use.

   Copyright 2024 Junwei Lu

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

section
open AgnGaussTomo MvPolynomial
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped NNReal ENNReal BigOperators

/-!
The polynomial embedding sends a Bargmann monomial coefficient to its Fock coefficient
by multiplying by the square root of the multi-index factorial. In these coordinates,
multiplication by the linear-plus-quadratic exponent is exactly the creation operator
`Kop`. The finite-photon estimate controls every polarized power of that exponent.
-/
namespace BargmannDerivatives
noncomputable section
private abbrev Occ (n : ℕ) := Occupation (Fin n)
private abbrev Pol (n : ℕ) := MvPolynomial (Fin n) ℂ
private abbrev Fock (n : ℕ) := Hilbert (Occ n)

private def fac {n : ℕ} (u : Occ n) : ℝ := ∏ i, ((u i).factorial : ℝ)

private def coef {n : ℕ} (p : Pol n) (u : Occ n) : ℂ :=
  (Real.sqrt (fac u) : ℂ) * coeff (Finsupp.equivFunOnFinite.symm u) p

private lemma coef_mem {n : ℕ} (p : Pol n) : Memℓp (coef p) 2 := by
  classical
  apply Memℓp.of_exponent_ge (q := 0) _ (by norm_num)
  apply memℓp_zero
  apply (p.support.finite_toSet.image (fun a : Fin n →₀ ℕ => (⇑a : Occ n))).subset
  intro u hu
  refine ⟨Finsupp.equivFunOnFinite.symm u, ?_, rfl⟩
  apply MvPolynomial.mem_support_iff.mpr
  intro hc
  exact hu (by simp [coef,hc])

private def embed {n : ℕ} : Pol n →ₗ[ℝ] Fock n where
  toFun p := ⟨coef p, coef_mem p⟩
  map_add' p q := by ext u; change coef (p+q) u = coef p u + coef q u; simp [coef,mul_add]
  map_smul' r p := by
    ext u
    change coef (r • p) u = r • coef p u
    simp [coef,Complex.real_smul, mul_left_comm]

private lemma embed_apply {n : ℕ} (p : Pol n) (u : Occ n) : embed p u = coef p u := rfl

private lemma fac_lower {n : ℕ} (u : Occ n) (i : Fin n) (hu : 1 ≤ u i) :
    fac u = (u i : ℝ) * fac (Function.update u i (u i-1)) := by
  classical
  have h (j : Fin n) : ((Function.update u i (u i-1) j).factorial : ℝ) =
      Function.update (fun j => ((u j).factorial : ℝ)) i ((u i-1).factorial : ℝ) j := by
    by_cases hj : j=i <;> simp [hj]
  unfold fac
  simp_rw [h]
  rw [Finset.prod_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have e : (u i).factorial = u i * (u i-1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hu]
    rw [Nat.factorial_succ, Nat.sub_add_cancel hu]
  push_cast [e]
  ring

private lemma embed_X {n : ℕ} (p : Pol n) (i : Fin n) (u : Occ n) :
    embed (X i * p) u = create i (embed p) u := by
  classical
  let a := Finsupp.equivFunOnFinite.symm u
  have he : i ∈ a.support ↔ 1 ≤ u i := by
    simp only [Finsupp.mem_support_iff]
    change u i ≠ 0 ↔ _
    omega
  change (Real.sqrt (fac u) : ℂ) * coeff a (X i*p) = _
  rw [coeff_X_mul']
  by_cases hu : 1 ≤ u i
  · rw [if_pos (he.mpr hu), create, if_pos hu]
    have hidx : a - Finsupp.single i 1 =
        Finsupp.equivFunOnFinite.symm (Function.update u i (u i-1)) := by
      ext j
      by_cases e : j=i <;> simp [a,e,Function.update_of_ne]
    rw [hidx, embed_apply, coef, fac_lower u i hu, Real.sqrt_mul (Nat.cast_nonneg _)]
    push_cast
    ring
  · simp [hu, create, he.not.mpr hu]

private def poly {n : ℕ} (θ : Pspace n) : Pol n :=
  ∑ i, C (θ.b i) * X i + C (1/2 : ℂ) * ∑ i, ∑ j, C (θ.A i j) * X i * X j

private lemma b_add {n : ℕ} (x y : Pspace n) (i : Fin n) :
    (x+y).b i = x.b i + y.b i := by simp [Pspace.b]; ring

private lemma A_add {n : ℕ} (x y : Pspace n) (i j : Fin n) :
    (x+y).A i j = x.A i j + y.A i j := by simp [Pspace.A]; ring

private lemma b_smul {n : ℕ} (r : ℝ) (x : Pspace n) (i : Fin n) :
    (r • x).b i = (r : ℂ) * x.b i := by simp [Pspace.b]; ring

private lemma A_smul {n : ℕ} (r : ℝ) (x : Pspace n) (i j : Fin n) :
    (r • x).A i j = (r : ℂ) * x.A i j := by simp [Pspace.A]; ring

private def polyMap (n : ℕ) : Pspace n →ₗ[ℝ] Pol n where
  toFun := poly
  map_add' x y := by
    simp only [poly, b_add,A_add,map_add,add_mul, Finset.sum_add_distrib,mul_add]
    ring
  map_smul' r x := by
    change poly (r • x) = (r:ℝ) • poly x
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℝ ℂ (Pol n)]
    change poly (r • x) = C (r : ℂ) * poly x
    simp only [poly, b_smul, A_smul, map_mul, mul_assoc, ← Finset.mul_sum]
    ring

private lemma embed_Cmul {n : ℕ} (a : ℂ) (p : Pol n) (u : Occ n) :
    embed (C a * p) u = a * embed p u := by
  simp only [embed_apply, coef, coeff_C_mul]
  ring

private lemma embed_poly_mul {n : ℕ} (θ : Pspace n) (p : Pol n) :
    ⇑(embed (poly θ * p)) = Kop θ (embed p) := by
  funext u
  simp only [poly,add_mul, Finset.sum_mul, mul_assoc, map_add, map_sum, lp.coeFn_add,
    Pi.add_apply, lp.coeFn_sum, Finset.sum_apply, embed_Cmul, embed_X, Kop]
  have he (j : Fin n) : ⇑(embed (X j * p)) = create j (embed p) := funext (embed_X p j)
  simp_rw [he]

private def words (n k : ℕ) : MultilinearMap ℝ (fun _ : Fin k => Pspace n) (Fock n) :=
  embed.compMultilinearMap ((MultilinearMap.mkPiAlgebra ℝ (Fin k) (Pol n)).compLinearMap
    (fun _ => polyMap n))

@[simp] private lemma words_val {n k : ℕ} (h : Fin k → Pspace n) :
    words n k h = embed (∏ i, poly (h i)) := rfl

private lemma words_cons {n k : ℕ} (h : Fin (k+1) → Pspace n) :
    ⇑(words n (k+1) h) = Kop (h 0) (words n k (Fin.tail h)) := by
  rw [words_val, Fin.prod_univ_succ, embed_poly_mul, words_val]
  rfl

private lemma fock_norm_sq {n : ℕ} (f : Fock n) : ‖f‖ ^ 2 = ∑' u, ‖f u‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) f

private lemma fock_norm {n : ℕ} (f : Fock n) : ‖f‖ = Real.sqrt (∑' u, ‖f u‖ ^ 2) := by
  rw [← fock_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma embed_one {n : ℕ} (u : Occ n) :
    embed (1 : Pol n) u = if u = 0 then 1 else 0 := by
  classical
  have h : (Finsupp.equivFunOnFinite.symm u = 0) ↔ u = 0 := by
    constructor
    · intro he
      funext i
      exact DFunLike.congr_fun he i
    · rintro rfl
      ext i
      rfl
  by_cases he : u=0
  · subst u
    simp [embed_apply, coef, fac, h.mpr rfl]
  · simp [embed_apply, coef, coeff_one, he, Ne.symm (h.not.mpr he)]

private lemma create_ne {n : ℕ} (f : Occ n → ℂ) (i : Fin n) (u : Occ n) (h : create i f u ≠ 0) :
    ∃ v : Occ n, f v ≠ 0 ∧ (∑ j, u j) = (∑ j, v j) + 1 := by
  by_cases hi : 1 ≤ u i
  · refine ⟨Function.update u i (u i-1), ?_, ?_⟩
    · intro he
      exact h (by simp [create, hi, he])
    · rw [Finset.sum_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase]
      have e := Finset.sum_erase_add Finset.univ u (Finset.mem_univ i)
      omega
  · exact (h (by simp [create, hi])).elim

/-- A term of degree k in the parameters contains k to 2k photons. -/
private lemma word_band {n : ℕ} (k : ℕ) (h : Fin k → Pspace n) (u : Occ n)
    (hu : words n k h u ≠ 0) : k ≤ ∑ j, u j ∧ ∑ j, u j ≤ 2*k := by
  classical
  induction k generalizing u with
  | zero =>
    have e : u=0 := by
      by_contra ne
      exact hu (by simp [words_val, embed_one, ne])
    simp [e]
  | succ k ih =>
    let f := words n k (Fin.tail h)
    have hrow : Kop (h 0) f u ≠ 0 := by
      rw [← words_cons] 
      exact hu
    by_cases hl : ∀ i, create i f u = 0
    · by_cases hq : ∀ i j, create i (create j f) u = 0
      · exact (hrow (by simp [Kop, hl, hq])).elim
      · push Not at hq
        obtain ⟨i,j,hij⟩ := hq
        obtain ⟨v,hv,ev⟩ := create_ne _ i u hij
        obtain ⟨w,hw,ew⟩ := create_ne _ j v hv
        have := ih (Fin.tail h) w hw
        omega
    · push Not at hl
      obtain ⟨i,hi⟩ := hl
      obtain ⟨v,hv,ev⟩ := create_ne _ i u hi
      have := ih (Fin.tail h) v hv
      omega

private lemma word_low {n k : ℕ} (h : Fin k → Pspace n) : LowPhoton (2*k) (words n k h) := by
  intro u hu
  by_contra hne
  exact (not_lt_of_ge (word_band k h u hne).2) hu

private lemma word_bound {n : ℕ} (k : ℕ) (h : Fin k → Pspace n) :
    ‖words n k h‖ ≤ 4^k * k.factorial * ∏ i, ‖h i‖ := by
  classical
  induction k with
  | zero =>
    rw [fock_norm]
    simp [words_val, embed_one, apply_ite]
  | succ k ih =>
    have hstep := AgnGaussTomo.lemma_3_10 n (h 0) (2*k) (words n k (Fin.tail h))
      (word_low (Fin.tail h))
    rw [← words_cons, ← fock_norm, ← fock_norm] at hstep
    calc
      _ ≤ _ := hstep
      _ ≤ 2*((2*k:ℕ)+2 : ℝ)*‖h 0‖*(4^k * k.factorial * ∏ i, ‖Fin.tail h i‖) := by
        gcongr
        exact ih _
      _ = _ := by rw [Nat.factorial_succ, Fin.prod_univ_succ, pow_succ]; push_cast; dsimp [Fin.tail]; ring

/-- Multilinear Taylor coefficients of the unnormalized Fock vector. -/
noncomputable def rawSeries (n : ℕ) : FormalMultilinearSeries ℝ (Pspace n) (Fock n) :=
  fun k => ((k.factorial : ℝ)⁻¹) •
    (words n k).mkContinuous (4^k * k.factorial) (word_bound k)

theorem rawSeries_bound (n k : ℕ) : ‖rawSeries n k‖ ≤ 4^k := by
  rw [rawSeries, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (k.factorial : ℝ)⁻¹ * (4^k * k.factorial) := by
      gcongr
      apply MultilinearMap.mkContinuous_norm_le
      positivity
    _ = _ := by field_simp

private lemma raw_radius (n : ℕ) : (↑(1/4 : ℝ≥0) : ℝ≥0∞) ≤ (rawSeries n).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ 1
  intro k
  calc
    _ ≤ (4:ℝ)^k * ((1/4 : ℝ≥0):ℝ)^k := by gcongr; exact rawSeries_bound n k
    _ = _ := by rw [← mul_pow]; norm_num

private lemma inside {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) :
    x ∈ Metric.eball (0 : Pspace n) (rawSeries n).radius := by
  apply lt_of_lt_of_le _ (raw_radius n)
  rw [edist_dist, dist_zero_right]
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)]
  exact_mod_cast hx

private def raw {n : ℕ} (x : Pspace n) : Fock n := (rawSeries n).sum x

private lemma raw_coords {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) (u : Occ n) :
    raw x u = Phi x u := by
  classical
  have h := (rawSeries n).hasSum (inside x hx)
  have e := (lp.evalCLM ℝ (fun _ : Occ n => ℂ) 2 u).hasSum h
  change HasSum (fun k => rawSeries n k (fun _ => x) u) (raw x u) at e
  rw [← e.tsum_eq, tsum_eq_sum (s := Finset.range (∑ i, u i + 1))]
  · unfold Phi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change ((k.factorial : ℝ)⁻¹) • (embed (∏ _ : Fin k, poly x) u) = _
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, embed_apply, coef,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, fac, poly]
    ring
  · intro k hk
    have hlt : (∑ i, u i) < k := by simpa [Finset.mem_range] using hk
    have hw : words n k (fun _ => x) u = 0 := by
      by_contra hne
      exact (not_lt_of_ge (word_band k _ u hne).1) hlt
    change (k.factorial : ℝ)⁻¹ • (words n k (fun _ => x) u) = 0
    rw [hw, smul_zero]

private lemma raw_ne {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) : raw x ≠ 0 := by
  intro he
  have h := raw_coords x hx 0
  rw [he] at h
  have h0 : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by ext; rfl
  simp [Phi, h0] at h

private lemma raw_analytic {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) :
    AnalyticAt ℝ raw x :=
  ((rawSeries n).hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) (raw_radius n))).analyticAt_of_mem
    (inside x hx)

private lemma psi_normalized {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) :
    psi x = ‖raw x‖⁻¹ • raw x := by
  classical
  let v := raw x
  have hsq : (∑' u, ‖Phi x u‖^2) = ‖v‖^2 := by simp_rw [← raw_coords x hx]; exact (fock_norm_sq _).symm
  have hscale : (∑' u, ‖Phi x u‖ ^ 2) ^ (-(1/2 : ℝ)) = ‖v‖⁻¹ := by
    rw [hsq,Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  have eqc : (fun u => ((‖v‖⁻¹ : ℝ) : ℂ) * Phi x u) = ⇑(‖v‖⁻¹ • v) := by
    funext u
    rw [← raw_coords x hx]
    rfl
  let w : Occ n → ℂ := fun u => (((∑' z, ‖Phi x z‖^2)^(-(1/2 : ℝ)) : ℝ) : ℂ) * Phi x u
  have hw : w = ⇑(‖v‖⁻¹ • v) := by simpa only [w, hscale] using eqc
  have hm : Memℓp w 2 := hw ▸ lp.memℓp _
  change (if h : Memℓp w 2 then ⟨w, h⟩ else 0 : Fock n) = _
  rw [dif_pos hm]
  exact Subtype.ext hw

/-- The normalized vectors have unit Fock norm near the vacuum. -/
theorem psi_norm_near {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1 / 4) : ‖psi x‖ = 1 := by
  rw [psi_normalized x hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (raw_ne x hx))]

private lemma at_zero (n : ℕ) : HasFPowerSeriesAt raw (rawSeries n) 0 :=
  ((rawSeries n).hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) (raw_radius n))).hasFPowerSeriesAt

private lemma raw_zero (n : ℕ) : raw (0 : Pspace n) = lp.single 2 0 1 := by
  rw [← (at_zero n).coeff_zero (fun _ => 0)]
  ext u
  change ((((0:ℕ).factorial : ℝ)⁻¹) • words n 0 (fun _ => 0)) u = _
  rw [show (↑(0:ℕ).factorial : ℝ) = 1 by norm_num, inv_one, one_smul, words_val]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, embed_one]
  by_cases hu : u = 0 <;> simp [hu, lp.single_apply]

theorem psi_zero (n : ℕ) : psi (0 : Pspace n) = lp.single 2 0 1 := by
  rw [psi_normalized _ (by norm_num), raw_zero]
  simp

private lemma raw_norm_lower {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) : 1 ≤ ‖raw x‖ := by
  have h0 : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by ext; rfl
  have hc := lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) (raw x) 0
  simpa [raw_coords x hx, Phi, h0] using hc

private lemma fderiv_psi_zero (n : ℕ) :
    fderiv ℝ (psi (n := n)) 0 = fderiv ℝ (raw (n := n)) 0 := by
  let c (x : Pspace n) := ‖raw x‖⁻¹
  have hnorm : ‖raw (0 : Pspace n)‖ = 1 := by rw [raw_zero]; simp
  have hr := (at_zero n).differentiableAt
  have hc : DifferentiableAt ℝ c 0 := (hr.norm ℂ (raw_ne _ (by norm_num))).inv (by simp [hnorm])
  have he : psi (n:=n) =ᶠ[nhds 0] (fun y => c y • raw y) := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
      (by norm_num : ‖(0 : Pspace n)‖ < (1:ℝ)/4)] with y hy
    exact psi_normalized y hy
  have hm : IsLocalMax c 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
      (by norm_num : ‖(0 : Pspace n)‖ < (1:ℝ)/4)] with y hy
    change ‖raw y‖⁻¹ ≤ ‖raw (0 : Pspace n)‖⁻¹
    rw [hnorm, inv_one]
    exact inv_le_one_of_one_le₀ (raw_norm_lower y hy)
  rw [he.fderiv_eq]
  change fderiv ℝ (c • (raw : Pspace n → Fock n)) 0 = _
  rw [fderiv_smul hc hr, hm.fderiv_eq_zero]
  simp [c, hnorm]

/-- The vacuum tangent is created by the linear-plus-quadratic creation operator. -/
theorem fderiv_psi_zero_apply {n : ℕ} (h : Pspace n) (u : Occ n) :
    fderiv ℝ (psi (n:=n)) 0 h u = Kop h (lp.single 2 (0 : Occ n) 1 : Fock n) u := by
  rw [fderiv_psi_zero, (at_zero n).fderiv_eq]
  change ((((1:ℕ).factorial : ℝ)⁻¹) • words n 1 (fun _ => h)) u = _
  rw [show (↑(1:ℕ).factorial : ℝ) = 1 by norm_num, inv_one, one_smul, words_val]
  rw [Fin.prod_univ_one]
  have he : embed (1 : Pol n) = (lp.single 2 0 1 : Fock n) := by
    ext i
    rw [embed_one]
    by_cases hi : i = 0 <;> simp [hi, lp.single_apply]
  rw [← he, ← embed_poly_mul]
  simp

end
end BargmannDerivatives

open AgnGaussTomo
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State NuclearExpansion traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal ComplexOrder BigOperators
namespace NearVacuumGeometry
noncomputable section
/-- The bounded operator of a nuclear expansion. -/
private def nuclearOp {I : Type} {X : Matrix I I ℂ} (e : NuclearExpansion X) :
    Hilbert I →L[ℂ] Hilbert I :=
  ∑' k, InnerProductSpace.rankOne ℂ (e.left k) (e.right k)

private lemma nuclear_summable {I : Type} {X : Matrix I I ℂ} (e : NuclearExpansion X) :
    Summable (fun k => ‖InnerProductSpace.rankOne ℂ (e.left k) (e.right k)‖) := by
  simpa using e.summable

private lemma basis_coeff {I : Type} [DecidableEq I] {X : Matrix I I ℂ}
    (e : NuclearExpansion X) (i j : I) :
    nuclearOp e (lp.single 2 j (1 : ℂ)) i = X i j := by
  let T := (lp.evalCLM ℂ (fun _ : I => ℂ) 2 i).comp
    (ContinuousLinearMap.apply ℂ (Hilbert I) (lp.single 2 j (1 : ℂ) : Hilbert I))
  have h := T.map_tsum (nuclear_summable e).of_norm
  change nuclearOp e (lp.single 2 j (1:ℂ)) i =
    ∑' k, (InnerProductSpace.rankOne ℂ (e.left k) (e.right k) (lp.single 2 j (1:ℂ))) i at h
  rw [h, e.coefficients]
  apply tsum_congr
  intro k
  simp [lp.inner_single_right, RCLike.inner_apply, mul_comm]

private lemma rows_of_basis {I : Type} [DecidableEq I] {X : Matrix I I ℂ}
    (F : Hilbert I →L[ℂ] Hilbert I) (mat : ∀ i j, F (lp.single 2 j 1) i = X i j)
    (v : Hilbert I) (i : I) : HasSum (fun j => X i j * v j) (F v i) := by
  let T := (lp.evalCLM ℂ (fun _ : I => ℂ) 2 i).comp F
  have h := (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) v).mapL T
  suffices he : (fun j => X i j * v j) = (fun j => T (lp.single 2 j (v j))) by
    rw [he]
    exact h
  funext j
  have hs : lp.single 2 j (v j) = (v j) • (lp.single 2 j 1 : Hilbert I) := by
    rw [← lp.single_smul]; simp
  simp only [hs, T, ContinuousLinearMap.comp_apply, map_smul]
  change X i j * v j = v j * F (lp.single 2 j 1) i
  rw [mat, mul_comm]

/-- The density operator associated with its coefficients in the Fock basis. -/
def stateOp {I : Type} (ρ : State I) : Hilbert I →L[ℂ] Hilbert I :=
  nuclearOp ρ.density.1.some

theorem stateOp_rows {I : Type} [DecidableEq I] (ρ : State I) (v : Hilbert I) (i : I) :
    HasSum (fun j => ρ.coefficients i j * v j) (stateOp ρ v i) :=
  rows_of_basis _ (basis_coeff _) _ _

theorem fobj_eq_inner {n : ℕ} (ρ : State (Occupation (Fin n))) (θ : Pspace n) :
    fobj ρ.coefficients θ = 1 - (inner ℂ (psi θ) (stateOp ρ (psi θ))).re := by
  rw [fobj, lp.inner_eq_tsum]
  congr 2
  apply tsum_congr
  intro i
  have h := (stateOp_rows ρ (psi θ) i).mul_left (star ((psi θ) i))
  simpa [RCLike.inner_apply,mul_assoc,mul_comm,mul_left_comm] using h.tsum_eq



theorem stateOp_symmetric {I : Type} [DecidableEq I] (ρ : State I) :
    (stateOp ρ).toLinearMap.IsSymmetric := by
  classical
  apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
  intro v
  have hc : IsClosed {w : Hilbert I | (inner ℂ w (stateOp ρ w)).im = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hr : (inner ℂ v (stateOp ρ v)).im = 0 := by
    apply hc.mem_of_tendsto (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) v)
    apply Filter.Eventually.of_forall
    intro s
    change (inner ℂ (∑ i ∈ s, lp.single 2 i (v i))
      (stateOp ρ (∑ i ∈ s, lp.single 2 i (v i)))).im = 0
    have hs (i : I) : lp.single 2 i (v i) = (v i) • (lp.single 2 i 1 : Hilbert I) := by
      rw [← lp.single_smul]; simp
    have he (i j : I) : inner ℂ (lp.single 2 i (v i) : Hilbert I)
        (stateOp ρ (lp.single 2 j (v j))) = star (v i) * ρ.coefficients i j * v j := by
      rw [hs j, map_smul, inner_smul_right, lp.inner_single_left]
      change v j * (stateOp ρ (lp.single 2 j 1) i * star (v i)) = _
      rw [show stateOp ρ (lp.single 2 j 1) i = _ from basis_coeff _ i j]
      ring
    simp_rw [map_sum, sum_inner, inner_sum, he]
    exact (ρ.density.2.1 s v).1
  change (starRingEnd ℂ) (inner ℂ (stateOp ρ v) v) = inner ℂ (stateOp ρ v) v
  rw [← inner_conj_symm (stateOp ρ v) v, Complex.conj_conj, Complex.conj_eq_iff_im.mpr hr]


private lemma psi_differentiable {n : ℕ} (θ : Pspace n) (hθ : ‖θ‖ ≤ 1/8) :
    DifferentiableAt ℝ psi θ := by
  obtain ⟨_,h⟩ := AgnGaussTomo.lemma_3_11
  exact ((h n 1 (by decide) θ hθ).1).differentiableAt (by norm_num)

theorem contDiffAt_fobj {n : ℕ} (ρ : State (Occupation (Fin n))) (θ : Pspace n)
    (hθ : ‖θ‖ ≤ 1/8) (k : ℕ) : ContDiffAt ℝ k (fobj ρ.coefficients) θ := by
  obtain ⟨_,h⟩ := AgnGaussTomo.lemma_3_11
  have hp : ContDiffAt ℝ k psi θ := ((h n (k+1) (by omega) θ hθ).1).of_le (by norm_cast; omega)
  rw [show fobj ρ.coefficients = _ from funext (fobj_eq_inner ρ)]
  apply contDiffAt_const.sub
  exact Complex.reCLM.contDiff.contDiffAt.comp θ (hp.inner ℂ (((stateOp ρ).restrictScalars ℝ).contDiff.contDiffAt.comp θ hp))

theorem fderiv_fobj_apply {n : ℕ} (ρ : State (Occupation (Fin n))) (θ h : Pspace n)
    (hθ : ‖θ‖ ≤ 1/8) : fderiv ℝ (fobj ρ.coefficients) θ h =
      -2 * (inner ℂ (fderiv ℝ psi θ h) (stateOp ρ (psi θ))).re := by
  let F := (stateOp ρ).restrictScalars ℝ
  have hp := (psi_differentiable θ hθ).hasFDerivAt
  have hin := hp.inner ℂ (F.hasFDerivAt.comp θ hp)
  have hh := (hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) θ).sub (Complex.reCLM.hasFDerivAt.comp θ hin)
  rw [show fobj ρ.coefficients = _ from funext (fobj_eq_inner ρ)]
  change HasFDerivAt (fun x => 1 - (inner ℂ (psi x) (stateOp ρ (psi x))).re) _ θ at hh
  rw [hh.fderiv]
  change 0 - (inner ℂ (psi θ) (stateOp ρ (fderiv ℝ psi θ h)) +
    inner ℂ (fderiv ℝ psi θ h) (stateOp ρ (psi θ))).re = _
  have he := stateOp_symmetric ρ (psi θ) (fderiv ℝ psi θ h)
  change inner ℂ (stateOp ρ (psi θ)) (fderiv ℝ psi θ h) =
    inner ℂ (psi θ) (stateOp ρ (fderiv ℝ psi θ h)) at he
  have hr : (inner ℂ (stateOp ρ (psi θ)) (fderiv ℝ psi θ h)).re =
      (inner ℂ (fderiv ℝ psi θ h) (stateOp ρ (psi θ))).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [← he, Complex.add_re, hr]
  ring


theorem fderiv_fobj_vacuum {n : ℕ} (ρ : State (Occupation (Fin n))) (h : Pspace n) :
    fderiv ℝ (fobj ρ.coefficients) 0 h =
      -2 * (inner ℂ (fderiv ℝ psi 0 h) (stateOp ρ (lp.single 2 0 1))).re := by
  simpa only [BargmannDerivatives.psi_zero] using fderiv_fobj_apply ρ 0 h (by norm_num)


end
end NearVacuumGeometry

end

section
open scoped BigOperators ComplexConjugate
open Finset

namespace AgnGaussTomo.FourierGradient

/-- The four recorded classical phases in the vacuum interference measurement. -/
noncomputable def phase : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

private lemma phase_unit (s : Fin 4) : phase s * conj (phase s) = 1 := by
  fin_cases s <;> simp [phase]

private lemma phase_norm (s : Fin 4) : ‖phase s‖ = 1 := by
  fin_cases s <;> simp [phase]

variable {D : ℕ} [NeZero D]

/-- The unnormalized Fourier columns, with the distinguished row carrying the seed. -/
noncomputable def entry (s : Fin 4) (k i : ZMod D) : ℂ :=
  if i = 0 then phase s else ZMod.stdAddChar (i * k)

/-- The unnormalized coefficient recorded in nonvacuum row i. -/
noncomputable def record (s : Fin 4) (k i : ZMod D) : ℂ :=
  if i = 0 then 0 else conj (phase s) * ZMod.stdAddChar (i * k)

/-- One normalized rank-one effect in the low-photon subspace. -/
noncomputable def proj (s : Fin 4) (k : ZMod D) : Matrix (ZMod D) (ZMod D) ℂ :=
  fun i j => (D : ℂ)⁻¹ * entry s k i * conj (entry s k j)

private lemma fourier_orthogonal (i j : ZMod D) :
    ∑ k : ZMod D, ZMod.stdAddChar (i*k) * conj (ZMod.stdAddChar (j*k)) =
      if i = j then (D : ℂ) else 0 := by
  simp_rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul]
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar D (sub_ne_zero.mpr h))

private lemma char_unit (t : ZMod D) : ZMod.stdAddChar t * conj (ZMod.stdAddChar t) = 1 := by
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
    AddChar.map_zero_eq_one]

private lemma entry_unit (s : Fin 4) (k i : ZMod D) :
    entry s k i * conj (entry s k i) = 1 := by
  by_cases hi : i = 0
  · simp [entry, hi, phase_unit]
  · simp [entry, hi, char_unit]

private lemma entry_as_row (s : Fin 4) (k i : ZMod D) :
    entry s k i = (if i = 0 then phase s else 1) * ZMod.stdAddChar (i*k) := by
  by_cases hi : i = 0 <;> simp [entry, hi]

theorem hermitian (s : Fin 4) (k i j : ZMod D) :
    proj s k i j = conj (proj s k j i) := by
  simp [proj, mul_comm, mul_assoc]

theorem idempotent (s : Fin 4) (k i j : ZMod D) :
    ∑ l, proj s k i l * proj s k l j = proj s k i j := by
  have h (l : ZMod D) : proj s k i l * proj s k l j = (D : ℂ)⁻¹ * proj s k i j := by
    unfold proj
    linear_combination (D : ℂ)⁻¹^2 * entry s k i * conj (entry s k j) * (entry_unit s k l)
  simp only [h, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast NeZero.ne D), one_mul]

theorem complete (s : Fin 4) (i j : ZMod D) :
    ∑ k, proj s k i j = (1 : Matrix (ZMod D) (ZMod D) ℂ) i j := by
  let m (t : ZMod D) : ℂ := if t = 0 then phase s else 1
  have h (k : ZMod D) : proj s k i j = ((D : ℂ)⁻¹ * m i * conj (m j)) *
      (ZMod.stdAddChar (i*k) * conj (ZMod.stdAddChar (j*k))) := by
    simp only [proj, entry_as_row, map_mul, m]
    ring
  simp_rw [h]
  rw [← mul_sum, fourier_orthogonal, Matrix.one_apply]
  split_ifs with hij
  · subst j
    have hu : m i * conj (m i) = 1 := by
      by_cases hi : i = 0 <;> simp [m, hi, phase_unit]
    rw [mul_assoc ((D : ℂ)⁻¹), hu, mul_one, inv_mul_cancel₀ (by exact_mod_cast NeZero.ne D)]
  · simp

private lemma mean_phase_char (i j l : ZMod D) (k : ZMod D) (hl : l ≠ 0) :
    ∑ s : Fin 4, record s k l * entry s k i * conj (entry s k j) =
      if i = 0 ∧ j ≠ 0 then
        4 * (ZMod.stdAddChar (l*k) * conj (ZMod.stdAddChar (j*k))) else 0 := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  all_goals simp [record, entry, hl, hi, hj, phase, Fin.sum_univ_four]
  all_goals apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- Averaging the recorded complex coefficient against the Born probability of the
four-phase Fourier projectors recovers exactly the specified nonvacuum matrix entry. -/
theorem unbiased (A : Matrix (ZMod D) (ZMod D) ℂ) (l : ZMod D) (hl : l ≠ 0) :
    ∑ s : Fin 4, ∑ k : ZMod D, record s k l *
        ((1/4:ℂ) * ∑ i, ∑ j, proj s k i j * A j i) = A l 0 := by
  let f (s : Fin 4) (k i j : ZMod D) :=
    record s k l * entry s k i * conj (entry s k j)
  have hex (s : Fin 4) (k : ZMod D) :
      record s k l * ((1/4:ℂ) * ∑ i, ∑ j, proj s k i j * A j i) =
        ∑ i, ∑ j, ((1/4:ℂ) * (D:ℂ)⁻¹ * A j i) * f s k i j := by
    simp_rw [← mul_assoc, mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    dsimp only [proj, f]
    ring
  let a i j := (1/4:ℂ) * (D:ℂ)⁻¹ * A j i
  have hf (i j : ZMod D) :
      ∑ s : Fin 4, ∑ k, a i j * f s k i j =
        if i = 0 ∧ l = j then A j i else 0 := by
    rw [sum_comm]
    simp_rw [← mul_sum, f, mean_phase_char _ _ l _ hl]
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · simp [hi,hj,hl]
    · simp only [hi, true_and, if_pos hj]
      rw [← mul_sum, fourier_orthogonal]
      simp only [mul_ite, mul_zero]
      dsimp [a]
      split_ifs
      · field_simp [show (D : ℂ) ≠ 0 by exact_mod_cast NeZero.ne D]
      · rfl
    · simp [hi]
    · simp [hi]
  let G (s : Fin 4) (k i j : ZMod D) := a i j * f s k i j
  have swap (H : Fin 4 → ZMod D → ZMod D → ZMod D → ℂ) :
      ∑ s, ∑ k, ∑ i, ∑ j, H s k i j = ∑ i, ∑ j, ∑ s, ∑ k, H s k i j := by
    simp_rw [sum_comm (f := fun k i : ZMod D => ∑ j, H _ k i j)]
    rw [sum_comm]
    simp_rw [sum_comm (f := fun k j : ZMod D => H _ k _ j),
      sum_comm (f := fun (s : Fin 4) (j : ZMod D) => ∑ k, H s k _ j)]
  simp_rw [hex]
  change ∑ s, ∑ k, ∑ i, ∑ j, G s k i j = _
  rw [swap]
  simp_rw [G,hf]
  simp [ite_and]

end AgnGaussTomo.FourierGradient

end

section
open MeasureTheory BosonicLearn
open scoped BigOperators ComplexConjugate

namespace AgnGaussTomo.FourierGradient
noncomputable section

variable {I O : Type} [DecidableEq I]

/-- The finite vector quadratic form, linear in its matrix argument. -/
def testForm (t : Finset I) (z : I → ℂ) : Matrix I I ℂ →ₗ[ℂ] ℂ where
  toFun A := ∑ i ∈ t, ∑ j ∈ t, star (z i) * A i j * z j
  map_add' A B := by simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

lemma testForm_one (t : Finset I) (z : I → ℂ) :
    testForm t z 1 = ((∑ i ∈ t, ‖z i‖^2 : ℝ) : ℂ) := by
  classical
  change ∑ i ∈ t, ∑ j ∈ t, _ = _
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · simp [Complex.mul_conj', mul_comm]
  · intro j _ hj
    simp [hj.symm]
  · simp [hi]

/-- A finite list of positive matrix effects adding to the identity extends
to a POVM on the discrete outcome space. -/
theorem atomicPOVM [Fintype O] [MeasurableSpace O]
    (A : O → Matrix I I ℂ) (hA : ∀ o t z, (testForm t z (A o)).im = 0 ∧
      0 ≤ (testForm t z (A o)).re) (hsum : ∑ o, A o = 1) :
    ∃ P : FockPOVM I O, ∀ o, P.effect {o} = A o := by
  classical
  let eff (B : Set O) : Matrix I I ℂ := ∑ o, if o ∈ B then A o else 0
  have hu : eff Set.univ = 1 := by simpa [eff] using hsum
  have hsplit (B : Set O) : eff B + eff Bᶜ = 1 := by
    rw [← hsum]
    dsimp only [eff]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro o _
    by_cases ho : o ∈ B <;> simp [ho]
  have hf (B : Set O) (t : Finset I) (z : I → ℂ) :
      (testForm t z (eff B)).im = 0 ∧ 0 ≤ (testForm t z (eff B)).re := by
    simp only [eff, map_sum, apply_ite, map_zero, Complex.im_sum, Complex.re_sum]
    constructor
    · apply Finset.sum_eq_zero
      intro o _
      split_ifs <;> simp [hA]
    · apply Finset.sum_nonneg
      intro o _
      split_ifs <;> simp [hA]
  obtain ⟨P,hP⟩ := fockPOVM_of_effect eff (fun B _ t z => by
    refine ⟨(hf B t z).1, (hf B t z).2, ?_⟩
    have he := congrArg (fun A => (testForm t z A).re) (hsplit B)
    simp only [map_add, Complex.add_re, testForm_one, Complex.ofReal_re] at he
    change (testForm t z (eff B)).re ≤ _
    linarith [(hf Bᶜ t z).2]) hu (by
      intro i j B _ hdis
      have h (o : O) : HasSum (fun n : ℕ => if o ∈ B n then A o i j else 0)
          (if o ∈ ⋃ n, B n then A o i j else 0) := by
        by_cases ho : ∃ n, o ∈ B n
        · obtain ⟨m,hm⟩ := ho
          have hex : o ∈ ⋃ n, B n := Set.mem_iUnion.mpr ⟨m,hm⟩
          simp only [if_pos hex]
          convert hasSum_single (f := fun n => if o ∈ B n then A o i j else 0) m ?_ using 1
          · simp [hm]
          · intro n hn
            have : o ∉ B n := fun h => Set.disjoint_left.mp (hdis hn) h hm
            simp [this]
        · have hh : ∀ n, o ∉ B n := not_exists.mp ho
          simp [hh, hasSum_zero]
      have happ (C : Set O) : eff C i j = ∑ o, if o ∈ C then A o i j else 0 := by
        dsimp only [eff]
        rw [Matrix.sum_apply]
        apply Finset.sum_congr rfl
        intro o _
        split_ifs <;> rfl
      simp_rw [happ]
      exact hasSum_sum (s := (Finset.univ : Finset O)) (fun o _ => h o))
  use P
  intro o
  rw [hP]
  simp [eff]

end
end AgnGaussTomo.FourierGradient

end

section
open scoped BigOperators ComplexConjugate
open Finset MeasureTheory BosonicLearn
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
namespace AgnGaussTomo.FourierGradient
noncomputable section

variable {I : Type} [DecidableEq I] {D : ℕ} [NeZero D]

/-- Extend a Fourier column by zero off the selected finite basis. -/
def extended (e : ZMod D ↪ I) (s : Fin 4) (k : ZMod D) : I → ℂ :=
  Function.extend e (entry s k) 0

@[simp] lemma extended_inside (e : ZMod D ↪ I) (s : Fin 4) (k i : ZMod D) :
    extended e s k (e i) = entry s k i := e.injective.extend_apply _ _ _

lemma extended_outside (e : ZMod D ↪ I) (s : Fin 4) (k : ZMod D) {i : I}
    (hi : i ∉ Set.range e) : extended e s k i = 0 := Function.extend_apply' _ _ _ hi

def lowProjection (e : ZMod D ↪ I) (s : Fin 4) (k : ZMod D) : Matrix I I ℂ :=
  fun i j => (D : ℂ)⁻¹ * extended e s k i * conj (extended e s k j)

lemma low_in (e : ZMod D ↪ I) (s : Fin 4) (k i j : ZMod D) :
    lowProjection e s k (e i) (e j) = proj s k i j := by simp [lowProjection,proj]

lemma low_out_l (e : ZMod D ↪ I) (s : Fin 4) (k : ZMod D) {i : I} (hi : i ∉ Set.range e) (j : I) :
    lowProjection e s k i j = 0 := by simp [lowProjection, extended_outside e s k hi]

lemma low_out_r (e : ZMod D ↪ I) (s : Fin 4) (k : ZMod D) (i : I) {j : I} (hj : j ∉ Set.range e) :
    lowProjection e s k i j = 0 := by simp [lowProjection, extended_outside e s k hj]

def restProjection (e : ZMod D ↪ I) : Matrix I I ℂ :=
  by classical exact fun i j => if i = j ∧ i ∉ Set.range e then 1 else 0

private lemma lift_tsum (e : ZMod D ↪ I) (u : I → ℂ)
    (h : ∀ i ∉ Set.range e, u i = 0) : ∑' i, u i = ∑ j, u (e j) := by
  rw [← e.injective.tsum_eq (by intro i hi; by_contra ho; exact hi (h i ho)), tsum_fintype]

lemma low_selfAdjoint (e : ZMod D ↪ I) (s : Fin 4) (k : ZMod D) (i j : I) :
    lowProjection e s k i j = star (lowProjection e s k j i) := by
  change _ = conj (lowProjection e s k j i)
  simp [lowProjection, mul_comm, mul_assoc]

lemma low_idempotent (e : ZMod D ↪ I) (s : Fin 4) (k : ZMod D) (i j : I) :
    ∑' l, lowProjection e s k i l * lowProjection e s k l j = lowProjection e s k i j := by
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hi
    by_cases hj : j ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hj
      rw [lift_tsum e _ (fun l hl => by simp [low_out_l e s k hl])]
      simpa only [low_in] using idempotent s k i j
    · simp [low_out_r e s k _ hj]
  · simp [low_out_l e s k hi]

lemma rest_selfAdjoint (e : ZMod D ↪ I) (i j : I) :
    restProjection e i j = star (restProjection e j i) := by
  by_cases h : i = j
  · subst j; simp [restProjection]
  · simp [restProjection,h,Ne.symm h]

lemma rest_idempotent (e : ZMod D ↪ I) (i j : I) :
    ∑' l, restProjection e i l * restProjection e l j = restProjection e i j := by
  rw [tsum_eq_single i (by intro j' hj'; simp [restProjection,hj'.symm])]
  by_cases h : i = j <;> by_cases h' : i ∈ Set.range e <;> simp [restProjection,h,h']

lemma lift_complete (e : ZMod D ↪ I) (s : Fin 4) :
    restProjection e + ∑ k, lowProjection e s k = 1 := by
  classical
  ext i j
  simp only [Matrix.add_apply, Matrix.sum_apply]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hi
    by_cases hj : j ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hj
      simp [restProjection, low_in, complete, Matrix.one_apply]
    · have h : e i ≠ j := fun he => hj ⟨i, he⟩
      simp [restProjection,h,low_out_r e s _ _ hj,Matrix.one_apply]
  · simp_rw [low_out_l e s _ hi]
    simp [restProjection,hi,Matrix.one_apply]

lemma low_form (e : ZMod D ↪ I) (s : Fin 4) (k : ZMod D) (t : Finset I) (z : I → ℂ) :
    testForm t z (lowProjection e s k) = ((D : ℂ)⁻¹) *
      (‖∑ i ∈ t, conj (extended e s k i) * z i‖ ^ 2 : ℝ) := by
  change ∑ i ∈ t, ∑ j ∈ t, _ = _
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [map_sum, map_mul, Complex.conj_conj, mul_sum, sum_mul, lowProjection, Complex.star_def]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma rest_form (e : ZMod D ↪ I) (t : Finset I) (z : I → ℂ) :
    testForm t z (restProjection e) = ((∑ i ∈ t, if i ∈ Set.range e then 0 else ‖z i‖^2 : ℝ) : ℂ) := by
  classical
  change ∑ i ∈ t, ∑ j ∈ t, _ = _
  push_cast
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single i]
  · by_cases h : i ∈ Set.range e <;> simp [restProjection,h,Complex.mul_conj',mul_comm]
  · intro j _ hj
    simp [restProjection,hj.symm]
  · simp [hi]

/-- Outcome zero measures the orthogonal complement; the other D outcomes
are the zero-extended projectors corresponding to a Fourier basis. -/
def Q (e : ZMod D ↪ I) (s : Fin 4) : Fin (D+1) → Matrix I I ℂ :=
  Fin.cases (restProjection e) (fun k => lowProjection e s (ZMod.finEquiv D k))

lemma Q_sum (e : ZMod D ↪ I) (s : Fin 4) : ∑ k, Q e s k = 1 := by
  rw [Fin.sum_univ_succ]
  change restProjection e + ∑ k : Fin D, lowProjection e s (ZMod.finEquiv D k) = _
  rw [show (∑ k : Fin D, lowProjection e s (ZMod.finEquiv D k)) = ∑ k : ZMod D, lowProjection e s k from (ZMod.finEquiv D).toEquiv.sum_comp _]
  exact lift_complete e s

lemma Q_pos (e : ZMod D ↪ I) (s : Fin 4) (k : Fin (D+1)) (t : Finset I) (z : I → ℂ) :
    (testForm t z (Q e s k)).im = 0 ∧ 0 ≤ (testForm t z (Q e s k)).re := by
  refine Fin.cases ?_ (fun j => ?_) k
  · change (testForm t z (restProjection e)).im = 0 ∧ 0 ≤ (testForm t z (restProjection e)).re
    rw [rest_form]
    simp only [Complex.ofReal_im,Complex.ofReal_re,true_and]
    exact sum_nonneg (fun i _ => by split_ifs <;> positivity)
  · change (testForm t z (lowProjection e s (ZMod.finEquiv D j))).im = 0 ∧ 0 ≤ (testForm t z (lowProjection e s (ZMod.finEquiv D j))).re
    rw [low_form]
    have he (a : ℝ) : (D : ℂ)⁻¹ * (a : ℂ) = (((D : ℝ)⁻¹ * a : ℝ) : ℂ) := by push_cast; rfl
    rw [he]
    simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
    positivity

theorem exists_fourier_fock_povm {n : ℕ} (e : ZMod D ↪ Occupation (Fin n)) :
    ∃ P : FockPOVM (Occupation (Fin n)) (Fin 4 × Fin (D+1)),
      IsSeededProjective P ∧ ∀ s k, P.effect {(s,k)} = ((1 / 4 : ℝ) : ℂ) • Q e s k := by
  classical
  let A (o : Fin 4 × Fin (D+1)) := ((1 / 4 : ℝ) : ℂ) • Q e o.1 o.2
  obtain ⟨P,hP⟩ := atomicPOVM A (fun o t z => by
    have hp := Q_pos e o.1 o.2 t z
    simp [A, map_smul, Complex.mul_re, Complex.mul_im, hp.1]
    linarith [hp.2]) (by
      rw [Fintype.sum_prod_type]
      simp only [A, ← Finset.smul_sum, Q_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      norm_num)
  use P
  refine ⟨⟨fun _ => 1/4, Q e, fun _ => by norm_num, by norm_num [Fin.sum_univ_four], ?_, ?_, Q_sum e, fun s k => hP (s,k)⟩, fun s k => hP (s,k)⟩
  · intro s k
    exact Fin.cases (rest_selfAdjoint e) (fun k' => low_selfAdjoint e s _) k
  · intro s k
    exact Fin.cases (rest_idempotent e) (fun k' => low_idempotent e s _) k

end
end AgnGaussTomo.FourierGradient

end

section
open scoped BigOperators ComplexConjugate ENNReal
open Finset MeasureTheory BosonicLearn
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.RealRegisters (Hilbert)
namespace AgnGaussTomo.FourierGradient
noncomputable section

variable {n D : ℕ} [NeZero D]

private abbrev FO := Occupation (Fin n)

private def born (e : ZMod D ↪ FO (n:=n)) (ρ : State (FO (n:=n))) (s : Fin 4) (k : ZMod D) : ℂ :=
  (1/4:ℂ) * ∑ i, ∑ j, proj s k i j * ρ.coefficients (e j) (e i)

private lemma born_real_pos (e : ZMod D ↪ FO (n:=n)) (ρ : State (FO (n:=n))) (s : Fin 4) (k : ZMod D) :
    (born e ρ s k).im = 0 ∧ 0 ≤ (born e ρ s k).re := by
  let q := ∑ i, ∑ j, star (entry s k i) * ρ.coefficients (e i) (e j) * entry s k j
  have h := ρ.density.2.1 (Finset.univ.map e) (extended e s k)
  simp only [Finset.sum_map, extended_inside] at h
  change q.im = 0 ∧ 0 ≤ q.re at h
  have hb : born e ρ s k = (((1/4*(D:ℝ)⁻¹ : ℝ):ℂ)) * q := by
    dsimp only [born,q]
    push_cast
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    dsimp [proj]
    ring
  rw [hb]
  simp [Complex.mul_re, Complex.mul_im,h.1]
  exact mul_nonneg (by positivity) h.2

/-- On a low-subspace outcome the actual Fock Born mass has the finite Fourier formula. -/
lemma mass_formula (e : ZMod D ↪ FO (n:=n)) (ρ : State (FO (n:=n)))
    (P : FockPOVM (FO (n:=n)) (Fin 4 × Fin (D+1)))
    (hP : ∀ s k, P.effect {(s,k)} = ((1/4:ℝ):ℂ) • Q e s k)
    (s : Fin 4) (k : Fin D) :
    (((P.law ρ.coefficients).real {(s,k.succ)} : ℝ) : ℂ) = born e ρ s (ZMod.finEquiv D k) := by
  let k' := ZMod.finEquiv D k
  have tsum_e (u : FO (n:=n) → ℂ) (h : ∀ i ∉ Set.range e, u i = 0) :
      ∑' i, u i = ∑ j, u (e j) := by
    rw [← e.injective.tsum_eq (by intro i hi; by_contra ho; exact hi (h i ho)), tsum_fintype]
  have hb : (∑' i, ∑' j, P.effect {(s,k.succ)} i j * ρ.coefficients j i) = born e ρ s k' := by
    rw [hP]
    change (∑' i, ∑' j, (((1/4:ℝ):ℂ) * lowProjection e s k' i j) * _) = _
    rw [tsum_e _ (fun i hi => by simp [low_out_l e s k' hi])]
    have he (i : ZMod D) : (∑' j, (↑(1/4:ℝ) * lowProjection e s k' (e i) j) * ρ.coefficients j (e i)) =
        ∑ x, ((↑(1/4:ℝ) : ℂ) * proj s k' i x) * ρ.coefficients (e x) (e i) := by
      rw [tsum_e _ (by intro j hj; rw [low_out_r e s k' _ hj]; simp)]
      simp only [low_in]
    simp_rw [he]
    simp [born, mul_sum, mul_assoc]
  have hp := born_real_pos e ρ s k'
  rw [measureReal_def, P.law_born _ ρ.density _ (measurableSet_singleton _), hb, ENNReal.toReal_ofReal hp.2]
  exact Complex.ext rfl hp.1.symm

/-- Single-shot estimated Fock vector on the selected finite basis.
The complement outcome records zero. -/
def readout (e : ZMod D ↪ FO (n:=n)) (o : Fin 4 × Fin (D+1)) : Hilbert (FO (n:=n)) :=
  Fin.cases 0 (fun k => ∑ i, lp.single 2 (e i) (record o.1 (ZMod.finEquiv D k) i)) o.2

lemma readout_succ (e : ZMod D ↪ FO (n:=n)) (s : Fin 4) (k : Fin D) (i : ZMod D) :
    readout e (s,k.succ) (e i) = record s (ZMod.finEquiv D k) i := by
  change (∑ j, lp.single 2 (e j) (record s (ZMod.finEquiv D k) j) : Hilbert _) (e i) = _
  rw [lp.coeFn_sum]
  simp only [Finset.sum_apply]
  rw [sum_eq_single i]
  · exact lp.single_apply_self _ _ _
  · intro j _ hj
    exact lp.single_apply_ne _ _ _ (fun he => hj (e.injective he.symm))
  · simp

lemma readout_out (e : ZMod D ↪ FO (n:=n)) (s : Fin 4) (k : Fin (D+1)) (i : FO (n:=n))
    (hi : i ∉ Set.range e) : readout e (s,k) i = 0 := by
  refine Fin.cases rfl (fun k => ?_) k
  change (∑ j, lp.single 2 (e j) (record s (ZMod.finEquiv D k) j) : Hilbert _) i = _
  rw [lp.coeFn_sum]
  simp only [Finset.sum_apply]
  exact sum_eq_zero (fun j _ => lp.single_apply_ne _ _ _ (fun h => hi ⟨j,h.symm⟩))

lemma record_norm (s : Fin 4) (k i : ZMod D) : ‖record s k i‖ ≤ 1 := by
  by_cases hi : i = 0 <;> simp [record, hi, AddChar.norm_apply]
  fin_cases s <;> simp [phase]

lemma readout_norm (e : ZMod D ↪ FO (n:=n)) (s : Fin 4) (k : Fin (D+1)) :
    ‖readout e (s,k)‖ ≤ Real.sqrt D := by
  refine Fin.cases (by change ‖(0 : Hilbert _)‖ ≤ _; simp) (fun k => ?_) k
  apply (Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _)).2
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (readout e (s,k.succ))
  norm_num at h
  rw [h, ← e.injective.tsum_eq (f := fun u => ‖readout e (s,k.succ) u‖ ^ 2) (by
    intro u hu; by_contra ho; exact hu (by simp [readout_out e s _ u ho])), tsum_fintype]
  calc ∑ j, ‖readout e (s,k.succ) (e j)‖^2 ≤ ∑ _j : ZMod D, (1 : ℝ) := by
         apply sum_le_sum; intro j _
         rw [readout_succ]
         exact pow_le_one₀ (norm_nonneg _) (record_norm _ _ _)
       _ = _ := by simp [ZMod.card]

/-- The finite-outcome Born mean recovers every off-vacuum matrix element in the selected chart. -/
theorem readout_mean (e : ZMod D ↪ FO (n:=n)) (ρ : State (FO (n:=n)))
    (P : FockPOVM (FO (n:=n)) (Fin 4 × Fin (D+1)))
    (hP : ∀ s k, P.effect {(s,k)} = ((1/4:ℝ):ℂ) • Q e s k)
    (i : ZMod D) (hi : i ≠ 0) :
    (∫ o, readout e o ∂(P.law ρ.coefficients)) (e i) = ρ.coefficients (e i) (e 0) := by
  have : IsProbabilityMeasure (P.law ρ.coefficients) := P.law_prob _ ρ.density
  rw [integral_fintype .of_finite, lp.coeFn_sum]
  simp only [Finset.sum_apply, Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_succ (n:=D)]
  have zero_case (s : Fin 4) : readout e (s,0) = 0 := rfl
  simp only [zero_case, smul_zero, lp.coeFn_zero, Pi.zero_apply, zero_add, lp.coeFn_smul, Pi.smul_apply,
    readout_succ, Complex.real_smul, mass_formula e ρ P hP, mul_comm (born _ _ _ _) ]
  apply Eq.trans _ (unbiased (fun i j => ρ.coefficients (e i) (e j)) i hi)
  apply sum_congr rfl
  intro s _
  exact (ZMod.finEquiv D).toEquiv.sum_comp (fun k => record s k i * born e ρ s k)

end
end AgnGaussTomo.FourierGradient

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace AgnGaussTomo

private theorem mean_normsq_bound {Ω E : Type*} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) (g : Ω → E) (R : ℝ)
    (hg : ∀ z, ‖g z‖ ≤ R) :
    (∫ x, ‖(N : ℝ)⁻¹ • (∑ i, g (x i)) - ∫ z, g z ∂μ‖ ^ 2
        ∂(Measure.pi fun _ : Fin N => μ)) ≤ 4 * R^2 / N := by
  classical
  let m := ∫ z, g z ∂μ
  let law := Measure.pi fun _ : Fin N => μ
  let y (i : Fin N) (x : Fin N → Ω) := g (x i) - m
  have hB : ‖m‖ ≤ R := by
    apply (norm_integral_le_integral_norm g).trans
    calc ∫ z, ‖g z‖ ∂μ ≤ ∫ _, R ∂μ := integral_mono .of_finite (integrable_const _) hg
      _ = _ := by simp
  have hY (i : Fin N) : ∫ x, y i x ∂law = 0 := by
    have hp := measurePreserving_eval (fun _ : Fin N => μ) i
    have hint := integral_map (μ := law) hp.measurable.aemeasurable
      (f := fun u => g u - m) (Integrable.of_finite).aestronglyMeasurable
    rw [hp.map_eq] at hint
    change (∫ x, g (x i) - m ∂law) = 0
    rw [← hint, integral_sub .of_finite (integrable_const _)]
    simp [m]
  have hind : iIndepFun y law := iIndepFun_pi (fun _ =>
    (measurable_of_finite (fun z => g z - m)).aemeasurable)
  have hcross (i j : Fin N) (hne : i ≠ j) : ∫ x, ⟪y i x, y j x⟫ ∂law = 0 := by
    have h := (hind.indepFun hne).integral_bilin
      (Integrable.of_finite (f := y i)) (Integrable.of_finite (f := y j)) (innerSL ℝ)
    change (∫ x, ⟪y i x, y j x⟫ ∂law) = ⟪(∫ x, y i x ∂law), (∫ x, y j x ∂law)⟫ at h
    simpa only [hY, inner_zero_left] using h
  have hdiag (i : Fin N) : ∫ x, ⟪y i x, y i x⟫ ∂law ≤ 4 * R^2 := by
    calc ∫ x, ⟪y i x, y i x⟫ ∂law ≤ ∫ _, 4 * R^2 ∂law := by
          apply integral_mono .of_finite (integrable_const _)
          intro x
          change ⟪y i x, y i x⟫ ≤ 4 * R^2
          rw [real_inner_self_eq_norm_sq]
          have h : ‖y i x‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith [hg (x i)])
          nlinarith [sq_le_sq₀ (norm_nonneg _) (by linarith [norm_nonneg m] : 0 ≤ 2 * R) |>.mpr h]
      _ = _ := by simp
  have hsum : ∫ x, ‖∑ i, y i x‖ ^ 2 ∂law ≤ N * (4 * R^2) := by
    simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
    rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
    calc ∑ i, ∫ x, ∑ j, ⟪y i x, y j x⟫ ∂law ≤ ∑ _i : Fin N, 4 * R^2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
          rw [Finset.sum_eq_single i]
          · exact hdiag i
          · exact fun j _ h => hcross i j h.symm
          · simp
      _ = _ := by simp
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have ha (x : Fin N → Ω) :
      (N : ℝ)⁻¹ • (∑ i, g (x i)) - m = (N : ℝ)⁻¹ • ∑ i, y i x := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, inv_smul_smul₀ hn.ne']
  change ∫ x, ‖(N : ℝ)⁻¹ • _ - m‖ ^ 2 ∂law ≤ _
  simp_rw [ha, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, mul_pow]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans_eq ?_
  field_simp

/-- Dimension-free bounded differences for a finite-outcome Hilbert-space sample mean. -/
theorem finite_hilbert_mean_concentration {Ω E : Type*} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} (g : Ω → E) {R κ δ : ℝ}
    (hR : 0 < R) (hg : ∀ z, ‖g z‖ ≤ R) (hκ : 0 < κ) (hδ : 0 < δ)
    (hδ' : δ < 1 / 2) (hsize : 16 * R^2 / κ^2 * Real.log (2 / δ) ≤ N) :
    (Measure.pi fun _ : Fin N => μ) {x | κ < ‖(N : ℝ)⁻¹ • (∑ i, g (x i)) - ∫ z, g z ∂μ‖}
      ≤ ENNReal.ofReal δ := by
  classical
  let law := Measure.pi fun _ : Fin N => μ
  let f (x : Fin N → Ω) := ‖(N : ℝ)⁻¹ • (∑ i, g (x i)) - ∫ z, g z ∂μ‖
  have hlog : 1 ≤ Real.log (2 / δ) := by
    calc 1 ≤ Real.log (2 * 2) := by rw [Real.log_mul (by norm_num) (by norm_num)]; linarith [Real.log_two_gt_d9]
      _ ≤ _ := Real.log_le_log (by norm_num) ((le_div_iff₀ hδ).2 (by linarith))
  have hbase : 0 < 16 * R^2 / κ^2 := by positivity
  have hn : (0 : ℝ) < N := lt_of_lt_of_le (mul_pos hbase (by linarith)) hsize
  have hN : 0 < N := by exact_mod_cast hn
  have hvar := variance_nonneg f law
  have hL : MemLp f 2 law := (memLp_two_iff_integrable_sq (Integrable.of_finite (f:=f)).aestronglyMeasurable).2 .of_finite
  rw [variance_eq_sub hL] at hvar
  have hmean : ∫ x, f x ∂law ≤ κ/2 := by
    have hsec := mean_normsq_bound μ hN g R hg
    change ∫ x, (f x)^2 ∂law ≤ _ at hsec
    change 0 ≤ (∫ x, (f x)^2 ∂law) - (∫ x, f x ∂law)^2 at hvar
    have hs : 16 * R^2 / κ^2 ≤ N := (le_mul_of_one_le_right hbase.le hlog).trans hsize
    have : 4 * R^2 / N ≤ (κ / 2)^2 := (div_le_iff₀ hn).2 (by
      have := (div_le_iff₀ (sq_pos_of_pos hκ)).1 hs
      nlinarith)
    nlinarith [sq_nonneg ((∫ x, f x ∂law) - κ / 2)]
  let : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let X (i : Fin N) (x : Fin N → Ω) := x i
  have hind : iIndepFun X law := iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hbd (i : Fin N) (x : Fin N → Ω) (z : Ω) :
      |f x - f (Function.update x i z)| ≤ 2 * R / N := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right, ← smul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i, Function.update_self, norm_smul, Real.norm_eq_abs, abs_inv,
      Nat.abs_cast]
    · have hz : ‖g (x i) - g z‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith [hg (x i), hg z])
      simpa [div_eq_inv_mul] using mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hn.le)
    · intro j _ h
      rw [Function.update_of_ne h, sub_self]
    · simp
  have hm := StatLean.ConcentrationInequalities.McDiarmid (μ := law) X
    (fun _ => measurable_of_finite _) f (measurable_of_finite _)
    (fun _ => 2 * R / N) (fun _ => by positivity) hbd hind .of_finite
    (t := κ/2) (by positivity)
  change law {x | κ/2 < f x - ∫ x, f x ∂law} ≤ _ at hm
  refine (measure_mono (fun x (h : κ < f x) => show κ/2 < f x - ∫ x, f x ∂law by linarith)).trans
    (hm.trans (ENNReal.ofReal_le_ofReal ?_))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hneg : -2 * (κ / 2)^2 / (N * (2 * R / N)^2) = -(N * κ^2 / (8 * R^2)) := by field_simp; ring
  rw [hneg, ← Real.exp_log hδ]
  apply Real.exp_le_exp.2
  rw [Real.log_div (by norm_num) hδ.ne'] at hsize
  have hs : 16 * R^2 * (Real.log 2 - Real.log δ) ≤ N * κ^2 := by
    have := (div_le_iff₀ (sq_pos_of_pos hκ)).1 (show 16 * R^2 * (Real.log 2 - Real.log δ) / κ^2 ≤ N by
      linarith only [hsize, show 16 * R^2 * (Real.log 2 - Real.log δ) / κ^2 = 16 * R^2 / κ^2 * (Real.log 2 - Real.log δ) by ring])
    exact this
  have hdlog := Real.log_nonpos hδ.le (by linarith : δ ≤ 1)
  have hrl := mul_nonneg (sq_nonneg R) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hrd := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R) hdlog
  apply neg_le.mpr
  apply (le_div_iff₀ (by positivity : 0 < 8 * R^2)).2
  nlinarith

end AgnGaussTomo

end

section
open MeasureTheory ProbabilityTheory BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal

namespace AgnGaussTomo
noncomputable section

private def repeatPOVM {n N : ℕ} {Ω : Type} [MeasurableSpace Ω] [Inhabited Ω]
    (P : FockPOVM (Occupation (Fin n)) Ω) : AdaptiveScheme n N Ω := by
  classical
  refine {
    povm := fun _ _ => P
    round := fun X _ => Kernel.const _ (if IsDensity X then P.law X else Measure.dirac default)
    round_markov := ?_
    round_born := ?_ }
  · intro X t
    split_ifs with h
    · have := P.law_prob X h
      infer_instance
    · infer_instance
  · intro X hX t x
    simp [hX]

/-- A single-copy, bounded, unbiased seeded projective readout can be averaged
with a number of copies proportional to its squared radius. The transcript
estimator and the number of copies are uniform over input states. -/
theorem amplify_projective_mean {n a b : ℕ} [NeZero a] [NeZero b]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : FockPOVM (Occupation (Fin n)) (Fin a × Fin b)) (hP : IsSeededProjective P)
    (g : Fin a × Fin b → E) {R κ δ : ℝ} (hR : 1 ≤ R)
    (hg : ∀ z, ‖g z‖ ≤ R) (hκ : 0 < κ) (hκ1 : κ < 1) (hδ : 0 < δ) (hδ1 : δ < 1/2) :
    ∃ (N : ℕ) (S : AdaptiveScheme n N (Fin a × Fin b)) (est : (Fin N → Fin a × Fin b) → E),
      (N : ℝ) ≤ 17 * R^2 / κ^2 * Real.log (2/δ) ∧ IsProjectiveScheme S ∧
      ∀ ρ : State (Occupation (Fin n)),
        Succeeds S ρ.coefficients (fun x => ‖est x - ∫ z, g z ∂(P.law ρ.coefficients)‖ ≤ κ) δ := by
  classical
  let v := R^2 / κ^2 * Real.log (2/δ)
  let N := ⌈16*v⌉₊
  have hl : 1 ≤ Real.log (2 / δ) := by
    calc 1 ≤ Real.log (2 * 2) := by rw [Real.log_mul (by norm_num) (by norm_num)]; linarith [Real.log_two_gt_d9]
      _ ≤ _ := Real.log_le_log (by norm_num) ((le_div_iff₀ hδ).2 (by linarith))
  have hv : 1 ≤ v := by
    apply one_le_mul_of_one_le_of_one_le _ hl
    exact (one_le_div₀ (by positivity)).2 (by nlinarith [mul_nonneg (sub_nonneg.mpr hR) (by linarith : 0 ≤ R + 1), mul_pos (by linarith : 0 < 1 - κ) (by linarith : 0 < 1 + κ)])
  use N, repeatPOVM P, fun x => (N : ℝ)⁻¹ • ∑ i, g (x i)
  refine ⟨?_, fun _ _ => hP, ?_⟩
  · have h := Nat.ceil_lt_add_one (show 0 ≤ 16*v by linarith)
    change (N : ℝ) ≤ _
    calc (N : ℝ) ≤ 16*v+1 := h.le
      _ ≤ 17*v := by linarith
      _ = _ := by dsimp [v]; ring
  · intro ρ
    let μ := P.law ρ.coefficients
    have : IsProbabilityMeasure μ := P.law_prob _ ρ.density
    let law := Measure.pi fun _ : Fin N => μ
    let B : Set (Fin N → Fin a × Fin b) :=
      {x | ‖(N : ℝ)⁻¹ • (∑ i, g (x i)) - ∫ z, g z ∂μ‖ ≤ κ}
    have hB : MeasurableSet B := Set.Finite.measurableSet (Set.toFinite _)
    refine ⟨B, hB, fun _ hx => hx, ?_⟩
    have hbad : law Bᶜ ≤ ENNReal.ofReal δ := by
      simpa only [B, Set.compl_ofPred, not_le] using finite_hilbert_mean_concentration μ g
        (by linarith : 0 < R) hg hκ hδ hδ1 (N:=N) (by
          calc 16*R^2/κ^2*Real.log (2/δ) = 16*v := by dsimp [v]; ring
            _ ≤ N := Nat.le_ceil _)
    have hx := LogLogJam.Supplement.nonadaptive_transcript_product
      (repeatPOVM P : AdaptiveScheme n N _) ρ (fun _ _ _ => rfl)
    change transcriptLaw _ _ = law at hx
    rw [hx, ENNReal.ofReal_sub _ hδ.le, ENNReal.ofReal_one]
    have he := measure_compl hB.compl (measure_ne_top law _)
    rw [compl_compl, measure_univ] at he
    rw [he]
    exact tsub_le_tsub_left hbad _
end
end AgnGaussTomo

end

section
open scoped BigOperators
open Finset
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.RealRegisters (Hilbert)
namespace AgnGaussTomo.FourierGradient
noncomputable section

variable {n : ℕ}
private abbrev O := Occupation (Fin n)
private def plusOne (i : Fin n) (v : O (n:=n)) := Function.update v i (v i + 1)

private lemma creation_support (f : O (n:=n) → ℂ) (v u : O (n:=n)) (i : Fin n)
    (hf : ∀ x ≠ v, f x = 0) (hu : u ≠ plusOne i v) : create i f u = 0 := by
  by_cases hi : 1 ≤ u i
  · rw [create,if_pos hi,hf]
    · ring
    · intro he
      apply hu
      rw [← he]
      simp [plusOne,Function.update_idem,Nat.sub_add_cancel hi]
  · simp [create, hi]

/-- A finite support for a vacuum tangent vector. Ordered pairs may duplicate
basis states; taking their image retains the quadratic cardinality bound. -/
def chart (n : ℕ) : Finset (O (n:=n)) :=
  insert 0 ((univ.image fun i : Fin n => plusOne i 0) ∪
    (univ.image fun p : Fin n × Fin n => plusOne p.1 (plusOne p.2 0)))

lemma chart_zero (n : ℕ) : 0 ∈ chart n := by simp [chart]

lemma card_chart (n : ℕ) : (chart n).card ≤ 1 + n + n^2 := by
  dsimp only [chart]
  calc _ ≤ #((univ.image fun i : Fin n => plusOne i 0) ∪
           (univ.image fun p : Fin n × Fin n => plusOne p.1 (plusOne p.2 0))) + 1 :=
         card_insert_le _ _
    _ ≤ #((univ : Finset (Fin n)).image fun i => plusOne i 0) +
        #((univ : Finset (Fin n × Fin n)).image fun p => plusOne p.1 (plusOne p.2 0)) + 1 :=
      Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ #((univ : Finset (Fin n))) + #((univ : Finset (Fin n × Fin n))) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add card_image_le card_image_le) _
    _ = _ := by simp; ring

lemma tangent_offchart (h : Pspace n) (u : O (n:=n)) (hu : u ∉ chart n) :
    fderiv ℝ (psi (n:=n)) 0 h u = 0 := by
  classical
  rw [BargmannDerivatives.fderiv_psi_zero_apply, Kop]
  let v : Hilbert (O (n:=n)) := lp.single 2 0 1
  have hv (i : O (n:=n)) (hi : i ≠ 0) : v i = 0 := lp.single_apply_ne _ _ _ hi
  have hlin (i : Fin n) : create i v u = 0 := creation_support _ 0 u i hv (fun he =>
    hu (by simp [chart, he]))
  have hquad (i j : Fin n) : create i (create j v) u = 0 :=
    creation_support _ (plusOne j 0) u i (fun x hx => creation_support _ 0 x j hv hx)
      (fun he => hu (by
        rw [chart, he]
        apply mem_insert_of_mem
        exact mem_union_right _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)))
  change (∑ i, _ * create i v u) + _ * (∑ i, ∑ j, _ * create i (create j v) u) = _
  simp [hlin,hquad]

lemma tangent_zero (h : Pspace n) : fderiv ℝ (psi (n:=n)) 0 h (0 : O (n:=n)) = 0 := by
  rw [BargmannDerivatives.fderiv_psi_zero_apply, Kop]
  simp [create]

lemma enumerate_chart (n : ℕ) : ∃ (D : ℕ) (_ : NeZero D) (e : ZMod D ↪ O (n:=n)),
    D ≤ 1+n+n^2 ∧ e 0 = 0 ∧ Set.range e = (chart n : Set (O (n:=n))) := by
  classical
  let t := chart n
  let D := t.card
  have hD : 0 < D := Finset.card_pos.mpr ⟨0,chart_zero n⟩
  let : NeZero D := ⟨hD.ne'⟩
  let base : ZMod D ≃ t := (ZMod.finEquiv D).toEquiv.symm.trans t.equivFin.symm
  let vacuum : t := ⟨0,chart_zero n⟩
  let F := base.trans (Equiv.swap (base 0) vacuum)
  let e := F.toEmbedding.trans (Function.Embedding.subtype fun i => i ∈ t)
  use D, inferInstance, e, card_chart n
  constructor
  · simp [e,F,vacuum]
  · ext i
    constructor
    · rintro ⟨k,rfl⟩
      exact (F k).property
    · intro hi
      exact ⟨F.symm ⟨i,hi⟩, by simp [e]⟩

end
end AgnGaussTomo.FourierGradient

end

section
open MeasureTheory ProbabilityTheory BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.RealRegisters (Hilbert)
open scoped ENNReal ComplexConjugate BigOperators RealInnerProductSpace

namespace AgnGaussTomo
namespace FourierGradient
noncomputable section

private abbrev F (n : ℕ) := Hilbert (Occupation (Fin n))

/-- The real adjoint transfers a Fock-column recording to the parameter space. -/
private noncomputable def pullback (n : ℕ) : F n →L[ℝ] Pspace n :=
  letI : InnerProductSpace ℝ (F n) := InnerProductSpace.rclikeToReal ℂ _
  (-2:ℝ) • ContinuousLinearMap.adjoint (fderiv ℝ (psi (n:=n)) 0)

private lemma pullback_inner {n : ℕ} (h : Pspace n) (v : F n) :
    inner ℝ h (pullback n v) = -2 * (inner ℂ (fderiv ℝ (psi (n:=n)) 0 h) v).re := by
  let : InnerProductSpace ℝ (F n) := InnerProductSpace.rclikeToReal ℂ _
  let T := fderiv ℝ (psi (n:=n)) 0
  change inner ℝ h ((-2:ℝ) • (ContinuousLinearMap.adjoint T v)) = _
  rw [real_inner_smul_right]
  exact congrArg (fun x : ℝ => -2 * x) (ContinuousLinearMap.adjoint_inner_right T h v)

private lemma pullback_norm {n : ℕ} (v : F n) :
    ‖pullback n v‖ ≤ 2 * ‖fderiv ℝ (psi (n:=n)) 0‖ * ‖v‖ := by
  let w := pullback n v
  let T := fderiv ℝ (psi (n:=n)) 0
  have hp := pullback_inner w v
  change inner ℝ w w = -2 * (inner ℂ (T w) v).re at hp
  rw [real_inner_self_eq_norm_sq] at hp
  have hx : ‖w‖ ^ 2 ≤ 2 * ‖T‖ * ‖v‖ * ‖w‖ := by
    calc ‖w‖^2 = |-2 * (inner ℂ (T w) v).re| := by rw [← hp, abs_of_nonneg (sq_nonneg _)]
      _ = 2 * |(inner ℂ (T w) v).re| := by rw [abs_mul]; norm_num
      _ ≤ 2 * (‖T w‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) (by norm_num)
      _ ≤ 2 * ((‖T‖ * ‖w‖) * ‖v‖) := by gcongr; exact T.le_opNorm _
      _ = _ := by ring
  by_cases hw : ‖w‖ = 0
  · change ‖w‖ ≤ _
    rw [hw]
    positivity
  · rw [sq] at hx
    exact (le_of_mul_le_mul_right hx (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)))

private lemma expectation_gradient {n D : ℕ} [NeZero D] (e : ZMod D ↪ Occupation (Fin n))
    (he0 : e 0 = 0) (herange : Set.range e = (chart n : Set _))
    (P : FockPOVM (Occupation (Fin n)) (Fin 4 × Fin (D+1)))
    (hp : ∀ s k, P.effect {(s,k)} = ((1/4:ℝ):ℂ) • Q e s k)
    (ρ : State (Occupation (Fin n))) :
    (∫ o, pullback n (readout e o) ∂(P.law ρ.coefficients)) = gradient (fobj ρ.coefficients) 0 := by
  classical
  have : IsProbabilityMeasure (P.law ρ.coefficients) := P.law_prob _ ρ.density
  rw [ContinuousLinearMap.integral_comp_comm _ Integrable.of_finite]
  apply ext_inner_left ℝ
  intro h
  rw [pullback_inner, inner_gradient_right, NearVacuumGeometry.fderiv_fobj_vacuum]
  change -2 * (inner ℂ _ _).re = -2 * (inner ℂ _ _).re
  congr 2
  simp only [lp.inner_eq_tsum]
  apply tsum_congr
  intro u
  by_cases hu : u ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hu
    by_cases hi : i = 0
    · simp [hi,he0,tangent_zero]
    · rw [readout_mean e ρ P hp i hi, he0]
      congr 1
      have hv := (NearVacuumGeometry.stateOp_rows ρ (lp.single 2 0 1) (e i)).tsum_eq
      rw [tsum_eq_single 0 (by intro j hj; rw [lp.single_apply_ne _ _ _ hj, mul_zero]),
        lp.single_apply_self, mul_one] at hv
      exact hv
  · rw [herange] at hu
    rw [tangent_offchart h u hu, inner_zero_left, inner_zero_left]

private def emptyScheme : AdaptiveScheme 0 0 (Fin 1 × Fin 1) where
  povm t := Fin.elim0 t
  round _ t := Fin.elim0 t
  round_markov _ t := Fin.elim0 t
  round_born _ _ t := Fin.elim0 t

end
end FourierGradient

open FourierGradient
theorem direct_gradient_estimation : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (κ δ : ℝ), 0 < κ → κ < 1 → 0 < δ → δ < 1 / 2 →
      ∃ (N a b : ℕ) (S : AdaptiveScheme n N (Fin a × Fin b))
        (est : (Fin N → Fin a × Fin b) → Pspace n),
        (N : ℝ) ≤ C * (n : ℝ) ^ 2 / κ ^ 2 * Real.log (2 / δ) ∧
        IsProjectiveScheme S ∧
        ∀ σ : State (Occupation (Fin n)),
          DifferentiableAt ℝ (fobj σ.coefficients) 0 ∧
          Succeeds S σ.coefficients (fun x => ‖est x - gradient (fobj σ.coefficients) 0‖ ≤ κ) δ := by
  classical
  obtain ⟨c,hc⟩ := AgnGaussTomo.lemma_3_11
  let B := max 1 c
  have hB : 1 ≤ B := le_max_left _ _
  have hB0 : 0 < B := by linarith
  use 272 * B^2, by positivity
  intro n κ δ hκ hκ1 hδ hδ1
  have hdiff (ρ : State (Occupation (Fin n))) : DifferentiableAt ℝ (fobj ρ.coefficients) 0 :=
    (NearVacuumGeometry.contDiffAt_fobj ρ 0 (by norm_num) 1).differentiableAt (by norm_num)
  by_cases hn : n=0
  · subst n
    use 0,1,1,emptyScheme,fun _ => 0
    refine ⟨by simp, (fun t => Fin.elim0 t), fun ρ => ⟨hdiff ρ, Set.univ, MeasurableSet.univ, ?_, ?_⟩⟩
    · intro x _
      have h : (gradient (fobj ρ.coefficients) 0 : Pspace 0) = 0 := by
        ext i
        rcases i with ⟨i,k⟩ | ⟨⟨⟨i,j⟩,h⟩,k⟩ <;> exact Fin.elim0 i
      simpa [h] using hκ.le
    · change ENNReal.ofReal (1-δ) ≤ Measure.dirac _ Set.univ
      rw [measure_univ, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  obtain ⟨D,hD,e,hDsize,he0,her⟩ := enumerate_chart n
  have hsqrt : Real.sqrt D ≤ 2*n := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    have hreal : (D:ℝ) ≤ 1+n+n^2 := by exact_mod_cast hDsize
    nlinarith [sq_nonneg (n:ℝ), mul_nonneg (by linarith : 0 ≤ (n:ℝ)-1) (by linarith : 0 ≤ (n:ℝ)+1)]
  obtain ⟨P,hP,hQ⟩ := exists_fourier_fock_povm e
  have hT : ‖fderiv ℝ (psi (n:=n)) 0‖ ≤ B := by
    apply ContinuousLinearMap.opNorm_le_bound _ hB0.le
    intro x
    have hx := (hc n 1 (by decide) 0 (by norm_num)).2 (fun _ => x)
    simp only [iteratedFDeriv_one_apply, pow_one, Nat.factorial_one, Nat.cast_one,
      mul_one, Fin.prod_univ_one] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  let g := fun o => pullback n (readout e o)
  have hR : 1 ≤ 4 * B * n := by nlinarith [mul_le_mul_of_nonneg_right hB (show 0 ≤ (n:ℝ) by positivity)]
  have hbound (o : Fin 4 × Fin (D+1)) : ‖g o‖ ≤ 4 * B * n := by
    refine (pullback_norm _).trans ?_
    calc 2 * ‖fderiv ℝ (psi (n:=n)) 0‖ * ‖readout e o‖ ≤ 2*B*(2*n) := by
           gcongr
           exact (readout_norm e o.1 o.2).trans hsqrt
         _ = _ := by ring
  obtain ⟨N,S,est,hN,hS,hs⟩ := amplify_projective_mean P hP g hR hbound hκ hκ1 hδ hδ1
  use N,4,D+1,S,est
  refine ⟨hN.trans_eq (by ring),hS,fun ρ => ⟨hdiff ρ,?_⟩⟩
  simpa only [g, expectation_gradient e he0 her P hQ ρ] using hs ρ

end AgnGaussTomo

end

open AgnGaussTomo
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

theorem solution : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (κ δ : ℝ), 0 < κ → κ < 1 → 0 < δ → δ < 1 / 2 →
      ∃ (N a b : ℕ) (S : BosonicLearn.AdaptiveScheme n N (Fin a × Fin b))
        (est : (Fin N → Fin a × Fin b) → Pspace n),
        (N : ℝ) ≤ C * (n : ℝ) ^ 2 / κ ^ 2 * Real.log (2 / δ) ∧
        IsProjectiveScheme S ∧
        ∀ σ : State (Occupation (Fin n)),
          DifferentiableAt ℝ (fobj σ.coefficients) 0 ∧
          Succeeds S σ.coefficients (fun x => ‖est x - gradient (fobj σ.coefficients) 0‖ ≤ κ) δ :=
  AgnGaussTomo.direct_gradient_estimation
