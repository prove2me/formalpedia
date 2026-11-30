-- Prove2me | Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
-- name    : SeveralComplexVariables_LocallyUniform
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T02:18:20.550421+00:00
-- url     : https://prove2.me/theorems/838ca51b-77d7-48e5-b971-7a48dfec2f10
-- title:
--   Locally Uniform
-- statement:
--   Definitions and structural lemmas for Locally Uniform, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyUniform.lean

module
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Theorems.hex_45.hex_9c.Thm_DifferentiableOn_analyticOnNhd_pi
public import Theorems.hex_d1.hex_45.Thm_SeveralComplexVariables_analyticOnNhd_pi_of_analyticOnNhd_update
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_7e.hex_91.Thm_SeveralComplexVariables_norm_partialDeriv_le
public import Theorems.hex_ea.hex_2b.Thm_SeveralComplexVariables_partialDeriv_sub
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii


set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open Filter Set
open scoped Classical
variable {ι κ F : Type*} [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
theorem TendstoLocallyUniformlyOn.analyticOnNhd_pi
    {U : Set (ι → ℂ)} {l : Filter κ} [l.NeBot]
    {f : κ → (ι → ℂ) → F} {g : (ι → ℂ) → F}
    (hlim : TendstoLocallyUniformlyOn f g l U)
    (hf : ∀ᶠ n in l, AnalyticOnNhd ℂ (f n) U) (hU : IsOpen U) :
    AnalyticOnNhd ℂ g U := by
  have hg : ContinuousOn g U :=
    hlim.continuousOn (hf.frequently.mono fun _ hn => hn.continuousOn)
  apply SeveralComplexVariables.analyticOnNhd_pi_of_analyticOnNhd_update hU hg
  intro z hz i
  let update : ℂ → (ι → ℂ) := fun w ↦ Function.update z i w
  let V : Set ℂ := update ⁻¹' U
  have hupdate : Continuous update := by
    dsimp only [update]
    fun_prop
  have hupdate_diff : Differentiable ℂ update :=
    fun w => (hasDerivAt_update z i w).differentiableAt
  have hV : IsOpen V := hU.preimage hupdate
  have hmap : Set.MapsTo update V U := fun _ hw ↦ hw
  have hlim' : TendstoLocallyUniformlyOn
      (fun n ↦ f n ∘ update) (g ∘ update) l V :=
    hlim.comp update hmap hupdate.continuousOn
  have hfdiff : ∀ᶠ n in l, DifferentiableOn ℂ (f n ∘ update) V := by
    filter_upwards [hf] with n hn
    intro w hw
    exact (((hn.differentiableOn _ hw).differentiableAt
      (hU.mem_nhds (hmap hw))).comp w hupdate_diff.differentiableAt).differentiableWithinAt
  exact (hlim'.differentiableOn hfdiff hV).analyticAt
    (hV.mem_nhds (show update (z i) ∈ U by simpa [update] using hz))
theorem HasSumLocallyUniformlyOn.analyticOnNhd_pi
    {U : Set (ι → ℂ)} {f : κ → (ι → ℂ) → F} {g : (ι → ℂ) → F}
    (hsum : HasSumLocallyUniformlyOn f g U)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) U) (hU : IsOpen U) :
    AnalyticOnNhd ℂ g U := by
  apply TendstoLocallyUniformlyOn.analyticOnNhd_pi hsum _ hU
  filter_upwards with s
  exact Finset.analyticOnNhd_fun_sum s fun n _ ↦ hf n
theorem TendstoLocallyUniformlyOn.partialDeriv
    {U : Set (ι → ℂ)} {l : Filter κ} [l.NeBot]
    {f : κ → (ι → ℂ) → F} {g : (ι → ℂ) → F}
    (hlim : TendstoLocallyUniformlyOn f g l U)
    (hf : ∀ᶠ n in l, AnalyticOnNhd ℂ (f n) U) (hU : IsOpen U) (i : ι) :
    TendstoLocallyUniformlyOn (fun n => SeveralComplexVariables.partialDeriv i (f n))
      (SeveralComplexVariables.partialDeriv i g) l U := by
  have hg := hlim.analyticOnNhd_pi hf hU
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open hU hKU
  have hc := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim
    (Metric.cthickening δ K) hKδ hK.cthickening
  rw [Metric.tendstoUniformlyOn_iff] at hc ⊢
  intro ε hε
  filter_upwards [hf, hc (ε * δ / 2) (by positivity)] with n hn hbound z hz
  have hball : Metric.closedBall z δ ⊆ Metric.cthickening δ K :=
    Metric.closedBall_subset_cthickening hz δ
  have hnorm := SeveralComplexVariables.norm_partialDeriv_le (hg.sub hn) i hδ
    (hball.trans hKδ) (M := ε * δ / 2) (fun w hw => by
      exact le_of_lt (by simpa [dist_eq_norm] using hbound w (hball hw)))
  rw [SeveralComplexVariables.partialDeriv_sub (hg z (hKU hz)).differentiableAt
    (hn z (hKU hz)).differentiableAt i] at hnorm
  rw [dist_eq_norm]
  exact hnorm.trans_lt ((div_lt_iff₀ hδ).mpr (by nlinarith [mul_pos hε hδ]))
theorem TendstoLocallyUniformlyOn.iteratedPartialDeriv
    {U : Set (ι → ℂ)} {l : Filter κ} [l.NeBot]
    {f : κ → (ι → ℂ) → F} {g : (ι → ℂ) → F}
    (hlim : TendstoLocallyUniformlyOn f g l U)
    (hf : ∀ᶠ n in l, AnalyticOnNhd ℂ (f n) U) (hU : IsOpen U) (is : List ι) :
    TendstoLocallyUniformlyOn (fun n => SeveralComplexVariables.iteratedPartialDeriv is (f n))
      (SeveralComplexVariables.iteratedPartialDeriv is g) l U := by
  induction is with
  | nil => exact hlim
  | cons i is ih =>
      exact ih.partialDeriv (hf.mono fun n hn => hn.iteratedPartialDeriv hU is) hU i
section FiniteDimensional
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
end FiniteDimensional
end


