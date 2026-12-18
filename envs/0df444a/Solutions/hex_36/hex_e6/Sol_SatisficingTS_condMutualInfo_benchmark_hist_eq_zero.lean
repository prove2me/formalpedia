-- Prove2me | solution 1 for SatisficingTS.condMutualInfo_benchmark_hist_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T00:44:27.097426+00:00
-- url     : https://prove2.me/submissions/4222d835-5308-4f37-b14f-ab065ff1c7da

import Mathlib
import Definitions.hex_ab.hex_ae.Def_ThompsonTutorial_InfoRatio_mutualInfo
import Definitions.hex_c2.hex_e7.Def_ThompsonTutorial_InfoRatio_condMutualInfo
import Definitions.hex_7d.hex_65.Def_SatisficingTS_IsModel
import Definitions.hex_ea.hex_7c.Def_SatisficingTS_IsBenchmark
import Definitions.hex_0f.hex_e3.Def_SatisficingTS_obs
import Definitions.hex_ee.hex_39.Def_SatisficingTS_hist
open MeasureTheory ProbabilityTheory ThompsonTutorial.InfoRatio
open scoped ENNReal

open scoped ProbabilityTheory
open SatisficingTS InformationTheory
noncomputable section
namespace History

section Model
variable {Ω Θ 𝒲 Ξ 𝒵 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace 𝒲]
    [MeasurableSpace Ξ] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴]
    {P : Measure Ω} {θ : Ω → Θ} {W : ℕ → Ω → 𝒲} {ξ : Ω → Ξ} {g : 𝒜 → Θ → 𝒲 → 𝒴}
    {ψ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) → Ξ → 𝒜} {ζ : Ω → 𝒵} {f : Θ → 𝒵 → 𝒜}

lemma mhist (m : IsModel P θ W ξ g ψ)
    {D : Type*} [MeasurableSpace D] {z : D → Θ} {w : ℕ → D → 𝒲} {x : D → Ξ}
    (hz : Measurable z) (hw : ∀ t, Measurable (w t)) (hx : Measurable x) (n : ℕ) :
    Measurable (hist ψ g z w x n) := by
  suffices ∀ t, Measurable (obs ψ g z w x t) from measurable_pi_lambda _ fun i => this i
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have hp : Measurable (hist ψ g z w x t) := measurable_pi_lambda _ fun i => ih i i.isLt
    have ha := (m.measurable_psi t).comp (hp.prodMk hx)
    conv => arg 1; ext a; rw [obs]
    exact ha.prodMk (m.measurable_g.comp (ha.prodMk (hz.prodMk (hw t))))

lemma indep (m : IsModel P θ W ξ g ψ) (b : IsBenchmark P θ W ξ ζ f) (n : ℕ) :
    IndepFun ζ (fun a => (θ a, hist ψ g θ W ξ n a)) P := by
  let D := Θ × (ℕ → 𝒲) × Ξ
  let z : D → Θ := Prod.fst
  let w : ℕ → D → 𝒲 := fun t d => d.2.1 t
  let x : D → Ξ := fun d => d.2.2
  let d : Ω → D := fun a => (θ a, (fun t => W t a), ξ a)
  have hz : Measurable z := measurable_fst
  have hw : ∀ t, Measurable (w t) := fun t =>
    (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
  have hx : Measurable x := measurable_snd.comp measurable_snd
  have e : (fun a => (θ a, hist ψ g θ W ξ n a)) =
      (fun u => (z u, hist ψ g z w x n u)) ∘ d := by
    funext a
    have eq : ∀ t, obs ψ g θ W ξ t a = obs ψ g z w x t (d a) := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        have h : (fun i : Fin t => obs ψ g θ W ξ i a) =
            (fun i : Fin t => obs ψ g z w x i (d a)) := funext fun i => ih i i.isLt
        conv => lhs; rw [obs, h]
        conv => rhs; rw [obs]
    exact Prod.ext rfl (funext fun i => eq i)
  rw [e]
  exact b.2.2.comp measurable_id (hz.prodMk (mhist m hz hw hx n))
end Model

lemma same {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    (h : ∀ G : X → ℝ≥0∞, Measurable G → ∫⁻ a, G a ∂μ = ∫⁻ a, G a ∂ν) : μ = ν := by
  ext s hs
  simpa [lintegral_indicator hs] using
    h (s.indicator (fun _ => 1)) (measurable_const.indicator hs)

variable {Ω A C B D : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [MeasurableSpace C] [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
  [MeasurableSpace D] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → C}
  {V : Ω → B} {R : Ω → D} {F : C → D → A}

lemma joint (hz : Measurable Z) (hv : Measurable V) (hr : Measurable R)
    (hf : Measurable (fun p : C × D => F p.1 p.2))
    (hi : IndepFun R (fun a => (Z a, V a)) P) :
    P.map (fun a => ((F (Z a) (R a), Z a), V a)) =
      (P.map (fun a => (F (Z a) (R a), Z a))) ⊗ₘ
        (condDistrib V Z P).comap Prod.snd measurable_snd := by
  let L : D × C × B → (A × C) × B := fun p => ((F p.2.1 p.1, p.2.1), p.2.2)
  let M : D × C → A × C := fun p => (F p.2 p.1, p.2)
  have hl : Measurable L :=
    ((hf.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).prodMk
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  have hm : Measurable M := (hf.comp measurable_swap).prodMk measurable_snd
  have h1 := hi.map_prod_eq_prod_map_map hr.aemeasurable (hz.prodMk hv).aemeasurable
  have h2 := (hi.comp measurable_id measurable_fst).map_prod_eq_prod_map_map
    hr.aemeasurable hz.aemeasurable
  change P.map (fun a => (R a, Z a)) = (P.map R).prod (P.map Z) at h2
  change P.map (L ∘ fun a => (R a, Z a, V a)) =
    (P.map (M ∘ fun a => (R a, Z a))) ⊗ₘ _
  rw [← Measure.map_map hl (hr.prodMk (hz.prodMk hv)), h1,
      ← Measure.map_map hm (hr.prodMk hz), h2, ← compProd_map_condDistrib hv.aemeasurable]
  apply same
  intro G hG
  erw [lintegral_map hG hl, lintegral_prod _ (hG.comp hl).aemeasurable,
      Measure.lintegral_compProd hG, lintegral_map _ hm, lintegral_prod]
  · apply lintegral_congr
    intro d
    rw [Measure.lintegral_compProd]
    · rfl
    · exact hG.comp (hl.comp (measurable_const.prodMk measurable_id))
  · exact ((Measurable.lintegral_kernel_prod_right (κ := (condDistrib V Z P).comap (@Prod.snd A C) (by fun_prop)) (f := fun p b => G (p,b)) hG).comp hm).aemeasurable
  · exact Measurable.lintegral_kernel_prod_right hG

lemma zero [StandardBorelSpace A] [Nonempty A] {U : Ω → A}
    (hu : Measurable U) (hz : Measurable Z) (hv : Measurable V)
    (hj : P.map (fun a => ((U a, Z a), V a)) =
      (P.map (fun a => (U a, Z a))) ⊗ₘ
        (condDistrib V Z P).comap Prod.snd measurable_snd) :
    condMutualInfo P U V Z = 0 := by
  let π : (A × C) × B → C × A × B := fun p => (p.1.2,p.1.1,p.2)
  have hp : Measurable π := (measurable_snd.comp measurable_fst).prodMk
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have e : P.map (fun a => (U a,Z a)) = ((P.map Z) ⊗ₘ condDistrib U Z P).map Prod.swap := by
    rw [compProd_map_condDistrib hu.aemeasurable, Measure.map_map measurable_swap (hz.prodMk hu)]
    rfl
  unfold condMutualInfo
  suffices h : P.map (fun a => (Z a, U a, V a)) =
      P.map Z ⊗ₘ (condDistrib U Z P ×ₖ condDistrib V Z P) by rw [h, klDiv_self]
  change P.map (π ∘ fun a => ((U a,Z a), V a)) = _
  rw [← Measure.map_map hp ((hu.prodMk hz).prodMk hv), hj, e]
  apply same
  intro G hG
  rw [lintegral_map hG hp, Measure.lintegral_compProd,
    lintegral_map _ measurable_swap, Measure.lintegral_compProd, Measure.lintegral_compProd hG]
  · apply lintegral_congr
    intro z
    rw [Kernel.prod_apply, lintegral_prod]
    · rfl
    · exact (hG.comp (measurable_const.prodMk measurable_id)).aemeasurable
  · apply Measurable.lintegral_kernel_prod_right (κ :=
      (condDistrib V Z P).comap Prod.fst (by fun_prop))
    exact hG.comp (measurable_fst.comp measurable_fst |>.prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  · apply Measurable.lintegral_kernel_prod_right
    exact hG.comp hp
  · exact hG.comp hp

end History
open History

theorem solution
    {Ω Θ 𝒲 Ξ 𝒵 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace 𝒲]
    [MeasurableSpace Ξ] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Ω → Θ) (W : ℕ → Ω → 𝒲) (ξ : Ω → Ξ) (g : 𝒜 → Θ → 𝒲 → 𝒴)
    (ψ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) → Ξ → 𝒜) (hmodel : IsModel P θ W ξ g ψ)
    (ζ : Ω → 𝒵) (f : Θ → 𝒵 → 𝒜) (hbench : IsBenchmark P θ W ξ ζ f)
    (T : ℕ) :
    condMutualInfo P (fun ω => f (θ ω) (ζ ω)) (hist ψ g θ W ξ (T + 1)) θ = 0 := by
  have hz := hmodel.measurable_theta
  have hv := mhist hmodel hz hmodel.measurable_W hmodel.measurable_xi (T+1)
  have hu := hbench.2.1.comp (hz.prodMk hbench.1)
  have hj := joint (F := f) hz hv hbench.1 hbench.2.1 (indep hmodel hbench (T+1))
  exact History.zero hu hz hv hj

end
