-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.SCoD.rel_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:04:18.518181+00:00
-- url     : https://prove2.me/submissions/94adc1d5-59e0-4c7a-9c95-4e178b5feebb

import Definitions.hex_f2.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfC
import Definitions.hex_a1.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfD
import Theorems.hex_d5.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoD_zero_of_dense
import Theorems.hex_8f.hex_3f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoA_hasFDerivAt_eval__a86f7ea82372
import Theorems.hex_82.hex_9a.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoC_eval_Hom_comp_1ded22bf355f
import Theorems.hex_f7.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoA_exists_rel
import Theorems.hex_0b.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoC_deriv_rel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.SCoD
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.AR.Up.SCoA ReciprocityTheory.ChartRestriction.G.AR.Up.SCoC
noncomputable section
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
  {Fr : Type*} [NormedAddCommGroup Fr] [NormedSpace ℂ Fr]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.SCoD
theorem _root_.solution {ιB : Type} [Fintype ιB] (sg : K →+* ℂ) {U Gen : Set Fr} (hU : IsOpen U)
    (hUG : U ⊆ closure Gen) (pt : Fr → Ω →+* ℂ) (hpt : ∀ y ∈ Gen, (pt y).comp (algebraMap K Ω) = sg)
    (vb : ιB → Fr → ℂ) (vj : Fr → ℂ) (hvb : ∀ b, ∀ y ∈ U, DifferentiableAt ℂ (vb b) y)
    (hvj : ∀ y ∈ U, DifferentiableAt ℂ vj y) (yB : ιB → Ω) (a : Ω)
    (hGb : ∀ y ∈ Gen ∩ U, ∀ b, vb b y = pt y (yB b)) (hGa : ∀ y ∈ Gen ∩ U, vj y = pt y a)
    (hy : AlgebraicIndependent K yB) (ha : IsAlgebraic (Algebra.adjoin K (Set.range yB)) a)
    (c : V → Fr) (hc : Differentiable ℂ c) (x : Fr) (hc0 : c 0 = x) (hx : x ∈ Gen ∩ U) :
    ∃ co : ιB → Ω, fderiv ℂ (fun z => vj (c z)) 0 =
      ∑ b, pt x (co b) • fderiv ℂ (fun z => vb b (c z)) 0 := by
  obtain ⟨P, hP, hP'⟩ := exists_rel hy ha
  refine ⟨coef yB a P, ?_⟩
  set F : Fr → ℂ := fun y => P.eval₂ (eval₂Hom sg (fun b => vb b y)) (vj y) with hFdef
  have hFcont : ContinuousOn F U := fun y hyU =>
    (hasFDerivAt_eval₂ sg P (h := fun y b => vb b y) (fun b => (hvb b y hyU).hasFDerivAt)
      (hvj y hyU).hasFDerivAt).continuousAt.continuousWithinAt
  have hF0 : ∀ y ∈ Gen ∩ U, F y = 0 := by
    intro y hyGU
    have hb : (fun b => vb b y) = pt y ∘ yB := funext (hGb y hyGU)
    show P.eval₂ (eval₂Hom sg (fun b => vb b y)) (vj y) = 0
    rw [hb, hGa y hyGU, ← hpt y hyGU.1, eval₂Hom_comp, ← Polynomial.hom_eval₂, hP, map_zero]
  have hFU := zero_of_dense hU hUG hFcont hF0
  have hev : ∀ᶠ z in 𝓝 (0 : V), c z ∈ U :=
    hc.continuous.continuousAt.preimage_mem_nhds (by rw [hc0]; exact hU.mem_nhds hx.2)
  have hxU : c 0 ∈ U := by rw [hc0]; exact hx.2
  refine deriv_rel (pt x) P hP' (h := fun z b => vb b (c z)) (g := fun z => vj (c z))
    (fun b => ((hvb b (c 0) hxU).comp 0 (hc 0)).hasFDerivAt)
    ((hvj (c 0) hxU).comp 0 (hc 0)).hasFDerivAt ?_ ?_ ?_
  · funext b; show vb b (c 0) = pt x (yB b); rw [hc0]; exact hGb x hx b
  · show vj (c 0) = pt x a; rw [hc0]; exact hGa x hx
  · rw [hpt x hx.1]
    exact hev.mono fun z hz => hFU (c z) hz
end ReciprocityTheory.ChartRestriction.G.AR.Up.SCoD
