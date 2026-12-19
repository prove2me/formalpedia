-- Prove2me | solution 1 for FiniteEnergyPlane.differentiableAt_graphDbarPoint
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T20:59:34.700614+00:00
-- url     : https://prove2.me/submissions/139cad75-baa9-4b57-bd94-64344afc22b5

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Mathlib



/-!
# Differentiability of the graph fibre defect at a point
-/

namespace FiniteEnergyPlane

/-- The graph defect is differentiable at `(0, 0, 0)` for a `C²` chart with invertible derivative. -/
theorem differentiableAt_graphDbarPoint_aux (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1)
    (z b : ℂ) (P : ℂ [×1]→L[ℝ] ℂ) (hΦ : ContDiffAt ℝ 2 Φ (z, b))
    (hD : (fderiv ℝ Φ (z, b)).IsInvertible) (hJt : DifferentiableAt ℝ Jt (Φ (z, b))) :
    DifferentiableAt ℝ (graphDbarPoint Φ Jt) (z, b, P) := by
  have hdΦ : DifferentiableAt ℝ (fderiv ℝ Φ) (z, b) :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hΦd : DifferentiableAt ℝ Φ (z, b) := hΦ.differentiableAt (by norm_num)
  set t₀ : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) := (z, b, P)
  have hσ : DifferentiableAt ℝ (fun t : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) => (t.1, t.2.1)) t₀ := by
    fun_prop
  have h1 : DifferentiableAt ℝ (fun t : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) => fderiv ℝ Φ (t.1, t.2.1)) t₀ :=
    hdΦ.comp t₀ hσ
  have h2 : DifferentiableAt ℝ
      (fun t : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) => (fderiv ℝ Φ (t.1, t.2.1)).inverse) t₀ :=
    by
      have hinv : DifferentiableAt ℝ ContinuousLinearMap.inverse (fderiv ℝ Φ (t₀.1, t₀.2.1)) :=
        (hD.contDiffAt_map_inverse (n := 1)).differentiableAt (by norm_num)
      exact DifferentiableAt.comp (g := ContinuousLinearMap.inverse)
        (f := fun t : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) => fderiv ℝ Φ (t.1, t.2.1)) t₀ hinv h1
  have h3 : DifferentiableAt ℝ (fun t : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) => Jt (Φ (t.1, t.2.1))) t₀ :=
    hJt.comp t₀ (hΦd.comp t₀ hσ)
  set L : (ℂ [×1]→L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
    (continuousMultilinearCurryFin1 ℝ ℂ ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  have hP : DifferentiableAt ℝ (fun t : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) =>
      continuousMultilinearCurryFin1 ℝ ℂ ℂ t.2.2) t₀ := by
    have : DifferentiableAt ℝ (fun t : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) => L t.2.2) t₀ :=
      L.differentiableAt.comp t₀ (by fun_prop)
    exact this
  have h4 : DifferentiableAt ℝ (fun t : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) =>
      ((1 : ℂ), continuousMultilinearCurryFin1 ℝ ℂ ℂ t.2.2 1)) t₀ :=
    (differentiableAt_const _).prodMk (hP.clm_apply (differentiableAt_const _))
  have hv := h1.clm_apply h4
  have hw := h3.clm_apply hv
  have hy := h2.clm_apply hw
  have hfin := hy.snd.sub (hP.clm_apply hy.fst)
  unfold graphDbarPoint
  exact hfin

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1)
    (z b : ℂ) (P : ℂ [×1]→L[ℝ] ℂ) (hΦ : ContDiffAt ℝ 2 Φ (z, b))
    (hD : (fderiv ℝ Φ (z, b)).IsInvertible) (hJt : DifferentiableAt ℝ Jt (Φ (z, b))) :
    DifferentiableAt ℝ (graphDbarPoint Φ Jt) (z, b, P) :=
  differentiableAt_graphDbarPoint_aux Φ Jt z b P hΦ hD hJt
