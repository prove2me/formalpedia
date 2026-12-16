-- Prove2me | solution 1 for FiniteEnergyPlane.contDiffOn_graphDbarPoint
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-16T10:26:58.292481+00:00
-- url     : https://prove2.me/submissions/3738df31-55f7-48a8-9860-0b42ff8b1892

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart



/-!
# The fibre defect `graphDbarPoint` is smooth where the chart is a smooth local diffeomorphism
-/

namespace FiniteEnergyPlane

open Set Filter Topology
open scoped ContDiff

theorem contDiffOn_graphDbarPoint_aux (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1)
    (U : Set (ℂ × ℂ)) (hU : IsOpen U) (S : Set (V 1)) (hS : IsOpen S)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hbij : ∀ q ∈ U, Function.Bijective (fderiv ℝ Φ q))
    (hmaps : MapsTo Φ U S) (hJt : ContDiffOn ℝ ∞ Jt S) :
    ContDiffOn ℝ ∞ (graphDbarPoint Φ Jt) {q | (q.1, q.2.1) ∈ U} := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  set π : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) → ℂ × ℂ := fun q => (q.1, q.2.1) with hπ
  have hπs : ContDiff ℝ ∞ π := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hq' : π q ∈ U := hq
  have hΦq : ContDiffAt ℝ ∞ Φ (π q) := hΦ.contDiffAt (hU.mem_nhds hq')
  have hDΦ : ContDiffAt ℝ ∞ (fderiv ℝ Φ) (π q) := hΦq.fderiv_right (by simp)
  have hD : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) => fderiv ℝ Φ (q.1, q.2.1)) q :=
    hDΦ.comp q hπs.contDiffAt
  -- the inverse
  obtain ⟨e, he⟩ : ∃ e : (ℂ × ℂ) ≃L[ℝ] V 1, (e : ℂ × ℂ →L[ℝ] V 1) = fderiv ℝ Φ (π q) :=
    ⟨(LinearEquiv.ofBijective (fderiv ℝ Φ (π q) : ℂ × ℂ →ₗ[ℝ] V 1)
      (hbij _ hq')).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
  have hinv : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (fderiv ℝ Φ (π q)) := by
    rw [← he]; exact contDiffAt_map_inverse e
  have hDinv : ContDiffAt ℝ ∞
      (fun q : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) => (fderiv ℝ Φ (q.1, q.2.1)).inverse) q :=
    ContDiffAt.comp (g := ContinuousLinearMap.inverse)
      (f := fun q : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) => fderiv ℝ Φ (q.1, q.2.1)) q hinv hD
  have hJq : ContDiffAt ℝ ∞ Jt (Φ (π q)) := hJt.contDiffAt (hS.mem_nhds (hmaps hq'))
  have hJ : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) => Jt (Φ (q.1, q.2.1))) q :=
    hJq.comp q (hΦq.comp q hπs.contDiffAt)
  have hP : ContDiff ℝ ∞ (fun q : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) =>
      continuousMultilinearCurryFin1 ℝ ℂ ℂ q.2.2) :=
    (continuousMultilinearCurryFin1 ℝ ℂ ℂ).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hP1 : ContDiff ℝ ∞ (fun q : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) =>
      continuousMultilinearCurryFin1 ℝ ℂ ℂ q.2.2 1) :=
    hP.clm_apply contDiff_const
  have hv : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) =>
      ((1 : ℂ), continuousMultilinearCurryFin1 ℝ ℂ ℂ q.2.2 1)) q :=
    (contDiff_const.prodMk hP1).contDiffAt
  have hy : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) =>
      (fderiv ℝ Φ (q.1, q.2.1)).inverse (Jt (Φ (q.1, q.2.1))
        (fderiv ℝ Φ (q.1, q.2.1) ((1 : ℂ), continuousMultilinearCurryFin1 ℝ ℂ ℂ q.2.2 1)))) q :=
    hDinv.clm_apply (hJ.clm_apply (hD.clm_apply hv))
  have h2 := contDiffAt_snd.comp q hy
  have h1 := hP.contDiffAt.clm_apply (contDiffAt_fst.comp q hy)
  exact h2.sub h1

end FiniteEnergyPlane

open FiniteEnergyPlane

open Set
open scoped ContDiff

theorem solution (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1)
    (U : Set (ℂ × ℂ)) (hU : IsOpen U) (S : Set (V 1)) (hS : IsOpen S)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hbij : ∀ q ∈ U, Function.Bijective (fderiv ℝ Φ q))
    (hmaps : MapsTo Φ U S) (hJt : ContDiffOn ℝ ∞ Jt S) :
    ContDiffOn ℝ ∞ (graphDbarPoint Φ Jt) {q | (q.1, q.2.1) ∈ U} :=
  contDiffOn_graphDbarPoint_aux Φ Jt U hU S hS hΦ hbij hmaps hJt
