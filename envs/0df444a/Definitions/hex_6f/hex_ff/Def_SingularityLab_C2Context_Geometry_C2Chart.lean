-- Prove2me | Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
-- name    : SingularityLab_C2Context_Geometry_C2Chart
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:08:39.459986+00:00
-- url     : https://prove2.me/theorems/6fffb21f-dd65-5d4c-abf7-d9b59e3a2a76
-- title:
--   Coordinate covariance of the actual C² geodesic equation
-- statement:
--   For a legal C³ coordinate change, the actual Christoffel expressions satisfy the retained derivative and pullback transformation identities. Applying the coordinate change to a solution of the original affine geodesic equation gives the corresponding solution for the pullback metric under the explicit domain hypotheses.
--
--   These are proved compatibility facts used by the global chartwise geodesic construction.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2Chart.lean, retained declarations within lines 40–157. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2Chart.lean#L40-L157. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional derivative along the line `s ↦ x + s • e` (local copy; the frozen smooth layer's
`hasDerivAt_line` is not imported by the `C²` core). -/
theorem hasDerivAt_lineC3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (e : E) :
    HasDerivAt (fun s : ℝ => f (x + s • e)) (fderiv ℝ f x e) 0 := by
  have hl : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)

theorem fderiv_apply_const {L : E → E →L[ℝ] E} {y : E} (hL : DifferentiableAt ℝ L y) (v z : E) :
    fderiv ℝ (fun x => L x v) y z = fderiv ℝ L y z v := by
  rw [(hL.hasFDerivAt.clm_apply (hasFDerivAt_const v y)).fderiv]
  simp

namespace LorentzMetricC2

variable [FiniteDimensional ℝ E] {M : LorentzMetricC2 E}



namespace ChartMapC3

variable (C : M.ChartMapC3) {y : E}

theorem fderiv_chris (hy : y ∈ C.V) (u v : E) :
    fderiv ℝ C.φ y (C.chris y u v) =
      fderiv ℝ (fderiv ℝ C.φ) y u v + M.Γ (C.φ y) (fderiv ℝ C.φ y u) (fderiv ℝ C.φ y v) := by
  simp [chris, (C.invertible y hy).self_apply_inverse]

/-- **Derivative of the pulled-back metric.** -/
theorem fderiv_pullback_g (hy : y ∈ C.V) (z v w : E) :
    fderiv ℝ C.pullback.g y z v w =
      fderiv ℝ M.g (C.φ y) (fderiv ℝ C.φ y z) (fderiv ℝ C.φ y v) (fderiv ℝ C.φ y w) +
        M.g (C.φ y) (fderiv ℝ (fderiv ℝ C.φ) y z v) (fderiv ℝ C.φ y w) +
        M.g (C.φ y) (fderiv ℝ C.φ y v) (fderiv ℝ (fderiv ℝ C.φ) y z w) := by
  have hφd : DifferentiableAt ℝ C.φ y := (C.contDiffAt_φ hy).differentiableAt (by norm_num)
  have hLd : DifferentiableAt ℝ (fderiv ℝ C.φ) y :=
    (C.contDiffAt_fderiv hy).differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ C.pullback.g y :=
    (C.pullback.contDiffAt_g hy).differentiableAt (by norm_num)
  rw [← fderiv_apply₂ hgd v w]
  have dg : HasDerivAt (fun s : ℝ => M.g (C.φ (y + s • z)))
      (fderiv ℝ M.g (C.φ y) (fderiv ℝ C.φ y z)) 0 := by
    have h1 := hasDerivAt_lineC3 hφd z
    have h2 := (M.differentiableAt_g (C.maps y hy)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1
      (by simp)
    exact h2
  have dLv := hasDerivAt_lineC3 (hLd.clm_apply (differentiableAt_const v)) z
  have dLw := hasDerivAt_lineC3 (hLd.clm_apply (differentiableAt_const w)) z
  rw [fderiv_apply_const hLd] at dLv dLw
  have h := (dg.clm_apply dLv).clm_apply dLw
  have h0 := hasDerivAt_lineC3 (hgd.clm_apply (differentiableAt_const v) |>.clm_apply
    (differentiableAt_const w)) z
  have h' : HasDerivAt (fun s : ℝ => C.pullback.g (y + s • z) v w) _ 0 := h
  rw [h0.unique h']
  simp only [_root_.add_apply, zero_smul, add_zero]

/-- **Transformation law of the Levi-Civita connection** (real Koszul connection of `g'`). -/
theorem Γ_pullback (hy : y ∈ C.V) : C.pullback.Γ y = C.chris y := by
  have hx := C.maps y hy
  refine (C.pullback.Γ_unique hy (C.chris y) (fun u v => ?_) (fun z v w => ?_)).symm
  · apply C.Dφ_injective hy
    rw [C.fderiv_chris hy, C.fderiv_chris hy, C.D2φ_symm hy, M.Γ_symm hx]
  · show fderiv ℝ C.pullback.g y z v w = C.pullback.g y (C.chris y z v) w +
      C.pullback.g y v (C.chris y z w)
    rw [C.fderiv_pullback_g hy, C.pullback_g, C.pullback_g, C.fderiv_chris hy,
      C.fderiv_chris hy, M.compat hx]
    simp only [map_add, _root_.add_apply]
    ring

theorem Γ_pullback_apply (hy : y ∈ C.V) (u v : E) :
    fderiv ℝ C.φ y (C.pullback.Γ y u v) =
      fderiv ℝ (fderiv ℝ C.φ) y u v + M.Γ (C.φ y) (fderiv ℝ C.φ y u) (fderiv ℝ C.φ y v) := by
  rw [C.Γ_pullback hy, C.fderiv_chris hy]



/-- **Forward geodesic transfer**: a `g'`-geodesic maps to an `M`-geodesic (no smoothness added). -/
theorem isGeodesic_comp {c : ℝ → E} {I : Set ℝ} (h : C.pullback.IsGeodesic c I) :
    M.IsGeodesic (fun s => C.φ (c s)) I := by
  have hcV : ∀ t ∈ I, c t ∈ C.V := h.mem_U
  have hφd : ∀ t ∈ I, DifferentiableAt ℝ C.φ (c t) := fun t ht =>
    (C.contDiffAt_φ (hcV t ht)).differentiableAt (by norm_num)
  have hd : ∀ t ∈ I, HasDerivAt (fun s => C.φ (c s)) (fderiv ℝ C.φ (c t) (deriv c t)) t :=
    fun t ht => (hφd t ht).hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt t ht)
  have hev : ∀ t ∈ I, deriv (fun s => C.φ (c s)) =ᶠ[𝓝 t]
      fun s => fderiv ℝ C.φ (c s) (deriv c s) := fun t ht =>
    Filter.mem_of_superset (h.isOpen.mem_nhds ht) fun s hs => (hd s hs).deriv
  refine ⟨h.isOpen, h.isPreconnected, h.nonempty, fun t ht => C.maps _ (hcV t ht),
    fun t ht => by rw [(hd t ht).deriv]; exact hd t ht, fun t ht => ?_⟩
  have hLd : DifferentiableAt ℝ (fderiv ℝ C.φ) (c t) :=
    (C.contDiffAt_fderiv (hcV t ht)).differentiableAt (by norm_num)
  have hL : HasDerivAt (fun s => fderiv ℝ C.φ (c s))
      (fderiv ℝ (fderiv ℝ C.φ) (c t) (deriv c t)) t :=
    hLd.hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt t ht)
  have h2 := (hL.clm_apply (h.hasDerivAt_deriv t ht)).congr_of_eventuallyEq (hev t ht)
  rw [(hev t ht).self_of_nhds]
  refine h2.congr_deriv ?_
  rw [map_neg, C.Γ_pullback_apply (hcV t ht)]
  abel









end ChartMapC3

end LorentzMetricC2

end SingularityLab.Geometry


