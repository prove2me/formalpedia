-- Prove2me | Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
-- name    : SingularityLab_C2Context_Geometry_C2ChartDefs
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:06:55.340756+00:00
-- url     : https://prove2.me/theorems/40ca085a-e627-54ce-8e73-660237542d4a
-- title:
--   C³ coordinate changes and pullback C² metrics
-- statement:
--   A legal coordinate-change object retains its open source domain, its C³ map, its domain-mapping condition and its invertible differential. The pullback bilinear metric and associated Christoffel expression are constructed from that map and the same underlying metric. Its retained evaluation identity is
--   $$ (\phi^*g)_x(u,v)=g_{\phi(x)}(D\phi_xu,D\phi_xv). $$
--
--   The included structural proofs establish the required Lorentz signature and C² regularity, so the pullback is an actual C² metric object with its original domain restrictions.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2ChartDefs.lean, retained declarations within lines 39–146. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2ChartDefs.lean#L39-L146. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace LorentzMetricC2

/-- A `C³` local coordinate map into the domain of the `C²` metric `M`.  Only the open domain,
the map, its `C³` regularity on the domain, the inclusion of the image, and the pointwise
invertibility of the derivative are data. -/
structure ChartMapC3 (M : LorentzMetricC2 E) where
  /-- the domain of the new coordinates -/
  V : Set E
  isOpen_V : IsOpen V
  /-- the coordinate map -/
  φ : E → E
  /-- exactly `C³` regularity on `V` -/
  c3 : ContDiffOn ℝ 3 φ V
  maps : ∀ y ∈ V, φ y ∈ M.U
  invertible : ∀ y ∈ V, (fderiv ℝ φ y).IsInvertible

namespace ChartMapC3

/-- Pulled-back bilinear form `B(Lu, Lv)` (pure algebra). -/
noncomputable def pullForm (B : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((compL ℝ E E ℝ).flip L) ∘L B ∘L L

@[simp] theorem pullForm_apply (B : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] E) (u v : E) :
    pullForm B L u v = B (L u) (L v) := rfl

theorem isLorentzian_pullForm {B : E →L[ℝ] E →L[ℝ] ℝ} {L : E →L[ℝ] E} (hB : IsLorentzian B)
    (hL : L.IsInvertible) : IsLorentzian (pullForm B L) := by
  obtain ⟨e₀, he₀, hpos⟩ := hB.2
  refine ⟨fun u v => by simp [hB.symm], L.inverse e₀, ?_, fun w hw hw0 => ?_⟩
  · simp [hL.self_apply_inverse, he₀]
  · simp only [pullForm_apply, hL.self_apply_inverse] at hw ⊢
    exact hpos _ hw fun h => hw0 (hL.injective (by rw [h, map_zero]))

variable {M : LorentzMetricC2 E} (C : M.ChartMapC3) {y : E}

theorem contDiffAt_φ (hy : y ∈ C.V) : ContDiffAt ℝ 3 C.φ y :=
  C.c3.contDiffAt (C.isOpen_V.mem_nhds hy)



/-- `Dφ` is `C²` near every point of `V`. -/
theorem contDiffAt_fderiv (hy : y ∈ C.V) : ContDiffAt ℝ 2 (fderiv ℝ C.φ) y :=
  (C.contDiffAt_φ hy).fderiv_right (by norm_num)









theorem Dφ_injective (hy : y ∈ C.V) : Function.Injective (fderiv ℝ C.φ y) :=
  (C.invertible y hy).injective

/-- `D²φ` is symmetric (`φ ∈ C³ ⊆ C²`). -/
theorem D2φ_symm (hy : y ∈ C.V) (u v : E) :
    fderiv ℝ (fderiv ℝ C.φ) y u v = fderiv ℝ (fderiv ℝ C.φ) y v u :=
  (C.contDiffAt_φ hy).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; norm_num) u v



/-- The actual pulled-back field is `C²` near every point of `V` (`g ∈ C²`, `Dφ ∈ C²`). -/
theorem contDiffAt_pullForm (hy : y ∈ C.V) :
    ContDiffAt ℝ 2 (fun z => pullForm (M.g (C.φ z)) (fderiv ℝ C.φ z)) y := by
  have hL := C.contDiffAt_fderiv hy
  have hg : ContDiffAt ℝ 2 (fun z => M.g (C.φ z)) y :=
    (M.contDiffAt_g (C.maps y hy)).comp y ((C.contDiffAt_φ hy).of_le (by norm_num))
  have h1 : ContDiffAt ℝ 2 (fun z => (compL ℝ E E ℝ).flip (fderiv ℝ C.φ z)) y := by
    have hc : ContDiff ℝ 2 ((compL ℝ E E ℝ).flip) := ContinuousLinearMap.contDiff _
    exact hc.contDiffAt.comp y hL
  exact (h1.clm_comp hg).clm_comp hL

/-- The actual pulled-back field is `C²` on `V`. -/
theorem contDiffOn_pullForm :
    ContDiffOn ℝ 2 (fun z => pullForm (M.g (C.φ z)) (fderiv ℝ C.φ z)) C.V :=
  fun _ hy => (C.contDiffAt_pullForm hy).contDiffWithinAt

/-- **The pulled-back `C²` Lorentz metric** `g'(y)(u,v) = g(φ y)(Dφ_y u, Dφ_y v)` on `U' = V`. -/
noncomputable def pullback : LorentzMetricC2 E where
  U := C.V
  isOpen_U := C.isOpen_V
  g := fun y => pullForm (M.g (C.φ y)) (fderiv ℝ C.φ y)
  c2 := C.contDiffOn_pullForm
  lorentz := fun y hy => isLorentzian_pullForm (M.lorentz _ (C.maps y hy)) (C.invertible y hy)



@[simp] theorem pullback_g (y u v : E) :
    C.pullback.g y u v = M.g (C.φ y) (fderiv ℝ C.φ y u) (fderiv ℝ C.φ y v) := rfl

variable [FiniteDimensional ℝ E]

/-- Transparent candidate `Dφ⁻¹ (D²φ(u,v) + Γ(φ y)(Dφ u, Dφ v))` for the pulled-back Christoffel
map (proved equal to the constructed one in `C2Chart.Γ_pullback`). -/
noncomputable def chris (y : E) : E →L[ℝ] E →L[ℝ] E :=
  compL ℝ E E E (fderiv ℝ C.φ y).inverse ∘L
    (fderiv ℝ (fderiv ℝ C.φ) y + (M.Γ (C.φ y)).bilinearComp (fderiv ℝ C.φ y) (fderiv ℝ C.φ y))



end ChartMapC3

end LorentzMetricC2

end SingularityLab.Geometry


