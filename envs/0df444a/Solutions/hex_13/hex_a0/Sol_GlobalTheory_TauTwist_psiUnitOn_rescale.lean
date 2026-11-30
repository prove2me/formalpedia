-- Prove2me | solution 1 for GlobalTheory.TauTwist.psiUnitOn_rescale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:26:21.313218+00:00
-- url     : https://prove2.me/submissions/418e29c8-fb81-40c6-b74a-4ceddf3c9925

import Mathlib
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_38.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsHomDivMulRefine
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_TauTwist_IsScalarForm_mul
import Theorems.hex_b1.hex_56.Thm_GlobalTheory_TauTwist_unitAt_spMap
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TauTwist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusExt
variable {R : Type} [CommRing R] [IsDomain R]
variable {O : Type} [CommRing O] [StarRing O]
variable {D : DegPre R}
namespace GlobalTheory.TauTwist
theorem _root_.solution (q : D.X → (FractionRing R)ˣ) {χ : D.X} (u : Rˣ)
    (hu : q χ = Units.map (algebraMap R (FractionRing R)).toMonoidHom u) {U : Set (Sp R)} (h : PsiUnitOn D χ U) :
    PsiUnitOn (rescale D q) χ U := by
  intro j V hV hU hc hle
  obtain ⟨r, hr, e⟩ := h j V hV hU hc hle
  refine ⟨(res (le_top : V ≤ ⊤) (unitOn u)).val * r, (Units.isUnit _).mul hr, ?_⟩
  rw [map_mul, e]
  refine Eq.trans (congrArg₂ (· * ·) ?_ rfl) (map_mul _ (res le_top (unitOn (q χ))).val ((D.psi χ).s j).val).symm
  refine fn_ext fun y hy => ?_
  refine (gs_pull (𝟙 _) (jK R) y V hy _).trans ((gs_unit _ y V hy _).trans (Eq.trans ?_
    ((gs_res (𝟙 _) y hle hy _).trans (gs_unit _ y _ (hle hy) _)).symm))
  refine congrArg Units.val ((gm_res _ y le_top hy _).trans (Eq.trans ?_ (gm_res _ y le_top (hle hy) _).symm))
  rw [hu]
  exact unitAt_spMap (𝟙 _) (algebraMap R (FractionRing R)) y u
end GlobalTheory.TauTwist
