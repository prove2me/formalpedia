-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CanonicalFiltration_exists_isCanonicalFrom_ea1c12b8e0c0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:42:46.52951+00:00
-- url     : https://prove2.me/submissions/ca3d084c-25ec-4ecc-b042-2b01bdfdeadf

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
import Theorems.hex_5d.hex_96.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_exists_relMax_043cb94602ff
import Theorems.hex_6c.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_isCanonicalFrom_cons_df159cd97ce1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.CanonicalFiltration
variable {K : Type} [Field K] [NumberField K] (E : HermitianBundle.{0} K)
namespace GroundTheory.Heights₂.Heights.CanonicalFiltration
theorem _root_.solution (hfin : DegreeBoundedFinite.Statement) (hsub : DegreeSupInf.Statement)
    (F : Submodule (𝓞 K) E.carrier) :
    E.Saturated F → ∃ (m : ℕ) (f : Fin (m + 1) → Submodule (𝓞 K) E.carrier), IsCanonicalFrom E F f := by
  induction F using WellFoundedGT.induction with
  | ind F ih =>
  intro hF
  rcases (le_top : F ≤ ⊤).lt_or_eq with hFt | rfl
  · obtain ⟨G, hFG, hG, hmax, hlarge⟩ := exists_relMax E hfin hsub hF hFt
    obtain ⟨m, g, hg⟩ := ih G hFG hG
    exact ⟨m + 1, _, isCanonicalFrom_cons E hF hFG hmax hlarge hg⟩
  · refine ⟨0, fun _ ↦ ⊤, rfl, rfl, ?_, fun _ ↦ E.saturated_top, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    intro a b hab
    exact absurd (Fin.lt_def.mp hab) (by have := a.isLt; have := b.isLt; omega)
end GroundTheory.Heights₂.Heights.CanonicalFiltration
