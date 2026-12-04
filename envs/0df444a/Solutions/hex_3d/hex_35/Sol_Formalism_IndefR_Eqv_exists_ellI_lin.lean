-- Prove2me | solution 1 for Formalism.IndefR.Eqv.exists_ellI_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:17:55.62376+00:00
-- url     : https://prove2.me/submissions/6397c5c3-3dfa-4e10-85f2-b5c5f889abdb

import Definitions.hex_fb.hex_8c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedContinuous
import Definitions.hex_0f.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IterPLin
import Theorems.hex_3f.hex_98.Thm_Formalism_IndefR_Eqv_exists_int_lin
import Theorems.hex_db.hex_31.Thm_Formalism_IndefR_Eqv_covolM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Eqv
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) (S T : HSp D) {r : ℕ}
    (C : Matrix (Fin T.rank) (Fin r) D.host.E) (μ : Measure (Mx D r S.rank)) [μ.IsAddHaarMeasure]
    (𝓕 : Set (Mx D r S.rank)) (h𝓕 : IsAddFundamentalDomain (ratMx D r S.rank) 𝓕 μ) :
    ∃ ℓ : (WO S T → ℂ) →ₗ[ℂ] ℂ, (∀ f, IsThetaFunO ψ S T f → ℓ f = ellI S T C μ 𝓕 f) ∧
      ∀ F, IsThetaFunO ψ S T F → ∀ B : ℝ, (∀ w, ‖F w‖ ≤ B) → ‖ℓ F‖ ≤ (μ 𝓕).toReal * B :=
  exists_int_lin hψ (embI S T C) (by unfold embI; exact continuous_const.matrix_mul continuous_id)
    (covolM r S.rank μ 𝓕 h𝓕).1
end Formalism.IndefR.Eqv
