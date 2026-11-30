-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_continuous_conj_d9f653ebea3f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:58.589056+00:00
-- url     : https://prove2.me/submissions/848d888b-c57f-427f-b87c-5d1f4f8d9ac7

import Mathlib
import Definitions.hex_fb.hex_4b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjSpace
import Definitions.hex_44.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ProjTopology
import Definitions.hex_48.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexProjective
import Theorems.hex_11.hex_70.Thm_P2M_GroundTheory_Heights__Heights_CP_conj_mk_28057e60e1b0
import Theorems.hex_f5.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ProjTopology_continuous_iff_987b241a3e2f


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
open MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution : Continuous (conj : CP N → CP N) := by
  apply ProjTopology.continuous_iff.mpr
  have : (conj ∘ Projectivization.mk' ℂ : {w : Fin (N + 1) → ℂ // w ≠ 0} → CP N) =
      Projectivization.mk' ℂ ∘ fun w => ⟨conjVec w.1, conjVec_ne_zero w.2⟩ := by
    funext w
    exact conj_mk w.1 w.2
  rw [this]
  refine ProjTopology.continuous_mk'.comp (Continuous.subtype_mk ?_ _)
  exact continuous_pi fun k => Complex.continuous_conj.comp
    ((continuous_apply k).comp continuous_subtype_val)
end GroundTheory.Heights₂.Heights.CP
