-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.towC_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:56:49.264936+00:00
-- url     : https://prove2.me/submissions/a6f8245c-fc3f-458d-971a-80cd80be3344

import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Definitions.hex_7e.hex_71.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCP
import Theorems.hex_c6.hex_ba.Thm_Formalism_L2_Fam_ThC_towC_rec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.Inhab Formalism.BasicNotions.Examples₂
variable {D : D7}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (h : SpSig D) (t j : ℕ) (hj : j ≤ D.R.m) : ((towC D t).Xs j).IsPosDef ∧
    ∀ τ, ((towC D t).Ys j).sig τ = (D.R.r + j * t - (D.R.m - j) / 2, (D.R.m - j) / 2) := by
  by_cases e : t = D.R.t
  · subst e
    rw [towC_rec]
    exact h j hj
  · unfold towC
    rw [dif_neg e]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
end Formalism.L2.Fam.ThC
