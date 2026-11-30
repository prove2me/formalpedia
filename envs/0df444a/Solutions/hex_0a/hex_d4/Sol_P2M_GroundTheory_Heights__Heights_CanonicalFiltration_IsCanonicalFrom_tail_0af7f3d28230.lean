-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CanonicalFiltration_IsCanonicalFrom_tail_0af7f3d28230
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:08:27.106928+00:00
-- url     : https://prove2.me/submissions/0bc5b9a2-9a38-423e-a73c-b1571a5937a9

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration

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
namespace IsCanonicalFrom
theorem _root_.solution {F : Submodule (𝓞 K) E.carrier} {k : ℕ}
    {g : Fin (k + 2) → Submodule (𝓞 K) E.carrier} (hg : IsCanonicalFrom E F g) :
    IsCanonicalFrom E (g 1) (Fin.tail g) := by
  refine ⟨?_, ?_, hg.strictMono.comp (Fin.strictMono_succ), fun i ↦ hg.saturated _, ?_, ?_⟩
  · show g (Fin.succ 0) = g 1
    rw [Fin.succ_zero_eq_one]
  · show g (Fin.succ (Fin.last k)) = ⊤
    rw [Fin.succ_last]
    exact hg.top
  · intro i H
    show g (Fin.succ (Fin.castSucc i)) < H → H ≤ g (Fin.succ (Fin.succ i)) →
      E.relSlope (g (Fin.succ (Fin.castSucc i))) H ≤
        E.relSlope (g (Fin.succ (Fin.castSucc i))) (g (Fin.succ (Fin.succ i)))
    rw [Fin.succ_castSucc]
    exact hg.semistable i.succ H
  · intro a b hab
    show E.relSlope (g (Fin.succ (Fin.castSucc b))) (g (Fin.succ (Fin.succ b))) <
      E.relSlope (g (Fin.succ (Fin.castSucc a))) (g (Fin.succ (Fin.succ a)))
    rw [Fin.succ_castSucc, Fin.succ_castSucc]
    exact hg.anti (Fin.succ_lt_succ_iff.mpr hab)
end IsCanonicalFrom
end GroundTheory.Heights₂.Heights.CanonicalFiltration
