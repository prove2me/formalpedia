-- Prove2me | solution 1 for Formalism.L2.G.Pend.subD_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:17:24.844896+00:00
-- url     : https://prove2.me/submissions/cfe35b99-485a-414c-b627-a3eaf0734a6c

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
namespace Formalism.L2.G.Pend
theorem _root_.solution (j : ℕ) (x : Σ v : Fin (X.Fl.Pj j).nV,
    Fin ((X.Fl.Pj j).n' v) × (Fin ((X.Fl.Pj j).m + 1) × Fin ((X.Fl.Pj j).m + 1))) :
    subD X Kc j (MvPolynomial.X x) =
      ySub X Kc j (idxJ X j x).1 (idxJ X j x).2.1 (idxJ X j x).2.2.1 (idxJ X j x).2.2.2 := by
  unfold subD
  rw [MvPolynomial.aeval_X]
end Formalism.L2.G.Pend
