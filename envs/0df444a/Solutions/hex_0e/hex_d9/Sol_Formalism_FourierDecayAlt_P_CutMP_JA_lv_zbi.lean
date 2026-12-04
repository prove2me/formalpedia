-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.lv_zbi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:38:11.612089+00:00
-- url     : https://prove2.me/submissions/b4c6a5d0-bfd8-486a-91e6-9b7017468720

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_0b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAIsAdj
import Theorems.hex_b3.hex_9a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_sc_memMS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
noncomputable section
variable (P : M.Par)
variable {P}
variable (hτ : 0 ≤ P.TT) {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
include hτ hL
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution : L.ζbi ∈ MSa P := by
  rw [hL.2.2.2.2.2.2.2.2.2.1]; exact sc_memMS P hτ (by simp [DAlg.gens])
end Formalism.FourierDecayAlt.P.CutMP.JA
