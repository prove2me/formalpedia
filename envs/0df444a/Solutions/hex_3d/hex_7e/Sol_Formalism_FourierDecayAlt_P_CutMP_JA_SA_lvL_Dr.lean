-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SA.lvL_Dr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:05:19.998359+00:00
-- url     : https://prove2.me/submissions/0e8afb3a-c351-4c3e-b047-3c6f40f4af43

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_0b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAIsAdj
import Definitions.hex_a0.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpModelAdj
import Theorems.hex_da.hex_4d.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_lvL_c
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
noncomputable section
variable (P : M.Par)
variable {P}
variable {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
include hL
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA
theorem _root_.solution : L.Dr ∈ MSl P := by
  unfold LevelData.Dr
  refine Subalgebra.list_prod_mem _ fun x hx => ?_
  rw [List.mem_ofFn] at hx; obtain ⟨l, rfl⟩ := hx; exact lvL_c hL l
end Formalism.FourierDecayAlt.P.CutMP.JA.SA
