-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.tc_up_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:18:40.878252+00:00
-- url     : https://prove2.me/submissions/61293b0b-7e93-4064-805f-e2abaf16cccf

import Definitions.hex_b7.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThConst
import Definitions.hex_c4.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThConstAsm
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC
theorem _root_.solution {P : M.Par} {l : ℕ} {π ρ ρ' : M.Ty P} (h : M.Up P l π ρ) (h' : M.Up P l π ρ') : ρ = ρ' := by
  funext i
  apply Fin.ext
  rw [h i, h' i]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC
