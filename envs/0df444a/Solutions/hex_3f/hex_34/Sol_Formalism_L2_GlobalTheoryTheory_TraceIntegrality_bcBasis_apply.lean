-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.bcBasis_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:59:22.87564+00:00
-- url     : https://prove2.me/submissions/14f4c4fd-4aca-4c27-9462-bcabdcaa72c6

import Definitions.hex_06.hex_1c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_LowerSlopeInequalityFamily
import Definitions.hex_a2.hex_53.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BcBasisApply
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} (CV : ColVal D u)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (c : (D.mem u).C.cls 0) (τ : D.what₂.Tau) (i : Fin (D.sp.X 0).rank) :
    bcBasis CV c τ i = CV.bc c τ ((D.sp.X 0).frame i) := by
  unfold bcBasis
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
