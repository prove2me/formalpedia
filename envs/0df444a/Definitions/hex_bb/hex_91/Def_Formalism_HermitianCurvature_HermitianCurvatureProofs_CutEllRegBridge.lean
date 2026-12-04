-- Prove2me | Definitions.hex_bb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEllRegBridge
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEllRegBridge
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:02:38.131678+00:00
-- url     : https://prove2.me/theorems/bb91750d-72d4-5c66-9979-0d4eca0d90ce
-- title:
--   Cut Ell Reg Bridge
-- statement:
--   Definitions and structural lemmas for Cut Ell Reg Bridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEllRegBridge.lean

import Definitions.hex_af.hex_22.Def_Formalism_UnipotentAdelicQuotients_EllReg
import Definitions.hex_ff.hex_ae.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferSmoothOfRegularity
import Theorems.hex_3c.hex_10.Thm_Formalism_FourierDecayAlt_P_Mx3_ord
import Theorems.hex_48.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx4_ord
import Theorems.hex_e7.hex_2a.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_bridge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
open MeasureTheory
open scoped ContDiff
def EllRegBridge : Prop := ZetaZeros.D.EllReg.Internal → EllRegW
section bridge
variable {d : ℕ}
noncomputable abbrev brT (d : ℕ) : ZetaZeros.D.EllReg.E d ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
noncomputable def brSys {ι : Type} (P : ι → SOp d) : ZetaZeros.D.EllReg.Sys d ι where
  ord i := (P i).ord
  a i n w := if h : n < (P i).ord + 1 then (P i).a ⟨n, h⟩ w ∘ brT d else 0
end bridge
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity


