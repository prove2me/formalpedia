-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.InvEigA.mw_XA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:28:39.76623+00:00
-- url     : https://prove2.me/submissions/b43ea327-4142-4c3c-8bd5-791f52ed5715

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
import Definitions.hex_d2.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEigA
import Theorems.hex_f8.hex_3b.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEigA_m_colA
import Theorems.hex_e9.hex_54.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEigA_mw_colXA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.InvEigA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ}
variable {z' : Fin (2 * r + k + 1) → ℂ} {w m : B.Mat k r}
namespace Formalism.FourierDecayAlt.P.CutMP.InvEigA
theorem _root_.solution (hw : w ∈ UWset k r z') (hm : m ∈ Nset k r) (i q : Fin (2 * r + k + 1)) (hi : r ≤ i.val)
    (hq : q.val < r) : (m * w) i q = 0 := by
  rw [mw_colXA hw i q hq, m_colA hm q i hq (by omega), if_neg]
  intro h; subst h; omega
end Formalism.FourierDecayAlt.P.CutMP.InvEigA
