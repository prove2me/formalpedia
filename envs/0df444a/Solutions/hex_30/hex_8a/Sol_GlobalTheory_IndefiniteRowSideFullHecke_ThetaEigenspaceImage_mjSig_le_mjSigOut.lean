-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ThetaEigenspaceImage.mjSig_le_mjSigOut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:10:19.596547+00:00
-- url     : https://prove2.me/submissions/2c7305b7-d98b-44b4-bb52-3414d87770f2

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalRingCardinality_DataRows
import Definitions.hex_de.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ThetaEigenspaceImage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ThetaEigenspaceImage
open Formalism.BasicNotions Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
namespace GlobalTheory.IndefiniteRowSideFullHecke.ThetaEigenspaceImage
theorem _root_.solution (i : N.Loc) (Sig : List (Part A.CG)) :
    MjSig N A i Sig ≤ MjSigOut N A i Sig := by
  unfold MjSig MjSigOut
  exact biSup_mono fun σ hσ w hw => hσ.2.2 w hw.1
end GlobalTheory.IndefiniteRowSideFullHecke.ThetaEigenspaceImage
