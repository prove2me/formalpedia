-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC.DT.frame_family_middle_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:00:13.753154+00:00
-- url     : https://prove2.me/submissions/d7d02638-4868-40e5-babd-1d2c6716360e

import Definitions.hex_77.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDatumTransitPt
import Definitions.hex_8b.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDtrSGen
import Definitions.hex_7c.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDtrSIo
import Definitions.hex_c4.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDatumTransitExists
import Theorems.hex_36.hex_3c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_MC_DT_fam_in
import Theorems.hex_f9.hex_de.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_MC_DT_three_part_frame_middle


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC.DT
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC.DT
theorem _root_.solution {v0 zz : Fin (2 * r + k + 1) → ℂ} {F : Fin (k - 1) → Fin (2 * r + k + 1) → ℂ}
    {i : Fin (2 * r + k + 1)} (hi : r + 1 ≤ i.val ∧ i.val < r + k) :
    fam k r (mk3 k v0 F zz) i = F ⟨i.val - r - 1, by omega⟩ := by
  rw [fam_in (by omega), three_part_frame_middle (by show i.val - r ≠ 0; omega) (by show i.val - r ≠ k; omega)]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC.DT
