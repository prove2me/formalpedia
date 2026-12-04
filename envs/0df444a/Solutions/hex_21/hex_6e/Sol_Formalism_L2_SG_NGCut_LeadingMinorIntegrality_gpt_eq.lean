-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.LeadingMinorIntegrality.gpt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:11:45.173595+00:00
-- url     : https://prove2.me/submissions/93d8fd98-e258-4f38-9068-fdc054d35d60

import Mathlib
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves
import Theorems.hex_91.hex_5e.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_lead_cell
import Theorems.hex_71.hex_6d.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_dlast_eq
import Theorems.hex_d0.hex_24.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_dr_eq
import Theorems.hex_c1.hex_ba.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_lead_ZhatOM
import Theorems.hex_43.hex_b9.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_sign_mul_star
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BesselShellMomentBounds Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.L2.SG.RowsConc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.LeadingMinorIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
namespace Formalism.L2.SG.NGCut.LeadingMinorIntegrality
theorem _root_.solution {T T' : ℕ} (F : LFlag (VS D) D.R.rS (T : D.host.E)) (F' : LFlag (VS D) D.R.rS (T' : D.host.E))
    (w : Point D.host.E (D.R.rS + 1)) (h : IsInCell (ZhatOM (ZhatL F F')) w) :
    GPt (T * T') (toPts w) = Gval F F' := by
  have h1 : DlastPt (toPts w) =
      (∏ b : Fin (D.R.rS + 1), (-1 : D.host.E) ^ (D.R.rS - (b : ℕ))) * leadMinorE (ZhatL F F') (D.R.rS + 1) := by
    rw [dlast_eq w, lead_cell _ w h (D.R.rS + 1), lead_ZhatOM _ (D.R.rS + 1) le_rfl]
  have h2 : DrPt (toPts w) =
      (∏ b : Fin D.R.rS, (-1 : D.host.E) ^ (D.R.rS - (b : ℕ))) * leadMinorE (ZhatL F F') D.R.rS := by
    rw [dr_eq w, lead_cell _ w h D.R.rS, lead_ZhatOM _ D.R.rS (Nat.le_succ _)]
  have s1 := sign_mul_star (D := D) (r := D.R.rS) (q := D.R.rS + 1)
  have s2 := sign_mul_star (D := D) (r := D.R.rS) (q := D.R.rS)
  unfold GPt Gval Gflag Dl
  rw [h1, h2, star_mul', star_mul']
  push_cast
  linear_combination (leadMinorE (ZhatL F F') (D.R.rS + 1) * star (leadMinorE (ZhatL F F') (D.R.rS + 1))) * s1 -
    ((T : D.host.E) * T' * (leadMinorE (ZhatL F F') D.R.rS * star (leadMinorE (ZhatL F F') D.R.rS))) * s2
end Formalism.L2.SG.NGCut.LeadingMinorIntegrality
