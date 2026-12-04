-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.StepB.nhds_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:42:50.232865+00:00
-- url     : https://prove2.me/submissions/fcfb4705-444f-4a1c-9943-65dc490abc38

import Definitions.hex_1f.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepBRules
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Definitions.hex_dd.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasDerivAtNormPow
import Definitions.hex_c8.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepB
import Theorems.hex_ec.hex_f1.Thm_Formalism_FourierDecayAlt_P_CutMP_StepB_cell_mem
import Theorems.hex_68.hex_41.Thm_Formalism_FourierDecayAlt_P_CutMP_StepB_cell_cd
import Theorems.hex_54.hex_40.Thm_Formalism_FourierDecayAlt_P_Qx3_isOpen_OmX
import Theorems.hex_35.hex_73.Thm_Formalism_QuantumDeterminants_isOpen_OmX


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.StepB
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open scoped ContDiff
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Mx k r)} (hD : IsOpen D)
include hD
namespace Formalism.FourierDecayAlt.P.CutMP.StepB
theorem _root_.solution {c : Fin r → ℂ} (hc : c ∈ OmX r) {g : Mx k r} (hg : g ∈ Glev k r (Fin.last r))
    (hcD : wCell k r (Fin.last r) c * g ∈ D) :
    ∀ᶠ c' in nhds c, c' ∈ OmX r ∧ wCell k r (Fin.last r) c' * g ∈ Glev k r 0 ∩ D := by
  have hwc : ContinuousAt (fun c' : Fin r → ℂ => wCell k r (Fin.last r) c' * g) c :=
    (cell_cd (g := g)).continuousOn.continuousAt ((Formalism.FourierDecayAlt.P.Qx3.isOpen_OmX r).mem_nhds hc)
  filter_upwards [(Formalism.FourierDecayAlt.P.Qx3.isOpen_OmX r).mem_nhds hc, hwc.preimage_mem_nhds (hD.mem_nhds hcD)] with c' h1 h2
  exact ⟨h1, cell_mem h1 hg, h2⟩
end Formalism.FourierDecayAlt.P.CutMP.StepB
