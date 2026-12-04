-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.family_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:41:07.142615+00:00
-- url     : https://prove2.me/submissions/89359d07-8189-4d5f-8530-ceebceeb0ee7

import Definitions.hex_77.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_DzFamilySmooth
import Definitions.hex_e4.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_BasePointSmoothAndMem
import Theorems.hex_21.hex_8d.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_isOpen_O
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r j : ℕ} {hj : j + 1 ≤ r} {Dm : Set (Q.Mx k r)} {γ : B.Mat k (r - (j + 1))}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
theorem _root_.solution (hX : BasePointSmoothAndMem) (hγ : γ ∈ B.GV k (r - (j + 1))) {F : Q.Mx k r → E}
    (hF : Q.SmoothLev k r 0 Dm F) :
    ContDiffOn ℝ ∞ (fun q : ℂ × (Fin j → Fin j → ℂ) => F (x0 k r j hj (Matrix.of q.2) q.1 γ)) (Om k r j hj Dm γ) := by
  intro q hq
  obtain ⟨hsm, hG⟩ := hX k r j hj γ hγ
  obtain ⟨U', F', hU', hg0, hF', hag⟩ := hF _ ⟨hG q hq.1.1 hq.1.2, hq.2⟩
  have hx : ContDiffWithinAt ℝ ∞ (fun q : ℂ × (Fin j → Fin j → ℂ) => x0 k r j hj (Matrix.of q.2) q.1 γ)
      (Om k r j hj Dm γ) q := (hsm q hq.1).mono Set.inter_subset_left
  have hc := (hF'.contDiffAt (hU'.mem_nhds hg0)).comp_contDiffWithinAt q hx
  refine hc.congr_of_eventuallyEq ?_ (hag _ hg0 (hG q hq.1.1 hq.1.2))
  have hca : ContinuousAt (fun q : ℂ × (Fin j → Fin j → ℂ) => x0 k r j hj (Matrix.of q.2) q.1 γ) q :=
    hsm.continuousOn.continuousAt ((isOpen_O j).mem_nhds hq.1)
  have h1 : (fun q : ℂ × (Fin j → Fin j → ℂ) => x0 k r j hj (Matrix.of q.2) q.1 γ) ⁻¹' U' ∈ nhds q :=
    hca.preimage_mem_nhds (hU'.mem_nhds hg0)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with q' h1' h2'
  exact hag _ h1' (hG q' h2'.1.1 h2'.1.2)
end Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
