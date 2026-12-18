-- Prove2me | solution 1 for GlobalTheory.T.theta_along_line_le_integrableOn_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T03:33:00.977825+00:00
-- url     : https://prove2.me/submissions/a750a680-949b-4845-bede-feb787dc72b3

import Mathlib
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineDerivativeDominated
import Definitions.hex_b3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombRSingleNil
import Definitions.hex_af.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineDerivativeDominatedStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_c9.hex_dd.Thm_GlobalTheory_ThK_ZFinDom_dom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.FiniteLevelDerivatives
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), GlobalTheory.ThK.KP → IsTriple B G X om om' →
    ∀ Ψ ∈ GlobalTheory.ThK.PolData B G.M, ∀ γ ∈ Lines σ G.V, ∀ h, ∃ b : UA σ G.V.J → ℝ, IntegrableOn b G.M.dom G.M.μ ∧
      ∀ g ∈ G.M.dom, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ‖theta om Ψ (g * γ (Multiplicative.ofAdd t)) h‖ ≤ b g := by
  first | exact @GlobalTheory.ThK.ZFinDom.dom | exact GlobalTheory.ThK.ZFinDom.dom | (intros; apply GlobalTheory.ThK.ZFinDom.dom <;> assumption)
end _root_.GlobalTheory.T
