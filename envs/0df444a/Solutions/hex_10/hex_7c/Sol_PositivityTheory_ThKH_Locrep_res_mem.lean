-- Prove2me | solution 1 for PositivityTheory.ThKH.Locrep.res_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:33:37.966543+00:00
-- url     : https://prove2.me/submissions/4f6dc255-1aad-444b-9043-a383147e96c7

import Definitions.hex_5e.hex_62.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocrepSB
import Definitions.hex_7b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchrodingerTensorEqLocalOfSupportedAt
import Definitions.hex_4c.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_WeilRepresentationThetaEquivariance
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_bc.hex_eb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocrepAd
import Theorems.hex_dc.hex_b5.Thm_PositivityTheory_ThKH_Locrep_evA_inA
import Theorems.hex_10.hex_ba.Thm_PositivityTheory_ThKH_Locrep_schA_le
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_ab.hex_e5.Thm_PositivityTheory_ThKH_Locrep_ev_put
import Theorems.hex_77.hex_13.Thm_PositivityTheory_ThKH_Locrep_put_put


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Locrep
open scoped Matrix
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.EmbChart (atPlace evFin_atPlace atPlace_mul_right)
variable {F : Type} [Field F] [NumberField F] {κ : Type} (v : Pl F)
variable [Fintype κ]
namespace PositivityTheory.ThKH.Locrep
theorem _root_.solution (x₀ : κ → AF F) {Φ : (κ → AF F) → ℂ} (hΦ : Φ ∈ schA F κ) : res v x₀ Φ ∈ SB _ := by
  refine schA_le v ((SB _).comap (res v x₀)) (fun φ hφ y Ψ _ => ?_) hΦ
  have : res v x₀ (PA v φ y Ψ) = Ψ (putA v x₀ y) • φ := by
    funext z
    change φ (evA κ v (putA v x₀ z)) * Ψ (putA v (putA v x₀ z) y) = _
    rw [ev_put (evA_inA v), putA, putA, put_put (evA_inA v), mul_comm]; rfl
  rw [Submodule.mem_comap, this]
  exact Submodule.smul_mem _ _ hφ
end PositivityTheory.ThKH.Locrep
