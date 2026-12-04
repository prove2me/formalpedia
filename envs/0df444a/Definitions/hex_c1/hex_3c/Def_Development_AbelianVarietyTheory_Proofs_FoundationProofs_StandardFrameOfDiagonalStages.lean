-- Prove2me | Definitions.hex_c1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardFrameOfDiagonalStages
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardFrameOfDiagonalStages
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T10:27:37.401727+00:00
-- url     : https://prove2.me/theorems/c13c96b0-3fbd-5316-910c-41cb940683b1
-- title:
--   Standard Frame Of Diagonal Stages
-- statement:
--   Definitions and structural lemmas for Standard Frame Of Diagonal Stages, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StandardFrameOfDiagonalStages.lean

import Mathlib
import Definitions.hex_76.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReframeVStdOfPosDef
import Definitions.hex_d5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdentityClassLatticeEqSelfDualFrameLattice
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_cb.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagSpacesNorm
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply
import Theorems.hex_54.hex_88.Thm_Formalism_BasicNotions_bridge_star_holds
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_62.hex_41.Thm_GlobalTheory_Mem_DiagSp_spacesNorm_Y_sig
import Theorems.hex_04.hex_dc.Thm_GlobalTheory_Mem_DiagSp_spacesNorm_hasFrame
import Theorems.hex_60.hex_72.Thm_GlobalTheory_Mem_DiagSp_spacesNorm_z_norm
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_88.hex_a6.Thm_GlobalTheory_Mem_host_cmData
import Theorems.hex_fe.hex_7b.Thm_GlobalTheory_Mem_spacesNorm_Y_sig
import Theorems.hex_21.hex_53.Thm_GlobalTheory_Mem_spacesNorm_z_norm
import Theorems.hex_a1.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__star_isIntegral_8bceb60418dc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.StdFrameObj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.IndefR Formalism.IndefR.FWT GlobalTheory.Mem
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem star_piT_mul {P : PreCh} (L : LevCh P) :
    (star (L.piT P.u₀ : L.host.E) : L.host.E) * (L.piT P.u₀ : L.host.E) = (L.T P.u₀ : L.host.E) := by
  have h : (star (L.piT P.u₀ : L.host.E) : L.host.E) = L.host.conj (L.piT P.u₀ : L.host.E) :=
    bridge_star_holds P.R L.host _
  rw [h, mul_comm]
  exact L.piT_norm _
def coordPre (P : PreCh) (L : LevCh P) : Pre :=
  Pre.ofCh P L (DiagSp.spacesNorm P.R (host_cmData P.R L.host) (L.T P.u₀) (L.T_prime _) _ (star_piT_mul L)) rfl
    (fun j _ τ => DiagSp.spacesNorm_Y_sig _ _ _ _ _ _ j τ)
    (fun j _ hj => DiagSp.spacesNorm_hasFrame _ _ _ _ _ _ j hj) (fun _ _ _ => rfl)
    (DiagSp.spacesNorm_z_norm _ _ _ _ _ _)
def coordV (D : D7) : D7 :=
  { D with
    sp := { D.sp with
      V := fun _ => Examples₂.posSpace Examples₂.star_isIntegral D.R.nV
      V_sig := fun _ => Examples₂.posSpace_sigOK _ _
      V_rank := fun _ _ _ => rfl
      Vneg := fun _ => false
      V_std := fun _ _ _ => DiagSp.ortho_sign D.R.nV false } }
end GlobalTheory.StdFrameObj
end


