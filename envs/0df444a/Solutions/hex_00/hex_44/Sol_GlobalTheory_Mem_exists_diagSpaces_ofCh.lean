-- Prove2me | solution 1 for GlobalTheory.Mem.exists_diagSpaces_ofCh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:20:38.960482+00:00
-- url     : https://prove2.me/submissions/d5df93eb-f685-4482-a31a-2a781c2ebd74

import Mathlib
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_cb.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagSpacesNorm
import Definitions.hex_33.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagSpacesOfCh
import Theorems.hex_54.hex_88.Thm_Formalism_BasicNotions_bridge_star_holds
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_cc.hex_69.Thm_GlobalTheory_Mem_exists_diagSpaces_norm
import Theorems.hex_88.hex_a6.Thm_GlobalTheory_Mem_host_cmData


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem
namespace GlobalTheory.Mem
theorem _root_.solution : ∀ (P : PreCh) (L : LevCh P), ∃ (sp : @Spaces P.R L.host.F L.host.E _ _ _ _ L.host.cmStar _) (hT : letI := L.host.cmStar; sp.T = L.T P.u₀) (hY : letI := L.host.cmStar; ∀ j, j ≤ P.R.m → ∀ τ : L.host.E →+* ℂ, (sp.Y j).sig τ = sigYD P.R j) (hA : letI := L.host.cmStar; ∀ j, 0 < j → j < P.R.m → HasHyperbolicAuxiliaryFrame sp j) (hV : letI := L.host.cmStar; ∀ j, 1 ≤ j → j ≤ P.R.m → sp.Vneg j = false) (hz : letI := L.host.cmStar; (sp.X P.R.m).hT sp.z sp.z = (sp.T : L.host.E)), (letI := L.host.cmStar; DiagSpaces sp ∧ ∀ j, sp.Vneg j = false) ∧ (Pre.ofCh P L sp hT hY hA hV hz).R = P.R := by
  intro P L
  letI := L.host.cmStar
  have hs : ∀ x : L.host.E, star x = L.host.conj x := bridge_star_holds P.R L.host
  have hpz : star (L.piT P.u₀ : L.host.E) * (L.piT P.u₀ : L.host.E) = (L.T P.u₀ : L.host.E) := by
    rw [hs, mul_comm]
    exact L.piT_norm P.u₀
  obtain ⟨S, hT, hD, hV, hA, hz, hY⟩ := GlobalTheory.Mem.exists_diagSpaces_norm P.R L.host.F L.host.E (host_cmData P.R L.host)
    (L.T P.u₀) (L.T_prime P.u₀) (L.piT P.u₀ : L.host.E) hpz
  exact ⟨S, hT, hY, hA, fun j _ _ => hV j, hz, ⟨hD, hV⟩, rfl⟩
end GlobalTheory.Mem
