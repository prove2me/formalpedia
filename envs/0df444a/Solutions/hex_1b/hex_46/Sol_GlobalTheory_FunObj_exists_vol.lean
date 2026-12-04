-- Prove2me | solution 1 for GlobalTheory.FunObj.exists_vol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:13:14.627549+00:00
-- url     : https://prove2.me/submissions/0de7b490-b4be-4cc9-a22c-ba003b855e74

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_ba.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFirstColumnSpaceRankSignatureSelfDual
import Definitions.hex_3b.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastSmulMemHatL
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Theorems.hex_92.hex_fd.Thm_GlobalTheory_FunObj_node_isV
import Theorems.hex_ed.hex_f6.Thm_GlobalTheory_FunObj_levJ_open_compact
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_d7.hex_e8.Thm_GlobalTheory_FunObj_exists_meas
import Theorems.hex_39.hex_9b.Thm_GlobalTheory_Per_UnitN_exists_isUnitN
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
variable {G : GridData L sc}
namespace GlobalTheory.FunObj
theorem _root_.solution (G : GridData L sc) {μ0 : T} (hL : L.Is μ0) (t : T) : ∃ M : Vol G, M.Is t := by
  have H : ∀ X : Node, ∃ μ 𝓕, X.InRange D.R.m → if X.neg D.R.m = 0 then IsMeasDef (G.V X) (levJ G t X) μ 𝓕
      else Lev.IsMeasFD (G.V X) (levJ G t X) μ 𝓕 := fun X => by
    by_cases h : X.InRange D.R.m
    · obtain ⟨μ, 𝓕, e⟩ := exists_meas _ (node_isV G hL h).sigOK (fun τ => congrArg Prod.snd ((node_isV G hL h).sig τ)) _
        (levJ_open_compact G hL t h)
      exact ⟨μ, 𝓕, fun _ => e⟩
    · exact ⟨0, ∅, fun h' => absurd h' h⟩
  choose ν fd hν using H
  obtain ⟨νN, fdN, hN⟩ := GlobalTheory.Per.UnitN.exists_isUnitN D _ _ _ G.besTop.e_iso
  exact ⟨⟨ν, fd, νN, fdN⟩, hν, hN⟩
end GlobalTheory.FunObj
