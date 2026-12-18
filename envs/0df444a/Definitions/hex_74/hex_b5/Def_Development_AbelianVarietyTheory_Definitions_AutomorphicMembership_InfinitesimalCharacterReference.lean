-- Prove2me | Definitions.hex_74.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_InfinitesimalCharacterReference
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_InfinitesimalCharacterReference
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T09:21:50.277777+00:00
-- url     : https://prove2.me/theorems/74b5d729-696f-5926-ba3f-f72df38bffea
-- title:
--   Infinitesimal Character Reference
-- statement:
--   Definitions and structural lemmas for Infinitesimal Character Reference, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/InfinitesimalCharacterReference.lean

import Mathlib
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_ab.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DirectSumCancelRight
import Definitions.hex_82.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousNormFin
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3d.hex_98.Thm_Formalism_HN_satR
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_fa.hex_e9.Thm_GlobalTheory_GLp_Supp_lab_eq
import Theorems.hex_8d.hex_a4.Thm_GlobalTheory_GLq_Label_lab_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HeightCounting.Up.RowModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.IndefR.NX ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting
  GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open Classical in

def reset {D : D7} (Rw : RowSide D) (a : ∀ w, D.naut.LP w) : RowSide D where
  locR σ w := if ∃ k : Fin 2, w ∈ placesOver D.host.E (D.host.g k) then Rw.locR σ w else a w
  satR := Rw.satR
  lab_eq k σ v := by rw [if_pos ⟨k, D.naut.plGw_over k v⟩]; exact Rw.lab_eq k σ v
end GlobalTheory.HeightCounting.Up.RowModel
end


