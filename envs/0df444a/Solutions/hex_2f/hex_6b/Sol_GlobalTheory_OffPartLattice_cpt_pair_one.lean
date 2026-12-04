-- Prove2me | solution 1 for GlobalTheory.OffPartLattice.cpt_pair_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:19:56.198673+00:00
-- url     : https://prove2.me/submissions/bfc6e011-47e2-46c1-80ff-411d44cb56a5

import Mathlib
import Definitions.hex_37.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulMtCutPartCompl
import Definitions.hex_30.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeStabilizerOfLocalIntegralInBasis
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OffPlacesPartMovedLevelKeepsStandardHomLattice
import Theorems.hex_92.hex_f9.Thm_GlobalTheory_OffPartLattice_cpt_idemSum
import Theorems.hex_9e.hex_92.Thm_GlobalTheory_OffPartLattice_cpt_cA_idemSum
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_8a.hex_ff.Thm_GlobalTheory_IdemSupport_eq_or_eq_cP
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_a9.hex_57.Thm_GlobalTheory_StdFrames_cP_cP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.OffPartLattice
open GlobalTheory.StdFrames
variable {D : D7}
namespace GlobalTheory.OffPartLattice
theorem _root_.solution (V : HSp D) {e : AE D} {P : Finset (Pl D.host.E)} (he : IsIdemSum e P) (Q : Pl D.host.E)
    (hQ : ∃ w ∈ P, Q.under (𝓞 D.host.F) = w.under (𝓞 D.host.F)) : cpt Q (toEAf D (e + cA D e)) = 1 := by
  have h0 : cpt Q (toEAf D e) * cpt Q (toEAf D (cA D e)) = 0 := by
    rw [← map_mul, ← map_mul, he.2, map_zero, map_zero]
  rw [cpt_idemSum he, cpt_cA_idemSum V he] at h0
  rw [map_add, map_add, cpt_idemSum he, cpt_cA_idemSum V he]
  obtain ⟨w, hw, hu⟩ := hQ
  rcases GlobalTheory.IdemSupport.eq_or_eq_cP hu with rfl | rfl
  · rw [if_pos hw, one_mul] at h0
    rw [if_pos hw, h0, add_zero]
  · rw [cP_cP, if_pos hw, mul_one] at h0
    rw [cP_cP, if_pos hw, h0, zero_add]
end GlobalTheory.OffPartLattice
