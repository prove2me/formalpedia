-- Prove2me | solution 1 for GlobalTheory.ChiGrid.StairConj.mem_coe_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:55:20.046983+00:00
-- url     : https://prove2.me/submissions/0e731f23-63e0-4d5c-b3bf-267592714372

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_66.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMulInvIff
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_96.hex_d9.Thm_Formalism_L2_Pj_algebraMap_gal_smul
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_a1.hex_38.Thm_Formalism_L2_Pj_conj_inv_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChiGrid GlobalTheory.ChiGrid.StairConj
namespace GlobalTheory.ChiGrid.StairConj
theorem _root_.solution (D : D7) (I : Ideal (𝓞 D.host.E)) (x : D.host.E) :
    x ∈ (I : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) ↔
      D.host.conj x ∈ ((D.host.conj • I : Ideal (𝓞 D.host.E)) : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) := by
  rw [FractionalIdeal.mem_coeIdeal, FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨D.host.conj • z, Ideal.smul_mem_pointwise_smul _ _ _ hz, rfl⟩
  · rintro ⟨z, hz, h⟩
    refine ⟨D.host.conj⁻¹ • z, Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 hz, ?_⟩
    rw [Formalism.L2.Pj.algebraMap_gal_smul, Formalism.L2.Pj.conj_inv_apply, h, Formalism.L2.Pj.conj_conj]
end GlobalTheory.ChiGrid.StairConj
