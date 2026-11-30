-- Prove2me | solution 1 for Formalism.ExponentWindows.E.lattice_induction_lemma_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:28:56.9233+00:00
-- url     : https://prove2.me/submissions/719aafd2-ebb0-41a2-8c69-a3a03c110c4f

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_48.hex_c9.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_sm_le_of_le_dv
import Theorems.hex_8f.hex_20.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_prod_split
import Theorems.hex_b7.hex_c7.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_phi_iterate_mem_lattice
import Theorems.hex_56.hex_18.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_smul_mem_sm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
namespace Formalism.ExponentWindows.E
theorem _root_.solution : TruncSpanLe := by
  intro O _ B n _ j M g G V _ _ L c hG h
  apply sm_le_of_le_dv
  refine Submodule.span_le.2 ?_
  rintro _ ⟨v, hv, rfl⟩
  change B.ff j M g • L.phiIt c j v ∈ sm (X ^ M) (L.N (c + (j : ZMod n)))
  have h1 := phi_iterate_mem_lattice L h j le_rfl hv
  simp only [Base.ff]
  rw [prod_split B.p j (fun _ => G) (fun _ => 3 * g) (fun _ _ => hG), mul_smul, mul_smul]
  exact smul_mem_sm _ (Submodule.smul_mem _ _ h1)
end Formalism.ExponentWindows.E
