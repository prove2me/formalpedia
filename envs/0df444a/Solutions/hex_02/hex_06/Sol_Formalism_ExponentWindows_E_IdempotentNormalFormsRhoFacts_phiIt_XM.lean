-- Prove2me | solution 1 for Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.phiIt_XM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:10:04.31213+00:00
-- url     : https://prove2.me/submissions/5a37948a-1b64-4432-b559-805b569b717b

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Theorems.hex_bf.hex_d3.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_mem_sm
import Theorems.hex_5e.hex_38.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_sm_of_span
import Theorems.hex_2a.hex_18.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_it_pow
import Theorems.hex_67.hex_90.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_smul
import Theorems.hex_e1.hex_97.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_mem_pull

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
open Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
theorem _root_.solution {j M g : ℕ} (h3 : ((⇑B.φ)^[j] X) ^ M ∈ Ideal.span {B.ff j M g}) {c : ZMod n}
    {v : V} (hv : v ∈ sm (X ^ M) (L.N c)) : L.phiIt c j v ∈ sm (B.ff j M g) (L.pull c j) := by
  obtain ⟨u, hu, rfl⟩ := mem_sm.1 hv
  rw [phiIt_smul, it_pow]
  exact sm_of_span h3 (phiIt_mem_pull L j hu)
end Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
