-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.phiIt_XM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:45:56.197927+00:00
-- url     : https://prove2.me/submissions/b6cd3cf7-8348-4e20-a759-076ce9d0d13f

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_91.hex_e8.Thm_Formalism_ExponentWindows_E_S1_mem_sm
import Theorems.hex_0e.hex_72.Thm_Formalism_ExponentWindows_E_S1_phiIt_smul
import Theorems.hex_04.hex_31.Thm_Formalism_ExponentWindows_E_S1_mem_pull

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
open Formalism.ExponentWindows.E.S1
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
variable (L : Lat B n V)
namespace Formalism.ExponentWindows.E.S1
theorem _root_.solution (c : ZMod n) (j M : ℕ) {f : PowerSeries O}
    (hf : ((⇑B.φ)^[j] X) ^ M ∈ Ideal.span {f}) {v : V} (hv : v ∈ sm (X ^ M) (L.N c)) :
    L.phiIt c j v ∈ sm f (L.pull c j) := by
  obtain ⟨u, hu, rfl⟩ := mem_sm.1 hv
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hf
  refine mem_sm.2 ⟨a • L.phiIt c j u, Submodule.smul_mem _ _ (mem_pull L c j hu), ?_⟩
  rw [phiIt_smul, iterate_map_pow, ← ha, smul_smul, mul_comm]
end Formalism.ExponentWindows.E.S1
