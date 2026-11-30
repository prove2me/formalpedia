-- Prove2me | solution 1 for P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___pull_b8949da06bdb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:33:56.882252+00:00
-- url     : https://prove2.me/submissions/48a966d0-efa5-4531-ad06-0285fcf22ede

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Theorems.hex_7a.hex_43.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___phiIt_8f2eca86025c
import Theorems.hex_e1.hex_97.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_mem_pull
import Theorems.hex_a0.hex_85.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___N_bafa48c0bb57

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
theorem _root_.solution (h1 : ∀ i, ∀ v ∈ L.N i, L.γ i v - v ∈ sm X (L.N i)) {i : ZMod n} {k : ℕ} {v : V}
    (hv : v ∈ L.pull i k) : L.γ (i + (k : ZMod n)) v ∈ L.pull i k := by
  let P : Submodule (PowerSeries O) V :=
    { carrier := {x | L.γ (i + (k : ZMod n)) x ∈ L.pull i k}
      add_mem' := fun {x y} hx hy => by
        show L.γ (i + (k : ZMod n)) (x + y) ∈ L.pull i k
        rw [map_add]
        exact add_mem hx hy
      zero_mem' := by
        show L.γ (i + (k : ZMod n)) 0 ∈ L.pull i k
        rw [map_zero]
        exact zero_mem _
      smul_mem' := fun a {x} hx => by
        show L.γ (i + (k : ZMod n)) (a • x) ∈ L.pull i k
        rw [L.γ_semi]
        exact Submodule.smul_mem _ _ hx }
  have hle : L.pull i k ≤ P := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    show L.γ (i + (k : ZMod n)) (L.phiIt i k u) ∈ L.pull i k
    rw [γ_phiIt]
    exact phiIt_mem_pull L k (γ_N L h1 hu)
  exact hle hv
end Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
