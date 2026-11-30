-- Prove2me | solution 1 for GlobalTheory.Harm.exists_yMinor_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:09:02.786897+00:00
-- url     : https://prove2.me/submissions/204ab405-aa6a-4b47-91b6-80decbf3afdd

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_Harm_exists_det_eq_smul_of_mem_span
import Theorems.hex_c6.hex_08.Thm_GlobalTheory_Harm_mem_span_range_lead

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T κ : Type*} {p q : ℕ} [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution (t : T) (i : Fin q) {φ φ' : Fin q → κ → R}
    (h : ∀ b, φ b ∈ Submodule.span R (φ' '' Set.Iic b)) :
    ∃ r : R, (yMinor t i φ : Poly R T p q κ) = r • yMinor t i φ' :=
  exists_det_eq_smul_of_mem_span (A := Poly R T p q κ) (fun a => yForm t (lead i a)) (fun b => φ (lead i b))
    (fun b => φ' (lead i b)) (mem_span_range_lead h i)
end GlobalTheory.Harm
