-- Prove2me | solution 1 for GlobalTheory.LocGL.isGeneric_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:09:18.424142+00:00
-- url     : https://prove2.me/submissions/3f9168f6-da5d-4b62-84ae-eb65e98bcbf6

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Theorems.hex_9a.hex_b9.Thm_GlobalTheory_LocGL_isGenericFor_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix MeasureTheory
open scoped Topology
open GlobalTheory GlobalTheory.LocGL
variable {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N : ℕ}
variable [TopologicalSpace k]
namespace GlobalTheory.LocGL
theorem _root_.solution {π : Representation ℂ (GL (Fin N) k) V} {σ : Representation ℂ (GL (Fin N) k) W}
    (φ : π.Equiv σ) : IsGeneric π ↔ IsGeneric σ := by
  unfold IsGeneric
  exact exists_congr fun ψ => and_congr_right fun _ => and_congr_right fun _ => isGenericFor_congr φ
end GlobalTheory.LocGL
