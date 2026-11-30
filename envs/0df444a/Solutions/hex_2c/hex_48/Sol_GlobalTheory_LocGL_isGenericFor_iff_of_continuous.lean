-- Prove2me | solution 1 for GlobalTheory.LocGL.isGenericFor_iff_of_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:10:10.86675+00:00
-- url     : https://prove2.me/submissions/fb8a5ed3-c9a3-4206-b946-5ba1b1cfb681

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Theorems.hex_af.hex_78.Thm_GlobalTheory_LocGL_exists_unit_eq_mulShift
import Theorems.hex_1e.hex_b5.Thm_GlobalTheory_LocGL_isGenericFor_mulShift_iff
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
variable [ValuativeRel k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.LocGL
theorem _root_.solution {ψ ψ' : AddChar k Circle} (hψ : Continuous ψ) (h1 : ψ ≠ 1) (h' : Continuous ψ')
    (h1' : ψ' ≠ 1) (π : Representation ℂ (GL (Fin N) k) V) : IsGenericFor ψ π ↔ IsGenericFor ψ' π := by
  obtain ⟨a, rfl⟩ := exists_unit_eq_mulShift hψ h1 h' h1'
  exact (isGenericFor_mulShift_iff a).symm
end GlobalTheory.LocGL
