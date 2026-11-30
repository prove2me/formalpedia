-- Prove2me | solution 1 for GlobalTheory.LocGL.isGenericFor_mulShift_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:55:28.361853+00:00
-- url     : https://prove2.me/submissions/801a273d-a560-4366-bfaa-d9dbcd55e843

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective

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
namespace GlobalTheory.LocGL
theorem _root_.solution {ψ : AddChar k Circle} {π : Representation ℂ (GL (Fin N) k) V} (a : kˣ) :
    IsGenericFor (ψ.mulShift (a : k)) π ↔ IsGenericFor ψ π := by
  refine ⟨fun h => ?_, fun h => h.mulShift a⟩
  have h' := h.mulShift a⁻¹
  rwa [AddChar.mulShift_mulShift, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    AddChar.mulShift_one] at h'
end GlobalTheory.LocGL
