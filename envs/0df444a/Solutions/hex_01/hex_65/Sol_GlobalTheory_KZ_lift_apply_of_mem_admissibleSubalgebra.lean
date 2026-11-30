-- Prove2me | solution 1 for GlobalTheory.KZ.lift_apply_of_mem_admissibleSubalgebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:09:05.613936+00:00
-- url     : https://prove2.me/submissions/a002a3f8-7e87-4b4e-bb1b-e99b692878c2

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix
open GlobalTheory GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ
theorem _root_.solution {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {N l : ℕ}
    {f : Letter → Module.End R M} {lam : Letter → R} {x : M} (hx : ∀ T, admitted N l T → f T x = lam T • x)
    {P : FreeAlgebra R Letter} (hP : P ∈ admissibleLettersSubalgebra R N l) :
    FreeAlgebra.lift R f P x = FreeAlgebra.lift R lam P • x := by
  have := SSAdm.lift_sub_smul_mem (A := {T | admitted N l T}) (W := ⊥) (f := f) (lam := lam) (x := x)
    (fun T _ z hz => by rw [(Submodule.mem_bot R).1 hz, map_zero]; exact Submodule.zero_mem _)
    (fun T hT => (Submodule.mem_bot R).2 (sub_eq_zero.2 (hx T hT))) hP
  exact sub_eq_zero.1 ((Submodule.mem_bot R).1 this)
end GlobalTheory.KZ
