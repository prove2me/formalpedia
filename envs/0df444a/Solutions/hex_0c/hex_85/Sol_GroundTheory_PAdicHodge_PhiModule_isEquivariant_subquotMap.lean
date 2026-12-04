-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.isEquivariant_subquotMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:02:13.38317+00:00
-- url     : https://prove2.me/submissions/5db4b6e3-016d-4ee7-94c4-c271cc8c65b1

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
variable {F : FrobeniusLift K}
variable {A B : Type*} [AddCommGroup A] [Module (Robba K) A] [Module.Free (Robba K) A]
  [Module.Finite (Robba K) A] [AddCommGroup B] [Module (Robba K) B] [Module.Free (Robba K) B]
  [Module.Finite (Robba K) B]
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M] [Module.Free (Robba K) M]
  [Module.Finite (Robba K) M]
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution {Φ : M →ₛₗ[F.phi] M} {P X Z Y : Submodule (Robba K) M}
    (hP : IsStable Φ P) (hX : IsStable Φ X) (hZ : IsStable Φ Z) (hY : IsStable Φ Y)
    (hXY : X ≤ Y) (hPZ : P ≤ Z) :
    IsEquivariant (subquotMap hXY hPZ) (subquot Φ P X hP hX) (subquot Φ Z Y hZ hY) := by
  intro x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl
end GroundTheory.PAdicHodge.PhiModule
