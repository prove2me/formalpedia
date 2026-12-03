-- Prove2me | Definitions.hex_77.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_DefUPush
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_DefUPush
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T06:50:23.90419+00:00
-- url     : https://prove2.me/theorems/7770e42f-9c31-5592-93e0-44f2fd3c6ce7
-- title:
--   Def UPush
-- statement:
--   Definitions and structural lemmas for Def UPush, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SelmerScaling/DefUPush.lean

import Definitions.hex_ab.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_EpC
import Definitions.hex_2e.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_RelSub
import Definitions.hex_58.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_InverseWeylLiftEqPair
import Definitions.hex_77.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_OddDiag
import Definitions.hex_1a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_HomBasic
import Definitions.hex_0d.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_BndRho
import Definitions.hex_30.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_BndOps
import Definitions.hex_b2.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TriProdZero
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
section Gen
variable {X : Type} [CommRing X] {e g n : ℕ}
def TT (X : Type) [CommRing X] (g : ℕ) : DD X g →+* DD X g where
  toFun u := ⟨u.a, u.ep, 0, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp
def P2M_DefUPush_PP (c : Fin e → Fin g → X) (u : DD X e) (w : DD X g) : DD X g :=
  ⟨u.a, w.ep, fun j => ∑ k, c k j * u.ep' k, u.eta⟩
def RM (c : Fin e → Fin g → X) (U : Matrix (Fin n) (Fin n) (DD X e)) (V : Matrix (Fin n) (Fin n) (DD X g)) : Prop :=
  ∀ i j, DD.Rel c (U i j) (V i j)
variable {c : Fin e → Fin g → X}
noncomputable def pushU {H : Type} [Group H] (c : Fin e → Fin g → X) (ψ : H →* (DD X e)ˣ)
    (hψ : ∀ t, (ψ t : DD X e).ep = 0) : H →* (DD X g)ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun t => P2M_DefUPush_PP c (ψ t) 0
      map_one' := by
        rw [map_one]; ext <;> simp [P2M_DefUPush_PP]
      map_mul' := fun s t => by
        rw [map_mul]
        ext <;> simp [P2M_DefUPush_PP, hψ, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm] }
end Gen


