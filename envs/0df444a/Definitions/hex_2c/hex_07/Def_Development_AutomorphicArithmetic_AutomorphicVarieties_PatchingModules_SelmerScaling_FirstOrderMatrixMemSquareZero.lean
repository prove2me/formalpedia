-- Prove2me | Definitions.hex_2c.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_FirstOrderMatrixMemSquareZero
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_FirstOrderMatrixMemSquareZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:16:23.52268+00:00
-- url     : https://prove2.me/theorems/2c073aff-4bd5-5387-bc7a-1cbc8e26e601
-- title:
--   First Order Matrix Mem Square Zero
-- statement:
--   Definitions and structural lemmas for First Order Matrix Mem Square Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SelmerScaling/FirstOrderMatrixMemSquareZero.lean

import Definitions.hex_ab.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_EpC
import Definitions.hex_51.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_LowerEntriesZeroOfCommutingTriangular
import Definitions.hex_58.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_InverseWeylLiftEqPair
import Definitions.hex_77.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_OddDiag
import Definitions.hex_30.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_BndOps
import Definitions.hex_1a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_HomBasic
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
noncomputable section
namespace UpperTheory.V.Pa.Lift1
variable {X : Type} [CommRing X] {g n : ℕ}
def hA : DD X g →+ X := ⟨⟨fun u => u.a, rfl⟩, fun _ _ => rfl⟩
def hE (j : Fin g) : DD X g →+ X := ⟨⟨fun u => u.ep j, rfl⟩, fun _ _ => rfl⟩
def hE' (j : Fin g) : DD X g →+ X := ⟨⟨fun u => u.ep' j, rfl⟩, fun _ _ => rfl⟩
def hH : DD X g →+ X := ⟨⟨fun u => u.eta, rfl⟩, fun _ _ => rfl⟩
def pi1 : DD X g →+* DD X g where
  toFun u := ⟨u.a, u.ep, 0, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp
def SM (X : Type) [CommRing X] (g n : ℕ) : Subring (Matrix (Fin n) (Fin n) (DD X g)) :=
  RingHom.eqLocus (pi1 (X := X) (g := g)).mapMatrix (RingHom.id _)
def aM : Matrix (Fin n) (Fin n) (DD X g) →+* Matrix (Fin n) (Fin n) X := (DD.aug X g).toRingHom.mapMatrix
def pM (k : Fin g) : Matrix (Fin n) (Fin n) (DD X g) →+ Matrix (Fin n) (Fin n) X := (hE' k).mapMatrix
def e (j : Fin g) : DD X g := ⟨0, 0, Pi.single j 1, 0⟩
def mk1 (Z : Matrix (Fin n) (Fin n) X) (H : Fin g → Matrix (Fin n) (Fin n) X) : Matrix (Fin n) (Fin n) (DD X g) :=
  Matrix.of fun a b => ⟨Z a b, fun j => H j a b, 0, 0⟩
def mk2 (Q : Fin g → Matrix (Fin n) (Fin n) X) : Matrix (Fin n) (Fin n) (DD X g) :=
  Matrix.of fun a b => ⟨0, 0, fun j => Q j a b, 0⟩
variable {A : Type} [CommRing A] [Algebra A X] {a : ℕ}
section K
variable {l : ℕ} [Fact l.Prime] {F : GFrame l} {x : NP F n} (k : Kap x) (R : Type) [CommRing R] [Algebra x.A R]
def EY (v : F.Vl) : Matrix (Fin n) (Fin n) (DD R k.g) := DD.epM fun j => (k.Y j v).map (algebraMap x.A R)
def corr (v : F.Vl) (Q : Fin k.g → Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) (DD R k.g) :=
  (1 - EY k R v) * mk2 Q * (1 + EY k R v)
end K
end UpperTheory.V.Pa.Lift1
open UpperTheory.V.Pa.Lift1


