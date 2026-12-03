-- Prove2me | Definitions.hex_74.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPerfectFreeFiniteComplex
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPerfectFreeFiniteComplex
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T08:28:03.074695+00:00
-- url     : https://prove2.me/theorems/7407d970-3662-5ffa-9e50-2e5ceb828e1c
-- title:
--   Exists Perfect Free Finite Complex
-- statement:
--   Definitions and structural lemmas for Exists Perfect Free Finite Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsPerfectFreeFiniteComplex.lean

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CoordOfHasWeight
import Definitions.hex_73.hex_81.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKernelVector
import Definitions.hex_31.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrivBasicOpenOfTrivFibre
import Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_VeryAmpleCompactQuasiSeparatedAffineCharts
import Definitions.hex_f8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ThreeTermComplexOfProjectiveCechModel
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyFiniteOfAffineCover
import Definitions.hex_59.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProjByBaseChange
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_4d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CechLBExactAtOfDimLt
import Definitions.hex_fa.hex_96.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CechComplexAcyclicPrimitiveNontrivialAlgClosedStatement
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.KernelYoneda
open Matrix
variable {A : Type} [CommRing A]
abbrev Coker {a b : ℕ} (D : Matrix (Fin b) (Fin a) A) : Type :=
  (Fin a → A) ⧸ LinearMap.range D.transpose.mulVecLin
def gen {a b : ℕ} (D : Matrix (Fin b) (Fin a) A) (k : Fin a) : Coker D :=
  Submodule.Quotient.mk (Pi.single k 1)
open TrivSqZeroExt
section
variable {N : Type} [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N]
end
end GlobalTheory.KernelYoneda
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AbLaw.SecKernel
open GlobalTheory.KernelYoneda TensorProduct
variable {A : Type} [CommRing A] {X : Scheme.{0}}
def loc {R : Type} [CommRing R] {X' : Scheme.{0}} (π : X' ⟶ X) (f' : X' ⟶ Spec (CommRingCat.of R))
    {a : ℕ} (V : X.Opens) (u : Fin a → Γ(X, V)) (v : Fin a → R) : Γ(X', π ⁻¹ᵁ V) :=
  ∑ k, cst f' (π ⁻¹ᵁ V) (v k) * (π.app V).hom (u k)
def Computes (f : X ⟶ Spec (CommRingCat.of A)) (M : LB X) {a b : ℕ} (D : Matrix (Fin b) (Fin a) A)
    {I : Type} (W : I → X.Opens) (ch : I → M.ι) (le : ∀ i, W i ≤ M.U (ch i))
    (u : Fin a → ∀ i, Γ(X, W i)) : Prop :=
  ∀ (R : Type) [CommRing R] (g : A →+* R) (X' : Scheme.{0}) (π : X' ⟶ X)
    (f' : X' ⟶ Spec (CommRingCat.of R)), IsPullback π f' f (Spec.map (CommRingCat.ofHom g)) →
    ∃ E : {v : Fin a → R // (D.map g).mulVec v = 0} ≃ LB.Sec (M.pull π),
      ∀ v i, rs X' (le_pull M π (le i)) ((E v).f (fun _ => ch i)) = loc π f' (W i) (fun k => u k i) v.1
variable {f : X ⟶ Spec (CommRingCat.of A)} {M : LB X}
end GlobalTheory.AbLaw.SecKernel
namespace GlobalTheory.AbLaw
end GlobalTheory.AbLaw


