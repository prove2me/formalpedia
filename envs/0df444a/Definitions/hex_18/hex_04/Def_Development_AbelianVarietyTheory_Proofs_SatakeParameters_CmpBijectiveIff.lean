-- Prove2me | Definitions.hex_18.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmpBijectiveIff
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmpBijectiveIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T23:32:53.996307+00:00
-- url     : https://prove2.me/theorems/1804704a-f944-5d73-abea-1159e5095c18
-- title:
--   Cmp Bijective Iff
-- statement:
--   Definitions and structural lemmas for Cmp Bijective Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CmpBijectiveIff.lean

import Mathlib
import Definitions.hex_40.hex_e2.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_HenselianLocalRingOfIsAdicComplete
import Definitions.hex_51.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__SmoothNearbyCycles_7e48bc9f21529255
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
namespace GlobalTheory.FormalInv.Fib
variable {O : Type} [CommRing O] (Ω : Type) [Field Ω] [Algebra O Ω]
abbrev toBase {A : Type} [CommRing A] (g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of O)) (C : Type) [CommRing C]
    [Algebra A C] : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of O) :=
  Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ g
theorem toBase_comp {A : Type} [CommRing A] (g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of O)) {C B : Type}
    [CommRing C] [Algebra A C] [CommRing B] [Algebra A B] (u : C →ₐ[A] B) :
    Spec.map (CommRingCat.ofHom (u : C →+* B)) ≫ toBase g C = toBase g B := by
  rw [toBase, toBase, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap]
abbrev fib {A : Type} [CommRing A] (g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of O)) (C : Type) [CommRing C]
    [Algebra A C] : Scheme.{0} :=
  GlobalTheory.NCyc.gfib Ω (toBase g C)
def fibMap {A : Type} [CommRing A] (g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of O)) {C B : Type}
    [CommRing C] [Algebra A C] [CommRing B] [Algebra A B] (u : C →ₐ[A] B) : fib Ω g B ⟶ fib Ω g C :=
  GlobalTheory.NCyc.gfibMap Ω (Spec.map (CommRingCat.ofHom (u : C →+* B))) (toBase_comp g u)
def fibStr {A : Type} [CommRing A] (g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of O)) (C : Type) [CommRing C]
    [Algebra A C] : fib Ω g C ⟶ GlobalTheory.NCyc.gfib Ω g :=
  GlobalTheory.NCyc.gfibMap Ω (Spec.map (CommRingCat.ofHom (algebraMap A C))) rfl
end GlobalTheory.FormalInv.Fib
end
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
namespace GlobalTheory.FormalInv.Tors
open GlobalTheory.FormalInv.Fib GlobalTheory.NCyc
variable {O : Type} [CommRing O] [HenselianLocalRing O] [IsSepClosed (ResidueField O)]
variable (K : Type) [Field K] [Algebra O K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra O Ω] [IsScalarTower O K Ω]
variable [IsAlgClosed Ω] [FaithfulSMul O Ω] [Algebra.IsAlgebraic O Ω]
variable {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of O)} {x : SpecialPoint p}
end GlobalTheory.FormalInv.Tors
end


