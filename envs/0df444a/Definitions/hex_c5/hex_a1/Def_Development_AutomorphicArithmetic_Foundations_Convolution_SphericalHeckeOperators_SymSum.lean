-- Prove2me | Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-30T15:34:48.79179+00:00
-- url     : https://prove2.me/theorems/c5a19f74-91f3-5a89-98fe-2742bc3226a0
-- title:
--   Sym Sum
-- statement:
--   Definitions and structural lemmas for Sym Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/SymSum.lean

import Mathlib
import Definitions.hex_7f.hex_1d.Def_GroundTheory_AutomorphicForms_MacdonaldFormula
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply


set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
namespace UpperTheory.ConvolutionTheory.H
section Laurent
variable {n : ℕ}
variable (n) in

def pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
variable (n) in

def dPol (t : ℂ) : LaurentRing n := ∏ p ∈ pairs n, (varL p.1 - t • varL p.2)
def symSum (y : LaurentRing n) : LaurentRing n := ∑ σ : Equiv.Perm (Fin n), permAct σ y
def Dom (r : LaurentRing n) : Prop := ∀ a ∈ r.coeff.support, Antitone a
def SDom (r : LaurentRing n) : Prop := ∀ a ∈ r.coeff.support, StrictAnti a
def Gap (m : ℕ) (a : Fin n → ℤ) : Prop := ∀ i j, i < j → a j + m ≤ a i
def bc (l : ℕ) : LaurentRing n →ₐ[ℂ] LaurentRing n :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (DistribSMul.toAddMonoidHom (Fin n → ℤ) (l : ℤ))
def eL (S : Finset (Fin n × Fin n)) : Fin n → ℤ := ∑ p ∈ S, Pi.single p.1 1
def eR (S : Finset (Fin n × Fin n)) : Fin n → ℤ := ∑ p ∈ pairs n \ S, Pi.single p.2 1
def sgS (S : Finset (Fin n × Fin n)) : ℂ := (-1) ^ (pairs n \ S).card
example : Dom (0 : LaurentRing n) := fun _ h => by simp at h
end Laurent
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
def dco (a : Fin n → ℤ) : Set (GL (Fin n) F) :=
  {g | ∃ x ∈ iwahori F n, ∃ y ∈ iwahori F n, g = x * torusPow F n a * y}
def uFn (a : Fin n → ℤ) : GL (Fin n) F → ℂ := (dco F a).indicator 1
variable (n) in

def oneK : GL (Fin n) F → ℂ := (integralGL F n : Set (GL (Fin n) F)).indicator 1
def BiI (φ : GL (Fin n) F → ℂ) : Prop := ∀ g, ∀ y ∈ iwahori F n, φ (y * g) = φ g ∧ φ (g * y) = φ g
def psI (z : Fin n → ℂˣ) : Submodule ℂ (GL (Fin n) F → ℂ) where
  carrier := {f | f ∈ principalSeriesSpace F n (paramChar F z) ∧ ∀ g, ∀ y ∈ iwahori F n, f (g * y) = f g}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun g y hy => by simp only [Pi.add_apply, ha.2 g y hy, hb.2 g y hy]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ _ => rfl⟩
  smul_mem' c _ h := ⟨Submodule.smul_mem _ c h.1, fun g y hy => by simp only [Pi.smul_apply, h.2 g y hy]⟩
variable {F} [MeasurableSpace (GL (Fin n) F)] (μ : Measure (GL (Fin n) F))
def th (a : Fin n → ℤ) : GL (Fin n) F → ℂ :=
  (halfModulus F a / (μ.real (iwahori F n : Set (GL (Fin n) F)) : ℂ)) • uFn F a
def thP (r : LaurentRing n) : GL (Fin n) F → ℂ := r.coeff.sum fun a c => c • th μ a
def sand (ν₁ ν₂ : Fin n → ℤ) : GL (Fin n) F → ℂ :=
  ∑ S ∈ (pairs n).powerset, sgS S • groupConv μ (th μ (ν₁ + eL S)) (groupConv μ (oneK F n) (th μ (ν₂ + eR S)))
def comm : Submodule ℂ (GL (Fin n) F → ℂ) :=
  Submodule.span ℂ {x | ∃ a b, (a = oneK F n ∨ ∃ l, Antitone l ∧ a = uFn F l) ∧
    b ∈ locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ ∧ x = groupConv μ a b - groupConv μ b a}
end UpperTheory.ConvolutionTheory.H
end


