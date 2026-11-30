-- Prove2me | Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T18:04:30.955773+00:00
-- url     : https://prove2.me/theorems/221a0e72-7542-57df-9889-4d7f745d96b7
-- title:
--   Commuting Endomorphism Preserves Invariants
-- statement:
--   Definitions and structural lemmas for Commuting Endomorphism Preserves Invariants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CommutingEndomorphismPreservesInvariants.lean

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
namespace Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
namespace Idx
open Formalism.IrreducibleCountingLemmas.TW (relLen)
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn lenR)
open scoped TensorProduct
section Comm
variable {R W : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [AddCommGroup W] [Module R W]
end Comm
end Idx
namespace Idx
open Formalism.IrreducibleCountingLemmas.TW (relLen)
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn lenR)
open scoped TensorProduct
section BaseChange
variable {R R' W W' : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W'] [Module R' W'] [IsScalarTower R R' W']
def ext (R' : Type) {R W W' : Type} [CommRing R] [CommRing R'] [AddCommGroup W] [Module R W]
    [AddCommGroup W'] [Module R W'] [Module R' W'] (ι : W →ₗ[R] W') (N : Submodule R W) :
    Submodule R' W' :=
  Submodule.span R' (ι '' N)
variable {ι : W →ₗ[R] W'}
variable (hι : IsBaseChange R' ι)
def th (P : Submodule R W) : R' ⊗[R] P →ₗ[R'] W' :=
  hι.equiv.toLinearMap ∘ₗ P.subtype.baseChange R'
variable {ϖ : R} {ϖ' : R'} {u : R'ˣ} {e : ℕ}
end BaseChange
end Idx
namespace Idx
open Formalism.IrreducibleCountingLemmas.TW (relLen)
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn lenR)
open scoped TensorProduct
section Transfer
variable {O Ok O' Fm : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing Ok] [IsDomain Ok] [IsDiscreteValuationRing Ok] [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra O Ok] [Algebra Ok O'] [Algebra O O'] [IsScalarTower O Ok O']
  [AddCommGroup Fm] [Module O Fm]
variable (O Ok O' Fm) in

def gk : Ok ⊗[O] Fm →ₗ[Ok] O' ⊗[O] Fm :=
  TensorProduct.AlgebraTensorModule.map (Algebra.linearMap Ok O') LinearMap.id
end Transfer
end Idx
namespace Idx
open Formalism.IrreducibleCountingLemmas.TW (relLen)
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn lenR)
open scoped TensorProduct
section More
variable {R W : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [AddCommGroup W] [Module R W]
end More
end Idx
instance neZero_g (k : Fin 2) : NeZero (D.host.g k) := ⟨(D.host.g_prime k).ne_zero⟩
instance finite_levelGroup (N : NData D.R D.host D.what₂) : Finite (G0g N) := by
  unfold G0g
  infer_instance
def repG (i : X.Tw) (j : ℕ) (b : Bool) : Representation (FractionRing (X.O i)) (G0g N) (Y.Fm i j b) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (Y.actG i j b)
def HeckeCommutesLevelGroup : Prop :=
  ∀ (i : X.Tw), X.NonzeroIndexPlace i → ∀ (b : Bool), ∀ j ∈ Finset.Icc 1 D.R.m, ∀ g k P, HkIdx i k P →
    (Y.actG i j b g).toLinearMap ∘ₗ Y.hkF i j b k P = Y.hkF i j b k P ∘ₗ (Y.actG i j b g).toLinearMap
def expFam (i : X.Tw) (c : Bool → MonoidAlgebra (X.O i) (G0g N))
    (S : ∀ (j : ℕ) (b : Bool), Finset (Y.Dat i j b)) : RFam Y i where
  Ball := fun j b => Mall Y i j b
  z := fun _ b => c b
  B := fun j b => Mall Y i j b ⊓ (V0 Y i j b).restrictScalars (X.O i)
  S := S
section Lat
open Formalism.IrreducibleCountingLemmas
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {U : Type} [AddCommGroup U]
  [Module R U]
abbrev LocV (V : Submodule R U) : Type := LocalizedModule (nonZeroDivisors R) ↥V
def toLoc (V : Submodule R U) : ↥V →ₗ[R] LocV V := LocalizedModule.mkLinearMap (nonZeroDivisors R) ↥V
instance isLoc_toLoc (V : Submodule R U) : IsLocalizedModule (nonZeroDivisors R) (toLoc V) :=
  inferInstanceAs (IsLocalizedModule (nonZeroDivisors R)
    (LocalizedModule.mkLinearMap (nonZeroDivisors R) ↥V))
def inLoc (V M : Submodule R U) : Submodule R (LocV V) := (M.comap V.subtype).map (toLoc V)
end Lat
section BC
open Formalism.IrreducibleCountingLemmas
variable {O : Type} [CommRing O] [IsDomain O] {W : Type} [AddCommGroup W] [Module O W]
  [Module (FractionRing O) W] [IsScalarTower O (FractionRing O) W]
variable {Ok O' : Type} [CommRing Ok] [CommRing O'] [Algebra O Ok] [Algebra O O'] [Algebra Ok O']
  [IsScalarTower O Ok O']
variable (O W Ok O') in

abbrev rho : Ok ⊗[O] W →ₗ[O] O' ⊗[O] W :=
  LinearMap.rTensor W (IsScalarTower.toAlgHom O Ok O').toLinearMap
variable (O') in

def up (T : Submodule Ok (Ok ⊗[O] W)) : Submodule O' (O' ⊗[O] W) :=
  Submodule.span O' (rho O W Ok O' '' (T : Set (Ok ⊗[O] W)))
end BC
section Tw
open Formalism.MainNotions.BlochKatoReduction.Gen (psiAt PsiOk)
end Tw
instance charZero_K (D : Formalism.BasicNotions.D7) (i : D.ntw.Tw) : CharZero (FractionRing (D.ntw.O i)) :=
  (D.nth.iC i).charZero
def HeckeCommutation (D : Formalism.BasicNotions.D7) : Prop := HeckeCommutesLevelGroup D.nexp
def IntegralityRemainder (D : Formalism.BasicNotions.D7) (E : XD D) : Prop :=
  ∀ (i : D.ntw.Tw), D.ntw.NonzeroIndexPlace i → ∀ j ∈ Finset.Icc 1 D.R.m, ∀ (b : Bool),
    (∀ g, (D.nexp.Bsup i j b).map ((D.nexp.actG i j b g).toLinearMap.restrictScalars (D.ntw.O i)) ≤
      D.nexp.Bsup i j b) ∧
    Submodule.span (FractionRing (D.ntw.O i)) (Mall D.nexp i j b : Set (D.nexp.Fm i j b)) =
      Fm0 D.nexp i j b ∧
    (∀ a ∈ E.Dat0 i j b, ∃ c : ℕ, ∀ Q M, (∀ P ∈ Q, Formalism.BasicNotions.IsSplitPl D.host P) → ClsQ (D := D) Q →
      Disjoint Q (D.ntw.S0 i) → Disjoint Q (D.nexp.lev i j b a) →
      ((D.ntw.l i : D.ntw.O i) ^ c) • D.nexp.thU i j b Q M a ∈
        LinearMap.range ((Mall D.nexp i j b).subtype.rTensor _)) ∧
    (∀ k Q (ψ : G D.host.E D.nd.Om →* (D.ntw.Ok i k)ˣ), TwOK i k Q ψ → UnrG ψ →
      ∀ a ∈ E.Dat0 i j b,
      D.nexp.thPsi i j b k Q ψ a ⊆
        ((((Fm0 D.nexp i j b).restrictScalars (D.ntw.O i)).baseChange (D.ntw.Ok i k) :
          Submodule (D.ntw.Ok i k) (D.ntw.Ok i k ⊗[D.ntw.O i] D.nexp.Fm i j b)) :
            Set (D.ntw.Ok i k ⊗[D.ntw.O i] D.nexp.Fm i j b)))
end Formalism.MainNotions.IntegralHeckeForms
end


