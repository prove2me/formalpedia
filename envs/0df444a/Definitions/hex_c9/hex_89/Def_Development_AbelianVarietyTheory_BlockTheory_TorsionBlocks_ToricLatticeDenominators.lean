-- Prove2me | Definitions.hex_c9.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ToricLatticeDenominators
-- name    : Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ToricLatticeDenominators
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T17:52:12.056154+00:00
-- url     : https://prove2.me/theorems/c9894f0c-3871-5186-9671-f22c87eff9c4
-- title:
--   Toric Lattice Denominators
-- statement:
--   Definitions and structural lemmas for Toric Lattice Denominators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/ToricLatticeDenominators.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.ToricLatticeDenominators
section Index
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {W : Type} [AddCommGroup W] [Module (FractionRing R) W] [Module R W]
  [IsScalarTower R (FractionRing R) W]
def IsLatIn (V : Submodule (FractionRing R) W) (L : Submodule R W) : Prop :=
  L.FG ∧ Submodule.span (FractionRing R) (L : Set W) = V
def IsIdx (l : ℕ) (V : Submodule (FractionRing R) W) (L₁ L₂ : Submodule R W) (x : ℝ) : Prop :=
  IsLatIn V L₁ ∧ IsLatIn V L₂ ∧
    ∃ g : ↥V ≃ₗ[FractionRing R] ↥V, (∀ v : ↥V, (v : W) ∈ L₁ ↔ ((g v : ↥V) : W) ∈ L₂) ∧
      x = vK R l (LinearMap.det (g : ↥V →ₗ[FractionRing R] ↥V))
end Index
section Lattices
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (Y : NExp D.R D.host D.what₂ D.LL0 N X) (i : X.Tw) (j : ℕ) (b : Bool)
def eOp : Module.End (FractionRing (X.O i)) (Y.Fm i j b) :=
  MonoidAlgebra.lift (FractionRing (X.O i)) (Module.End (FractionRing (X.O i)) (Y.Fm i j b)) (G0g N)
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (Y.actG i j b)) (Y.eAlg i b)
def AOp : Module.End (FractionRing (X.O i)) (Y.Fm i j b) :=
  ((Nat.card (G0g N) : ℕ) : FractionRing (X.O i)) • eOp Y i j b
def typePart : Submodule (FractionRing (X.O i)) (Y.Fm i j b) :=
  ⨅ u : Y.U, Module.End.eigenspace
    ((Y.actG i j b u : Y.Fm i j b ≃ₗ[FractionRing (X.O i)] Y.Fm i j b) :
      Module.End (FractionRing (X.O i)) (Y.Fm i j b))
    ((Y.psiU i b u : (FractionRing (X.O i))ˣ) : FractionRing (X.O i))
def V0 : Submodule (FractionRing (X.O i)) (Y.Fm i j b) :=
  LinearMap.range (eOp Y i j b) ⊓ typePart Y i j b
def Theta : Submodule (X.O i) (Y.Fm i j b) :=
  Submodule.span (X.O i) (Set.range (Y.th i j b))
def ATheta : Submodule (X.O i) (Y.Fm i j b) :=
  (Theta Y i j b).map ((AOp Y i j b).restrictScalars (X.O i))
def IsBasisSeries {n : ℕ} (d : Fin n → Y.Dat i j b) : Prop :=
  IsLatIn (V0 Y i j b) (ATheta Y i j b) ∧
    LinearIndependent (X.O i) (fun a => AOp Y i j b (Y.th i j b (d a))) ∧
    Submodule.span (X.O i) (Set.range fun a => AOp Y i j b (Y.th i j b (d a))) = ATheta Y i j b
variable (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra (X.O i) O']
abbrev FmExt : Type := FractionRing O' ⊗[X.O i] Y.Fm i j b
def eExt : FmExt Y i j b O' →ₗ[O'] FmExt Y i j b O' :=
  (((eOp Y i j b).restrictScalars (X.O i)).baseChange (FractionRing O')).restrictScalars O'
def invariantSpanBaseChange : Submodule (FractionRing O') (FmExt Y i j b O') :=
  Submodule.span (FractionRing O')
    ((fun x => (1 : FractionRing O') ⊗ₜ[X.O i] x) '' (V0 Y i j b : Set (Y.Fm i j b)))
def ThetaExt : Submodule O' (FmExt Y i j b O') :=
  Submodule.span O' ((fun x => (1 : FractionRing O') ⊗ₜ[X.O i] x) '' (Theta Y i j b : Set (Y.Fm i j b)))
variable (k : ℕ) [Algebra (X.Ok i k) O'] [IsScalarTower (X.O i) (X.Ok i k) O']
def incl : X.Ok i k ⊗[X.O i] Y.Fm i j b →ₗ[X.O i] FmExt Y i j b O' :=
  LinearMap.rTensor (Y.Fm i j b)
    ((IsScalarTower.toAlgHom (X.O i) O' (FractionRing O')).comp
      (IsScalarTower.toAlgHom (X.O i) (X.Ok i k) O')).toLinearMap
def ThetaPsi (Q : Finset (PlE D.host)) (ψ : GE N →* (X.Ok i k)ˣ) : Submodule O' (FmExt Y i j b O') :=
  Submodule.span O' (⋃ d ∈ {d : Y.Dat i j b | Disjoint (Y.lev i j b d) Q},
    incl Y i j b O' k '' Y.thPsi i j b k Q ψ d)
def ThetaMt (Q : Finset (PlE D.host)) (ψ : GE N →* (X.Ok i k)ˣ) : Submodule O' (FmExt Y i j b O') :=
  Submodule.span O' ((fun f => incl Y i j b O' k (Y.thP i j b k Q ψ f)) ''
    (Y.MtLat i j b k Q ψ : Set (Y.MtV i j b k Q ψ)))
end Lattices
section Statement
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
def partBAt (Y : NExp D.R D.host D.what₂ D.LL0 N X) (i : X.Tw) (j : ℕ) (b : Bool) (k : ℕ)
    (Q : Finset (PlE D.host)) (ψ : GE N →* (X.Ok i k)ˣ) (ε : ℝ) : Prop :=
  ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra (X.O i) O']
    [Algebra (X.Ok i k) O'] [IsScalarTower (X.O i) (X.Ok i k) O'] [Module.Finite (X.Ok i k) O'],
    Function.Injective (algebraMap (X.Ok i k) O') →
    IsLatIn (invariantSpanBaseChange Y i j b O') ((ThetaPsi Y i j b O' k Q ψ).map (eExt Y i j b O')) ∧
    (ThetaPsi Y i j b O' k Q ψ).map (eExt Y i j b O') ≤
      (ThetaMt Y i j b O' k Q ψ).map (eExt Y i j b O') ∧
    ∀ M : Submodule O' (FmExt Y i j b O'), IsLatIn (invariantSpanBaseChange Y i j b O') M →
      ∃ x y : ℝ,
        IsIdx (X.l i) (invariantSpanBaseChange Y i j b O') M ((ThetaPsi Y i j b O' k Q ψ).map (eExt Y i j b O')) x ∧
        IsIdx (X.l i) (invariantSpanBaseChange Y i j b O') M ((ThetaExt Y i j b O').map (eExt Y i j b O')) y ∧
        x ≤ y + ε
def ThroughDel (Y : NExp D.R D.host D.what₂ D.LL0 N X) (i : X.Tw) (k : ℕ) (Q : Finset (PlE D.host))
    (ψ : GE N →* (X.Ok i k)ˣ) : Prop :=
  ∃ (M : ℕ) (ψ₀ : Multiplicative (DelQM D.host (X.l i) Q M) →* (X.Ok i k)ˣ),
    1 ≤ M ∧ ψ = ψ₀.comp (Y.delU i Q M)
variable (bkP : BKPh X)
def exportAt (N0 : X.Tw → ℕ) (i : X.Tw) : Prop :=
  SetHyp bkP i →
  ∃ (n : ℕ → Bool → ℕ) (d : ∀ j b, Fin (n j b) → bkP.ex.Dat i j b),
    (∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool, IsBasisSeries bkP.ex i j b (d j b)) ∧
    ∀ eps' : ℝ, 0 < eps' → ∀ A : Finset (PlE D.host),
    ∃ (Q : Finset (PlE D.host)) (k' : ℕ) (ψ' : X.RCG i Q →* (X.Ok i k')ˣ) (epsB : ℕ → Bool → ℝ),
      PsiOk i A Q k' ψ' ∧
      (∀ j ∈ Finset.Icc 1 D.R.m, ∀ (b : Bool) (a : Fin (n j b)), Disjoint (bkP.ex.lev i j b (d j b a)) Q) ∧
      ThroughDel bkP.ex i k' Q (ψ'.comp (X.art i Q)) ∧
      (∀ j b, 0 ≤ epsB j b) ∧ ∑ j ∈ Finset.Icc 1 D.R.m, ∑ b : Bool, epsB j b ≤ eps' ∧
      ∀ a : ℤ, IsCoprime a (X.l i : ℤ) →
        partA bkP i Q k' (ψ' ^ a) eps' ∧ partAT bkP i Q k' (ψ' ^ a) eps' ∧
        (∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool,
          partBAt bkP.ex i j b k' Q (psiAt b ((ψ' ^ a).comp (X.art i Q))) (epsB j b)) ∧
        partC N0 i Q k' (ψ' ^ a) eps' ∧ partD i Q k' (ψ' ^ a) eps'
end Statement
def aux₃ (D : Formalism.BasicNotions.D7) (bkP : Formalism.MainNotions.BlochKatoReduction.BK D) (N0 : D.ntw.Tw → ℕ) : Prop :=
  ∀ i, D.ntw.NonzeroIndexPlace i → exportAt (Formalism.MainNotions.BlochKatoReduction.pin bkP) N0 i
def BoundedDenominatorsCase (D : Formalism.BasicNotions.D7) : Prop :=
  ∀ N0 : D.ntw.Tw → ℕ, Formalism.MainNotions.BlochKatoReduction.adm9 D N0 → aux₃ D (Formalism.MainNotions.BlochKatoReduction.bk0 D) N0
end GlobalTheory.IndefiniteRowSideFullHecke.ToricLatticeDenominators
end


