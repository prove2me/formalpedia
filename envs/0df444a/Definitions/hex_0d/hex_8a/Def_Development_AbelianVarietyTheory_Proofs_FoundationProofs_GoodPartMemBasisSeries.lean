-- Prove2me | Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:09:37.884878+00:00
-- url     : https://prove2.me/theorems/0d8ae982-f756-454e-bd78-0598e0442168
-- title:
--   Good Part Mem Basis Series
-- statement:
--   Definitions and structural lemmas for Good Part Mem Basis Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GoodPartMemBasisSeries.lean

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_c9.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ToricLatticeDenominators
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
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
namespace GlobalTheory.ExportCompare
open GlobalTheory.IndefiniteRowSideFullHecke
section Index
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {W : Type} [AddCommGroup W] [Module (FractionRing R) W] [Module R W]
  [IsScalarTower R (FractionRing R) W]
def inside (V : Submodule (FractionRing R) W) (L : Submodule R W) : Submodule R ↥V :=
  L.comap (V.subtype.restrictScalars R)
end Index
section Transport
variable (O : Type) [CommRing O] [IsDomain O] (F : Type) [AddCommGroup F]
  [Module (FractionRing O) F] [Module O F] [IsScalarTower O (FractionRing O) F]
  (O' : Type) [CommRing O'] [IsDomain O'] [Algebra O O']
def toFrac : O' ⊗[O] F →ₗ[O'] FractionRing O' ⊗[O] F :=
  TensorProduct.AlgebraTensorModule.map (Algebra.linearMap O' (FractionRing O')) LinearMap.id
end Transport
section Objects
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (Y : NExp D.R D.host D.what₂ D.LL0 N X) (i : X.Tw) (j : ℕ) (b : Bool)
end Objects
section PartB
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (Y : NExp D.R D.host D.what₂ D.LL0 N X) (i : X.Tw) (j : ℕ) (b : Bool)
def away (Q : Finset (PlE D.host)) : Set (Y.Dat i j b) := {d | Disjoint (Y.lev i j b d) Q}
section Ext
variable (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra (X.O i) O']
variable (k : ℕ) [Algebra (X.Ok i k) O'] [IsScalarTower (X.O i) (X.Ok i k) O']
def up : X.Ok i k ⊗[X.O i] Y.Fm i j b →ₗ[X.Ok i k] O' ⊗[X.O i] Y.Fm i j b :=
  TensorProduct.AlgebraTensorModule.map (Algebra.linearMap (X.Ok i k) O') LinearMap.id
def ext (L : Submodule (X.Ok i k) (X.Ok i k ⊗[X.O i] Y.Fm i j b)) : Submodule O' (O' ⊗[X.O i] Y.Fm i j b) :=
  Submodule.span O' (up Y i j b O' k '' L)
end Ext
end PartB
section Basis
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (Y : NExp D.R D.host D.what₂ D.LL0 N X) (i : X.Tw) (j : ℕ) (b : Bool)
variable (E : Formalism.MainNotions.IntegralHeckeForms.ExpDat Y)
end Basis
section Main
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (bkP : BKPh X)
variable (Y : NExp D.R D.host D.what₂ D.LL0 N X) (E : Formalism.MainNotions.IntegralHeckeForms.ExpDat Y)
open Classical in

def GoodAll (N0 : X.Tw → ℕ) (i : X.Tw) (eps' : ℝ) (S : ∀ (j : ℕ) (b : Bool), Finset (Y.Dat i j b))
    (A Q : Finset (PlE D.host)) (k' : ℕ) (ψ' : X.RCG i Q →* (X.Ok i k')ˣ) : Prop :=
  PsiOk i (Formalism.MainNotions.IntegralHeckeForms.levs Y i S ∪ A) Q k' ψ' ∧ ToricLatticeDenominators.ThroughDel Y i k' Q (ψ'.comp (X.art i Q)) ∧
    ∃ epsB : ℕ → Bool → ℝ, (∀ j b, 0 ≤ epsB j b) ∧ ∑ j ∈ Finset.Icc 1 D.R.m, ∑ b : Bool, epsB j b ≤ eps' ∧
      ∀ a : ℤ, IsCoprime a (X.l i : ℤ) →
        (∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool,
          Formalism.MainNotions.IntegralHeckeForms.IdxAt Y i j b (Formalism.MainNotions.IntegralHeckeForms.SgJ Y E i j b) k' Q (psiAt b ((ψ' ^ a).comp (X.art i Q))) (epsB j b) ∧
          Formalism.MainNotions.IntegralHeckeForms.IsLatIn
            (Formalism.MainNotions.IntegralHeckeForms.eThPsi Y i j b k' Q (psiAt b ((ψ' ^ a).comp (X.art i Q))) (Formalism.MainNotions.IntegralHeckeForms.SgJ Y E i j b))
            (((Formalism.MainNotions.IntegralHeckeForms.V0 Y i j b).restrictScalars (X.O i)).baseChange (X.Ok i k')) ∧
          Formalism.MainNotions.IntegralHeckeForms.InclAt Y i j b (Formalism.MainNotions.IntegralHeckeForms.SgJ Y E i j b) k' Q (psiAt b ((ψ' ^ a).comp (X.art i Q)))) ∧
        partAT bkP i Q k' (ψ' ^ a) eps' ∧ partC N0 i Q k' (ψ' ^ a) eps' ∧ partD i Q k' (ψ' ^ a) eps'
def exportAll (N0 : X.Tw → ℕ) (i : X.Tw) : Prop :=
  SetHyp bkP i → ∀ eps' : ℝ, 0 < eps' →
    (∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool, Formalism.MainNotions.IntegralHeckeForms.FullRk Y E i j b (Formalism.MainNotions.IntegralHeckeForms.SgJ Y E i j b)) →
  ∀ S : ∀ (j : ℕ) (b : Bool), Finset (Y.Dat i j b),
    (∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool, Formalism.MainNotions.IntegralHeckeForms.BasisOf Y i j b (Formalism.MainNotions.IntegralHeckeForms.SgJ Y E i j b) (S j b)) →
  ∀ A : Finset (PlE D.host),
  ∃ (Q : Finset (PlE D.host)) (k' : ℕ) (ψ' : X.RCG i Q →* (X.Ok i k')ˣ), GoodAll bkP Y E N0 i eps' S A Q k' ψ'
def RankAt (i : X.Tw) : Prop :=
  ∃ S : ∀ (j : ℕ) (b : Bool), Finset (Y.Dat i j b), ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool,
    Formalism.MainNotions.IntegralHeckeForms.FullRk Y E i j b (Formalism.MainNotions.IntegralHeckeForms.SgJ Y E i j b) ∧
      Formalism.MainNotions.IntegralHeckeForms.BasisOf Y i j b (Formalism.MainNotions.IntegralHeckeForms.SgJ Y E i j b) (S j b)
def AwaySpans (i : X.Tw) : Prop :=
  ∀ j ∈ Finset.Icc 1 D.R.m, ∀ (b : Bool) (k : ℕ) (Q : Finset (PlE D.host)) (ψ : GE N →* (X.Ok i k)ˣ),
    (∀ P ∈ Q, Formalism.BasicNotions.IsSplitPl D.host P) → Disjoint Q (X.S0 i) →
    Formalism.MainNotions.IntegralHeckeForms.ThPsi Y i j b k Q ψ (away Y i j b Q) = Formalism.MainNotions.IntegralHeckeForms.ThPsi Y i j b k Q ψ Set.univ
end Main
def ExportAllConjugates (D : Formalism.BasicNotions.D7) (bkP : Formalism.MainNotions.BlochKatoReduction.BK D) (E : Formalism.MainNotions.IntegralHeckeForms.XD D) (N0 : D.ntw.Tw → ℕ) : Prop :=
  ∀ i, D.ntw.NonzeroIndexPlace i → exportAll (Formalism.MainNotions.BlochKatoReduction.pin bkP) D.nexp E N0 i
end GlobalTheory.ExportCompare
end


