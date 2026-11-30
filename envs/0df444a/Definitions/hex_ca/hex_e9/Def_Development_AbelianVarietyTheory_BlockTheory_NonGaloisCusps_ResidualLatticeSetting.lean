-- Prove2me | Definitions.hex_ca.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualLatticeSetting
-- name    : Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualLatticeSetting
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T19:12:13.783971+00:00
-- url     : https://prove2.me/theorems/cae9f424-07af-4b55-9cbf-c0edb1c5b3e9
-- title:
--   Residual Lattice Setting
-- statement:
--   Definitions and structural lemmas for Residual Lattice Setting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/ResidualLatticeSetting.lean

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_ad.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTameInertiaElementAtTwistPrime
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
namespace GlobalTheory.IndefiniteRowSideFullHecke.ResidualLatticeSetting
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
def maxLam (i : X.Tw) (M : ℕ) (ι : Type) : Ideal (abelian₂ X i M ι) :=
  (IsLocalRing.maximalIdeal (X.O0 i)).map (algebraMap (X.O0 i) (abelian₂ X i M ι)) ⊔
    Ideal.span (Set.range fun q : ι => toLam X i M ι (MvPolynomial.X q))
def ResLam (i : X.Tw) (M : ℕ) (ι : Type) : Type := abelian₂ X i M ι ⧸ maxLam X i M ι
instance (i : X.Tw) (M : ℕ) (ι : Type) : AddCommGroup (ResLam X i M ι) :=
  inferInstanceAs (AddCommGroup (abelian₂ X i M ι ⧸ maxLam X i M ι))
instance (i : X.Tw) (M : ℕ) (ι : Type) : Module (abelian₂ X i M ι) (ResLam X i M ι) :=
  inferInstanceAs (Module (abelian₂ X i M ι) (abelian₂ X i M ι ⧸ maxLam X i M ι))
instance (i : X.Tw) (M : ℕ) (ι : Type) : TopologicalSpace (ResLam X i M ι) := ⊥
instance (i : X.Tw) (M : ℕ) (ι : Type) : DiscreteTopology (ResLam X i M ι) := ⟨rfl⟩
def HidaSetting (i : X.Tw) (M : ℕ) {ι : Type} (P : ι → PlE D.host) (Q : Finset (PlE D.host))
    (d : ι → (GE N →* Multiplicative (ZMod (X.l i ^ M)))) : Prop :=
  1 ≤ M ∧ IsQ P Q ∧ (∀ q q', Over (P q) (P q') → q = q') ∧
    (∀ v ∈ Q, v ∉ placesOver D.host.E (X.l i) ∧ v ∉ Spl i) ∧
    ∀ q, IsOpen ((d q).ker : Set (GE N)) ∧ TrivAbove (d q) (X.l i) ∧
      ∀ v, v ∉ placesOver D.host.E (X.l i) → v ∉ Spl i → v ∉ Q →
        ∀ A : ValuationSubring N.Om, IsPlaceOver A v → ∀ σ ∈ Ine (F := D.host.E) A, d q σ = 1
variable {X} (bkP : BKPh X)
def TripleHyp (i : X.Tw) (s : X.Sig i) : Prop :=
  IsotypicValuationAtRing bkP i s ∧ ValuationStabilityAtRing X i s ∧ SelfDual i s ∧ NoJump bkP i s ∧ Gen.adm3 D ∧ 3 ≤ D.R.r
def IsSelMatrix (i : X.Tw) (s : X.Sig i) (M : ℕ) {ι : Type} (d : ι → (GE N →* Multiplicative (ZMod (X.l i ^ M))))
    (Q : Finset (PlE D.host)) (a : ℕ) (Φ : Matrix (Fin a) (Fin a) (abelian₂ X i M ι)) : Prop :=
  Computes bkP i s M d Q Φ ∧
    Module.length (abelian₂ X i M ι) ↥(selOn bkP i (Tgl i s) (delInv i M d) (ResLam X i M ι) Q) = (a : ℕ∞) ∧
    ∀ x y, Φ x y ∈ maxLam X i M ι
def SelMatrixAt (i : X.Tw) (s : X.Sig i) : Prop :=
  TripleHyp bkP i s → ∀ (M : ℕ) (ι : Type) [Fintype ι] (P : ι → PlE D.host) (Q : Finset (PlE D.host))
    (d : ι → (GE N →* Multiplicative (ZMod (X.l i ^ M)))), HidaSetting X i M P Q d →
    ∃ (a : ℕ) (Φ : Matrix (Fin a) (Fin a) (abelian₂ X i M ι)), IsSelMatrix bkP i s M d Q a Φ
def SelMatrix : Prop := ∀ (i : X.Tw) (s : X.Sig i), SelMatrixAt bkP i s
def SelmerMatrixChosenPrimes : Prop :=
  ∀ (i : X.Tw) (s : X.Sig i), GalHyp bkP i s → ∀ (M : ℕ), 1 ≤ M → ∀ (A : Finset (PlE D.host)) (ι : Type) [Fintype ι]
    (P : ι → PlE D.host) (d : ι → (GE N →* Multiplicative (ZMod (X.l i ^ M)))) (Q : Finset (PlE D.host)),
    SlopeTestRemainingChoices X i M A P d → IsQ P Q →
    ∃ (a : ℕ) (Φ : Matrix (Fin a) (Fin a) (abelian₂ X i M ι)), IsSelMatrix bkP i s M d Q a Φ
end GlobalTheory.IndefiniteRowSideFullHecke.ResidualLatticeSetting
end


