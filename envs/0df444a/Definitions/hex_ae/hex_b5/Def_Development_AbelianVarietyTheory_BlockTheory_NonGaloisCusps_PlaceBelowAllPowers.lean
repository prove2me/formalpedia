-- Prove2me | Definitions.hex_ae.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PlaceBelowAllPowers
-- name    : Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PlaceBelowAllPowers
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T18:46:29.362857+00:00
-- url     : https://prove2.me/theorems/aeb55838-fa35-5723-9ef0-3913f9157bfa
-- title:
--   Place Below All Powers
-- statement:
--   Definitions and structural lemmas for Place Below All Powers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/PlaceBelowAllPowers.lean

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.PlaceBelowAllPowers
open Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
def placeBelow (i : X.Tw) (b : Bool) : Set (𝓞 ↥D.LL0) :=
  {x | ∃ y ∈ IsLocalRing.maximalIdeal (X.O0 i),
    algebraMap (X.O0 i) (FractionRing (X.O0 i)) y = (if b then X.emb0 i else X.emb0b i) (x : ↥D.LL0)}
def SamePlace (i : X.Tw) (b : Bool) (i' : X.Tw) (b' : Bool) : Prop :=
  X.l i' = X.l i ∧ placeBelow i' b' = placeBelow i b
def IsReading (i i' : X.Tw) (k : ℕ) (ψ : G D.host.E N.Om →* (X.Ok i k)ˣ)
    (φ : G D.host.E N.Om →* (X.Ok i' k)ˣ) : Prop :=
  ∃ a : ℤ, IsCoprime a (X.l i : ℤ) ∧
    ∀ g, ∃ n : ℤ, ψ g = X.zk i k ^ n ∧ φ g = X.zk i' k ^ (a * n)
variable (Y : NExp D.R D.host D.what₂ D.LL0 N X) (bkP : Formalism.MainNotions.BlochKatoReduction.Gen.BKPh X) (E : ExpDat Y)
def PartBAt (i : X.Tw) (j : ℕ) (b : Bool) (k : ℕ) (Q : Finset (PlE D.host))
    (φ : G D.host.E N.Om →* (X.Ok i k)ˣ) (e : ℝ) : Prop :=
  IsLatIn (eThPsi Y i j b k Q φ (SgJ Y E i j b)) (((V0 Y i j b).restrictScalars (X.O i)).baseChange (X.Ok i k)) ∧
    IdxAt Y i j b (SgJ Y E i j b) k Q φ e ∧ InclAt Y i j b (SgJ Y E i j b) k Q φ
def AllPowersGood (N0 : X.Tw → ℕ) (i : X.Tw) (eps' : ℝ) (S : ∀ (j : ℕ) (b : Bool), Finset (Y.Dat i j b))
    (A Q : Finset (PlE D.host)) (k' : ℕ) (ψ' : X.RCG i Q →* (X.Ok i k')ˣ) : Prop :=
  ∀ a : ℤ, IsCoprime a (X.l i : ℤ) → GoodTw Y bkP E N0 i eps' S A Q k' (ψ' ^ a)
def PartBAbove (i : X.Tw) (eps' : ℝ) (Q : Finset (PlE D.host)) (k' : ℕ)
    (ψ' : X.RCG i Q →* (X.Ok i k')ˣ) : Prop :=
  ∃ epsB : ℕ → Bool → ℝ, (∀ j b, 0 ≤ epsB j b) ∧
    ∑ j ∈ Finset.Icc 1 D.R.m, ∑ b : Bool, epsB j b ≤ eps' ∧
    ∀ (b : Bool) (i' : X.Tw) (b' : Bool), SamePlace i b i' b' → Disjoint Q (X.S0 i') →
      ∀ φ : G D.host.E N.Om →* (X.Ok i' k')ˣ, IsReading i i' k' (ψ'.comp (X.art i Q)) φ →
        ∀ j ∈ Finset.Icc 1 D.R.m,
          IsLatIn (eTh Y i' j b' (SgJ Y E i' j b')) ((V0 Y i' j b').restrictScalars (X.O i')) →
          PartBAt Y E i' j b' k' Q φ (epsB j b)
def AllAt (N0 : X.Tw → ℕ) (i : X.Tw) : Prop :=
  Formalism.MainNotions.BlochKatoReduction.Gen.SetHyp bkP i → ∀ eps' : ℝ, 0 < eps' →
    (∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool, FullRk Y E i j b (SgJ Y E i j b)) →
  ∀ S : ∀ (j : ℕ) (b : Bool), Finset (Y.Dat i j b),
    (∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool, BasisOf Y i j b (SgJ Y E i j b) (S j b)) →
  ∀ A : Finset (PlE D.host),
  ∃ (Q : Finset (PlE D.host)) (k' : ℕ) (ψ' : X.RCG i Q →* (X.Ok i k')ˣ),
    AllPowersGood Y bkP E N0 i eps' S A Q k' ψ' ∧ PartBAbove Y E i eps' Q k' ψ'
def AllPowersAt (N0 : X.Tw → ℕ) (i : X.Tw) : Prop :=
  Formalism.MainNotions.BlochKatoReduction.Gen.SetHyp bkP i → ∀ eps' : ℝ, 0 < eps' →
    (∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool, FullRk Y E i j b (SgJ Y E i j b)) →
  ∀ S : ∀ (j : ℕ) (b : Bool), Finset (Y.Dat i j b),
    (∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool, BasisOf Y i j b (SgJ Y E i j b) (S j b)) →
  ∀ A : Finset (PlE D.host),
  ∃ (Q : Finset (PlE D.host)) (k' : ℕ) (ψ' : X.RCG i Q →* (X.Ok i k')ˣ),
    AllPowersGood Y bkP E N0 i eps' S A Q k' ψ'
def AllConjugatesGood (D : Formalism.BasicNotions.D7) (bkP : Formalism.MainNotions.BlochKatoReduction.BK D) (E : XD D) (N0 : D.ntw.Tw → ℕ) : Prop :=
  ∀ i, D.ntw.NonzeroIndexPlace i → AllAt D.nexp (Formalism.MainNotions.BlochKatoReduction.pin bkP) E N0 i
def AllPowers (D : Formalism.BasicNotions.D7) (bkP : Formalism.MainNotions.BlochKatoReduction.BK D) (E : XD D) (N0 : D.ntw.Tw → ℕ) : Prop :=
  ∀ i, D.ntw.NonzeroIndexPlace i → AllPowersAt D.nexp (Formalism.MainNotions.BlochKatoReduction.pin bkP) E N0 i
variable {Y bkP E}
end GlobalTheory.IndefiniteRowSideFullHecke.PlaceBelowAllPowers
end


