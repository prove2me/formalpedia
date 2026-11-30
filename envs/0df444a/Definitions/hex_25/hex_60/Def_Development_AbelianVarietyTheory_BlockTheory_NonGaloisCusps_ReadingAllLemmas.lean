-- Prove2me | Definitions.hex_25.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ReadingAllLemmas
-- name    : Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ReadingAllLemmas
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T18:01:21.509652+00:00
-- url     : https://prove2.me/theorems/2560ff19-7baf-5b86-8b5e-8f8338f49033
-- title:
--   Reading All Lemmas
-- statement:
--   Definitions and structural lemmas for Reading All Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/ReadingAllLemmas.lean

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.LemmaAtAllGoodPlaces
section Gen
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
  (bkP : BlochKatoReduction.Gen.BKPh X) (E : IntegralHeckeForms.ExpDat Y)
def GoodAll (N0 : X.Tw → ℕ) (i : X.Tw) (eps' : ℝ)
    (S : ∀ (j : ℕ) (b : Bool), Finset (Y.Dat i j b)) (A Q : Finset (PlE D.host)) (k' : ℕ)
    (ψ' : X.RCG i Q →* (X.Ok i k')ˣ) : Prop :=
  ∀ a : ℤ, IsCoprime a (X.l i : ℤ) → IntegralHeckeForms.GoodTw Y bkP E N0 i eps' S A Q k' (ψ' ^ a)
def LemmaAllAt (N0 : X.Tw → ℕ) (i : X.Tw) : Prop :=
  BlochKatoReduction.Gen.SetHyp bkP i → ∀ eps' : ℝ, 0 < eps' →
    (∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool, IntegralHeckeForms.FullRk Y E i j b (IntegralHeckeForms.SgJ Y E i j b)) →
  ∀ S : ∀ (j : ℕ) (b : Bool), Finset (Y.Dat i j b),
    (∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool, IntegralHeckeForms.BasisOf Y i j b (IntegralHeckeForms.SgJ Y E i j b) (S j b)) →
  ∀ A : Finset (PlE D.host),
  ∃ (Q : Finset (PlE D.host)) (k' : ℕ) (ψ' : X.RCG i Q →* (X.Ok i k')ˣ),
    GoodAll Y bkP E N0 i eps' S A Q k' ψ'
abbrev Reading (i : X.Tw) : Type :=
  ∀ (j : ℕ) (b : Bool) (k : ℕ) (_ : Finset (PlE D.host)) (_ : G D.host.E N.Om →* (X.Ok i k)ˣ),
    Submodule (X.Ok i k) (X.Ok i k ⊗[X.O i] Y.Fm i j b) × Submodule (X.Ok i k) (X.Ok i k ⊗[X.O i] Y.Fm i j b)
def ownReading (i : X.Tw) : Reading Y i := fun j b k Q ψ =>
  (IntegralHeckeForms.ThPsi Y i j b k Q ψ (IntegralHeckeForms.SgJ Y E i j b), (Y.MtLat i j b k Q ψ).map (Y.thP i j b k Q ψ))
def PartBFor (i : X.Tw) (j : ℕ) (b : Bool) (k : ℕ)
    (L : Submodule (X.Ok i k) (X.Ok i k ⊗[X.O i] Y.Fm i j b) ×
      Submodule (X.Ok i k) (X.Ok i k ⊗[X.O i] Y.Fm i j b)) (e : ℝ) : Prop :=
  (∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra (X.Ok i k) O']
    [Algebra (X.O i) O'] [IsScalarTower (X.O i) (X.Ok i k) O'],
    Function.Injective (algebraMap (X.Ok i k) O') → Module.Finite (X.Ok i k) O' →
    ∀ M : Submodule O' (O' ⊗[X.O i] Y.Fm i j b),
      IntegralHeckeForms.IsLatIn M (((IntegralHeckeForms.V0 Y i j b).restrictScalars (X.O i)).baseChange O') →
      IntegralHeckeForms.sIdx (X.l i) M (Submodule.span O'
                         ((LinearMap.rTensor (Y.Fm i j b) (IsScalarTower.toAlgHom (X.O i) (X.Ok i k) O').toLinearMap) ''
                           (L.1.map ((IntegralHeckeForms.eO Y i j b).baseChange (X.Ok i k)) : Set (X.Ok i k ⊗[X.O i] Y.Fm i j b)))) ≤
        IntegralHeckeForms.sIdx (X.l i) M ((IntegralHeckeForms.eTh Y i j b (IntegralHeckeForms.SgJ Y E i j b)).baseChange O') + e) ∧
  IntegralHeckeForms.IsLatIn (L.1.map ((IntegralHeckeForms.eO Y i j b).baseChange (X.Ok i k)))
    (((IntegralHeckeForms.V0 Y i j b).restrictScalars (X.O i)).baseChange (X.Ok i k)) ∧
  L.1.map ((IntegralHeckeForms.eO Y i j b).baseChange (X.Ok i k)) ≤ L.2.map ((IntegralHeckeForms.eO Y i j b).baseChange (X.Ok i k))
def GoodAllRead (N0 : X.Tw → ℕ) (i : X.Tw) (Rd : Set (Reading Y i)) (eps' : ℝ)
    (S : ∀ (j : ℕ) (b : Bool), Finset (Y.Dat i j b)) (A Q : Finset (PlE D.host)) (k' : ℕ)
    (ψ' : X.RCG i Q →* (X.Ok i k')ˣ) : Prop :=
  GoodAll Y bkP E N0 i eps' S A Q k' ψ' ∧
  ∀ a : ℤ, IsCoprime a (X.l i : ℤ) →
    ∃ epsB : ℕ → Bool → ℝ, (∀ j b, 0 ≤ epsB j b) ∧
      ∑ j ∈ Finset.Icc 1 D.R.m, ∑ b : Bool, epsB j b ≤ eps' ∧
      ∀ ρ ∈ insert (ownReading Y E i) Rd, ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool,
        PartBFor Y E i j b k' (ρ j b k' Q (BlochKatoReduction.Gen.psiAt b ((ψ' ^ a).comp (X.art i Q)))) (epsB j b)
def LemmaAllReadAt (N0 : X.Tw → ℕ) (i : X.Tw) (Rd : Set (Reading Y i)) : Prop :=
  BlochKatoReduction.Gen.SetHyp bkP i → ∀ eps' : ℝ, 0 < eps' →
    (∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool, IntegralHeckeForms.FullRk Y E i j b (IntegralHeckeForms.SgJ Y E i j b)) →
  ∀ S : ∀ (j : ℕ) (b : Bool), Finset (Y.Dat i j b),
    (∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool, IntegralHeckeForms.BasisOf Y i j b (IntegralHeckeForms.SgJ Y E i j b) (S j b)) →
  ∀ A : Finset (PlE D.host),
  ∃ (Q : Finset (PlE D.host)) (k' : ℕ) (ψ' : X.RCG i Q →* (X.Ok i k')ˣ),
    GoodAllRead Y bkP E N0 i Rd eps' S A Q k' ψ'
variable {Y bkP E}
end Gen
def LemmaAll (D : Formalism.BasicNotions.D7) (bkP : BlochKatoReduction.BK D) (E : IntegralHeckeForms.XD D) (N0 : D.ntw.Tw → ℕ) : Prop :=
  ∀ i, D.ntw.NonzeroIndexPlace i → LemmaAllAt D.nexp (BlochKatoReduction.pin bkP) E N0 i
def LemmaAllCM (D : Formalism.BasicNotions.D7) (bkP : BlochKatoReduction.BK D) (E : IntegralHeckeForms.XD D) : Prop :=
  ∀ N0 : D.ntw.Tw → ℕ, BlochKatoReduction.adm9 D N0 → LemmaAll D bkP E N0
def LemmaAllRead (D : Formalism.BasicNotions.D7) (bkP : BlochKatoReduction.BK D) (E : IntegralHeckeForms.XD D) (N0 : D.ntw.Tw → ℕ)
    (Rd : ∀ i, Set (Reading D.nexp i)) : Prop :=
  ∀ i, D.ntw.NonzeroIndexPlace i → LemmaAllReadAt D.nexp (BlochKatoReduction.pin bkP) E N0 i (Rd i)
end GlobalTheory.IndefiniteRowSideFullHecke.LemmaAtAllGoodPlaces
end


