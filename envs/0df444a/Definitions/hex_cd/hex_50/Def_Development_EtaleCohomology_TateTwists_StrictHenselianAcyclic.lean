-- Prove2me | Definitions.hex_cd.hex_50.Def_Development_EtaleCohomology_TateTwists_StrictHenselianAcyclic
-- name    : Development_EtaleCohomology_TateTwists_StrictHenselianAcyclic
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T10:37:23.880979+00:00
-- url     : https://prove2.me/theorems/cd50f1de-fe14-57f1-8a86-79ac6bf05c91
-- title:
--   Strict Henselian Acyclic
-- statement:
--   Definitions and structural lemmas for Strict Henselian Acyclic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/StrictHenselianAcyclic.lean

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6a.hex_06.Def_Development_EtaleCohomology_TateTwists_EtaleChapterCThree
import Definitions.hex_4d.hex_28.Def_Development_EtaleCohomology_TateTwists_EtaleChapterCTwo
import Definitions.hex_c8.hex_9e.Def_Development_EtaleCohomology_TateTwists_FinitaryBaseChangeInjective
import Definitions.hex_5b.hex_d2.Def_Development_EtaleCohomology_TateTwists_FinitaryFilteredColimit
import Definitions.hex_a5.hex_98.Def_Development_EtaleCohomology_TateTwists_FinitaryLowerBound
import Definitions.hex_d2.hex_a5.Def_Development_EtaleCohomology_TateTwists_StrictHenselianEtaleSection
import Definitions.hex_ac.hex_86.Def_Development_EtaleCohomology_TateTwists_EtaleChapterAFive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct GlobalTheory.EtC GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec
namespace LateralTheory.EtaleFoundations.CongruenceLocalDecomposition
def genHom (T K A : Type) [CommRing T] [CommRing K] [CommRing A] [Algebra T K] [Algebra T A] [Algebra (Polynomial T) A] :
    Polynomial K →+* K ⊗[T] A :=
  Polynomial.eval₂RingHom (Algebra.TensorProduct.includeLeftRingHom (R := T) (A := K) (B := A))
    ((1 : K) ⊗ₜ[T] algebraMap (Polynomial T) A Polynomial.X)
def EtaleChapterANine : Prop := GlobalTheory.EtC.A9
def StrictHenselianAcyclic : Prop := GlobalTheory.EtC.B2
def TwFin : Prop := ∀ (q : ℕ) [NeZero q] (i : ℤ), Finitary (tw q i)
def TwLoc : Prop := ∀ (q : ℕ) [NeZero q] (i : ℤ),
  (∀ (U : Scheme.{0}) (ζ : Prim q Γ(U, ⊤)) (y : Sec (tw q i) U),
    Loc U fun V g => ∃ c : ℕ, Sec.res g y = c • twGen i (ζ.map g.appTop.hom)) ∧
  (∀ (U : Scheme.{0}) [Nonempty U] (ζ : Prim q Γ(U, ⊤)) (c : ℕ), c • twGen i ζ = 0 → q ∣ c) ∧
  ∀ (V U : Scheme.{0}) (g : V ⟶ U) (ζ : Prim q Γ(U, ⊤)), Sec.res g (twGen i ζ) = twGen i (ζ.map g.appTop.hom)
def H0 : Prop := ∀ (q : ℕ) [NeZero q] (A C : Type) [CommRing A] [IsDomain A] [CommRing C] [IsDomain C] (f : A →+* C),
  Nonempty (Prim q A) → ∀ i : ℤ, Function.Bijective (pull _ (spMap f) (tw q i) 0)
def B3ind : Prop := ∀ (q : ℕ) [NeZero q] (T K B : Type) [CommRing T] [CommRing K] [CommRing B] [Algebra T K] [Algebra T B] (i : ℤ),
  (∀ (A : Type) [CommRing A] [Algebra B A] [Algebra T A] [IsScalarTower T B A], SH A → IndEt B A →
    Eqv _ (spMap (Algebra.TensorProduct.includeRight (R := T) (A := K) (B := A)).toRingHom) (tw q i)) →
  Eqv _ (spMap (Algebra.TensorProduct.includeRight (R := T) (A := K) (B := B)).toRingHom) (tw q i)
def AicBasic : Prop := ∀ (T : Type) [CommRing T] [IsDomain T], AIC T →
  IsIntegrallyClosed T ∧ IsAlgClosed (FractionRing T) ∧ ∀ (q : ℕ) [NeZero q], IsUnit (q : T) → Nonempty (Prim q T)
def IndDom : Prop := ∀ (R A : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing A] [IsLocalRing A] [Algebra R A],
  IndEt R A → IsDomain A ∧ IsIntegrallyClosed A ∧ Function.Injective (algebraMap R A)
def LocDom : Prop := ∀ (T A : Type) [CommRing T] [IsDomain T] [CommRing A] [IsDomain A] [Algebra T A],
  Function.Injective (algebraMap T A) → IsDomain (FractionRing T ⊗[T] A)
def BcInd : Prop := ∀ (T K A : Type) [CommRing T] [CommRing K] [CommRing A] [Algebra T K] [Algebra T A] [Algebra (Polynomial T) A]
  [IsScalarTower T (Polynomial T) A], IndEt (Polynomial T) A → IsIndEtale (genHom T K A)
def EtDed : Prop := ∀ (K E : Type) [Field K] [CommRing E] [Algebra (Polynomial K) E] [Algebra.Etale (Polynomial K) E]
  (p : Ideal E), p ∈ minimalPrimes E → IsDedekindDomain (E ⧸ p)
def Deg2 : Prop := ∀ (q : ℕ) [NeZero q] (K C : Type) [Field K] [IsAlgClosed K] [CommRing C] [IsDomain C] (f : Polynomial K →+* C),
  IsUnit (q : K) → IsIndEtale f → ∀ n i : ℤ, 2 ≤ n → Subsingleton (Ht q (sp C) n i)
def Deg1 : Prop := ∀ (q : ℕ) [NeZero q] (T : Type) [CommRing T] [IsDomain T] [IsLocalRing T], AIC T → IsUnit (q : T) →
  ∀ (A : Type) [CommRing A] [Algebra (Polynomial T) A] [Algebra T A] [IsScalarTower T (Polynomial T) A],
  SH A → IndEt (Polynomial T) A → ∀ i : ℤ, Subsingleton (Ht q (sp (FractionRing T ⊗[T] A)) 1 i)
end LateralTheory.EtaleFoundations.CongruenceLocalDecomposition


