-- Prove2me | Definitions.hex_4d.hex_bd.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZarhinDualPolarisation_DualPolarisationOC
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZarhinDualPolarisation_DualPolarisationOC
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:01:16.977708+00:00
-- url     : https://prove2.me/theorems/4dbd5a7e-e454-5b36-8ad5-1884e8f54c4e
-- title:
--   Dual Polarisation OC
-- statement:
--   Definitions and structural lemmas for Dual Polarisation OC, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/ZarhinDualPolarisation/DualPolarisationOC.lean

import Definitions.hex_7b.hex_09.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_IsPolarisationOfRelAmple
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory.CechPic GlobalTheory.AbDual
open GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase (IsPrincipalPol sqToBase)
attribute [local instance] Over.cartesianMonoidalCategory
namespace PositivityTheory.Tls2.Zar3
open GlobalTheory.CompanionTheory.Hypotheses₂
def ZarhinStatement0 : Prop :=
  ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R]
    [Algebra R C], v.Integers R →
    ∀ (A : Over (Spec (CommRingCat.of R))) [GrpObj A] (L : LB A.left),
      IsAbelianScheme A → L.IsLB → Out.RelAmple A L →
      ∃ (P : Out.PolAV (Spec (CommRingCat.of R))) (i : A ⟶ P.A) (r : P.A ⟶ A),
        IsMonHom i ∧ IsMonHom r ∧ i ≫ r = 𝟙 A
def ZarhinSchemeOC : Prop :=
  ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R]
    [Algebra R C], v.Integers R →
    ∀ (A B : Over (Sp R)) [GrpObj A] [GrpObj B] (P : LB (A ⊗ B).left) (l : A ⟶ B),
      IsAbelianScheme A → IsAbelianScheme B → IsDual A B P → IsDual B A (swap P) →
      Zarhin.IsPolarisation A B P l →
        ∃ c : Pic (G4 (A ⊗ B) ⊗ G4 (A ⊗ B)).left, IsPrincipalPol (G4 (A ⊗ B)) c
def DualIsogenyOC : Prop :=
  ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R]
    [Algebra R C], v.Integers R →
    ∀ (A B : Over (Sp R)) [GrpObj A] [GrpObj B] (P : LB (A ⊗ B).left) (l : A ⟶ B),
      IsAbelianScheme A → IsAbelianScheme B → IsDual A B P → IsDual B A (swap P) →
      Zarhin.IsPolarisation A B P l →
        ∃ (n : ℕ) (l' : B ⟶ A), 0 < n ∧ IsMonHom l' ∧ l ≫ l' = 𝟙 A ^ n ∧ l' ≫ l = 𝟙 B ^ n
def DualPolarisationOC : Prop :=
  ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R]
    [Algebra R C], v.Integers R →
    ∀ (A B : Over (Sp R)) [GrpObj A] [GrpObj B] (P : LB (A ⊗ B).left) (l : A ⟶ B) (l' : B ⟶ A) (n : ℕ),
      IsAbelianScheme A → IsAbelianScheme B → IsDual A B P → IsDual B A (swap P) →
      Zarhin.IsPolarisation A B P l → 0 < n → IsMonHom l' → l ≫ l' = 𝟙 A ^ n → l' ≫ l = 𝟙 B ^ n →
        Zarhin.IsPolarisation B A (swap P) l'
def ZarhinMatrixOC : Prop :=
  ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R]
    [Algebra R C], v.Integers R →
    ∀ (A B : Over (Sp R)) [GrpObj A] [GrpObj B] (P : LB (A ⊗ B).left) (l : A ⟶ B) (l' : B ⟶ A) (n : ℕ),
      IsAbelianScheme A → IsAbelianScheme B → IsDual A B P → IsDual B A (swap P) →
      Zarhin.IsPolarisation A B P l → Zarhin.IsPolarisation B A (swap P) l' → 0 < n →
      l ≫ l' = 𝟙 A ^ n → l' ≫ l = 𝟙 B ^ n →
        ∃ c : Pic (G4 (A ⊗ B) ⊗ G4 (A ⊗ B)).left, IsPrincipalPol (G4 (A ⊗ B)) c
def SymmetricBundleOC : Prop :=
  ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R]
    [Algebra R C], v.Integers R → ∀ (A : Over (Sp R)) [GrpObj A], IsAbelianScheme A →
      ∀ c : Pic (A ⊗ A).left, IsPrincipalPol A c →
        ∃ (L : LB A.left) (hL : L.IsLB), Out.Rigidified A L ∧ Out.Sym A L ∧ Out.RelAmple A L ∧ Out.KTriv A L ∧
          c = lam (cls L hL) (fst A A) (snd A A)
end PositivityTheory.Tls2.Zar3


