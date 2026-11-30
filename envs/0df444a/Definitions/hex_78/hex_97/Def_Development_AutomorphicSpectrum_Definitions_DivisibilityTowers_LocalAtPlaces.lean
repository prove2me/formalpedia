-- Prove2me | Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
-- name    : Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:48:18.199224+00:00
-- url     : https://prove2.me/theorems/78974fef-5809-5228-ba7c-f262e5d655e6
-- title:
--   Local At Places
-- statement:
--   Definitions and structural lemmas for Local At Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/LocalAtPlaces.lean

import Mathlib
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_05.hex_84.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LaurentCechNerveLevelSpecTensorPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.Ar.Num
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Top
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsConjInvariantH IntersectionSystem)
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal divCycle cycEval intNumL)
noncomputable section
open Classical in

def vertAt {K : Type} [DecidableEq K] {ι : K → Type} (p : Nat.Primes) (P : Ideal (MvPolynomial (Σ k, ι k) ℤ))
    (f : MvPolynomial (Σ k, ι k) ℤ) (l : List (K → ℤ)) : ℤ :=
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  cycEval (fun W => if (C ((p : ℕ) : ℤ) : MvPolynomial (Σ k, ι k) ℤ) ∈ W then
    intNumL (ZMod p) (extTo (ZMod p) W) l else 0) (divCycle P f)
def AtPlacesOver (A : Type) [CommRing A] (Ω : Type) [Field Ω] [Algebra A Ω] (p : ℕ)
    (Pr : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O Ω], Prop) : Prop :=
  ∀ (m : Ideal A) [m.IsPrime], (p : A) ∈ m →
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra A O]
      [IsLocalization.AtPrime O m] [Algebra O Ω] [IsScalarTower A O Ω], Pr O
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
structure SecondRoots (M : RootModel Ψ N) where

  xdeg : Ψ × Fin N → M.K → ℤ

  x : ℝ → Ψ × Fin N → HermLine M.ι
  x_deg : ∀ t r, (x t r).a = xdeg r
  x_smooth : ∀ t r, IsSmoothHerm (x t r)
  x_conj : ∀ t r, IsConjInvariantH (x t r)

  f : Ψ × Fin N → MvPolynomial (Σ k, M.ι k) ℤ

  g : Ψ × Fin N → MvPolynomial (Σ k, M.ι k) ℤ
variable {M : RootModel Ψ N}
def SecondRoots.model (R : SecondRoots M) : RootModel Ψ N :=
  { M with xdeg := R.xdeg, x := R.x, x_deg := R.x_deg, x_smooth := R.x_smooth, x_conj := R.x_conj }
def SecondRoots.pairs (R : SecondRoots M) : LocPair M.ι ℤ (Ψ × Fin N) := ⟨M.xdeg, R.xdeg, R.f, R.g⟩
open Classical in

def SecondRoots.IsChange (R : SecondRoots M) (S : Finset Nat.Primes) : Prop :=
  R.pairs.IsVertOff M.P S ∧ ∀ t, 0 < t → R.pairs.IsIsometric M.P (M.x t) (R.x t)
open Classical in

def SecondRoots.LocalAt [DecidableEq Ψ] (R : SecondRoots M) (j p : ℕ) (φ : Equiv.Perm (Ψ ⊕ Ψ)) (O : Type) [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] (P : Ideal (MvPolynomial (Σ k, M.ι k) O)) : Prop :=
  FlagChernComparison P (dimFl Ψ N) p j φ (R.pairs.map (Int.castRingHom O)) ∧
    ∀ τ, PowerSumsVanish P (dimFl Ψ N) fun i : Fin N => R.xdeg (τ, i)
def SecondRoots.LocalAtPlaces [DecidableEq Ψ] (R : SecondRoots M) (j : ℕ) (S : Finset Nat.Primes)
    (φ : ℕ → Equiv.Perm (Ψ ⊕ Ψ)) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : IsDedekindDomain A) (_ : Module.Finite ℤ A) (_ : Algebra A M.Ω),
    Function.Injective (algebraMap A M.Ω) ∧ HasConstants ℤ A M.y ∧
    ∀ p ∈ S, AtPlacesOver A M.Ω p fun O _ _ _ _ => R.LocalAt j p (φ p) O (pointIdeal O M.y)
open Classical in

def LinkedTower [DecidableEq Ψ] (T : RootTower Ψ N) (II : IntersectionSystem) (φ : ℕ → Equiv.Perm (Ψ ⊕ Ψ)) : Prop :=
  ∀ B₀ B : ℕ, 2 ≤ B₀ → B₀ ≤ B → ∀ c, ∃ (M : RootModel Ψ N) (R : SecondRoots M) (S : Finset Nat.Primes),
    (∀ p : Nat.Primes, p ∈ S ↔ B₀ < (p : ℕ) ∧ (p : ℕ) ≤ B ∧ (p : ℕ) ∉ T.bad) ∧
    M.Converges II ∧ R.model.Converges II ∧
    (∀ F : RP Ψ N, M.PP II (toA F) = T.PPc II B₀ c F) ∧ (∀ F : RP Ψ N, R.model.PP II (toA F) = T.PPc II B c F) ∧
    (∀ F : RP Ψ N, M.geoFun (toA F) = (T.M B₀ c).geoFun (toA F)) ∧
    R.IsChange S ∧ R.LocalAtPlaces T.j S φ
end
end GlobalTheory.CompanionTheory.Ar.Num


