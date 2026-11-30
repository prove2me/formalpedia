-- Prove2me | Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T06:31:39.351535+00:00
-- url     : https://prove2.me/theorems/29e7bb45-c607-4258-b1c0-7217db5c6047
-- title:
--   Tops Choice Part A
-- statement:
--   Definitions and structural lemmas for Tops Choice Part A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.S.Inh
section TopsChoicePartA
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
def degenerateLevel : Lev where
  k0 := 0
  r := 0
  z := 0
  z' := 0
  Wp := ℂ
  Wq := ℂ
  π := fun _ => 0
  π' := fun _ => 0
  μsec := fun _ => 0
def degenerateContext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (B : Base E) (r : ℕ) : Ctx B r where
  Dom := ∅
  cls := ∅
  clsF := ∅
  beta := fun _ _ => 0
  P := fun _ _ => 0
  Q := fun _ _ _ _ _ => 0
  AA := ∅
  RR := fun _ _ _ _ _ => 0
  TT := fun _ _ _ _ _ _ _ _ => 0
  qw := fun _ _ => 0
  uw := fun _ _ _ _ => 0
def RadialOperatorsWellDefinedOnGerms (L : Lev) : Prop :=
  ∀ (Y : ℂ) (a b : Fin 2), ∀ J₁ ∈ L.KKop, ∀ J₂ ∈ L.KKop, ∀ U : Set (Fin (L.r + 1) → ℂ), IsOpen U → U ⊆ L.BD →
    (∀ x ∈ U, L.B J₁ x = L.B J₂ x) → ∀ x ∈ U, L.B (L.QQ Y a b J₁) x = L.B (L.QQ Y a b J₂) x
open Classical in

def germRadialPart (L : Lev) (Y : ℂ) (a b : Fin 2) : L.POp := fun φ x =>
  if h : ∃ J, J ∈ L.KKop ∧ ∃ U : Set (Fin (L.r + 1) → ℂ), IsOpen U ∧ x ∈ U ∧ U ⊆ L.BD ∧ ∀ y ∈ U, φ y = L.B J y
  then L.B (L.QQ Y a b h.choose) x else 0
def negativeBasisVector (k0 r : ℕ) : Vec k0 r := bvec (wI (k0 + 1) r (Fin.last (k0 + 1)))
def hyperbolicU11Element (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-star ζ, ((Real.sqrt (Complex.normSq ζ - 1) : ℝ) : ℂ); ((Real.sqrt (Complex.normSq ζ - 1) : ℝ) : ℂ), -ζ]
def bigCellSectionMatrix (k0 : ℕ) (ζ : ℂ) : Matrix (Fin (k0 + 1 + 1)) (Fin (k0 + 1 + 1)) ℂ :=
  (Matrix.fromBlocks 1 0 0 (hyperbolicU11Element ζ)).submatrix (finSumFinEquiv (m := k0) (n := 2)).symm
    (finSumFinEquiv (m := k0) (n := 2)).symm
def upperBlockOfMatrix (k0 r : ℕ) (g : Mat k0 r) : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ :=
  fun i j => g (wI (k0 + 1) r i.castSucc) (wI (k0 + 1) r j.castSucc)
def levelFromCompactRepresentations (k0 r : ℕ) (Hp Hq : Type) [NormedAddCommGroup Hp] [InnerProductSpace ℂ Hp] [FiniteDimensional ℂ Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℂ Hq] [FiniteDimensional ℂ Hq]
    (σ : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ → (Hp →L[ℂ] Hp))
    (σ' : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ → (Hq →L[ℂ] Hq)) : Lev where
  k0 := k0
  r := r
  z := negativeBasisVector k0 r
  z' := negativeBasisVector k0 r
  Wp := Hp
  Wq := Hq
  π := fun g => σ (upperBlockOfMatrix k0 r g)
  π' := fun g => σ' (upperBlockOfMatrix k0 r g)
  μsec := bigCellSectionMatrix k0
section LG
variable (k0 r : ℕ) (Hp Hq : Type) [NormedAddCommGroup Hp] [InnerProductSpace ℂ Hp] [FiniteDimensional ℂ Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℂ Hq] [FiniteDimensional ℂ Hq]
    (σ : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ → (Hp →L[ℂ] Hp))
    (σ' : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ → (Hq →L[ℂ] Hq))
end LG
def powerCharacterU1 (m : ℕ) : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℂ → (ℂ →L[ℂ] ℂ) :=
  fun h => (h 0 0) ^ m • ContinuousLinearMap.id ℂ ℂ
def rankOneLevel (r m m' : ℕ) : Lev := levelFromCompactRepresentations 0 r ℂ ℂ (powerCharacterU1 m) (powerCharacterU1 m')
def HighestWeightRepExists (k : ℕ) (u : Fin k → ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (σ : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H)), Formalism.MainNotions.S.IsHCTypeU k u σ
section Two
variable (k0 r : ℕ) (Hp Hq : Type) [NormedAddCommGroup Hp] [InnerProductSpace ℂ Hp] [FiniteDimensional ℂ Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℂ Hq] [FiniteDimensional ℂ Hq]
    (σ : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ → (Hp →L[ℂ] Hp))
    (σ' : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ → (Hq →L[ℂ] Hq))
variable (u u' : Fin (k0 + 1) → ℝ) (I : Set ℝ)
end Two
def HighestWeightTheoremUnitary (k : ℕ) : Prop := ∀ u : Fin k → ℝ, IsHCParam u → HighestWeightRepExists k u
section GenSec
variable (k r : ℕ)
variable {k r}
end GenSec
section GenSec2
end GenSec2
section HaarCompact
variable (k r : ℕ)
variable {k r}
end HaarCompact
section HaarClosed
variable {k r : ℕ}
def UnipotentEntryCondition (k r : ℕ) (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) : Prop :=
  ∀ i j : Fin (2 * r + k + 1), j.val ≤ r + k → (j.val ≤ i.val ∨ r ≤ i.val) → g i j = if i = j then 1 else 0
end HaarClosed
end TopsChoicePartA
end Formalism.MainNotions.S.Inh


