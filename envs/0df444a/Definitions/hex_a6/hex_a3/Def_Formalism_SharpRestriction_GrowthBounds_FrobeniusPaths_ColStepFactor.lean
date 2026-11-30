-- Prove2me | Definitions.hex_a6.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColStepFactor
-- name    : Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColStepFactor
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T08:34:52.937937+00:00
-- url     : https://prove2.me/theorems/a6a3a325-fe42-5534-a9c1-790e602a4b91
-- title:
--   Col Step Factor
-- statement:
--   Definitions and structural lemmas for Col Step Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColStepFactor.lean

import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.LemmaBAlt
section Sym
variable {N r K : ℕ}
def condUS (LL : LiftLetters (Fin N)) (i : Fin N) (b : Fin (r + K)) : Prop :=
  (LL.vec i = true ∧ r ≤ b.val) ∨ (LL.vec i = false ∧ b.val < r)
open Classical in

def nomL (R : Type) [CommRing R] (LL : LiftLetters (Fin N)) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (i : Fin N) :
    Fin (r + K) → MvPolynomial (Fin N × Fin (r + K)) R :=
  fun b => if (condUS LL i b ↔ IsCostly mu c i) then X (i, b) else 0
def SgW (R : Type) [CommRing R] (LL : LiftLetters (Fin N)) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) :
    ℕ → Finset (Fin (r + K)) → MvPolynomial (Fin N × Fin (r + K)) R
  | 0 => extOne
  | j + 1 =>
    if h : j < N then
      colStep c (colH (mu ⟨j, by omega⟩) c) (colH (mu ⟨j + 1, by omega⟩) c) (nomL R LL mu c ⟨j, h⟩) (SgW R LL mu c j)
    else SgW R LL mu c j
open Classical in

def oS (p : ℕ) (pos : Fin N → ℤ) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (j : ℕ) (s : ℤ) : ℕ :=
  ∑ i : Fin N, if i.val < j ∧ IsCostly mu c i then p ^ (s - pos i).toNat else 0
end Sym
section Fac
variable {R R' : Type*} [CommRing R] [CommRing R'] {k : ℕ}
end Fac
section Ana
variable (p : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r K : ℕ}
def piS (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (pos : Fin N → ℤ) (s : ℤ) :
    MvPolynomial (Fin N × Fin (r + K)) ℤ →+* MvPolynomial (Fin N × Fin (r + K)) (FF O) :=
  eval₂Hom (Int.castRingHom _) (fun v => X v ^ p ^ (s - pos v.1).toNat)
def yO (w : O) (LL : LiftLetters (Fin N)) (i : Fin N) (b : Fin (r + K)) : MvPolynomial (Fin N × Fin (r + K)) O :=
  C (dW O w LL r i b) * X (i, b)
def SgVanish (LL : LiftLetters (Fin N)) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) : Prop :=
  ∀ (j : ℕ) (h : j < N), IsCostly mu c ⟨j, h⟩ → ∀ m, ¬ condUS LL ⟨j, h⟩ m → ∀ J : Finset (Fin (r + K)),
    (((colH (mu ⟨j, by omega⟩) c < colH (mu ⟨j + 1, by omega⟩) c ∧ 1 ≤ c) ∨
        (colH (mu ⟨j + 1, by omega⟩) c < colH (mu ⟨j, by omega⟩) c ∧ ¬ 1 ≤ c)) → m ∈ J →
      SgW ℤ LL mu c j (J.erase m) = 0) ∧
    (((colH (mu ⟨j, by omega⟩) c < colH (mu ⟨j + 1, by omega⟩) c ∧ ¬ 1 ≤ c) ∨
        (colH (mu ⟨j + 1, by omega⟩) c < colH (mu ⟨j, by omega⟩) c ∧ 1 ≤ c)) → m ∉ J →
      SgW ℤ LL mu c j (insert m J) = 0)
end Ana
end Formalism.MainNotions.LemmaBAlt


