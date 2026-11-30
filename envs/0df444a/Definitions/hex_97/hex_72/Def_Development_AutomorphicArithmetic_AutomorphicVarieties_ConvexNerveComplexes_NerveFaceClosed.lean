-- Prove2me | Definitions.hex_97.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveFaceClosed
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveFaceClosed
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:56:08.342867+00:00
-- url     : https://prove2.me/theorems/97729091-a8db-55af-895b-b670674bd5fb
-- title:
--   Nerve Face Closed
-- statement:
--   Definitions and structural lemmas for Nerve Face Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/NerveFaceClosed.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set
namespace UpperTheory.V.ConeExtensionAcyclic
abbrev Ch (I : Type*) (n : ℕ) := (Fin n → I) →₀ ℤ
noncomputable def bd (I : Type*) (n : ℕ) : Ch I (n + 1) →ₗ[ℤ] Ch I n :=
  Finsupp.linearCombination ℤ fun t : Fin (n + 1) → I =>
    ∑ j : Fin (n + 1), ((-1 : ℤ) ^ (j : ℕ)) • Finsupp.single (t ∘ j.succAbove) (1 : ℤ)
def FaceClosed {I : Type*} (S : ∀ n, Set (Fin n → I)) : Prop :=
  ∀ n (t : Fin (n + 1) → I), t ∈ S (n + 1) → ∀ j : Fin (n + 1), t ∘ j.succAbove ∈ S n
def Acyc {I : Type*} (S : ∀ n, Set (Fin n → I)) : Prop :=
  (∀ c ∈ Finsupp.supported ℤ ℤ (S 0), ∃ b ∈ Finsupp.supported ℤ ℤ (S 1), bd I 0 b = c) ∧
  ∀ n, ∀ c ∈ Finsupp.supported ℤ ℤ (S (n + 1)), bd I n c = 0 →
    ∃ b ∈ Finsupp.supported ℤ ℤ (S (n + 2)), bd I (n + 1) b = c
def nerve {I F : Type*} (X : Set F) (A : I → Set F) (n : ℕ) : Set (Fin n → I) :=
  {t | ∃ x ∈ X, ∀ j, x ∈ A (t j)}
section Poly
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def poly (q : Y → E →L[ℝ] ℝ) : Set E := {h | ∀ y, 1 ≤ q y h}
def LocFin (q : Y → E →L[ℝ] ℝ) : Prop :=
  ∀ h ∈ poly q, ∃ S : Set Y, S.Finite ∧ ∀ᶠ h' in nhds h, ∀ y ∉ S, 1 < q y h'
def IsVert (q : Y → E →L[ℝ] ℝ) (h : E) : Prop :=
  h ∈ poly q ∧ ∀ k : E, (∀ y, q y h = 1 → q y k = 0) → k = 0
abbrev Vert (q : Y → E →L[ℝ] ℝ) := {h : E // IsVert q h}
def posDual (T : Set E) : Set (E →L[ℝ] ℝ) := {x | ∀ k ∈ T, k ≠ 0 → 0 < x k}
def normalCone (q : Y → E →L[ℝ] ℝ) (h : E) : Set (E →L[ℝ] ℝ) :=
  {x | ∀ h' ∈ poly q, x h ≤ x h'}
def simp (q : Y → E →L[ℝ] ℝ) (T : Set E) (n : ℕ) : Set (Fin n → Vert q) :=
  nerve (posDual T) (fun v : Vert q => normalCone q v.1) n
structure Good (q : Y → E →L[ℝ] ℝ) (T : Set E) : Prop where
  locFin : LocFin q
  nonempty : (poly q).Nonempty
  closed : IsClosed T
  smul_mem : ∀ c : ℝ, 0 < c → ∀ k ∈ T, c • k ∈ T
  sub : poly q ⊆ T
  pos : (posDual T).Nonempty
end Poly
end UpperTheory.V.ConeExtensionAcyclic


