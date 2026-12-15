-- Prove2me | Definitions.hex_af.hex_2b.Def_NCTBatch158
-- name    : NCTBatch158
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:34:34.175883+00:00
-- url     : https://prove2.me/theorems/af2b7b1d-a969-5fc4-bd2d-b7983cbf53b9
-- title:
--   Permutation observables for the magic square checks
-- statement:
--   The binary and magic square measurements of the honest strategy are represented by signed permutations. The resulting relations imply completeness of the corresponding game presentation.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Tailored/Intro/PresentationTyped.lean
--   Companion modules in the same revision include MIPRE.Tailored.Intro.Binary.

import Definitions.hex_0a.hex_d6.Def_NCTBatch136
import Definitions.hex_b3.hex_7c.Def_NCTBatch075
import Definitions.hex_fc.hex_03.Def_NCTBatch127

/- MIPRE.Tailored.Intro.Binary -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Binary measurements and the Magic Square grid as permutation observables

The Pauli basis test's honest strategy answers its probe and Magic Square questions with the
two-outcome measurements `½(1 ± O)` of observables `O` (`MIPRE.LCS.observableToProjector`),
the observables being Weyl operators on the register and, for the Magic Square, the nine
entries of `HonestMagicSquare.grid` on the register and one ancilla qubit. This file shows:

* `encObs_observableToProjector`: an answer bit that reads the outcome, possibly flipped, has
  observable `±O`; one that ignores it has observable `±1`;
* `isSignedPerm_pauliX`, `isSignedPerm_pauliZ`: the qubit Paulis `X` and `Z` are signed
  permutations (unlike `Y`, which is why the Mermin–Peres grid is not a ZPC strategy);
* `isSignedPerm_grid`: so are the nine entries of the grid, when `A` and `B` are.
-/

namespace MIPRE.Tailored

open Finset Matrix
open scoped Kronecker

/-! ## Binary measurements -/

section Binary

variable {R : Type*} [Ring R] [Algebra ℂ R] {k : ℕ}

theorem univ_zmod_two : (univ : Finset (ZMod 2)) = {0, 1} := by decide

theorem observableSign_eq_bitSign (b : ZMod 2) :
    LCS.observableSign b = bitSign (decide (b = 1)) := by
  fin_cases b <;> rfl

/-- **A bit reading the outcome of `½(1 ± O)`, flipped by `c`, has observable `(-1)^c O`.** -/
theorem encObs_observableToProjector (O : R) (enc : ZMod 2 → Fin k → Bool) (i : Fin k)
    (c : Bool) (h : ∀ b, enc b i = xor c (decide (b = 1))) :
    encObs (LCS.observableToProjector O) enc i = bitSign c • O := by
  rw [encObs, pvmObs, univ_zmod_two, Finset.sum_pair (by decide)]
  simp only [h, LCS.observableToProjector, LCS.observableSign]
  cases c <;> simp [bitSign] <;> module

/-- **A bit ignoring the outcome of `½(1 ± O)` has observable `±1`.** -/
theorem encObs_observableToProjector_const (O : R) (enc : ZMod 2 → Fin k → Bool) (i : Fin k)
    (c : Bool) (h : ∀ b, enc b i = c) :
    encObs (LCS.observableToProjector O) enc i = bitSign c • 1 := by
  rw [encObs, pvmObs, univ_zmod_two, Finset.sum_pair (by decide)]
  simp only [h, LCS.observableToProjector, LCS.observableSign]
  simp only [↓reduceIte, one_ne_zero]
  module

end Binary

/-! ## The qubit Paulis and the grid -/

theorem pauliX_eq : LCS.Pauli.X = signedPermMatrix (Equiv.swap 0 1) fun _ => false := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LCS.Pauli.X, signedPermMatrix, bitSign]

theorem pauliZ_eq : LCS.Pauli.Z = signedPermMatrix 1 fun j => decide (j = 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LCS.Pauli.Z, signedPermMatrix, bitSign]

theorem isSignedPerm_pauliX : IsSignedPerm LCS.Pauli.X := ⟨_, _, pauliX_eq⟩

theorem isSignedPerm_pauliZ : IsSignedPerm LCS.Pauli.Z := ⟨_, _, pauliZ_eq⟩

theorem isDiag_pauliZ : LCS.Pauli.Z.IsDiag := by
  rw [pauliZ_eq, isDiag_signedPermMatrix_iff]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **The nine observables of the Magic Square grid are signed permutations** when `A` and `B`
are. -/
theorem isSignedPerm_grid {A B : Matrix I I ℂ} (hA : IsSignedPerm A) (hB : IsSignedPerm B)
    (j : Fin 9) : IsSignedPerm (Introspection.HonestMagicSquare.grid A B j) := by
  fin_cases j <;> simp only [Introspection.HonestMagicSquare.grid]
  · exact hA.kronecker IsSignedPerm.one
  · exact IsSignedPerm.one.kronecker isSignedPerm_pauliX
  · exact hA.kronecker isSignedPerm_pauliX
  · exact IsSignedPerm.one.kronecker isSignedPerm_pauliZ
  · exact hB.kronecker IsSignedPerm.one
  · exact hB.kronecker isSignedPerm_pauliZ
  · exact hA.kronecker isSignedPerm_pauliZ
  · exact hB.kronecker isSignedPerm_pauliX
  · exact (hA.mul hB).kronecker (isSignedPerm_pauliZ.mul isSignedPerm_pauliX)

end MIPRE.Tailored

end

/- MIPRE.Tailored.Intro.PresentationTyped -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Completeness of a presentation from a typed strategy

`hasPerfectZPC_presented` takes a perfect PCC strategy of the detyped game. The detyped game of
this repository is `CL.Detyping.game`, and its perfect PCC strategies come from typed ones by
`CL.Detyping.complete`: the typed measurement at the question a view decodes to, and the
measurement concentrated on a fixed answer `a₀` off the decodable views. Its bit observables
along the encoding are those of the typed measurement at decodable views, and there are none
elsewhere (the detyped tailored game has no answer bits there). So the hypotheses of
`hasPerfectZPC_presented` reduce to typed ones (`hasPerfectZPC_presented_typed`).
-/

namespace MIPRE.Tailored

open Cost MIPRE.CL MIPRE.CL.Detyping Classical

variable {T ι : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι]
  (E : T → T → Prop) [DecidableRel E] {B ℓ : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem decodeQuestion_eq_some {x : Coord T ι → ZMod 2} {w : Bool} {q : Question T ι}
    (h : decodeQuestion E x = some (w, q)) : typeOf E x = some q.1 ∧ q.2 = pull .inr x := by
  unfold decodeQuestion at h
  unfold typeOf
  cases hd : decodeView E (pull .inl x) with
  | none => simp [hd] at h
  | some wu =>
    simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem decodeQuestion_eq_none {x : Coord T ι → ZMod 2} (h : decodeQuestion E x = none) :
    typeOf E x = none := by
  unfold decodeQuestion at h
  unfold typeOf
  cases hd : decodeView E (pull .inl x) with
  | none => rfl
  | some wu => simp [hd] at h

variable (hE : ∀ u v, E u v → E v u) (hne : (Graph.edges E).Nonempty)
  (P : Bool → T → CLFun (ZMod 2) ι ℓ) (hP : ∀ w t, (P w t).ExactlyOn Finset.univ) (hℓ : 0 < ℓ)
  (Dt : Question T ι → Question T ι → Verifier.Answers B → Verifier.Answers B → Bool)
  (D : TypedData T ι)

include hE hP hℓ in
/-- **Completeness of the presentation from a typed strategy.** -/
theorem hasPerfectZPC_presented_typed
    (encT : Question T ι → Verifier.Answers B → BitStr)
    (okT : Question T ι → Verifier.Answers B → Prop) (a₀ : Verifier.Answers B)
    (hlen : ∀ u a, okT u a → (encT u a).length = D.lenR u.1 + D.lenL u.1)
    (h : ∀ u v a b, E u.1 v.1 → okT u a → okT v b → Dt u v a b = true →
      D.Accepts u v (encT u a) (encT v b))
    (R : SyncStrategy (typedGame E hne P Dt).doubled) (hR : R.IsPCC) (hval : R.value = 1)
    (hsupp : ∀ q a, ¬okT q.2 a → R.P.M q a = 0)
    (hperm : ∀ q (i : ℕ), IsSignedPerm
      (pvmObs (R.P.M q) fun a => bitSign ((encT q.2 a).getD i false)))
    (hdiag : ∀ q (i : ℕ), i < D.lenR q.2.1 →
      (pvmObs (R.P.M q) fun a => bitSign ((encT q.2 a).getD i false)).IsDiag) :
    (presented E (game E P Dt) D).doubled.HasPerfectZPC := by
  refine hasPerfectZPC_presented E (game E P Dt) Dt (fun _ _ _ _ => rfl) D a₀ hlen h
    (complete E hne P Dt R a₀) (complete_isPCC E hE hne P hP hℓ Dt R hR a₀)
    (complete_value E hE hne P hP hℓ Dt R hval a₀) ?_ ?_ ?_
  · rintro ⟨w, x⟩ a ha
    change (match decodeQuestion E x with
      | some q => R.P.M q a
      | none => if a = a₀ then 1 else 0) = 0
    cases hd : decodeQuestion E x with
    | none =>
      have ht := decodeQuestion_eq_none E hd
      have : a ≠ a₀ := fun hh => ha ⟨fun t htt => by simp [ht] at htt, fun _ => hh⟩
      simp [this]
    | some wq =>
      obtain ⟨w', q⟩ := wq
      obtain ⟨ht, hq⟩ := decodeQuestion_eq_some E hd
      apply hsupp
      intro hok
      apply ha
      refine ⟨fun t htt => ?_, fun hn => by simp [ht] at hn⟩
      rw [ht] at htt
      cases htt
      rw [← hq]
      exact hok
  · rintro ⟨w, x⟩ i
    have hi := i.2
    change (i : ℕ) < (presented E (game E P Dt) D).len x at hi
    cases hd : decodeQuestion E x with
    | none =>
      exfalso
      have ht := decodeQuestion_eq_none E hd
      have hl : (presented E (game E P Dt) D).len x = 0 := by
        simp [TailoredGame.len, TypedData.detype, ht]
      omega
    | some wq =>
      obtain ⟨w', q⟩ := wq
      obtain ⟨ht, hq⟩ := decodeQuestion_eq_some E hd
      have hM : (complete E hne P Dt R a₀).P.M (w, x) = R.P.M (w', q) := by
        funext a
        change (match decodeQuestion E x with
          | some q => R.P.M q a
          | none => if a = a₀ then 1 else 0) = _
        rw [hd]
      have e : encObs (R.P.M (w', q)) (encV E (game E P Dt) D encT x) i =
          pvmObs (R.P.M (w', q)) fun a => bitSign ((encT q a).getD i false) := by
        simp only [encObs, encV, vecOf, TypedData.encD, ht, ← hq]
      change IsSignedPerm (encObs ((complete E hne P Dt R a₀).P.M (w, x))
        (encV E (game E P Dt) D encT x) i)
      simp only [complete, hd]
      have h1 := hperm (w', q) i
      rw [← e] at h1
      exact h1
  · rintro ⟨w, x⟩ i hi
    have hi' := i.2
    change (i : ℕ) < (presented E (game E P Dt) D).len x at hi'
    change (i : ℕ) < (presented E (game E P Dt) D).lenR x at hi
    cases hd : decodeQuestion E x with
    | none =>
      exfalso
      have ht := decodeQuestion_eq_none E hd
      have hl : (presented E (game E P Dt) D).len x = 0 := by
        simp [TailoredGame.len, TypedData.detype, ht]
      omega
    | some wq =>
      obtain ⟨w', q⟩ := wq
      obtain ⟨ht, hq⟩ := decodeQuestion_eq_some E hd
      have hM : (complete E hne P Dt R a₀).P.M (w, x) = R.P.M (w', q) := by
        funext a
        change (match decodeQuestion E x with
          | some q => R.P.M q a
          | none => if a = a₀ then 1 else 0) = _
        rw [hd]
      have e : encObs (R.P.M (w', q)) (encV E (game E P Dt) D encT x) i =
          pvmObs (R.P.M (w', q)) fun a => bitSign ((encT q a).getD i false) := by
        simp only [encObs, encV, vecOf, TypedData.encD, ht, ← hq]
      have hr : (presented E (game E P Dt) D).lenR x = D.lenR q.1 := by
        simp [TypedData.detype, ht]
      change (encObs ((complete E hne P Dt R a₀).P.M (w, x))
        (encV E (game E P Dt) D encT x) i).IsDiag
      simp only [complete, hd]
      have h1 := hdiag (w', q) i (hr ▸ hi)
      rw [← e] at h1
      exact h1

end MIPRE.Tailored

end


