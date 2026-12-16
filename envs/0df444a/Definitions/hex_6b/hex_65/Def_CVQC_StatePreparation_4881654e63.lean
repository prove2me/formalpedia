-- Prove2me | Definitions.hex_6b.hex_65.Def_CVQC_StatePreparation_4881654e63
-- name    : CVQC_StatePreparation_4881654e63
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T19:23:25.473223+00:00
-- url     : https://prove2.me/theorems/6b653358-d0c4-5a5f-8cbb-10ce1046d4b2
-- title:
--   Native Bell measurement kernel for the Hadamard–nonlocality test
-- statement:
--   - **HN Native Bell Kernel.** A matrix entry for the Bell rotation, with XX first and ZZ second.
--
--   The corresponding formal source files are [Lem_QSampVerif_HNNativeBellKernel](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeBellKernel.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeBellKernel.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_8c.hex_20.Def_CVQC_StatePreparation_bdff5b77db



set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

/-- A matrix entry for the Bell rotation, with XX first and ZZ second. -/
def bellKernel (out₁ out₂ in₁ in₂ : Bool) : ℂ :=
  if out₂ = xor in₂ in₁ then hMat out₁ in₁ else 0

/-- Rotations on disjoint edges give the product of all Bell matrix entries
and preserve every spectator basis bit outside those edges. -/
theorem pairRotations_single {n r : ℕ} (e : Fin r × Bool ↪ Fin n)
    (w : List (Fin r)) (hw : w.Nodup) (y x : Qubits n) :
    w.foldl (fun φ i => pairBellAmplitude (e (i, false)) (e (i, true)) φ) (Pi.single y 1) x =
      if ∀ j, (¬∃ i ∈ w, ∃ b, e (i, b) = j) → x j = y j then
        ∏ i ∈ w.toFinset, bellKernel (x (e (i, false))) (x (e (i, true)))
          (y (e (i, false))) (y (e (i, true)))
      else 0 := by
  induction w using List.reverseRecOn generalizing x with
  | nil =>
    change (Pi.single y 1 : QState n) x = _
    have he : (∀ j, (¬∃ i ∈ ([] : List (Fin r)), ∃ b, e (i, b) = j) → x j = y j) ↔ x = y := by
      simp [funext_iff]
    rw [if_congr he rfl rfl]
    by_cases h : x = y
    · subst x
      simp
    · simp [Pi.single, h]
  | append_singleton w i ih =>
    have hParts := List.nodup_append.mp hw
    have hi : i ∉ w := fun h => hParts.2.2 i h i List.mem_cons_self rfl
    let a := e (i, false)
    let b := e (i, true)
    let u := Function.update (Function.update x a (y a)) b (xor (x b) (y a))
    let old := w.foldl (fun φ j => pairBellAmplitude (e (j, false)) (e (j, true)) φ) (Pi.single y (1 : ℂ))
    let p (x : Qubits n) := ∀ j, (¬∃ t ∈ w, ∃ c, e (t, c) = j) → x j = y j
    let q := ∀ j, (¬∃ t ∈ w ++ [i], ∃ c, e (t, c) = j) → x j = y j
    have hAB : a ≠ b := fun h => Bool.false_ne_true (congrArg Prod.snd (e.injective h))
    have hOff (c : Bool) : ¬∃ t ∈ w, ∃ d, e (t, d) = e (i, c) := by
      rintro ⟨t, ht, d, he⟩
      have he' : t = i := congrArg Prod.fst (e.injective he)
      exact hi (he' ▸ ht)
    have hStable (j : Fin n) (ha : j ≠ a) (hb : j ≠ b) : u j = x j := by
      unfold u
      rw [Function.update_of_ne hb, Function.update_of_ne ha]
    have hParity : xor (x b) (y a) = y b ↔ x b = xor (y b) (y a) := by
      cases x b <;> cases y a <;> cases y b <;> decide
    have hGood : p u ↔ x b = xor (y b) (y a) ∧ q := by
      constructor
      · intro hu
        have hAtB := hu b (hOff true)
        change Function.update (Function.update x a (y a)) b (xor (x b) (y a)) b = y b at hAtB
        rw [Function.update_self] at hAtB
        refine ⟨hParity.mp hAtB, ?_⟩
        intro j hj
        have ha : j ≠ a := fun he => hj ⟨i, by simp, false, he.symm⟩
        have hb : j ≠ b := fun he => hj ⟨i, by simp, true, he.symm⟩
        have hRest : ¬∃ t ∈ w, ∃ c, e (t, c) = j :=
          fun ⟨t, ht, c, he⟩ => hj ⟨t, List.mem_append_left _ ht, c, he⟩
        exact (hStable j ha hb).symm.trans (hu j hRest)
      · rintro ⟨hb, hx⟩ j hj
        by_cases hja : j = a
        · subst j
          unfold u
          rw [Function.update_of_ne hAB, Function.update_self]
        · by_cases hjb : j = b
          · subst j
            unfold u
            rw [Function.update_self]
            exact hParity.mpr hb
          · rw [hStable j hja hjb]
            apply hx j
            rintro ⟨t, ht, c, he⟩
            rcases List.mem_append.mp ht with ht | ht
            · exact hj ⟨t, ht, c, he⟩
            · obtain rfl := List.mem_singleton.mp ht
              cases c
              · exact hja he.symm
              · exact hjb he.symm
    have hAlt (z : Bool) (hz : z ≠ y a) :
        ¬p (Function.update (Function.update x a z) b (xor (x b) z)) := by
      intro h
      have he := h a (hOff false)
      rw [Function.update_of_ne hAB, Function.update_self] at he
      exact hz he
    have hProd :
        (∏ j ∈ w.toFinset, bellKernel (u (e (j, false))) (u (e (j, true)))
          (y (e (j, false))) (y (e (j, true)))) =
        ∏ j ∈ w.toFinset, bellKernel (x (e (j, false))) (x (e (j, true)))
          (y (e (j, false))) (y (e (j, true))) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hne (s t : Bool) : e (j, s) ≠ e (i, t) := by
        intro he
        have he' : j = i := congrArg Prod.fst (e.injective he)
        exact hi (he' ▸ List.mem_toFinset.mp hj)
      rw [hStable _ (hne false false) (hne false true), hStable _ (hne true false) (hne true true)]
    have hSet : (w ++ [i]).toFinset = insert i w.toFinset := by ext j; simp
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change pairBellAmplitude a b old x = _
    unfold pairBellAmplitude
    rw [Finset.sum_eq_single (y a)]
    · have hOld := ih hParts.1 u
      change old u = if p u then _ else _ at hOld
      rw [hOld, hSet, Finset.prod_insert (by simpa using hi)]
      change hMat (x a) (y a) * (if p u then _ else _) =
        if q then bellKernel (x a) (x b) (y a) (y b) * _ else 0
      by_cases hb : x b = xor (y b) (y a)
      · by_cases hx : q
        · rw [if_pos (hGood.mpr ⟨hb, hx⟩), hProd, if_pos hx, bellKernel, if_pos hb]
        · rw [if_neg (fun hp => hx (hGood.mp hp).2), mul_zero, if_neg hx]
      · rw [if_neg (fun hp => hb (hGood.mp hp).1), mul_zero, bellKernel, if_neg hb, zero_mul]
        split <;> rfl
    · intro z _ hz
      have hOld := ih hParts.1 (Function.update (Function.update x a z) b (xor (x b) z))
      change old (Function.update (Function.update x a z) b (xor (x b) z)) =
        if p (Function.update (Function.update x a z) b (xor (x b) z)) then _ else _ at hOld
      rw [hOld, if_neg (hAlt z hz), mul_zero]
    · simp

def bellEdgeBank {n : ℕ} (L : BasisLayout n) (s : Bool) : Fin 4 × Bool ↪ Fin n where
  toFun p := L.data (if p.2 then (pairWire s p.1).2 else (pairWire s p.1).1)
  inj' p q h := by
    obtain ⟨i, u⟩ := p
    obtain ⟨j, v⟩ := q
    have he := congrArg Fin.val (L.data.injective h)
    cases u <;> cases v
    · change s.toNat + 2 * i.val = s.toNat + 2 * j.val at he
      exact Prod.ext (show i = j from Fin.ext (by omega)) rfl
    · change s.toNat + 2 * i.val = s.toNat + 2 * j.val + 1 at he
      omega
    · change s.toNat + 2 * i.val + 1 = s.toNat + 2 * j.val at he
      omega
    · change s.toNat + 2 * i.val + 1 = s.toNat + 2 * j.val + 1 at he
      exact Prod.ext (show i = j from Fin.ext (by omega)) rfl

@[simp] theorem bellEdgeBank_first {n : ℕ} (L : BasisLayout n) (s : Bool) (i : Fin 4) :
    bellEdgeBank L s (i, false) = L.data (pairWire s i).1 := rfl

@[simp] theorem bellEdgeBank_second {n : ℕ} (L : BasisLayout n) (s : Bool) (i : Fin 4) :
    bellEdgeBank L s (i, true) = L.data (pairWire s i).2 := rfl

/-- The actual brick-wall Bell rotation has its four precise two-wire
coefficients, with all data not used by the matching preserved. -/
theorem rotatedBell_single {m : ℕ} (L : BasisLayout m) (s : Bool) (y x : Qubits m) :
    rotatedBell L s (Pi.single y 1) x =
      if ∀ j, (¬∃ i : Fin 4, ∃ b, bellEdgeBank L s (i, b) = j) → x j = y j then
        ∏ i : Fin 4, bellKernel
          (x (L.data (pairWire s i).1)) (x (L.data (pairWire s i).2))
          (y (L.data (pairWire s i).1)) (y (L.data (pairWire s i).2))
      else 0 := by
  have he := pairRotations_single (bellEdgeBank L s) (List.finRange 4) (List.nodup_finRange _) y x
  have hSet : (List.finRange 4).toFinset = Finset.univ := by ext i; simp
  simpa only [rotatedBell, hSet, List.mem_finRange, true_and,
    bellEdgeBank_first, bellEdgeBank_second] using he

end

end QSampVerif.HNTest.NativeMeasurement


