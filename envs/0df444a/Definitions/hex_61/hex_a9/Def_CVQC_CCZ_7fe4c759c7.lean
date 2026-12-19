-- Prove2me | Definitions.hex_61.hex_a9.Def_CVQC_CCZ_7fe4c759c7
-- name    : CVQC_CCZ_7fe4c759c7
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T14:05:43.921797+00:00
-- url     : https://prove2.me/theorems/61a9f1dc-84c4-54c5-8a46-ae1c74e5aae7
-- title:
--   CCZ Native Use Key Restriction
-- statement:
--   - **CCZ Native Use Key Restriction.** Coordinates outside a key update's support are unchanged. The changed coordinates depend only on the keys inside the update's support.
--   - **CCZ Native Use Layout.** The actual auxiliary ciphertext basis loaded by the next native read.
--   - **CCZ Native Tree Job Index.** The actual public ordinal of an internal node in the bottom-up schedule. The same ordinal indexes its consecutive preparation jobs.
--   - **CCZ Native Child Ordinal.** Public child address from the chronological bottom-up node ordinal. The tag is zero for an original selected leaf and one for an earlier internal node.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeUseKeyRestriction](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeUseKeyRestriction.lean), [Lem_QSampVerif_CCZNativeUseLayout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeUseLayout.lean), [Lem_QSampVerif_CCZNativeTreeJobIndex](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTreeJobIndex.lean), [Lem_QSampVerif_CCZNativeChildOrdinal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeChildOrdinal.lean), [Lem_QSampVerif_CCZNativeUseLayerLayout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeUseLayerLayout.lean), [Lem_QSampVerif_CCZLoadedFrameTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZLoadedFrameTransport.lean), [Lem_QSampVerif_CCZLoadedSurvivorPad](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZLoadedSurvivorPad.lean), [Lem_QSampVerif_CCZNativeClearRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeClearRows.lean), [Lem_QSampVerif_CCZNativeClearFrames](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeClearFrames.lean), [Lem_QSampVerif_CCZNativeReadPadMatrices](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeReadPadMatrices.lean), [Lem_QSampVerif_CCZLoadedSuffixReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZLoadedSuffixReplay.lean), [Lem_QSampVerif_CCZNativeBoundaryKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeBoundaryKeys.lean), [Lem_QSampVerif_CCZNativeLoadedPadMatrices](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLoadedPadMatrices.lean), [Lem_QSampVerif_CCZLoadedPadRecursion](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZLoadedPadRecursion.lean), [Lem_QSampVerif_CCZNativeBoundaryPadMatrices](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeBoundaryPadMatrices.lean), [Lem_QSampVerif_CCZNativeFaultHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeFaultHistory.lean), [Lem_QSampVerif_CCZNativePreludePadMatrices](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePreludePadMatrices.lean), [Lem_QSampVerif_CCZNativeUseIsometry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeUseIsometry.lean), [Lem_QSampVerif_CCZLoadedPadIdentification](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZLoadedPadIdentification.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeUseKeyRestriction.lean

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

import Definitions.hex_31.hex_f6.Def_CVQC_CCZ_dbbb91a4df
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_c7.hex_c4.Def_CVQC_CCZ_20ffa344ec


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeUseKeyRestriction


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode GardenHose
open scoped Classical

/-- Coordinates outside a key update's support are unchanged. The changed
coordinates depend only on the keys inside the update's support. -/
structure KeyUpdateSupport {S K : Type*} (E : Equiv.Perm (S → K)) (J : Set S) : Prop where
  outside : ∀ p s, s ∉ J → E p s = p s
  inside : ∀ p q, Set.EqOn p q J → Set.EqOn (E p) (E q) J

theorem KeyUpdateSupport.mono {S K : Type*} {E : Equiv.Perm (S → K)} {J L : Set S}
    (h : KeyUpdateSupport E J) (hsub : J ⊆ L) : KeyUpdateSupport E L := by
  refine ⟨fun p s hs => h.outside p s (fun hj => hs (hsub hj)),?_⟩
  intro p q agree s hs
  by_cases hj : s ∈ J
  · exact h.inside p q (fun _ ht => agree (hsub ht)) hj
  · rw [h.outside p s hj, h.outside q s hj]
    exact agree hs

theorem KeyUpdateSupport.trans {S K : Type*} {E F : Equiv.Perm (S → K)} {J : Set S}
    (hE : KeyUpdateSupport E J) (hF : KeyUpdateSupport F J) :
    KeyUpdateSupport (E.trans F) J where
  outside p s hs := by rw [Equiv.trans_apply, hF.outside (E p) s hs, hE.outside p s hs]
  inside p q h := hF.inside (E p) (E q) (hE.inside p q h)

/-- A reversible local pad update also has a local inverse. This lets the
verifier recover its live keys from only the remaining coordinates. -/
theorem KeyUpdateSupport.symm {S K : Type*} {E : Equiv.Perm (S → K)} {J : Set S}
    (h : KeyUpdateSupport E J) : KeyUpdateSupport E.symm J := by
  refine ⟨?_,?_⟩
  · intro p s hs
    rw [← h.outside (E.symm p) s hs, Equiv.apply_symm_apply]
  · intro p q hp s hs
    let r (j : S) := if j ∈ J then E.symm p j else E.symm q j
    have hr : Set.EqOn r (E.symm p) J := by
      intro j hj
      simp [r, hj]
    have hEq : E r = q := by
      funext j
      by_cases hj : j ∈ J
      · exact (h.inside r (E.symm p) hr hj).trans ((congrFun (E.apply_symm_apply p) j).trans (hp hj))
      · rw [h.outside r j hj]
        simp only [r, if_neg hj]
        exact (h.outside (E.symm q) j hj).symm.trans (congrFun (E.apply_symm_apply q) j)
    have hR : r = E.symm q := E.injective (hEq.trans (E.apply_symm_apply q).symm)
    exact (hr hs).symm.trans (congrFun hR s)

private theorem cvqcPrivate1_pairKeySupport {S K : Type*} (E : Equiv.Perm (S → K))
    (a b : S) (f g : K → K → K)
    (ha : ∀ p, E p a = f (p a) (p b))
    (hb : ∀ p, E p b = g (p a) (p b))
    (hOther : ∀ p s, s ≠ a → s ≠ b → E p s = p s) :
    KeyUpdateSupport E {a,b} := by
  refine ⟨?_,?_⟩
  · intro p s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
    exact hOther p s hs.1 hs.2
  · intro p q eq s hs
    have ea : p a = q a := eq (by simp)
    have eb : p b = q b := eq (by simp)
    rcases (show s = a ∨ s = b by simpa using hs) with rfl | rfl
    · rw [ha, ha, ea, eb]
    · rw [hb, hb, ea, eb]

theorem useCNOTKeys_support {I : Type*} (a b : Fin 6) (h : a ≠ b) :
    KeyUpdateSupport (useCNOTKeys (ι := I) a b h) {useWire a,useWire b} :=
  cvqcPrivate1_pairKeySupport _ _ _ (fun p q => (cnotPadUpdate p q).1) (fun p q => (cnotPadUpdate p q).2)
    (useCNOTKeys_left a b h) (useCNOTKeys_right a b h) (useCNOTKeys_away a b h)

theorem useHadamardKeys_support {I : Type*} (π : Equiv.Perm (Fin 3 × I))
    (a : Fin 6) (g : Fin 4) (b : BellLabel) :
    KeyUpdateSupport (useHKeys π a g b) {useWire a,useHadamardEndpoint g} :=
  cvqcPrivate1_pairKeySupport _ _ _ (fun _ q => absorbLogicalFrame π q b.1 b.2) (fun p _ => p)
    (useHKeys_live π a g b) (useHKeys_consumed π a g b) (useHKeys_away π a g b)

theorem useLogicalPauliKeys_support {I : Type*} (π : Equiv.Perm (Fin 3 × I))
    (a : Fin 6) (x z : Bool) : KeyUpdateSupport (usePauliKeys π a x z) {useWire a} := by
  refine ⟨fun p s hs => usePauliKeys_away π a x z p s hs,?_⟩
  intro p q eq s hs
  have e : s = useWire a := hs
  have ea : p (useWire a) = q (useWire a) := eq (by simp)
  subst s
  rw [usePauliKeys_at, usePauliKeys_at, ea]

/-- A controlled gadget's pad update reads only its two working wires and
its own four new output endpoint keys. -/
theorem useControlledCNOTKeys_support {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (g : Fin 3) (a b : Fin 6) (hab : a ≠ b) (c : Bool)
    (t : Fin 8 → BellLabel) :
    KeyUpdateSupport (useControlledCNOTKeys split tr π g a b c t)
      ({useWire a,useWire b} ∪ Set.range (useControlledEndpoint g)) := by
  refine ⟨?_,?_⟩
  · intro p s hs
    apply useControlledCNOTKeys_away
    · intro h
      exact hs (Or.inl (Or.inl h))
    · intro h
      exact hs (Or.inl (Or.inr h))
    · intro j h
      exact hs (Or.inr ⟨j,h.symm⟩)
  · intro p q eq s hs
    have ea : p (useWire a) = q (useWire a) := eq (by simp)
    have eb : p (useWire b) = q (useWire b) := eq (by simp)
    have er : (fun k => p (useControlledEndpoint g k)) = fun k => q (useControlledEndpoint g k) :=
      funext fun k => eq (Or.inr ⟨k,rfl⟩)
    have hLive := useControlledCNOTKeys_live split tr π g a b hab c t
    rcases hs with (ha | hb) | ⟨j,rfl⟩
    · have es : s = useWire a := ha
      subst s
      have hp := congrArg Prod.fst (hLive p)
      have hq := congrArg Prod.fst (hLive q)
      dsimp only at hp hq
      rw [hp, hq, er]
    · have es : s = useWire b := hb
      subst s
      have hp := congrArg Prod.snd (hLive p)
      have hq := congrArg Prod.snd (hLive q)
      dsimp only at hp hq
      rw [hp, hq, er]
    · rcases hframe : tr j with ⟨track,f⟩
      have eqj : tr.symm (track,f) = j := by rw [← hframe, Equiv.symm_apply_apply]
      rw [← eqj]
      cases track with
      | false =>
        let hConsume := useControlledCNOTKeys_consumed split tr π g a b hab c t
        have hpq := (hConsume p).trans ((Prod.ext ea eb).trans (hConsume q).symm)
        fin_cases f
        · exact congrArg Prod.fst hpq
        · exact congrArg Prod.snd hpq
      | true =>
        simp only [useControlledCNOTKeys_lower, er]


/-- Last update that can touch a native verifier key slot. Direct measurements
consume their existing slots and never perform a key update. -/
def usePadLastStage : UsePadSlot → ℕ
  | .inl a => ![11,10,12,0,1,3] a
  | .inr (.inl g) => ![2,4,6,12] g
  | .inr (.inr (g,_)) => ![5,8,10] g

set_option backward.isDefEq.respectTransparency false in
private theorem cvqcPrivate1_useKeyStage_support {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 4 → BellLabel)
    (c : Fin 3 → Fin 8 → BellLabel) (t : Reports) (j : Fin 13) :
    KeyUpdateSupport ((useKeyStages split tr π h c t)[j.val]'(by
      simpa only [useKeyStages, List.length_cons, List.length_nil] using j.isLt))
      {s | j.val ≤ usePadLastStage s} := by
  fin_cases j
  all_goals
    first
    | apply (useCNOTKeys_support _ _ _).mono
    | apply (useHadamardKeys_support _ _ _ _).mono
    | apply (useControlledCNOTKeys_support _ _ _ _ _ _ _ _ _).mono
    | apply (useLogicalPauliKeys_support _ _ _ _).mono
  all_goals try decide +revert
  all_goals
    intro s hs
    rcases hs with (rfl | rfl) | ⟨u,rfl⟩ <;> decide +revert

private theorem cvqcPrivate1_fold_key_support {S K : Type*} (J : Set S)
    (l : List (Equiv.Perm (S → K))) (initial : Equiv.Perm (S → K))
    (h : KeyUpdateSupport initial J) (support : ∀ E ∈ l, KeyUpdateSupport E J) :
    KeyUpdateSupport (l.foldl Equiv.trans initial) J := by
  induction l generalizing initial with
  | nil => exact h
  | cons a l ih =>
    exact ih (initial.trans a) (h.trans (support a (by simp)))
      (fun E hE => support E (List.mem_cons_of_mem _ hE))

/-- Native key recovery reverses only future gates. The recovered key on each
still live slot depends solely on the final slots outside the already
consumed set, provided those retired slots have seen their last update. -/
theorem nativeUseKeySuffix_support {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 4 → BellLabel)
    (c : Fin 3 → Fin 8 → BellLabel) (t : Reports)
    (frame : ℕ) (retired : Set UsePadSlot) (hRetired : ∀ s ∈ retired, usePadLastStage s < frame) :
    KeyUpdateSupport
      (((useKeyStages split tr π h c t).drop frame).foldl Equiv.trans (Equiv.refl _)).symm retiredᶜ := by
  apply KeyUpdateSupport.symm
  apply cvqcPrivate1_fold_key_support
  · exact ⟨fun _ _ _ => rfl,fun _ _ h => h⟩
  · intro E he
    let all := useKeyStages split tr π h c t
    have hLen : all.length = 13 := rfl
    obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp he
    have hIndex : frame + i < all.length := by
      change i < (all.drop frame).length at hi
      rw [List.length_drop] at hi
      omega
    let j : Fin 13 := ⟨frame+i,hLen ▸ hIndex⟩
    have he' : all[frame+i] = E := by
      change (all.drop frame)[i] = E at heq
      rwa [List.getElem_drop] at heq
    rw [← he']
    apply (cvqcPrivate1_useKeyStage_support split tr π h c t j).mono
    intro s hs hGone
    have hLast := hRetired s hGone
    change frame + i ≤ usePadLastStage s at hs
    omega

private theorem cvqcPrivate1_fold_key_trans {S K : Type*} (L : List (Equiv.Perm (S → K)))
    (E : Equiv.Perm (S → K)) :
    L.foldl Equiv.trans E = E.trans (L.foldl Equiv.trans (Equiv.refl _)) := by
  induction L generalizing E with
  | nil => simp
  | cons F L ih =>
    rw [List.foldl_cons, List.foldl_cons, Equiv.refl_trans, ih (E.trans F), ih F, Equiv.trans_assoc]

/-- Recover the actual partial verifier key table from its final table and
the prescribed suffix, including the affine decoded corrections. -/
theorem recoverNativeUseKeyPrefix {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 4 → BellLabel)
    (c : Fin 3 → Fin 8 → BellLabel) (t : Reports) (frame : ℕ)
    (p : NativeUseKeys v) :
    let L := useKeyStages split tr π h c t
    (((L.drop frame).foldl Equiv.trans (Equiv.refl _)).symm)
        (useKeyTrajectory split tr π h c t p) =
      ((L.take frame).foldl Equiv.trans (Equiv.refl _)) p := by
  let L := useKeyStages split tr π h c t
  let E := (L.drop frame).foldl Equiv.trans (Equiv.refl _)
  let C := (L.take frame).foldl Equiv.trans (Equiv.refl _)
  have hComplete : useKeyTrajectory split tr π h c t = C.trans E := by
    change L.foldl Equiv.trans (Equiv.refl _) = C.trans E
    conv_lhs => rw [← List.take_append_drop frame L, List.foldl_append]
    exact cvqcPrivate1_fold_key_trans _ _
  change E.symm (useKeyTrajectory split tr π h c t p) = C p
  rw [hComplete, Equiv.trans_apply, Equiv.symm_apply_apply]


/-- The ten groups' positions in the native measurement order. -/
def NativeUseGroup.ordinal : NativeUseGroup → Fin 10
  | .hadamard h => ![0,2,4,9] h
  | .controlled c => ![3,6,8] c
  | .direct d => ![1,5,7] d

theorem NativeUseGroup.ordinal_eq_nativeIndex (g : NativeUseGroup) :
    g.ordinal = nativeUseGroupEquiv.symm g := by
  apply nativeUseGroupEquiv.injective
  rw [Equiv.apply_symm_apply]
  cases g with
  | hadamard h => fin_cases h <;> rfl
  | controlled c => fin_cases c <;> rfl
  | direct d => fin_cases d <;> rfl

/-- The original virtual keys already consumed before an actual loaded
measurement group. The discarded lower keys remain separate spectators. -/
def nativeUseRetiredSlots (tr : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup) : Set UsePadSlot := fun s =>
  match s with
  | .inl a => ∃ d : Fin 3, a = Fin.natAdd 3 d.rev ∧ (NativeUseGroup.direct d).ordinal < g.ordinal
  | .inr (.inl h) => (NativeUseGroup.hadamard h).ordinal < g.ordinal
  | .inr (.inr (c,j)) => (tr j).1 = false ∧ (NativeUseGroup.controlled c).ordinal < g.ordinal

private theorem cvqcPrivate1_retiredHadamard_bound : ∀ (h : Fin 4) (g : NativeUseGroup),
    (NativeUseGroup.hadamard h).ordinal < g.ordinal →
      usePadLastStage (useHadamardEndpoint h) < g.keyStage := by decide

private theorem cvqcPrivate1_retiredControlled_bound : ∀ (c : Fin 3) (j : Fin 4) (g : NativeUseGroup),
    (NativeUseGroup.controlled c).ordinal < g.ordinal →
      usePadLastStage (useControlledEndpoint c j) < g.keyStage := by decide

private theorem cvqcPrivate1_retiredDirect_bound : ∀ (d : Fin 3) (g : NativeUseGroup),
    (NativeUseGroup.direct d).ordinal < g.ordinal →
      usePadLastStage (useWire (Fin.natAdd 3 d.rev)) < g.keyStage := by decide

theorem nativeUseRetiredSlots_lastStage_lt (tr : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup)
    (s : UsePadSlot) (hs : s ∈ nativeUseRetiredSlots tr g) : usePadLastStage s < g.keyStage := by
  rcases s with a | (h | ⟨c,j⟩)
  · obtain ⟨d,rfl,hd⟩ := hs
    exact cvqcPrivate1_retiredDirect_bound d g hd
  · exact cvqcPrivate1_retiredHadamard_bound h g hs
  · exact cvqcPrivate1_retiredControlled_bound c j g hs.2

/-- The actual pre-group key table on all live slots can be recovered from
only the final live pads, discarded pads, and future consumed pads. Changing
any previously measured parked coordinate leaves every live key fixed. -/
theorem nativeUsePreGroupKeys_agree_of_final_agree {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (g : NativeUseGroup)
    (p q : NativeUseKeys v)
    (h : Set.EqOn
      (useKeyTrajectory split tr π b.1 b.2.1 b.2.2 p)
      (useKeyTrajectory split tr π b.1 b.2.1 b.2.2 q)
      (nativeUseRetiredSlots tr g)ᶜ) :
    Set.EqOn (nativeUsePreGroupKeys split tr π b p g) (nativeUsePreGroupKeys split tr π b q g)
      (nativeUseRetiredSlots tr g)ᶜ := by
  let retired := nativeUseRetiredSlots tr g
  let frame := g.keyStage
  let E := (((useKeyStages split tr π b.1 b.2.1 b.2.2).drop frame).foldl Equiv.trans (Equiv.refl _)).symm
  let P := useKeyTrajectory split tr π b.1 b.2.1 b.2.2 p
  let Q := useKeyTrajectory split tr π b.1 b.2.1 b.2.2 q
  have hh : KeyUpdateSupport E retiredᶜ :=
    nativeUseKeySuffix_support split tr π b.1 b.2.1 b.2.2 frame retired
      (nativeUseRetiredSlots_lastStage_lt tr g)
  have hp : E P = nativeUsePreGroupKeys split tr π b p g :=
    recoverNativeUseKeyPrefix split tr π b.1 b.2.1 b.2.2 frame p
  have hq : E Q = nativeUsePreGroupKeys split tr π b q g :=
    recoverNativeUseKeyPrefix split tr π b.1 b.2.1 b.2.2 frame q
  rw [← hp, ← hq]
  exact hh.inside P Q h


/-- Equality of the independent retained/discarded keys and the remaining
consumed groups fixes every physical key that is still live at the cut. -/
theorem nativeUsePreGroupKeys_eqOn_remaining {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (g : NativeUseGroup)
    (p q : OriginalUsePads v)
    (hLive : (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 p).1 =
        (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 q).1)
    (hDiscard : (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 p).2.2 =
        (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 q).2.2)
    (hFuture : ∀ j : NativeUseGroup, g.ordinal ≤ j.ordinal →
      j.componentPads v (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 p).2.1 =
        j.componentPads v (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 q).2.1) :
    Set.EqOn (nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) g)
      (nativeUsePreGroupKeys split tr π b (originalNativeUseKeys q) g)
      (nativeUseRetiredSlots tr g)ᶜ := by
  let E := useKeyTrajectory split tr π b.1 b.2.1 b.2.2
  let K := padComponents (Positions v)
  let T := useKeyTables split tr π b.1 b.2.1 b.2.2
  have hPark (s : UseParkedSlot) (u : OriginalUsePads v) :
      K ((T u.1).2 s) = E (originalNativeUseKeys u) (useLiveSlots.symm (.inr s)) := by
    change K (K.symm (E (originalNativeUseKeys u) (useLiveSlots.symm (.inr s)))) = _
    rw [Equiv.apply_symm_apply]
  have hPark_eq (s : UseParkedSlot) (hs : K ((T p.1).2 s) = K ((T q.1).2 s)) :
      E (originalNativeUseKeys p) (useLiveSlots.symm (.inr s)) =
        E (originalNativeUseKeys q) (useLiveSlots.symm (.inr s)) :=
    (hPark s p).symm.trans (hs.trans (hPark s q))
  apply nativeUsePreGroupKeys_agree_of_final_agree split tr π b g
  intro s hs
  change E (originalNativeUseKeys p) s = E (originalNativeUseKeys q) s
  rcases s with a | (h | ⟨c,j⟩)
  · let F : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    obtain ⟨x,rfl⟩ := F.surjective a
    rcases x with i | i
    · change E (originalNativeUseKeys p) (useWire (i.castAdd 3)) =
        E (originalNativeUseKeys q) (useWire (i.castAdd 3))
      have hp := useKeyTables_live split tr π b.1 b.2.1 b.2.2 p.1 i
      have hq := useKeyTables_live split tr π b.1 b.2.1 b.2.2 q.1 i
      exact hp.symm.trans ((congrArg K (congrFun hLive i)).trans hq)
    · let d := i.rev
      have hi : F (.inr i) = Fin.natAdd 3 d.rev := by
        have hd : d.rev = i := Fin.rev_rev i
        rw [hd]
        exact finSumFinEquiv_apply_right (m := 3) i
      have hLater : g.ordinal ≤ (NativeUseGroup.direct d).ordinal := le_of_not_gt
        (fun he => hs ⟨d,hi,he⟩)
      have he := hFuture (.direct d) hLater
      change K ((T p.1).2 (.inl d.rev)) = K ((T q.1).2 (.inl d.rev)) at he
      rw [hi]
      exact hPark_eq (.inl d.rev) he
  · have hLater : g.ordinal ≤ (NativeUseGroup.hadamard h).ordinal := le_of_not_gt hs
    have he := congrArg Prod.fst (hFuture (.hadamard h) hLater)
    exact hPark_eq (.inr (.inl h)) he
  · cases hh : (tr j).1 with
    | false =>
      have hLater : g.ordinal ≤ (NativeUseGroup.controlled c).ordinal := le_of_not_gt
        (fun he => hs ⟨hh,he⟩)
      have he := congrFun (congrArg Prod.fst (hFuture (.controlled c) hLater)) (split.symm (.inl j))
      change K ((match split (split.symm (.inl j)) with
        | .inl k => (if (tr k).1 then (p.2.2 c).lowerInput (tr k).2 else (T p.1).2 (.inr (.inr (c,k))),
          (p.2.2 c).firstLeft k)
        | .inr k => ((p.2.2 c).firstRight k,(p.2.2 c).secondLeft k)).1) =
        K ((match split (split.symm (.inl j)) with
        | .inl k => (if (tr k).1 then (q.2.2 c).lowerInput (tr k).2 else (T q.1).2 (.inr (.inr (c,k))),
          (q.2.2 c).firstLeft k)
        | .inr k => ((q.2.2 c).firstRight k,(q.2.2 c).secondLeft k)).1) at he
      simp only [Equiv.apply_symm_apply, hh, Bool.false_eq_true, if_false] at he
      exact hPark_eq (.inr (.inr (c,j))) he
    | true =>
      have hj : tr.symm (true,(tr j).2) = j := by
        apply tr.injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext hh.symm rfl
      have he := congrArg K (congrFun (congrFun hDiscard c) (tr j).2)
      change K ((T p.1).2 (.inr (.inr (c,tr.symm (true,(tr j).2))))) =
        K ((T q.1).2 (.inr (.inr (c,tr.symm (true,(tr j).2))))) at he
      rw [hj] at he
      exact hPark_eq (.inr (.inr (c,j))) he


/-- The original measurement word preserves both coordinates of the native
consumed pad, including before-Bell to after-CNOT transport. -/
theorem nativeUseGroup_physicalWordPad_injective (v : ℕ) (g : NativeUseGroup) :
    Function.Injective (g.physicalWordPad v) := by
  cases g with
  | hadamard h =>
    intro p q hp
    have he : (physicalBellPadEquiv v 1)
        ((fun _ : Fin 1 => p.1),fun _ : Fin 1 => p.2) =
        (physicalBellPadEquiv v 1) ((fun _ : Fin 1 => q.1),fun _ : Fin 1 => q.2) := by
      rw [physicalBellPadEquiv_apply, physicalBellPadEquiv_apply]
      exact hp
    have hEq := (physicalBellPadEquiv v 1).injective he
    exact Prod.ext (congrFun (congrArg Prod.fst hEq) 0) (congrFun (congrArg Prod.snd hEq) 0)
  | controlled c =>
    intro p q hp
    apply (physicalBellPadEquiv v 8).injective
    rw [← Prod.eta p, ← Prod.eta q, physicalBellPadEquiv_apply, physicalBellPadEquiv_apply]
    exact hp
  | direct r =>
    exact (directWordPadEquiv v (if r = 0 then .x else .z)).injective

/-- Equality of the remaining original grouped computational pad words
determines each native live key even after all previous reports have been
forgotten. -/
theorem nativeUsePreGroupKeys_eqOn_remaining_words {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (g : NativeUseGroup)
    (p q : OriginalUsePads v)
    (hLive : (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 p).1 =
        (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 q).1)
    (hDiscard : (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 p).2.2 =
        (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 q).2.2)
    (hWords : ∀ j : NativeUseGroup, g.ordinal ≤ j.ordinal →
      packNativeUseGroupPads v (useConsumedMeasurementBasis v
        (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 p).2.1) j =
        packNativeUseGroupPads v (useConsumedMeasurementBasis v
          (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 q).2.1) j) :
    Set.EqOn (nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) g)
      (nativeUsePreGroupKeys split tr π b (originalNativeUseKeys q) g)
      (nativeUseRetiredSlots tr g)ᶜ := by
  apply nativeUsePreGroupKeys_eqOn_remaining split tr π b g p q hLive hDiscard
  intro j hj
  apply nativeUseGroup_physicalWordPad_injective v j
  rw [nativeUseGroup_physicalWordPad_eq_packed, nativeUseGroup_physicalWordPad_eq_packed]
  exact hWords j hj


/-- Every not-yet-measured auxiliary key is recovered from its own remaining
group. Earlier auxiliary keys have no role in subsequent pad operators. -/
theorem nativeUseAuxKeys_agree_of_remaining {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (g : NativeUseGroup)
    (p q : OriginalUsePads v)
    (hFuture : ∀ j : NativeUseGroup, g.ordinal ≤ j.ordinal →
      j.componentPads v (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 p).2.1 =
        j.componentPads v (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 q).2.1) :
    (∀ h : Fin 4, g.ordinal ≤ (NativeUseGroup.hadamard h).ordinal →
      (originalNativeUseAux p).1 h = (originalNativeUseAux q).1 h) ∧
    (∀ c : Fin 3, g.ordinal ≤ (NativeUseGroup.controlled c).ordinal →
      (originalNativeUseAux p).2 c = (originalNativeUseAux q).2 c) := by
  have hMeasured (j : NativeUseGroup) (hj : g.ordinal ≤ j.ordinal) :
      nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) j =
        nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys q) (originalNativeUseAux q) j := by
    rw [← nativeUseGroupMeasuredPads_eq_original split tr π b p j,
      ← nativeUseGroupMeasuredPads_eq_original split tr π b q j]
    exact hFuture j hj
  constructor
  · intro h hh
    exact congrArg Prod.snd (hMeasured (.hadamard h) hh)
  · intro c hc
    have he := hMeasured (.controlled c) hc
    apply ControlledUseAuxiliaryPads.ext
    · funext i
      have hk := congrFun (congrArg Prod.fst he) (split.symm (.inl (tr.symm (true,i))))
      simpa only [nativeUseGroupMeasuredPads, nativeControlledReadKeys, Equiv.apply_symm_apply,
        if_true] using hk
    · funext i
      have hk := congrFun (congrArg Prod.snd he) (split.symm (.inl i))
      simpa only [nativeUseGroupMeasuredPads, nativeControlledReadKeys, Equiv.apply_symm_apply] using hk
    · funext i
      have hk := congrFun (congrArg Prod.fst he) (split.symm (.inr i))
      simpa only [nativeUseGroupMeasuredPads, nativeControlledReadKeys, Equiv.apply_symm_apply] using hk
    · funext i
      have hk := congrFun (congrArg Prod.snd he) (split.symm (.inr i))
      simpa only [nativeUseGroupMeasuredPads, nativeControlledReadKeys, Equiv.apply_symm_apply] using hk

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeUseLayout


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode GardenHose Distillation
open scoped Matrix Classical

/-- The actual auxiliary ciphertext basis loaded by the next native read. -/
def NativeUseGroup.resources (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) : NativeUseGroup → Type
  | .hadamard _ => BellRecord v
  | .controlled _ => (BellResourceSite (controlledInputSites split tr) → Report v) × (Fin 4 → Report v)
  | .direct _ => Unit

/-- The unopened physical auxiliary resources, indexed in the actual remaining
cut order. A direct measurement has no fresh resource. -/
def NativeUseResourceTail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : ℕ) : ℕ → Type
  | 0 => Unit
  | k+1 => (nativeUseLayerGroup s).resources v split tr × NativeUseResourceTail v split tr (s+1) k

/-- Physical working-block width at each of the eleven cut boundaries. -/
def nativeUseWorkingCount (s : Fin 11) : ℕ := ![6,6,5,5,5,5,4,4,3,3,3] s

/-- Both lower outputs of each completed controlled operation stay in a
separate, ordered register until their key is deleted. -/
def nativeUseLowerCount (s : Fin 11) : ℕ := ![0,0,0,0,2,2,2,4,4,6,6] s

/-- A complete physical configuration during a single native use. The
arbitrary reference may contain every other injection and the prover memory. -/
abbrev NativeUseRegister (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) (Ref : Type*) :=
  RegisterBasis v (nativeUseWorkingCount s) ×
    (NativeUseResourceTail v split tr s (10-s) × (RegisterBasis v (nativeUseLowerCount s) × Ref))

/-- The exact remaining spectators while a native cut processes its own
working and resource coordinates. -/
abbrev NativeUseCutSpectators (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) (Ref : Type*) :=
  NativeUseResourceTail v split tr (s+1) (9-s) × (RegisterBasis v (nativeUseLowerCount s.castSucc) × Ref)

private def cvqcPrivate2_loadResourceEquiv {D A T R : Type*} :
    (D × ((A × T) × R)) ≃ A × (D × (T × R)) where
  toFun x := (x.2.1.1,x.1,x.2.1.2,x.2.2)
  invFun x := (x.2.1,(x.1,x.2.2.1),x.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def cvqcPrivate2_directLoadResourceEquiv {D T R : Type*} :
    (D × ((Unit × T) × R)) ≃ D × (T × R) where
  toFun x := (x.1,x.2.1.2,x.2.2)
  invFun x := (x.1,((),x.2.1),x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def cvqcPrivate2_finTenCases {P : Fin 10 → Sort*}
    (a₀ : P 0) (a₁ : P 1) (a₂ : P 2) (a₃ : P 3) (a₄ : P 4)
    (a₅ : P 5) (a₆ : P 6) (a₇ : P 7) (a₈ : P 8) (a₉ : P 9) (s : Fin 10) : P s := by
  refine Fin.cases a₀ (fun j => ?_) s
  refine Fin.cases a₁ (fun j => ?_) j
  refine Fin.cases a₂ (fun j => ?_) j
  refine Fin.cases a₃ (fun j => ?_) j
  refine Fin.cases a₄ (fun j => ?_) j
  refine Fin.cases a₅ (fun j => ?_) j
  refine Fin.cases a₆ (fun j => ?_) j
  refine Fin.cases a₇ (fun j => ?_) j
  refine Fin.cases a₈ (fun j => ?_) j
  exact Fin.cases a₉ (fun j => j.elim0) j

/-- At every literal cut, loading the next gadget is just the specified
coordinate permutation on its working register and the complete resource bank. -/
noncomputable def nativeUseCutLoadEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) (Ref : Type*) :
    NativeUseRegister v split tr s.castSucc Ref ≃
      (nativeUseLayerGroup s).loadedBasis v split tr (NativeUseCutSpectators v split tr s Ref) := by
  exact cvqcPrivate2_finTenCases (P := fun j =>
    NativeUseRegister v split tr j.castSucc Ref ≃
      (nativeUseLayerGroup j).loadedBasis v split tr (NativeUseCutSpectators v split tr j Ref))
    cvqcPrivate2_loadResourceEquiv cvqcPrivate2_directLoadResourceEquiv cvqcPrivate2_loadResourceEquiv cvqcPrivate2_loadResourceEquiv
    cvqcPrivate2_loadResourceEquiv cvqcPrivate2_directLoadResourceEquiv cvqcPrivate2_loadResourceEquiv cvqcPrivate2_directLoadResourceEquiv cvqcPrivate2_loadResourceEquiv
    cvqcPrivate2_loadResourceEquiv s

private def cvqcPrivate2_appendLowerPackets (v n : ℕ) :
    (RegisterBasis v n × RegisterBasis v 2) ≃ RegisterBasis v (n+2) :=
  (Equiv.sumArrowEquivProdArrow _ _ (Report v)).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl (Report v)))

private def cvqcPrivate2_retireLowerTrackEquiv (v n : ℕ) {W T R : Type*} :
    (RegisterBasis v 2 × (W × (T × (RegisterBasis v n × R)))) ≃
      W × (T × (RegisterBasis v (n+2) × R)) where
  toFun x := (x.2.1,x.2.2.1,cvqcPrivate2_appendLowerPackets v n (x.2.2.2.1,x.1),x.2.2.2.2)
  invFun x := ((cvqcPrivate2_appendLowerPackets v n).symm x.2.2.1 |>.2,
    x.1,x.2.1,((cvqcPrivate2_appendLowerPackets v n).symm x.2.2.1 |>.1),x.2.2.2)
  left_inv x := by simp
  right_inv x := by simp

/-- Restore each surviving data wire to its actual logical address. The
controlled lower tracks are appended in original output order and are never
used as a working packet again. -/
noncomputable def nativeUseCutSurvivorEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) (Ref : Type*) :
    (nativeUseLayerGroup s).survivingBasis v (NativeUseCutSpectators v split tr s Ref) ≃
      NativeUseRegister v split tr s.succ Ref := by
  exact cvqcPrivate2_finTenCases (P := fun j =>
    (nativeUseLayerGroup j).survivingBasis v (NativeUseCutSpectators v split tr j Ref) ≃
      NativeUseRegister v split tr j.succ Ref)
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    ((loadedControlledOutputEquiv v _ tr _).trans (cvqcPrivate2_retireLowerTrackEquiv v 0))
    (Equiv.refl _) (Equiv.refl _)
    ((loadedControlledOutputEquiv v _ tr _).trans (cvqcPrivate2_retireLowerTrackEquiv v 2))
    (Equiv.refl _) ((loadedControlledOutputEquiv v _ tr _).trans (cvqcPrivate2_retireLowerTrackEquiv v 4)) (Equiv.refl _) s


private noncomputable instance cvqcPrivate2_instFintypeResources (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup) :
    Fintype (g.resources v split tr) := by
  cases g <;> dsimp only [NativeUseGroup.resources] <;> infer_instance

noncomputable instance nativeUseResourceTailFintype (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s h : ℕ) : Fintype (NativeUseResourceTail v split tr s h) := by
  induction h generalizing s with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ h ih =>
    letI : Fintype (NativeUseResourceTail v split tr (s+1) h) := ih (s+1)
    exact inferInstanceAs
      (Fintype ((nativeUseLayerGroup s).resources v split tr × NativeUseResourceTail v split tr (s+1) h))

private noncomputable instance cvqcPrivate2_instFintypeLoadedBasis {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup) :
    Fintype (g.loadedBasis v split tr Ref) := by
  cases g <;> dsimp [NativeUseGroup.loadedBasis] <;> infer_instance

private def cvqcPrivate2_beforeUseHadamardCNOT (v : ℕ) :
    Equiv.Perm (RegisterBasis v 6) :=
  (nativeCNOTAtEquiv (useAddressPair 1 4 (by decide))).trans
    (nativeCNOTAtEquiv (useAddressPair 0 3 (by decide)))

/-- The three literal transversal CNOTs preceding measurement groups. This
is the backwards basis map, so the earlier gates are applied last to labels. -/
def nativeUseCutPrelude (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) (Ref : Type*) :
    Equiv.Perm (NativeUseRegister v split tr s.castSucc Ref) := by
  exact cvqcPrivate2_finTenCases (P := fun j => Equiv.Perm (NativeUseRegister v split tr j.castSucc Ref))
    ((cvqcPrivate2_beforeUseHadamardCNOT v).prodCongr (Equiv.refl _))
    ((nativeCNOTAtEquiv (v := v) (n := 6) (useAddressPair 5 2 (by decide))).prodCongr (Equiv.refl _))
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (Equiv.refl _) (Equiv.refl _) s

private abbrev cvqcPrivate2_CutWord (v : ℕ) (s : Fin 10) := Fin (nativeUseLayerGroupWidth v s) → ZMod 2

/-- A native read matrix whose source and target bases now line up exactly
with the preceding and next grouped cuts. Its preparation has no secret inputs. -/
noncomputable def nativeUsePlacedPrepare {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) :
    Matrix (cvqcPrivate2_CutWord v s × NativeUseRegister v split tr s.succ Ref)
      (NativeUseRegister v split tr s.castSucc Ref) ℂ :=
  let g := nativeUseLayerGroup s
  let r := loadedNativeUseRound (Ref := NativeUseCutSpectators v split tr s Ref) (Out := Unit)
    v split tr (Equiv.refl _) g default default 0
  let row := (Equiv.refl (cvqcPrivate2_CutWord v s)).prodCongr (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let col := (nativeUseCutPrelude v split tr s Ref).symm.trans (nativeUseCutLoadEquiv v split tr s Ref)
  r.prepare.submatrix row col

/-- The literal placed raw cut on the whole physical use register, with a
complete arbitrary adversarial matrix acting after the honest transport. -/
noncomputable def nativeUsePlacedRound {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) (raw : UseRawRecord v) (b : UseDecodedRecord)
    (M : Matrix (cvqcPrivate2_CutWord v s × NativeUseRegister v split tr s.succ Ref)
      (cvqcPrivate2_CutWord v s × NativeUseRegister v split tr s.succ Ref) ℂ) :
    UseFreshRound (NativeUseRegister v split tr s.castSucc Ref)
      (NativeUseRegister v split tr s.succ Ref) (NativeUseRegister v split tr s.succ Ref)
      (cvqcPrivate2_CutWord v s) (nativeUseLayerGroupWidth v s) :=
  let r := loadedNativeUseRound (Ref := NativeUseCutSpectators v split tr s Ref) (Out := Unit)
    v split tr π (nativeUseLayerGroup s) raw b 0
  { prepare := nativeUsePlacedPrepare v split tr s
    attack := keepMeasuredWord M
    raw := r.raw
    accept := r.accept }

/-- Placing the cut changes only its live ciphertext coordinates. The
accepted shifted word is still exactly the real verifier check. -/
theorem nativeUsePlacedRound_accept {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) (raw : UseRawRecord v) (b : UseDecodedRecord)
    (M : Matrix (cvqcPrivate2_CutWord v s × NativeUseRegister v split tr s.succ Ref)
      (cvqcPrivate2_CutWord v s × NativeUseRegister v split tr s.succ Ref) ℂ)
    (p : (nativeUseLayerGroup s).measuredPads v) :
    let r := nativeUsePlacedRound v split tr π s raw b M
    let g := nativeUseLayerGroup s
    let key : cvqcPrivate2_CutWord v s × cvqcPrivate2_CutWord v s := g.physicalWordPad v p
    r.raw + key.1 ∈ r.accept r.raw ↔ g.verifierAccepts v π raw b p :=
  loadedNativeUseRound_accept (Ref := NativeUseCutSpectators v split tr s Ref) (Out := Unit)
    v split tr π (nativeUseLayerGroup s) raw b 0 p


/-- The placed matrix acts by the literal loaded cut, including the initial
three transversal CNOTs and exact output routing to the live register. -/
theorem nativeUsePlacedPrepare_apply {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10)
    (ψ : NativeUseRegister v split tr s.castSucc Ref → ℂ)
    (w : cvqcPrivate2_CutWord v s) (x : NativeUseRegister v split tr s.succ Ref) :
    let g := nativeUseLayerGroup s
    let r := loadedNativeUseRound (Ref := NativeUseCutSpectators v split tr s Ref) (Out := Unit)
      v split tr (Equiv.refl _) g default default 0
    let load := nativeUseCutLoadEquiv v split tr s Ref
    let openingMap := nativeUseCutPrelude v split tr s Ref
    (nativeUsePlacedPrepare v split tr s *ᵥ ψ) (w,x) =
      (r.prepare *ᵥ (fun y => ψ (openingMap (load.symm y))))
        (w,(nativeUseCutSurvivorEquiv v split tr s Ref).symm x) := by
  dsimp only
  unfold nativeUsePlacedPrepare
  exact congrFun (Matrix.submatrix_mulVec_equiv _ ψ _ _) (w,x)

/-- Acceptance at every placed cut is exactly acceptance of the native
verifier on its unmodified original raw record. -/
theorem nativeUsePlacedRounds_eq_decode {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : UseRawRecord v) (b : UseDecodedRecord)
    (key : NativeUseKeys v) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (M : ∀ s : Fin 10, Matrix (cvqcPrivate2_CutWord v s × NativeUseRegister v split tr s.succ Ref)
      (cvqcPrivate2_CutWord v s × NativeUseRegister v split tr s.succ Ref) ℂ) :
    decodeNativeUse split tr π aux key raw = some b ↔
      ∀ s : Fin 10,
        let g := nativeUseLayerGroup s
        let r := nativeUsePlacedRound v split tr π s raw b (M s)
        let p : cvqcPrivate2_CutWord v s × cvqcPrivate2_CutWord v s := g.physicalWordPad v
          (nativeUseGroupMeasuredPads split tr π b key aux g)
        r.raw + p.1 ∈ r.accept r.raw := by
  rw [decodeNativeUse_eq_some_iff_groups split tr π aux key raw b]
  have groupEquiv (s : Fin 10) : nativeUseLayerGroup s = nativeUseGroupEquiv s := by
    apply congrArg nativeUseGroupEquiv
    apply Fin.ext
    simp [Nat.mod_eq_of_lt s.isLt]
  constructor
  · intro h s
    exact (nativeUsePlacedRound_accept v split tr π s raw b (M s) _).2 (h _)
  · intro h g
    let s := nativeUseGroupEquiv.symm g
    have accepted := (nativeUsePlacedRound_accept v split tr π s raw b (M s) _).1 (h s)
    have hg : nativeUseLayerGroup s = g :=
      (groupEquiv s).trans (nativeUseGroupEquiv.apply_symm_apply g)
    let check (j : NativeUseGroup) :=
      j.verifierAccepts v π raw b (nativeUseGroupMeasuredPads split tr π b key aux j)
    exact Eq.mp (congrArg check hg) accepted

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeTreeJobIndex


set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1250000

namespace QSampVerif.TriorthogonalCCZ

/-- The actual public ordinal of an internal node in the bottom-up
schedule. The same ordinal indexes its consecutive preparation jobs. -/
def cczTreeNodeOrdinal {depth : ℕ} (node : CCZTreeNode depth) : Fin (cczDistillationNodes depth) :=
  ⟨(cczTreeNodeOrder depth).idxOf node,by
    rw [cczDistillationNodes,← cczTreeNodeOrder_length]
    exact List.idxOf_lt_length_of_mem (cczTreeNodeOrder_mem node)⟩

theorem cczTreeNodeOrdinal_at {depth : ℕ} (node : CCZTreeNode depth) :
    (cczTreeNodeOrder depth)[(cczTreeNodeOrdinal node).val]'(by
      rw [cczTreeNodeOrder_length]; exact (cczTreeNodeOrdinal node).isLt) = node :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem (cczTreeNodeOrder_mem node))

theorem cczTreeNodeOrdinal_injective (depth : ℕ) : Function.Injective (cczTreeNodeOrdinal (depth := depth)) := by
  intro u v h
  exact (cczTreeNodeOrdinal_at u).symm.trans
    (h ▸ cczTreeNodeOrdinal_at v)

private theorem cvqcPrivate3_repeatedJobs_length (n : ℕ) :
    (List.replicate n cczDistillationNodeJobs).flatten.length = n*271 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,
      CCZPreparedAuxPacket.cczDistillationNodeJobs_length,Nat.succ_mul,Nat.add_comm]

private theorem cvqcPrivate3_repeatedJobs_at {n : ℕ} (i : Fin n) (j : Fin cczDistillationNodeJobs.length) :
    (List.replicate n cczDistillationNodeJobs).flatten[i.val*271+j.val]'(by
      rw [cvqcPrivate3_repeatedJobs_length]
      have hj : j.val < 271 := j.isLt.trans_eq CCZPreparedAuxPacket.cczDistillationNodeJobs_length
      omega) = cczDistillationNodeJobs[j.val] := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have hj : j.val < 271 := j.isLt.trans_eq CCZPreparedAuxPacket.cczDistillationNodeJobs_length
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,zero_mul,zero_add,List.replicate_succ,List.flatten_cons]
      exact List.getElem_append_left j.isLt
    | succ i =>
      simp only [List.replicate_succ,List.flatten_cons,Fin.val_succ]
      rw [List.getElem_append_right (by have := CCZPreparedAuxPacket.cczDistillationNodeJobs_length; omega)]
      apply (List.getElem_eq_iff _).mpr
      rw [show (i.val+1)*271+j.val-cczDistillationNodeJobs.length = i.val*271+j.val by
        have := CCZPreparedAuxPacket.cczDistillationNodeJobs_length; omega]
      exact (List.getElem_eq_iff _).mp (ih i)

/-- The exact position of one node's input job inside the original
CCZ gate's portion of the global accepted roster. -/
def cczTreeAuxGateJob {depth : ℕ} (node : CCZTreeNode depth) (s : CCZPreparedAuxPacket) :
    Fin (gatePreparationJobs (cczDistillationNodes depth) true).length :=
  ⟨cczNodeRosterBase cczEvaluationJobs.length (cczTreeNodeOrdinal node).val+s.job.val,by
    simp only [cczNodeRosterBase,CCZPreparedAuxPacket.cczDistillationNodeJobs_length,gatePreparationJobs,
      List.length_append,cvqcPrivate3_repeatedJobs_length]
    have hn := (cczTreeNodeOrdinal node).isLt
    have hs : s.job.val < 271 := s.job.isLt.trans_eq CCZPreparedAuxPacket.cczDistillationNodeJobs_length
    omega⟩

theorem cczTreeAuxGateJob_kind {depth : ℕ} (node : CCZTreeNode depth) (s : CCZPreparedAuxPacket) :
    (gatePreparationJobs (cczDistillationNodes depth) true)[(cczTreeAuxGateJob node s).val] = s.kind := by
  let n := cczDistillationNodes depth
  let i := cczTreeNodeOrdinal node
  let j := s.job
  have hj : j.val < 271 := j.isLt.trans_eq CCZPreparedAuxPacket.cczDistillationNodeJobs_length
  have hIn : i.val*271+j.val < (List.replicate n cczDistillationNodeJobs).flatten.length := by
    rw [cvqcPrivate3_repeatedJobs_length]
    have hi := i.isLt
    omega
  have he := List.getElem_append_right' cczEvaluationJobs hIn
  have hb : cczNodeRosterBase cczEvaluationJobs.length i.val+j.val <
      (cczEvaluationJobs ++ (List.replicate n cczDistillationNodeJobs).flatten).length :=
    (cczTreeAuxGateJob node s).isLt
  change (cczEvaluationJobs ++ (List.replicate n cczDistillationNodeJobs).flatten)[cczNodeRosterBase
    cczEvaluationJobs.length i.val+j.val]'hb = _
  apply (List.getElem_eq_iff _).mpr
  rw [show cczNodeRosterBase cczEvaluationJobs.length i.val+j.val = i.val*271+j.val+cczEvaluationJobs.length by
    unfold cczNodeRosterBase
    have hSize := congrArg (fun x : ℕ => x*i.val) CCZPreparedAuxPacket.cczDistillationNodeJobs_length
    omega]
  exact (List.getElem_eq_iff _).mp (he.symm.trans ((cvqcPrivate3_repeatedJobs_at i j).trans (s.kind_matches_job)))

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeChildOrdinal


set_option autoImplicit false
set_option maxRecDepth 4300
set_option maxHeartbeats 1700000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity UnaryTupleArithmetic

theorem cczTreeNodeOrdinal_value {depth : ℕ} (node : CCZTreeNode depth) :
    (cczTreeNodeOrdinal node).val = cczDistillationNodes depth-cczDistillationNodes (node.1.val+1)+node.2.val := by
  simpa only [cczTreeNodeOrdinal,cczTreeNodeOrder_length,cczDistillationNodes] using cczTreeNodeOrder_ordinal node

private theorem cvqcPrivate4_nodeCount_pow (depth : ℕ) : 13*cczDistillationNodes depth+1 = 14^depth := by
  simpa only [cczTreeNodeOrder_length,cczDistillationNodes] using cczTreeNodeOrder_nodes depth

private theorem cvqcPrivate4_nodeCount_strictMono : StrictMono cczDistillationNodes := by
  intro a b h
  have h1 := cvqcPrivate4_nodeCount_pow a
  have h2 := cvqcPrivate4_nodeCount_pow b
  have h3 : 14^a < 14^b := Nat.pow_lt_pow_right (by decide) h
  omega

private theorem cvqcPrivate4_nodeCount_succ (depth : ℕ) :
    cczDistillationNodes (depth+1) = cczDistillationNodes depth+14^depth := by
  have h1 := cvqcPrivate4_nodeCount_pow depth
  have h2 := cvqcPrivate4_nodeCount_pow (depth+1)
  rw [pow_succ] at h2
  omega

private def cvqcPrivate4_throughLevelPower (total ordinal : ℕ) : ℕ := 14^Nat.clog 14 (13*(total-ordinal)+1)

private def cvqcPrivate4_earlier (total ordinal : ℕ) : ℕ := total-(cvqcPrivate4_throughLevelPower total ordinal-1)/13

/-- Public child address from the chronological bottom-up node ordinal.
The tag is zero for an original selected leaf and one for an earlier
internal node. The second field is the index in that respective bank. -/
def cczChildOrdinal (total ordinal child : ℕ) : ℕ × ℕ :=
  let first := cvqcPrivate4_earlier total ordinal
  let suffix := 14*(ordinal-first)+child
  if first = 0 then (0,suffix) else (1,first-cvqcPrivate4_throughLevelPower total ordinal+suffix)

private theorem cvqcPrivate4_throughLevelPower_at {depth : ℕ} (node : CCZTreeNode depth) :
    cvqcPrivate4_throughLevelPower (cczDistillationNodes depth) (cczTreeNodeOrdinal node).val = 14^(node.1.val+1) := by
  let h := node.1.val
  let p := node.2.val
  let T := cczDistillationNodes depth
  let S := cczDistillationNodes (h+1)
  have hSmall : p < 14^h := node.2.isLt
  have hST : S ≤ T := cvqcPrivate4_nodeCount_strictMono.monotone (Nat.succ_le_of_lt node.1.isLt)
  have hPow := cvqcPrivate4_nodeCount_pow (h+1)
  have hPow' := hPow
  rw [pow_succ] at hPow'
  have hOrd : (cczTreeNodeOrdinal node).val = T-S+p := cczTreeNodeOrdinal_value node
  have hA : 13*(T-(cczTreeNodeOrdinal node).val)+1 ≤ 14^(h+1) := by
    change 13*S+1 = 14^(h+1) at hPow
    omega
  have hB : 14^h < 13*(T-(cczTreeNodeOrdinal node).val)+1 := by
    change 13*S+1 = 14^h*14 at hPow'
    omega
  have hl := (Nat.clog_le_iff_le_pow (by decide : 1 < 14)).mpr hA
  have hs := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 14)).mpr hB
  unfold cvqcPrivate4_throughLevelPower
  rw [show Nat.clog 14 (13*(T-(cczTreeNodeOrdinal node).val)+1) = h+1 by omega]

private theorem cvqcPrivate4_earlier_at {depth : ℕ} (node : CCZTreeNode depth) :
    cvqcPrivate4_earlier (cczDistillationNodes depth) (cczTreeNodeOrdinal node).val =
      cczDistillationNodes depth-cczDistillationNodes (node.1.val+1) := by
  unfold cvqcPrivate4_earlier
  rw [cvqcPrivate4_throughLevelPower_at]
  rfl

theorem cczChildOrdinal_node {depth : ℕ} (node : CCZTreeNode depth) (i : Fin 14) (h : node.1.val+1 < depth) :
    cczChildOrdinal (cczDistillationNodes depth) (cczTreeNodeOrdinal node).val i.val =
      (1,(cczTreeNodeOrdinal (node.childNode i h)).val) := by
  have hFirst := cvqcPrivate4_nodeCount_strictMono h
  unfold cczChildOrdinal
  simp only [cvqcPrivate4_earlier_at,cvqcPrivate4_throughLevelPower_at,if_neg (show cczDistillationNodes depth-
    cczDistillationNodes (node.1.val+1) ≠ 0 by omega)]
  rw [cczTreeNodeOrdinal_value node,cczTreeNodeOrdinal_value (node.childNode i h)]
  change (1,cczDistillationNodes depth-cczDistillationNodes (node.1.val+1)-14^(node.1.val+1)+
    (14*(cczDistillationNodes depth-cczDistillationNodes (node.1.val+1)+node.2.val-
      (cczDistillationNodes depth-cczDistillationNodes (node.1.val+1)))+i.val)) =
    (1,cczDistillationNodes depth-cczDistillationNodes ((node.1.val+1)+1)+(node.childPosition i).val)
  rw [cvqcPrivate4_nodeCount_succ (node.1.val+1),node.childPosition_val]
  apply congrArg (fun n : ℕ => (1,n))
  omega

theorem cczChildOrdinal_leaf {depth : ℕ} (node : CCZTreeNode depth) (i : Fin 14) (h : node.1.val+1 = depth) :
    cczChildOrdinal (cczDistillationNodes depth) (cczTreeNodeOrdinal node).val i.val = (0,(node.childLeaf i h).val) := by
  unfold cczChildOrdinal
  simp only [cvqcPrivate4_earlier_at,h,Nat.sub_self,Nat.sub_zero]
  rw [cczTreeNodeOrdinal_value,h,Nat.sub_self,Nat.zero_add]
  change (0,14*node.2.val+i.val) = (0,(node.childPosition i).val)
  rw [node.childPosition_val,Nat.mul_comm 14]

/-- Every retained child endpoint was created at an earlier ordinal of
the same bottom-up tree. -/
theorem cczTreeChildOrdinal_lt {depth : ℕ} (node : CCZTreeNode depth) (i : Fin 14) (h : node.1.val+1 < depth) :
    (cczTreeNodeOrdinal (node.childNode i h)).val < (cczTreeNodeOrdinal node).val := by
  rw [cczTreeNodeOrdinal_value (node.childNode i h),cczTreeNodeOrdinal_value node]
  let g := node.1.val+1
  have hMono : cczDistillationNodes (g+1) ≤ cczDistillationNodes depth :=
    cvqcPrivate4_nodeCount_strictMono.monotone (Nat.succ_le_of_lt h)
  have hLevel := cvqcPrivate4_nodeCount_succ g
  have hPos : (node.childPosition i).val < 14^g := (node.childPosition i).isLt
  change cczDistillationNodes depth-cczDistillationNodes (g+1)+(node.childPosition i).val <
    cczDistillationNodes depth-cczDistillationNodes g+node.2.val
  omega

/-- Polynomial-time public 14-ary lookup using only the node count,
the current chronological ordinal, and a child digit. -/
theorem cczChildOrdinal_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ total ordinal child, f (tup [unary total,unary ordinal,unary child]) =
      tup [unary (cczChildOrdinal total ordinal child).1,unary (cczChildOrdinal total ordinal child).2] := by
  let total := argument (0 : Fin 3)
  let ordinal := argument (1 : Fin 3)
  let digit := argument (2 : Fin 3)
  obtain ⟨q,hq,hQ⟩ := add (mul (constant 13) (sub total ordinal)) (constant 1)
  obtain ⟨power,hPower,hP⟩ := UnaryCeilingPower.polytime 14 14 1 (by decide) (by decide) (by decide)
  have hp : HasProgram (fun a : Fin 3 → ℕ => cvqcPrivate4_throughLevelPower (a 0) (a 1)) := by
    refine ⟨power ∘ q,hPower.comp hq,?_⟩
    intro a
    rw [Function.comp_apply,hQ,hP]
    rfl
  let direct := sub total (UnaryVariableDivision.div (sub hp (constant 1)) (constant 13))
  let loc := add (mul (constant 14) (sub ordinal direct)) digit
  obtain ⟨b,hb,hB⟩ := ifLt direct (constant 1) (constant 0) (constant 1)
  obtain ⟨j,hj,hJ⟩ := ifLt direct (constant 1) loc (add (sub direct hp) loc)
  refine ⟨fun w => tup [b w,j w],hb.tup2 hj,?_⟩
  intro n o i
  let a : Fin 3 → ℕ := ![n,o,i]
  change tup [b (input a),j (input a)] = _
  rw [hB,hJ]
  change tup [unary (if cvqcPrivate4_earlier n o < 1 then 0 else 1),
    unary (if cvqcPrivate4_earlier n o < 1 then 14*(o-cvqcPrivate4_earlier n o)+i
      else cvqcPrivate4_earlier n o-cvqcPrivate4_throughLevelPower n o+(14*(o-cvqcPrivate4_earlier n o)+i))] = _
  unfold cczChildOrdinal
  by_cases h : cvqcPrivate4_earlier n o = 0
  · simp only [if_pos (show cvqcPrivate4_earlier n o < 1 by omega),if_pos h]
  · simp only [if_neg (show ¬ cvqcPrivate4_earlier n o < 1 by omega),if_neg h]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeUseLayerLayout


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

/-- How far one injection has executed at a particular global cut boundary. -/
def nativeUseLayerStage (k : ℕ) (i : Fin 14) : Fin 11 :=
  ⟨min 10 (k - 10*i.val), Nat.lt_succ_of_le (min_le_left _ _)⟩

/-- A complete fourteen-injection physical register. Each coordinate carries
its own unopened resources, working wires, and retired lower packets. -/
abbrev NativeUseLayerRegister (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (k : ℕ) (Ref : Type*) :=
  (∀ i : Fin 14, NativeUseRegister v split tr (nativeUseLayerStage k i) Unit) × Ref

/-- The invocation coordinate and local read index at each global raw cut. -/
def nativeUseLayerAddress (k : Fin (14*10)) : Fin 14 × Fin 10 :=
  finProdFinEquiv.symm k

private theorem cvqcPrivate5_nativeUseLayerAddress_eq (k : Fin (14*10)) :
    k.val = (nativeUseLayerAddress k).1.val * 10 + (nativeUseLayerAddress k).2.val := by
  have h := congrArg (fun j : Fin (14*10) => j.val) (finProdFinEquiv.apply_symm_apply k)
  change (nativeUseLayerAddress k).2.val + 10 * (nativeUseLayerAddress k).1.val = k.val at h
  omega

theorem nativeUseLayerStage_before (k : Fin (14*10)) :
    nativeUseLayerStage k (nativeUseLayerAddress k).1 = (nativeUseLayerAddress k).2.castSucc := by
  have hk := cvqcPrivate5_nativeUseLayerAddress_eq k
  have hs := (nativeUseLayerAddress k).2.isLt
  apply Fin.ext
  change min 10 (k.val - 10*(nativeUseLayerAddress k).1.val) = (nativeUseLayerAddress k).2.val
  omega

theorem nativeUseLayerStage_after (k : Fin (14*10)) :
    nativeUseLayerStage (k.val+1) (nativeUseLayerAddress k).1 = (nativeUseLayerAddress k).2.succ := by
  have hk := cvqcPrivate5_nativeUseLayerAddress_eq k
  have hs := (nativeUseLayerAddress k).2.isLt
  apply Fin.ext
  change min 10 (k.val+1 - 10*(nativeUseLayerAddress k).1.val) = (nativeUseLayerAddress k).2.val+1
  omega

/-- All unused and previously completed invocation coordinates keep their
exact physical basis at a local cut. -/
theorem nativeUseLayerStage_other (k : Fin (14*10)) (j : Fin 14) (hj : j ≠ (nativeUseLayerAddress k).1) :
    nativeUseLayerStage (k.val+1) j = nativeUseLayerStage k j := by
  have hk := cvqcPrivate5_nativeUseLayerAddress_eq k
  have hs := (nativeUseLayerAddress k).2.isLt
  have he : j.val ≠ (nativeUseLayerAddress k).1.val := fun h => hj (Fin.ext h)
  apply Fin.ext
  change min 10 (k.val+1 - 10*j.val) = min 10 (k.val - 10*j.val)
  omega

private noncomputable def cvqcPrivate5_focusCoordinateEquiv {I : Type*} [DecidableEq I]
    (A : I → Type*) (i : I) :
    (∀ j, A j) ≃ A i × (∀ j : {j : I // j ≠ i}, A j.1) where
  toFun f := (f i,fun j => f j.1)
  invFun p j := if h : j = i then h.symm ▸ p.1 else p.2 ⟨j,h⟩
  left_inv f := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · simp
    · funext j
      simp [j.2]

private def cvqcPrivate5_attachNativeReference (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) (Ref : Type*) :
    NativeUseRegister v split tr s Unit × Ref ≃ NativeUseRegister v split tr s Ref where
  toFun z := (z.1.1,z.1.2.1,z.1.2.2.1,z.2)
  invFun z := ((z.1,z.2.1,z.2.2.1,()),z.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev NativeUseLayerSpectators (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) (Ref : Type*) :=
  (∀ j : {j : Fin 14 // j ≠ (nativeUseLayerAddress k).1},
    NativeUseRegister v split tr (nativeUseLayerStage k j.1) Unit) × Ref

private noncomputable def cvqcPrivate5_nativeUseLayerFocus (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*) (k : Fin (14*10)) (n : ℕ) (s : Fin 11)
    (hs : nativeUseLayerStage n (nativeUseLayerAddress k).1 = s)
    (ho : ∀ j : {j : Fin 14 // j ≠ (nativeUseLayerAddress k).1},
      nativeUseLayerStage n j.1 = nativeUseLayerStage k j.1) :
    NativeUseLayerRegister v split tr n Ref ≃
      NativeUseRegister v split tr s (NativeUseLayerSpectators v split tr k Ref) := by
  let A (j : Fin 11) := NativeUseRegister v split tr j Unit
  let F := cvqcPrivate5_focusCoordinateEquiv (fun j => A (nativeUseLayerStage n j)) (nativeUseLayerAddress k).1
  let current :=  Equiv.cast (congrArg A hs)
  let rest := Equiv.piCongrRight (fun j =>
    Equiv.cast (congrArg A (ho j)))
  exact (F.prodCongr (Equiv.refl Ref)).trans
    (((current.prodCongr rest).prodCongr (Equiv.refl Ref)).trans
      ((Equiv.prodAssoc _ _ _).trans (cvqcPrivate5_attachNativeReference v split tr s _)))

/-- Expose the addressed invocation without moving any remaining
coordinates through its physical gates. -/
noncomputable def nativeUseLayerInputEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*) (k : Fin (14*10)) :
    NativeUseLayerRegister v split tr k Ref ≃
      NativeUseRegister v split tr (nativeUseLayerAddress k).2.castSucc
        (NativeUseLayerSpectators v split tr k Ref) :=
  cvqcPrivate5_nativeUseLayerFocus v split tr Ref k k _ (nativeUseLayerStage_before k) (fun _ => rfl)

/-- The same addressed invocation immediately after its measurement cut. -/
noncomputable def nativeUseLayerOutputEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*) (k : Fin (14*10)) :
    NativeUseLayerRegister v split tr (k.val+1) Ref ≃
      NativeUseRegister v split tr (nativeUseLayerAddress k).2.succ
        (NativeUseLayerSpectators v split tr k Ref) :=
  cvqcPrivate5_nativeUseLayerFocus v split tr Ref k (k.val+1) _ (nativeUseLayerStage_after k)
    (fun j => nativeUseLayerStage_other k j.1 j.2)

theorem nativeUseLayerGroup_eq_local (k : Fin (14*10)) :
    nativeUseLayerGroup k = nativeUseLayerGroup (nativeUseLayerAddress k).2 := by
  apply congrArg nativeUseGroupEquiv
  apply Fin.ext
  change k.val % 10 = (k.val % 10) % 10
  exact (Nat.mod_mod _ _).symm


private abbrev cvqcPrivate5_GWord (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2
private abbrev cvqcPrivate5_LayerWord (v : ℕ) (k : Fin (14*10)) := cvqcPrivate5_GWord v (nativeUseLayerGroup k)
private abbrev cvqcPrivate5_LocalWord (v : ℕ) (k : Fin (14*10)) := cvqcPrivate5_GWord v (nativeUseLayerGroup (nativeUseLayerAddress k).2)

private def cvqcPrivate5_groupWordEquiv (v : ℕ) {g h : NativeUseGroup} (e : g = h) : cvqcPrivate5_GWord v g ≃ cvqcPrivate5_GWord v h :=
  Equiv.cast (congrArg (cvqcPrivate5_GWord v) e)

private theorem cvqcPrivate5_groupWordEquiv_add (v : ℕ) {g h : NativeUseGroup} (e : g = h)
    (x y : cvqcPrivate5_GWord v g) :
    cvqcPrivate5_groupWordEquiv v e (x+y) = cvqcPrivate5_groupWordEquiv v e x + cvqcPrivate5_groupWordEquiv v e y := by
  cases e
  rfl

/-- Moving the raw word between its global and addressed local index types. -/
noncomputable def nativeUseLayerWordEquiv (v : ℕ) (k : Fin (14*10)) : cvqcPrivate5_LayerWord v k ≃ cvqcPrivate5_LocalWord v k :=
  cvqcPrivate5_groupWordEquiv v (nativeUseLayerGroup_eq_local k)

private noncomputable instance cvqcPrivate5_instFintypeNativeUseLayerSpectators {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) :
    Fintype (NativeUseLayerSpectators v split tr k Ref) := by
  unfold NativeUseLayerSpectators
  infer_instance

/-- The literal loaded physical operation at every one of the 140 cuts,
including the correct selected invocation and arbitrary entangled spectators. -/
noncomputable def nativeUseLayerPrepare {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) :
    Matrix (cvqcPrivate5_LayerWord v k × NativeUseLayerRegister v split tr (k.val+1) Ref)
      (NativeUseLayerRegister v split tr k Ref) ℂ :=
  (nativeUsePlacedPrepare (Ref := NativeUseLayerSpectators v split tr k Ref) v split tr
    (nativeUseLayerAddress k).2).submatrix
      ((nativeUseLayerWordEquiv v k).prodCongr (nativeUseLayerOutputEquiv v split tr Ref k))
      (nativeUseLayerInputEquiv v split tr Ref k)

/-- The exact complete-buffer ciphertext action and original verifier data
at an addressed cut of the full fourteen-injection circuit. -/
noncomputable def nativeUseLayerRound {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10))
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (M : Matrix (cvqcPrivate5_LayerWord v k × NativeUseLayerRegister v split tr (k.val+1) Ref)
      (cvqcPrivate5_LayerWord v k × NativeUseLayerRegister v split tr (k.val+1) Ref) ℂ) :
    UseFreshRound (NativeUseLayerRegister v split tr k Ref)
      (NativeUseLayerRegister v split tr (k.val+1) Ref) (NativeUseLayerRegister v split tr (k.val+1) Ref)
      (cvqcPrivate5_LayerWord v k) (nativeUseLayerGroupWidth v k) :=
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let a := nativeUsePlacedRound (Ref := NativeUseLayerSpectators v split tr k Ref) v split tr π
    s (raw i) (b i) 0
  let E := nativeUseLayerWordEquiv v k
  { prepare := nativeUseLayerPrepare v split tr k
    attack := keepMeasuredWord M
    raw := E.symm a.raw
    accept := fun r => (a.accept (E r)).map E.symm.toEmbedding }

private def cvqcPrivate5_castGroupPad {v : ℕ} {g h : NativeUseGroup} (e : g = h)
    (p : g.measuredPads v) : h.measuredPads v := cast (congrArg (NativeUseGroup.measuredPads v) e) p

private theorem cvqcPrivate5_groupWordEquiv_physicalWordPad (v : ℕ) {g h : NativeUseGroup} (e : g = h)
    (p : g.measuredPads v) :
    cvqcPrivate5_groupWordEquiv v e (g.physicalWordPad v p).1 = (h.physicalWordPad v (cvqcPrivate5_castGroupPad e p)).1 := by
  cases e
  rfl

private theorem cvqcPrivate5_castGroupPad_verifierAccepts (v : ℕ) {g h : NativeUseGroup} (e : g = h)
    (π : Equiv.Perm (Positions v)) (raw : UseRawRecord v) (b : UseDecodedRecord) (p : g.measuredPads v) :
    h.verifierAccepts v π raw b (cvqcPrivate5_castGroupPad e p) ↔ g.verifierAccepts v π raw b p := by
  cases e
  rfl

/-- The actual physical acceptance predicate of the global cut agrees with
the verifier irrespective of the attack or untouched invocation coordinates. -/
theorem nativeUseLayerRound_accept {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10))
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (M : Matrix (cvqcPrivate5_LayerWord v k × NativeUseLayerRegister v split tr (k.val+1) Ref)
      (cvqcPrivate5_LayerWord v k × NativeUseLayerRegister v split tr (k.val+1) Ref) ℂ)
    (p : (nativeUseLayerGroup k).measuredPads v) :
    let a := nativeUseLayerRound v split tr k π raw b M
    let g := nativeUseLayerGroup k
    let i := (nativeUseLayerAddress k).1
    let key : cvqcPrivate5_LayerWord v k × cvqcPrivate5_LayerWord v k := g.physicalWordPad v p
    a.raw + key.1 ∈ a.accept a.raw ↔ g.verifierAccepts v π (raw i) (b i) p := by
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let r := nativeUsePlacedRound (Ref := NativeUseLayerSpectators v split tr k Ref) v split tr π
    s (raw i) (b i) 0
  let E := nativeUseLayerWordEquiv v k
  let key : cvqcPrivate5_LayerWord v k × cvqcPrivate5_LayerWord v k := (nativeUseLayerGroup k).physicalWordPad v p
  let rr : cvqcPrivate5_LocalWord v k := r.raw
  let A : cvqcPrivate5_LocalWord v k → Finset (cvqcPrivate5_LocalWord v k) := r.accept
  change E.symm rr + key.1 ∈ (A (E (E.symm rr))).map E.symm.toEmbedding ↔ _
  rw [E.apply_symm_apply, Finset.mem_map_equiv]
  change E (E.symm rr + key.1) ∈ A rr ↔ _
  have eAdd : E (E.symm rr + key.1) = rr + E key.1 := by
    calc
      _ = E (E.symm rr) + E key.1 := cvqcPrivate5_groupWordEquiv_add v (nativeUseLayerGroup_eq_local k) (E.symm rr) key.1
      _ = _ := congrArg (· + E key.1) (E.apply_symm_apply rr)
  have ePad : E key.1 = ((nativeUseLayerGroup s).physicalWordPad v
      (cvqcPrivate5_castGroupPad (nativeUseLayerGroup_eq_local k) p)).1 :=
    cvqcPrivate5_groupWordEquiv_physicalWordPad v (nativeUseLayerGroup_eq_local k) p
  rw [eAdd, ePad]
  exact (nativeUsePlacedRound_accept (Ref := NativeUseLayerSpectators v split tr k Ref)
    v split tr π s (raw i) (b i) 0 (cvqcPrivate5_castGroupPad (nativeUseLayerGroup_eq_local k) p)).trans
      (cvqcPrivate5_castGroupPad_verifierAccepts v (nativeUseLayerGroup_eq_local k) π (raw i) (b i) p)


/-- Every global placed preparation is exactly the corresponding local
native cut on its addressed invocation and the unchanged full reference. -/
theorem nativeUseLayerPrepare_apply {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10))
    (ψ : NativeUseLayerRegister v split tr k Ref → ℂ)
    (w : cvqcPrivate5_LayerWord v k) (a : NativeUseLayerRegister v split tr (k.val+1) Ref) :
    let D := nativeUseLayerInputEquiv v split tr Ref k
    let E := nativeUseLayerOutputEquiv v split tr Ref k
    let localCut := nativeUsePlacedPrepare (Ref := NativeUseLayerSpectators v split tr k Ref)
      v split tr (nativeUseLayerAddress k).2
    (nativeUseLayerPrepare v split tr k *ᵥ ψ) (w,a) =
      (localCut *ᵥ (ψ ∘ D.symm)) (nativeUseLayerWordEquiv v k w,E a) := by
  dsimp only
  unfold nativeUseLayerPrepare
  exact congrFun (Matrix.submatrix_mulVec_equiv _ ψ _ _) (w,a)

/-- The complete 140-cut placed physical schedule applies exactly the native
verifier's selected decoded history to the original raw record and original
jointly sampled pad table. -/
theorem nativeUseLayerRounds_eq_decode {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v)
    (M : ∀ k : Fin (14*10), Matrix (cvqcPrivate5_LayerWord v k × NativeUseLayerRegister v split tr (k.val+1) Ref)
      (cvqcPrivate5_LayerWord v k × NativeUseLayerRegister v split tr (k.val+1) Ref) ℂ) :
    (∀ i, decodeNativeUse split tr π (originalNativeUseAux (p i))
      (originalNativeUseKeys (p i)) (raw i) = some (b i)) ↔
    ∀ k : Fin (14*10),
      let a := nativeUseLayerRound v split tr k π raw b (M k)
      let key : cvqcPrivate5_LayerWord v k × cvqcPrivate5_LayerWord v k := (originalUseGroupedPadEquiv split tr π
        (fun i => (b i).1) (fun i => (b i).2.1) (fun i => (b i).2.2) p).2.1 k
      a.raw + key.1 ∈ a.accept a.raw := by
  let valid (i : Fin 14) (g : NativeUseGroup) :=
    g.verifierAccepts v π (raw i) (b i)
      (nativeUseGroupMeasuredPads split tr π (b i) (originalNativeUseKeys (p i)) (originalNativeUseAux (p i)) g)
  have h (k : Fin (14*10)) :
      let a := nativeUseLayerRound v split tr k π raw b (M k)
      let key : cvqcPrivate5_LayerWord v k × cvqcPrivate5_LayerWord v k := (originalUseGroupedPadEquiv split tr π
        (fun i => (b i).1) (fun i => (b i).2.1) (fun i => (b i).2.2) p).2.1 k
      a.raw + key.1 ∈ a.accept a.raw ↔ valid (nativeUseLayerAddress k).1 (nativeUseLayerGroup k) := by
    dsimp only
    rw [← originalUseGroupedPadEquiv_physicalPad split tr π b p k]
    exact nativeUseLayerRound_accept v split tr k π raw b (M k) _
  constructor
  · intro ok k
    exact (h k).2 ((decodeNativeUse_eq_some_iff_groups split tr π _ _ _ _).1 (ok _) _)
  · intro ok i
    apply (decodeNativeUse_eq_some_iff_groups split tr π _ _ _ _).2
    intro g
    let k : Fin (14*10) := finProdFinEquiv (i,nativeUseGroupEquiv.symm g)
    have hAccept := (h k).1 (ok k)
    change valid (finProdFinEquiv.symm k : Fin 14 × Fin 10).1
      (nativeUseGroupEquiv (finProdFinEquiv.symm k : Fin 14 × Fin 10).2) at hAccept
    simpa only [k, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using hAccept


theorem nativeUseLayerStage_initial (i : Fin 14) : nativeUseLayerStage 0 i = 0 := by
  apply Fin.ext
  simp [nativeUseLayerStage]

theorem nativeUseLayerStage_terminal (i : Fin 14) : nativeUseLayerStage (14*10) i = Fin.last 10 := by
  have hi := i.isLt
  apply Fin.ext
  change min 10 (14*10 - 10*i.val) = 10
  omega

private def cvqcPrivate5_stripInitialLowerPacketBank (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) :
    NativeUseRegister v split tr 0 Unit ≃
      RegisterBasis v 6 × NativeUseResourceTail v split tr 0 10 where
  toFun a := (a.1,a.2.1)
  invFun a := (a.1,a.2,Fin.elim0,())
  left_inv a := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    funext i
    exact i.elim0
  right_inv _ := rfl

private def cvqcPrivate5_stripTerminalResourceBank (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) :
    NativeUseRegister v split tr (Fin.last 10) Unit ≃ RegisterBasis v 3 × RegisterBasis v 6 where
  toFun a := (a.1,a.2.2.1)
  invFun a := (a.1,(),a.2,())
  left_inv _ := rfl
  right_inv _ := rfl

/-- Initially each invocation has exactly its six working ciphertext packets
and its complete unopened auxiliary bank. -/
def nativeUseLayerInitialEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*) :
    NativeUseLayerRegister v split tr 0 Ref ≃
      (Fin 14 → RegisterBasis v 6 × NativeUseResourceTail v split tr 0 10) × Ref :=
  (Equiv.piCongrRight (fun i =>
    (Equiv.cast (congrArg (fun s => NativeUseRegister v split tr s Unit)
      (nativeUseLayerStage_initial i))).trans (cvqcPrivate5_stripInitialLowerPacketBank v split tr))).prodCongr (Equiv.refl Ref)

/-- The terminal physical basis exposes the fourteen three-packet output
registers and the 84 separately padded lower-track endpoints. -/
def nativeUseLayerTerminalEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*) :
    NativeUseLayerRegister v split tr (14*10) Ref ≃
      ((Fin 14 → RegisterBasis v 3) × (Fin 14 → RegisterBasis v 6)) × Ref :=
  ((Equiv.piCongrRight (fun i =>
    (Equiv.cast (congrArg (fun s => NativeUseRegister v split tr s Unit)
      (nativeUseLayerStage_terminal i))).trans (cvqcPrivate5_stripTerminalResourceBank v split tr))).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)).prodCongr (Equiv.refl Ref)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZLoadedFrameTransport


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.TrapCode

open PauliBinary
open scoped Matrix Classical

/-- Compose a Pauli in the clear trap layout with the existing physical pad,
conjugating the added masks into the packet's actual coordinates. -/
def absorbPacketFrame {v : ℕ} (π : Equiv.Perm (Positions v)) (p f : Pad (Positions v)) :
    Pad (Positions v) :=
  ⟨p.x + f.x ∘ π.symm, p.z + f.z ∘ π.symm⟩

private noncomputable def cvqcPrivate6_localPhase {v : ℕ} (p : Pad (Positions v)) (a : Report v) : ℂ :=
  PauliBinary.sign (p.z ⬝ᵥ (a + p.x))

private theorem cvqcPrivate6_absorbPacketFrame_index {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p f : Pad (Positions v)) (a : Report v) :
    rawZIndex (Equiv.refl _) f (rawZIndex π p a) = rawZIndex π (absorbPacketFrame π p f) a := by
  funext i
  simp [rawZIndex, absorbPacketFrame, Pi.add_apply, Function.comp_apply, add_assoc]

private theorem cvqcPrivate6_absorbPacketFrame_phase {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p f : Pad (Positions v)) (a : Report v) :
    cvqcPrivate6_localPhase p a * cvqcPrivate6_localPhase f (rawZIndex π p a) =
      PauliBinary.sign (p.z ⬝ᵥ (f.x ∘ π.symm)) * cvqcPrivate6_localPhase (absorbPacketFrame π p f) a := by
  let x := f.x ∘ π.symm
  let z := f.z ∘ π.symm
  let a₀ := a + p.x
  have hIndex : (a₀ + x) ∘ π = a₀ ∘ π + f.x := by
    funext i
    simp [x, Pi.add_apply, Function.comp_apply]
  have hDot : f.z ⬝ᵥ ((a₀ + x) ∘ π) = z ⬝ᵥ (a₀ + x) := by
    unfold dotProduct
    rw [← Equiv.sum_comp π (fun i => z i * (a₀ + x) i)]
    simp [z]
  have hZero (k : ZMod 2) : k+k=0 := (by decide : ∀ k : ZMod 2, k+k=0) k
  have hexp : p.z ⬝ᵥ a₀ + z ⬝ᵥ (a₀+x) = p.z ⬝ᵥ x + (p.z+z) ⬝ᵥ (a₀+x) := by
    calc
      _ = p.z ⬝ᵥ a₀ + (p.z ⬝ᵥ x + p.z ⬝ᵥ x) + z ⬝ᵥ (a₀+x) := by
        rw [hZero (p.z ⬝ᵥ x), add_zero]
      _ = _ := by
        rw [add_dotProduct, dotProduct_add p.z a₀ x]
        abel
  change PauliBinary.sign (p.z ⬝ᵥ a₀) * PauliBinary.sign (f.z ⬝ᵥ (a₀ ∘ π + f.x)) =
    PauliBinary.sign (p.z ⬝ᵥ x) * PauliBinary.sign ((p.z+z) ⬝ᵥ (a+(p.x+x)))
  rw [← hIndex, hDot, ← add_assoc, ← PauliBinary.sign_add, ← PauliBinary.sign_add]
  exact congrArg PauliBinary.sign hexp

private theorem cvqcPrivate6_sign_sum {I : Type*} [Fintype I] (x : I → ZMod 2) :
    PauliBinary.sign (∑ i, x i) = ∏ i, PauliBinary.sign (x i) := by
  refine Finset.induction_on Finset.univ ?_ ?_
  · simp [PauliBinary.sign_zero]
  · intro q s h ih
    rw [Finset.sum_insert h, Finset.prod_insert h, PauliBinary.sign_add, ih]

/-- Affine key update on every packet, for an arbitrary joint ciphertext
state. Any Pauli phase is global even in the presence of entanglement. -/
theorem applyPacketPads_absorbFrame {I Ref : Type*} [Fintype I] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (key f : I → Pad (Positions v))
    (ψ : (I → Report v) → Ref → ℂ) (a : I → Report v) (r : Ref) :
    applyPacketPads π key (applyPacketPads (Equiv.refl _) f ψ) a r =
      PauliBinary.sign (∑ i, (key i).z ⬝ᵥ ((f i).x ∘ π.symm)) *
        applyPacketPads π (fun i => absorbPacketFrame π (key i) (f i)) ψ a r := by
  rw [cvqcPrivate6_sign_sum]
  change (∏ i, cvqcPrivate6_localPhase (key i) (a i)) *
      ((∏ i, cvqcPrivate6_localPhase (f i) (rawZIndex π (key i) (a i))) *
        ψ (fun i => rawZIndex (Equiv.refl _) (f i) (rawZIndex π (key i) (a i))) r) =
    (∏ i, PauliBinary.sign ((key i).z ⬝ᵥ ((f i).x ∘ π.symm))) *
      ((∏ i, cvqcPrivate6_localPhase (absorbPacketFrame π (key i) (f i)) (a i)) *
        ψ (fun i => rawZIndex π (absorbPacketFrame π (key i) (f i)) (a i)) r)
  simp only [cvqcPrivate6_absorbPacketFrame_index]
  rw [← mul_assoc, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp only [cvqcPrivate6_absorbPacketFrame_phase]

/-- The exact decoded output frame in H and controlled CNOT therefore moves
under the updated physical pad, including on faulty under-pad amplitudes. -/
theorem applyPacketPads_absorbLogicalFrame {I Ref : Type*} [Fintype I] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (key : I → Pad (Positions v)) (f : I → Bool × Bool)
    (ψ : (I → Report v) → Ref → ℂ) (a : I → Report v) (r : Ref) :
    applyPacketPads π key (applyPacketPads (Equiv.refl _)
      (fun i => ⟨dataMask (f i).1,dataMask (f i).2⟩) ψ) a r =
      PauliBinary.sign (∑ i, (key i).z ⬝ᵥ logicalPhysicalMask π (f i).1) *
        applyPacketPads π (fun i => absorbLogicalFrame π (key i) (f i).1 (f i).2) ψ a r :=
  applyPacketPads_absorbFrame π key (fun i => ⟨dataMask (f i).1,dataMask (f i).2⟩) ψ a r

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZLoadedSurvivorPad


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open Distillation
open scoped Matrix Kronecker

private abbrev cvqcPrivate7_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate7_Key (m : ℕ) := cvqcPrivate7_Word m × cvqcPrivate7_Word m

/-- A pad on all surviving packets can pass through the actual raw-word
projection. No assumption is made about entanglement with the consumed word. -/
theorem measuredWordSlice_mul_survivor {m : ℕ} {A : Type*}
    [Fintype A] [DecidableEq A] (y : cvqcPrivate7_Word m) (P : Matrix A A ℂ) :
    measuredWordSlice y * ((1 : Matrix (cvqcPrivate7_Word m) (cvqcPrivate7_Word m) ℂ) ⊗ₖ P) = P * measuredWordSlice y := by
  ext a x
  change (∑ j : cvqcPrivate7_Word m × A, (if j.1 = y ∧ j.2 = a then (1 : ℂ) else 0) *
      ((1 : Matrix (cvqcPrivate7_Word m) (cvqcPrivate7_Word m) ℂ) ⊗ₖ P) j x) =
    ∑ j : A, P a j * (if x.1 = y ∧ x.2 = j then (1 : ℂ) else 0)
  rw [Finset.sum_eq_single (y,a)]
  · simp only [and_self, if_true, one_mul]
    change (1 : Matrix (cvqcPrivate7_Word m) (cvqcPrivate7_Word m) ℂ) y x.1 * P a x.2 =
      ∑ j : A, P a j * (if x.1 = y ∧ x.2 = j then (1 : ℂ) else 0)
    rw [Matrix.one_apply]
    by_cases hx : x.1 = y
    · simp [hx]
    · have hy : y ≠ x.1 := Ne.symm hx
      simp [hx, hy]
  · intro j _ hj
    have he : ¬ (j.1 = y ∧ j.2 = a) := fun h => hj (Prod.ext h.1 h.2)
    simp [he]
  · simp

/-- Detach the surviving pad from the entire inner accepted operator, before
composing with the one shared raw/history-dependent ciphertext residual. -/
theorem measuredWordSlice_twirl_survivor {m : ℕ} {A : Type*}
    [Fintype A] [DecidableEq A] (y : cvqcPrivate7_Word m) (P : Matrix A A ℂ)
    (ρ : Matrix (cvqcPrivate7_Word m × A) (cvqcPrivate7_Word m × A) ℂ) :
    let U := (1 : Matrix (cvqcPrivate7_Word m) (cvqcPrivate7_Word m) ℂ) ⊗ₖ P
    let H := measuredWordSlice (A := A) y
    H * (U * ρ * Uᴴ) * Hᴴ = P * (H * ρ * Hᴴ) * Pᴴ := by
  let U := (1 : Matrix (cvqcPrivate7_Word m) (cvqcPrivate7_Word m) ℂ) ⊗ₖ P
  let H := measuredWordSlice (A := A) y
  have h : H * U = P * H := measuredWordSlice_mul_survivor y P
  change H * (U * ρ * Uᴴ) * Hᴴ = _
  calc
    _ = (H * U) * ρ * (H * U)ᴴ := by
      simp only [H, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [h]
      simp only [H, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem cvqcPrivate7_amplitudeDensity_survivor {A B : Type*} [Fintype A]
    (K : Matrix B A ℂ) (ψ : A → ℂ) :
    amplitudeDensity (K *ᵥ ψ) = K * amplitudeDensity ψ * Kᴴ := by
  unfold amplitudeDensity
  rw [Matrix.vecMulVec_eq Unit, Matrix.vecMulVec_eq Unit, ← Matrix.conjTranspose_replicateCol,
    ← Matrix.conjTranspose_replicateCol, Matrix.replicateCol_mulVec, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- One actual raw cut transfers to the next initialized ciphertext form.
The same surviving-key operator encrypts all compatible inner outcomes, and
the retained Fourier coefficient is shared by all these inner branches. -/
theorem loadedRawRead_sharedResidual_survivingPad {m : ℕ} {C A B : Type*}
    [Fintype C] [Fintype A] [DecidableEq C] [DecidableEq A]
    (W : Matrix (cvqcPrivate7_Word m × A) C ℂ) (hW : Wᴴ * W = 1) (G : Matrix C C ℂ)
    (M : Matrix (cvqcPrivate7_Word m × B) (cvqcPrivate7_Word m × A) ℂ)
    (accept : cvqcPrivate7_Word m → Finset (cvqcPrivate7_Word m)) (raw : cvqcPrivate7_Word m)
    (seed : cvqcPrivate7_Key m → C → ℂ) (prepared : cvqcPrivate7_Word m × A → ℂ)
    (P : Matrix A A ℂ) (phase : cvqcPrivate7_Key m → ZMod 2)
    (hPrep : ∀ p, W *ᵥ seed p = PauliBinary.sign (phase p) •
      measuredBasisPad p (((1 : Matrix (cvqcPrivate7_Word m) (cvqcPrivate7_Word m) ℂ) ⊗ₖ P) *ᵥ prepared)) :
    let J := M * (W * G * Wᴴ)
    (Fintype.card (cvqcPrivate7_Key m) : ℂ)⁻¹ •
      (∑ p : cvqcPrivate7_Key m, if raw + p.1 ∈ accept raw then
        amplitudeDensity (fun b => (M *ᵥ (W *ᵥ (G *ᵥ seed p))) (raw,b))
      else 0) =
    ∑ q : cvqcPrivate7_Key m, let R := retainedPauliResidual (keepMeasuredWord J) q raw
      R * (P * (∑ y ∈ accept raw, let H := measuredWordSlice (A := A) (y + q.1)
        H * amplitudeDensity prepared * Hᴴ) * Pᴴ) * Rᴴ := by
  classical
  rw [loadedRawRead_sharedResidual W hW G M accept raw seed _ phase hPrep]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  dsimp only
  simp only [cvqcPrivate7_amplitudeDensity_survivor, measuredWordSlice_twirl_survivor, Matrix.mul_sum, Matrix.sum_mul]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeClearRows


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate8_PacketWidth (v : ℕ) := 3 * 7 ^ v
private abbrev cvqcPrivate8_BellWord (v n : ℕ) := Fin (n * (cvqcPrivate8_PacketWidth v + cvqcPrivate8_PacketWidth v)) → ZMod 2
private abbrev cvqcPrivate8_GWord (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

/-- Convert the physical positions in a single raw word to the unpadded trap
ordering used by the exact under-pad X/Z measurement. -/
def directClearWordEquiv (v : ℕ) (π : Equiv.Perm (Positions v)) :
    Equiv.Perm (Fin (cvqcPrivate8_PacketWidth v) → ZMod 2) :=
  (useReportWord v).symm.trans <|
    (Equiv.arrowCongr π.symm (Equiv.refl _)).trans (useReportWord v)

theorem directClearWordEquiv_unpack (v : ℕ) (π : Equiv.Perm (Positions v))
    (w : Fin (cvqcPrivate8_PacketWidth v) → ZMod 2) :
    (useReportWord v).symm (directClearWordEquiv v π w) = (useReportWord v).symm w ∘ π := by
  unfold directClearWordEquiv
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Apply the same secret position permutation to both original words of
every Bell record, preserving the literal pair and X/Z bit order. -/
def bellClearWordEquiv (v n : ℕ) (π : Equiv.Perm (Positions v)) :
    Equiv.Perm (cvqcPrivate8_BellWord v n) :=
  (packBellWords v n).symm.trans <|
    (Equiv.piCongrRight fun _ : Fin n =>
      (Equiv.arrowCongr π.symm (Equiv.refl _)).prodCongr
        (Equiv.arrowCongr π.symm (Equiv.refl _))).trans (packBellWords v n)

theorem bellClearWordEquiv_unpack (v n : ℕ) (π : Equiv.Perm (Positions v))
    (w : cvqcPrivate8_BellWord v n) (j : Fin n) :
    (packBellWords v n).symm (bellClearWordEquiv v n π w) j =
      (((packBellWords v n).symm w j).1 ∘ π, ((packBellWords v n).symm w j).2 ∘ π) := by
  unfold bellClearWordEquiv
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem preparePhysicalDirectRead_clear_rows {A C : Type*} [Fintype A] [DecidableEq A]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ) :
    preparePhysicalDirectRead v basis π P =
      (preparePhysicalDirectRead v basis (Equiv.refl _) P).submatrix
        ((directClearWordEquiv v π).prodCongr (Equiv.refl _)) id := by
  ext ⟨w,a⟩ c
  simp only [preparePhysicalDirectRead, Matrix.submatrix_apply, Equiv.prodCongr_apply,
    Prod.map, Equiv.coe_refl, id_eq, Function.comp_id, directClearWordEquiv_unpack]

theorem preparePhysicalBellRead_clear_rows {A C : Type*} [Fintype A] [DecidableEq A]
    (v n : ℕ) (π : Equiv.Perm (Positions v))
    (P : Matrix ((Fin n → BellRecord v) × A) C ℂ) :
    preparePhysicalBellRead v n π P =
      (preparePhysicalBellRead v n (Equiv.refl _) P).submatrix
        ((bellClearWordEquiv v n π).prodCongr (Equiv.refl _)) id := by
  ext ⟨w,a⟩ c
  simp only [preparePhysicalBellRead, Matrix.submatrix_apply, Equiv.prodCongr_apply,
    Prod.map, Equiv.coe_refl, id_eq, Function.comp_id, bellClearWordEquiv_unpack]

/-- The clear-word map at each of the ten chronological cuts, shared by all
fourteen invocations. -/
def nativeUseGroupClearWordEquiv (v : ℕ) (π : Equiv.Perm (Positions v))
    (g : NativeUseGroup) : Equiv.Perm (cvqcPrivate8_GWord v g) :=
  match g with
  | .hadamard _ => bellClearWordEquiv v 1 π
  | .controlled _ => bellClearWordEquiv v 8 π
  | .direct _ => directClearWordEquiv v π

/-- The under-pad preparation is the physical preparation with the measured bit
ordering changed by the actual trap permutation. Survivors use clear order. -/
noncomputable def nativeUsePlacedClearPrepare {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) :
    Matrix (cvqcPrivate8_GWord v (nativeUseLayerGroup s) × NativeUseRegister v split tr s.succ Ref)
      (NativeUseRegister v split tr s.castSucc Ref) ℂ :=
  (nativeUsePlacedPrepare v split tr s).submatrix
    ((nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr (Equiv.refl _)) id

/-- The clear row change does not move a surviving ciphertext coordinate or
modify any prelude CNOT, loading, address, or auxiliary endpoint. -/
theorem nativeUsePlacedClearPrepare_apply {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10)
    (ψ : NativeUseRegister v split tr s.castSucc Ref → ℂ)
    (w : cvqcPrivate8_GWord v (nativeUseLayerGroup s)) (x : NativeUseRegister v split tr s.succ Ref) :
    (nativeUsePlacedClearPrepare v split tr π s *ᵥ ψ) (w,x) =
      (nativeUsePlacedPrepare v split tr s *ᵥ ψ)
        (nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s) w,x) :=
  rfl

/-- The literal global register placement of the clear cut. The raw word
and addressed invocation have the same types as the actual prepared cut. -/
noncomputable def nativeUseLayerClearPrepare {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : Fin (14*10)) :
    Matrix (cvqcPrivate8_GWord v (nativeUseLayerGroup k) × NativeUseLayerRegister v split tr (k.val+1) Ref)
      (NativeUseLayerRegister v split tr k Ref) ℂ := by
  let s := (nativeUseLayerAddress k).2
  letI : Fintype (NativeUseLayerSpectators v split tr k Ref) := by
    unfold NativeUseLayerSpectators
    infer_instance
  exact (nativeUsePlacedClearPrepare (Ref := NativeUseLayerSpectators v split tr k Ref)
    v split tr π s).submatrix
      ((nativeUseLayerWordEquiv v k).prodCongr (nativeUseLayerOutputEquiv v split tr Ref k))
      (nativeUseLayerInputEquiv v split tr Ref k)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeClearFrames


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.TrapCode

open PauliBinary
open scoped Matrix Classical

/-- Matrix of the original packet pads and trap ordering on a joint register.
The matrix has a single nonzero entry in each row, including malformed inputs. -/
noncomputable def packetBankPadMatrix {I : Type*} [Fintype I] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p : I → Pad (Positions v)) :
    Matrix (I → Report v) (I → Report v) ℂ :=
  Matrix.of fun a b =>
    if b = (fun i => rawZIndex π (p i) (a i)) then
      ∏ i, PauliBinary.sign ((p i).z ⬝ᵥ (a i + (p i).x))
    else 0

theorem packetBankPadMatrix_mulVec {I : Type*} [Fintype I] [DecidableEq I] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p : I → Pad (Positions v))
    (φ : (I → Report v) → ℂ) (a : I → Report v) :
    (packetBankPadMatrix π p *ᵥ φ) a = applyPacketPads π p (fun x (_ : Unit) => φ x) a () := by
  simp only [packetBankPadMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, applyPacketPads]
  rfl

/-- The arbitrary joint pad is a signed permutation, with an exact right inverse. -/
theorem packetBankPadMatrix_mul_conjTranspose {I : Type*} [Fintype I] [DecidableEq I] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p : I → Pad (Positions v)) :
    packetBankPadMatrix π p * (packetBankPadMatrix π p)ᴴ = 1 := by
  let f (a : I → Report v) := fun i => rawZIndex π (p i) (a i)
  let z (a : I → Report v) := ∏ i, PauliBinary.sign ((p i).z ⬝ᵥ (a i + (p i).x))
  have inj : Function.Injective f := by
    intro a b h
    funext i j
    have he := congrFun (congrFun h i) (π.symm j)
    change (a i + (p i).x) (π (π.symm j)) = (b i + (p i).x) (π (π.symm j)) at he
    simpa only [Equiv.apply_symm_apply, Pi.add_apply, add_left_inj] using he
  have hz (a : I → Report v) : z a * star (z a) = 1 := by
    dsimp only [z]
    rw [star_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    generalize (p i).z ⬝ᵥ (a i + (p i).x) = x
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) x with rfl | rfl <;> simp
  ext a b
  change (∑ c, (if c = f a then z a else 0) * star (if c = f b then z b else 0)) = (1 : Matrix _ _ ℂ) a b
  rw [Finset.sum_eq_single (f a)]
  · by_cases h : a = b
    · subst b
      simp only [if_true, Matrix.one_apply, hz]
    · have h' : f a ≠ f b := fun he => h (inj he)
      simp only [if_true, h', if_false, star_zero, mul_zero, Matrix.one_apply, h]
  · intro c _ h
    simp only [h, if_false, zero_mul]
  · simp

/-- A decoded frame changes the independent pad and factors out a single
phase from the joint operator. -/
theorem packetBankPadMatrix_absorbLogicalFrame {I : Type*} [Fintype I] [DecidableEq I] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p : I → Pad (Positions v)) (f : I → Bool × Bool) :
    packetBankPadMatrix π p =
      PauliBinary.sign (∑ i, (p i).z ⬝ᵥ logicalPhysicalMask π (f i).1) •
        (packetBankPadMatrix π (fun i => absorbLogicalFrame π (p i) (f i).1 (f i).2) *
          (packetBankPadMatrix (Equiv.refl _) (fun i => ⟨dataMask (f i).1,dataMask (f i).2⟩))ᴴ) := by
  let F := packetBankPadMatrix (v := v) (Equiv.refl _) (fun i => ⟨dataMask (f i).1,dataMask (f i).2⟩)
  let P := packetBankPadMatrix π p
  let Q := packetBankPadMatrix π (fun i => absorbLogicalFrame π (p i) (f i).1 (f i).2)
  let z := PauliBinary.sign (∑ i, (p i).z ⬝ᵥ logicalPhysicalMask π (f i).1)
  have he : P * F = z • Q := by
    apply Matrix.mulVec_injective
    funext φ a
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Pi.smul_apply, packetBankPadMatrix_mulVec,
      packetBankPadMatrix_mulVec]
    change applyPacketPads π p (fun x (_ : Unit) => (F *ᵥ φ) x) a () =
      z * applyPacketPads π (fun i => absorbLogicalFrame π (p i) (f i).1 (f i).2) (fun x (_ : Unit) => φ x) a ()
    simp_rw [F, packetBankPadMatrix_mulVec]
    exact applyPacketPads_absorbLogicalFrame π p f (fun x (_ : Unit) => φ x) a ()
  change P = z • (Q * Fᴴ)
  rw [← Matrix.smul_mul, ← he, Matrix.mul_assoc, packetBankPadMatrix_mul_conjTranspose, Matrix.mul_one]

end QSampVerif.TrapCode

namespace QSampVerif.CCZInjection

open TrapCode GardenHose Distillation
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate9_GWord (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

/-- Physical logical frame on one of the four actual controlled gadget outputs. -/
def nativeUseControlledFrame (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (c : Fin 3) (lower : Bool) (j : Fin 2) :
    Bool × Bool :=
  let t := splitLayerLabels split (b.2.1 c)
  let f := gadgetOutputFrames cnotFrameUpdate (useDecodedBit b.2.2 c)
    (layerReports tr t.1) (layerReports tr t.2)
  let k := tr.symm (lower,j)
  (trackBitsEquiv tr f.2 k,trackBitsEquiv tr f.1 k)

/-- Frames after each raw group on the working packets. The Pauli instructed
between consecutive groups is included with that preceding group's frame. -/
def nativeUseWorkingFrame (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (s : Fin 10) :
    Fin (nativeUseWorkingCount s.succ) → Bool × Bool :=
  fun j => match s.val with
  | 0 => if j.val = 5 then b.1 0 else (false,false)
  | 2 => if j.val = 1 then b.1 1 else (false,false)
  | 3 => if j.val = 0 then nativeUseControlledFrame split tr b 0 false 0
         else if j.val = 1 then nativeUseControlledFrame split tr b 0 false 1 else (false,false)
  | 4 => if j.val = 1 then b.1 2 else (false,j.val == 2 && useDecodedBit b.2.2 0)
  | 6 => if j.val = 0 then nativeUseControlledFrame split tr b 1 false 0
         else if j.val = 2 then nativeUseControlledFrame split tr b 1 false 1
         else (j.val == 1 && useDecodedBit b.2.2 1,false)
  | 8 => if j.val = 1 then nativeUseControlledFrame split tr b 2 false 0
         else if j.val = 2 then nativeUseControlledFrame split tr b 2 false 1
         else (j.val == 0 && useDecodedBit b.2.2 2,false)
  | 9 => if j.val = 2 then b.1 3 else (false,false)
  | _ => (false,false)

/-- The two just-retired lower packets receive their own native output
frames, and all lower packets retired at prior cuts remain untouched. -/
def nativeUseLowerFrame (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (s : Fin 10) :
    Fin (nativeUseLowerCount s.succ) → Bool × Bool :=
  fun j => match s.val with
    | 3 => nativeUseControlledFrame split tr b 0 true ⟨j.val % 2, by omega⟩
    | 6 => if 2 ≤ j.val then nativeUseControlledFrame split tr b 1 true ⟨j.val % 2, by omega⟩
           else (false,false)
    | 8 => if 4 ≤ j.val then nativeUseControlledFrame split tr b 2 true ⟨j.val % 2, by omega⟩
           else (false,false)
    | _ => (false,false)

private def cvqcPrivate9_framePad (v : ℕ) (f : Bool × Bool) : Pad (Positions v) :=
  ⟨dataMask f.1,dataMask f.2⟩

/-- Fixed under-pad clear output corrections, acting on the working packets
and precisely the currently retired lower packets. The unopened resources
and all independent reference registers are carried through. -/
noncomputable def nativeUseOutputFrameMatrix {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) :
    Matrix (NativeUseRegister v split tr s.succ Ref) (NativeUseRegister v split tr s.succ Ref) ℂ :=
  packetBankPadMatrix (Equiv.refl _) (cvqcPrivate9_framePad v ∘ nativeUseWorkingFrame split tr b s) ⊗ₖ
    ((1 : Matrix (NativeUseResourceTail v split tr s.succ (10 - (s.succ : ℕ)))
        (NativeUseResourceTail v split tr s.succ (10 - (s.succ : ℕ))) ℂ) ⊗ₖ
      (packetBankPadMatrix (Equiv.refl _) (cvqcPrivate9_framePad v ∘ nativeUseLowerFrame split tr b s) ⊗ₖ
        (1 : Matrix Ref Ref ℂ)))

/-- The complete clear preparation and decoded output correction. The same
clear correction is used for every measured word in this decoded group. -/
noncomputable def nativeUsePlacedDecodedPrepare {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) (b : UseDecodedRecord) :
    Matrix (cvqcPrivate9_GWord v (nativeUseLayerGroup s) × NativeUseRegister v split tr s.succ Ref)
      (NativeUseRegister v split tr s.castSucc Ref) ℂ :=
  ((1 : Matrix (cvqcPrivate9_GWord v (nativeUseLayerGroup s)) (cvqcPrivate9_GWord v (nativeUseLayerGroup s)) ℂ) ⊗ₖ
    (nativeUseOutputFrameMatrix v split tr b s)ᴴ) * nativeUsePlacedClearPrepare v split tr π s

set_option backward.isDefEq.respectTransparency false in
/-- Restrict the clear prepared group to a measured word. The entire decoded
correction then acts on its surviving clear packets, independently of the raw word. -/
theorem nativeUsePlacedDecodedPrepare_slice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) (b : UseDecodedRecord) (y : cvqcPrivate9_GWord v (nativeUseLayerGroup s)) :
    measuredWordSlice y * nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b =
      (nativeUseOutputFrameMatrix v split tr b s)ᴴ *
        (measuredWordSlice y * nativeUsePlacedClearPrepare v split tr π s) := by
  unfold nativeUsePlacedDecodedPrepare
  rw [← Matrix.mul_assoc, measuredWordSlice_mul_survivor, Matrix.mul_assoc]

/-- Place the complete decoded preparation into the original fourteen-use
layout, keeping the other thirteen invocation registers in the reference. -/
noncomputable def nativeUseLayerDecodedPrepare {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : Fin (14*10)) (b : Fin 14 → UseDecodedRecord) :
    Matrix (cvqcPrivate9_GWord v (nativeUseLayerGroup k) × NativeUseLayerRegister v split tr (k.val+1) Ref)
      (NativeUseLayerRegister v split tr k Ref) ℂ := by
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  letI : Fintype (NativeUseLayerSpectators v split tr k Ref) := by
    unfold NativeUseLayerSpectators
    infer_instance
  exact (nativeUsePlacedDecodedPrepare (Ref := NativeUseLayerSpectators v split tr k Ref)
    v split tr π s (b i)).submatrix
      ((nativeUseLayerWordEquiv v k).prodCongr (nativeUseLayerOutputEquiv v split tr Ref k))
      (nativeUseLayerInputEquiv v split tr Ref k)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeReadPadMatrices


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.TrapCode

open PauliBinary
open scoped Matrix Kronecker Classical

/-- Attach the joint packet pad to an arbitrary independent spectator
operator, retaining every off-diagonal amplitude. -/
theorem packetBankPadMatrix_tensor_mulVec {I Ref : Type*} [Fintype I] [Fintype Ref]
    {v : ℕ} (π : Equiv.Perm (Positions v)) (p : I → Pad (Positions v))
    (F : Matrix Ref Ref ℂ) (φ : (I → Report v) × Ref → ℂ) (a : I → Report v) (r : Ref) :
    ((packetBankPadMatrix π p ⊗ₖ F) *ᵥ φ) (a,r) =
      applyPacketPads π p (fun x t => (F *ᵥ (fun y => φ (x,y))) t) a r := by
  change (∑ z : (I → Report v) × Ref, (packetBankPadMatrix π p ⊗ₖ F) (a,r) z * φ z) = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, packetBankPadMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (fun i => rawZIndex π (p i) (a i))]
  · simp only [if_true, mul_assoc, ← Finset.mul_sum]
    rfl
  · intro x _ h
    simp only [h, if_false, zero_mul, Finset.sum_const_zero]
  · simp

end QSampVerif.TrapCode

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary Distillation
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate10_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate10_Key (m : ℕ) := cvqcPrivate10_Word m × cvqcPrivate10_Word m

private theorem cvqcPrivate10_wordPadMatrix_tensor_mulVec {m : ℕ} {A : Type*} [Fintype A]
    (p : cvqcPrivate10_Key m) (F : Matrix A A ℂ) (φ : cvqcPrivate10_Word m × A → ℂ) (w : cvqcPrivate10_Word m) (a : A) :
    ((wordPadMatrix p ⊗ₖ F) *ᵥ φ) (w,a) =
      (measuredBasisPad p (fun z =>
        (F *ᵥ fun x => φ (z.1,x)) z.2)) (w,a) := by
  change (∑ z : cvqcPrivate10_Word m × A, (wordPadMatrix p ⊗ₖ F) (w,a) z * φ z) = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, wordPadMatrix_entry]
  rw [Finset.sum_eq_single (w+p.1)]
  · simp only [if_true, mul_assoc, ← Finset.mul_sum]
    rfl
  · intro x _ h
    simp only [h, if_false, zero_mul, Finset.sum_const_zero]
  · simp

private theorem cvqcPrivate10_directRead_mulVec_spectator {A : Type*} [Fintype A] {v : ℕ}
    (basis : MeasurementBasis) (S : Matrix A A ℂ) (ψ : Report v → A → ℂ)
    (raw : Report v) (a : A) :
    basis.amplitude (fun x => S *ᵥ ψ x) raw a = (S *ᵥ basis.amplitude ψ raw) a := by
  cases basis
  · rfl
  · simp only [MeasurementBasis.amplitude, TrapCode.fourier, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Exact matrix transport for the native direct X/Z round, with an
arbitrary loaded state and the routed operators for all surviving packets. -/
theorem nativeDirect_clearPadMatrix_transport {A C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v : ℕ) (π : Equiv.Perm (Positions v)) (basis : MeasurementBasis) (p : Pad (Positions v))
    (P : Matrix (Report v × A) C ℂ) (Q₀ : Matrix C C ℂ) (Q₁ : Matrix A A ℂ)
    (hRoute : ∀ (φ : C → ℂ) (w : Report v) (a : A),
      (P *ᵥ (Q₀ *ᵥ φ)) (w,a) = encrypt π p (fun x => Q₁ *ᵥ (fun y => (P *ᵥ φ) (x,y))) w a) :
    let W := preparePhysicalDirectRead v basis (Equiv.refl _) P
    let U := preparePhysicalDirectRead v basis π P
    W * Q₀ = PauliBinary.sign (if basis = .x then p.x ⬝ᵥ p.z else 0) •
      ((wordPadMatrix (directWordPad v basis p) ⊗ₖ Q₁) * U) := by
  dsimp only
  apply Matrix.mulVec_injective
  funext φ ⟨w,a⟩
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply, cvqcPrivate10_wordPadMatrix_tensor_mulVec]
  let z := directWordPad v basis p
  let U := preparePhysicalDirectRead v basis π P
  let u := (useReportWord v).symm (w+z.1) ∘ π
  let ψ := fun (x : Report v) (y : A) => (P *ᵥ φ) (x,y)
  have hp := congrFun (preparePhysicalDirectRead_pad_transport v basis π p P (Q₀ *ᵥ φ)
    (fun x => Q₁ *ᵥ ψ x) (hRoute φ)) (w,a)
  refine hp.trans (congrArg (PauliBinary.sign (if basis = .x then p.x ⬝ᵥ p.z else 0) * ·) ?_)
  unfold measuredBasisPad
  congr 1
  change basis.amplitude (fun x => Q₁ *ᵥ ψ x) u a =
    (Q₁ *ᵥ fun y => (U *ᵥ φ) (w+z.1,y)) a
  rw [cvqcPrivate10_directRead_mulVec_spectator]
  congr 1
  funext y
  exact (preparePhysicalDirectRead_apply v basis π P φ (w+z.1) y).symm

theorem measureRawPairs_mulVec_spectator {A : Type*} [Fintype A]
    (v n : ℕ) (S : Matrix A A ℂ) (φ : (Fin n → BellRecord v) → A → ℂ)
    (raw : Fin n → BellRecord v) (a : A) :
    measureRawPairs v n (fun x => S *ᵥ φ x) raw a =
      (S *ᵥ measureRawPairs v n φ raw) a := by
  simp only [measureRawPairs, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The exact two-sided pad transport for a Bell group follows from its
actual endpoint routing. It retains both raw packet words and the joint
surviving ciphertext operator. -/
theorem nativeBell_clearPadMatrix_transport {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (Q₀ : Matrix C C ℂ) (Q₁ : Matrix A A ℂ)
    (hRoute : ∀ (φ : C → ℂ) (w : Fin n → BellRecord v) (a : A),
      (P *ᵥ (Q₀ *ᵥ φ)) (w,a) = encryptBellPackets v n π p q (fun x =>
        Q₁ *ᵥ (fun y => (P *ᵥ φ) (x,y))) w a) :
    let W := preparePhysicalBellRead v n (Equiv.refl _) P
    let U := preparePhysicalBellRead v n π P
    let phase := ∑ i, let k := (cnotPadUpdate (p i) (q i)).1; k.x ⬝ᵥ k.z
    W * Q₀ = PauliBinary.sign phase •
      ((wordPadMatrix (physicalBellWordPad v n p q) ⊗ₖ Q₁) * U) := by
  dsimp only
  apply Matrix.mulVec_injective
  funext φ ⟨w,a⟩
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply, cvqcPrivate10_wordPadMatrix_tensor_mulVec]
  let z := physicalBellWordPad v n p q
  let U := preparePhysicalBellRead v n π P
  let u := fun i => let r := (packBellWords v n).symm (w+z.1) i
    (r.1 ∘ π,r.2 ∘ π)
  let ψ := fun (x : Fin n → BellRecord v) (y : A) => (P *ᵥ φ) (x,y)
  have hp := congrFun (preparePhysicalBellRead_pad_transport v n π p q P (Q₀ *ᵥ φ)
    (fun x => Q₁ *ᵥ ψ x) (hRoute φ)) (w,a)
  refine hp.trans (congrArg (PauliBinary.sign (∑ i, let k := (cnotPadUpdate (p i) (q i)).1;
    k.x ⬝ᵥ k.z) * ·) ?_)
  unfold measuredBasisPad
  congr 1
  change measureRawPairs v n (fun x => Q₁ *ᵥ ψ x) u a =
    (Q₁ *ᵥ fun y => (U *ᵥ φ) (w+z.1,y)) a
  rw [measureRawPairs_mulVec_spectator]
  congr 1
  funext y
  exact (preparePhysicalBellRead_apply v n π P φ (w+z.1) y).symm

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZLoadedSuffixReplay


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open Distillation TrapCode
open scoped Matrix Kronecker Classical

universe u

private abbrev cvqcPrivate11_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate11_Key (m : ℕ) := cvqcPrivate11_Word m × cvqcPrivate11_Word m
private abbrev cvqcPrivate11_Density (A : Type*) := Matrix A A ℂ

/-- The still unused measured masks, in exact chronological order. -/
def FutureUseMasks (m : ℕ → ℕ) (start : ℕ) : ℕ → Type
  | 0 => Unit
  | h+1 => cvqcPrivate11_Key (m start) × FutureUseMasks m (start+1) h

instance futureUseMasksFintype (m : ℕ → ℕ) (start h : ℕ) : Fintype (FutureUseMasks m start h) := by
  induction h generalizing start with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ h ih =>
    letI : Fintype (FutureUseMasks m (start+1) h) := ih (start+1)
    exact inferInstanceAs (Fintype (cvqcPrivate11_Key (m start) × FutureUseMasks m (start+1) h))

/-- A fixed original key table is the same table as the chronological
head-and-tail representation used in the replay induction. -/
def futureUseMasksEquiv (m : ℕ → ℕ) (k : ℕ) :
    (h : ℕ) → (∀ i : Fin h, cvqcPrivate11_Key (m (k + i))) ≃ FutureUseMasks m k h
  | 0 => {
      toFun := fun _ => ()
      invFun := fun _ i => i.elim0
      left_inv := fun _ => funext fun i => i.elim0
      right_inv := by intro p; cases p; rfl }
  | h+1 =>
    let split := (Fin.consEquiv (fun i : Fin (h+1) => cvqcPrivate11_Key (m (k + i)))).symm
    let align := Equiv.piCongrRight (fun i : Fin h =>
      Equiv.cast (congrArg (fun j => cvqcPrivate11_Key (m j))
        (show k + (i.succ : ℕ) = (k+1) + (i : ℕ) by simp only [Fin.val_succ]; omega)))
    split.trans ((Equiv.refl (cvqcPrivate11_Key (m k))).prodCongr (align.trans (futureUseMasksEquiv m (k+1) h)))

/-- The paper's 140 original measured groups in the exact tape type of the
suffix induction. Both final live keys and lower discarded keys stay explicit. -/
noncomputable def originalUseSuffixPadEquiv {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) :
    (Fin 14 → OriginalUsePads v) ≃
      (Fin 14 → Fin 3 → Report v × Report v) ×
      FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14 * 10) ×
      (Fin 14 → UseDiscardedPads (Report v × Report v)) := by
  let m := nativeUseLayerGroupWidth v
  let aligned := Equiv.piCongrRight (fun i : Fin (14 * 10) =>
    Equiv.cast (congrArg (fun j => cvqcPrivate11_Key (m j)) (Nat.zero_add i).symm))
  exact (originalUseGroupedPadEquiv split tr π (fun i => (b i).1)
    (fun i => (b i).2.1) (fun i => (b i).2.2)).trans
    ((Equiv.refl _).prodCongr ((aligned.trans (futureUseMasksEquiv m 0 (14*10))).prodCongr (Equiv.refl _)))

private noncomputable def cvqcPrivate11_conjugation {A B : Type*} [Fintype A] (K : Matrix B A ℂ) :
    cvqcPrivate11_Density A →ₗ[ℂ] cvqcPrivate11_Density B where
  toFun ρ := K * ρ * Kᴴ
  map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Physical fixed-raw path using all its original measured pads. The
actual basis report determines the physical matrix row, and a strict failed
decoded read removes the entire trajectory. -/
noncomputable def physicalLoadedSuffix (m : ℕ → ℕ) (V : ℕ → Type u) [∀ k, Fintype (V k)]
    (W : ∀ k, Matrix (cvqcPrivate11_Word (m k) × V (k+1)) (V k) ℂ)
    (M : ∀ k, Matrix (cvqcPrivate11_Word (m k) × V (k+1)) (cvqcPrivate11_Word (m k) × V (k+1)) ℂ)
    (raw : ∀ k, cvqcPrivate11_Word (m k)) (accept : ∀ k, cvqcPrivate11_Word (m k) → Finset (cvqcPrivate11_Word (m k))) :
    (k h : ℕ) → FutureUseMasks m k h → cvqcPrivate11_Density (V k) →ₗ[ℂ] cvqcPrivate11_Density (V (physicalReadPathEnd k h))
  | _, 0, _ => LinearMap.id
  | k, h+1, p =>
    if raw k + p.1.1 ∈ accept k (raw k) then
      (physicalLoadedSuffix m V W M raw accept (k+1) h p.2).comp
        (cvqcPrivate11_conjugation ((M k * W k).submatrix (fun b => (raw k,b)) id))
    else 0

/-- Exact successive ciphertext residual and the local unpadded branches
created by each accepted measurement. The final live pad is fixed throughout. -/
noncomputable def twirledLoadedSuffix (m : ℕ → ℕ) (V : ℕ → Type u)
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (W U : ∀ k, Matrix (cvqcPrivate11_Word (m k) × V (k+1)) (V k) ℂ)
    (M : ∀ k, Matrix (cvqcPrivate11_Word (m k) × V (k+1)) (cvqcPrivate11_Word (m k) × V (k+1)) ℂ)
    (raw : ∀ k, cvqcPrivate11_Word (m k)) (accept : ∀ k, cvqcPrivate11_Word (m k) → Finset (cvqcPrivate11_Word (m k)))
    (rootPad : ∀ k, Matrix (V k) (V k) ℂ) :
    (k h : ℕ) → Matrix (V k) (V k) ℂ → (V k → ℂ) → cvqcPrivate11_Density (V (physicalReadPathEnd k h))
  | k, 0, G, ψ => amplitudeDensity (G *ᵥ (rootPad k *ᵥ ψ))
  | k, h+1, G, ψ =>
    ∑ q : cvqcPrivate11_Key (m k), ∑ y ∈ accept k (raw k),
      let J := M k * (W k * G * (W k)ᴴ)
      let R := retainedPauliResidual (keepMeasuredWord J) q (raw k)
      let φ := measuredWordSlice (A := V (k+1)) (y + q.1) *ᵥ (U k *ᵥ ψ)
      twirledLoadedSuffix m V W U M raw accept rootPad (k+1) h R φ

private theorem cvqcPrivate11_density_mulVec {A B : Type*} [Fintype A] (P : Matrix B A ℂ) (ψ : A → ℂ) :
    amplitudeDensity (P *ᵥ ψ) = P * amplitudeDensity ψ * Pᴴ := by
  unfold amplitudeDensity
  rw [Matrix.vecMulVec_eq Unit, Matrix.vecMulVec_eq Unit, ← Matrix.conjTranspose_replicateCol,
    ← Matrix.conjTranspose_replicateCol, Matrix.replicateCol_mulVec, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem cvqcPrivate11_mulvec_selected {m : ℕ} {A B : Type u} [Fintype A] [Fintype B]
    (W : Matrix (cvqcPrivate11_Word m × B) A ℂ) (M : Matrix (cvqcPrivate11_Word m × B) (cvqcPrivate11_Word m × B) ℂ)
    (raw : cvqcPrivate11_Word m) (ψ : A → ℂ) :
    ((M * W).submatrix (fun b => (raw,b)) id *ᵥ ψ) =
      (fun b => (M *ᵥ (W *ᵥ ψ)) (raw,b)) := by
  rw [Matrix.mulVec_mulVec]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Exact planned fixed-raw replay under authenticated pad transport at each
cut. The only retained quantum operator outside the pads is the iterated
ciphertext Fourier coefficient. The theorem jointly treats the original
independent measured masks while holding the final live key fixed. -/
theorem physicalLoadedSuffix_eq_twirled {V : ℕ → Type u}
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (m : ℕ → ℕ) (last : ℕ)
    (W U : ∀ k, Matrix (cvqcPrivate11_Word (m k) × V (k+1)) (V k) ℂ) (hW : ∀ k, k < last → (W k)ᴴ * W k = 1)
    (M : ∀ k, Matrix (cvqcPrivate11_Word (m k) × V (k+1)) (cvqcPrivate11_Word (m k) × V (k+1)) ℂ)
    (raw : ∀ k, cvqcPrivate11_Word (m k)) (accept : ∀ k, cvqcPrivate11_Word (m k) → Finset (cvqcPrivate11_Word (m k)))
    (P : ∀ k h, FutureUseMasks m k h → Matrix (V k) (V k) ℂ)
    (phase : ∀ k h, cvqcPrivate11_Key (m k) → FutureUseMasks m (k+1) h → ZMod 2)
    (hPrep : ∀ k h, physicalReadPathEnd k (h+1) = last → ∀ (p : cvqcPrivate11_Key (m k)) (tail : FutureUseMasks m (k+1) h) (ψ : V k → ℂ),
      W k *ᵥ (P k (h+1) (p,tail) *ᵥ ψ) = PauliBinary.sign (phase k h p tail) •
        measuredBasisPad p (((1 : Matrix (cvqcPrivate11_Word (m k)) (cvqcPrivate11_Word (m k)) ℂ) ⊗ₖ P (k+1) h tail) *ᵥ (U k *ᵥ ψ)))
    (k h : ℕ) (hEnd : physicalReadPathEnd k h = last) (G : Matrix (V k) (V k) ℂ) (ψ : V k → ℂ) :
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ •
      (∑ p : FutureUseMasks m k h, physicalLoadedSuffix m V W M raw accept k h p
        (amplitudeDensity (G *ᵥ (P k h p *ᵥ ψ)))) =
      twirledLoadedSuffix m V W U M raw accept (fun j => P j 0 ()) k h G ψ := by
  induction h generalizing k with
  | zero =>
    change (Fintype.card Unit : ℂ)⁻¹ •
      (∑ p : Unit, amplitudeDensity (G *ᵥ (P k 0 p *ᵥ ψ))) =
      amplitudeDensity (G *ᵥ (P k 0 () *ᵥ ψ))
    simp
  | succ h ih =>
    have hk : k < last := by
      rw [← hEnd, physicalReadPathEnd_eq_add]
      omega
    let Tail := FutureUseMasks m (k+1) h
    let tailMap (p : Tail) := physicalLoadedSuffix m V W M raw accept (k+1) h p
    let E (q : cvqcPrivate11_Key (m k)) (p : Tail) : cvqcPrivate11_Density (V (k+1)) :=
      if raw k + q.1 ∈ accept k (raw k) then
        amplitudeDensity (fun b => (M k *ᵥ (W k *ᵥ (G *ᵥ (P k (h+1) (q,p) *ᵥ ψ)))) (raw k,b))
      else 0
    have hStep (q : cvqcPrivate11_Key (m k)) (p : Tail) :
        (physicalLoadedSuffix m V W M raw accept k (h+1) (q,p))
          (amplitudeDensity (G *ᵥ (P k (h+1) (q,p) *ᵥ ψ))) = tailMap p (E q p) := by
      let K := (M k * W k).submatrix (fun b => (raw k,b)) id
      by_cases ok : raw k + q.1 ∈ accept k (raw k)
      · have hh : physicalLoadedSuffix m V W M raw accept k (h+1) (q,p) =
            (tailMap p).comp (cvqcPrivate11_conjugation K) := by
          rw [physicalLoadedSuffix]
          exact if_pos ok
        rw [hh]
        change tailMap p (K * amplitudeDensity (G *ᵥ (P k (h+1) (q,p) *ᵥ ψ)) * Kᴴ) = tailMap p (E q p)
        have hK := cvqcPrivate11_mulvec_selected (W k) (M k) (raw k) (G *ᵥ (P k (h+1) (q,p) *ᵥ ψ))
        rw [← cvqcPrivate11_density_mulVec, show K *ᵥ (G *ᵥ (P k (h+1) (q,p) *ᵥ ψ)) = _ from hK]
        simp only [E, if_pos ok]
      · have hh : physicalLoadedSuffix m V W M raw accept k (h+1) (q,p) = 0 := by
          rw [physicalLoadedSuffix]
          exact if_neg ok
        rw [hh]
        simp only [E, if_neg ok, LinearMap.zero_apply, map_zero]
    let Gnext (q : cvqcPrivate11_Key (m k)) := retainedPauliResidual
      (keepMeasuredWord (M k * (W k * G * (W k)ᴴ))) q (raw k)
    let nextState (q : cvqcPrivate11_Key (m k)) (y : cvqcPrivate11_Word (m k)) :=
      measuredWordSlice (A := V (k+1)) (y + q.1) *ᵥ (U k *ᵥ ψ)
    have hCut (p : Tail) :
        (Fintype.card (cvqcPrivate11_Key (m k)) : ℂ)⁻¹ • (∑ q : cvqcPrivate11_Key (m k), E q p) =
        ∑ q : cvqcPrivate11_Key (m k), ∑ y ∈ accept k (raw k),
          amplitudeDensity (Gnext q *ᵥ (P (k+1) h p *ᵥ nextState q y)) := by
      rw [show _ = _ from loadedRawRead_sharedResidual_survivingPad (W k) (hW k hk) G (M k)
        (accept k) (raw k) (fun q => P k (h+1) (q,p) *ᵥ ψ) (U k *ᵥ ψ)
        (P (k+1) h p) (fun q => phase k h q p)
        (fun q => hPrep k h hEnd q p ψ)]
      simp only [Gnext, nextState, cvqcPrivate11_density_mulVec, Matrix.mul_sum, Matrix.sum_mul]
    change (Fintype.card (cvqcPrivate11_Key (m k) × Tail) : ℂ)⁻¹ •
      (∑ u : cvqcPrivate11_Key (m k) × Tail,
        physicalLoadedSuffix m V W M raw accept k (h+1) (u.1,u.2)
          (amplitudeDensity (G *ᵥ (P k (h+1) (u.1,u.2) *ᵥ ψ)))) = _
    rw [Fintype.card_prod, Nat.cast_mul, mul_inv_rev, Fintype.sum_prod_type]
    simp only [hStep]
    change ((Fintype.card Tail : ℂ)⁻¹ * (Fintype.card (cvqcPrivate11_Key (m k)) : ℂ)⁻¹) •
      (∑ q : cvqcPrivate11_Key (m k), ∑ p : Tail, tailMap p (E q p)) =
      (_ : cvqcPrivate11_Density (V (physicalReadPathEnd (k+1) h)))
    have swap : (∑ q : cvqcPrivate11_Key (m k), ∑ p : Tail, tailMap p (E q p)) =
        ∑ p : Tail, ∑ q : cvqcPrivate11_Key (m k), tailMap p (E q p) := Finset.sum_comm
    rw [swap, ← smul_smul]
    have hSum :
        (Fintype.card (cvqcPrivate11_Key (m k)) : ℂ)⁻¹ •
            (∑ p : Tail, ∑ q : cvqcPrivate11_Key (m k), tailMap p (E q p)) =
          ∑ p : Tail, tailMap p
            ((Fintype.card (cvqcPrivate11_Key (m k)) : ℂ)⁻¹ • ∑ q : cvqcPrivate11_Key (m k), E q p) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [map_smul, map_sum]
    rw [hSum]
    simp only [hCut, map_sum]
    have hComm :
        (∑ p : Tail, ∑ q : cvqcPrivate11_Key (m k), ∑ y ∈ accept k (raw k),
          tailMap p (amplitudeDensity (Gnext q *ᵥ (P (k+1) h p *ᵥ nextState q y)))) =
        ∑ q : cvqcPrivate11_Key (m k), ∑ y ∈ accept k (raw k), ∑ p : Tail,
          tailMap p (amplitudeDensity (Gnext q *ᵥ (P (k+1) h p *ᵥ nextState q y))) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [hComm]
    simp only [twirledLoadedSuffix]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro y _
    exact ih (k+1) hEnd (Gnext q) (nextState q y)

/-- The inner accepted labels of one fixed raw view. Keeping the decoded
condition as a finite subtype records zero mass for unavailable branches. -/
def FutureUseOutcomes (m : ℕ → ℕ) (raw : ∀ k, cvqcPrivate11_Word (m k))
    (accept : ∀ k, cvqcPrivate11_Word (m k) → Finset (cvqcPrivate11_Word (m k))) (k : ℕ) : ℕ → Type
  | 0 => Unit
  | h+1 => ↥(accept k (raw k)) × FutureUseOutcomes m raw accept (k+1) h

noncomputable instance futureUseOutcomesFintype (m : ℕ → ℕ) (raw : ∀ k, cvqcPrivate11_Word (m k))
    (accept : ∀ k, cvqcPrivate11_Word (m k) → Finset (cvqcPrivate11_Word (m k))) (k h : ℕ) :
    Fintype (FutureUseOutcomes m raw accept k h) := by
  induction h generalizing k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ h ih =>
    letI : Fintype (FutureUseOutcomes m raw accept (k+1) h) := ih (k+1)
    exact inferInstanceAs (Fintype (↥(accept k (raw k)) × FutureUseOutcomes m raw accept (k+1) h))

/-- The terminal residual sees only the raw reports and Pauli labels. It has
no argument for the initial plaintext state or any accepted inner label. -/
noncomputable def loadedSuffixOuter (m : ℕ → ℕ) (V : ℕ → Type u) [∀ k, Fintype (V k)]
    (W : ∀ k, Matrix (cvqcPrivate11_Word (m k) × V (k+1)) (V k) ℂ)
    (M : ∀ k, Matrix (cvqcPrivate11_Word (m k) × V (k+1)) (cvqcPrivate11_Word (m k) × V (k+1)) ℂ)
    (raw : ∀ k, cvqcPrivate11_Word (m k)) :
    (k h : ℕ) → FutureUseMasks m k h → Matrix (V k) (V k) ℂ →
      Matrix (V (physicalReadPathEnd k h)) (V (physicalReadPathEnd k h)) ℂ
  | _, 0, _, G => G
  | k, h+1, q, G =>
      let J := M k * (W k * G * (W k)ᴴ)
      let R := retainedPauliResidual (keepMeasuredWord J) q.1 (raw k)
      loadedSuffixOuter m V W M raw (k+1) h q.2 R

/-- The corresponding ideal under-pad state can depend on both kinds of
labels. It has no access to the ciphertext-level adversarial operator. -/
noncomputable def loadedSuffixPlain (m : ℕ → ℕ) (V : ℕ → Type u)
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (U : ∀ k, Matrix (cvqcPrivate11_Word (m k) × V (k+1)) (V k) ℂ)
    (raw : ∀ k, cvqcPrivate11_Word (m k)) (accept : ∀ k, cvqcPrivate11_Word (m k) → Finset (cvqcPrivate11_Word (m k))) :
    (k h : ℕ) → FutureUseMasks m k h → FutureUseOutcomes m raw accept k h →
      (V k → ℂ) → (V (physicalReadPathEnd k h) → ℂ)
  | _, 0, _, _, ψ => ψ
  | k, h+1, q, y, ψ =>
      let φ := measuredWordSlice (A := V (k+1)) ((y.1 : cvqcPrivate11_Word (m k)) + q.1.1) *ᵥ (U k *ᵥ ψ)
      loadedSuffixPlain m V U raw accept (k+1) h q.2 y.2 φ

set_option backward.isDefEq.respectTransparency false in
/-- Separate complete outer histories from all compatible inner outcomes.
Every inner branch of a fixed complete history has the exact same terminal
ciphertext operator, with the final pad between it and the plaintext. -/
theorem twirledLoadedSuffix_complete_histories {V : ℕ → Type u}
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (m : ℕ → ℕ)
    (W U : ∀ k, Matrix (cvqcPrivate11_Word (m k) × V (k+1)) (V k) ℂ)
    (M : ∀ k, Matrix (cvqcPrivate11_Word (m k) × V (k+1)) (cvqcPrivate11_Word (m k) × V (k+1)) ℂ)
    (raw : ∀ k, cvqcPrivate11_Word (m k)) (accept : ∀ k, cvqcPrivate11_Word (m k) → Finset (cvqcPrivate11_Word (m k)))
    (P : ∀ k, Matrix (V k) (V k) ℂ)
    (k h : ℕ) (G : Matrix (V k) (V k) ℂ) (ψ : V k → ℂ) :
    twirledLoadedSuffix m V W U M raw accept P k h G ψ =
      ∑ q : FutureUseMasks m k h, ∑ y : FutureUseOutcomes m raw accept k h,
        amplitudeDensity (loadedSuffixOuter m V W M raw k h q G *ᵥ
          (P (physicalReadPathEnd k h) *ᵥ loadedSuffixPlain m V U raw accept k h q y ψ)) := by
  induction h generalizing k with
  | zero =>
    change amplitudeDensity (G *ᵥ (P k *ᵥ ψ)) =
      ∑ _ : Unit, ∑ _ : Unit, amplitudeDensity (G *ᵥ (P k *ᵥ ψ))
    simp
  | succ h ih =>
    let Q := FutureUseMasks m (k+1) h
    let Y := FutureUseOutcomes m raw accept (k+1) h
    let D := cvqcPrivate11_Density (V (physicalReadPathEnd (k+1) h))
    let F (q : cvqcPrivate11_Key (m k)) (y : cvqcPrivate11_Word (m k)) (p : Q) (t : Y) : D :=
      let J := M k * (W k * G * (W k)ᴴ)
      let R := retainedPauliResidual (keepMeasuredWord J) q (raw k)
      let φ := measuredWordSlice (A := V (k+1)) (y + q.1) *ᵥ (U k *ᵥ ψ)
      amplitudeDensity (loadedSuffixOuter m V W M raw (k+1) h p R *ᵥ
        (P (physicalReadPathEnd (k+1) h) *ᵥ loadedSuffixPlain m V U raw accept (k+1) h p t φ))
    simp only [twirledLoadedSuffix, ih]
    change (∑ q : cvqcPrivate11_Key (m k), ∑ y ∈ accept k (raw k), ∑ p : Q, ∑ t : Y, F q y p t) =
      ∑ p : cvqcPrivate11_Key (m k) × Q, ∑ t : ↥(accept k (raw k)) × Y,
        F p.1 t.1 p.2 t.2
    rw [Fintype.sum_prod_type (fun p : cvqcPrivate11_Key (m k) × Q => ∑ t : ↥(accept k (raw k)) × Y,
      F p.1 t.1 p.2 t.2)]
    apply Finset.sum_congr rfl
    intro q _
    rw [← Finset.sum_coe_sort (accept k (raw k)) (fun y => ∑ p : Q, ∑ t : Y, F q y p t)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    exact (Fintype.sum_prod_type (fun t : ↥(accept k (raw k)) × Y => F q t.1 p t.2)).symm

private abbrev cvqcPrivate11_LiveUsePads (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev cvqcPrivate11_DiscardUsePads (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- Apply the full suffix induction directly to the original jointly sampled
pad table of the fourteen injections. The routed preparation hypothesis
uses this table and no independently initialized ciphertext at later cuts. -/
theorem originalUseSuffixPads_eq_twirled {v : ℕ} {V : ℕ → Type u}
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (W U : ∀ k, Matrix (cvqcPrivate11_Word (nativeUseLayerGroupWidth v k) × V (k+1)) (V k) ℂ)
    (hW : ∀ k, k < 14*10 → (W k)ᴴ * W k = 1)
    (M : ∀ k, Matrix (cvqcPrivate11_Word (nativeUseLayerGroupWidth v k) × V (k+1))
      (cvqcPrivate11_Word (nativeUseLayerGroupWidth v k) × V (k+1)) ℂ)
    (raw : ∀ k, cvqcPrivate11_Word (nativeUseLayerGroupWidth v k))
    (accept : ∀ k, cvqcPrivate11_Word (nativeUseLayerGroupWidth v k) → Finset (cvqcPrivate11_Word (nativeUseLayerGroupWidth v k)))
    (P : cvqcPrivate11_LiveUsePads v → cvqcPrivate11_DiscardUsePads v → ∀ k h,
      FutureUseMasks (nativeUseLayerGroupWidth v) k h → Matrix (V k) (V k) ℂ)
    (phase : cvqcPrivate11_LiveUsePads v → cvqcPrivate11_DiscardUsePads v → ∀ k h,
      cvqcPrivate11_Key (nativeUseLayerGroupWidth v k) → FutureUseMasks (nativeUseLayerGroupWidth v) (k+1) h → ZMod 2)
    (hPrep : ∀ l d k h, physicalReadPathEnd k (h+1) = 14*10 → ∀ (p : cvqcPrivate11_Key (nativeUseLayerGroupWidth v k))
      (tail : FutureUseMasks (nativeUseLayerGroupWidth v) (k+1) h) (ψ : V k → ℂ),
      W k *ᵥ (P l d k (h+1) (p,tail) *ᵥ ψ) = PauliBinary.sign (phase l d k h p tail) •
        measuredBasisPad p (((1 : Matrix (cvqcPrivate11_Word (nativeUseLayerGroupWidth v k))
          (cvqcPrivate11_Word (nativeUseLayerGroupWidth v k)) ℂ) ⊗ₖ P l d (k+1) h tail) *ᵥ (U k *ᵥ ψ)))
    (G : Matrix (V 0) (V 0) ℂ) (ψ : V 0 → ℂ) :
    (Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ •
      (∑ o : Fin 14 → OriginalUsePads v, let p := originalUseSuffixPadEquiv split tr π b o
        physicalLoadedSuffix (nativeUseLayerGroupWidth v) V W M raw accept 0 (14*10) p.2.1
          (amplitudeDensity (G *ᵥ (P p.1 p.2.2 0 (14*10) p.2.1 *ᵥ ψ)))) =
    ((Fintype.card (cvqcPrivate11_LiveUsePads v) : ℂ)⁻¹ * (Fintype.card (cvqcPrivate11_DiscardUsePads v) : ℂ)⁻¹) •
      (∑ l : cvqcPrivate11_LiveUsePads v, ∑ d : cvqcPrivate11_DiscardUsePads v,
        twirledLoadedSuffix (nativeUseLayerGroupWidth v) V W U M raw accept (fun j => P l d j 0 ())
          0 (14*10) G ψ) := by
  let E := originalUseSuffixPadEquiv split tr π b
  let T := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
  let a := (Fintype.card (cvqcPrivate11_LiveUsePads v) : ℂ)⁻¹ * (Fintype.card (cvqcPrivate11_DiscardUsePads v) : ℂ)⁻¹
  let z := (Fintype.card T : ℂ)⁻¹
  let F (l : cvqcPrivate11_LiveUsePads v) (d : cvqcPrivate11_DiscardUsePads v) (p : T) :=
    physicalLoadedSuffix (nativeUseLayerGroupWidth v) V W M raw accept 0 (14*10) p
      (amplitudeDensity (G *ᵥ (P l d 0 (14*10) p *ᵥ ψ)))
  have hCard : (Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ = a * z := by
    rw [Fintype.card_congr E]
    simp only [a, z, Fintype.card_prod, Nat.cast_mul, mul_inv_rev]
    ring
  change _ • (∑ o, F (E o).1 (E o).2.2 (E o).2.1) = _
  rw [Equiv.sum_comp E (fun p => F p.1 p.2.2 p.2.1), hCard]
  rw [Fintype.sum_prod_type (fun p : cvqcPrivate11_LiveUsePads v × T × cvqcPrivate11_DiscardUsePads v => F p.1 p.2.2 p.2.1)]
  have swap (l : cvqcPrivate11_LiveUsePads v) : (∑ p : T × cvqcPrivate11_DiscardUsePads v, F l p.2 p.1) =
      ∑ d : cvqcPrivate11_DiscardUsePads v, ∑ p : T, F l d p := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  simp only [swap]
  rw [← smul_smul]
  apply congrArg (a • ·)
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d _
  have hEnd : physicalReadPathEnd 0 (14*10) = 14*10 := by
    rw [physicalReadPathEnd_eq_add, Nat.zero_add]
  exact physicalLoadedSuffix_eq_twirled (nativeUseLayerGroupWidth v) (14*10) W U hW M raw accept
    (P l d) (phase l d) (hPrep l d) 0 (14*10) hEnd G ψ

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeBoundaryKeys


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode GardenHose

/-- The verifier stage at each physical cut boundary, accounting for the
three unmeasured Pauli updates with the preceding read. -/
def nativeUseBoundaryKeyStage (s : Fin 11) : ℕ := ![0,3,4,5,6,8,8,10,10,12,13] s

/-- Actual key table carried between consecutive native read groups. -/
def nativeUseBoundaryKeys {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : NativeUseKeys v)
    (s : Fin 11) : NativeUseKeys v :=
  (((useKeyStages split tr π b.1 b.2.1 b.2.2).take (nativeUseBoundaryKeyStage s)).foldl
    Equiv.trans (Equiv.refl _)) p

/-- The preparation before a raw report applies precisely the three native
classical CNOT key updates on the ordered addressed pairs where relevant. -/
def nativeUsePreludeKeys {v : ℕ} (s : Fin 10) (p : NativeUseKeys v) : NativeUseKeys v :=
  if s = 0 then useCNOTKeys 1 4 (by decide) (useCNOTKeys 0 3 (by decide) p)
  else if s = 1 then useCNOTKeys 5 2 (by decide) p else p

theorem nativeUsePreGroupKeys_eq_prelude {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : NativeUseKeys v) (s : Fin 10) :
    nativeUsePreGroupKeys split tr π b p (nativeUseLayerGroup s) =
      nativeUsePreludeKeys s (nativeUseBoundaryKeys split tr π b p s.castSucc) := by
  fin_cases s <;> rfl

/-- After a raw report, the key table swaps the transported endpoints and
absorbs the decoded frames, including each following prescribed Pauli. -/
def nativeUseAfterReportKeys {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (g : NativeUseGroup) (p : NativeUseKeys v) : NativeUseKeys v :=
  match g with
  | .hadamard h =>
    let y := useHKeys π (![5,1,1,2] h) h (b.1 h) p
    if h = 2 then usePauliKeys π 2 false (useDecodedBit b.2.2 0) y else y
  | .controlled c =>
    let y := useControlledCNOTKeys split tr π c (![0,0,1] c) (![1,2,2] c)
      (useDecodedBit b.2.2 c) (b.2.1 c) p
    if c = 1 then usePauliKeys π 1 (useDecodedBit b.2.2 1) false y
    else if c = 2 then usePauliKeys π 0 (useDecodedBit b.2.2 2) false y else y
  | .direct _ => p

theorem nativeUseBoundaryKeys_after_report {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : NativeUseKeys v) (s : Fin 10) :
    nativeUseBoundaryKeys split tr π b p s.succ =
      nativeUseAfterReportKeys split tr π b (nativeUseLayerGroup s)
        (nativeUsePreGroupKeys split tr π b p (nativeUseLayerGroup s)) := by
  fin_cases s <;> rfl

theorem nativeUseBoundaryKeys_zero {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : NativeUseKeys v) :
    nativeUseBoundaryKeys split tr π b p 0 = p := rfl

theorem nativeUseBoundaryKeys_last {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : NativeUseKeys v) :
    nativeUseBoundaryKeys split tr π b p 10 = useKeyTrajectory split tr π b.1 b.2.1 b.2.2 p := rfl

/-- The exact controlled-gadget clear frame changes a previously loaded
endpoint pad by the same affine rule as the verifier. -/
theorem absorb_nativeUseControlledFrame {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (c : Fin 3) (lower : Bool)
    (k : Fin 4 → Pad (Positions v)) (j : Fin 2) :
    let t := splitLayerLabels split (b.2.1 c)
    let f := gadgetOutputFrames cnotFrameUpdate (useDecodedBit b.2.2 c)
      (layerReports tr t.1) (layerReports tr t.2)
    trackKeys tr (updateOutputKeys tr π k f) lower j =
      absorbLogicalFrame π (trackKeys tr k lower j) (nativeUseControlledFrame split tr b c lower j).1
        (nativeUseControlledFrame split tr b c lower j).2 := rfl

/-- Before absorbing its clear frame, each surviving working packet keeps
the pad from its literal routed endpoint. An ordinary direct read only
shortens the working register. -/
def nativeUseWorkingRoutedSlot (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10)
    (i : Fin (nativeUseWorkingCount s.succ)) : UsePadSlot :=
  let wire := useWire (Fin.ofNat 6 i.val)
  let upper (g : Fin 3) (j : Fin 2) := useControlledEndpoint g (tr.symm (false,j))
  match s.val with
  | 0 => if i.val = 5 then useHadamardEndpoint 0 else wire
  | 2 => if i.val = 1 then useHadamardEndpoint 1 else wire
  | 3 => if i.val = 0 then upper 0 0 else if i.val = 1 then upper 0 1 else wire
  | 4 => if i.val = 1 then useHadamardEndpoint 2 else wire
  | 6 => if i.val = 0 then upper 1 0 else if i.val = 2 then upper 1 1 else wire
  | 8 => if i.val = 1 then upper 2 0 else if i.val = 2 then upper 2 1 else wire
  | 9 => if i.val = 2 then useHadamardEndpoint 3 else wire
  | _ => wire

/-- The two ends of each discarded controlled track retain their original
ordered virtual addresses for all following read groups. -/
def nativeUseLowerSlot (tr : Fin 4 ≃ Bool × Fin 2) {s : Fin 11}
    (i : Fin (nativeUseLowerCount s)) : UsePadSlot :=
  useControlledEndpoint (Fin.ofNat 3 (i.val / 2)) (tr.symm (true,Fin.ofNat 2 i.val))

private theorem cvqcPrivate12_controlledFrame_left {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (b : UseDecodedRecord) (c : Fin 3) (a d : Fin 6) (h : a ≠ d) (p : NativeUseKeys v) :
    useControlledCNOTKeys split tr π c a d (useDecodedBit b.2.2 c) (b.2.1 c) p (useWire a) =
      absorbLogicalFrame π (p (useControlledEndpoint c (tr.symm (false,0))))
        (nativeUseControlledFrame split tr b c false 0).1 (nativeUseControlledFrame split tr b c false 0).2 :=
  (congrArg Prod.fst (useControlledCNOTKeys_live split tr π c a d h (useDecodedBit b.2.2 c) (b.2.1 c) p)).trans
    (absorb_nativeUseControlledFrame split tr π b c false (fun k => p (useControlledEndpoint c k)) 0)

private theorem cvqcPrivate12_controlledFrame_right {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (b : UseDecodedRecord) (c : Fin 3) (a d : Fin 6) (h : a ≠ d) (p : NativeUseKeys v) :
    useControlledCNOTKeys split tr π c a d (useDecodedBit b.2.2 c) (b.2.1 c) p (useWire d) =
      absorbLogicalFrame π (p (useControlledEndpoint c (tr.symm (false,1))))
        (nativeUseControlledFrame split tr b c false 1).1 (nativeUseControlledFrame split tr b c false 1).2 :=
  (congrArg Prod.snd (useControlledCNOTKeys_live split tr π c a d h (useDecodedBit b.2.2 c) (b.2.1 c) p)).trans
    (absorb_nativeUseControlledFrame split tr π b c false (fun k => p (useControlledEndpoint c k)) 1)

private theorem cvqcPrivate12_noLogicalFrame {v : ℕ} (π : Equiv.Perm (Positions v)) (p : Pad (Positions v)) :
    absorbLogicalFrame π p false false = p := by
  have he : logicalPhysicalMask π false = 0 := by
    funext j
    simp [logicalPhysicalMask, dataMask, Function.comp_apply]
  cases p
  simp [absorbLogicalFrame, he]

private theorem cvqcPrivate12_usePauliKeys_apply_wire {v : ℕ} (π : Equiv.Perm (Positions v))
    (i j : Fin 6) (x z : Bool) (p : NativeUseKeys v) :
    usePauliKeys π i x z p (useWire j) =
      if j = i then absorbLogicalFrame π (p (useWire j)) x z else p (useWire j) := by
  by_cases h : j = i
  · subst j
    rw [if_pos rfl, usePauliKeys_at]
  · rw [if_neg h, usePauliKeys_away]
    exact fun he => h (Sum.inl.inj he)

theorem nativeUseLayerGroup_values (s : Fin 10) :
    nativeUseLayerGroup s =
      ![.hadamard 0,.direct 0,.hadamard 1,.controlled 0,.hadamard 2,
        .direct 1,.controlled 1,.direct 2,.controlled 2,.hadamard 3] s := by
  fin_cases s <;> rfl

set_option maxHeartbeats 1500000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Exact coordinate identity between the decoded working frame and the
original verifier at each surviving packet on each native cut. -/
theorem nativeUseWorkingFrame_at_key {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (p : NativeUseKeys v) (i : Fin (nativeUseWorkingCount s.succ)) :
    let f := nativeUseWorkingFrame split tr b s i
    nativeUseAfterReportKeys split tr π b (nativeUseLayerGroup s) p (useWire (Fin.ofNat 6 i.val)) =
      absorbLogicalFrame π (p (nativeUseWorkingRoutedSlot tr s i)) f.1 f.2 := by
  rw [nativeUseLayerGroup_values s]
  fin_cases s <;> fin_cases i <;>
    simp (config := {decide := true}) [nativeUseAfterReportKeys, nativeUseWorkingFrame,
      nativeUseWorkingRoutedSlot, cvqcPrivate12_noLogicalFrame, cvqcPrivate12_usePauliKeys_apply_wire]
  all_goals
    first
      | rfl
      | apply useHKeys_live
      | (apply cvqcPrivate12_controlledFrame_left; decide)
      | (apply cvqcPrivate12_controlledFrame_right; decide)
      | (rw [useHKeys_away] <;> decide)
      | (rw [useControlledCNOTKeys_away] <;> first | decide | simp [useWire])

private theorem cvqcPrivate12_lower_frame_from_key {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (b : UseDecodedRecord) (c : Fin 3) (a d : Fin 6) (p : NativeUseKeys v)
    (j : Fin 2) :
    useControlledCNOTKeys split tr π c a d (useDecodedBit b.2.2 c) (b.2.1 c) p
      (useControlledEndpoint c (tr.symm (true,j))) =
      absorbLogicalFrame π (p (useControlledEndpoint c (tr.symm (true,j))))
        (nativeUseControlledFrame split tr b c true j).1 (nativeUseControlledFrame split tr b c true j).2 :=
  (useControlledCNOTKeys_lower split tr π c a d (useDecodedBit b.2.2 c) (b.2.1 c) p j).trans
    (absorb_nativeUseControlledFrame split tr π b c true (fun k => p (useControlledEndpoint c k)) j)

private theorem cvqcPrivate12_usePauliKeys_at_lower {v : ℕ} (π : Equiv.Perm (Positions v))
    (a : Fin 6) (x z : Bool) (p : NativeUseKeys v) (c : Fin 3) (j : Fin 4) :
    usePauliKeys π a x z p (useControlledEndpoint c j) = p (useControlledEndpoint c j) :=
  usePauliKeys_away π a x z p _ (by simp [useWire,useControlledEndpoint])

private theorem cvqcPrivate12_useHKeys_at_lower {v : ℕ} (π : Equiv.Perm (Positions v))
    (a : Fin 6) (h : Fin 4) (b : BellLabel) (p : NativeUseKeys v) (c : Fin 3) (j : Fin 4) :
    useHKeys π a h b p (useControlledEndpoint c j) = p (useControlledEndpoint c j) :=
  useHKeys_away π a h b p _ (by simp [useWire,useControlledEndpoint]) (by simp [useHadamardEndpoint,useControlledEndpoint])

private theorem cvqcPrivate12_useControlledCNOTKeys_at_old_lower {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (c g : Fin 3) (h : g ≠ c) (a d : Fin 6) (b : Bool) (lab : Fin 8 → BellLabel)
    (p : NativeUseKeys v) (j : Fin 4) :
    useControlledCNOTKeys split tr π c a d b lab p (useControlledEndpoint g j) =
      p (useControlledEndpoint g j) :=
  useControlledCNOTKeys_away split tr π c a d b lab p _
    (by simp [useWire,useControlledEndpoint]) (by simp [useWire,useControlledEndpoint])
    (fun k => by simp [useControlledEndpoint, h])

set_option maxHeartbeats 1000000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Exact correspondence for both new lower output frames and every older
retired packet which the current controlled operation leaves alone. -/
theorem nativeUseLowerFrame_at_key {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (p : NativeUseKeys v) (i : Fin (nativeUseLowerCount s.succ)) :
    let f := nativeUseLowerFrame split tr b s i
    let slot := nativeUseLowerSlot tr i
    nativeUseAfterReportKeys split tr π b (nativeUseLayerGroup s) p slot =
      absorbLogicalFrame π (p slot) f.1 f.2 := by
  rw [nativeUseLayerGroup_values s]
  fin_cases s <;> fin_cases i <;>
    simp (config := {decide := true}) [nativeUseAfterReportKeys, nativeUseLowerFrame, nativeUseLowerSlot,
      cvqcPrivate12_noLogicalFrame, cvqcPrivate12_usePauliKeys_at_lower, cvqcPrivate12_useHKeys_at_lower, cvqcPrivate12_useControlledCNOTKeys_at_old_lower]
  all_goals exact cvqcPrivate12_lower_frame_from_key _ _ _ _ _ _ _ _ _

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLoadedPadMatrices


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.TrapCode

open PauliBinary
open scoped Matrix Kronecker Classical

/-- Fully physical Pauli pads on the two independently loaded endpoints of
a resource pair, including an arbitrary ordering of data and traps. -/
noncomputable def packetPairPadMatrix (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) : Matrix (Report v × Report v) (Report v × Report v) ℂ :=
  Matrix.of fun a b => if b = (rawZIndex π p a.1,rawZIndex π q a.2) then
    PauliBinary.sign (p.z ⬝ᵥ (a.1+p.x) + q.z ⬝ᵥ (a.2+q.x)) else 0

theorem packetPairPadMatrix_tensor_mulVec {Ref : Type*} [Fintype Ref]
    (v : ℕ) (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v))
    (F : Matrix Ref Ref ℂ) (ψ : (Report v × Report v) × Ref → ℂ) (a b : Report v) (r : Ref) :
    ((packetPairPadMatrix v π p q ⊗ₖ F) *ᵥ ψ) ((a,b),r) =
      encryptPair π p q (fun x y t => (F *ᵥ (fun s => ψ ((x,y),s))) t) a b r := by
  change (∑ t : (Report v × Report v) × Ref, (packetPairPadMatrix v π p q ⊗ₖ F) ((a,b),r) t * ψ t) = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, packetPairPadMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (rawZIndex π p a,rawZIndex π q b)]
  · simp only [if_true, mul_assoc, ← Finset.mul_sum]
    rfl
  · intro x _ h
    simp only [h, if_false, zero_mul, Finset.sum_const_zero]
  · simp

end QSampVerif.TrapCode

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary Distillation
open scoped Matrix Kronecker Classical

theorem registerPads_tensor_mulVec {Ref : Type*} [Fintype Ref] (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p : RegisterKeys v n)
    (F : Matrix Ref Ref ℂ) (φ : RegisterBasis v n × Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    ((packetBankPadMatrix π p ⊗ₖ F) *ᵥ φ) (a,r) =
      applyRegisterPads π p (fun x t => (F *ᵥ (fun y => φ (x,y))) t) a r := by
  change (∑ z : RegisterBasis v n × Ref, (packetBankPadMatrix π p ⊗ₖ F) (a,r) z * φ z) = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, packetBankPadMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (fun i => rawZIndex π (p i) (a i))]
  · simp only [if_true, mul_assoc, ← Finset.mul_sum]
    rfl
  · intro x _ h
    simp only [h, if_false, zero_mul, Finset.sum_const_zero]
  · simp

/-- Route the last authenticated packet into the direct X/Z matrix while
keeping the pads of every other packet and the complete spectator. -/
theorem nativeLastPacketPadMatrix_route {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (n+1))
    (T : Matrix Ref Ref ℂ) (φ : RegisterBasis v (n+1) × Ref → ℂ) (raw : Report v)
    (r : RegisterBasis v n × Ref) :
    let P := lastPacketPreparation v n Ref
    let Q₀ := packetBankPadMatrix π keys ⊗ₖ T
    let Q₁ := packetBankPadMatrix π (keys ∘ Fin.castSucc) ⊗ₖ T
    (P *ᵥ (Q₀ *ᵥ φ)) (raw,r) = encrypt π (keys (Fin.last n))
      (fun x => Q₁ *ᵥ (fun a => (P *ᵥ φ) (x,a))) raw r := by
  dsimp only
  let ψ : RegisterBasis v (n+1) → Ref → ℂ := fun a r => (T *ᵥ (fun t => φ (a,t))) r
  have h0 : (packetBankPadMatrix π keys ⊗ₖ T) *ᵥ φ = fun z => applyRegisterPads π keys ψ z.1 z.2 := by
    funext ⟨a,r⟩
    rw [registerPads_tensor_mulVec]
  have h1 (w : Report v) (a : RegisterBasis v n × Ref) :
      ((packetBankPadMatrix π (keys ∘ Fin.castSucc) ⊗ₖ T) *ᵥ (fun z =>
        (lastPacketPreparation v n Ref *ᵥ φ) (w,z))) a =
      applyRegisterPads π (keys ∘ Fin.castSucc) (fun x r => ψ (Fin.snoc x w) r) a.1 a.2 := by
    obtain ⟨a,r⟩ := a
    have hd (z : RegisterBasis v n × Ref) : (lastPacketPreparation v n Ref *ᵥ φ) (w,z) =
        φ (Fin.snoc z.1 w,z.2) := lastPacketPreparation_apply v n (fun x r => φ (x,r)) w z
    simp_rw [hd]
    rw [registerPads_tensor_mulVec]
  rw [h0]
  simp only [encrypt, h1]
  exact lastPacketPreparation_pad_routing v n π keys ψ raw r

/-- Route the input packet and the fresh left endpoint to the physical
Hadamard Bell read. The fresh right endpoint supplies the new working pad. -/
theorem nativeHadamardPadMatrix_route {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n)
    (left right : Pad (Positions v)) (keys : RegisterKeys v n) (T : Matrix Ref Ref ℂ)
    (φ : LoadedHadamardBasis v n Ref → ℂ) (raw : Fin 1 → BellRecord v)
    (r : RegisterBasis v n × Ref) :
    let P := loadedHadamardPreparation v n i Ref
    let Q₀ := packetPairPadMatrix v π left right ⊗ₖ (packetBankPadMatrix π keys ⊗ₖ T)
    let Q₁ := packetBankPadMatrix π (Function.update keys i right) ⊗ₖ T
    (P *ᵥ (Q₀ *ᵥ φ)) (raw,r) =
      encryptBellPackets v 1 π (fun _ => keys i) (fun _ => left)
        (fun x => Q₁ *ᵥ (fun a => (P *ᵥ φ) (x,a))) raw r := by
  dsimp only
  let ψ : LoadedHadamardBasis v n Ref → ℂ := fun z => (T *ᵥ (fun t => φ (z.1,z.2.1,t))) z.2.2
  let Q := packetBankPadMatrix π keys ⊗ₖ T
  have h0 : (packetPairPadMatrix v π left right ⊗ₖ Q) *ᵥ φ =
      fun z => encryptPair π left right (fun u d (a : RegisterBasis v n × Ref) =>
        applyRegisterPads π keys (fun y r => ψ ((u,d),y,r)) a.1 a.2) z.1.1 z.1.2 z.2 := by
    funext z
    rw [packetPairPadMatrix_tensor_mulVec]
    congr 1
    funext a b ⟨t,r⟩
    dsimp only [Q]
    rw [registerPads_tensor_mulVec]
  have h1 (w : Fin 1 → BellRecord v) (a : RegisterBasis v n × Ref) :
      ((packetBankPadMatrix π (Function.update keys i right) ⊗ₖ T) *ᵥ (fun z =>
        (loadedHadamardPreparation v n i Ref *ᵥ φ) (w,z))) a =
      applyRegisterPads π (Function.update keys i right)
        (fun y r => ψ (((w 0).2,y i),Function.update y i (w 0).1,r)) a.1 a.2 := by
    obtain ⟨a,r⟩ := a
    simp_rw [loadedHadamardPreparation_apply]
    rw [registerPads_tensor_mulVec]
  change (loadedHadamardPreparation v n i Ref *ᵥ
      ((packetPairPadMatrix v π left right ⊗ₖ Q) *ᵥ φ)) (raw,r) = _
  rw [h0]
  have h := loadedHadamardPreparation_pad_routing v n π i left right keys ψ raw r
  refine h.trans ?_
  congr 1
  funext w a
  exact (h1 w a).symm

/-- For a direct read the exact physical preparation transports the
original pad table to the measured word and the surviving prefix. -/
theorem nativeLoadedDirect_clearPadMatrix_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (basis : MeasurementBasis)
    (keys : RegisterKeys v (n+1)) (T : Matrix Ref Ref ℂ) :
    let P := lastPacketPreparation v n Ref
    let p := keys (Fin.last n)
    let Q₀ := packetBankPadMatrix π keys ⊗ₖ T
    let Q₁ := packetBankPadMatrix π (keys ∘ Fin.castSucc) ⊗ₖ T
    preparePhysicalDirectRead v basis (Equiv.refl _) P * Q₀ =
      PauliBinary.sign (if basis = .x then p.x ⬝ᵥ p.z else 0) •
        ((wordPadMatrix (directWordPad v basis p) ⊗ₖ Q₁) * preparePhysicalDirectRead v basis π P) := by
  dsimp only
  apply nativeDirect_clearPadMatrix_transport
  exact nativeLastPacketPadMatrix_route v n π keys T

/-- For a Hadamard read the exact physical preparation transports the
input and left endpoint pads and preserves the fresh right output pad. -/
theorem nativeLoadedHadamard_clearPadMatrix_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n)
    (left right : Pad (Positions v)) (keys : RegisterKeys v n) (T : Matrix Ref Ref ℂ) :
    let P := loadedHadamardPreparation v n i Ref
    let p : Fin 1 → Pad (Positions v) := fun _ => keys i
    let q : Fin 1 → Pad (Positions v) := fun _ => left
    let Q₀ := packetPairPadMatrix v π left right ⊗ₖ (packetBankPadMatrix π keys ⊗ₖ T)
    let Q₁ := packetBankPadMatrix π (Function.update keys i right) ⊗ₖ T
    let phase := ∑ j, let k := (cnotPadUpdate (p j) (q j)).1; k.x ⬝ᵥ k.z
    preparePhysicalBellRead v 1 (Equiv.refl _) P * Q₀ =
      PauliBinary.sign phase •
        ((wordPadMatrix (physicalBellWordPad v 1 p q) ⊗ₖ Q₁) * preparePhysicalBellRead v 1 π P) := by
  dsimp only
  apply nativeBell_clearPadMatrix_transport
  exact nativeHadamardPadMatrix_route v n π i left right keys T

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZLoadedPadRecursion


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open Distillation
open scoped Matrix Kronecker Classical

universe u

private abbrev cvqcPrivate14_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate14_Key (m : ℕ) := cvqcPrivate14_Word m × cvqcPrivate14_Word m

private theorem cvqcPrivate14_measuredBasisPad_matrix {m : ℕ} {A : Type*}
    [Fintype A] [DecidableEq A] (p : cvqcPrivate14_Key m) (ψ : cvqcPrivate14_Word m × A → ℂ) :
    (wordPadMatrix p ⊗ₖ (1 : Matrix A A ℂ)) *ᵥ ψ = measuredBasisPad p ψ := by
  funext x
  change (∑ z : cvqcPrivate14_Word m × A, (wordPadMatrix p x.1 z.1 * (1 : Matrix A A ℂ) x.2 z.2) * ψ z) =
    PauliBinary.sign (p.2 ⬝ᵥ (x.1+p.1)) * ψ (x.1+p.1,x.2)
  simp only [wordPadMatrix_entry, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem cvqcPrivate14_measuredBasisPad_tensor {m : ℕ} {A : Type*}
    [Fintype A] [DecidableEq A] (p : cvqcPrivate14_Key m) (S : Matrix A A ℂ) (ψ : cvqcPrivate14_Word m × A → ℂ) :
    (wordPadMatrix p ⊗ₖ S) *ᵥ ψ =
      measuredBasisPad p (((1 : Matrix (cvqcPrivate14_Word m) (cvqcPrivate14_Word m) ℂ) ⊗ₖ S) *ᵥ ψ) := by
  rw [← cvqcPrivate14_measuredBasisPad_matrix, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- Propagate the independent measured word pads backwards through the
loaded physical preparations and a specified under-pad circuit. This
constructs every intermediate pad operator from its remaining tape alone. -/
noncomputable def backwardLoadedPads (m : ℕ → ℕ) (V : ℕ → Type u) [∀ k, Fintype (V k)]
    (W U : ∀ k, Matrix (cvqcPrivate14_Word (m k) × V (k+1)) (V k) ℂ)
    (terminal : ∀ k, Matrix (V k) (V k) ℂ) :
    (k h : ℕ) → FutureUseMasks m k h → Matrix (V k) (V k) ℂ
  | k, 0, _ => terminal k
  | k, h+1, p =>
    (W k)ᴴ * (wordPadMatrix p.1 ⊗ₖ backwardLoadedPads m V W U terminal (k+1) h p.2) * U k

/-- Each backward-propagated pad satisfies the exact transport condition of
the complete original-pad replay, without an intermediate hypothesis. -/
theorem backwardLoadedPads_transport {V : ℕ → Type u} [∀ k, Fintype (V k)]
    [∀ k, DecidableEq (V k)] (m : ℕ → ℕ)
    (W U : ∀ k, Matrix (cvqcPrivate14_Word (m k) × V (k+1)) (V k) ℂ)
    (terminal : ∀ k, Matrix (V k) (V k) ℂ) (k h : ℕ) (hW : W k * (W k)ᴴ = 1)
    (p : cvqcPrivate14_Key (m k)) (tail : FutureUseMasks m (k+1) h) (ψ : V k → ℂ) :
    W k *ᵥ (backwardLoadedPads m V W U terminal k (h+1) (p,tail) *ᵥ ψ) =
      measuredBasisPad p (((1 : Matrix (cvqcPrivate14_Word (m k)) (cvqcPrivate14_Word (m k)) ℂ) ⊗ₖ
        backwardLoadedPads m V W U terminal (k+1) h tail) *ᵥ (U k *ᵥ ψ)) := by
  let A := wordPadMatrix p ⊗ₖ backwardLoadedPads m V W U terminal (k+1) h tail
  change W k *ᵥ (((W k)ᴴ * A * U k) *ᵥ ψ) = _
  have hM : W k * ((W k)ᴴ * A * U k) = A * U k := by
    calc
      _ = (W k * (W k)ᴴ) * A * U k := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW, Matrix.one_mul]
  rw [Matrix.mulVec_mulVec, hM, ← Matrix.mulVec_mulVec]
  exact cvqcPrivate14_measuredBasisPad_tensor _ _ _

/-- With backward-propagated pad matrices, the only physical identification
left for an instantiated circuit is its initially loaded ciphertext. -/
theorem physicalLoadedSuffix_backward_eq_twirled {V : ℕ → Type u}
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (m : ℕ → ℕ) (last : ℕ)
    (W U : ∀ k, Matrix (cvqcPrivate14_Word (m k) × V (k+1)) (V k) ℂ)
    (hW : ∀ k, k < last → (W k)ᴴ * W k = 1 ∧ W k * (W k)ᴴ = 1)
    (M : ∀ k, Matrix (cvqcPrivate14_Word (m k) × V (k+1)) (cvqcPrivate14_Word (m k) × V (k+1)) ℂ)
    (raw : ∀ k, cvqcPrivate14_Word (m k)) (accept : ∀ k, cvqcPrivate14_Word (m k) → Finset (cvqcPrivate14_Word (m k)))
    (terminal : ∀ k, Matrix (V k) (V k) ℂ)
    (k h : ℕ) (hEnd : physicalReadPathEnd k h = last)
    (G : Matrix (V k) (V k) ℂ) (ψ : V k → ℂ) :
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ •
      (∑ p : FutureUseMasks m k h, physicalLoadedSuffix m V W M raw accept k h p
        (amplitudeDensity (G *ᵥ (backwardLoadedPads m V W U terminal k h p *ᵥ ψ)))) =
      twirledLoadedSuffix m V W U M raw accept terminal k h G ψ := by
  apply physicalLoadedSuffix_eq_twirled m last W U (fun i hi => (hW i hi).1) M raw accept
    (backwardLoadedPads m V W U terminal) (fun _ _ _ _ => 0) _ k h hEnd G ψ
  intro i j hj p tail φ
  have hi : i < last := by
    rw [← hj, physicalReadPathEnd_eq_add]
    omega
  simp only [PauliBinary.sign_zero, one_smul]
  exact backwardLoadedPads_transport m W U terminal i j (hW i hi).2 p tail φ

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeBoundaryPadMatrices


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode GardenHose Distillation
open scoped Matrix Kronecker Classical

/-- The physical resource endpoints of a controlled read carry the same
pads for any current data frame. Only its two selected data sites depend on
the working keys. -/
theorem nativeControlledReadKeys_resource_independent {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (aux : ControlledUseAuxiliaryPads (Pad (Positions v))) (p q : NativeUseKeys v)
    (a b : Fin 6) (s : BellResourceSite (controlledInputSites split tr)) :
    let P := nativeControlledReadKeys split tr aux p a b
    let Q := nativeControlledReadKeys split tr aux q a b
    packetData P.1 P.2 s.1 = packetData Q.1 Q.2 s.1 := by
  obtain ⟨⟨word,side⟩,h⟩ := s
  cases side
  · cases hs : split word with
    | inr j => simp [packetData, nativeControlledReadKeys, hs]
    | inl j =>
      cases hj : (tr j).1
      · exfalso
        apply h
        refine ⟨(tr j).2,Prod.ext ?_ rfl⟩
        change split.symm (.inl (tr.symm (false,(tr j).2))) = word
        apply split.injective
        rw [Equiv.apply_symm_apply, hs]
        congr 1
        apply tr.injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext hj.symm rfl
      · simp [packetData, nativeControlledReadKeys, hs, hj]
  · rfl

/-- The already loaded, currently unopened resource bank has the original
keys of all its actual physical endpoints. The selected data inputs to a
controlled read are excluded from its auxiliary resource bank. -/
noncomputable def nativeUseResourcePadMatrix (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) :
    (g : NativeUseGroup) → Matrix (g.resources v split tr) (g.resources v split tr) ℂ
  | .hadamard h => packetPairPadMatrix v π (originalNativeUseAux p |>.1 h)
      (originalNativeUseKeys p (useHadamardEndpoint h))
  | .controlled c =>
      let q := nativeControlledReadKeys split tr (originalNativeUseAux p |>.2 c)
        (originalNativeUseKeys p) (![0,0,1] c) (![1,2,2] c)
      let site := controlledInputSites split tr
      let front (j : BellResourceSite site) := packetData q.1 q.2 j.1
      let out := fun j => originalNativeUseKeys p (useControlledEndpoint c j)
      packetBankPadMatrix π front ⊗ₖ packetBankPadMatrix π out
  | .direct _ => 1

/-- Apply the original independent pads to all unopened resources in their
literal remaining order. -/
noncomputable def nativeUseResourceTailPadMatrix (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) :
    (s h : ℕ) → Matrix (NativeUseResourceTail v split tr s h) (NativeUseResourceTail v split tr s h) ℂ
  | _, 0 => 1
  | s, h+1 => nativeUseResourcePadMatrix v split tr π p (nativeUseLayerGroup s) ⊗ₖ
      nativeUseResourceTailPadMatrix v split tr π p (s+1) h

/-- The original verifier's working keys on any physical cut boundary. -/
def nativeUseBoundaryWorkingKeys {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (s : Fin 11) :
    RegisterKeys v (nativeUseWorkingCount s) :=
  fun j => nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s (useWire (Fin.ofNat 6 j.val))

/-- The original verifier's retained audit keys on the lower outputs
already retired at this physical cut boundary. -/
def nativeUseBoundaryLowerKeys {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (s : Fin 11) :
    RegisterKeys v (nativeUseLowerCount s) :=
  fun j => nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s (nativeUseLowerSlot tr j)

/-- Original encryption at an arbitrary boundary. It acts on the working
packets, the actual auxiliary suffix and all retired lower outputs. -/
noncomputable def nativeUseBoundaryPadMatrix {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (s : Fin 11)
    (T : Matrix Ref Ref ℂ) :
    Matrix (NativeUseRegister v split tr s Ref) (NativeUseRegister v split tr s Ref) ℂ :=
  packetBankPadMatrix π (nativeUseBoundaryWorkingKeys split tr π p b s) ⊗ₖ
    (nativeUseResourceTailPadMatrix v split tr π p s (10-s) ⊗ₖ
      (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b s) ⊗ₖ T))

/-- The physical joint pad at a global cut acts independently from the
workspace, with the correct chronological boundary of each invocation. -/
noncomputable def nativeUseLayerOriginalPadMatrix {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord) (k : ℕ) :
    Matrix (NativeUseLayerRegister v split tr k Ref) (NativeUseLayerRegister v split tr k Ref) ℂ :=
  let Q := fun i => nativeUseBoundaryPadMatrix v split tr π (p i) (b i) (nativeUseLayerStage k i)
    (1 : Matrix Unit Unit ℂ)
  (Matrix.of fun x y => ∏ i : Fin 14, Q i (x i) (y i)) ⊗ₖ (1 : Matrix Ref Ref ℂ)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeFaultHistory


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation

private abbrev cvqcPrivate16_GroupWord (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

private def cvqcPrivate16_onePacketPauli (v : ℕ) : Pad (Positions v) ≃ (Fin 1 → Pad (Positions v)) :=
  (Equiv.funUnique (Fin 1) (Pad (Positions v))).symm

/-- Decode a Fourier history into the original Pauli faults on packets at
their actual measurement cuts. The Bell fault slots are after their native
transversal CNOT. This is distinct from transporting original input pads. -/
def nativeUseGroupFaultEquiv (v : ℕ) (g : NativeUseGroup) :
    g.measuredPads v ≃ cvqcPrivate16_GroupWord v g × cvqcPrivate16_GroupWord v g :=
  match g with
  | .hadamard _ => ((cvqcPrivate16_onePacketPauli v).prodCongr (cvqcPrivate16_onePacketPauli v)).trans (bellFaultWordEquiv v 1)
  | .controlled _ => bellFaultWordEquiv v 8
  | .direct call => directWordPadEquiv v (if call = 0 then .x else .z)

abbrev NativeUseGroup.FaultPacket (g : NativeUseGroup) : Type :=
  match g with
  | .hadamard _ => Bool
  | .controlled _ => Fin 8 × Bool
  | .direct _ => Unit

private instance cvqcPrivate16_instFintypeFaultPacket (g : NativeUseGroup) : Fintype g.FaultPacket := by
  cases g <;> dsimp [NativeUseGroup.FaultPacket] <;> infer_instance

/-- The actual measurement basis on each of the grouped physical packets. -/
def nativeUseFaultBasis (g : NativeUseGroup) : g.FaultPacket → MeasurementBasis :=
  match g with
  | .hadamard _ => fun b => if b then .z else .x
  | .controlled _ => fun j => if j.2 then .z else .x
  | .direct d => fun _ => if d = 0 then .x else .z

/-- Recover a measured packet's physical Pauli from the computational-word
Fourier label. The choice of packet uses only the public cut layout. -/
def nativeUseFaultPacket (v : ℕ) (g : NativeUseGroup)
    (q : cvqcPrivate16_GroupWord v g × cvqcPrivate16_GroupWord v g) : g.FaultPacket → Pad (Positions v) :=
  match g with
  | .hadamard call =>
    let a := (nativeUseGroupFaultEquiv v (.hadamard call)).symm q
    fun b => if b then a.2 else a.1
  | .controlled call =>
    let a := (nativeUseGroupFaultEquiv v (.controlled call)).symm q
    fun j => if j.2 then a.2 j.1 else a.1 j.1
  | .direct call => fun _ => (nativeUseGroupFaultEquiv v (.direct call)).symm q

/-- Recover the raw bit flip from the packed Fourier index at a Hadamard cut. -/
theorem nativeUseHadamardFault_flipMask (v : ℕ) (h : Fin 4)
    (q : cvqcPrivate16_GroupWord v (.hadamard h) × cvqcPrivate16_GroupWord v (.hadamard h)) (b : Bool) :
    (nativeUseFaultBasis (.hadamard h) b).flipMask (nativeUseFaultPacket v (.hadamard h) q b) =
      if b then ((packBellWords v 1).symm q.1 0).2 else ((packBellWords v 1).symm q.1 0).1 := by
  cases b <;> rfl

/-- The two layers of a controlled cut recover the physical flip on each
separate X/Z packet, with all original pair indices unchanged. -/
theorem nativeUseControlledFault_flipMask (v : ℕ) (c : Fin 3)
    (q : cvqcPrivate16_GroupWord v (.controlled c) × cvqcPrivate16_GroupWord v (.controlled c)) (i : Fin 8) (b : Bool) :
    (nativeUseFaultBasis (.controlled c) (i,b)).flipMask (nativeUseFaultPacket v (.controlled c) q (i,b)) =
      if b then ((packBellWords v 8).symm q.1 i).2 else ((packBellWords v 8).symm q.1 i).1 := by
  cases b <;> rfl

theorem nativeUseDirectFault_flipMask (v : ℕ) (d : Fin 3)
    (q : cvqcPrivate16_GroupWord v (.direct d) × cvqcPrivate16_GroupWord v (.direct d)) :
    (nativeUseFaultBasis (.direct d) ()).flipMask (nativeUseFaultPacket v (.direct d) q ()) =
      (useReportWord v).symm q.1 := by
  by_cases h : d = 0
  · simp only [nativeUseFaultBasis, nativeUseFaultPacket, nativeUseGroupFaultEquiv, h, if_true]
    rfl
  · simp only [nativeUseFaultBasis, nativeUseFaultPacket, nativeUseGroupFaultEquiv, h, if_false]
    rfl

def nativeUseGroupLowWeight (v : ℕ) (g : NativeUseGroup)
    (q : cvqcPrivate16_GroupWord v g × cvqcPrivate16_GroupWord v g) : Prop :=
  ∀ i : g.FaultPacket, ((nativeUseFaultBasis g i).flipSupport (nativeUseFaultPacket v g q i)).card < 3 ^ v

private theorem cvqcPrivate16_packBellWords_symm_zero (v n : ℕ) : (packBellWords v n).symm 0 = 0 := by
  apply (packBellWords v n).injective
  rw [Equiv.apply_symm_apply]
  funext i
  unfold packBellWords
  dsimp only [Equiv.coe_fn_mk]
  split <;> rfl

/-- A zero Fourier history is the genuinely clean measured history on every
actual packet. It satisfies the low-weight threshold for all code levels. -/
theorem nativeUseGroupLowWeight_zero (v : ℕ) (g : NativeUseGroup) :
    nativeUseGroupLowWeight v g (0,0) := by
  intro i
  have hz : (nativeUseFaultBasis g i).flipMask (nativeUseFaultPacket v g (0,0) i) = 0 := by
    cases g with
    | hadamard h =>
      rw [nativeUseHadamardFault_flipMask]
      change (if i then ((packBellWords v 1).symm 0 0).2 else ((packBellWords v 1).symm 0 0).1) = 0
      rw [cvqcPrivate16_packBellWords_symm_zero]
      cases i <;> rfl
    | controlled c =>
      rcases i with ⟨j,b⟩
      rw [nativeUseControlledFault_flipMask]
      change (if b then ((packBellWords v 8).symm 0 j).2 else ((packBellWords v 8).symm 0 j).1) = 0
      rw [cvqcPrivate16_packBellWords_symm_zero]
      cases b <;> rfl
    | direct d =>
      cases i
      rw [nativeUseDirectFault_flipMask]
      rfl
  simp only [MeasurementBasis.flipSupport, hz, Pi.zero_apply, ne_eq, not_true_eq_false,
    Finset.filter_false, Finset.card_empty]
  positivity


/-- The measured fault packets are the actual physical read slots of the
native schedule, including the two addressed members of each Bell pair. -/
def nativeUseFaultPacketSlotEquiv : (Σ g : NativeUseGroup, g.FaultPacket) ≃ UseReadSlot where
  toFun a := match a with
    | ⟨.hadamard h,b⟩ => .hadamard h b
    | ⟨.controlled c,(j,b)⟩ => .controlled c j b
    | ⟨.direct d,_⟩ => .direct d
  invFun a := match a with
    | .hadamard h b => ⟨.hadamard h,b⟩
    | .controlled c j b => ⟨.controlled c,(j,b)⟩
    | .direct d => ⟨.direct d,()⟩
  left_inv a := by rcases a with ⟨g,j⟩; cases g <;> rfl
  right_inv a := by cases a <;> rfl


theorem nativeUseFaultBasis_eq_slotBasis (g : NativeUseGroup) (j : g.FaultPacket) :
    nativeUseFaultBasis g j = (nativeUseFaultPacketSlotEquiv ⟨g,j⟩).basis := by
  cases g <;> rfl

private abbrev cvqcPrivate16_GroupFault (v : ℕ) (g : NativeUseGroup) := cvqcPrivate16_GroupWord v g × cvqcPrivate16_GroupWord v g

private noncomputable def cvqcPrivate16_layerGroupIndex : Fin (14*10) ≃ Fin 14 × NativeUseGroup :=
  finProdFinEquiv.symm.trans ((Equiv.refl (Fin 14)).prodCongr nativeUseGroupEquiv)

private theorem cvqcPrivate16_layerGroupIndex_group (k : Fin (14*10)) :
    (cvqcPrivate16_layerGroupIndex k).2 = nativeUseLayerGroup k := rfl

private noncomputable def cvqcPrivate16_layerGroupFault (v : ℕ)
    (q : ∀ k : Fin (14*10), cvqcPrivate16_GroupFault v (nativeUseLayerGroup k))
    (i : Fin 14) (g : NativeUseGroup) : cvqcPrivate16_GroupFault v g :=
  let e := cvqcPrivate16_layerGroupIndex
  let k := e.symm (i,g)
  let h₁ := (cvqcPrivate16_layerGroupIndex_group k).symm
  let h₂ := congrArg Prod.snd (e.apply_symm_apply (i,g))
  cast (congrArg (cvqcPrivate16_GroupFault v) (h₁.trans h₂)) (q k)

/-- The Pauli fault on one original physical read slot in one of the fourteen
injections, recovered from the actual grouped ciphertext Fourier index. -/
noncomputable def nativeUseLayerFaultAt (v : ℕ)
    (q : ∀ k : Fin (14*10), cvqcPrivate16_GroupFault v (nativeUseLayerGroup k))
    (i : Fin 14) (s : UseReadSlot) : Pad (Positions v) :=
  let site := nativeUseFaultPacketSlotEquiv.symm s
  nativeUseFaultPacket v site.1 (cvqcPrivate16_layerGroupFault v q i site.1) site.2

/-- At the original slot of a grouped cut, the recovered physical fault
is exactly the selected packet of that cut's Fourier coordinates. -/
theorem nativeUseLayerFaultAt_groupPacket (v : ℕ)
    (q : ∀ k : Fin (14*10), cvqcPrivate16_GroupFault v (nativeUseLayerGroup k))
    (k : Fin (14*10)) (j : (nativeUseLayerGroup k).FaultPacket) :
    nativeUseLayerFaultAt v q (finProdFinEquiv.symm k).1
        (nativeUseFaultPacketSlotEquiv ⟨nativeUseLayerGroup k,j⟩) =
      nativeUseFaultPacket v (nativeUseLayerGroup k) (q k) j := by
  let e := cvqcPrivate16_layerGroupIndex
  have hEval : cvqcPrivate16_layerGroupFault v q (e k).1 (e k).2 = q k := by
    let K (t : Fin (14*10)) := cvqcPrivate16_GroupFault v (nativeUseLayerGroup t)
    have hCast {i j : Fin (14*10)} (h : i = j) : cast (congrArg K h) (q i) = q j := by cases h; rfl
    exact hCast (e.symm_apply_apply k)
  unfold nativeUseLayerFaultAt
  rw [nativeUseFaultPacketSlotEquiv.symm_apply_apply]
  exact congrArg (fun a => nativeUseFaultPacket v (nativeUseLayerGroup k) a j) hEval

/-- The low-weight condition on the grouped Fourier expansion is exactly the
packet-by-packet condition on all original 826 physical read slots. -/
theorem nativeUseLayerLowWeight_iff_original (v : ℕ)
    (q : ∀ k : Fin (14*10), cvqcPrivate16_GroupFault v (nativeUseLayerGroup k)) :
    (∀ k : Fin (14*10), nativeUseGroupLowWeight v (nativeUseLayerGroup k) (q k)) ↔
      ∀ (i : Fin 14) (s : UseReadSlot),
        (s.basis.flipSupport (nativeUseLayerFaultAt v q i s)).card < 3 ^ v := by
  have lift (g h : NativeUseGroup) (e : g = h) (x : cvqcPrivate16_GroupFault v g) :
      nativeUseGroupLowWeight v h (cast (congrArg (cvqcPrivate16_GroupFault v) e) x) ↔
        nativeUseGroupLowWeight v g x := by cases e; rfl
  have hGroups (i : Fin 14) (g : NativeUseGroup) :
      nativeUseGroupLowWeight v g (cvqcPrivate16_layerGroupFault v q i g) ↔
        nativeUseGroupLowWeight v (nativeUseLayerGroup (cvqcPrivate16_layerGroupIndex.symm (i,g)))
          (q (cvqcPrivate16_layerGroupIndex.symm (i,g))) := by
    let k := cvqcPrivate16_layerGroupIndex.symm (i,g)
    let hg := (cvqcPrivate16_layerGroupIndex_group k).symm.trans
      (congrArg Prod.snd (cvqcPrivate16_layerGroupIndex.apply_symm_apply (i,g)))
    exact lift _ _ hg (q k)
  have packet (i : Fin 14) (g : NativeUseGroup) (j : g.FaultPacket) :
      (((nativeUseFaultPacketSlotEquiv ⟨g,j⟩).basis).flipSupport
        (nativeUseLayerFaultAt v q i (nativeUseFaultPacketSlotEquiv ⟨g,j⟩))).card =
      ((nativeUseFaultBasis g j).flipSupport (nativeUseFaultPacket v g (cvqcPrivate16_layerGroupFault v q i g) j)).card := by
    rw [← nativeUseFaultBasis_eq_slotBasis]
    let F (site : Σ h : NativeUseGroup, h.FaultPacket) :=
      nativeUseFaultPacket v site.1 (cvqcPrivate16_layerGroupFault v q i site.1) site.2
    exact congrArg (fun f => ((nativeUseFaultBasis g j).flipSupport f).card)
      (congrArg F (nativeUseFaultPacketSlotEquiv.symm_apply_apply ⟨g,j⟩))
  constructor
  · intro low i s
    obtain ⟨⟨g,j⟩,rfl⟩ := nativeUseFaultPacketSlotEquiv.surjective s
    rw [packet]
    exact ((hGroups i g).2 (low _)) j
  · intro low k
    obtain ⟨⟨i,g⟩,rfl⟩ := cvqcPrivate16_layerGroupIndex.symm.surjective k
    apply (hGroups i g).1
    intro j
    rw [← packet]
    exact low _ _

/-- Every high-weight grouped label has a high-weight physical packet among
the original reads. This witness uses the Fourier history and no secret key. -/
theorem nativeUseLayer_existsHighPacket (v : ℕ)
    (q : ∀ k : Fin (14*10), cvqcPrivate16_GroupFault v (nativeUseLayerGroup k))
    (hHigh : ¬ ∀ k : Fin (14*10), nativeUseGroupLowWeight v (nativeUseLayerGroup k) (q k)) :
    ∃ (i : Fin 14) (s : UseReadSlot),
      3 ^ v ≤ (s.basis.flipSupport (nativeUseLayerFaultAt v q i s)).card := by
  have h := mt (nativeUseLayerLowWeight_iff_original v q).2 hHigh
  obtain ⟨i,hi⟩ := not_forall.mp h
  obtain ⟨s,hs⟩ := not_forall.mp hi
  exact ⟨i,s,Nat.le_of_not_lt hs⟩

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePreludePadMatrices


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode
open scoped Matrix Kronecker Classical

private theorem cvqcPrivate17_registerPadMatrix_mulVec {v n : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (φ : RegisterBasis v n → ℂ) (x : RegisterBasis v n) :
    (packetBankPadMatrix π k *ᵥ φ) x = applyRegisterPads π k (fun a (_ : Unit) => φ a) x () := by
  simp only [packetBankPadMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

/-- Exact original pad propagation through a native transversal prelude
CNOT, for every input amplitude and without any codespace constraint. -/
theorem nativeCNOTAt_padMatrix_transport {v n : ℕ} (s : Fin 2 ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) :
    nativeCNOTAtMatrix s * packetBankPadMatrix π k =
      packetBankPadMatrix π (registerCNOTKeys s k) * nativeCNOTAtMatrix s := by
  apply Matrix.mulVec_injective
  funext φ x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [cvqcPrivate17_registerPadMatrix_mulVec]
  have h : (packetBankPadMatrix π k *ᵥ φ) =
      fun a => applyRegisterPads π k (fun b (_ : Unit) => φ b) a () := by
    funext a
    exact cvqcPrivate17_registerPadMatrix_mulVec π k φ a
  rw [h]
  have hC (a : RegisterBasis v n) : (nativeCNOTAtMatrix s *ᵥ φ) a =
      physicalCNOTAt s (fun b (_ : Unit) => φ b) a () :=
    nativeCNOTAtMatrix_apply s (fun b (_ : Unit) => φ b) a ()
  simp_rw [hC]
  exact (nativeCNOTAtMatrix_apply s (applyRegisterPads π k (fun b (_ : Unit) => φ b)) x ()).trans
    (physicalCNOTAt_applyRegisterPads s π k (fun b (_ : Unit) => φ b) x ())

/-- Pad transport through the transversal prelude CNOT still holds when its
register is entangled with other packets carrying an arbitrary operator. -/
theorem nativeCNOTAt_padMatrix_transport_tensor {A : Type*} [Fintype A] [DecidableEq A] {v n : ℕ}
    (s : Fin 2 ↪ Fin n) (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (T : Matrix A A ℂ) :
    (nativeCNOTAtMatrix s ⊗ₖ (1 : Matrix A A ℂ)) * (packetBankPadMatrix π k ⊗ₖ T) =
      (packetBankPadMatrix π (registerCNOTKeys s k) ⊗ₖ T) * (nativeCNOTAtMatrix s ⊗ₖ (1 : Matrix A A ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, nativeCNOTAt_padMatrix_transport]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeUseIsometry


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode QAlgorithms Distillation
open scoped Matrix Classical

/-- A physical change of basis labels preserves both unitary identities. -/
theorem nativeUseUnitary_submatrix {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (W : Matrix B A ℂ) (row : C ≃ B) (col : D ≃ A)
    (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1) :
    (W.submatrix row col)ᴴ * W.submatrix row col = 1 ∧
      W.submatrix row col * (W.submatrix row col)ᴴ = 1 := by
  constructor
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv Wᴴ W col row col,
      hW.1, Matrix.submatrix_one_equiv]
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv W Wᴴ row col row,
      hW.2, Matrix.submatrix_one_equiv]

private noncomputable instance cvqcPrivate18_instFintypeLoadedBasis {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup) :
    Fintype (g.loadedBasis v split tr Ref) := by
  cases g <;> dsimp [NativeUseGroup.loadedBasis] <;> infer_instance

private noncomputable instance cvqcPrivate18_instFintypeSurvivingBasis {Ref : Type*} [Fintype Ref] (v : ℕ) (g : NativeUseGroup) :
    Fintype (g.survivingBasis v Ref) := by
  cases g <;> dsimp [NativeUseGroup.survivingBasis] <;> infer_instance

private abbrev cvqcPrivate18_GWord (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exact loaded native physical read is unitary on the whole live
ciphertext and arbitrary reference before the measured word is observed. -/
theorem nativeUseLoadedPrepare_unitary {Ref Out : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (g : NativeUseGroup)
    (raw : UseRawRecord v) (b : UseDecodedRecord)
    (M : Matrix (cvqcPrivate18_GWord v g × Out) (cvqcPrivate18_GWord v g × g.survivingBasis v Ref) ℂ) :
    let W := (loadedNativeUseRound (Ref := Ref) v split tr π g raw b M).prepare
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  cases g with
  | hadamard h =>
    let n : ℕ := ![6,5,5,3] h
    let j : Fin n := ⟨![5,1,1,2] h, by fin_cases h <;> decide⟩
    let P := loadedHadamardPreparation v n j Ref
    let U := preparePhysicalBellRead v 1 (Equiv.refl _) P
    dsimp only [loadedNativeUseRound, physicalBellUseRound, physicalDirectUseRound]
    have hLoad := loadedHadamardPreparation_unitary v n j (Ref := Ref)
    have hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1 := by
      constructor
      · ext a b
        have hp := congrArg (fun D => D a b) hLoad.1
        by_cases h : a = b <;> simpa only [Matrix.one_apply, h, if_true, if_false] using hp
      · ext a b
        have hp := congrArg (fun D => D a b) hLoad.2
        by_cases h : a = b <;> simpa only [Matrix.one_apply, h, if_true, if_false] using hp
    have hU := preparePhysicalBellRead_unitary v 1 (Equiv.refl _) P hP
    constructor
    · ext a b
      have hp := congrArg (fun D => D a b) hU.1
      change (Uᴴ * U) a b = _
      by_cases h : a = b <;> simpa only [Matrix.one_apply, h, if_true, if_false] using hp
    · ext a b
      have hp := congrArg (fun D => D a b) hU.2
      change (U * Uᴴ) a b = _
      by_cases h : a = b <;> simpa only [Matrix.one_apply, h, if_true, if_false] using hp
  | controlled c =>
    let n : ℕ := ![5,4,3] c
    let j : Fin n := ⟨![0,0,1] c, by fin_cases c <;> decide⟩
    let k : Fin n := ⟨![1,2,2] c, by fin_cases c <;> decide⟩
    have hjk : j ≠ k := by
      intro he
      have hval : (![0,0,1] c : ℕ) = ![1,2,2] c := congrArg (fun a : Fin n => a.val) he
      exact (by decide : ∀ a : Fin 3, (![0,0,1] a : ℕ) ≠ ![1,2,2] a) c hval
    let select := useAddressPair j k hjk
    let P := loadedControlledPreparation v select split tr Ref
    let U := preparePhysicalBellRead v 8 (Equiv.refl _) P
    dsimp only [loadedNativeUseRound, physicalBellUseRound, physicalDirectUseRound]
    have hLoad := loadedControlledPreparation_unitary v select split tr (Ref := Ref)
    have hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1 := by
      constructor
      · ext a b
        have hp := congrArg (fun D => D a b) hLoad.1
        by_cases h : a = b <;> simpa only [Matrix.one_apply, h, if_true, if_false] using hp
      · ext a b
        have hp := congrArg (fun D => D a b) hLoad.2
        by_cases h : a = b <;> simpa only [Matrix.one_apply, h, if_true, if_false] using hp
    have hU := preparePhysicalBellRead_unitary v 8 (Equiv.refl _) P hP
    constructor
    · ext a b
      have hp := congrArg (fun D => D a b) hU.1
      change (Uᴴ * U) a b = _
      by_cases h : a = b <;> simpa only [Matrix.one_apply, h, if_true, if_false] using hp
    · ext a b
      have hp := congrArg (fun D => D a b) hU.2
      change (U * Uᴴ) a b = _
      by_cases h : a = b <;> simpa only [Matrix.one_apply, h, if_true, if_false] using hp
  | direct d =>
    let n := 5 - (d : ℕ)
    let basis : MeasurementBasis := if d = 0 then .x else .z
    let P := lastPacketPreparation v n Ref
    let U := preparePhysicalDirectRead v basis (Equiv.refl _) P
    dsimp only [loadedNativeUseRound, physicalBellUseRound, physicalDirectUseRound]
    have hU := preparePhysicalDirectRead_unitary v basis (Equiv.refl _) P
      (lastPacketPreparation_unitary v n)
    constructor
    · ext a b
      have hp := congrArg (fun D => D a b) hU.1
      change (Uᴴ * U) a b = _
      by_cases h : a = b <;> simpa only [Matrix.one_apply, h, if_true, if_false] using hp
    · ext a b
      have hp := congrArg (fun D => D a b) hU.2
      change (U * Uᴴ) a b = _
      by_cases h : a = b <;> simpa only [Matrix.one_apply, h, if_true, if_false] using hp

/-- The actual ten-cut physical placement preserves unitarity, including the
literal prelude CNOTs and adjoining arbitrary future reference registers. -/
theorem nativeUsePlacedPrepare_unitary {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) :
    let W := nativeUsePlacedPrepare (Ref := Ref) v split tr s
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  unfold nativeUsePlacedPrepare
  dsimp only
  exact nativeUseUnitary_submatrix _ _ _
    (nativeUseLoadedPrepare_unitary (Ref := NativeUseCutSpectators v split tr s Ref)
      (Out := Unit) v split tr (Equiv.refl _) (nativeUseLayerGroup s) default default 0)

private noncomputable instance cvqcPrivate18_instFintypeNativeUseLayerSpectators {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) :
    Fintype (NativeUseLayerSpectators v split tr k Ref) := by
  unfold NativeUseLayerSpectators
  infer_instance

/-- All 140 concrete addressed preparations are two-sided unitaries, with
the entire untouched ciphertext included in their reference. -/
theorem nativeUseLayerPrepare_unitary {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) :
    let W := nativeUseLayerPrepare (Ref := Ref) v split tr k
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  unfold nativeUseLayerPrepare
  dsimp only
  exact nativeUseUnitary_submatrix _ _ _
    (nativeUsePlacedPrepare_unitary (Ref := NativeUseLayerSpectators v split tr k Ref)
      v split tr (nativeUseLayerAddress k).2)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZLoadedPadIdentification


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open Distillation
open scoped Matrix Kronecker Classical

universe u

private abbrev cvqcPrivate19_Word (m : ℕ) := Fin m → ZMod 2

/-- Pointwise local tests for identifying a supplied ciphertext pad with the
pad reconstructed from the measured coordinates and terminal packet keys. -/
def loadedPadTransportAlong (m : ℕ → ℕ) (V : ℕ → Type u) [∀ k, Fintype (V k)]
    (W U : ∀ k, Matrix (cvqcPrivate19_Word (m k) × V (k+1)) (V k) ℂ)
    (P terminal : ∀ k, Matrix (V k) (V k) ℂ) :
    (k h : ℕ) → FutureUseMasks m k h → Prop
  | k, 0, _ => P k = terminal k
  | k, h+1, p =>
    (∃ phase : ZMod 2,
      W k * P k = PauliBinary.sign phase • ((wordPadMatrix p.1 ⊗ₖ P (k+1)) * U k)) ∧
      loadedPadTransportAlong m V W U P terminal (k+1) h p.2

/-- Exact local transport and the terminal pad identify the entire
initial ciphertext pad, up to the product of its physical Pauli signs. -/
theorem backwardLoadedPads_identify {V : ℕ → Type u} [∀ k, Fintype (V k)]
    [∀ k, DecidableEq (V k)] (m : ℕ → ℕ)
    (W U : ∀ k, Matrix (cvqcPrivate19_Word (m k) × V (k+1)) (V k) ℂ)
    (P terminal : ∀ k, Matrix (V k) (V k) ℂ)
    (k h : ℕ) (p : FutureUseMasks m k h)
    (hW : ∀ i, k ≤ i → i < k+h → (W i)ᴴ * W i = 1)
    (hp : loadedPadTransportAlong m V W U P terminal k h p) :
    ∃ phase : ZMod 2, P k = PauliBinary.sign phase • backwardLoadedPads m V W U terminal k h p := by
  induction h generalizing k with
  | zero =>
    refine ⟨0,?_⟩
    simpa only [PauliBinary.sign_zero, one_smul, backwardLoadedPads, loadedPadTransportAlong] using hp
  | succ h ih =>
    rcases hp with ⟨⟨s,hs⟩,ht⟩
    obtain ⟨t,hTail⟩ := ih (k+1) p.2 (fun i hi₁ hi₂ => hW i (by omega) (by omega)) ht
    refine ⟨s+t,?_⟩
    calc
      P k = (W k)ᴴ * (W k * P k) := by rw [← Matrix.mul_assoc, hW k le_rfl (by omega), Matrix.one_mul]
      _ = PauliBinary.sign (s+t) •
          ((W k)ᴴ * (wordPadMatrix p.1 ⊗ₖ backwardLoadedPads m V W U terminal (k+1) h p.2) * U k) := by
        rw [hs, hTail, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
          Matrix.mul_smul, ← mul_smul, PauliBinary.sign_add]
      _ = _ := rfl

end QSampVerif.CCZInjection

end


