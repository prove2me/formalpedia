-- Prove2me | Definitions.hex_00.hex_a7.Def_CVQC_QuantumCircuits_614c81a42b
-- name    : CVQC_QuantumCircuits_614c81a42b
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:38:19.729433+00:00
-- url     : https://prove2.me/theorems/00a7c661-0aed-5d7f-a2ea-4c9695f41899
-- title:
--   Four Original Clear Frontier
-- statement:
--   - **Four Original Clear Frontier.** The original live plaintext factors, including a scalar in every refined row. Support marks carry no dependence on private reports.
--   - **Four Original Frontier Twirl.** The accepted native Four step consumes exactly its fresh original pad. The incoming and outgoing bank are in their literal chronological charts, with all untouched live ciphertexts under their same pads.
--   - **Four Original Fixed Raw Path.** For the same physical raw and Pauli labels, the carried ciphertext has no dependence on the hidden CSS code or clear report refinements.
--   - **Four Original Roster Chart.** Distinct-width jobs occupy consecutive blocks of the original Four clock. Earlier roots and all later leaves remain on the live chart.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeFourOriginalClearFrontier](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalClearFrontier.lean), [Lem_QSampVerif_NativeFourOriginalFrontierTwirl](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalFrontierTwirl.lean), [Lem_QSampVerif_NativeFourOriginalFixedRawPath](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalFixedRawPath.lean), [Lem_QSampVerif_NativeFourOriginalRosterChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalRosterChart.lean), [Lem_QSampVerif_NativeFourOriginalSupport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalSupport.lean), [Lem_QSampVerif_NativeFourOriginalClearMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalClearMass.lean), [Lem_QSampVerif_NativeFourOriginalRosterBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalRosterBudget.lean), [Lem_QSampVerif_NativeFourOriginalRosterClear](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalRosterClear.lean), [Lem_QSampVerif_NativeFourOriginalRosterClearHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalRosterClearHistory.lean), [Lem_QSampVerif_NativeFourOriginalRosterRoots](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalRosterRoots.lean), [Lem_QSampVerif_NativeFourOriginalCleanHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalCleanHistory.lean), [Lem_QSampVerif_NativeFourOriginalCleanDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalCleanDensity.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalClearFrontier.lean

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

import Definitions.hex_5e.hex_c3.Def_CVQC_Cryptography_80c2b5ad7b
import Definitions.hex_a3.hex_5b.Def_CVQC_QuantumCircuits_5604721827
import Definitions.hex_86.hex_3d.Def_CVQC_QuantumCircuits_24f3c66b91


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalClearFrontier


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8500

namespace QSampVerif.Distillation

open scoped Matrix Classical

private abbrev cvqcPrivate1_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate1_Key (m : ℕ) := cvqcPrivate1_Word m × cvqcPrivate1_Word m
private abbrev cvqcPrivate1_Reports (n : ℕ) := Fin 3 → cvqcPrivate1_Word n

noncomputable instance {depth : ℕ} (before : List (FourTreeNode depth)) (node : FourTreeNode depth) :
    Fintype (FourOriginalUntouched before node) := Fintype.ofFinite _

/-- The original live plaintext factors, including a scalar in every
refined row. Support marks carry no dependence on private reports. -/
structure FourOriginalClearFrontier {depth n : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (cvqcPrivate1_Word n)) (s : ℂ) (before : List (FourTreeNode depth)) where
  columns : FourOriginalLiveLeaf before → cvqcPrivate1_Word n → ℂ
  bad : FourOriginalLiveLeaf before → Bool
  clean : ∀ l, bad l = false → ∃ c : ℂ,
    mixedSingleWalsh (publicFrameSplit pattern) (columns l) = fun x => cssAmplitudes V s x * c

namespace FourOriginalClearFrontier

variable {depth n : ℕ} {pattern : Fin n → Bool} {V : AddSubgroup (cvqcPrivate1_Word n)} {s : ℂ}
  {before after : List (FourTreeNode depth)} {node : FourTreeNode depth}

/-- The physical clear input enjoys exactly the local Four CSS condition
on its good children, regardless of the untouched encrypted spectators. -/
theorem children_clean (F : FourOriginalClearFrontier pattern V s before)
    (hOrder : fourTreeNodeOrder depth = before ++ node::after) :
    ∀ j : Fin 4, F.bad (fourOriginalNodeLiveEmbedding hOrder j) = false → ∃ c : ℂ,
      mixedSingleWalsh (publicFrameSplit pattern) (F.columns (fourOriginalNodeLiveEmbedding hOrder j)) =
        fun x => cssAmplitudes V s x * c :=
  fun j => F.clean (fourOriginalNodeLiveEmbedding hOrder j)

/-- Update exactly the first live child word and the support mark of the
node. All other live words retain the original padded registers. -/
noncomputable def advance (F : FourOriginalClearFrontier pattern V s before)
    (hOrder : fourTreeNodeOrder depth = before ++ node::after) (q : cvqcPrivate1_Key (3*n)) (r : cvqcPrivate1_Reports n) :
    FourOriginalClearFrontier pattern V s (before ++ [node]) := by
  let E := fourOriginalNodeLiveEmbedding hOrder
  let A := fourOriginalAfterSplit hOrder
  let body := nativeFourMixedClearBody pattern V s (fun j => F.bad (E j)) (fun j => F.columns (E j)) q r
  let b := parentBad (fun j => F.bad (E j))
  refine ⟨fun l => Sum.elim (fun _ => body) (fun a => F.columns a.val) (A.symm l),
    fun l => Sum.elim (fun _ => b) (fun a => F.bad a.val) (A.symm l),?_⟩
  intro l hl
  cases h : A.symm l with
  | inl one =>
    rw [h] at hl
    change b = false at hl
    obtain ⟨c,hC⟩ := nativeFourMixedClearBody_clean pattern V s (fun j => F.bad (E j)) (fun j => F.columns (E j)) hl q r
    change body = _ at hC
    refine ⟨c,?_⟩
    change mixedSingleWalsh (publicFrameSplit pattern) body = _
    have he : body = c • mixedSingleWalsh (publicFrameSplit pattern) (cssAmplitudes V s) := by
      rw [hC]
      funext i
      exact mul_comm _ _
    rw [he,mixedSingleWalsh_smul,mixedSingleWalsh_involutive]
    funext i
    exact mul_comm _ _
  | inr a =>
    rw [h] at hl
    exact F.clean a.val hl

/-- The supported parent and untouched marks depend only on previous
support, even when the code, Pauli label, and report all change. -/
theorem advance_bad_eq {V' : AddSubgroup (cvqcPrivate1_Word n)} {s' : ℂ}
    (F : FourOriginalClearFrontier pattern V s before) (F' : FourOriginalClearFrontier pattern V' s' before)
    (hOrder : fourTreeNodeOrder depth = before ++ node::after) (q q' : cvqcPrivate1_Key (3*n)) (r r' : cvqcPrivate1_Reports n)
    (hBad : F.bad = F'.bad) : (F.advance hOrder q r).bad = (F'.advance hOrder q' r').bad := by
  let E := fourOriginalNodeLiveEmbedding hOrder
  let A := fourOriginalAfterSplit hOrder
  change (fun l => Sum.elim (fun _ => parentBad (fun j => F.bad (E j))) (fun a => F.bad a.val) (A.symm l)) =
    (fun l => Sum.elim (fun _ => parentBad (fun j => F'.bad (E j))) (fun a => F'.bad a.val) (A.symm l))
  rw [hBad]

/-- The live column table has the physical original pad on every word. -/
noncomputable def padded (F : FourOriginalClearFrontier pattern V s before)
    (p : FourOriginalLiveLeaf before → cvqcPrivate1_Key n) {S : Type*} (aux : S → ℂ) :
    ((FourOriginalLiveLeaf before → cvqcPrivate1_Word n) × S) → ℂ :=
  fun x => (∏ l : FourOriginalLiveLeaf before, (wordPadMatrix (p l) *ᵥ F.columns l) (x.1 l)) * aux x.2

private theorem cvqcPrivate1_before_prod {A : Type*} [CommMonoid A] (hOrder : fourTreeNodeOrder depth = before ++ node::after)
    (f : FourOriginalLiveLeaf before → A) :
    (∏ l, f l) = (∏ j : Fin 4, f (fourOriginalNodeLiveEmbedding hOrder j)) *
      ∏ u : FourOriginalUntouched before node, f u.val := by
  rw [← (fourOriginalBeforeSplit hOrder).symm.prod_comp f,Fintype.prod_sum_type]
  rfl

private theorem cvqcPrivate1_after_prod {A : Type*} [CommMonoid A] (hOrder : fourTreeNodeOrder depth = before ++ node::after)
    (f : FourOriginalLiveLeaf (before ++ [node]) → A) :
    (∏ l, f l) = f (fourOriginalAfterSplit hOrder (.inl ())) *
      ∏ u : FourOriginalUntouched before node, f (fourOriginalAfterSplit hOrder (.inr u)) := by
  rw [← (fourOriginalAfterSplit hOrder).prod_comp f,Fintype.prod_sum_type,Fintype.prod_unique]

/-- The squared norm of the tensor of all live plaintext words. -/
noncomputable def weight (F : FourOriginalClearFrontier pattern V s before) : ℝ :=
  ∏ l : FourOriginalLiveLeaf before, vectorWeight (F.columns l)

/-- The original accepted refinement of one node contracts the entire
plaintext bank's mass while leaving the ciphertext reference separate. -/
theorem advance_weight_sum_le (F : FourOriginalClearFrontier pattern V s before) (hs : s ≠ 0)
    (hOrder : fourTreeNodeOrder depth = before ++ node::after) (q : cvqcPrivate1_Key (3*n)) :
    (∑ r : cvqcPrivate1_Reports n, (F.advance hOrder q r).weight) ≤ F.weight := by
  let E := fourOriginalNodeLiveEmbedding hOrder
  let A := fourOriginalAfterSplit hOrder
  let children := fun j => F.columns (E j)
  let bad := fun j => F.bad (E j)
  let aux := ∏ u : FourOriginalUntouched before node, vectorWeight (F.columns u.val)
  have hAux : 0 ≤ aux := Finset.prod_nonneg (fun _ _ => vectorWeight_nonneg _)
  have hWeight (r : cvqcPrivate1_Reports n) : (F.advance hOrder q r).weight =
      vectorWeight (nativeFourMixedClearBody pattern V s bad children q r) * aux := by
    let g := (F.advance hOrder q r).columns
    unfold weight
    rw [cvqcPrivate1_after_prod hOrder]
    let body := nativeFourMixedClearBody pattern V s bad children q r
    have hFirst : g (A (.inl ())) = body := by
      change Sum.elim (fun _ : Unit => body) (fun a : FourOriginalUntouched before node => F.columns a.val)
        (A.symm (A (.inl ()))) = body
      simp only [Equiv.symm_apply_apply, Sum.elim_inl]
    have hOther (u : FourOriginalUntouched before node) : g (A (.inr u)) = F.columns u.val := by
      change Sum.elim (fun _ : Unit => body) (fun a : FourOriginalUntouched before node => F.columns a.val)
        (A.symm (A (.inr u))) = F.columns u.val
      simp only [Equiv.symm_apply_apply, Sum.elim_inr]
    change vectorWeight (g (A (.inl ()))) * (∏ u, vectorWeight (g (A (.inr u)))) = _
    simpa only [hFirst,hOther] using (show
      vectorWeight body * (∏ u : FourOriginalUntouched before node, vectorWeight (F.columns u.val)) =
        vectorWeight (nativeFourMixedClearBody pattern V s bad children q r) * aux from rfl)
  simp only [hWeight]
  unfold weight
  rw [cvqcPrivate1_before_prod hOrder,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (nativeFourMixedClearBody_weight_le pattern V s hs bad children
    (F.children_clean hOrder) q) hAux

/-- The exact padded original frontier factor at a node consists of
its ordered padded children and the remaining original joint spectator. -/
theorem padded_before (F : FourOriginalClearFrontier pattern V s before)
    (hOrder : fourTreeNodeOrder depth = before ++ node::after)
    (p : FourOriginalLiveLeaf before → cvqcPrivate1_Key n) {S : Type*} (aux : S → ℂ) :
    let E := fourOriginalNodeLiveEmbedding hOrder
    let child := fun j => F.columns (E j)
    let k := fun j => p (E j)
    let spectator (x : (FourOriginalUntouched before node → cvqcPrivate1_Word n) × S) :=
      (∏ l : FourOriginalUntouched before node, (wordPadMatrix (p l.val) *ᵥ F.columns l.val) (x.1 l)) * aux x.2
    F.padded p aux = commonNodePhysicalSeed child spectator ((fun j => (k j).1),(fun j => (k j).2)) ∘
      nativeFourLiveCoordinates (fourOriginalBeforeWords hOrder n) := by
  intro E child k spectator
  funext ⟨x,a⟩
  change (∏ l, (wordPadMatrix (p l) *ᵥ F.columns l) (x l)) * aux a = _
  rw [cvqcPrivate1_before_prod hOrder]
  change (∏ j : Fin 4, (wordPadMatrix (k j) *ᵥ child j) (x (E j))) * _ * _ =
    (∏ j : Fin 4, PauliBinary.sign ((k j).2 ⬝ᵥ (x (E j)+(k j).1))) *
      (∏ j : Fin 4, child j (x (E j)+(k j).1)) * _
  simp only [wordPadMatrix_apply,Finset.prod_mul_distrib,spectator,mul_assoc]
  rfl

/-- After one clear refinement the original surviving word carries exactly
the propagated live pad, and the other padded words are unchanged. -/
theorem padded_after (F : FourOriginalClearFrontier pattern V s before)
    (hOrder : fourTreeNodeOrder depth = before ++ node::after) (q : cvqcPrivate1_Key (3*n)) (r : cvqcPrivate1_Reports n)
    (p : FourOriginalLiveLeaf before → cvqcPrivate1_Key n) {S : Type*} (aux : S → ℂ) :
    let E := fourOriginalNodeLiveEmbedding hOrder
    let body := nativeFourMixedClearBody pattern V s (fun j => F.bad (E j)) (fun j => F.columns (E j)) q r
    let survivor := (distillationMixedKeySplit pattern (fun j => p (E j))).1
    let spectator (x : (FourOriginalUntouched before node → cvqcPrivate1_Word n) × S) :=
      (∏ l : FourOriginalUntouched before node, (wordPadMatrix (p l.val) *ᵥ F.columns l.val) (x.1 l)) * aux x.2
    (F.advance hOrder q r).padded (fourOriginalKeyCut hOrder pattern p).1 aux =
      rootPad survivor (fun x : cvqcPrivate1_Word n × ((FourOriginalUntouched before node → cvqcPrivate1_Word n) × S) => body x.1 * spectator x.2) ∘
        nativeFourLiveCoordinates (fourOriginalAfterWords hOrder n) := by
  intro E body survivor spectator
  let A := fourOriginalAfterSplit hOrder
  let columns := (F.advance hOrder q r).columns
  let keys := (fourOriginalKeyCut hOrder pattern p).1
  have hc₀ : columns (A (.inl ())) = body := by
    unfold columns advance
    change Sum.elim (fun _ => body) (fun u => F.columns u.val) (A.symm (A (.inl ()))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hc₁ (u : FourOriginalUntouched before node) : columns (A (.inr u)) = F.columns u.val := by
    unfold columns advance
    change Sum.elim (fun _ => body) (fun u => F.columns u.val) (A.symm (A (.inr u))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hp₀ : keys (A (.inl ())) = survivor := by
    have h := fourOriginalKeyCut_at hOrder pattern p (A (.inl ()))
    change keys (A (.inl ())) = if node.childLeaf 0 = node.childLeaf 0 then survivor else _ at h
    exact h.trans (if_pos rfl)
  have hp₁ (u : FourOriginalUntouched before node) : keys (A (.inr u)) = p u.val := by
    have h := fourOriginalKeyCut_at hOrder pattern p (A (.inr u))
    change keys (A (.inr u)) = if node.childLeaf 0 = u.val.val then survivor else p u.val at h
    rw [if_neg (fun he => u.property ⟨0,he⟩)] at h
    exact h
  funext ⟨x,a⟩
  change (∏ l, (wordPadMatrix (keys l) *ᵥ columns l) (x l)) * aux a = _
  rw [cvqcPrivate1_after_prod hOrder]
  change (wordPadMatrix (keys (A (.inl ()))) *ᵥ columns (A (.inl ()))) (x (A (.inl ()))) *
    (∏ u, (wordPadMatrix (keys (A (.inr u))) *ᵥ columns (A (.inr u))) (x (A (.inr u)))) * aux a = _
  rw [hp₀,hc₀]
  simp_rw [hp₁,hc₁]
  change (wordPadMatrix survivor *ᵥ body) (x (A (.inl ()))) * _ * _ =
    rootPad survivor (fun y => body y.1 * spectator y.2) (x (A (.inl ())),fun u => x (A (.inr u)),a)
  rw [wordPadMatrix_apply]
  simp only [rootPad,spectator,mul_assoc]

end FourOriginalClearFrontier

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalFrontierTwirl


set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000

namespace QSampVerif.Distillation.FourOriginalClearFrontier

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

private abbrev cvqcPrivate2_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate2_Key (m : ℕ) := cvqcPrivate2_Word m × cvqcPrivate2_Word m
private abbrev cvqcPrivate2_Reports (n : ℕ) := Fin 3 → cvqcPrivate2_Word n

variable {depth n ambient : ℕ} {pattern : Fin n → Bool} {V : AddSubgroup (cvqcPrivate2_Word n)} {s : ℂ}
    {before after : List (FourTreeNode depth)} {node : FourTreeNode depth}

def supportedCSSReport (V : AddSubgroup (cvqcPrivate2_Word n)) (r : cvqcPrivate2_Reports n) : Prop :=
  r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V

noncomputable instance (V : AddSubgroup (cvqcPrivate2_Word n)) (r : cvqcPrivate2_Reports n) : Decidable (supportedCSSReport V r) :=
  inferInstanceAs (Decidable (r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V))

/-- The accepted native Four step consumes exactly its fresh original
pad. The incoming and outgoing bank are in their literal chronological
charts, with all untouched live ciphertexts under their same pads. -/
theorem padded_accepted_twirl (F : FourOriginalClearFrontier pattern V s before) (hs : s ≠ 0)
    (hOrder : fourTreeNodeOrder depth = before ++ node::after)
    {S : Type*} [Fintype S] [DecidableEq S] (aux : S → ℂ)
    (live : FourOriginalLiveLeaf (before ++ [node]) → cvqcPrivate2_Key n)
    (step : RoundStep ambient) (select : Qubits step.outW.length → cvqcPrivate2_Word (3*n)) (msg : Str)
    (raw : Qubits step.outW.length)
    (G : Matrix (Qubits ambient) ((FourOriginalLiveLeaf before → cvqcPrivate2_Word n) × S) ℂ) :
    let E := fourOriginalNodeLiveEmbedding hOrder
    let K := fourOriginalKeyCut hOrder pattern
    let next q := nativeFourLiveResponse (fourOriginalBeforeWords hOrder n) (fourOriginalAfterWords hOrder n)
      pattern step select msg G (fun j => F.bad (E j)) raw q
    (Fintype.card (cvqcPrivate2_Key (3*n)) : ℂ)⁻¹ • (∑ pad : cvqcPrivate2_Key (3*n),
      if supportedCSSReport V (trapBlock (select raw+pad.1)) then
        amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ F.padded (K.symm (live,pad)) aux))
      else 0) =
    ∑ q : cvqcPrivate2_Key (3*n), ∑ r : cvqcPrivate2_Reports n, if supportedCSSReport V r then
      amplitudeDensity (next q *ᵥ (F.advance hOrder q r).padded live aux)
      else 0 := by
  intro E K next
  let A := fourOriginalAfterSplit hOrder
  let W := fourOriginalBeforeWords hOrder n
  let J := fourOriginalAfterWords hOrder n
  let child := fun j => F.columns (E j)
  let bad := fun j => F.bad (E j)
  let p := live (A (.inl ()))
  let spectator (x : (FourOriginalUntouched before node → cvqcPrivate2_Word n) × S) :=
    (∏ l : FourOriginalUntouched before node, (wordPadMatrix (live (A (.inr l))) *ᵥ F.columns l.val) (x.1 l)) * aux x.2
  let orig (pad : cvqcPrivate2_Key (3*n)) := K.symm (live,pad)
  have hAt (pad : cvqcPrivate2_Key (3*n)) : K (orig pad) = (live,pad) := K.apply_symm_apply _
  have hLive (pad : cvqcPrivate2_Key (3*n)) : (K (orig pad)).1 = live := congrArg Prod.fst (hAt pad)
  have hPad (pad : cvqcPrivate2_Key (3*n)) : (distillationMixedKeySplit pattern (fun j => orig pad (E j))).1 = p := by
    have h := fourOriginalKeyCut_at hOrder pattern (orig pad) (A (.inl ()))
    change (K (orig pad)).1 (A (.inl ())) = if node.childLeaf 0 = node.childLeaf 0 then _ else _ at h
    rw [if_pos rfl,hLive pad] at h
    exact h.symm
  have hSide (pad : cvqcPrivate2_Key (3*n)) (u : FourOriginalUntouched before node) : orig pad u.val = live (A (.inr u)) := by
    have h := fourOriginalKeyCut_at hOrder pattern (orig pad) (A (.inr u))
    change (K (orig pad)).1 (A (.inr u)) = if node.childLeaf 0 = u.val.val then _ else orig pad u.val at h
    rw [if_neg (fun e => u.property ⟨0,e⟩),hLive pad] at h
    exact h.symm
  have hSplit (pad : cvqcPrivate2_Key (3*n)) : (distillationMixedKeySplit pattern (fun j => orig pad (E j))) = (p,pad) := by
    refine Prod.ext (hPad pad) ?_
    have h := fourOriginalKeyCut_consumed hOrder pattern (orig pad)
    change (K (orig pad)).2 = _ at h
    exact h.symm.trans (congrArg Prod.snd (hAt pad))
  let clearSeed (pad : cvqcPrivate2_Key (3*n)) :=
    let ks := (distillationMixedKeySplit pattern).symm (p,pad)
    commonNodePhysicalSeed child spectator ((fun j => (ks j).1),(fun j => (ks j).2)) ∘ nativeFourLiveCoordinates W
  have hSeed (pad : cvqcPrivate2_Key (3*n)) : F.padded (orig pad) aux = clearSeed pad := by
    have h := F.padded_before hOrder (orig pad) aux
    dsimp only at h
    have hKeys : (fun j => orig pad (E j)) = (distillationMixedKeySplit pattern).symm (p,pad) := by
      rw [← hSplit pad,Equiv.symm_apply_apply]
    have hSpectator : (fun x : (FourOriginalUntouched before node → cvqcPrivate2_Word n) × S =>
        (∏ l : FourOriginalUntouched before node, (wordPadMatrix (orig pad l.val) *ᵥ F.columns l.val) (x.1 l)) * aux x.2) =
        spectator := by
      funext x
      simp only [hSide,spectator]
    rw [hSpectator] at h
    change F.padded (orig pad) aux = commonNodePhysicalSeed child spectator
      ((fun j => (orig pad (E j)).1),(fun j => (orig pad (E j)).2)) ∘ nativeFourLiveCoordinates W at h
    have hPair := congrArg (fun ks : Fin 4 → cvqcPrivate2_Key n => ((fun j => (ks j).1),(fun j => (ks j).2))) hKeys
    rw [hPair] at h
    exact h
  have hOut (q : cvqcPrivate2_Key (3*n)) (r : cvqcPrivate2_Reports n) : (F.advance hOrder q r).padded live aux =
      rootPad p (fun x : cvqcPrivate2_Word n × ((FourOriginalUntouched before node → cvqcPrivate2_Word n) × S) =>
        nativeFourMixedClearBody pattern V s bad child q r x.1 * spectator x.2) ∘ nativeFourLiveCoordinates J := by
    have h := F.padded_after hOrder q r (orig 0) aux
    dsimp only at h
    change (F.advance hOrder q r).padded (K (orig 0)).1 aux = _ at h
    rw [hLive 0,hPad 0] at h
    simp only [hSide] at h
    exact h
  have hSeed' (pad : cvqcPrivate2_Key (3*n)) : F.padded (K.symm (live,pad)) aux = clearSeed pad := hSeed pad
  simp only [hSeed',hOut]
  have h := nativeFourLiveResponse_physical_twirl W J pattern step select msg raw G V s hs
    bad child spectator p (F.children_clean hOrder)
  dsimp only at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply congrArg (_ • ·)
    apply Finset.sum_congr rfl
    intro pad _
    let r := trapBlock (select raw+pad.1)
    by_cases hv : supportedCSSReport V r
    · have hv' : r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V := hv
      rw [if_pos hv,if_pos hv']
    · have hv' : ¬ (r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V) := hv
      rw [if_neg hv,if_neg hv']
  · apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro r _
    by_cases hv : supportedCSSReport V r
    · have hv' : r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V := hv
      rw [if_pos hv,if_pos hv']
    · have hv' : ¬ (r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V) := hv
      rw [if_neg hv,if_neg hv']

end QSampVerif.Distillation.FourOriginalClearFrontier

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalFixedRawPath


set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 11500

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open FourOriginalClearFrontier
open scoped Matrix Classical

private abbrev cvqcPrivate3_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate3_Key (m : ℕ) := cvqcPrivate3_Word m × cvqcPrivate3_Word m
private abbrev cvqcPrivate3_Reports (n : ℕ) := Fin 3 → cvqcPrivate3_Word n
private abbrev cvqcPrivate3_Order (d : ℕ) := fourTreeNodeOrder d
private abbrev cvqcPrivate3_Prefix (d k : ℕ) := (cvqcPrivate3_Order d).take k
private abbrev cvqcPrivate3_Clear {n : ℕ} (pattern : Fin n → Bool) (V : AddSubgroup (cvqcPrivate3_Word n)) (s : ℂ) (d k : ℕ) :=
  FourOriginalClearFrontier pattern V s (cvqcPrivate3_Prefix d k)

def fourReportWordEquiv (n : ℕ) : cvqcPrivate3_Word (3*n) ≃ cvqcPrivate3_Reports n where
  toFun := trapBlock
  invFun := trapJoin
  left_inv x := by
    funext i
    change x ((finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)) (finProdFinEquiv.symm i)) = x i
    rw [Equiv.apply_symm_apply]
  right_inv x := funext (trapBlock_trapJoin x)

private def cvqcPrivate3_fourOriginalRelabel {d : ℕ} {a b : List (FourTreeNode d)} (h : a = b) (B : Type*) :
    (FourOriginalLiveLeaf a → B) ≃ (FourOriginalLiveLeaf b → B) :=
  Equiv.arrowCongr (Equiv.cast (congrArg (fun t => FourOriginalLiveLeaf t) h)) (Equiv.refl B)

private noncomputable def cvqcPrivate3_fourOriginalKeySuffix {d n : ℕ} (pattern : Fin n → Bool)
    (finish : ∀ k, FourOriginalTreeKeys d n k) :
    (k h : ℕ) → FutureUseMasks (fun _ => 3*n) k h → FourOriginalTreeKeys d n k
  | k,0,_ => finish k
  | k,h+1,(p,tail) => if hx : k < (cvqcPrivate3_Order d).length then
      (fourOriginalKeyAtCut pattern k hx).symm (cvqcPrivate3_fourOriginalKeySuffix pattern finish (k+1) h tail,p)
    else fun _ => (0,0)

noncomputable def fourOriginalClearAdvance {d n : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (cvqcPrivate3_Word n)) (s : ℂ) (k : ℕ) (F : cvqcPrivate3_Clear pattern V s d k) (q : cvqcPrivate3_Key (3*n)) (y : cvqcPrivate3_Word (3*n)) :
    cvqcPrivate3_Clear pattern V s d (k+1) :=
  if hk : k < (cvqcPrivate3_Order d).length then
    let eq := (List.take_succ_eq_append_getElem hk).symm
    cast (congrArg (FourOriginalClearFrontier pattern V s) eq) (F.advance (fourOriginalTree_prefix hk) q (trapBlock y))
  else ⟨fun _ => 0,fun _ => true,by simp⟩

noncomputable def fourOriginalFixedRawResidual {ambient d n : ℕ} (pattern : Fin n → Bool)
    {V : AddSubgroup (cvqcPrivate3_Word n)} {s : ℂ} {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → cvqcPrivate3_Word (3*n))
    (k : ℕ) (G : Matrix (Qubits ambient) (FourOriginalTreeWords d n k × S) ℂ)
    (F : cvqcPrivate3_Clear pattern V s d k) (q : cvqcPrivate3_Key (3*n)) : Matrix (Qubits ambient) (FourOriginalTreeWords d n (k+1) × S) ℂ :=
  if hk : k < (cvqcPrivate3_Order d).length then
    let hOrder := fourOriginalTree_prefix hk
    let e := cvqcPrivate3_fourOriginalRelabel (List.take_succ_eq_append_getElem hk) (cvqcPrivate3_Word n)
    nativeFourLiveResponse (fourOriginalBeforeWords hOrder n) (e.trans (fourOriginalAfterWords hOrder n))
      pattern (step k) (select k) (msg k) G (fun j => F.bad (fourOriginalNodeLiveEmbedding hOrder j)) (raw k) q
  else 0

/-- For the same physical raw and Pauli labels, the carried ciphertext
has no dependence on the hidden CSS code or clear report refinements. -/
theorem fourOriginalFixedRawResidual_eq_of_bad {ambient d n : ℕ} (pattern : Fin n → Bool)
    {V V' : AddSubgroup (cvqcPrivate3_Word n)} {s s' : ℂ} {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → cvqcPrivate3_Word (3*n))
    (k : ℕ) (G : Matrix (Qubits ambient) (FourOriginalTreeWords d n k × S) ℂ)
    (F : cvqcPrivate3_Clear pattern V s d k) (F' : cvqcPrivate3_Clear pattern V' s' d k) (q : cvqcPrivate3_Key (3*n)) (hBad : F.bad = F'.bad) :
    fourOriginalFixedRawResidual pattern step msg raw select k G F q =
      fourOriginalFixedRawResidual pattern step msg raw select k G F' q := by
  unfold fourOriginalFixedRawResidual
  split
  · simp only [hBad]
  · rfl

private theorem cvqcPrivate3_fourOriginalClearBad_cast {d n : ℕ} {pattern : Fin n → Bool} {V : AddSubgroup (cvqcPrivate3_Word n)} {s : ℂ}
    {a b : List (FourTreeNode d)} (e : a = b) (F : FourOriginalClearFrontier pattern V s a) :
    (cast (congrArg (FourOriginalClearFrontier pattern V s) e) F).bad =
      cvqcPrivate3_fourOriginalRelabel e Bool F.bad := by
  subst b
  rfl

/-- The support trajectory is determined by the original low-support
component, independently of all chosen private clear or measured rows. -/
theorem fourOriginalClearAdvance_bad_eq {d n : ℕ} (pattern : Fin n → Bool)
    {V V' : AddSubgroup (cvqcPrivate3_Word n)} {s s' : ℂ} (k : ℕ)
    (F : cvqcPrivate3_Clear pattern V s d k) (F' : cvqcPrivate3_Clear pattern V' s' d k)
    (q q' : cvqcPrivate3_Key (3*n)) (y y' : cvqcPrivate3_Word (3*n)) (hBad : F.bad = F'.bad) :
    (fourOriginalClearAdvance pattern V s k F q y).bad = (fourOriginalClearAdvance pattern V' s' k F' q' y').bad := by
  unfold fourOriginalClearAdvance
  split
  · rename_i hk
    let e := (List.take_succ_eq_append_getElem hk).symm
    let hOrder := fourOriginalTree_prefix hk
    have h := advance_bad_eq F F' hOrder q q' (trapBlock y) (trapBlock y') hBad
    exact (cvqcPrivate3_fourOriginalClearBad_cast e _).trans
      ((congrArg (cvqcPrivate3_fourOriginalRelabel e Bool) h).trans (cvqcPrivate3_fourOriginalClearBad_cast e _).symm)
  · rfl

private theorem cvqcPrivate3_fourOriginalPaddedCut_cast {ambient d n : ℕ} {pattern : Fin n → Bool}
    {V : AddSubgroup (cvqcPrivate3_Word n)} {s : ℂ} (hs : s ≠ 0) {before after last : List (FourTreeNode d)} {node : FourTreeNode d}
    (hOrder : cvqcPrivate3_Order d = before ++ node::after) (hEq : last = before ++ [node])
    {S : Type*} [Fintype S] [DecidableEq S] (aux : S → ℂ) (F : FourOriginalClearFrontier pattern V s before)
    (live : FourOriginalLiveLeaf last → cvqcPrivate3_Key n) (step : RoundStep ambient)
    (select : Qubits step.outW.length → cvqcPrivate3_Word (3*n)) (msg : Str) (raw : Qubits step.outW.length)
    (G : Matrix (Qubits ambient) ((FourOriginalLiveLeaf before → cvqcPrivate3_Word n) × S) ℂ) :
    let cut := (fourOriginalKeyCut hOrder pattern).trans ((cvqcPrivate3_fourOriginalRelabel hEq.symm (cvqcPrivate3_Key n)).prodCongr (Equiv.refl _))
    let next q := nativeFourLiveResponse (fourOriginalBeforeWords hOrder n)
      ((cvqcPrivate3_fourOriginalRelabel hEq (cvqcPrivate3_Word n)).trans (fourOriginalAfterWords hOrder n))
      pattern step select msg G (fun j => F.bad (fourOriginalNodeLiveEmbedding hOrder j)) raw q
    let advance (q : cvqcPrivate3_Key (3*n)) (r : cvqcPrivate3_Reports n) :=
      cast (congrArg (FourOriginalClearFrontier pattern V s) hEq.symm) (F.advance hOrder q r)
    (Fintype.card (cvqcPrivate3_Key (3*n)) : ℂ)⁻¹ • (∑ pad : cvqcPrivate3_Key (3*n),
      if supportedCSSReport V (trapBlock (select raw+pad.1)) then
        amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ F.padded (cut.symm (live,pad)) aux)) else 0) =
    ∑ q : cvqcPrivate3_Key (3*n), ∑ r : cvqcPrivate3_Reports n,
      if supportedCSSReport V r then amplitudeDensity (next q *ᵥ (advance q r).padded live aux) else 0 := by
  subst last
  exact F.padded_accepted_twirl hs hOrder aux live step select msg raw G

/-- Peel one measured key on the exact local cut of an original Four
job, leaving the complete spectator and original raw response fixed. -/
theorem nativeFourOriginalFixedRawCut_eq {ambient d n : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (cvqcPrivate3_Word n)) (s : ℂ) (hs : s ≠ 0) {S : Type*} [Fintype S] [DecidableEq S] (aux : S → ℂ)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → cvqcPrivate3_Word (3*n))
    (k : ℕ) (hk : k < (cvqcPrivate3_Order d).length) (F : cvqcPrivate3_Clear pattern V s d k)
    (G : Matrix (Qubits ambient) (FourOriginalTreeWords d n k × S) ℂ) (live : FourOriginalTreeKeys d n (k+1)) :
    (Fintype.card (cvqcPrivate3_Key (3*n)) : ℂ)⁻¹ • (∑ pad : cvqcPrivate3_Key (3*n),
      if supportedCSSReport V (trapBlock (select k (raw k)+pad.1)) then
        amplitudeDensity (answerOperator (step k) (msg k) (raw k) *ᵥ
          (G *ᵥ F.padded ((fourOriginalKeyAtCut pattern k hk).symm (live,pad)) aux)) else 0) =
    ∑ q : cvqcPrivate3_Key (3*n), ∑ y : cvqcPrivate3_Word (3*n), if supportedCSSReport V (trapBlock y) then
      amplitudeDensity (fourOriginalFixedRawResidual pattern step msg raw select k G F q *ᵥ
        (fourOriginalClearAdvance pattern V s k F q y).padded live aux) else 0 := by
  let e := List.take_succ_eq_append_getElem hk
  have h := cvqcPrivate3_fourOriginalPaddedCut_cast hs (fourOriginalTree_prefix hk) e aux F live (step k)
    (select k) (msg k) (raw k) G
  dsimp only at h
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro q _
  rw [← (fourReportWordEquiv n).sum_comp]
  simp only [fourReportWordEquiv,Equiv.coe_fn_mk,fourOriginalFixedRawResidual,fourOriginalClearAdvance,dif_pos hk]
  rfl

/-- The original local residual spends the entire joint reference over
all raw replies and their Pauli labels, without observing the other words. -/
theorem fourOriginalFixedRawResidual_reference {ambient d n : ℕ} (pattern : Fin n → Bool)
    {V : AddSubgroup (cvqcPrivate3_Word n)} {s : ℂ} {S : Type*} [Fintype S] [DecidableEq S]
    (step : RoundStep ambient) (msg : Str) (select : Qubits step.outW.length → cvqcPrivate3_Word (3*n))
    (k : ℕ) (hk : k < (cvqcPrivate3_Order d).length) (F : cvqcPrivate3_Clear pattern V s d k)
    (G : Matrix (Qubits ambient) (FourOriginalTreeWords d n k × S) ℂ) (Ω : Matrix S S ℂ) :
    (∑ raw : Qubits step.outW.length, ∑ q : cvqcPrivate3_Key (3*n), refMass (liveReference (FourOriginalTreeWords d n (k+1)) Ω)
      (fourOriginalFixedRawResidual pattern (fun _ => step) (fun _ => msg) (fun _ => raw) (fun _ => select) k G F q)) =
      refMass (liveReference (FourOriginalTreeWords d n k) Ω) G := by
  simp only [fourOriginalFixedRawResidual,dif_pos hk]
  exact nativeFourLiveResponse_reference _ _ pattern step select msg G _ Ω

/-- Peel the original independent pad tape in the complete native Four
clock. The exact plaintext and ciphertext frontiers at every cut are the
retained physical words of the original bottom-up schedule. -/
theorem nativeFourOriginalFixedRawPath_eq {ambient d n : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (cvqcPrivate3_Word n)) (s : ℂ) (hs : s ≠ 0) {S : Type*} [Fintype S] [DecidableEq S] (aux : S → ℂ)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → cvqcPrivate3_Word (3*n))
    (ready : ℕ → Bool) (finish : ∀ k, FourOriginalTreeKeys d n k)
    (k h : ℕ) (hk : k+h ≤ (cvqcPrivate3_Order d).length)
    (G : Matrix (Qubits ambient) (FourOriginalTreeWords d n k × S) ℂ) (F : cvqcPrivate3_Clear pattern V s d k) :
    let m := fun _ => 3*n
    let accept (j : ℕ) := if ready j then Finset.univ.filter (fun y : cvqcPrivate3_Word (3*n) => supportedCSSReport V (trapBlock y)) else ∅
    let key := cvqcPrivate3_fourOriginalKeySuffix pattern finish
    let seed (j t : ℕ) (tape : FutureUseMasks m j t) (ψ : cvqcPrivate3_Clear pattern V s d j) := ψ.padded (key j t tape) aux
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ •
      (∑ tape : FutureUseMasks m k h, nativePacketPhysicalSuffix m step msg raw select accept k h tape
        (amplitudeDensity (G *ᵥ seed k h tape F))) =
    nativeFourFramedSuffix m accept (fourOriginalFixedRawResidual pattern step msg raw select)
      (fourOriginalClearAdvance pattern V s) (fun j => seed j 0 ()) k h G F := by
  intro m accept key seed
  apply nativeFourFramedSuffix_eq_original m step msg raw select accept _ _ seed (cvqcPrivate3_Order d).length _ k h hk G F
  intro j t hFit tail K ψ
  have hj : j < (cvqcPrivate3_Order d).length := by omega
  let hOrder := fourOriginalTree_prefix hj
  let hList := List.take_succ_eq_append_getElem hj
  let p := cvqcPrivate3_fourOriginalKeySuffix pattern finish (j+1) t tail
  cases hReady : ready j with
  | false =>
    have hEmpty : accept j = ∅ := by simp [accept,hReady]
    simp only [hEmpty,Finset.notMem_empty,if_false,Finset.sum_const_zero,smul_zero,Finset.sum_empty]
  | true =>
    have hAccept (y : cvqcPrivate3_Word (3*n)) : y ∈ accept j ↔ supportedCSSReport V (trapBlock y) := by
      simp only [accept,hReady,if_true,Finset.mem_filter,Finset.mem_univ,true_and]
    have hCut := cvqcPrivate3_fourOriginalPaddedCut_cast hs hOrder hList aux ψ p (step j) (select j) (msg j) (raw j) K
    dsimp only at hCut
    have hSeed (pad : cvqcPrivate3_Key (3*n)) : seed j (t+1) (pad,tail) ψ =
        ψ.padded ((fourOriginalKeyAtCut pattern j hj).symm (p,pad)) aux := by
      change ψ.padded (cvqcPrivate3_fourOriginalKeySuffix pattern finish j (t+1) (pad,tail)) aux = _
      rw [cvqcPrivate3_fourOriginalKeySuffix, dif_pos hj]
    simp only [hSeed]
    unfold fourOriginalKeyAtCut
    refine Eq.trans ?_ (hCut.trans ?_)
    · apply congrArg (_ • ·)
      apply Finset.sum_congr rfl
      intro pad _
      split
      · rename_i hv
        have hV := (hAccept _).mp hv
        rw [if_pos hV]
        rfl
      · rename_i hv
        have hV := mt (hAccept _).mpr hv
        rw [if_neg hV]
    · apply Finset.sum_congr rfl
      intro q _
      rw [← Equiv.sum_comp (fourReportWordEquiv n)]
      have hFilter : accept j = Finset.univ.filter (fun y : cvqcPrivate3_Word (3*n) => supportedCSSReport V (trapBlock y)) := by
        ext y
        simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hAccept y
      rw [hFilter,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      split
      · rename_i hv
        have hV : supportedCSSReport V (trapBlock y) := hv
        rw [if_pos hV]
        simp only [fourOriginalFixedRawResidual,fourOriginalClearAdvance,dif_pos hj,seed,key,p,fourReportWordEquiv]
        try rfl
      · rename_i hv
        have hV : ¬ supportedCSSReport V (trapBlock y) := hv
        rw [if_neg hV]

private def cvqcPrivate3_fourOriginalMasksOf {n : ℕ} (q : ℕ → cvqcPrivate3_Key (3*n)) :
    (k h : ℕ) → FutureUseMasks (fun _ => 3*n) k h
  | _,0 => ()
  | k,h+1 => (q k,cvqcPrivate3_fourOriginalMasksOf q (k+1) h)

private theorem cvqcPrivate3_fourOriginalMasksOf_table {n : ℕ} (q : ℕ → cvqcPrivate3_Key (3*n)) (k h : ℕ) :
    cvqcPrivate3_fourOriginalMasksOf q k h = futureUseMasksEquiv (fun _ => 3*n) k h (fun i => q (k+i.val)) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    change (q k,cvqcPrivate3_fourOriginalMasksOf q (k+1) h) = (q k,futureUseMasksEquiv (fun _ => 3*n) (k+1) h _)
    refine Prod.ext ?_ ?_
    · rfl
    rw [ih]
    apply congrArg (fun table : Fin h → cvqcPrivate3_Key (3*n) => futureUseMasksEquiv (fun _ => 3*n) (k+1) h table)
    funext i
    change q (k+1+i.val) = q (k+i.succ.val)
    exact congrArg q (by simp only [Fin.val_succ]; omega)

private theorem cvqcPrivate3_fourOriginalKeyTape_step {d n : ℕ} (pattern : Fin n → Bool) (old : FourOriginalTreeKeys d n 0)
    (k : ℕ) (hk : k < (cvqcPrivate3_Order d).length) :
    fourOriginalKeyAtCut pattern k hk (fourOriginalKeyTape pattern k hk.le old).1 =
      ((fourOriginalKeyTape pattern (k+1) (Nat.succ_le_of_lt hk) old).1,
        (fourOriginalKeyTape pattern (k+1) (Nat.succ_le_of_lt hk) old).2 (Fin.last k)) := by
  refine Prod.ext ?_ ?_
  · rfl
  change (fourOriginalKeyAtCut pattern k hk (fourOriginalKeyTape pattern k hk.le old).1).2 =
    Fin.snoc (α := fun _ => cvqcPrivate3_Key (3*n)) (fourOriginalKeyTape pattern k hk.le old).2
      (fourOriginalKeyAtCut pattern k hk (fourOriginalKeyTape pattern k hk.le old).1).2 (Fin.last k)
  rw [Fin.snoc_last]

/-- Reconstruct each earlier original live key table from the actual
retained terminal keys and the same consumed pad word at each native cut. -/
private theorem cvqcPrivate3_fourOriginalKeySuffix_reconstruct {d n : ℕ} (pattern : Fin n → Bool)
    (old : FourOriginalTreeKeys d n 0) (finish : ∀ k, FourOriginalTreeKeys d n k) (q : ℕ → cvqcPrivate3_Key (3*n))
    (hSpent : ∀ j (hj : j < (cvqcPrivate3_Order d).length),
      q j = (fourOriginalKeyTape pattern (j+1) (Nat.succ_le_of_lt hj) old).2 (Fin.last j))
    (k h : ℕ) (hk : k+h ≤ (cvqcPrivate3_Order d).length)
    (hFinish : finish (k+h) = (fourOriginalKeyTape pattern (k+h) hk old).1) :
    cvqcPrivate3_fourOriginalKeySuffix pattern finish k h (cvqcPrivate3_fourOriginalMasksOf q k h) =
      (fourOriginalKeyTape pattern k (by omega : k ≤ (cvqcPrivate3_Order d).length) old).1 := by
  induction h generalizing k with
  | zero => exact hFinish
  | succ h ih =>
    have hi : k < (cvqcPrivate3_Order d).length := by omega
    have he : k+1+h = k+(h+1) := by omega
    have hNext : k+1+h ≤ (cvqcPrivate3_Order d).length := he.symm ▸ hk
    have hTerm : finish (k+1+h) = (fourOriginalKeyTape pattern (k+1+h) hNext old).1 := by
      exact (show ∀ u (hu : u ≤ (cvqcPrivate3_Order d).length), u = k+(h+1) →
          finish u = (fourOriginalKeyTape pattern u hu old).1 from fun u hu eq => by subst u; exact hFinish) _ _ he
    change cvqcPrivate3_fourOriginalKeySuffix pattern finish k (h+1) (q k,cvqcPrivate3_fourOriginalMasksOf q (k+1) h) = _
    rw [cvqcPrivate3_fourOriginalKeySuffix,dif_pos hi,ih (k+1) hNext hTerm,hSpent k hi,
      ← cvqcPrivate3_fourOriginalKeyTape_step pattern old k hi,Equiv.symm_apply_apply]

private noncomputable def cvqcPrivate3_fourOriginalTerminalKeyEquiv (d n : ℕ) : FourOriginalTreeKeys d n (cvqcPrivate3_Order d).length ≃ cvqcPrivate3_Key n :=
  let root : FourOriginalLiveLeaf (cvqcPrivate3_Prefix d (cvqcPrivate3_Order d).length) ≃ Unit :=
    (Equiv.cast (congrArg (fun t => FourOriginalLiveLeaf t) (List.take_length (l := cvqcPrivate3_Order d)))).trans
      (fourOriginalLiveLeaf_done d)
  (Equiv.arrowCongr root (Equiv.refl (cvqcPrivate3_Key n))).trans (Equiv.funUnique Unit (cvqcPrivate3_Key n))

/-- The initial original leaf key table is exactly one retained physical
root pad and a uniform chronological table of consumed pads. -/
noncomputable def fourOriginalChronologicalKeyEquiv {d n : ℕ} (pattern : Fin n → Bool) :
    FourOriginalTreeKeys d n 0 ≃ cvqcPrivate3_Key n × FutureUseMasks (fun _ => 3*n) 0 (cvqcPrivate3_Order d).length :=
  (fourOriginalKeyTape pattern (cvqcPrivate3_Order d).length le_rfl).trans
    ((cvqcPrivate3_fourOriginalTerminalKeyEquiv d n).prodCongr (futureUseMasksEquiv (fun _ => 3*n) 0 (cvqcPrivate3_Order d).length))

private theorem cvqcPrivate3_fourOriginalChronologicalKeyEquiv_inverse {d n : ℕ} (pattern : Fin n → Bool)
    (root : cvqcPrivate3_Key n) (tape : FutureUseMasks (fun _ => 3*n) 0 (cvqcPrivate3_Order d).length) :
    cvqcPrivate3_fourOriginalKeySuffix pattern (d := d) (fun _ _ => root) 0 (cvqcPrivate3_Order d).length tape =
      (fourOriginalChronologicalKeyEquiv pattern).symm (root,tape) := by
  let N := (cvqcPrivate3_Order d).length
  let E := fourOriginalChronologicalKeyEquiv (d := d) pattern
  let old := E.symm (root,tape)
  let table := (futureUseMasksEquiv (fun _ => 3*n) 0 N).symm tape
  let q (j : ℕ) := if h : j < N then table ⟨j,h⟩ else 0
  let finish : ∀ k, FourOriginalTreeKeys d n k := fun _ _ => root
  have hE : E old = (root,tape) := E.apply_symm_apply _
  have hRoot : cvqcPrivate3_fourOriginalTerminalKeyEquiv d n (fourOriginalKeyTape pattern N le_rfl old).1 = root :=
    congrArg Prod.fst hE
  have hLast : finish N = (fourOriginalKeyTape pattern N le_rfl old).1 := by
    apply (cvqcPrivate3_fourOriginalTerminalKeyEquiv d n).injective
    exact hRoot.symm
  have hTape : (fourOriginalKeyTape pattern N le_rfl old).2 = table := by
    have hh : futureUseMasksEquiv (fun _ => 3*n) 0 N (fourOriginalKeyTape pattern N le_rfl old).2 = tape := congrArg Prod.snd hE
    exact (Equiv.symm_apply_apply _ _).symm.trans
      (congrArg (futureUseMasksEquiv (fun _ => 3*n) 0 N).symm hh)
  have hSpent (j : ℕ) (hj : j < N) :
      q j = (fourOriginalKeyTape pattern (j+1) (Nat.succ_le_of_lt hj) old).2 (Fin.last j) := by
    change (if h : j < N then table ⟨j,h⟩ else 0) = _
    rw [dif_pos hj,← hTape,fourOriginalKeyTape_spent pattern old N le_rfl ⟨j,hj⟩]
  have hMasks : cvqcPrivate3_fourOriginalMasksOf q 0 N = tape := by
    rw [cvqcPrivate3_fourOriginalMasksOf_table]
    have hp : (fun i : Fin N => q (0+i.val)) = table := by
      funext i
      simp only [q,Nat.zero_add,dif_pos i.isLt,Fin.eta]
    rw [hp,(futureUseMasksEquiv (fun _ => 3*n) 0 N).apply_symm_apply]
  change cvqcPrivate3_fourOriginalKeySuffix pattern finish 0 N tape = old
  rw [← hMasks]
  have hTerm (u : ℕ) (hu : u ≤ N) (he : u = N) : finish u = (fourOriginalKeyTape pattern u hu old).1 := by
    subst u
    exact hLast
  exact cvqcPrivate3_fourOriginalKeySuffix_reconstruct pattern old finish q hSpent 0 N (by omega) (hTerm _ _ (Nat.zero_add N))

/-- For each retained physical root key, averaging the literal original
leaf-key fiber gives the complete framed exclusive native Four replay.
The root key is still available to the original target controller. -/
theorem nativeFourOriginalFixedRootRawPath_eq {ambient d n : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (cvqcPrivate3_Word n)) (s : ℂ) (hs : s ≠ 0) {S : Type*} [Fintype S] [DecidableEq S] (aux : S → ℂ)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → cvqcPrivate3_Word (3*n)) (ready : ℕ → Bool) (root : cvqcPrivate3_Key n)
    (G : Matrix (Qubits ambient) (FourOriginalTreeWords d n 0 × S) ℂ) (F : cvqcPrivate3_Clear pattern V s d 0) :
    let m := fun _ => 3*n
    let N := (cvqcPrivate3_Order d).length
    let accept (j : ℕ) := if ready j then Finset.univ.filter (fun y : cvqcPrivate3_Word (3*n) => supportedCSSReport V (trapBlock y)) else ∅
    let E := fourOriginalChronologicalKeyEquiv (d := d) pattern
    (Fintype.card (FutureUseMasks m 0 N) : ℂ)⁻¹ • (∑ tape : FutureUseMasks m 0 N,
      nativePacketPhysicalSuffix m step msg raw select accept 0 N tape
        (amplitudeDensity (G *ᵥ F.padded (E.symm (root,tape)) aux))) =
    nativeFourFramedSuffix m accept (fourOriginalFixedRawResidual pattern step msg raw select)
      (fourOriginalClearAdvance pattern V s) (fun _ ψ => ψ.padded (fun _ => root) aux) 0 N G F := by
  intro m N accept E
  have h := nativeFourOriginalFixedRawPath_eq pattern V s hs aux step msg raw select ready
    (fun _ _ => root) 0 N (by omega) G F
  dsimp only at h
  refine Eq.trans ?_ h
  apply congrArg (_ • ·)
  apply Finset.sum_congr rfl
  intro tape _
  exact congrArg (fun key => nativePacketPhysicalSuffix m step msg raw select accept 0 N tape
    (amplitudeDensity (G *ᵥ F.padded key aux))) (cvqcPrivate3_fourOriginalChronologicalKeyEquiv_inverse pattern root tape).symm

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalRosterChart


set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

private abbrev cvqcPrivate4_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate4_LocalRounds (d : ℕ) := (fourTreeNodeOrder d).length

/-- Distinct-width jobs occupy consecutive blocks of the original Four
clock. Earlier roots and all later leaves remain on the live chart. -/
def fourOriginalRosterProgress {jobs : ℕ} (d k : ℕ) (j : Fin jobs) : ℕ :=
  min (cvqcPrivate4_LocalRounds d) (k-j.val*cvqcPrivate4_LocalRounds d)

theorem fourOriginalRosterProgress_end {jobs : ℕ} (d : ℕ) (j : Fin jobs) :
    fourOriginalRosterProgress d (jobs*cvqcPrivate4_LocalRounds d) j = cvqcPrivate4_LocalRounds d := by
  unfold fourOriginalRosterProgress
  have h := Nat.mul_le_mul_right (cvqcPrivate4_LocalRounds d) (Nat.succ_le_of_lt j.isLt)
  rw [Nat.succ_mul] at h
  exact Nat.min_eq_left (by omega)

private theorem cvqcPrivate4_fourOriginalRosterRounds_pos {jobs d k : ℕ} (h : k < jobs*cvqcPrivate4_LocalRounds d) :
    0 < cvqcPrivate4_LocalRounds d := by
  by_contra! hm
  have hz : cvqcPrivate4_LocalRounds d = 0 := Nat.eq_zero_of_le_zero hm
  simp [hz] at h

/-- The actual native total window selects one Four job at each round. -/
def fourOriginalRosterJob {jobs d k : ℕ} (h : k < jobs*cvqcPrivate4_LocalRounds d) : Fin jobs :=
  ⟨k/cvqcPrivate4_LocalRounds d,(Nat.div_lt_iff_lt_mul (cvqcPrivate4_fourOriginalRosterRounds_pos h)).2 h⟩

theorem fourOriginalRosterProgress_current {jobs d k : ℕ} (h : k < jobs*cvqcPrivate4_LocalRounds d) :
    fourOriginalRosterProgress d k (fourOriginalRosterJob h) = k%cvqcPrivate4_LocalRounds d := by
  have ht := cvqcPrivate4_fourOriginalRosterRounds_pos h
  have hMod := Nat.mod_add_div k (cvqcPrivate4_LocalRounds d)
  rw [Nat.mul_comm (cvqcPrivate4_LocalRounds d)] at hMod
  have hLt := Nat.mod_lt k ht
  unfold fourOriginalRosterProgress
  change min (cvqcPrivate4_LocalRounds d) (k-k/cvqcPrivate4_LocalRounds d*cvqcPrivate4_LocalRounds d) = _
  rw [show k-k/cvqcPrivate4_LocalRounds d*cvqcPrivate4_LocalRounds d = k%cvqcPrivate4_LocalRounds d by omega,Nat.min_eq_right hLt.le]

theorem fourOriginalRosterProgress_next {jobs d k : ℕ} (h : k < jobs*cvqcPrivate4_LocalRounds d) :
    fourOriginalRosterProgress d (k+1) (fourOriginalRosterJob h) = k%cvqcPrivate4_LocalRounds d+1 := by
  have ht := cvqcPrivate4_fourOriginalRosterRounds_pos h
  have hMod := Nat.mod_add_div k (cvqcPrivate4_LocalRounds d)
  rw [Nat.mul_comm (cvqcPrivate4_LocalRounds d)] at hMod
  have hLt := Nat.mod_lt k ht
  unfold fourOriginalRosterProgress
  change min (cvqcPrivate4_LocalRounds d) (k+1-k/cvqcPrivate4_LocalRounds d*cvqcPrivate4_LocalRounds d) = _
  rw [show k+1-k/cvqcPrivate4_LocalRounds d*cvqcPrivate4_LocalRounds d = k%cvqcPrivate4_LocalRounds d+1 by omega,Nat.min_eq_right (by omega)]

theorem fourOriginalRosterProgress_away {jobs d k : ℕ} (h : k < jobs*cvqcPrivate4_LocalRounds d)
    (j : Fin jobs) (hj : j ≠ fourOriginalRosterJob h) :
    fourOriginalRosterProgress d (k+1) j = fourOriginalRosterProgress d k j := by
  have ht := cvqcPrivate4_fourOriginalRosterRounds_pos h
  have hQ := Nat.mod_add_div k (cvqcPrivate4_LocalRounds d)
  rw [Nat.mul_comm (cvqcPrivate4_LocalRounds d)] at hQ
  have hL := Nat.mod_lt k ht
  have hNe : j.val ≠ k/cvqcPrivate4_LocalRounds d := fun e => hj (Fin.ext e)
  rcases lt_or_gt_of_ne hNe with hl | hg
  · have hB := Nat.mul_le_mul_right (cvqcPrivate4_LocalRounds d) (Nat.succ_le_of_lt hl)
    rw [Nat.succ_mul] at hB
    have hBefore : cvqcPrivate4_LocalRounds d ≤ k-j.val*cvqcPrivate4_LocalRounds d := by omega
    have hAfter : cvqcPrivate4_LocalRounds d ≤ k+1-j.val*cvqcPrivate4_LocalRounds d := by omega
    change min (cvqcPrivate4_LocalRounds d) (k+1-j.val*cvqcPrivate4_LocalRounds d) = min (cvqcPrivate4_LocalRounds d) (k-j.val*cvqcPrivate4_LocalRounds d)
    rw [Nat.min_eq_left hBefore,Nat.min_eq_left hAfter]
  · have hB := Nat.mul_le_mul_right (cvqcPrivate4_LocalRounds d) (Nat.succ_le_of_lt hg)
    rw [Nat.succ_mul] at hB
    have hBefore : k ≤ j.val*cvqcPrivate4_LocalRounds d := by omega
    have hAfter : k+1 ≤ j.val*cvqcPrivate4_LocalRounds d := by omega
    change min (cvqcPrivate4_LocalRounds d) (k+1-j.val*cvqcPrivate4_LocalRounds d) = min (cvqcPrivate4_LocalRounds d) (k-j.val*cvqcPrivate4_LocalRounds d)
    rw [Nat.sub_eq_zero_of_le hBefore,Nat.sub_eq_zero_of_le hAfter]

/-- The exact physical live leaf words of all original Four jobs at the
same global native cut, with arbitrary word width for each job. -/
abbrev FourOriginalRosterWords {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) :=
  ∀ j : Fin jobs, FourOriginalTreeWords d (width j) (fourOriginalRosterProgress d k j)

noncomputable instance {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) :
    Fintype (FourOriginalRosterWords d width k) := Fintype.ofFinite _

theorem fourOriginalRosterNodeRange {jobs d k : ℕ} (h : k < jobs*cvqcPrivate4_LocalRounds d) :
    k%cvqcPrivate4_LocalRounds d < cvqcPrivate4_LocalRounds d :=
  Nat.mod_lt _ (cvqcPrivate4_fourOriginalRosterRounds_pos h)

private abbrev cvqcPrivate4_fourOriginalRosterPrefix {jobs d k : ℕ} (_h : k < jobs*cvqcPrivate4_LocalRounds d) :=
  (fourTreeNodeOrder d).take (k%cvqcPrivate4_LocalRounds d)

private abbrev cvqcPrivate4_fourOriginalRosterNode {jobs d k : ℕ} (h : k < jobs*cvqcPrivate4_LocalRounds d) : FourTreeNode d :=
  (fourTreeNodeOrder d)[k%cvqcPrivate4_LocalRounds d]'(fourOriginalRosterNodeRange h)

/-- The actual untouched words of the current job and all other jobs. -/
abbrev FourOriginalRosterSpectators {jobs d k : ℕ} (width : Fin jobs → ℕ) (h : k < jobs*cvqcPrivate4_LocalRounds d) :=
  (FourOriginalUntouched (cvqcPrivate4_fourOriginalRosterPrefix h) (cvqcPrivate4_fourOriginalRosterNode h) → cvqcPrivate4_Word (width (fourOriginalRosterJob h))) ×
    (∀ j : {i : Fin jobs // i ≠ fourOriginalRosterJob h}, FourOriginalTreeWords d (width j.val) (fourOriginalRosterProgress d k j.val))

/-- The original width and all untouched words match across each global
physical node in the mixed-width Four roster. -/
noncomputable def fourOriginalRosterBefore {jobs d k : ℕ} (width : Fin jobs → ℕ) (h : k < jobs*cvqcPrivate4_LocalRounds d) :
    FourOriginalRosterWords d width k ≃ (Fin 4 → cvqcPrivate4_Word (width (fourOriginalRosterJob h))) × FourOriginalRosterSpectators width h :=
  let i := fourOriginalRosterJob h
  let w := width i
  let focus := (Equiv.cast (congrArg (FourOriginalTreeWords d w) (fourOriginalRosterProgress_current h))).trans
    (fourOriginalBeforeWords (fourOriginalTree_prefix (fourOriginalRosterNodeRange h)) w)
  ((Equiv.piSplitAt i _).trans (focus.prodCongr (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)

/-- After the same node, its original first word and all spectators
occupy the actual next global physical chart. -/
noncomputable def fourOriginalRosterAfter {jobs d k : ℕ} (width : Fin jobs → ℕ) (h : k < jobs*cvqcPrivate4_LocalRounds d) :
    FourOriginalRosterWords d width (k+1) ≃ cvqcPrivate4_Word (width (fourOriginalRosterJob h)) × FourOriginalRosterSpectators width h :=
  let i := fourOriginalRosterJob h
  let w := width i
  let hNode := fourOriginalRosterNodeRange h
  let focus := ((Equiv.cast (congrArg (FourOriginalTreeWords d w) (fourOriginalRosterProgress_next h))).trans
    (Equiv.cast (congrArg (fun l => FourOriginalLiveLeaf l → cvqcPrivate4_Word w) (List.take_succ_eq_append_getElem hNode)))).trans
      (fourOriginalAfterWords (fourOriginalTree_prefix hNode) w)
  let ref := Equiv.piCongrRight (fun j : {x : Fin jobs // x ≠ i} =>
    Equiv.cast (congrArg (FourOriginalTreeWords d (width j.val)) (fourOriginalRosterProgress_away h j.val j.property)))
  ((Equiv.piSplitAt i _).trans (focus.prodCongr ref)).trans (Equiv.prodAssoc _ _ _)

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalSupport


set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 9500

namespace QSampVerif.Distillation

open FourOriginalClearFrontier
open scoped Classical

private abbrev cvqcPrivate5_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate5_Key (m : ℕ) := cvqcPrivate5_Word m × cvqcPrivate5_Word m
private abbrev cvqcPrivate5_Reports (n : ℕ) := Fin 3 → cvqcPrivate5_Word n

/-- The original defective leaves of the aligned subtree stored at its
first physical address. -/
def originalFourIntervalFaults {d : ℕ} (bad : Fin (4^d) → Bool) (first height : ℕ) : Finset (Fin (4^d)) :=
  Finset.univ.filter (fun i => bad i = true ∧ first ≤ i.val ∧ i.val < first+4^height)

/-- Every marked live word has enough original defective leaves to
support a bad subtree at its current chronological height. -/
def FourOriginalClearFrontier.SupportBound {d n : ℕ} {pattern : Fin n → Bool} {V : AddSubgroup (cvqcPrivate5_Word n)} {s : ℂ}
    {before : List (FourTreeNode d)} (F : FourOriginalClearFrontier pattern V s before)
    (fault : Fin (4^d) → Bool) : Prop :=
  ∀ l, F.bad l = true → 2^fourOriginalLeafHeight before l.val ≤
    (originalFourIntervalFaults fault l.val.val (fourOriginalLeafHeight before l.val)).card

private theorem cvqcPrivate5_originalFourChildFaults_mem {d : ℕ} (bad : Fin (4^d) → Bool) (node : FourTreeNode d) (j : Fin 4) :
    originalFourIntervalFaults bad (node.childLeaf j).val node.1.val ⊆
      originalFourIntervalFaults bad (node.childLeaf 0).val (node.1.val+1) := by
  intro l hl
  have ⟨hBad,hLow,hHigh⟩ := (Finset.mem_filter.mp hl).2
  have hBase : (node.childLeaf 0).val = node.2.val*4^(node.1.val+1) := by
    change node.2.val*4^(node.1.val+1)+0*4^node.1.val = _
    simp
  have hChild : (node.childLeaf j).val = node.2.val*4^(node.1.val+1)+j.val*4^node.1.val := rfl
  have hTop : j.val*4^node.1.val+4^node.1.val ≤ 4^(node.1.val+1) := by
    rw [← Nat.succ_mul,pow_succ']
    exact Nat.mul_le_mul_right _ j.isLt
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,hBad,by omega,by omega⟩

private theorem cvqcPrivate5_originalFourChildFaults_disjoint {d : ℕ} (bad : Fin (4^d) → Bool) (node : FourTreeNode d)
    {i j : Fin 4} (h : i ≠ j) :
    Disjoint (originalFourIntervalFaults bad (node.childLeaf i).val node.1.val)
      (originalFourIntervalFaults bad (node.childLeaf j).val node.1.val) := by
  have lower {a b : Fin 4} (hab : a < b) :
      Disjoint (originalFourIntervalFaults bad (node.childLeaf a).val node.1.val)
        (originalFourIntervalFaults bad (node.childLeaf b).val node.1.val) := by
    apply Finset.disjoint_left.mpr
    intro l ha hb
    have hua := (Finset.mem_filter.mp ha).2.2.2
    have hlb := (Finset.mem_filter.mp hb).2.2.1
    have hStep : a.val*4^node.1.val+4^node.1.val ≤ b.val*4^node.1.val := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hab
    change l.val < node.2.val*4^(node.1.val+1)+a.val*4^node.1.val+4^node.1.val at hua
    change node.2.val*4^(node.1.val+1)+b.val*4^node.1.val ≤ l.val at hlb
    omega
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact lower hlt
  · exact (lower hgt).symm

/-- The two marked children of any bad parent charge disjoint original
intervals. Untouched physical words keep their earlier charge. -/
theorem FourOriginalClearFrontier.supportBound_advance {d n : ℕ} {pattern : Fin n → Bool}
    {V : AddSubgroup (cvqcPrivate5_Word n)} {s : ℂ} {before after : List (FourTreeNode d)} {node : FourTreeNode d}
    (F : FourOriginalClearFrontier pattern V s before) (hOrder : fourTreeNodeOrder d = before ++ node::after)
    (q : cvqcPrivate5_Key (3*n)) (r : cvqcPrivate5_Reports n) (fault : Fin (4^d) → Bool) (h : F.SupportBound fault) :
    (F.advance hOrder q r).SupportBound fault := by
  let E := fourOriginalNodeLiveEmbedding hOrder
  let A := fourOriginalAfterSplit hOrder
  intro l hl
  change (Sum.elim (fun _ : Unit => parentBad (fun j => F.bad (E j)))
    (fun u : FourOriginalUntouched before node => F.bad u.val) (A.symm l)) = true at hl
  have hAddr := A.apply_symm_apply l
  cases hc : A.symm l with
  | inl u =>
    rw [hc] at hl hAddr
    have hP : parentBad (fun j => F.bad (E j)) = true := hl
    have hZero : l.val = node.childLeaf 0 := (congrArg Subtype.val hAddr).symm
    have ht : fourOriginalLeafHeight (before ++ [node]) l.val = node.1.val+1 := by
      simp only [fourOriginalLeafHeight,List.foldl_append,List.foldl_cons,List.foldl_nil,hZero,if_true]
    rw [ht,hZero]
    let badChildren := Finset.univ.filter (fun j : Fin 4 => F.bad (E j) = true)
    have hcard : 2 ≤ badChildren.card := of_decide_eq_true hP
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hcard
    have hChild (u : Fin 4) (hu : u ∈ badChildren) :
        2^node.1.val ≤ (originalFourIntervalFaults fault (node.childLeaf u).val node.1.val).card := by
      have hn := h (E u) (Finset.mem_filter.mp hu).2
      change 2^fourOriginalLeafHeight before (node.childLeaf u) ≤
        (originalFourIntervalFaults fault (node.childLeaf u).val (fourOriginalLeafHeight before (node.childLeaf u))).card at hn
      rwa [fourOriginalLeafHeight_child hOrder u] at hn
    have hI := hChild i hi
    have hJ := hChild j hj
    have hUnion := Finset.card_le_card (Finset.union_subset (cvqcPrivate5_originalFourChildFaults_mem fault node i)
      (cvqcPrivate5_originalFourChildFaults_mem fault node j))
    rw [Finset.card_union_of_disjoint (cvqcPrivate5_originalFourChildFaults_disjoint fault node hij)] at hUnion
    rw [pow_succ]
    omega
  | inr u =>
    rw [hc] at hl hAddr
    have hBad : F.bad u.val = true := hl
    have hLeaf : l.val = u.val.val := (congrArg Subtype.val hAddr).symm
    have hAway : node.childLeaf 0 ≠ l.val := fun e => u.property ⟨0,e.trans hLeaf⟩
    have ht : fourOriginalLeafHeight (before ++ [node]) l.val = fourOriginalLeafHeight before l.val := by
      simp only [fourOriginalLeafHeight,List.foldl_append,List.foldl_cons,List.foldl_nil,if_neg hAway]
    rw [ht,hLeaf]
    exact h u.val hBad

/-- A first-level mark requires its own originally selected leaf fault. -/
theorem FourOriginalClearFrontier.supportBound_initial {d n : ℕ} {pattern : Fin n → Bool}
    {V : AddSubgroup (cvqcPrivate5_Word n)} {s : ℂ} (F : FourOriginalClearFrontier (depth := d) pattern V s [])
    (fault : Fin (4^d) → Bool) (h : ∀ l, F.bad l = true → fault l.val = true) : F.SupportBound fault := by
  intro l hl
  change 1 ≤ (originalFourIntervalFaults fault l.val.val 0).card
  exact Finset.card_pos.mpr ⟨l.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h l hl,le_rfl,by simp⟩⟩

/-- The completed first physical output is clean under the paper's
exact lower threshold of original defective leaves. -/
theorem FourOriginalClearFrontier.supportBound_terminal {d n : ℕ} {pattern : Fin n → Bool}
    {V : AddSubgroup (cvqcPrivate5_Word n)} {s : ℂ} (F : FourOriginalClearFrontier pattern V s (fourTreeNodeOrder d))
    (fault : Fin (4^d) → Bool) (h : F.SupportBound fault)
    (hLow : (Finset.univ.filter (fun j => fault j = true)).card < 2^d)
    (l : FourOriginalLiveLeaf (fourTreeNodeOrder d)) : F.bad l = false := by
  cases hb : F.bad l
  · rfl
  exfalso
  have hLeaf : l.val = 0 := congrArg Subtype.val ((fourOriginalLiveLeaf_done d).symm_apply_apply l).symm
  have hBound := h l hb
  rw [hLeaf,fourOriginalLeafHeight_root] at hBound
  have hSubset : originalFourIntervalFaults fault 0 d ⊆ Finset.univ.filter (fun j => fault j = true) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.1⟩
  exact (Nat.not_le_of_lt hLow) (hBound.trans (Finset.card_le_card hSubset))

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalClearMass


set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 9500

namespace QSampVerif.Distillation

open FourOriginalClearFrontier
open scoped Classical Matrix

private abbrev cvqcPrivate6_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate6_Key (n : ℕ) := cvqcPrivate6_Word n × cvqcPrivate6_Word n
private abbrev cvqcPrivate6_Clear {d n : ℕ} (pattern : Fin n → Bool) (V : AddSubgroup (cvqcPrivate6_Word n)) (s : ℂ) (k : ℕ) :=
  FourOriginalClearFrontier pattern V s ((fourTreeNodeOrder d).take k)

private theorem FourOriginalClearFrontier.cvqcPrivate6_weight_cast {d n : ℕ} {pattern : Fin n → Bool}
    {V : AddSubgroup (cvqcPrivate6_Word n)} {s : ℂ} {a b : List (FourTreeNode d)} (e : a = b)
    (F : FourOriginalClearFrontier pattern V s a) :
    (cast (congrArg (FourOriginalClearFrontier pattern V s) e) F).weight = F.weight := by
  subst b
  rfl

private theorem FourOriginalClearFrontier.cvqcPrivate6_supportBound_cast {d n : ℕ} {pattern : Fin n → Bool}
    {V : AddSubgroup (cvqcPrivate6_Word n)} {s : ℂ} {a b : List (FourTreeNode d)} (e : a = b)
    (F : FourOriginalClearFrontier pattern V s a) (fault : Fin (4^d) → Bool) :
    (cast (congrArg (FourOriginalClearFrontier pattern V s) e) F).SupportBound fault ↔ F.SupportBound fault := by
  subst b
  rfl

/-- The clear refinement follows the literal unreordered Four clock. -/
noncomputable def fourOriginalClearPath {d n : ℕ} {pattern : Fin n → Bool} {V : AddSubgroup (cvqcPrivate6_Word n)} {s : ℂ}
    (F : cvqcPrivate6_Clear (d := d) pattern V s 0) (q : ℕ → cvqcPrivate6_Key (3*n)) :
    (k : ℕ) → (Fin k → cvqcPrivate6_Word (3*n)) → cvqcPrivate6_Clear (d := d) pattern V s k
  | 0,_ => F
  | k+1,y => fourOriginalClearAdvance pattern V s k
      (fourOriginalClearPath F q k (Fin.init y)) (q k) (y (Fin.last k))

theorem fourOriginalClearAdvance_support {d n : ℕ} {pattern : Fin n → Bool}
    {V : AddSubgroup (cvqcPrivate6_Word n)} {s : ℂ} {k : ℕ} (hk : k < (fourTreeNodeOrder d).length)
    (F : cvqcPrivate6_Clear (d := d) pattern V s k) (q : cvqcPrivate6_Key (3*n)) (r : cvqcPrivate6_Word (3*n)) (fault : Fin (4^d) → Bool)
    (h : F.SupportBound fault) : (fourOriginalClearAdvance pattern V s k F q r).SupportBound fault := by
  rw [fourOriginalClearAdvance,dif_pos hk]
  let e := (List.take_succ_eq_append_getElem hk).symm
  let A := fourOriginalTree_prefix hk
  exact (cvqcPrivate6_supportBound_cast e (F.advance A q (fourReportWordEquiv n r)) fault).2
    (F.supportBound_advance A q (fourReportWordEquiv n r) fault h)

theorem fourOriginalClearAdvance_weight_sum_le {d n : ℕ} {pattern : Fin n → Bool}
    {V : AddSubgroup (cvqcPrivate6_Word n)} {s : ℂ} (hs : s ≠ 0) {k : ℕ} (hk : k < (fourTreeNodeOrder d).length)
    (F : cvqcPrivate6_Clear (d := d) pattern V s k) (q : cvqcPrivate6_Key (3*n)) :
    (∑ r : cvqcPrivate6_Word (3*n), (fourOriginalClearAdvance pattern V s k F q r).weight) ≤ F.weight := by
  let A := fourOriginalTree_prefix hk
  let e := (List.take_succ_eq_append_getElem hk).symm
  have hStep (r : cvqcPrivate6_Word (3*n)) :
      (fourOriginalClearAdvance pattern V s k F q r).weight = (F.advance A q (fourReportWordEquiv n r)).weight := by
    rw [fourOriginalClearAdvance,dif_pos hk]
    exact cvqcPrivate6_weight_cast e (F.advance A q (fourReportWordEquiv n r))
  simp only [hStep]
  let f (r : Fin 3 → cvqcPrivate6_Word n) := (F.advance A q r).weight
  change (∑ r : cvqcPrivate6_Word (3*n), f (fourReportWordEquiv n r)) ≤ _
  rw [Equiv.sum_comp]
  exact F.advance_weight_sum_le hs A q

/-- Support is charged to the actual original leaf intervals at all cuts,
uniformly over the complete clear and Pauli records. -/
theorem fourOriginalClearPath_support {d n : ℕ} {pattern : Fin n → Bool} {V : AddSubgroup (cvqcPrivate6_Word n)} {s : ℂ}
    (F : cvqcPrivate6_Clear (d := d) pattern V s 0) (q : ℕ → cvqcPrivate6_Key (3*n))
    (fault : Fin (4^d) → Bool) (hF : F.SupportBound fault) (k : ℕ) (hk : k ≤ (fourTreeNodeOrder d).length)
    (y : Fin k → cvqcPrivate6_Word (3*n)) : (fourOriginalClearPath F q k y).SupportBound fault := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    exact fourOriginalClearAdvance_support (by omega) _ _ _ fault (ih (by omega) (Fin.init y))

/-- The aggregate clear weight of a fixed complete Pauli path contracts,
even before removing clear records that fail the literal CSS checks. -/
theorem fourOriginalClearPath_weight_sum_le {d n : ℕ} {pattern : Fin n → Bool}
    {V : AddSubgroup (cvqcPrivate6_Word n)} {s : ℂ} (hs : s ≠ 0) (F : cvqcPrivate6_Clear (d := d) pattern V s 0)
    (q : ℕ → cvqcPrivate6_Key (3*n)) (k : ℕ) (hk : k ≤ (fourTreeNodeOrder d).length) :
    (∑ y : Fin k → cvqcPrivate6_Word (3*n), (fourOriginalClearPath F q k y).weight) ≤ F.weight := by
  induction k with
  | zero =>
    change (∑ _ : Fin 0 → cvqcPrivate6_Word (3*n), F.weight) ≤ _
    simp
  | succ k ih =>
    let E := (Equiv.prodComm (Fin k → cvqcPrivate6_Word (3*n)) (cvqcPrivate6_Word (3*n))).trans
      (Fin.snocEquiv (fun _ : Fin (k+1) => cvqcPrivate6_Word (3*n)))
    rw [← E.sum_comp,Fintype.sum_prod_type]
    have hStep (v : Fin k → cvqcPrivate6_Word (3*n)) (r : cvqcPrivate6_Word (3*n)) :
        (fourOriginalClearPath F q (k+1) (E (v,r))).weight =
          (fourOriginalClearAdvance pattern V s k (fourOriginalClearPath F q k v) (q k) r).weight := by
      have hArg : E (v,r) = Fin.snoc (α := fun _ : Fin (k+1) => cvqcPrivate6_Word (3*n)) v r := rfl
      rw [hArg]
      simp only [fourOriginalClearPath,Fin.init_snoc,Fin.snoc_last]
    simp only [hStep]
    exact (Finset.sum_le_sum (fun y _ => fourOriginalClearAdvance_weight_sum_le hs (by omega)
      (fourOriginalClearPath F q k y) (q k))).trans (ih (by omega))

/-- The unique original live word in the completed tree. -/
noncomputable def fourOriginalClearTerminalRoot (d : ℕ) :
    FourOriginalLiveLeaf ((fourTreeNodeOrder d).take (fourTreeNodeOrder d).length) ≃ Unit :=
  (Equiv.cast (congrArg (fun l => FourOriginalLiveLeaf l) (List.take_length (l := fourTreeNodeOrder d)))).trans
    (fourOriginalLiveLeaf_done d)

theorem fourOriginalClearTerminal_clean {d n : ℕ} {pattern : Fin n → Bool}
    {V : AddSubgroup (cvqcPrivate6_Word n)} {s : ℂ} (F : cvqcPrivate6_Clear (d := d) pattern V s (fourTreeNodeOrder d).length)
    (fault : Fin (4^d) → Bool) (hF : F.SupportBound fault)
    (hLow : (Finset.univ.filter (fun j => fault j = true)).card < 2^d)
    (l : FourOriginalLiveLeaf ((fourTreeNodeOrder d).take (fourTreeNodeOrder d).length)) :
    ∃ c : ℂ, F.columns l = c • mixedSingleWalsh (publicFrameSplit pattern) (cssAmplitudes V s) := by
  have terminal {a : List (FourTreeNode d)} (e : a = fourTreeNodeOrder d)
      (G : FourOriginalClearFrontier pattern V s a) (hG : G.SupportBound fault)
      (l' : FourOriginalLiveLeaf a) : G.bad l' = false := by
    subst a
    exact G.supportBound_terminal fault hG hLow l'
  have hb : F.bad l = false := terminal (List.take_length (l := fourTreeNodeOrder d)) F hF l
  obtain ⟨c,hc⟩ := F.clean l hb
  have he : mixedSingleWalsh (publicFrameSplit pattern) (F.columns l) = c • cssAmplitudes V s := by
    rw [hc]
    funext i
    exact mul_comm _ _
  exact ⟨c,by
    have h := congrArg (mixedSingleWalsh (publicFrameSplit pattern)) he
    rwa [mixedSingleWalsh_involutive,mixedSingleWalsh_smul] at h⟩

/-- Below the original defect threshold, all clear refinements on each
fixed Pauli path share the ideal physical root. Their total scalar mass
is bounded by the incoming plaintext mass on the same original tree. -/
theorem fourOriginalClearPath_terminal {d n : ℕ} {pattern : Fin n → Bool} {V : AddSubgroup (cvqcPrivate6_Word n)} {s : ℂ}
    (hs : s ≠ 0) (F : cvqcPrivate6_Clear (d := d) pattern V s 0) (q : ℕ → cvqcPrivate6_Key (3*n))
    (fault : Fin (4^d) → Bool) (hF : F.SupportBound fault)
    (hLow : (Finset.univ.filter (fun j => fault j = true)).card < 2^d)
    (hUnit : vectorWeight (mixedSingleWalsh (publicFrameSplit pattern) (cssAmplitudes V s)) = 1) :
    let N := (fourTreeNodeOrder d).length
    let root := (fourOriginalClearTerminalRoot d).symm ()
    let ideal := mixedSingleWalsh (publicFrameSplit pattern) (cssAmplitudes V s)
    ∃ c : (Fin N → cvqcPrivate6_Word (3*n)) → ℂ,
      (∀ y, (fourOriginalClearPath F q N y).columns root = c y • ideal) ∧
      (∑ y, ‖c y‖^2) ≤ F.weight := by
  intro N root ideal
  have hClean (y : Fin N → cvqcPrivate6_Word (3*n)) : ∃ c : ℂ,
      (fourOriginalClearPath F q N y).columns root = c • ideal :=
    fourOriginalClearTerminal_clean _ fault (fourOriginalClearPath_support F q fault hF N le_rfl y) hLow root
  choose c hc using hClean
  refine ⟨c,hc,?_⟩
  have hWeight (y : Fin N → cvqcPrivate6_Word (3*n)) : (fourOriginalClearPath F q N y).weight = ‖c y‖^2 := by
    unfold weight
    rw [← (fourOriginalClearTerminalRoot d).symm.prod_comp,Fintype.prod_unique]
    change vectorWeight ((fourOriginalClearPath F q N y).columns root) = _
    rw [hc]
    simp only [vectorWeight,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum]
    change ‖c y‖^2 * vectorWeight ideal = _
    rw [hUnit,mul_one]
  exact (Finset.sum_congr rfl (fun y _ => (hWeight y).symm)).le.trans
    (fourOriginalClearPath_weight_sum_le hs F q N le_rfl)

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalRosterBudget


set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 9100

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

private abbrev cvqcPrivate7_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate7_Key (n : ℕ) := cvqcPrivate7_Word n × cvqcPrivate7_Word n
private abbrev cvqcPrivate7_Rounds (d jobs : ℕ) := jobs*(fourTreeNodeOrder d).length

/-- The public physical measured width in each original Four roster round. -/
def fourOriginalRosterWidth {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) : ℕ :=
  if h : k < cvqcPrivate7_Rounds d jobs then width (fourOriginalRosterJob h) else 0

private abbrev cvqcPrivate7_RosterRest {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) :=
  if h : k < cvqcPrivate7_Rounds d jobs then FourOriginalRosterSpectators width h else Unit

private noncomputable instance cvqcPrivate7_instFintypeRosterRest {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) :
    Fintype (cvqcPrivate7_RosterRest d width k) := by
  unfold cvqcPrivate7_RosterRest
  split <;> exact Fintype.ofFinite _

private noncomputable instance cvqcPrivate7_instDecidableEqRosterRest {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) :
    DecidableEq (cvqcPrivate7_RosterRest d width k) := Classical.decEq _

private noncomputable def cvqcPrivate7_rosterBefore {jobs d : ℕ} (width : Fin jobs → ℕ) (k : ℕ) (h : k < cvqcPrivate7_Rounds d jobs) :
    FourOriginalRosterWords d width k ≃ (Fin 4 → cvqcPrivate7_Word (fourOriginalRosterWidth d width k)) × cvqcPrivate7_RosterRest d width k := by
  simp only [fourOriginalRosterWidth,cvqcPrivate7_RosterRest,dif_pos h]
  exact fourOriginalRosterBefore width h

private noncomputable def cvqcPrivate7_rosterAfter {jobs d : ℕ} (width : Fin jobs → ℕ) (k : ℕ) (h : k < cvqcPrivate7_Rounds d jobs) :
    FourOriginalRosterWords d width (k+1) ≃ cvqcPrivate7_Word (fourOriginalRosterWidth d width k) × cvqcPrivate7_RosterRest d width k := by
  simp only [fourOriginalRosterWidth,cvqcPrivate7_RosterRest,dif_pos h]
  exact fourOriginalRosterAfter width h

/-- The exact original variable-width roster preserves the joint native
outer reference mass on every prefix, with arbitrary correlated earlier
ciphertexts carried in the single physical operator. -/
theorem nativeFourOriginalRoster_reference {jobs ambient : ℕ} (d : ℕ) (width : Fin jobs → ℕ)
    {S : Type*} [Fintype S] [DecidableEq S] (step : ℕ → RoundStep ambient)
    (pattern : ∀ k, Fin (fourOriginalRosterWidth d width k) → Bool)
    (bad : ℕ → Transcript → Fin 4 → Bool)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → cvqcPrivate7_Word (3*fourOriginalRosterWidth d width k))
    (next : Transcript → Str) (initial : Transcript) (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (Ω : Matrix S S ℂ) (k : ℕ) (hk : k ≤ cvqcPrivate7_Rounds d jobs) :
    (∑ h : NativePacketPauliHistory (fun j => 3*fourOriginalRosterWidth d width j) step k,
      refMass (liveReference (FourOriginalRosterWords d width k) Ω)
        (nativeFourLiveHistoryOperator (fourOriginalRosterWidth d width) step (cvqcPrivate7_rosterBefore width)
          (cvqcPrivate7_rosterAfter width) pattern bad select next initial G k hk h)) =
      refMass (liveReference (FourOriginalRosterWords d width 0) Ω) G :=
  nativeFourLiveHistory_reference (fourOriginalRosterWidth d width) step (cvqcPrivate7_rosterBefore width)
    (cvqcPrivate7_rosterAfter width) pattern bad select next initial G Ω k hk

/-- All original leaf-pad tables are exactly the independent residual
root keys and the chronological measured key of each original job. -/
noncomputable def fourOriginalRosterKeyEquiv {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ)
    (pattern : ∀ j, Fin (width j) → Bool) :
    (∀ j : Fin jobs, Fin (4^d) → cvqcPrivate7_Key (width j)) ≃
      (∀ j : Fin jobs, cvqcPrivate7_Key (width j)) × (∀ j : Fin jobs, Fin (fourTreeNodeOrder d).length → cvqcPrivate7_Key (3*width j)) :=
  (Equiv.piCongrRight (fun j => fourOriginalFullKeyTape (pattern j))).trans
    { toFun := fun p => (fun j => (p j).1,fun j => (p j).2)
      invFun := fun p j => (p.1 j,p.2 j)
      left_inv := fun p => funext (fun j => Prod.eta (p j))
      right_inv := fun _ => rfl }

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalRosterClear


set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 9700

namespace QSampVerif.Distillation

open scoped Classical Matrix

private abbrev cvqcPrivate8_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate8_Key (n : ℕ) := cvqcPrivate8_Word n × cvqcPrivate8_Word n
private abbrev cvqcPrivate8_Order (d : ℕ) := fourTreeNodeOrder d
private abbrev cvqcPrivate8_Cut (d n : ℕ) (pattern : Fin n → Bool) (V : AddSubgroup (cvqcPrivate8_Word n)) (s : ℂ) (k : ℕ) :=
  FourOriginalClearFrontier pattern V s ((cvqcPrivate8_Order d).take k)

/-- The clear factors at an original Four roster cut. Every job
occupies its actual live word chart, including jobs of other widths. -/
abbrev FourOriginalRosterClear {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ)
    (pattern : ∀ j, Fin (width j) → Bool) (V : ∀ j, AddSubgroup (cvqcPrivate8_Word (width j))) (s : Fin jobs → ℂ) (k : ℕ) :=
  ∀ j, cvqcPrivate8_Cut d (width j) (pattern j) (V j) (s j) (fourOriginalRosterProgress d k j)

namespace FourOriginalRosterClear

variable {jobs d : ℕ} {width : Fin jobs → ℕ} {pattern : ∀ j, Fin (width j) → Bool}
  {V : ∀ j, AddSubgroup (cvqcPrivate8_Word (width j))} {s : Fin jobs → ℂ} {k : ℕ}

/-- The joint clear norm weight leaves the ciphertext reference in a
separate register throughout the original roster. -/
noncomputable def weight (F : FourOriginalRosterClear d width pattern V s k) : ℝ :=
  ∏ j : Fin jobs, (F j).weight

theorem weight_nonneg (F : FourOriginalRosterClear d width pattern V s k) : 0 ≤ F.weight :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => vectorWeight_nonneg _

/-- Place the current plaintext factors under their current physical
keys, beside the unchanged reference. -/
noncomputable def padded (F : FourOriginalRosterClear d width pattern V s k)
    (key : ∀ j, FourOriginalTreeKeys d (width j) (fourOriginalRosterProgress d k j))
    {S : Type*} (aux : S → ℂ) : FourOriginalRosterWords d width k × S → ℂ :=
  fun x => (∏ j : Fin jobs, (F j).padded (key j) (fun _ : Unit => 1) (x.1 j,())) * aux x.2

/-- A literal global round advances exactly its original job. The
other clear factors keep their addresses and all previous reports. -/
noncomputable def advance (F : FourOriginalRosterClear d width pattern V s k)
    (hk : k < jobs*(cvqcPrivate8_Order d).length) (q : cvqcPrivate8_Key (3*width (fourOriginalRosterJob hk)))
    (y : cvqcPrivate8_Word (3*width (fourOriginalRosterJob hk))) : FourOriginalRosterClear d width pattern V s (k+1) :=
  let j := fourOriginalRosterJob hk
  let r := k%(cvqcPrivate8_Order d).length
  let e := cvqcPrivate8_Cut d (width j) (pattern j) (V j) (s j)
  let Z := cast (congrArg e (fourOriginalRosterProgress_current hk)) (F j)
  let active := cast (congrArg e (fourOriginalRosterProgress_next hk).symm)
    (fourOriginalClearAdvance (pattern j) (V j) (s j) r Z q y)
  fun i => if h : i = j then h.symm ▸ active else
    cast (congrArg (cvqcPrivate8_Cut d (width i) (pattern i) (V i) (s i)) (fourOriginalRosterProgress_away hk i h).symm) (F i)

private theorem cvqcPrivate8_weight_cast {n : ℕ} {p : Fin n → Bool} {W : AddSubgroup (cvqcPrivate8_Word n)} {c : ℂ}
    {a b : ℕ} (h : a = b) (F : cvqcPrivate8_Cut d n p W c a) :
    (cast (congrArg (cvqcPrivate8_Cut d n p W c) h) F).weight = F.weight := by
  subst b
  rfl

theorem advance_weight_active (F : FourOriginalRosterClear d width pattern V s k)
    (hk : k < jobs*(cvqcPrivate8_Order d).length) (q : cvqcPrivate8_Key (3*width (fourOriginalRosterJob hk)))
    (y : cvqcPrivate8_Word (3*width (fourOriginalRosterJob hk))) :
    let j := fourOriginalRosterJob hk
    let e := cvqcPrivate8_Cut d (width j) (pattern j) (V j) (s j)
    let Z := cast (congrArg e (fourOriginalRosterProgress_current hk)) (F j)
    ((F.advance hk q y) j).weight =
      (fourOriginalClearAdvance (pattern j) (V j) (s j) (k%(cvqcPrivate8_Order d).length) Z q y).weight := by
  simp only [advance,dif_pos rfl]
  exact cvqcPrivate8_weight_cast (d := d) (fourOriginalRosterProgress_next hk).symm _

theorem advance_weight_away (F : FourOriginalRosterClear d width pattern V s k)
    (hk : k < jobs*(cvqcPrivate8_Order d).length) (q : cvqcPrivate8_Key (3*width (fourOriginalRosterJob hk)))
    (y : cvqcPrivate8_Word (3*width (fourOriginalRosterJob hk))) (i : Fin jobs) (hi : i ≠ fourOriginalRosterJob hk) :
    ((F.advance hk q y) i).weight = (F i).weight := by
  simp only [advance,dif_neg hi]
  exact cvqcPrivate8_weight_cast (d := d) (fourOriginalRosterProgress_away hk i hi).symm (F i)

/-- The accepted clear refinements of the actual mixed-width roster
spend at most the incoming joint plaintext weight. -/
theorem advance_weight_sum_le (F : FourOriginalRosterClear d width pattern V s k)
    (hk : k < jobs*(cvqcPrivate8_Order d).length) (hs : s (fourOriginalRosterJob hk) ≠ 0)
    (q : cvqcPrivate8_Key (3*width (fourOriginalRosterJob hk))) :
    (∑ y : cvqcPrivate8_Word (3*width (fourOriginalRosterJob hk)), (F.advance hk q y).weight) ≤ F.weight := by
  let j := fourOriginalRosterJob hk
  let e := cvqcPrivate8_Cut d (width j) (pattern j) (V j) (s j)
  let Z := cast (congrArg e (fourOriginalRosterProgress_current hk)) (F j)
  let rest := ∏ i : {i : Fin jobs // i ≠ j}, (F i.val).weight
  have hRest : 0 ≤ rest := Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun _ _ => vectorWeight_nonneg _
  have hStep (y : cvqcPrivate8_Word (3*width j)) : (F.advance hk q y).weight =
      (fourOriginalClearAdvance (pattern j) (V j) (s j) (k%(cvqcPrivate8_Order d).length) Z q y).weight * rest := by
    unfold weight
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ j,F.advance_weight_active hk q y]
    congr 1
    exact Finset.prod_congr rfl fun i _ => F.advance_weight_away hk q y i.val i.property
  rw [show F.weight = (F j).weight * rest from Fintype.prod_eq_mul_prod_subtype_ne _ j]
  simp only [hStep,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((fourOriginalClearAdvance_weight_sum_le hs (fourOriginalRosterNodeRange hk) Z q).trans_eq
      (cvqcPrivate8_weight_cast (fourOriginalRosterProgress_current hk) (F j))) hRest

private theorem cvqcPrivate8_support_cast {n : ℕ} {p : Fin n → Bool} {W : AddSubgroup (cvqcPrivate8_Word n)} {c : ℂ}
    {a b : ℕ} (h : a = b) (F : cvqcPrivate8_Cut d n p W c a) (fault : Fin (4^d) → Bool) :
    (cast (congrArg (cvqcPrivate8_Cut d n p W c) h) F).SupportBound fault ↔ F.SupportBound fault := by
  subst b
  rfl

/-- Transport both support words through the same chronological chart. -/
theorem bad_cast_eq {n : ℕ} {p : Fin n → Bool} {W W' : AddSubgroup (cvqcPrivate8_Word n)} {c c' : ℂ}
    {a b : ℕ} (h : a = b) (F : cvqcPrivate8_Cut d n p W c a) (F' : cvqcPrivate8_Cut d n p W' c' a) (hBad : F.bad = F'.bad) :
    (cast (congrArg (cvqcPrivate8_Cut d n p W c) h) F).bad = (cast (congrArg (cvqcPrivate8_Cut d n p W' c') h) F').bad := by
  subst b
  exact hBad

/-- The surviving fault marks do not depend on any clear refinement
or Pauli label of a native Four roster step. -/
theorem advance_bad_eq {V' : ∀ j, AddSubgroup (cvqcPrivate8_Word (width j))} {s' : Fin jobs → ℂ}
    (F : FourOriginalRosterClear d width pattern V s k) (F' : FourOriginalRosterClear d width pattern V' s' k)
    (hk : k < jobs*(cvqcPrivate8_Order d).length) (q q' : cvqcPrivate8_Key (3*width (fourOriginalRosterJob hk)))
    (y y' : cvqcPrivate8_Word (3*width (fourOriginalRosterJob hk))) (hBad : ∀ i, (F i).bad = (F' i).bad) :
    ∀ i, (F.advance hk q y i).bad = (F'.advance hk q' y' i).bad := by
  intro i
  by_cases hi : i = fourOriginalRosterJob hk
  · subst i
    simp only [advance,dif_pos rfl]
    apply bad_cast_eq (d := d) (fourOriginalRosterProgress_next hk).symm
    apply fourOriginalClearAdvance_bad_eq
    exact bad_cast_eq (d := d) (fourOriginalRosterProgress_current hk) _ _ (hBad _)
  · simp only [advance,dif_neg hi]
    exact bad_cast_eq (d := d) (fourOriginalRosterProgress_away hk i hi).symm _ _ (hBad i)

/-- The original leaf-fault bound is preserved on every job at every
physical round of the mixed-width roster. -/
theorem advance_support (F : FourOriginalRosterClear d width pattern V s k)
    (hk : k < jobs*(cvqcPrivate8_Order d).length) (q : cvqcPrivate8_Key (3*width (fourOriginalRosterJob hk)))
    (y : cvqcPrivate8_Word (3*width (fourOriginalRosterJob hk))) (fault : Fin jobs → Fin (4^d) → Bool)
    (hF : ∀ j, (F j).SupportBound (fault j)) : ∀ j, ((F.advance hk q y) j).SupportBound (fault j) := by
  intro j
  by_cases hj : j = fourOriginalRosterJob hk
  · subst j
    simp only [advance,dif_pos rfl]
    exact (cvqcPrivate8_support_cast (d := d) (fourOriginalRosterProgress_next hk).symm _ _).2
      (fourOriginalClearAdvance_support (fourOriginalRosterNodeRange hk) _ q y _
        ((cvqcPrivate8_support_cast (d := d) (fourOriginalRosterProgress_current hk) (F _) _).2 (hF _)))
  · simp only [advance,dif_neg hj]
    exact (cvqcPrivate8_support_cast (d := d) (fourOriginalRosterProgress_away hk j hj).symm (F j) _).2 (hF j)

end FourOriginalRosterClear

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalRosterClearHistory


set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

namespace QSampVerif.Distillation.FourOriginalRosterClear

open scoped Classical

private abbrev cvqcPrivate9_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate9_Key (n : ℕ) := cvqcPrivate9_Word n × cvqcPrivate9_Word n
private abbrev cvqcPrivate9_Order (d : ℕ) := fourTreeNodeOrder d

variable {jobs d : ℕ} {width : Fin jobs → ℕ} {pattern : ∀ j, Fin (width j) → Bool}
  {V : ∀ j, AddSubgroup (cvqcPrivate9_Word (width j))} {s : Fin jobs → ℂ}

/-- Use the original measured width at every chronological roster cut. -/
noncomputable def advanceAt {k : ℕ} (F : FourOriginalRosterClear d width pattern V s k)
    (q : cvqcPrivate9_Key (3*fourOriginalRosterWidth d width k)) (y : cvqcPrivate9_Word (3*fourOriginalRosterWidth d width k)) :
    FourOriginalRosterClear d width pattern V s (k+1) :=
  if hk : k < jobs*(cvqcPrivate9_Order d).length then
    let hWidth : fourOriginalRosterWidth d width k = width (fourOriginalRosterJob hk) := by
      simp only [fourOriginalRosterWidth, dif_pos hk]
    F.advance hk (cast (congrArg (fun n => cvqcPrivate9_Key (3*n)) hWidth) q) (cast (congrArg (fun n => cvqcPrivate9_Word (3*n)) hWidth) y)
  else fun _ => ⟨fun _ => 0, fun _ => true, by simp⟩

theorem advanceAt_support {k : ℕ} (F : FourOriginalRosterClear d width pattern V s k)
    (hk : k < jobs*(cvqcPrivate9_Order d).length) (q : cvqcPrivate9_Key (3*fourOriginalRosterWidth d width k))
    (y : cvqcPrivate9_Word (3*fourOriginalRosterWidth d width k)) (fault : Fin jobs → Fin (4^d) → Bool)
    (hF : ∀ j, (F j).SupportBound (fault j)) : ∀ j, ((F.advanceAt q y) j).SupportBound (fault j) := by
  rw [advanceAt, dif_pos hk]
  exact F.advance_support hk _ _ fault hF

theorem advanceAt_bad_eq {k : ℕ} {V' : ∀ j, AddSubgroup (cvqcPrivate9_Word (width j))} {s' : Fin jobs → ℂ}
    (F : FourOriginalRosterClear d width pattern V s k) (F' : FourOriginalRosterClear d width pattern V' s' k)
    (q q' : cvqcPrivate9_Key (3*fourOriginalRosterWidth d width k)) (y y' : cvqcPrivate9_Word (3*fourOriginalRosterWidth d width k))
    (hBad : ∀ i, (F i).bad = (F' i).bad) : ∀ i, (F.advanceAt q y i).bad = (F'.advanceAt q' y' i).bad := by
  unfold advanceAt
  split
  · exact F.advance_bad_eq F' _ _ _ _ _ hBad
  · intro i
    rfl

theorem advanceAt_weight_sum_le {k : ℕ} (F : FourOriginalRosterClear d width pattern V s k)
    (hk : k < jobs*(cvqcPrivate9_Order d).length) (hS : s (fourOriginalRosterJob hk) ≠ 0)
    (q : cvqcPrivate9_Key (3*fourOriginalRosterWidth d width k)) :
    (∑ y : cvqcPrivate9_Word (3*fourOriginalRosterWidth d width k), (F.advanceAt q y).weight) ≤ F.weight := by
  simp only [advanceAt, dif_pos hk]
  let hWidth : fourOriginalRosterWidth d width k = width (fourOriginalRosterJob hk) := by
    simp only [fourOriginalRosterWidth, dif_pos hk]
  let E := Equiv.cast (congrArg (fun n => cvqcPrivate9_Word (3*n)) hWidth)
  let q' := cast (congrArg (fun n => cvqcPrivate9_Key (3*n)) hWidth) q
  let mass y := (F.advance hk q' y).weight
  change (∑ y, mass (E y)) ≤ F.weight
  rw [Equiv.sum_comp E mass]
  exact F.advance_weight_sum_le hk hS q'

/-- Accumulate the clear frontiers in the literal Four roster order. -/
noncomputable def history (F : FourOriginalRosterClear d width pattern V s 0)
    (q : ∀ k, cvqcPrivate9_Key (3*fourOriginalRosterWidth d width k)) :
    (k : ℕ) → (∀ i : Fin k, cvqcPrivate9_Word (3*fourOriginalRosterWidth d width i.val)) → FourOriginalRosterClear d width pattern V s k
  | 0,_ => F
  | k+1,y => (history F q k (fun i => y i.castSucc)).advanceAt (q k) (y (Fin.last k))

theorem history_support (F : FourOriginalRosterClear d width pattern V s 0)
    (q : ∀ k, cvqcPrivate9_Key (3*fourOriginalRosterWidth d width k)) (k : ℕ) (hk : k ≤ jobs*(cvqcPrivate9_Order d).length)
    (y : ∀ i : Fin k, cvqcPrivate9_Word (3*fourOriginalRosterWidth d width i.val)) (fault : Fin jobs → Fin (4^d) → Bool)
    (hF : ∀ j, (F j).SupportBound (fault j)) : ∀ j, ((F.history q k y) j).SupportBound (fault j) := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    exact (F.history q k (fun i => y i.castSucc)).advanceAt_support (Nat.lt_of_succ_le hk) _ _ fault
      (ih (Nat.le_of_succ_le hk) (fun i => y i.castSucc))

theorem history_bad_eq {V' : ∀ j, AddSubgroup (cvqcPrivate9_Word (width j))} {s' : Fin jobs → ℂ}
    (F : FourOriginalRosterClear d width pattern V s 0) (F' : FourOriginalRosterClear d width pattern V' s' 0)
    (q q' : ∀ k, cvqcPrivate9_Key (3*fourOriginalRosterWidth d width k)) (k : ℕ)
    (y y' : ∀ i : Fin k, cvqcPrivate9_Word (3*fourOriginalRosterWidth d width i.val)) (hBad : ∀ i, (F i).bad = (F' i).bad) :
    ∀ i, (F.history q k y i).bad = (F'.history q' k y' i).bad := by
  induction k with
  | zero => exact hBad
  | succ k ih =>
    exact (F.history q k (fun i => y i.castSucc)).advanceAt_bad_eq (F'.history q' k (fun i => y' i.castSucc))
      _ _ _ _ (ih (fun i => y i.castSucc) (fun i => y' i.castSucc))

/-- On a fixed original Pauli tape, all chronological clear refinements
have total weight at most the entering weight of the full roster. -/
theorem history_weight_sum_le (F : FourOriginalRosterClear d width pattern V s 0)
    (q : ∀ k, cvqcPrivate9_Key (3*fourOriginalRosterWidth d width k)) (hS : ∀ j, s j ≠ 0)
    (k : ℕ) (hk : k ≤ jobs*(cvqcPrivate9_Order d).length) :
    (∑ y : ∀ i : Fin k, cvqcPrivate9_Word (3*fourOriginalRosterWidth d width i.val), (F.history q k y).weight) ≤ F.weight := by
  induction k with
  | zero => simp [history]
  | succ k ih =>
    let Tape := ∀ i : Fin k, cvqcPrivate9_Word (3*fourOriginalRosterWidth d width i.val)
    let Last := cvqcPrivate9_Word (3*fourOriginalRosterWidth d width k)
    let E := (Equiv.prodComm Tape Last).trans
      (Fin.snocEquiv (fun i : Fin (k+1) => cvqcPrivate9_Word (3*fourOriginalRosterWidth d width i.val)))
    rw [← E.sum_comp, Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun y _ => ?_).trans (ih (Nat.le_of_succ_le hk))
    calc
      _ = ∑ a : Last, ((F.history q k y).advanceAt (q k) a).weight := by
        apply Finset.sum_congr rfl
        intro a _
        have hTape : (fun i : Fin k => E (y,a) i.castSucc) = y := by
          funext i
          change Fin.snoc (α := fun j : Fin (k+1) => cvqcPrivate9_Word (3*fourOriginalRosterWidth d width j.val)) y a i.castSucc = y i
          exact Fin.snoc_castSucc _ _ _
        have hLast : E (y,a) (Fin.last k) = a := by
          change Fin.snoc (α := fun j : Fin (k+1) => cvqcPrivate9_Word (3*fourOriginalRosterWidth d width j.val)) y a (Fin.last k) = a
          exact Fin.snoc_last _ _
        rw [history,hTape,hLast]
      _ ≤ _ := (F.history q k y).advanceAt_weight_sum_le (Nat.lt_of_succ_le hk) (hS _) (q k)

end QSampVerif.Distillation.FourOriginalRosterClear

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalRosterRoots


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9800

namespace QSampVerif.Distillation

open scoped Classical Matrix

private abbrev cvqcPrivate10_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate10_Key (n : ℕ) := cvqcPrivate10_Word n × cvqcPrivate10_Word n
private abbrev cvqcPrivate10_Order (d : ℕ) := fourTreeNodeOrder d
private abbrev cvqcPrivate10_Cut (d n : ℕ) (pattern : Fin n → Bool) (V : AddSubgroup (cvqcPrivate10_Word n)) (s : ℂ) (k : ℕ) :=
  FourOriginalClearFrontier pattern V s ((cvqcPrivate10_Order d).take k)

private noncomputable def cvqcPrivate10_ideal (n : ℕ) (pattern : Fin n → Bool) (V : AddSubgroup (cvqcPrivate10_Word n)) (s : ℂ) : cvqcPrivate10_Word n → ℂ :=
  mixedSingleWalsh (publicFrameSplit pattern) (cssAmplitudes V s)

/-- The clear vector on every final original root before applying its
original key. Its chart also retains the case of a depth-zero job. -/
noncomputable def fourOriginalRosterIdealRoots {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ)
    (pattern : ∀ j, Fin (width j) → Bool) (V : ∀ j, AddSubgroup (cvqcPrivate10_Word (width j))) (s : Fin jobs → ℂ) :
    FourOriginalRosterClear d width pattern V s (jobs*(cvqcPrivate10_Order d).length) :=
  fun j => ⟨fun _ => cvqcPrivate10_ideal (width j) (pattern j) (V j) (s j), fun _ => false,
    fun _ _ => ⟨1, by simp only [cvqcPrivate10_ideal, mixedSingleWalsh_involutive, mul_one]⟩⟩

private theorem cvqcPrivate10_terminalComponent {d n : ℕ} {pattern : Fin n → Bool} {V : AddSubgroup (cvqcPrivate10_Word n)} {s : ℂ}
    {k : ℕ} (hk : k = (cvqcPrivate10_Order d).length) (F : cvqcPrivate10_Cut d n pattern V s k)
    (fault : Fin (4^d) → Bool) (hF : F.SupportBound fault)
    (hLow : (Finset.univ.filter fun j => fault j = true).card < 2^d)
    (hUnit : vectorWeight (cvqcPrivate10_ideal n pattern V s) = 1) :
    ∃ c : ℂ, F.weight = ‖c‖^2 ∧
      ∀ key : FourOriginalTreeKeys d n k, ∀ x : FourOriginalTreeWords d n k,
      F.padded key (fun _ : Unit => 1) (x,()) =
        c * ∏ l : FourOriginalLiveLeaf ((cvqcPrivate10_Order d).take k), (wordPadMatrix (key l) *ᵥ cvqcPrivate10_ideal n pattern V s) (x l) := by
  subst k
  let E := fourOriginalClearTerminalRoot d
  let l := E.symm ()
  obtain ⟨c,hc⟩ := fourOriginalClearTerminal_clean F fault hF hLow l
  change F.columns l = c • cvqcPrivate10_ideal n pattern V s at hc
  have hOne (g : FourOriginalLiveLeaf ((cvqcPrivate10_Order d).take (cvqcPrivate10_Order d).length) → ℂ) : (∏ i, g i) = g l := by
    rw [← E.symm.prod_comp]
    exact Fintype.prod_unique _
  refine ⟨c,?_,?_⟩
  · unfold FourOriginalClearFrontier.weight
    rw [← E.symm.prod_comp,Fintype.prod_unique]
    change vectorWeight (F.columns l) = _
    rw [hc]
    simp only [vectorWeight, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
    change ‖c‖^2 * vectorWeight (cvqcPrivate10_ideal n pattern V s) = _
    rw [hUnit,mul_one]
  · intro key x
    simp only [FourOriginalClearFrontier.padded, mul_one, hOne, hc, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- Every below-threshold job in the original mixed-width roster ends
in its ideal padded root. One joint scalar accounts for the complete
clear branch beside the arbitrary shared ciphertext reference. -/
theorem FourOriginalRosterClear.padded_terminal_eq {jobs : ℕ} {d : ℕ} {width : Fin jobs → ℕ}
    {pattern : ∀ j, Fin (width j) → Bool} {V : ∀ j, AddSubgroup (cvqcPrivate10_Word (width j))} {s : Fin jobs → ℂ}
    (F : FourOriginalRosterClear d width pattern V s (jobs*(cvqcPrivate10_Order d).length))
    (fault : Fin jobs → Fin (4^d) → Bool) (hF : ∀ j, (F j).SupportBound (fault j))
    (hLow : ∀ j, (Finset.univ.filter fun i => fault j i = true).card < 2^d)
    (hUnit : ∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))) = 1) :
    ∃ c : ℂ, F.weight = ‖c‖^2 ∧ ∀ (key : ∀ j, cvqcPrivate10_Key (width j)) {S : Type*} (aux : S → ℂ),
      F.padded (fun j _ => key j) aux = c • (fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => key j) aux := by
  have hEach (j : Fin jobs) := cvqcPrivate10_terminalComponent (fourOriginalRosterProgress_end d j) (F j) (fault j) (hF j) (hLow j) (hUnit j)
  choose c hMass hColumn using hEach
  refine ⟨∏ j, c j, ?_,?_⟩
  · simp only [FourOriginalRosterClear.weight, hMass, norm_prod, Finset.prod_pow]
  · intro key S aux
    funext x
    have hProduct : (∏ j, (F j).padded (fun _ => key j) (fun _ : Unit => 1) (x.1 j,())) =
        ∏ j, c j * ∏ l, (wordPadMatrix (key j) *ᵥ cvqcPrivate10_ideal (width j) (pattern j) (V j) (s j)) (x.1 j l) :=
      Finset.prod_congr rfl fun j _ => hColumn j (fun _ => key j) (x.1 j)
    rw [FourOriginalRosterClear.padded, hProduct, Finset.prod_mul_distrib]
    simp only [FourOriginalRosterClear.padded, Pi.smul_apply, smul_eq_mul,
      fourOriginalRosterIdealRoots, FourOriginalClearFrontier.padded, mul_one, mul_assoc]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalCleanHistory


set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 9500

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open FourOriginalClearFrontier
open scoped Classical Matrix

private abbrev cvqcPrivate11_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate11_Key (n : ℕ) := cvqcPrivate11_Word n × cvqcPrivate11_Word n
private abbrev cvqcPrivate11_End (d : ℕ) := (fourTreeNodeOrder d).length
private abbrev cvqcPrivate11_Clear {d n : ℕ} (pattern : Fin n → Bool) (V : AddSubgroup (cvqcPrivate11_Word n)) (s : ℂ) (k : ℕ) :=
  FourOriginalClearFrontier pattern V s ((fourTreeNodeOrder d).take k)

private abbrev cvqcPrivate11_R (d n : ℕ) (S : Type*) (k : ℕ) := FourOriginalTreeWords d n k × S

/-- The original padded ideal root occupies the original surviving physical
slot, beside the complete carried quantum reference. -/
noncomputable def fourOriginalIdealRootColumn {d n : ℕ} {S : Type*} (ideal : cvqcPrivate11_Word n → ℂ)
    (key : cvqcPrivate11_Key n) (aux : S → ℂ) : cvqcPrivate11_R d n S (cvqcPrivate11_End d) → ℂ :=
  fun x => (wordPadMatrix key *ᵥ ideal) (x.1 ((fourOriginalClearTerminalRoot d).symm ())) * aux x.2

/-- A proportional clear root lifts through its physical pad and the entire spectator. -/
theorem fourOriginalPaddedTerminal_eq {d n : ℕ} {S : Type*} {pattern : Fin n → Bool}
    {V : AddSubgroup (cvqcPrivate11_Word n)} {s : ℂ} (F : cvqcPrivate11_Clear (d := d) pattern V s (cvqcPrivate11_End d))
    (ideal : cvqcPrivate11_Word n → ℂ) (c : ℂ) (key : cvqcPrivate11_Key n) (aux : S → ℂ)
    (h : F.columns ((fourOriginalClearTerminalRoot d).symm ()) = c • ideal) :
    F.padded (fun _ => key) aux = c • fourOriginalIdealRootColumn (d := d) ideal key aux := by
  funext x
  unfold padded
  rw [← (fourOriginalClearTerminalRoot d).symm.prod_comp,Fintype.prod_unique]
  rw [h,Matrix.mulVec_smul]
  exact mul_assoc _ _ _

/-- At each cut, a complete framed history records the exact original
ciphertext operator and the live plaintext columns after the same raw round. -/
noncomputable def fourOriginalFramedHistory {ambient d n : ℕ} (pattern : Fin n → Bool)
    {V : AddSubgroup (cvqcPrivate11_Word n)} {s : ℂ} {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → cvqcPrivate11_Word (3*n))
    (G : Matrix (Qubits ambient) (cvqcPrivate11_R d n S 0) ℂ) (F : cvqcPrivate11_Clear (d := d) pattern V s 0)
    (k : ℕ) (q : ℕ → cvqcPrivate11_Key (3*n)) (y : Fin k → cvqcPrivate11_Word (3*n)) :
    Matrix (Qubits ambient) (cvqcPrivate11_R d n S k) ℂ × cvqcPrivate11_Clear (d := d) pattern V s k :=
  let next (j : ℕ) (X : Matrix (Qubits ambient) (cvqcPrivate11_R d n S j) ℂ × cvqcPrivate11_Clear (d := d) pattern V s j)
      (p : cvqcPrivate11_Key (3*n) × cvqcPrivate11_Word (3*n)) :=
    (fourOriginalFixedRawResidual pattern step msg raw select j X.1 X.2 p.1,
      fourOriginalClearAdvance pattern V s j X.2 p.1 p.2)
  fourChronologicalPath next (G,F) k (fun i => (q i.val,y i))

/-- The clear component of the framed history is exactly the live
chronological frontier used in the below-threshold support calculation. -/
theorem fourOriginalFramedHistory_clear {ambient d n : ℕ} (pattern : Fin n → Bool)
    {V : AddSubgroup (cvqcPrivate11_Word n)} {s : ℂ} {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → cvqcPrivate11_Word (3*n))
    (G : Matrix (Qubits ambient) (cvqcPrivate11_R d n S 0) ℂ) (F : cvqcPrivate11_Clear (d := d) pattern V s 0)
    (k : ℕ) (q : ℕ → cvqcPrivate11_Key (3*n)) (y : Fin k → cvqcPrivate11_Word (3*n)) :
    (fourOriginalFramedHistory pattern step msg raw select G F k q y).2 = fourOriginalClearPath F q k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change fourOriginalClearAdvance pattern V s k
      (fourOriginalFramedHistory pattern step msg raw select G F k q (Fin.init y)).2 (q k) (y (Fin.last k)) = _
    rw [ih]
    rfl

/-- Both the underlying fault support and the entire final ciphertext
operator are independent of the private code and clear report histories.
The raw prover replies and physical Pauli labels stay fixed throughout. -/
theorem fourOriginalFramedHistory_common {ambient d n : ℕ} (pattern : Fin n → Bool)
    {V V' : AddSubgroup (cvqcPrivate11_Word n)} {s s' : ℂ} {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → cvqcPrivate11_Word (3*n))
    (G : Matrix (Qubits ambient) (cvqcPrivate11_R d n S 0) ℂ)
    (F : cvqcPrivate11_Clear (d := d) pattern V s 0) (F' : cvqcPrivate11_Clear (d := d) pattern V' s' 0) (hF : F.bad = F'.bad)
    (k : ℕ) (q : ℕ → cvqcPrivate11_Key (3*n)) (y y' : Fin k → cvqcPrivate11_Word (3*n)) :
    let X := fourOriginalFramedHistory pattern step msg raw select G F k q y
    let X' := fourOriginalFramedHistory pattern step msg raw select G F' k q y'
    X.1 = X'.1 ∧ X.2.bad = X'.2.bad := by
  induction k with
  | zero => exact ⟨rfl,hF⟩
  | succ k ih =>
    let X := fourOriginalFramedHistory pattern step msg raw select G F k q (Fin.init y)
    let X' := fourOriginalFramedHistory pattern step msg raw select G F' k q (Fin.init y')
    obtain ⟨hG,hBad⟩ := ih (Fin.init y) (Fin.init y')
    change fourOriginalFixedRawResidual pattern step msg raw select k X.1 X.2 (q k) =
      fourOriginalFixedRawResidual pattern step msg raw select k X'.1 X'.2 (q k) ∧
      (fourOriginalClearAdvance pattern V s k X.2 (q k) (y (Fin.last k))).bad =
        (fourOriginalClearAdvance pattern V' s' k X'.2 (q k) (y' (Fin.last k))).bad
    change X.1 = X'.1 at hG
    change X.2.bad = X'.2.bad at hBad
    exact ⟨(congrArg (fun M => fourOriginalFixedRawResidual pattern step msg raw select k M X.2 (q k)) hG).trans
      (fourOriginalFixedRawResidual_eq_of_bad pattern step msg raw select k X'.1 X.2 X'.2 (q k) hBad),
      fourOriginalClearAdvance_bad_eq pattern k X.2 X'.2 (q k) (q k) _ _ hBad⟩

/-- A complete finite Pauli record extended outside the original clock. -/
def fourOriginalLabelAt {d n : ℕ} (q : Fin (cvqcPrivate11_End d) → cvqcPrivate11_Key (3*n)) (k : ℕ) : cvqcPrivate11_Key (3*n) :=
  if h : k < cvqcPrivate11_End d then q ⟨k,h⟩ else 0

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalCleanDensity


set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 10500

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open FourOriginalClearFrontier
open scoped Classical Matrix

private abbrev cvqcPrivate12_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate12_Key (n : ℕ) := cvqcPrivate12_Word n × cvqcPrivate12_Word n
private abbrev cvqcPrivate12_End (d : ℕ) := (fourTreeNodeOrder d).length
private abbrev cvqcPrivate12_Clear {d n : ℕ} (pattern : Fin n → Bool) (V : AddSubgroup (cvqcPrivate12_Word n)) (s : ℂ) (k : ℕ) :=
  FourOriginalClearFrontier pattern V s ((fourTreeNodeOrder d).take k)

theorem fourDensity_smul {A : Type*} (c : ℂ) (u : A → ℂ) :
    amplitudeDensity (c • u) = ((‖c‖^2 : ℝ) : ℂ) • amplitudeDensity u := by
  ext i j
  simp only [amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,Matrix.smul_apply,
    Pi.smul_apply,smul_eq_mul,star_mul]
  have hc : c * star c = ((‖c‖^2 : ℝ) : ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [← hc]
  ring

/-- A below-threshold original Four tree has the ideal padded physical
root on every complete fixed raw and Pauli history. All accepted clear
refinements enter its scalar, and the physical Kraus operator is the
same on every refinement. -/
theorem nativeFourOriginalFixedRootRawPath_cleanDensity {ambient d n : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (cvqcPrivate12_Word n)) (s : ℂ) (hs : s ≠ 0) {S : Type*} [Fintype S] [DecidableEq S] (aux : S → ℂ)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → cvqcPrivate12_Word (3*n)) (ready : ℕ → Bool) (root : cvqcPrivate12_Key n)
    (G : Matrix (Qubits ambient) (FourOriginalTreeWords d n 0 × S) ℂ)
    (F : cvqcPrivate12_Clear (d := d) pattern V s 0) (fault : Fin (4^d) → Bool) (hF : F.SupportBound fault)
    (hLow : (Finset.univ.filter (fun j => fault j = true)).card < 2^d)
    (hUnit : vectorWeight (mixedSingleWalsh (publicFrameSplit pattern) (cssAmplitudes V s)) = 1) :
    let m := fun _ => 3*n
    let N := cvqcPrivate12_End d
    let accept (j : ℕ) := if ready j then Finset.univ.filter (fun y : cvqcPrivate12_Word (3*n) => supportedCSSReport V (trapBlock y)) else ∅
    let E := fourOriginalChronologicalKeyEquiv (d := d) pattern
    let ideal := mixedSingleWalsh (publicFrameSplit pattern) (cssAmplitudes V s)
    let W (q : Fin N → cvqcPrivate12_Key (3*n)) :=
      (fourOriginalFramedHistory pattern step msg raw select G F N (fourOriginalLabelAt q) (fun _ => 0)).1
    ∃ κ : (Fin N → cvqcPrivate12_Key (3*n)) → ℝ,
      (∀ q, 0 ≤ κ q ∧ κ q ≤ F.weight) ∧
      (Fintype.card (FutureUseMasks m 0 N) : ℂ)⁻¹ • (∑ tape : FutureUseMasks m 0 N,
        nativePacketPhysicalSuffix m step msg raw select accept 0 N tape
          (amplitudeDensity (G *ᵥ F.padded (E.symm (root,tape)) aux))) =
      ∑ q, (κ q : ℂ) • amplitudeDensity (W q *ᵥ fourOriginalIdealRootColumn (d := d) ideal root aux) := by
  intro m N accept E ideal W
  let row (q : Fin N → cvqcPrivate12_Key (3*n)) := fourOriginalLabelAt q
  let Y := Fin N → cvqcPrivate12_Word (3*n)
  have hLocal (q : Fin N → cvqcPrivate12_Key (3*n)) :=
    fourOriginalClearPath_terminal hs F (row q) fault hF hLow hUnit
  dsimp only at hLocal
  choose c hc hMass using hLocal
  let good (y : Y) := ∀ j : Fin N, y j ∈ accept j.val
  let amount (q : Fin N → cvqcPrivate12_Key (3*n)) (y : Y) := if good y then ‖c q y‖^2 else 0
  let κ (q : Fin N → cvqcPrivate12_Key (3*n)) := ∑ y : Y, amount q y
  have h0 (q : Fin N → cvqcPrivate12_Key (3*n)) (y : Y) : 0 ≤ amount q y := by
    by_cases hy : good y
    · simp only [amount,if_pos hy]
      positivity
    · simp only [amount,if_neg hy,le_refl]
  have hLe (q : Fin N → cvqcPrivate12_Key (3*n)) (y : Y) : amount q y ≤ ‖c q y‖^2 := by
    by_cases hy : good y
    · simp only [amount,if_pos hy,le_refl]
    · simp only [amount,if_neg hy]
      positivity
  refine ⟨κ,fun q => ⟨Finset.sum_nonneg (fun y _ => h0 q y),
    (Finset.sum_le_sum (fun y _ => hLe q y)).trans (hMass q)⟩,?_⟩
  rw [nativeFourOriginalFixedRootRawPath_eq pattern V s hs aux step msg raw select ready root G F]
  let outer := fourOriginalFixedRawResidual pattern step msg raw select (d := d) (V := V) (s := s) (S := S)
  let advance := fourOriginalClearAdvance pattern V s (d := d)
  let finish (k : ℕ) (ψ : cvqcPrivate12_Clear (d := d) pattern V s k) := ψ.padded (fun _ => root) aux
  change nativeFourFramedSuffix m accept outer advance finish 0 N G F = _
  rw [nativeFourFramedSuffix_complete_histories accept outer advance finish N G F]
  let u := fourOriginalIdealRootColumn (d := d) ideal root aux
  apply Finset.sum_congr rfl
  intro q _
  have hQ : (fun i : Fin N => row q i.val) = q := by
    funext i
    have hi : i.val < cvqcPrivate12_End d := i.isLt
    change (if h : i.val < cvqcPrivate12_End d then q ⟨i.val,h⟩ else 0) = q i
    exact dif_pos hi
  have hOne (y : Y) :
      (if good y then amplitudeDensity ((fourOriginalFramedHistory pattern step msg raw select G F N (row q) y).1 *ᵥ
        finish N (fourOriginalFramedHistory pattern step msg raw select G F N (row q) y).2) else 0) =
      (amount q y : ℂ) • amplitudeDensity (W q *ᵥ u) := by
    by_cases hy : good y
    · simp only [if_pos hy,amount]
      have hCommon := (fourOriginalFramedHistory_common pattern step msg raw select G F F rfl N (row q) y (fun _ => 0)).1
      have hClear := fourOriginalFramedHistory_clear pattern step msg raw select G F N (row q) y
      have hPadded := fourOriginalPaddedTerminal_eq (fourOriginalClearPath F (row q) N y) ideal (c q y)
        root aux (hc q y)
      change (fourOriginalClearPath F (row q) N y).padded (fun _ => root) aux = c q y • u at hPadded
      change (fourOriginalFramedHistory pattern step msg raw select G F N (row q) y).1 = W q at hCommon
      rw [hCommon,hClear,show finish N (fourOriginalClearPath F (row q) N y) = c q y • u from hPadded,
        Matrix.mulVec_smul,fourDensity_smul]
    · simp only [if_neg hy,amount,Complex.ofReal_zero,zero_smul]
  rw [show (κ q : ℂ) = ∑ y : Y, (amount q y : ℂ) from Complex.ofReal_sum _ _,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro y _
  rw [← hOne]
  unfold fourOriginalFramedHistory
  have hTape : (fun i : Fin N => (row q i.val,y i)) = (fun i => (q i,y i)) :=
    congrArg (fun p i => (p i,y i)) hQ
  rw [hTape]

end QSampVerif.Distillation

end


