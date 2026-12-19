-- Prove2me | Definitions.hex_60.hex_dc.Def_CVQC_CCZ_ef83d89df7
-- name    : CVQC_CCZ_ef83d89df7
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T15:43:57.584975+00:00
-- url     : https://prove2.me/theorems/60dc6478-8d23-5f6e-a44c-0da91b8bace0
-- title:
--   CCZ Physical Raw Outer Schedule
-- statement:
--   - **CCZ Physical Raw Outer Schedule.** The actual adaptive ciphertext residual at a prefix of physical read words and Fourier indices. The prover's operation receives only the raw prefix, while each hidden Pauli index selects the mathematical residual.
--   - **CCZ Native Clear History Weights.** The full chronological raw-record coefficient is the product of the ten factored native physical coefficients.
--   - **CCZ Native Layer Refinement Weight.** One original invocation executes the 28 Bell pairs and three direct reads accounted for by its complete decoded record.
--   - **CCZ Native Original Local Clear Mass.** A low local original invocation, including its actual six lower packets, spends at most its uniform share of the complete decoder records for an arbitrary fixed local Fourier history.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZPhysicalRawOuterSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZPhysicalRawOuterSchedule.lean), [Lem_QSampVerif_CCZNativeClearHistoryWeights](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeClearHistoryWeights.lean), [Lem_QSampVerif_CCZNativeLayerRefinementWeight](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerRefinementWeight.lean), [Lem_QSampVerif_CCZNativeOriginalLocalClearMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalLocalClearMass.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZPhysicalRawOuterSchedule.lean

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

import Definitions.hex_cc.hex_4d.Def_CVQC_CCZ_e1bec1b39e
import Definitions.hex_61.hex_a9.Def_CVQC_CCZ_7fe4c759c7
import Definitions.hex_c6.hex_69.Def_CVQC_CCZ_0dd1f4457c
import Definitions.hex_29.hex_be.Def_CVQC_CCZ_327d912a8b


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZPhysicalRawOuterSchedule


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open Distillation
open scoped Matrix Classical MatrixOrder ComplexOrder

private abbrev cvqcPrivate1_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate1_Key (m : ℕ) := cvqcPrivate1_Word m × cvqcPrivate1_Word m
private abbrev cvqcPrivate1_View (m : ℕ → ℕ) (i : ℕ) := cvqcPrivate1_Key (m i) × cvqcPrivate1_Word (m i)

/-- The actual adaptive ciphertext residual at a prefix of physical read
words and Fourier indices. The prover's operation receives only the raw
prefix, while each hidden Pauli index selects the mathematical residual. -/
noncomputable def physicalRawOuterOperator (m : ℕ → ℕ) (V : ℕ → Type*)
    [∀ k, Fintype (V k)]
    (W : ∀ k, Matrix (cvqcPrivate1_Word (m k) × V (k+1)) (V k) ℂ)
    (M : ∀ k, (∀ i : Fin k, cvqcPrivate1_Word (m i)) → Matrix (cvqcPrivate1_Word (m k) × V (k+1)) (cvqcPrivate1_Word (m k) × V (k+1)) ℂ)
    (initial : Matrix (V 0) (V 0) ℂ) :
    (k : ℕ) → (∀ i : Fin k, cvqcPrivate1_View m i) → Matrix (V k) (V k) ℂ
  | 0, _ => initial
  | k+1, p =>
    let prior := Fin.init p
    let G := physicalRawOuterOperator m V W M initial k prior
    let J := M k (fun i => (prior i).2) * (W k * G * (W k)ᴴ)
    let cut := p (Fin.last k)
    retainedPauliResidual (keepMeasuredWord J) cut.1 cut.2

theorem physicalRawOuterOperator_snoc (m : ℕ → ℕ) (V : ℕ → Type*) [∀ k, Fintype (V k)]
    (W : ∀ k, Matrix (cvqcPrivate1_Word (m k) × V (k+1)) (V k) ℂ)
    (M : ∀ k, (∀ i : Fin k, cvqcPrivate1_Word (m i)) → Matrix (cvqcPrivate1_Word (m k) × V (k+1)) (cvqcPrivate1_Word (m k) × V (k+1)) ℂ)
    (initial : Matrix (V 0) (V 0) ℂ) (k : ℕ) (p : ∀ i : Fin k, cvqcPrivate1_View m i) (t : cvqcPrivate1_View m k) :
    let G := physicalRawOuterOperator m V W M initial k p
    let J := M k (fun i => (p i).2) * (W k * G * (W k)ᴴ)
    physicalRawOuterOperator m V W M initial (k+1)
      (Fin.snoc (α := fun i : Fin (k+1) => cvqcPrivate1_View m i) p t) =
      retainedPauliResidual (keepMeasuredWord J) t.1 t.2 := by
  simp only [physicalRawOuterOperator,Fin.init_snoc,Fin.snoc_last]

private theorem cvqcPrivate1_keepMeasuredWord_mul {m : ℕ} {A : Type*} [Fintype A]
    (M J : Matrix (cvqcPrivate1_Word m × A) (cvqcPrivate1_Word m × A) ℂ) :
    keepMeasuredWord (M * J) = keepMeasuredWord M * J := by
  ext x y
  simp only [keepMeasuredWord,Matrix.of_apply,Matrix.mul_apply]
  split <;> simp

/-- Collective reference bound for the actual interactive ciphertext
schedule, in its original physical coordinates. At most the active
measurement cuts require the exact public reference transport. -/
theorem physicalRawOuterOperator_collective_budget (m : ℕ → ℕ) (V : ℕ → Type*)
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (W : ∀ k, Matrix (cvqcPrivate1_Word (m k) × V (k+1)) (V k) ℂ)
    (M : ∀ k, (∀ i : Fin k, cvqcPrivate1_Word (m i)) → Matrix (cvqcPrivate1_Word (m k) × V (k+1)) (cvqcPrivate1_Word (m k) × V (k+1)) ℂ)
    (initial : Matrix (V 0) (V 0) ℂ) (Ω : ∀ k, Matrix (V k) (V k) ℂ) (rounds : ℕ)
    (hW : ∀ k, k < rounds → (W k)ᴴ * W k = 1)
    (hM : ∀ k, k < rounds → ∀ p, IsKrausContraction (M k p))
    (hPos : ∀ k, k < rounds → (Ω (k+1)).PosSemidef)
    (hTransport : ∀ k, k < rounds → W k * Ω k * (W k)ᴴ = extendMeasuredReference (m k) (Ω (k+1))) :
    (∑ h : ∀ i : Fin rounds, cvqcPrivate1_View m i, refMass (Ω rounds) (physicalRawOuterOperator m V W M initial rounds h)) ≤
      refMass (Ω 0) initial := by
  let G := physicalRawOuterOperator m V W M initial
  let mass (k : ℕ) (p : ∀ i : Fin k, cvqcPrivate1_View m i) := refMass (Ω k) (G k p)
  apply joint_outer_history_budget_dependent (cvqcPrivate1_View m) mass rounds
  intro k hk p
  rw [Fintype.sum_prod_type]
  let A := M k (fun i => (p i).2)
  have ha : IsKrausContraction (keepMeasuredWord A) := by
    simpa only [IsKrausContraction,keepMeasuredWord_effect] using hM k hk (fun i => (p i).2)
  simp only [mass,G,physicalRawOuterOperator_snoc,cvqcPrivate1_keepMeasuredWord_mul]
  exact outerResidual_joint_reference_transport (W k) (hW k hk) (G k p) (keepMeasuredWord A) ha
    (Ω (k+1)) (hPos k hk) (Ω k) (hTransport k hk)

/-- The chronological tail of original Fourier indices of a complete
raw/Pauli table. -/
def physicalRawOuterMaskTail (m : ℕ → ℕ) (t : ∀ j, cvqcPrivate1_View m j) (k : ℕ) :
    (h : ℕ) → FutureUseMasks m k h
  | 0 => ()
  | h+1 => ((t k).1,physicalRawOuterMaskTail m t (k+1) h)

private theorem cvqcPrivate1_originalPrefix_snoc (m : ℕ → ℕ) (t : ∀ j, cvqcPrivate1_View m j) (k : ℕ) :
    Fin.snoc (α := fun j : Fin (k+1) => cvqcPrivate1_View m j) (fun i : Fin k => t i) (t k) =
      fun j : Fin (k+1) => t j := by
  funext j
  induction j using Fin.lastCases with
  | cast i => exact Fin.snoc_castSucc _ _ _
  | last => exact Fin.snoc_last _ _

/-- The forward residual obtained by successively appending raw/Fourier
records is precisely the ciphertext suffix used by the pad-twirled
physical replay at the same final transcript. -/
theorem physicalRawOuterOperator_eq_suffix (m : ℕ → ℕ) (V : ℕ → Type*) [∀ k, Fintype (V k)]
    (W : ∀ k, Matrix (cvqcPrivate1_Word (m k) × V (k+1)) (V k) ℂ)
    (M : ∀ k, (∀ i : Fin k, cvqcPrivate1_Word (m i)) → Matrix (cvqcPrivate1_Word (m k) × V (k+1)) (cvqcPrivate1_Word (m k) × V (k+1)) ℂ)
    (initial : Matrix (V 0) (V 0) ℂ) (t : ∀ j, cvqcPrivate1_View m j) (k h : ℕ) :
    let G := physicalRawOuterOperator m V W M initial
    let A j := M j (fun i => (t i).2)
    let r j := (t j).2
    loadedSuffixOuter m V W A r k h (physicalRawOuterMaskTail m t k h) (G k (fun i => t i)) =
      G (physicalReadPathEnd k h) (fun i => t i) := by
  dsimp only
  let G := physicalRawOuterOperator m V W M initial
  let A (j : ℕ) := M j (fun i => (t i).2)
  let r (j : ℕ) := (t j).2
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let J := A k * (W k * G k (fun i => t i) * (W k)ᴴ)
    change loadedSuffixOuter m V W A r (k+1) h (physicalRawOuterMaskTail m t (k+1) h)
      (retainedPauliResidual (keepMeasuredWord J) (t k).1 (t k).2) =
      G (physicalReadPathEnd (k+1) h) (fun i => t i)
    have hStep := physicalRawOuterOperator_snoc m V W M initial k (fun i => t i) (t k)
    rw [cvqcPrivate1_originalPrefix_snoc] at hStep
    change G (k+1) (fun i => t i) = retainedPauliResidual (keepMeasuredWord J) (t k).1 (t k).2 at hStep
    rw [← hStep]
    exact ih (k+1)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeClearHistoryWeights


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open TrapCode
open scoped Classical

private def cvqcPrivate2_stagePrefix (s : Fin 11) : Finset (Fin 10) :=
  Finset.univ.filter fun i => i.val < s.val

private theorem cvqcPrivate2_stagePrefix_succ (s : Fin 10) :
    cvqcPrivate2_stagePrefix s.succ = insert s (cvqcPrivate2_stagePrefix s.castSucc) := by
  ext j
  simp only [cvqcPrivate2_stagePrefix, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
    Fin.val_castSucc, Finset.mem_insert]
  exact ⟨fun h => if h' : j = s then .inl h' else .inr (by
    have hn : j.val ≠ s.val := fun e => h' (Fin.ext e)
    omega), fun h => by
      rcases h with rfl | h <;> omega⟩

/-- The full chronological raw-record coefficient is the product of the
ten factored native physical coefficients. -/
theorem nativeUseClearHistoryFactor_prod (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (q : NativeUseClearHistory v) (w : NativeUseClearWords v) :
    nativeUseClearHistoryFactor v split tr π b q w 10 =
      ∏ s : Fin 10, nativeUseGroupGain v split tr π b (nativeUseLayerGroup s) (q s) (w s) := by
  let g (s : Fin 10) := nativeUseGroupGain v split tr π b (nativeUseLayerGroup s) (q s) (w s)
  have h (s : Fin 11) : nativeUseClearHistoryFactor v split tr π b q w s = ∏ j ∈ cvqcPrivate2_stagePrefix s, g j := by
    induction s using Fin.induction with
    | zero =>
      change 1 = ∏ j ∈ cvqcPrivate2_stagePrefix 0, g j
      simp [cvqcPrivate2_stagePrefix]
    | succ s ih =>
      change nativeUseClearHistoryFactor v split tr π b q w s.castSucc * g s = _
      rw [ih, cvqcPrivate2_stagePrefix_succ, Finset.prod_insert (by simp [cvqcPrivate2_stagePrefix]), mul_comm]
  rw [h]
  have ht : cvqcPrivate2_stagePrefix 10 = .univ := by
    ext j
    simp only [cvqcPrivate2_stagePrefix, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact j.isLt
  rw [ht]

/-- The exact allowed inner raw words at every original physical cut of
one invocation. -/
abbrev NativeUseCompatibleHistory (v : ℕ) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) :=
  ∀ s : Fin 10, ↥(nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s))

/-- The retained local history has the correct conditional weight after
summing all its compatible inner words, with fixed outer Fourier masks. -/
theorem nativeUseClearHistoryFactor_weight (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (q : NativeUseClearHistory v)
    (hLow : ∀ s : Fin 10, nativeUseGroupLowWeight v (nativeUseLayerGroup s) (q s)) :
    (∑ y : NativeUseCompatibleHistory v π b,
      ‖nativeUseClearHistoryFactor v split tr π b q (fun s => (y s).1) 10‖ ^ 2) =
      ∏ s : Fin 10, if nativeUseGroupPasses v π (nativeUseLayerGroup s) (q s) then
        nativeUseGroupIdealWeight (nativeUseLayerGroup s) else 0 := by
  simp only [nativeUseClearHistoryFactor_prod, norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (j : Fin 10) (a : ↥(nativeUseGroupAcceptSet v π b (nativeUseLayerGroup j))) =>
    ‖nativeUseGroupGain v split tr π b (nativeUseLayerGroup j) (q j) a‖ ^ 2)]
  apply Finset.prod_congr rfl
  intro j _
  exact (Finset.sum_coe_sort (nativeUseGroupAcceptSet v π b (nativeUseLayerGroup j))
    (fun a => ‖nativeUseGroupGain v split tr π b (nativeUseLayerGroup j) (q j) a‖ ^ 2)).trans
      (nativeUseGroupGain_weight v split tr π b (nativeUseLayerGroup j) (q j) (hLow j))

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLayerRefinementWeight


set_option autoImplicit false
set_option maxRecDepth 4000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Classical

private abbrev cvqcPrivate3_W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

private def cvqcPrivate3_groupBellPairs : NativeUseGroup → ℕ
  | .hadamard _ => 1
  | .controlled _ => 8
  | .direct _ => 0

private theorem cvqcPrivate3_nativeUseGroupIdealWeight_eq_base (g : NativeUseGroup) :
    nativeUseGroupIdealWeight g = (1/4 : ℝ)^(cvqcPrivate3_groupBellPairs g) := by
  cases g with
  | hadamard h => simp [nativeUseGroupIdealWeight, cvqcPrivate3_groupBellPairs]
  | direct d => rfl
  | controlled c =>
    have hScale : plusTrapScale (Fin 2) = (2 : ℂ)⁻¹ := by
      unfold plusTrapScale
      rw [Fintype.card_fin, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [nativeUseGroupIdealWeight, hScale, norm_pow, norm_inv, Complex.norm_ofNat]
    norm_num [cvqcPrivate3_groupBellPairs]

/-- One original invocation executes the 28 Bell pairs and three
direct reads accounted for by its complete decoded record. -/
theorem nativeUseLocalIdealWeight_eq :
    (∏ s : Fin 10, nativeUseGroupIdealWeight (nativeUseLayerGroup s)) * (1/8 : ℝ) =
      (Fintype.card UseDecodedRecord : ℝ)⁻¹ := by
  have hCount : (∑ s : Fin 10, cvqcPrivate3_groupBellPairs (nativeUseLayerGroup s)) = 28 := by decide
  simp only [cvqcPrivate3_nativeUseGroupIdealWeight_eq_base,Finset.prod_pow_eq_pow_sum,hCount,card_useDecodedRecord]
  norm_num

private noncomputable def cvqcPrivate3_layerBellCount (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => cvqcPrivate3_groupBellPairs (nativeUseLayerGroup k) + cvqcPrivate3_layerBellCount (k+1) h

private theorem cvqcPrivate3_layerBellCount_full : cvqcPrivate3_layerBellCount 0 (14*10) = 28*14 := by decide

/-- The underlying plaintext check on the complete recovered grouped tape.
It includes the strict syndrome test and the trap support test. -/
def nativeUseLayerTapePasses (v : ℕ) (π : Equiv.Perm (Positions v)) :
    (k h : ℕ) → FutureUseMasks (nativeUseLayerGroupWidth v) k h → Prop
  | _, 0, _ => True
  | k, h+1, q =>
      (∃ hk : k < 14*10,
        let i : Fin (14*10) := ⟨k,hk⟩
        let E := nativeUseLayerWordEquiv v i
        nativeUseGroupPasses v π (nativeUseLayerGroup (nativeUseLayerAddress i).2) ((E.prodCongr E) q.1)) ∧
      nativeUseLayerTapePasses v π (k+1) h q.2

private theorem cvqcPrivate3_nativeUseLayerIdealTapeWeight_eq (v : ℕ) (π : Equiv.Perm (Positions v))
    (k h : ℕ) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h) :
    nativeUseLayerIdealTapeWeight v π k h q =
      if nativeUseLayerTapePasses v π k h q then (1/4 : ℝ)^(cvqcPrivate3_layerBellCount k h) else 0 := by
  induction h generalizing k with
  | zero => simp [nativeUseLayerIdealTapeWeight, nativeUseLayerTapePasses, cvqcPrivate3_layerBellCount]
  | succ h ih =>
    by_cases hk : k < 14*10
    · let i : Fin (14*10) := ⟨k,hk⟩
      let E := nativeUseLayerWordEquiv v i
      let g := nativeUseLayerGroup (nativeUseLayerAddress i).2
      let pass := nativeUseGroupPasses v π g ((E.prodCongr E) q.1)
      have he : (∃ hk : k < 14*10,
          let j : Fin (14*10) := ⟨k,hk⟩
          let F := nativeUseLayerWordEquiv v j
          nativeUseGroupPasses v π (nativeUseLayerGroup (nativeUseLayerAddress j).2) ((F.prodCongr F) q.1)) ↔ pass :=
        ⟨fun h => h.choose_spec, fun h => ⟨hk,h⟩⟩
      rw [nativeUseLayerIdealTapeWeight, dif_pos hk, ih, nativeUseLayerTapePasses, he]
      change ((if pass then nativeUseGroupIdealWeight g else 0) *
        if nativeUseLayerTapePasses v π (k+1) h q.2 then (1/4 : ℝ)^cvqcPrivate3_layerBellCount (k+1) h else 0) = _
      have hg : nativeUseLayerGroup k = g := nativeUseLayerGroup_eq_local i
      rw [cvqcPrivate3_nativeUseGroupIdealWeight_eq_base, cvqcPrivate3_layerBellCount, hg, pow_add]
      by_cases hPass : pass <;> by_cases hTail : nativeUseLayerTapePasses v π (k+1) h q.2 <;>
        simp [hPass,hTail]
    · simp [nativeUseLayerIdealTapeWeight, nativeUseLayerTapePasses, hk]

/-- The exact ideal low-weight scalar is either zero or the reciprocal of
the number of complete decoded refinements. This includes the intrinsic
probability of the three direct measurement outcomes at every invocation. -/
theorem nativeUseLayerIdealRefinementWeight_eq (v : ℕ) (π : Equiv.Perm (Positions v))
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)) :
    nativeUseLayerIdealTapeWeight v π 0 (14*10) q * (1/8 : ℝ)^14 =
      if nativeUseLayerTapePasses v π 0 (14*10) q
      then (Fintype.card (Fin 14 → UseDecodedRecord) : ℝ)⁻¹ else 0 := by
  rw [cvqcPrivate3_nativeUseLayerIdealTapeWeight_eq, cvqcPrivate3_layerBellCount_full, Fintype.card_fun,
    Fintype.card_fin, card_useDecodedRecord]
  split
  · have h4 : (1/4 : ℝ) = ((2:ℝ)^2)⁻¹ := by norm_num
    have h8 : (1/8 : ℝ) = ((2:ℝ)^3)⁻¹ := by norm_num
    rw [h4, h8, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← mul_inv_rev, ← pow_add]
    simp only [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  · exact zero_mul _

/-- Summing all complete decoded records for one low-weight outer history
gives at most one complete ideal copy. The same bound holds even if
earlier checks have selected this Fourier history and permutation. -/
theorem nativeUseLayerIdealRefinementWeight_total_le (v : ℕ) (π : Equiv.Perm (Positions v))
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)) :
    (∑ _ : Fin 14 → UseDecodedRecord, nativeUseLayerIdealTapeWeight v π 0 (14*10) q * (1/8 : ℝ)^14) ≤ 1 := by
  simp only [nativeUseLayerIdealRefinementWeight_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hCard : (Fintype.card (Fin 14 → UseDecodedRecord) : ℝ) ≠ 0 := by
    rw [Fintype.card_fun, card_useDecodedRecord]
    positivity
  split
  · exact le_of_eq (mul_inv_cancel₀ hCard)
  · simp

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalLocalClearMass


set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 4800
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Classical

private theorem cvqcPrivate4_originalBranchScale_sq : ‖(branchScale : ℂ)‖ ^ 2 = (1/8 : ℝ) := by
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,branchScale,inv_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8),one_div]

private theorem cvqcPrivate4_originalUseClearLower_norm (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2) :
    (∑ l : RegisterBasis v 6, ‖nativeUseClearLower v tr 3 l‖ ^ 2) = 1 := by
  have h := congrArg Complex.re (nativeUseClearLower_weight v 3 tr)
  simp only [Complex.re_sum,Complex.one_re] at h
  have hEntry (a : ℂ) : (star a * a).re = ‖a‖ ^ 2 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simpa only [hEntry] using h

/-- A low local original invocation, including its actual six lower
packets, spends at most its uniform share of the complete decoder
records for an arbitrary fixed local Fourier history. -/
theorem nativeUseLocalClearMass_le (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (q : NativeUseClearHistory v)
    (hLow : ∀ s : Fin 10, nativeUseGroupLowWeight v (nativeUseLayerGroup s) (q s)) :
    (∑ y : NativeUseCompatibleHistory v π b, ∑ l : RegisterBasis v 6,
      ‖nativeUseClearHistoryFactor v split tr π b q (fun s => (y s).1) 10 *
        (branchScale : ℂ) * nativeUseClearLower v tr 3 l‖ ^ 2) ≤
      (Fintype.card UseDecodedRecord : ℝ)⁻¹ := by
  simp only [norm_mul,mul_pow,← Finset.mul_sum,cvqcPrivate4_originalUseClearLower_norm,mul_one,
    ← Finset.sum_mul,cvqcPrivate4_originalBranchScale_sq]
  rw [nativeUseClearHistoryFactor_weight v split tr π b q hLow,← nativeUseLocalIdealWeight_eq]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply Finset.prod_le_prod
  · intro s _
    split
    · cases nativeUseLayerGroup s <;> simp only [nativeUseGroupIdealWeight] <;> positivity
    · exact le_rfl
  · intro s _
    split
    · exact le_rfl
    · cases nativeUseLayerGroup s <;> simp only [nativeUseGroupIdealWeight] <;> positivity

end QSampVerif.CCZInjection

end


