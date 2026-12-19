-- Prove2me | Definitions.hex_d2.hex_51.Def_CVQC_CCZ_0b526b9bcf
-- name    : CVQC_CCZ_0b526b9bcf
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:15:30.696196+00:00
-- url     : https://prove2.me/theorems/d2510212-012e-5195-8941-d036e22f3ea2
-- title:
--   CCZ Native Original One Bad Coefficient Mass
-- statement:
--   - **CCZ Native Original One Bad Coefficient Mass.** On a fixed original first-decoder-high or completely low tape, the exact lower/syndrome coefficients of the one-bad physical node spend at most one. The thirteen low calls keep their own original decoded records while the flagged child follows its arbitrary Kraus map.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalOneBadCoefficientMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOneBadCoefficientMass.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOneBadCoefficientMass.lean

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

import Definitions.hex_91.hex_fe.Def_CVQC_CCZ_2f45134d71
import Definitions.hex_3d.hex_ad.Def_CVQC_CCZ_8894990383
import Definitions.hex_ce.hex_d7.Def_CVQC_CCZ_c51c84f76f
import Definitions.hex_cd.hex_ce.Def_CVQC_CCZ_b222abb513



set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 8300
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev N := 14*10
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N
private abbrev UseWord (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev Local (v : ℕ) (π : Equiv.Perm (Positions v)) :=
  Σ b : UseDecodedRecord, NativeUseCompatibleHistory v π b × RegisterBasis v 6
private abbrev Full (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) :=
  Σ b : Fin 14 → UseDecodedRecord, Outcomes v split tr π raw b × (Fin 14 → RegisterBasis v 6)

@[instance_reducible] private noncomputable def originalRefinementFintype (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) : Fintype (Full v split tr π raw) := by
  letI (b : Fin 14 → UseDecodedRecord) : Fintype (Outcomes v split tr π raw b) :=
    futureUseOutcomesFintype _ _ _ _ _
  unfold Full
  infer_instance

private theorem sum_embedding_le {A B : Type*} [Fintype A] [Fintype B]
    (e : A ↪ B) (f : B → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x : A, f (e x)) ≤ ∑ y : B, f y := by
  calc
    _ = ∑ z ∈ Finset.univ.map e, f z := (Finset.sum_map ..).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hf x)

private theorem nativeUseBareBranchOfTable_restrict (v : ℕ) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (T U : ∀ s : Fin 10, ↥(nativeUseBareAccept v π b s 0)) (k h : ℕ) (hk : k+h ≤ 10)
    (he : nativeUseBareBranchOfTable v π b T k h hk = nativeUseBareBranchOfTable v π b U k h hk)
    (j : Fin 10) (h₀ : k ≤ j.val) (h₁ : j.val < k+h) : T j = U j := by
  induction h generalizing k with
  | zero => omega
  | succ h ih =>
    let k₀ : Fin 10 := ⟨k,by omega⟩
    change (T k₀,nativeUseBareBranchOfTable v π b T (k+1) h (by omega)) =
      (U k₀,nativeUseBareBranchOfTable v π b U (k+1) h (by omega)) at he
    by_cases hj : k = j.val
    · have hK : k₀ = j := Fin.ext hj
      exact hK ▸ congrArg Prod.fst he
    · exact ih (k+1) (by omega) (congrArg Prod.snd he) (by omega) (by omega)

private noncomputable def localWordsFromCompatible (v : ℕ) (π : Equiv.Perm (Positions v))
    (b : UseDecodedRecord) (w : NativeUseCompatibleHistory v π b) : NativeUseBareBranchWords v π b 0 10 :=
  nativeUseBareBranchOfTable v π b (fun s => (originalNativeUseCompatibleOutcome v π b s).symm (w s)) 0 10 (by decide)

private theorem localWordsFromCompatible_injective (v : ℕ) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) :
    Function.Injective (localWordsFromCompatible v π b) := by
  intro y z h
  funext s
  apply (originalNativeUseCompatibleOutcome v π b s).symm.injective
  exact nativeUseBareBranchOfTable_restrict v π b _ _ 0 10 (by decide) h s (Nat.zero_le _) s.isLt

private noncomputable def localInvocationRefinements (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (j : Full v split tr π raw) (i : Fin 14) : Local v π :=
  ⟨j.1 i,(fun s => originalNativeUseCompatibleOutcome v π (j.1 i) s
    (nativeUseLocalOutcomeTable v split tr π raw j.1 i j.2.1 s)),j.2.2 i⟩

private theorem localInvocationRefinements_injective (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) :
    Function.Injective (localInvocationRefinements v split tr π raw) := by
  rintro ⟨b,y,l⟩ ⟨c,z,m⟩ h
  have hB : b = c := funext fun i => congrArg Sigma.fst (congrFun h i)
  subst c
  have hPair (i : Fin 14) : (⟨b i, (fun s => originalNativeUseCompatibleOutcome v π (b i) s
      (nativeUseLocalOutcomeTable v split tr π raw b i y s)),l i⟩ : Local v π) =
      ⟨b i,(fun s => originalNativeUseCompatibleOutcome v π (b i) s
        (nativeUseLocalOutcomeTable v split tr π raw b i z s)),m i⟩ := congrFun h i
  have hProd (i : Fin 14) :=
    (Sigma.mk.inj_iff.mp (hPair i)).2
  have hY : y = z := by
    apply nativeUseLocalOutcomeTables_injective v split tr π raw b
    funext i s
    apply (originalNativeUseCompatibleOutcome v π (b i) s).injective
    exact congrFun (congrArg Prod.fst (eq_of_heq (hProd i))) s
  have hL : l = m := funext fun i => congrArg Prod.snd (eq_of_heq (hProd i))
  rw [hY,hL]

private theorem independentInvocationMass_le {J A : Type*} [Fintype J] [Fintype A]
    (f : J → A → ℝ)
    (hNonneg : ∀ j, 0 ≤ ∑ a, f j a) (hSum : ∀ j, (∑ a, f j a) ≤ 1) :
    (∑ z : J → A, ∏ j, f j (z j)) ≤ 1 := by
  rw [← Fintype.prod_sum f]
  exact (Finset.prod_le_prod (fun j _ => hNonneg j) (fun j _ => hSum j)).trans_eq Finset.prod_const_one

private theorem sum_embedding_prod_le {H J A : Type*} [Fintype H] [Fintype J] [Fintype A]
    (e : H ↪ (J → A)) (f : J → A → ℝ)
    (hNonneg : ∀ j a, 0 ≤ f j a) (hSum : ∀ j, (∑ a, f j a) ≤ 1) :
    (∑ z : H, ∏ j, f j ((e z) j)) ≤ 1 := by
  let g (z : J → A) := ∏ j, f j (z j)
  have hg (z : J → A) : 0 ≤ g z := Finset.prod_nonneg fun j _ => hNonneg j (z j)
  exact (sum_embedding_le e g hg).trans
    (independentInvocationMass_le f (fun i => Finset.sum_nonneg fun a _ => hNonneg i a) hSum)

private theorem localSigmaSum_le {J : Type*} {A : J → Type*} {B : Type*}
    [Fintype J] [∀ j, Fintype (A j)] [Fintype B]
    (f : (Σ j, A j × B) → ℝ) (c : ℝ)
    (h : ∀ j, (∑ x : A j, ∑ y : B, f ⟨j,x,y⟩) ≤ c) :
    (∑ j, f j) ≤ ∑ _ : J, c := by
  rw [Fintype.sum_sigma' (fun j x => f ⟨j,x⟩)]
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun j _ => h j

set_option linter.style.haveILetI false in
/-- On a fixed original first-decoder-high or completely low tape,
the exact lower/syndrome coefficients of the one-bad physical node
spend at most one. The thirteen low calls keep their own original
decoded records while the flagged child follows its arbitrary Kraus map. -/
theorem originalNodeOneBadBellScalar_total_le (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (bad : Fin 14) (q : Mask v) (magic : CoordinateTriple v → ℂ)
    (syn : SyndromeRegisters (Pad (Positions v)))
    (hLow : ∀ i : NativeUseOtherInvocations bad, nativeUseLayerLocallyLow v i 0 N q)
    (hMagic : nativePlainMass magic ≤ 1) :
    (∑ s ∈ nativeOriginalSyndromeAccept v π,
      ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b, ∑ l : Fin 14 → RegisterBasis v 6,
        ‖originalNodeOneBadBellScalar split tr π raw b bad q y magic s syn l‖ ^ 2) ≤ 1 := by
  letI := originalRefinementFintype v split tr π raw
  let T : Full v split tr π raw ↪ (Fin 14 → Local v π) :=
    ⟨localInvocationRefinements v split tr π raw,localInvocationRefinements_injective v split tr π raw⟩
  let B (a : Local v π) := localWordsFromCompatible v π a.1 a.2.1
  let K (a : Local v π) := nativeUseBadWorkingKraus v split tr π magic (nativeUseOneBadLocalMask v bad q)
    a.1 (B a) a.2.2 * nativeUseBadIdealCCZ v
  let badMass (a : Local v π) := ‖oneBadCoefficient v bad (K a) (unpermuteSyndromeFlips π syn)‖ ^ 2
  let goodMass (i : Fin 14) (a : Local v π) :=
    ‖nativeUseClearHistoryFactor v split tr π a.1 (originalNativeUseLocalPaulis v i q) (fun s => (a.2.1 s).val) 10 *
      (branchScale : ℂ) * nativeUseClearLower v tr 3 a.2.2‖ ^ 2
  let f (i : Fin 14) (a : Local v π) : ℝ := if i = bad then badMass a else goodMass i a
  have hBad : (∑ a : Local v π, badMass a) ≤ 1 := by
    let A := (b : UseDecodedRecord) × (NativeUseBareBranchWords v π b 0 10 × RegisterBasis v 6)
    let e : Local v π ↪ A := ⟨fun a => ⟨a.1,B a,a.2.2⟩,by
      rintro ⟨b,y,l⟩ ⟨c,z,m⟩ he
      have h : b = c := congrArg Sigma.fst he
      subst c
      have hP := eq_of_heq (Sigma.mk.inj_iff.mp he).2
      have hY : y = z := localWordsFromCompatible_injective v π b (congrArg Prod.fst hP)
      have hL : l = m := congrArg Prod.snd hP
      rw [hY,hL]⟩
    let w (a : A) := ‖oneBadCoefficient v bad
      (nativeUseBadWorkingKraus v split tr π magic (nativeUseOneBadLocalMask v bad q)
        a.1 a.2.1 a.2.2 * nativeUseBadIdealCCZ v) (unpermuteSyndromeFlips π syn)‖ ^ 2
    exact (sum_embedding_le e w (fun _ => sq_nonneg _)).trans
      (nativeUseBadPostCCZ_coefficient_mass_le v split tr π bad magic (nativeUseOneBadLocalMask v bad q)
        hMagic (fun _ => unpermuteSyndromeFlips π syn))
  have hGood (i : Fin 14) (hi : i ≠ bad) : (∑ a : Local v π, goodMass i a) ≤ 1 := by
    let c := (Fintype.card UseDecodedRecord : ℝ)⁻¹
    have hBound (b : UseDecodedRecord) :
        (∑ y : NativeUseCompatibleHistory v π b, ∑ l : RegisterBasis v 6, goodMass i ⟨b,y,l⟩) ≤ c :=
      nativeUseLocalClearMass_le v split tr π b (originalNativeUseLocalPaulis v i q)
        (originalNativeUseLocalPaulis_low v i q (hLow ⟨i,hi⟩))
    have hL := localSigmaSum_le (J := UseDecodedRecord) (A := NativeUseCompatibleHistory v π)
      (B := RegisterBasis v 6) (goodMass i) c hBound
    have hc : (∑ _ : UseDecodedRecord, c) = 1 := by simp [c]
    exact hL.trans_eq hc
  have hNonneg (i : Fin 14) (a : Local v π) : 0 ≤ f i a := by
    unfold f
    split <;> exact sq_nonneg _
  have hBudget (i : Fin 14) : (∑ a, f i a) ≤ 1 := by
    by_cases hi : i = bad
    · simpa only [f,if_pos hi] using hBad
    · simpa only [f,if_neg hi] using hGood i hi
  let g (z : Fin 14 → Local v π) := ∏ i, f i (z i)
  have hCore := sum_embedding_prod_le (H := Full v split tr π raw) (J := Fin 14) (A := Local v π)
    T f hNonneg hBudget
  have hPoint (s : NativeMeasuredWord (36*(3*7^v))) (b : Fin 14 → UseDecodedRecord)
      (y : Outcomes v split tr π raw b) (l : Fin 14 → RegisterBasis v 6) :
      ‖originalNodeOneBadBellScalar split tr π raw b bad q y magic s syn l‖ ^ 2 =
        ‖originalClearSyndromePauliScalar π s syn‖ ^ 2 * g (T ⟨b,y,l⟩) := by
    let a := T ⟨b,y,l⟩
    have hWords : B (a bad) = nativeUseOneBadLocalWords v split tr π raw b bad y := by
      unfold B a localWordsFromCompatible
      apply congrArg (fun t => nativeUseBareBranchOfTable v π (b bad) t 0 10 (by decide))
      funext s
      exact Equiv.symm_apply_apply _ _
    have hOther (i : NativeUseOtherInvocations bad) : f i.1 (a i.1) =
        ‖nativeUseLayerInvocationGain v split tr π raw b i.1 0 N (by decide) q y *
          (branchScale : ℂ) * nativeUseClearLower v tr 3 (l i.1)‖ ^ 2 := by
      simp only [f,if_neg i.2,goodMass]
      rw [nativeUseLayerInvocationGain_eq_local]
      rfl
    have hSplit : g a = badMass (a bad) * (∏ i : NativeUseOtherInvocations bad, f i.1 (a i.1)) := by
      unfold g
      rw [Fintype.prod_eq_mul_prod_compl bad]
      have hOtherSet : ∏ i ∈ ({bad} : Finset (Fin 14))ᶜ, f i (a i) =
          ∏ i : NativeUseOtherInvocations bad, f i.1 (a i.1) :=
        Finset.prod_subtype _ (fun _ => by simp) _
      rw [hOtherSet]
      simp only [f,if_true]
    rw [show T ⟨b,y,l⟩ = a from rfl,hSplit]
    simp only [hOther,originalNodeOneBadBellScalar,norm_mul,mul_pow,
      nativeUseOtherBranchGain,oneBadGoodLower,norm_prod,← Finset.prod_pow,Finset.prod_mul_distrib]
    have hK : K (a bad) = nativeUseBadWorkingKraus v split tr π magic (nativeUseOneBadLocalMask v bad q)
        (b bad) (nativeUseOneBadLocalWords v split tr π raw b bad y) (l bad) * nativeUseBadIdealCCZ v := by
      unfold K
      rw [hWords]
      rfl
    dsimp only [badMass]
    rw [hK]
    ring
  calc
    _ = ∑ s ∈ nativeOriginalSyndromeAccept v π, ‖originalClearSyndromePauliScalar π s syn‖ ^ 2 *
        ∑ j : Full v split tr π raw, g (T j) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_sigma' (fun b z => g (T ⟨b,z⟩))]
      simp only [hPoint,Fintype.sum_prod_type,Finset.mul_sum]
    _ ≤ ∑ s ∈ nativeOriginalSyndromeAccept v π, ‖originalClearSyndromePauliScalar π s syn‖ ^ 2 := by
      exact Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right (sq_nonneg _) hCore
    _ ≤ _ := originalClearSyndromePauliScalar_accepted_weight_le π syn

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


