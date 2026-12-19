-- Prove2me | Definitions.hex_91.hex_fe.Def_CVQC_CCZ_2f45134d71
-- name    : CVQC_CCZ_2f45134d71
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:14:47.97108+00:00
-- url     : https://prove2.me/theorems/91fe7bc8-fb70-5304-a98c-2222a774405e
-- title:
--   CCZ Native Original Invocation Factor
-- statement:
--   - **CCZ Native Original Invocation Factor.** Both local Fourier components of the actual original invocation.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalInvocationFactor](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalInvocationFactor.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalInvocationFactor.lean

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

import Definitions.hex_57.hex_53.Def_CVQC_CCZ_08567f61c4
import Definitions.hex_60.hex_dc.Def_CVQC_CCZ_ef83d89df7



set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Classical

private abbrev N := 14*10
private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

/-- Both local Fourier components of the actual original invocation. -/
noncomputable def originalNativeUseLocalPaulis (v : ℕ) (i : Fin 14) (q : Mask v) :
    NativeUseClearHistory v := fun s =>
  let j := nativeUseLocalCut i s
  let E := nativeUseLocalWordEquiv v i s
  (E.prodCongr E) (futureUseMaskAt v 0 N q j (Nat.zero_le _) j.isLt)

private theorem addressedGain_localCast (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (j : Fin N) (i : Fin 14) (s : Fin 10)
    (h : nativeUseLayerAddress j = (i,s)) (p : W v j × W v j) (w : W v j) :
    let K := nativeUseLayerWordEquiv v j
    let T := Equiv.cast (congrArg (fun t : Fin 10 => W v t) (congrArg Prod.snd h))
    let E := K.trans T
    nativeUseLayerGainAt v split tr π b j p w =
      nativeUseGroupGain v split tr π (b i) (nativeUseLayerGroup s) ((E.prodCongr E) p) (E w) := by
  intro K T E
  have hi := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  dsimp only at hi hs
  subst i
  subst s
  simp only [nativeUseLayerGainAt,dif_pos j.isLt,E,T,Equiv.cast_refl]
  rfl

private theorem originalNativeUseLocalGainAt (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (i : Fin 14) (s : Fin 10) :
    let j := nativeUseLocalCut i s
    nativeUseInvocationGainAt v split tr π raw b i 0 N q y j (Nat.zero_le _) j.isLt =
      nativeUseGroupGain v split tr π (b i) (nativeUseLayerGroup s) (originalNativeUseLocalPaulis v i q s)
        (nativeUseLocalOutcomeTable v split tr π raw b i y s).val := by
  intro j
  have h := nativeUseLocalCut_address i s
  have hi : (nativeUseLayerAddress j).1 = i := congrArg Prod.fst h
  unfold nativeUseInvocationGainAt
  dsimp only
  rw [if_pos hi]
  exact addressedGain_localCast v split tr π b j i s h _ _

/-- Restricting the original invocation gain to its ten selected clocks
recovers its actual local clear history coefficient. -/
theorem nativeUseLayerInvocationGain_eq_local (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (q : Mask v) (y : Outcomes v split tr π raw b) :
    nativeUseLayerInvocationGain v split tr π raw b i 0 N (by decide) q y =
      nativeUseClearHistoryFactor v split tr π (b i) (originalNativeUseLocalPaulis v i q)
        (fun s => (nativeUseLocalOutcomeTable v split tr π raw b i y s).val) 10 := by
  let A (j : Fin N) := nativeUseInvocationGainAt v split tr π raw b i 0 N q y j (Nat.zero_le _) j.isLt
  let E : Fin 14 × Fin 10 ≃ Fin N := finProdFinEquiv
  let R (j : Fin 14) := ∏ s : Fin 10, A (nativeUseLocalCut j s)
  have hChron := nativeUseLayerInvocationGain_eq_product v split tr π raw b i 0 N (by decide) q y
  have hProduct : nativeUseLayerInvocationGain v split tr π raw b i 0 N (by decide) q y = ∏ j : Fin N, A j := by
    refine hChron.trans (Finset.prod_congr rfl fun j _ => ?_)
    let j' : Fin N := ⟨0+j.val,by omega⟩
    have h : j' = j := Fin.ext (Nat.zero_add j.val)
    exact congrArg A h
  rw [hProduct,← E.prod_comp A,Fintype.prod_prod_type]
  change (∏ j, R j) = _
  rw [Finset.prod_eq_single i]
  · let words : NativeUseClearWords v := fun s => (nativeUseLocalOutcomeTable v split tr π raw b i y s).val
    have hFactor := nativeUseClearHistoryFactor_prod v split tr π (b i) (originalNativeUseLocalPaulis v i q) words
    refine (Finset.prod_congr rfl fun s _ => originalNativeUseLocalGainAt v split tr π raw b q y i s).trans hFactor.symm
  · intro j _ hj
    apply Finset.prod_eq_one
    intro s _
    have h : (nativeUseLayerAddress (nativeUseLocalCut j s)).1 = j := congrArg Prod.fst (nativeUseLocalCut_address j s)
    simp only [A,nativeUseInvocationGainAt,h,if_neg hj]
  · intro h
    exact (h (Finset.mem_univ i)).elim

private theorem nativeUseLayerLocallyLow_at (v : ℕ) (i : Fin 14) (k h : ℕ)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (j : Fin N) (h₀ : k ≤ j.val) (h₁ : j.val < k+h)
    (hLow : nativeUseLayerLocallyLow v i k h q) (hI : (nativeUseLayerAddress j).1 = i) :
    nativeUseGroupLowWeight v (nativeUseLayerGroup j) (futureUseMaskAt v k h q j h₀ h₁) := by
  induction h generalizing k with
  | zero => omega
  | succ h ih =>
    by_cases e : k = j.val
    · subst k
      simp only [futureUseMaskAt,cast_eq]
      exact hLow.1 j.isLt hI
    · simp only [futureUseMaskAt,dif_neg e]
      exact ih (k+1) q.2 (by omega) (by omega) hLow.2

private theorem addressedLow_localCast (v : ℕ) (j : Fin N) (i : Fin 14) (s : Fin 10)
    (h : nativeUseLayerAddress j = (i,s)) (p : W v j × W v j)
    (hLow : nativeUseGroupLowWeight v (nativeUseLayerGroup j) p) :
    let K := nativeUseLayerWordEquiv v j
    let E := K.trans (Equiv.cast (congrArg (fun t : Fin 10 => W v t) (congrArg Prod.snd h)))
    nativeUseGroupLowWeight v (nativeUseLayerGroup s) ((E.prodCongr E) p) := by
  intro K E
  have hs := congrArg Prod.snd h
  dsimp only at hs
  subst s
  have hE : E = K := rfl
  rw [hE]
  exact (nativeUseLayerWordEquiv_lowWeight v j p).mpr hLow

/-- The original locally low hypothesis restricts to each of the ten
physical word-pair tests in the invocation's own packet coordinates. -/
theorem originalNativeUseLocalPaulis_low (v : ℕ) (i : Fin 14) (q : Mask v)
    (hLow : nativeUseLayerLocallyLow v i 0 N q) (s : Fin 10) :
    nativeUseGroupLowWeight v (nativeUseLayerGroup s) (originalNativeUseLocalPaulis v i q s) := by
  let j := nativeUseLocalCut i s
  have h := nativeUseLocalCut_address i s
  exact addressedLow_localCast v j i s h _
    (nativeUseLayerLocallyLow_at v i 0 N q j (Nat.zero_le _) j.isLt hLow (congrArg Prod.fst h))

/-- The accepted bare word set and the original group's compatible
clear record are the same at the selected local clock. -/
noncomputable def originalNativeUseCompatibleOutcome (v : ℕ) (π : Equiv.Perm (Positions v))
    (b : UseDecodedRecord) (s : Fin 10) :
    ↥(nativeUseBareAccept v π b s 0) ≃ ↥(nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s)) :=
  (Equiv.refl _).subtypeEquiv fun _ => by
    simp only [Equiv.refl_apply,nativeUseBareAccept,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (nativeUseGroupAcceptSet_mem_iff_decode v π b (nativeUseLayerGroup s) _).symm

end QSampVerif.CCZInjection


