-- Prove2me | Definitions.hex_f7.hex_20.Def_CVQC_CCZ_5a1ac1f293
-- name    : CVQC_CCZ_5a1ac1f293
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:01:29.822497+00:00
-- url     : https://prove2.me/theorems/f720c7d8-524b-52d9-9f1e-79eefa34ce7a
-- title:
--   CCZ Native Local Word Table
-- statement:
--   - **CCZ Native Local Word Table.** Read any chronologically compatible hidden word at its original index while preserving its actual decoder-fiber membership proof.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeLocalWordTable](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLocalWordTable.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLocalWordTable.lean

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

import Definitions.hex_33.hex_11.Def_CVQC_CCZ_68437374af
import Definitions.hex_57.hex_b7.Def_CVQC_CCZ_38d88635b8



set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1250000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev Q (v k : ℕ) := W v k × W v k
private abbrev N := 14*10

/-- Read any chronologically compatible hidden word at its original
index while preserving its actual decoder-fiber membership proof. -/
noncomputable def futureUseOutcomeAt (v : ℕ) (R : ∀ k, W v k) (A : ∀ k, W v k → Finset (W v k)) :
    (k h : ℕ) → FutureUseOutcomes (nativeUseLayerGroupWidth v) R A k h →
      (j : ℕ) → k ≤ j → j < k+h → ↥(A j (R j))
  | _, 0, _, _, _, hEnd => False.elim (by omega)
  | k, h+1, y, j, hj, hEnd =>
    if e : k = j then cast (congrArg (fun l => ↥(A l (R l))) e) y.1
    else futureUseOutcomeAt v R A (k+1) h y.2 j (by omega) (by omega)

/-- Read the exact corresponding Fourier mask at its original cut. -/
noncomputable def futureUseMaskAt (v : ℕ) :
    (k h : ℕ) → FutureUseMasks (nativeUseLayerGroupWidth v) k h →
      (j : ℕ) → k ≤ j → j < k+h → Q v j
  | _, 0, _, _, _, hEnd => False.elim (by omega)
  | k, h+1, q, j, hj, hEnd =>
    if e : k = j then cast (congrArg (Q v) e) q.1
    else futureUseMaskAt v (k+1) h q.2 j (by omega) (by omega)

private theorem rowMatches_of_table (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (loc : ∀ s : Fin 10, W v s)
    (k h : ℕ) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (hTable : ∀ (j : Fin N) (hJ : k ≤ j.val) (hEnd : j.val < k+h), (nativeUseLayerAddress j).1 = i →
      let w := futureUseOutcomeAt v (nativeUseLayerOriginalRawAt v split tr π raw b)
        (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h y j hJ hEnd
      let f := futureUseMaskAt v k h q j hJ hEnd
      nativeUseLayerWordEquiv v j (w.val+f.1) = loc (nativeUseLayerAddress j).2) :
    NativeUseLocalRowMatches v split tr π raw b i loc k h q y := by
  induction h generalizing k with
  | zero => trivial
  | succ h ih =>
    constructor
    · intro j e hi
      subst k
      have hh := hTable j (by omega) (by omega) hi
      simp only [futureUseOutcomeAt,futureUseMaskAt,dif_pos True.intro,cast_eq] at hh
      exact hh
    · apply ih (k+1) q.2 y.2
      intro j hj hEnd hi
      have hh := hTable j (by omega) (by omega) hi
      simpa only [futureUseOutcomeAt,futureUseMaskAt,dif_neg (show k ≠ j.val by omega)] using hh

/-- The unique global cut for one invocation and one of its ten native
reads. -/
def nativeUseLocalCut (i : Fin 14) (s : Fin 10) : Fin N := finProdFinEquiv (i,s)

theorem nativeUseLocalCut_address (i : Fin 14) (s : Fin 10) :
    nativeUseLayerAddress (nativeUseLocalCut i s) = (i,s) := finProdFinEquiv.symm_apply_apply (i,s)

/-- The same physical word at its global clock and local instruction. -/
noncomputable def nativeUseLocalWordEquiv (v : ℕ) (i : Fin 14) (s : Fin 10) : W v (nativeUseLocalCut i s) ≃ W v s :=
  (nativeUseLayerWordEquiv v (nativeUseLocalCut i s)).trans
    (Equiv.cast (congrArg (fun l : Fin 10 => W v l) (congrArg Prod.snd (nativeUseLocalCut_address i s))))

private theorem cast_word_add (v : ℕ) {s t : Fin 10} (e : s = t) (a c : W v s) :
    Equiv.cast (congrArg (fun l : Fin 10 => W v l) e) (a+c) =
      Equiv.cast (congrArg (fun l : Fin 10 => W v l) e) a +
        Equiv.cast (congrArg (fun l : Fin 10 => W v l) e) c := by
  cases e
  rfl

private theorem localWordEquiv_add (v : ℕ) (i : Fin 14) (s : Fin 10) (a c : W v (nativeUseLocalCut i s)) :
    nativeUseLocalWordEquiv v i s (a+c) = nativeUseLocalWordEquiv v i s a + nativeUseLocalWordEquiv v i s c := by
  let j := nativeUseLocalCut i s
  let e := congrArg Prod.snd (nativeUseLocalCut_address i s)
  let E := Equiv.cast (congrArg (fun l : Fin 10 => W v l) e)
  let F := nativeUseLayerWordEquiv v j
  have h : F (a+c) = F a+F c := nativeUseLayerWordEquiv_shift v j a c
  exact (congrArg E h).trans (cast_word_add v e (F a) (F c))

private theorem local_decode_cast (v : ℕ) (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    {i i' : Fin 14} {s s' : Fin 10} (eI : i = i') (eS : s = s') (w : W v s)
    (h : nativeUseDecodeWord v π (nativeUseLayerGroup s) w = some (nativeUseLabel (b i) (nativeUseLayerGroup s))) :
    nativeUseDecodeWord v π (nativeUseLayerGroup s') (Equiv.cast (congrArg (fun l : Fin 10 => W v l) eS) w) =
      some (nativeUseLabel (b i') (nativeUseLayerGroup s')) := by
  cases eI
  cases eS
  exact h

/-- The exceptional invocation's own physical shift table, read from
the original outer Fourier labels. -/
noncomputable def nativeUseLocalMaskTable (v : ℕ) (i : Fin 14)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 N) (s : Fin 10) : W v s :=
  nativeUseLocalWordEquiv v i s (futureUseMaskAt v 0 N q (nativeUseLocalCut i s) (by omega)
    (nativeUseLocalCut i s).isLt).1

/-- The exceptional invocation's own unshifted inner words, retaining
the original compatible decoder refinement at every local cut. -/
noncomputable def nativeUseLocalOutcomeTable (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N) (s : Fin 10) :
    ↥(nativeUseBareAccept v π (b i) s 0) := by
  let j := nativeUseLocalCut i s
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  let z := futureUseOutcomeAt v R A 0 N y j (by omega) j.isLt
  refine ⟨nativeUseLocalWordEquiv v i s z.val,?_⟩
  have ha := (nativeUseLayerOriginalAcceptAt_mem_group v split tr π raw b j (R j) z.val).mp z.property
  have hd := (nativeUseGroupAcceptSet_mem_iff_decode v π (b (nativeUseLayerAddress j).1)
    (nativeUseLayerGroup (nativeUseLayerAddress j).2) (nativeUseLayerWordEquiv v j z.val)).mp ha
  have e := nativeUseLocalCut_address i s
  unfold nativeUseBareAccept
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  unfold nativeUseLocalWordEquiv
  change nativeUseDecodeWord v π (nativeUseLayerGroup s)
    ((Equiv.cast (congrArg (fun l : Fin 10 => W v l) (congrArg Prod.snd e)))
      (nativeUseLayerWordEquiv v j z.val)) = some (nativeUseLabel (b i) (nativeUseLayerGroup s))
  exact local_decode_cast v π b (congrArg Prod.fst e) (congrArg Prod.snd e) _ hd

/-- The selected original local outcome keeps the whole native word
at its unique global clock. -/
theorem nativeUseLocalOutcomeTable_word_injective (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (s : Fin 10)
    (y z : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N)
    (h : nativeUseLocalOutcomeTable v split tr π raw b i y s = nativeUseLocalOutcomeTable v split tr π raw b i z s) :
    let j := nativeUseLocalCut i s
    let R := nativeUseLayerOriginalRawAt v split tr π raw b
    let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
    futureUseOutcomeAt v R A 0 N y j (by omega) j.isLt =
      futureUseOutcomeAt v R A 0 N z j (by omega) j.isLt := by
  intro j R A
  apply Subtype.ext
  apply (nativeUseLocalWordEquiv v i s).injective
  exact congrArg Subtype.val h

private theorem cast_dep_word (v : ℕ) (f : ∀ s : Fin 10, W v s) {s t : Fin 10} (e : s = t) :
    (Equiv.cast (congrArg (fun l : Fin 10 => W v l) e)) (f s) = f t := by
  cases e
  rfl

/-- Restricting the exact original history to one invocation produces
its exact local shifted words; no other invocation's words enter. -/
theorem nativeUseLocalRowMatches_tables (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 N)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N) :
    let words (s : Fin 10) := (nativeUseLocalOutcomeTable v split tr π raw b i y s).val + nativeUseLocalMaskTable v i q s
    NativeUseLocalRowMatches v split tr π raw b i words 0 N q y := by
  dsimp only
  let words (s : Fin 10) := (nativeUseLocalOutcomeTable v split tr π raw b i y s).val + nativeUseLocalMaskTable v i q s
  apply rowMatches_of_table v split tr π raw b i words 0 N q y
  intro j hJ hEnd hi
  obtain ⟨⟨a,s⟩,rfl⟩ := (finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin N).surjective j
  change (nativeUseLayerAddress (nativeUseLocalCut a s)).1 = i at hi
  rw [nativeUseLocalCut_address] at hi
  change a = i at hi
  subst a
  let j := nativeUseLocalCut i s
  let e := congrArg Prod.snd (nativeUseLocalCut_address i s)
  let E := Equiv.cast (congrArg (fun l : Fin 10 => W v l) e)
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  let w := (futureUseOutcomeAt v R A 0 N y j hJ hEnd).val
  let f := (futureUseMaskAt v 0 N q j hJ hEnd).1
  change nativeUseLayerWordEquiv v j (w+f) = words (nativeUseLayerAddress j).2
  apply E.injective
  rw [cast_dep_word v words e]
  exact localWordEquiv_add v i s w f

end QSampVerif.CCZInjection


