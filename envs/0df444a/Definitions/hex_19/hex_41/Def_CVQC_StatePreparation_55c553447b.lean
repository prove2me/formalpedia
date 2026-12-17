-- Prove2me | Definitions.hex_19.hex_41.Def_CVQC_StatePreparation_55c553447b
-- name    : CVQC_StatePreparation_55c553447b
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T03:37:24.183581+00:00
-- url     : https://prove2.me/theorems/19419469-f641-5373-bc98-7ec171e2648c
-- title:
--   Public routing and tag-round execution for honest remote state preparation
-- statement:
--   - **RSP Honest MBQC Public.** Both interpreters and the affine attempt stride follow from public bounds, leaving the retained IDs as a runtime tag-round input.
--
--   The corresponding formal source files are [Lem_QSampVerif_RSPHonestMBQCPublic](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestMBQCPublic.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestMBQCPublic.lean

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

import Definitions.hex_0c.hex_91.Def_CVQC_StatePreparation_f0ea8aa789
import Definitions.hex_e5.hex_df.Def_CVQC_StatePreparation_fc0af10d2e



set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeEvalProgram HonestSourceEval
open BoundedStackExecution UnaryTupleArithmetic Turing

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {f tagFn : Str → Str}
variable (B : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (B.tm.Γ k)]
variable (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]

/-- Both interpreters and the affine attempt stride follow from public
bounds, leaving the retained IDs as a runtime tag-round input. -/
def rspPublicRoutedSchedule (params : PublicSource) (r attempts : ℕ) (hK : 11 ≤ params.circuit.k) :
    HonestRSPSchedule r :=
  let A := B.toTM2ComputableAux
  let source := params.bounds B
  let stride := scheduleWidth A source questionCap
  let tag := rspRoutedTagBounds M r attempts stride (source.pipeline.width A)
  HonestRSPSchedule.fromSource A tag attempts source questionCap hK (Nat.le_refl _) rfl (Nat.le_add_right ..)

def rspPublicRoutedInput (params : PublicSource) (r attempts : ℕ) (copies : List MBQCDimensions) : Str :=
  tup [params.serialInput, unary r, unary attempts, tup (copies.map MBQCDimensions.code)]

omit [∀ k, Fintype (M.tm.Γ k)] in
theorem rspPublicRoutedSchedule_data_fit (params : PublicSource) (r N : ℕ) (hK : 11 ≤ params.circuit.k)
    (copies : List MBQCDimensions) (hCopies : mbqcVertexCount copies ≤ r * r) :
    let d := rspPublicRoutedSchedule B M params r N hK
    d.attempts * d.tag.stride + mbqcVertexCount copies ≤ d.tag.pipeline.data :=
  Nat.add_le_add_left hCopies _

set_option maxRecDepth 12000 in
/-- Emit all public source bounds and both prover layouts from the original
source resource record, side, attempts and ordered copy dimensions. -/
theorem rspPublicRoutedInput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (params : PublicSource) (r N : ℕ) (hK : 11 ≤ params.circuit.k) (copies : List MBQCDimensions),
      f (rspPublicRoutedInput params r N copies) =
        routedSourceMBQCInput M.toTM2ComputableAux (rspPublicRoutedSchedule B M params r N hK) copies := by
  let A := B.toTM2ComputableAux
  let T := M.toTM2ComputableAux
  obtain ⟨bounds, hBounds, hb⟩ := PublicSource.bounds_polytime B
  obtain ⟨attempt, hAttempt, ha⟩ := twoStepProver_polytime A questionCap
  obtain ⟨tags, hTags, ht⟩ := rspRoutedTagBounds_polytime M
  choose field hField hf using (fun j : Fin 4 => tupField_polytime j)
  obtain ⟨read, hRead, hReadEq⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨srcWidth, hSrcWidth, hs⟩ := add
    (compilerWidth_hasProgram A (argument (k := 8) 0) (argument 1))
    (width_hasProgram (argument 2) (argument 3) (argument 4))
  obtain ⟨tagWidth, hTagWidth, hw⟩ := compilerWidth_hasProgram T (argument (k := 7) 0) (argument 1)
  obtain ⟨area, hArea, hz⟩ := mul (argument (k := 2) 0) (argument 1)
  let cfg := bounds ∘ field 0
  let encode := attempt ∘ cfg
  let stride := read ∘ encode
  let base := srcWidth ∘ read ∘ cfg
  have hCfg : PolyTimeComputable cfg := hBounds.comp (hField 0)
  have hEncode : PolyTimeComputable encode := hAttempt.comp hCfg
  have hStride : PolyTimeComputable stride := hRead.comp hEncode
  have hBase : PolyTimeComputable base := hSrcWidth.comp (hRead.comp hCfg)
  let tagInput (w : Str) := tup [field 1 w, field 2 w, stride w, base w]
  have hTagInput : PolyTimeComputable tagInput := by
    apply tuple_polytime [field 1, field 2, stride, base]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hField 1
    · exact hField 2
    · exact hStride
    · exact hBase
  let tag := tags ∘ tagInput
  have hTag : PolyTimeComputable tag := hTags.comp hTagInput
  let region (w : Str) := area (tup [field 2 w, stride w])
  have hRegion : PolyTimeComputable region := hArea.comp ((hField 2).tup2 hStride)
  let dataBase (w : Str) := tagWidth (read (tag w)) ++ region w
  have hDataBase : PolyTimeComputable dataBase := (hTagWidth.comp (hRead.comp hTag)).append hRegion
  let front (w : Str) := tup [tag w, field 2 w, stride w, encode w]
  have hFront : PolyTimeComputable front := by
    apply tuple_polytime [tag, field 2, stride, encode]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hTag
    · exact hField 2
    · exact hStride
    · exact hEncode
  refine ⟨fun w => tup [front w, dataBase w, field 3 w], ?_, ?_⟩
  · apply tuple_polytime [front, dataBase, field 3]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hFront
    · exact hDataBase
    · exact hField 3
  · intro params r N hK copies
    let d := rspPublicRoutedSchedule B M params r N hK
    let source := params.bounds B
    let code : Fin 4 → Str := ![params.serialInput, unary r, unary N, tup (copies.map MBQCDimensions.code)]
    let w := rspPublicRoutedInput params r N copies
    have hFieldEq (i : Fin 4) : field i w = code i := hf i code
    have hCfgEq : cfg w = serializationInput source := by
      change bounds (field 0 w) = _
      rw [hFieldEq 0]
      exact hb params
    have hEncodeEq : encode w = d.attempt.encode := by
      change attempt (cfg w) = _
      rw [hCfgEq]
      exact ha source hK
    have hProverWidth (P : Prover) : read P.encode = unary P.n := by
      let a : Fin 2 → Str := ![unary P.n, tup (P.steps.map NativeRoundSerializer.roundCode)]
      change read (tup (List.ofFn a)) = unary P.n
      exact hReadEq a
    have hStrideEq : stride w = unary d.tag.stride := by
      change read (encode w) = _
      have hN : d.attempt.n = d.tag.stride := rfl
      rw [hEncodeEq, ← hN]
      exact hProverWidth d.attempt
    have hBaseEq : base w = unary d.tag.base := by
      change srcWidth (read (cfg w)) = _
      rw [hCfgEq, show read (serializationInput source) = input (roundArgs source) from
        hReadEq ![input (roundArgs source), source.headerCode]]
      exact hs (roundArgs source)
    have hTagEq : tag w = d.tag.serializationInput := by
      change tags (tup [field 1 w, field 2 w, stride w, base w]) = _
      rw [hFieldEq 1, hFieldEq 2, hStrideEq, hBaseEq]
      exact ht r N d.tag.stride d.tag.base
    have hDataEq : dataBase w = unary (routedComputationBase T d) := by
      unfold dataBase region routedComputationBase
      rw [hTagEq, show read d.tag.serializationInput = input d.tag.args from hReadEq ![input d.tag.args, d.tag.header],
        hw, hFieldEq 2, hStrideEq]
      have hRegionEq : area (tup [unary N, unary d.tag.stride]) = unary (N * d.tag.stride) := hz ![N, d.tag.stride]
      change unary (d.tag.pipeline.compilerWidth T) ++ area (tup [unary N, unary d.tag.stride]) = _
      rw [hRegionEq]
      exact (List.replicate_add _ _ true).symm
    have hFrontEq : front w = d.serializationInput := by
      unfold front
      rw [hTagEq, hFieldEq 2, hStrideEq, hEncodeEq]
      rfl
    change tup [front w, dataBase w, field 3 w] = _
    rw [hFrontEq, hDataEq, hFieldEq 3]
    rfl

/-- The full prover encoding is uniform directly in the public resource
record and copy dimensions. -/
theorem rspPublicRoutedMBQCProver_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (params : PublicSource) (r N : ℕ) (hK : 11 ≤ params.circuit.k) (copies : List MBQCDimensions)
      (hCopies : mbqcVertexCount copies ≤ r * r),
      f (rspPublicRoutedInput params r N copies) =
        (routedSourceMBQCProver M.toTM2ComputableAux (rspPublicRoutedSchedule B M params r N hK) copies
          (rspPublicRoutedSchedule_data_fit B M params r N hK copies hCopies)).encode := by
  obtain ⟨setup, hSetup, hs⟩ := rspPublicRoutedInput_polytime B M
  obtain ⟨compile, hCompile, hc⟩ := routedSourceMBQCProver_polytime M.toTM2ComputableAux
  refine ⟨compile ∘ setup, hCompile.comp hSetup, ?_⟩
  intro params r N hK copies hCopies
  change compile (setup (rspPublicRoutedInput params r N copies)) = _
  rw [hs params r N hK copies, hc]

end

end QSampVerif.HNTest.NativeMeasurement


