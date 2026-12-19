-- Prove2me | Definitions.hex_3c.hex_1a.Def_CVQC_CCZ_3d3967d343
-- name    : CVQC_CCZ_3d3967d343
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:38:52.016194+00:00
-- url     : https://prove2.me/theorems/3c1a8e95-1b5e-501b-9973-558c91c885ea
-- title:
--   CCZ Native Original Node One Bad Input
-- statement:
--   - **CCZ Native Original Node One Bad Input.** On the actual compressed native chart, the one bad invocation acts coherently on the live syndrome coordinate and its six original retired packets. The unopened alternates, decoder ancillas and outside state remain arbitrary joint spectators.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalNodeOneBadInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeOneBadInput.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeOneBadInput.lean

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

import Definitions.hex_49.hex_10.Def_CVQC_CCZ_86be581496
import Definitions.hex_38.hex_2e.Def_CVQC_CCZ_e1272c148e



set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix

private abbrev Cuts := 14*10
private abbrev Tape (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 Cuts

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Spectator := P.OriginalNodeSyndromeSpectators node member
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)

/-- On the actual compressed native chart, the one bad invocation acts
coherently on the live syndrome coordinate and its six original retired
packets. The unopened alternates, decoder ancillas and outside state
remain arbitrary joint spectators. -/
theorem originalNodeCompressedOneBad_syndromeInput
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (q : Tape v)
    (hLow : ∀ i : NativeUseOtherInvocations bad, nativeUseLayerLocallyLow v i 0 Cuts q)
    (y : Outcomes v split tr π raw b) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (magic : CoordinateTriple v → ℂ) (ψ : Blocks Logical → P.Spectator node member → ℂ)
    (A : SyndromeRegisters (Report v → Unit → ℂ)) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let L := P.originalUseSyndromeLowerBank node member
    let g (r : P.Ref node member) :=
      P.originalNodeLoadedSpectators node member ((E (P.syndromeFiberBase node member r)).1).2
    let seed (j : Blocks Logical) (t : P.Load node member) :=
      P.originalLoadedAncillaryAmplitude node member A t * ψ j (P.originalNodeLoadedSpectators node member t)
    let K (r : P.Ref node member) := nativeUseBadWorkingKraus v split tr π magic
      (nativeUseOneBadLocalMask v bad q) (b bad) (nativeUseOneBadLocalWords v split tr π raw b bad y)
      (L r bad) * nativeUseBadIdealCCZ v
    let c (r : P.Ref node member) :=
      nativeUseOtherBranchGain v split tr π raw b bad q y * oneBadGoodLower v tr bad (L r)
    let φ (j : Blocks Logical) (r : P.Ref node member) :=
      c r * (PauliBinary.sign (parity j.1 j.2.1 j.2.2) * ψ j (g r))
    let D (a : RegisterBasis v 42) (r : P.Ref node member) :=
      syndromeLiveOperator bad (K r) (sourceClearSyndromeData v φ) a r
    (fun x => nativeUseLayerArbitraryLoadedBranch v split tr π raw b q y (nativeUseOneBadBareInput v bad magic
      (fun a d r => encodeTrapCoordinate v (fun l t => oneBadOuterLogicalInput bad seed l d t) a r)) (E x).1) =
      ambientPacketState (P.syndromePlace node member) (syndromeReadProduct D A) := by
  intro E L g seed K c φ D
  funext x
  have h := nativeUseOneBadOuter_postUse_syndrome v split tr π raw b bad q hLow y aux magic seed (E x).1
  dsimp only at h
  rw [h]
  let S := ambientPacketBasis (P.syndromePlace node member) x
  let w := syndromeRegisterBasis (Report v) S.1
  let t := ((E x).1).2
  let l := (nativeUseLayerTerminalEquiv v split tr _ (E x).1).1.2
  let f := P.originalLoadedAncillaryAmplitude node member A
  let e := P.originalNodeLoadedSpectators node member
  let ξ (j : Blocks Logical) (s : P.Spectator node member) :=
    PauliBinary.sign (parity j.1 j.2.1 j.2.2) * ψ j s
  have hL : l = L S.2 := P.originalNodeUseTerminalBasis_lowerBank node member split tr x
  have hData : nativeUseLayerSyndromeData v split tr (E x).1 = w.1 :=
    P.originalNodeUseTerminalBasis_syndromeData node member split tr x
  have hSpectator : e t = g S.2 := P.originalNodeLoadedSpectators_syndromeFiber node member split tr x
  have hf : f t = (∏ j : Fin 3, ∏ d : Fin 9, A.1 j d (w.2.2 j d) ()) *
      ∏ j : Fin 3, ∏ d : Fin 3, A.2 j d (w.2.1 j d) () :=
    P.originalNodeUseTerminalBasis_ancillary node member split tr x A
  have hSeed : (fun j s => PauliBinary.sign (parity j.1 j.2.1 j.2.2) * seed j s) =
      fun j s => f s * ξ j (e s) := by
    funext j s
    exact mul_left_comm _ _ _
  let J (l : Fin 14 → RegisterBasis v 6) := nativeUseBadWorkingKraus v split tr π magic
    (nativeUseOneBadLocalMask v bad q) (b bad) (nativeUseOneBadLocalWords v split tr π raw b bad y)
      (l bad) * nativeUseBadIdealCCZ v
  change (nativeUseOtherBranchGain v split tr π raw b bad q y * oneBadGoodLower v tr bad l) *
    syndromeLiveOperator bad (J l) (sourceClearSyndromeData v _)
      (nativeUseLayerSyndromeData v split tr (E x).1) t =
    ((∏ j : Fin 3, ∏ d : Fin 9, A.1 j d (w.2.2 j d) ()) *
      ∏ j : Fin 3, ∏ d : Fin 3, A.2 j d (w.2.1 j d) ()) * D w.1 S.2
  rw [hSeed,syndromeLiveOperator_mulRef,hL,hData,hSpectator,hf]
  change c S.2 * (_ * syndromeLiveOperator bad (K S.2) (sourceClearSyndromeData v ξ) w.1 (g S.2)) =
    _ * syndromeLiveOperator bad (K S.2) (sourceClearSyndromeData v (fun j s => c s * ξ j (g s))) w.1 S.2
  rw [syndromeLiveOperator_mulRef]
  exact mul_left_comm _ _ _

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ


