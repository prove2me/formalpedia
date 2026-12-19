-- Prove2me | Definitions.hex_7a.hex_2f.Def_CVQC_CCZ_ae0e91b500
-- name    : CVQC_CCZ_ae0e91b500
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:42:40.020422+00:00
-- url     : https://prove2.me/theorems/7a2f6457-0304-5b37-87a8-860470281340
-- title:
--   CCZ Original Node Physical Expansion
-- statement:
--   - **CCZ Original Node Physical Expansion.** The exact positive original node expansion on the physical next frontier, with each strict clear refinement and retired coordinate exposed. The actual native fields remain fixed across the expansion.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZOriginalNodePhysicalExpansion](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalNodePhysicalExpansion.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalNodePhysicalExpansion.lean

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

import Definitions.hex_95.hex_df.Def_CVQC_CCZ_62cabd8969
import Definitions.hex_e2.hex_fd.Def_CVQC_CCZ_a989e312d6
import Definitions.hex_63.hex_75.Def_CVQC_CCZ_b49b9bd951
import Definitions.hex_39.hex_59.Def_CVQC_CCZ_67a31798a3



set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 11500
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Cuts := 14*10
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev UseMask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev InactiveKey (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev LowerKey (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 Cuts

/-- The exact positive original node expansion on the physical next
frontier, with each strict clear refinement and retired coordinate
exposed. The actual native fields remain fixed across the expansion. -/
noncomputable def originalNodePhysicalFrontierExpansion {n : ℕ}
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys,w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (b : Labels)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (live : RegisterKeys v 3)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (column : MagicSource depth → RegisterBasis v 3 → ℂ)
    (done future : List (CCZTreeNode depth)) (ρ external : QState ambient) : Matrix (Qubits n) (Qubits n) ℂ :=
  let BF := originalNodeFieldSuffix F 143
  let UF := originalNodeFieldSuffix F 1
  let raw := nativeCCZOriginalLayerRaw v cap UF
  let records (a : Fin 14) := (useBankRawRecordEquiv v).symm (raw a)
  let G' := P.originalNodeEncoderOuter node member split tr F G
  let Q (q : UseMask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v) :=
    P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d G'
  let U := ∀ j : Fin Cuts, nativeUseLayerGroupWidth v j ≤ ((List.ofFn (UF.raw j)).take cap).length
  let S := 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length
  if U ∧ S then
    ∑ q : UseMask v, ∑ y : Outcomes v split tr π raw b.1, ∑ s : Syn v × Syn v, ∑ w ∈ nativeOriginalSyndromeAccept v π,
      ∑ d : OriginalDecoderPauliTape v, ∑ z : OriginalDecoderLabelOutcomes π cap BF b.2,
        ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ j : Inactive v, ∑ t : SyndromeRetiredBank v,
          let parent := packetBankPadMatrix π live *ᵥ
            originalNodeArbitraryLocalParent split tr π cap BF raw b.1 q y (w+s.1) b.2 d z ψ j t
          P.originalNodeFrontierParentRow node member gates reports hDigits hSlots split tr records
            (originalPlacedTailReports v cap F) (Q q s d) i l parent column done future ρ external
  else 0

theorem originalCCZNodeRealizations_frontier {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    {lam : ℕ} {C : TargetCircuit} (prover : Prover) (V : ClassicalVerifier) (x : Str) (start gates reports : ℕ)
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    [Fintype (P.OriginalNodeSyndromeSpectators node member)] [DecidableEq (P.OriginalNodeSyndromeSpectators node member)]
    (hDigits : ∀ w ∈ P.keys,w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (w : OriginalNodeUnopenedKeys v → OriginalNodeOpenedKeys v →
      OriginalCCZNodeRealization v depth ambient lam C prover V x start gates reports split tr)
    (π : Equiv.Perm (Positions v)) (F : NativePacketPathFields prover.n) (pick : Labels → Prop)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (G : Matrix (Qubits prover.n) (Qubits ambient) ℂ)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (column : MagicSource depth → RegisterBasis v 3 → ℂ)
    {done future : List (CCZTreeNode depth)} (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExt : P.TreeExternal member external)
    (cipher : OriginalNodeUnopenedKeys v → OriginalNodeOpenedKeys v → QState prover.n)
    (read : RegisterKeys v 3 → Matrix (Qubits prover.n) (Qubits prover.n) ℂ →ₗ[ℂ] Y)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hCode : ∀ u p, (w u p).run.π = π) (hKey : ∀ u p, (w u p).oldKeys = p)
    (hFields : ∀ u p, (w u p).publicFields = F) (hPick : ∀ u p b, (w u p).selected b ↔ pick b) :
    let E := originalNodeKeyTapeEquiv node member tr
    let B := P.fullNodeBankBasis node member
    let out := P.originalArbitraryFrontierOutside member gates reports hDigits hSlots column done future node ρ external
    let η (u : OriginalNodeUnopenedKeys v) (y : Fin 14 → RegisterBasis v 3) (r : P.Passive node member) :=
      ψ y * (P.originalNodePreparedInactiveColumn node member π (E.symm (opened,u)).1 order r * out (B.symm (0,r.2)))
    (∀ u p b, pick b →
      let q := E.symm (p,u)
      cipher u p = G *ᵥ P.originalNodeArbitraryCipherColumn node member split tr π q.1 q.2 b.1 (η u)) →
    (Fintype.card (OriginalNodeUnopenedKeys v) : ℂ)⁻¹ • ∑ u : OriginalNodeUnopenedKeys v,
      (Fintype.card (OriginalNodeOpenedKeys v) : ℂ)⁻¹ • ∑ p : OriginalNodeOpenedKeys v, (w u p).readout (cipher u p) read =
      ∑ b : Labels, if pick b then
        (Fintype.card (RegisterKeys v 3) : ℂ)⁻¹ • ∑ l : RegisterKeys v 3,
          read l (P.originalNodePhysicalFrontierExpansion node member gates reports hDigits hSlots split tr π (V.msgBound x) F b G l
            ψ column done future ρ external) else 0 := by
  intro E B out η hInput
  rw [originalCCZNodeRealizations_average_unused prover V x start gates reports split tr w P node member π F pick η G cipher read
    hUse hSyn hBell hCode hKey hFields hPick hInput]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : pick b
  · simp only [if_pos h]
    apply congrArg ((_ : ℂ) • ·)
    apply Finset.sum_congr rfl
    intro l _
    apply congrArg (read l)
    exact P.originalNodeOpenedFrontierDensity_next node member gates reports hDigits hSlots split tr π (V.msgBound x) F
      b.1 b.2 G l ψ opened order column hOrder ρ external hρ hExt
  · simp only [if_neg h]

/-- The exact original node expansion on a single public ciphertext
chart, with every unopened outside amplitude supplied explicitly. -/
noncomputable def originalNodePhysicalOutsideExpansion {n : ℕ}
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (b : Labels)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (live : RegisterKeys v 3)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (out : QState ambient) : Matrix (Qubits n) (Qubits n) ℂ :=
  let BF := originalNodeFieldSuffix F 143
  let UF := originalNodeFieldSuffix F 1
  let raw := nativeCCZOriginalLayerRaw v cap UF
  let records (a : Fin 14) := (useBankRawRecordEquiv v).symm (raw a)
  let G' := P.originalNodeEncoderOuter node member split tr F G
  let Q (q : UseMask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v) :=
    P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d G'
  let U := ∀ j : Fin Cuts, nativeUseLayerGroupWidth v j ≤ ((List.ofFn (UF.raw j)).take cap).length
  let S := 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length
  if U ∧ S then
    ∑ q : UseMask v, ∑ y : Outcomes v split tr π raw b.1, ∑ s : Syn v × Syn v, ∑ w ∈ nativeOriginalSyndromeAccept v π,
      ∑ d : OriginalDecoderPauliTape v, ∑ z : OriginalDecoderLabelOutcomes π cap BF b.2,
        ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ j : Inactive v, ∑ t : SyndromeRetiredBank v,
          let parent := packetBankPadMatrix π live *ᵥ
            originalNodeArbitraryLocalParent split tr π cap BF raw b.1 q y (w+s.1) b.2 d z ψ j t
          P.originalNodeOutsideParentRow node member split tr records
            (originalPlacedTailReports v cap F) (Q q s d) i l parent out
  else 0

theorem originalCCZNodeRealizations_outside {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    {lam : ℕ} {C : TargetCircuit} (prover : Prover) (V : ClassicalVerifier) (x : Str) (start gates reports : ℕ)
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    [Fintype (P.OriginalNodeSyndromeSpectators node member)] [DecidableEq (P.OriginalNodeSyndromeSpectators node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (w : OriginalNodeUnopenedKeys v → OriginalNodeOpenedKeys v →
      OriginalCCZNodeRealization v depth ambient lam C prover V x start gates reports split tr)
    (π : Equiv.Perm (Positions v)) (F : NativePacketPathFields prover.n) (pick : Labels → Prop)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (G : Matrix (Qubits prover.n) (Qubits ambient) ℂ)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (out : QState ambient)
    (hOut : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) out)
    (cipher : OriginalNodeUnopenedKeys v → OriginalNodeOpenedKeys v → QState prover.n)
    (read : RegisterKeys v 3 → Matrix (Qubits prover.n) (Qubits prover.n) ℂ →ₗ[ℂ] Y)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hCode : ∀ u p, (w u p).run.π = π) (hKey : ∀ u p, (w u p).oldKeys = p)
    (hFields : ∀ u p, (w u p).publicFields = F) (hPick : ∀ u p b, (w u p).selected b ↔ pick b) :
    let E := originalNodeKeyTapeEquiv node member tr
    let B := P.fullNodeBankBasis node member
    let η (u : OriginalNodeUnopenedKeys v) (y : Fin 14 → RegisterBasis v 3) (r : P.Passive node member) :=
      ψ y * (P.originalNodePreparedInactiveColumn node member π (E.symm (opened,u)).1 order r * out (B.symm (0,r.2)))
    (∀ u p b, pick b →
      let q := E.symm (p,u)
      cipher u p = G *ᵥ P.originalNodeArbitraryCipherColumn node member split tr π q.1 q.2 b.1 (η u)) →
    (Fintype.card (OriginalNodeUnopenedKeys v) : ℂ)⁻¹ • ∑ u : OriginalNodeUnopenedKeys v,
      (Fintype.card (OriginalNodeOpenedKeys v) : ℂ)⁻¹ • ∑ p : OriginalNodeOpenedKeys v, (w u p).readout (cipher u p) read =
      ∑ b : Labels, if pick b then
        (Fintype.card (RegisterKeys v 3) : ℂ)⁻¹ • ∑ l : RegisterKeys v 3,
          read l (P.originalNodePhysicalOutsideExpansion node member split tr π (V.msgBound x) F b G l
            ψ out) else 0 := by
  intro E B η hInput
  rw [originalCCZNodeRealizations_average_unused prover V x start gates reports split tr w P node member π F pick η G cipher read
    hUse hSyn hBell hCode hKey hFields hPick hInput]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : pick b
  · simp only [if_pos h]
    apply congrArg ((_ : ℂ) • ·)
    apply Finset.sum_congr rfl
    intro l _
    apply congrArg (read l)
    exact P.originalNodeOpenedOutsideDensity_next node member split tr π (V.msgBound x) F
      b.1 b.2 G l ψ opened order out hOut
  · simp only [if_neg h]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


