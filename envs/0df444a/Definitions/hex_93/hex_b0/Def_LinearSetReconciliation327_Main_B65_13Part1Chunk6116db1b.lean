-- Prove2me | Definitions.hex_93.hex_b0.Def_LinearSetReconciliation327_Main_B65_13Part1Chunk6116db1b
-- name    : LinearSetReconciliation327_Main_B65_13Part1Chunk6116db1b
-- status  : Definition
-- author  : @djwj233
-- created : 2026-11-28T07:02:05.650388+00:00
-- url     : https://prove2.me/theorems/93b0c719-9fbe-5c16-ad11-12ef01a4baae
-- title:
--   Theorem 6.5 supporting machine proof B65_13Part1Chunk6116db1b
-- statement:
--   Definitions and verified machine facts used in the row-column set reconciliation construction.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Sections 5, 6.2 and 9.2

import Definitions.hex_be.hex_00.Def_LinearSetReconciliation327_Main_B65_13Part1Chunk6116db1bChunkce478f8e
set_option autoImplicit false

section S_HintBinarySubtree20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

def HintBinarySubtreeReady (D : HintDecoderTables) (node count N : ℕ) (m : ℕ → ℕ) : Prop :=
  HintBinaryMemory m (D.placement.arena node).hints N ∧ HintNodeFreshTail D node count m

def HintBinarySubtreePhase (S : CRSourceBundle) (H : HintParams) (D : HintDecoderTables)
    (E : RAMEnv) (header node seed first : ℕ) (T : Node) :=
  ∀ keep : (ℕ → ℕ) → Prop,
    (∀ m m', HintSubtreeFrame D node T.nodeCount m m' → keep m → keep m') →
    (∀ m v, keep m → keep (Function.update m (D.control + 2) v)) →
    HintDecoderPhase S H D E header first
      (hintTreeEvents (crFamily S) (fun a => D.placement.inputWord a * E.W)
        T node seed (D.placement.inputWord node * E.W)).length
      (fun m => HintBinarySubtreeReady D node T.nodeCount T.N m ∧ keep m)
      (fun m => HintBinaryMemory m (D.placement.arena node).result T.N ∧ keep m)

noncomputable def HintDecoderPhase.binaryHintParam {S : CRSourceBundle} {H : HintParams}
    {D : HintDecoderTables} {E : RAMEnv} {header first count base N : ℕ}
    {A B : (ℕ → ℕ) → Prop}
    (p : ∀ J : Finset ℕ, HintDecoderPhase S H D E header first count
      (fun m => HintBitmap m base N J ∧ A m) B)
    (hCount : 0 < count) (hBase : D.control + 2 < base)
    (hA : ∀ m v, A m → A (Function.update m (D.control + 2) v))
    (hB : ∀ m v, B m → B (Function.update m (D.control + 2) v)) :
    HintDecoderPhase S H D E header first count (fun m => HintBinaryMemory m base N ∧ A m) B := by
  classical
  let q := HintDecoderPhase.existsParam (fun J : Finset (Fin N) => p (J.map Fin.valEmbedding))
  refine q.adapt hCount ?_ (fun _ h => h.elim fun _ hb => hb) ?_ hB
  · rintro m ⟨hBits, hStart⟩
    obtain ⟨J, hSub, hJ⟩ := hBits.to_bitmap
    let J' : Finset (Fin N) := Finset.univ.filter fun j => j.val ∈ J
    have hMap : J'.map Fin.valEmbedding = J := by
      ext j
      constructor
      · intro h
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp h
        exact (Finset.mem_filter.mp hi).2
      · intro h
        have hj : j < N := Finset.mem_range.mp (hSub h)
        exact Finset.mem_map.mpr ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
    exact ⟨J', hMap ▸ hJ, hStart⟩
  · rintro m v ⟨hb, ha⟩
    exact ⟨hb.update_below v hBase, hA m v ha⟩

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.HintDecoderPhase.binaryHintParam
end S_HintBinarySubtree20261120


