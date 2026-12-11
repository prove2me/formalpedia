-- Prove2me | Definitions.hex_1e.hex_46.Def_SQChunk074lk
-- name    : SQChunk074lk
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T14:04:02.711195+00:00
-- url     : https://prove2.me/theorems/1e4643f5-5095-5876-a219-7a0b5a55bb27
-- title:
--   SQChunk074lk
-- statement:
--   SQChunk074lk is the next block chunk after SQChunk074lj in the square-exponent development (chain ...li->lj->lk). Its sole first import is the published SERVER module Definitions.Def_SQChunk074lj (PUBLISHED run524 3rd poll, job 81d0cdfc-8a0a-434c-9c7b-f8a2f0d39a9f, theorem_id 520752ee-79d7-53da-a495-455818745540, server sha 068c7d16 == posted; server name SQChunk074lj == staged L1 exactly, no repoint). Bytes verbatim from prestage keeper; hb-free, no waiver this turn (waiver ledger: 075a hb750k and 075b hb900k CONFIRMED embed verbatim at their turns; 081a hb550000 to parent_ext CONFIRMED embed verbatim, stripped 6a0e3cc4 KNOWN-BAD; 076b/076c/076d/077c/078d UNNECESSARY drop-line fresh-restage+revalidate or verbatim no-waiver note; 097a hb4000000 UNPROVEN record-or-HOLD; SQ075c universe GATE-ADJUDICATE post as-is). CONDITIONAL notation: local-notation family canary-cleared (SQ074le run516) PASS-WITH-NOTE; lk itself has ZERO local notation per scan. Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/maxRecDepth/local notation absent); gate524 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074lk (5.3s) WALL 8.00s <=120s peakRSS 7365260KiB pinned v4.33.1 shared-cache squareexp sandbox (wave6/squareexp/sandbox; sandbox byte-identical asserted; sandbox-clear 0s cwd-scoped /proc exe-filtered), FULL64 recomputed fresh == metadata handoffs/sq074lk-prestage/Def_SQChunk074lk/metadata.json (8e2f8d67).

import Definitions.hex_52.hex_07.Def_SQChunk074lj

set_option autoImplicit false

/-! # Unconditional realization of a wire-saving batch phase -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Beat Phase Phase.Case

theorem subroundRule (F : Type) [Field F] : SubroundRule F := by
  intro P Δ hd d
  apply rule_of_bounds P Δ d hd
  · exact (((prepareWidth_bound P d).add (markWidth_bound P d)).add
      (issueWidth_bound P Δ d)).add ((short_const 2).mul (next_bits P Δ d))
  · have h₁ := (((input_bound P d).scale 100).add (prepareCost_bound P d)).add (headedCost_bound P Δ d)
    exact (((h₁.add (secondCost_bound P Δ d)).add ((candidate_bound P d).scale 4)).add (sweepCost_bound P Δ d))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore.Carry -/

/-!
# Carrying exterior marks through a reset

Each new host has a fixed parent, so projection suffices to copy
the records required by the reset pointers.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Assembly Coloring

variable {F : Type} {x y : Wire} (S : Setup F x y) (T N : Template F)

private abbrev mail := Trail.receipts T.scheme N.scheme 0 S.h S.d S.e

def applyCost := 8 * (S.format T).width + 8 * T.format.width + 8 * (mail S T N).width +
  Trail.carryCost T.scheme N.scheme 0 S.h S.d S.d S.e (S.format T) N.format

variable [Field F] {S T N} {I : Type*} {v u size : ℕ} {L : Set (Table F)}

private theorem copy_net (parent : B N.scheme.m → B T.scheme.m) :
    Circuit F (S.format T) (mail S T N) (fun x j _ => x.2.row (parent j))
      ((S.format T).width + 2 * (mail S T N).width) := by
  let idx : (mail S T N).pins → (S.format T).pins
    | (i, _, .inl (j, p)) => .inr (.inl (Trail.locate (parent i) j, p))
    | (i, _, .inr p) => .inr (.inr (parent i, p))
  apply Circuit.project idx
  rintro x ⟨i, k, ⟨j, p⟩|p⟩ <;> rfl

theorem apply_net (hv : 3 ≤ v) (X : I → Snapshot.Data S T u) (rows : I → N.format.obj)
    (move : I → Trail.Move T.scheme N.scheme 0) (parent : B N.scheme.m → B T.scheme.m)
    (hn : ∀ i, (move i).nav = fun j _ => parent j)
    (commands : Assembly.Computes F v L T.format (History.Reset.Tile.whole T N)
      (fun i => (X i).rows) (fun i => (rows i, (move i).commands)) (fun _ => 1) size) :
    Assembly.Computes F v L (S.format T) (S.format N) (fun i => (X i).code)
      (fun i => (rows i, (move i).update S.d (X i).trail)) (fun _ => 1)
      (size + applyCost S T N) := by
  have left : Circuit F (S.format T) T.format Prod.fst ((S.format T).width + 2 * T.format.width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  have cmd := (Computes.of_map (L := L) (x := fun i => (X i).code) (y := fun i => (X i).rows)
    (Map.circuit hv left) (fun _ => rfl)).comp commands
  simp only [one_mul] at cmd
  have sent := Computes.of_map (L := L) (x := fun i => (X i).code) (y := fun i => (move i).received (X i).trail)
    (Map.circuit hv (copy_net (S := S) (T := T) (N := N) parent)) (by
      intro i
      unfold Trail.Move.received
      rw [hn]
      rfl)
  refine (Trail.carry hv S.d move (fun i => (X i).trail) cmd sent).mono ?_
  unfold applyCost
  omega

open Phase.Case in
theorem applyCost_bound {b d : ℕ} {N : Phase.Case F b d → Template F} {δ : Phase.Case F b d → ℕ}
    (H : Child N δ) : Cost (fun i => applyCost i.S i.T (N i)) := by
  have hz : Short (fun _ : Phase.Case F b d => 2 ^ 0) := short_const 1
  have hm := H.receipts (k := fun _ => 0) hz
  have ht := H.carry (k := fun _ => 0) hz Child.parent.full
  exact (((Child.parent.full.scale 8).add (Child.parent.format.scale 8)).add (hm.scale 8)).add ht

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end


