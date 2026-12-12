-- Prove2me | solution 1 for AffineStorage.Ruin.basis_shift_valid
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-12T05:24:57.848768+00:00
-- url     : https://prove2.me/submissions/6e1ee93a-d761-4bdb-8015-f8d71ada9ea9

import Mathlib
import Definitions.hex_58.hex_07.Def_AffineStorage_Ruin_Model
open MeasureTheory ProbabilityTheory Filter Topology

namespace AffineStorage.Ruin

/-! # G5: validity of the one-step-shifted basis.

For the first-step decomposition of the ruin function one restarts the primitive family one
index later, `B^sh = Basis.mk B.P (fun k => B.Z (k.1, k.2 + 1))`. This lemma shows `B^sh`
still satisfies `IsValid P`, using nothing beyond the model definitions: the measure is
unchanged, measurability is inherited pointwise, independence is preserved under the injective
re-indexing `k ↦ (k.1, k.2 + 1)` (`iIndepFun.precomp`), and each marginal law is inherited by
evaluating the original law hypotheses at index `n + 1`. -/

theorem shifted_basis_valid (P : Params) {Ω : Type*} [MeasurableSpace Ω] (B : Basis Ω)
    (hB : B.IsValid P) :
    (Basis.mk B.P (fun k => B.Z (k.1, k.2 + 1))).IsValid P := by
  obtain ⟨hprob, hmeas, hind, hl0, hl1, hl2, hl3⟩ := hB
  have hshift : Function.Injective (fun k : Fin 4 × ℕ => (k.1, k.2 + 1)) := by
    intro ⟨i, n⟩ ⟨j, m⟩ hab
    simp only [Prod.mk.injEq] at hab
    obtain ⟨hij, hn⟩ := hab
    simp only [Prod.mk.injEq]
    exact ⟨hij, by omega⟩
  refine ⟨hprob, ?_, hind.precomp (g := fun k : Fin 4 × ℕ => (k.1, k.2 + 1)) hshift, ?_, ?_, ?_, ?_⟩
  · intro k; exact hmeas _
  · intro n; exact hl0 (n + 1)
  · intro n; exact hl1 (n + 1)
  · intro n; exact hl2 (n + 1)
  · intro n; exact hl3 (n + 1)

end AffineStorage.Ruin
open MeasureTheory ProbabilityTheory Filter Topology
open AffineStorage.Ruin

theorem solution (P : Params) {Ω : Type*} [MeasurableSpace Ω] (B : Basis Ω)
    (hB : B.IsValid P) :
    (Basis.mk B.P (fun k => B.Z (k.1, k.2 + 1))).IsValid P :=
  @AffineStorage.Ruin.shifted_basis_valid P Ω _ B hB
