-- Prove2me | solution 1 for GlobalTheory.IotaDet.alt_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:44:26.084303+00:00
-- url     : https://prove2.me/submissions/bd3ee7c4-6202-44ea-86aa-d78a40f3d163

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet
namespace GlobalTheory.IotaDet
theorem _root_.solution {C W X : Type} [Field C] [AddCommGroup W] [Module C W] [AddCommGroup X]
    [Module C X] {N : ℕ} (f : W [⋀^Fin N]→ₗ[C] X) (U : Submodule C W) [FiniteDimensional C U]
    (S : Finset (Fin N)) (hS : Module.finrank C U ≤ S.card) (v w : Fin N → W)
    (h1 : ∀ i ∈ S, w i = v i) (h2 : ∀ i ∈ S, v i ∈ U) (h3 : ∀ i, w i - v i ∈ U) : f w = f v := by
  classical
  have e : w = (w - v) + v := by simp
  rw [e, f.map_add_univ, Finset.sum_eq_single ∅]
  · simp
  · intro s _ hs
    obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.2 hs
    by_cases hkS : k ∈ S
    · exact f.map_coord_zero k (by simp [Finset.piecewise, hk, h1 k hkS])
    · apply f.map_linearDependent
      intro hli
      have hm : ∀ i : ↥(insert k S), s.piecewise (w - v) v i ∈ U := by
        rintro ⟨i, hi⟩
        by_cases his : i ∈ s
        · simpa [Finset.piecewise, his] using h3 i
        · have : i ∈ S := (Finset.mem_insert.1 hi).resolve_left (fun e => his (e ▸ hk))
          simpa [Finset.piecewise, his] using h2 i this
      have hli' : LinearIndependent C (fun i : ↥(insert k S) => (⟨_, hm i⟩ : U)) :=
        LinearIndependent.of_comp U.subtype (hli.comp _ Subtype.val_injective)
      have := hli'.fintype_card_le_finrank
      rw [Fintype.card_coe, Finset.card_insert_of_notMem hkS] at this
      omega
  · simp
end GlobalTheory.IotaDet
