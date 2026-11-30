-- Prove2me | solution 1 for GlobalTheory.FinGL.Mir.dm_perm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:59:13.125539+00:00
-- url     : https://prove2.me/submissions/1ee7276b-ff8d-4767-8d08-b1bc1aebf9d6

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
import Theorems.hex_af.hex_a0.Thm_GlobalTheory_FinGL_Mir_mem_unip
import Theorems.hex_39.hex_f4.Thm_GlobalTheory_FinGL_Mir_edgeSum_congr
import Theorems.hex_7f.hex_48.Thm_GlobalTheory_FinGL_Mir_exists_perm
import Theorems.hex_2e.hex_29.Thm_GlobalTheory_FinGL_Mir_dm_conj_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Mir
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] [Fintype F] {n : ℕ} {P : Subgroup (GL (Fin n) F)} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (π : Representation ℂ P V) {ψ : AddChar F ℂ}
variable [FiniteDimensional ℂ V]
namespace GlobalTheory.FinGL.Mir
theorem _root_.solution (σ : Equiv.Perm (Fin n))
    (hσ : ∀ g : GL (Fin n) F, (∀ a j, (g : Matrix (Fin n) (Fin n) F) a j = if a = σ j then 1 else 0) → g ∈ P)
    (Ed Ed' : Fin n → Fin n → Prop) [DecidableRel Ed] [DecidableRel Ed'] {a e e' m a₁ e₁ e₁' m₁ : ℕ}
    (h1 : ∀ i j : Fin n, j < i ∨ (i < j ∧ ((i.val = a ∧ j.val < e) ∨ (e' ≤ i.val ∧ j.val = m))) →
      σ j < σ i ∨ (σ i < σ j ∧ (((σ i).val = a₁ ∧ (σ j).val < e₁) ∨ (e₁' ≤ (σ i).val ∧ (σ j).val = m₁))))
    (h2 : ∀ i j : Fin n, (Ed i j ∧ Ed' (σ i) (σ j)) ∨ (¬ Ed i j ∧ ¬ Ed' (σ i) (σ j)) ∨
      σ j < σ i ∨ (σ i < σ j ∧ (((σ i).val = a₁ ∧ (σ j).val < e₁) ∨ (e₁' ≤ (σ i).val ∧ (σ j).val = m₁)))) :
    dm π ψ (pat F n a e e' m) (edgeSum Ed) ≤ dm π ψ (pat F n a₁ e₁ e₁' m₁) (edgeSum Ed') := by
  obtain ⟨g, hg, hc⟩ := exists_perm (F := F) σ
  refine dm_conj_le π (hσ g hg) fun s hs => ?_
  have hz : ∀ i j : Fin n, j < i ∨ (i < j ∧ ((i.val = a₁ ∧ j.val < e₁) ∨ (e₁' ≤ i.val ∧ j.val = m₁))) →
      (s : Matrix (Fin n) (Fin n) F) i j = 0 := by
    rintro i j (h | h)
    · exact unip_lower hs.1 h
    · exact hs.2 i j h.1 h.2
  refine ⟨⟨mem_unip.2 ⟨fun i j h => ?_, fun i => ?_⟩, fun i j h h' => ?_⟩, edgeSum_congr _ _ σ fun i j => ?_⟩
  · rw [hc]; exact hz _ _ (h1 i j (Or.inl h))
  · rw [hc]; exact unip_diag hs.1 _
  · rw [hc]; exact hz _ _ (h1 i j (Or.inr ⟨h, h'⟩))
  · rw [hc]
    rcases h2 i j with h | h | h
    · exact Or.inl ⟨h.1, h.2, rfl⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hz _ _ h, hz _ _ h⟩)
end GlobalTheory.FinGL.Mir
