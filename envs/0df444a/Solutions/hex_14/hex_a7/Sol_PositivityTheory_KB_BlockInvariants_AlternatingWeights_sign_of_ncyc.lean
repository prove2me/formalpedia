-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.AlternatingWeights.sign_of_ncyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:28:16.72567+00:00
-- url     : https://prove2.me/submissions/a25b52b8-6d8a-487d-8931-d522837a53e2

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Kronecker
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.AlternatingWeights
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.BlockInvariants.AlternatingWeights
theorem _root_.solution {q : ℕ} (σ : Equiv.Perm (Fin q)) (hq : Even q) (h : ncyc σ = 1) :
    Equiv.Perm.sign σ = -1 := by
  classical
  have hsub : ∀ x y : Fin q, σ.SameCycle x y := by
    have : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) = 1 := h
    obtain ⟨u⟩ := Nat.card_eq_one_iff_unique.1 this
    intro x y
    exact Quotient.exact (Subsingleton.elim (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x) (Quotient.mk _ y))
  have hq0 : q ≠ 0 := by
    rintro rfl
    have : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) = 0 := by
      rw [Nat.card_eq_zero]; left
      exact ⟨fun x => Quotient.inductionOn x fun i => i.elim0⟩
    rw [ncyc] at h; omega
  have hq2 : 2 ≤ q := by
    obtain ⟨r, hr⟩ := hq; omega
  have hfix : ∀ x, σ x ≠ x := by
    intro x hx
    obtain ⟨y, hy⟩ : ∃ y : Fin q, y ≠ x := by
      by_cases h0 : (x : ℕ) = 0
      · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h0; simp at h0⟩
      · exact ⟨⟨0, by omega⟩, fun e => by rw [← e] at h0; simp at h0⟩
    obtain ⟨k, -, hk⟩ := (hsub x y).exists_pow_eq'
    rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hx] at hk
    exact hy hk.symm
  have hcyc : σ.IsCycle := ⟨⟨0, by omega⟩, hfix _, fun y _ => hsub _ y⟩
  have hsupp : σ.support = Finset.univ := by
    ext x; simp [hfix x]
  rw [hcyc.sign, hsupp, Finset.card_univ, Fintype.card_fin, hq.neg_one_pow]
end PositivityTheory.KB.BlockInvariants.AlternatingWeights
