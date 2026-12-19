-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a029766
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:03:19.122021+00:00
-- url     : https://prove2.me/submissions/00d4021e-2caa-48f7-b962-406c12a885be

import Mathlib
import Definitions.hex_ca.hex_5a.Def_Sublemma_Rem_oeis_A029766

set_option autoImplicit false
open Problem SimpleGraph

theorem solution :
    ¬ (∀ n : ℕ, 0 < n → Nat.card (UnaryBinary n) = n.factorial * a040039 (n-1)) := by
  classical
  intro claim
  have count := claim 3 (by decide)
  have rhs : Nat.factorial 3 * a040039 (3-1) = 12 := by
    have b : binaryPartitions 1 = 1 := by rw [binaryPartitions, dif_pos (by decide)]
    have c : binaryPartitions 2 = 2 := by
      rw [binaryPartitions, dif_neg (by decide)]
      change binaryPartitions 1 + binaryPartitions 1 = 2
      rw [b]
    change 6 * binaryPartitions 2 = 12
    rw [c]
  rw [rhs] at count
  let S := ((⊤ : SimpleGraph (Fin 3)).edgeFinset).powersetCard 2
  let encode : UnaryBinary 3 → ↥S × Fin 3 := fun t =>
    (⟨t.val.1.edgeFinset, by
      apply Finset.mem_powersetCard.mpr
      refine ⟨edgeFinset_subset_edgeFinset.mpr le_top, ?_⟩
      have h := t.property.1.card_edgeFinset
      rw [Fintype.card_fin] at h
      omega⟩, t.val.2)
  have inj : Function.Injective encode := by
    intro t u h
    apply Subtype.ext
    apply Prod.ext
    · exact edgeFinset_inj.mp (congrArg (fun p : ↥S × Fin 3 => p.1.val) h)
    · exact congrArg (fun p : ↥S × Fin 3 => p.2) h
  have bound := Nat.card_le_card_of_injective encode inj
  rw [count, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe,
      Nat.card_eq_fintype_card, Fintype.card_fin] at bound
  unfold S at bound
  rw [Finset.card_powersetCard, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin] at bound
  exact (by decide : ¬ 12 ≤ (Nat.choose (Nat.choose 3 2) 2) * 3) bound
