-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.tree_card
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:04:04.111435+00:00
-- url     : https://prove2.me/submissions/f78606fc-9fc9-4a2f-914c-4f137a59438b

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T) :
    T.card = n - 1 ∧ ∀ S : Finset (Fin n), (T ∩ G.enteringArcs S).card ≤ n - 1 := by
  obtain ⟨A, hv, hr, ha⟩ := hT
  have hc : T.card = n - 1 := by
    have : T.card = (Finset.univ.erase r).card := by
      apply Finset.card_bij (fun a _ => G.head a)
      · intro a h
        rw [Finset.mem_erase]
        exact ⟨by rw [← hr]; exact A.root_inDeg a (ha ▸ h), Finset.mem_univ _⟩
      · intro a h b h' hab
        obtain ⟨c, _, hcu⟩ := A.inDeg_one (G.head a) (by rw [hv]; exact Finset.mem_univ _)
          (by rw [hr]; intro h0; exact A.root_inDeg a (ha ▸ h) (h0.trans hr.symm))
        exact (hcu a ⟨ha ▸ h, rfl⟩).trans (hcu b ⟨ha ▸ h', hab.symm⟩).symm
      · intro v hvm
        have hvr : v ≠ r := Finset.ne_of_mem_erase hvm
        obtain ⟨a, ⟨haA, hav⟩, _⟩ := A.inDeg_one v (by rw [hv]; exact Finset.mem_univ _) (by rw [hr]; exact hvr)
        exact ⟨a, ha ▸ haA, hav⟩
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  exact ⟨hc, fun S => hc ▸ Finset.card_le_card Finset.inter_subset_left⟩
