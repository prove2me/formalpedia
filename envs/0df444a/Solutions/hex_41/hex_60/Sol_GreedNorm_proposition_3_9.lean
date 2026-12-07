-- Prove2me | solution 1 for GreedNorm.proposition_3_9
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:24:47.299431+00:00
-- url     : https://prove2.me/submissions/ac62a366-fb49-474e-83a7-3b0c447b7e12

import Mathlib
import Definitions.hex_44.hex_48.Def_GreedNorm_POS
import Definitions.hex_13.hex_98.Def_GreedNorm_IsThreshold
import Definitions.hex_a5.hex_c1.Def_GreedNorm_IsValidConf
import Definitions.hex_53.hex_fa.Def_GreedNorm_IsTBoundedConf

namespace GreedNormP39

/-- Augmentation for a nested family of capacity constraints. -/
theorem nested_aug {α : Type*} [DecidableEq α] (P : Finset ℕ) (X : ℕ → α → Prop)
    [∀ ℓ, DecidablePred (X ℓ)] (c : ℕ → ℕ)
    (hX : ∀ ℓ ∈ P, ∀ ℓ' ∈ P, ℓ ≤ ℓ' → ∀ a, X ℓ a → X ℓ' a)
    {I J : Finset α} (hI : ∀ ℓ ∈ P, (I.filter (X ℓ)).card ≤ c ℓ)
    (hJ : ∀ ℓ ∈ P, (J.filter (X ℓ)).card ≤ c ℓ) (hIJ : I.card < J.card) :
    ∃ e ∈ J, e ∉ I ∧ ∀ ℓ ∈ P, ((insert e I).filter (X ℓ)).card ≤ c ℓ := by
  classical
  set T := P.filter (fun ℓ => (I.filter (X ℓ)).card = c ℓ) with hT
  have key : ∃ e ∈ J, e ∉ I ∧ ∀ ℓ ∈ T, ¬ X ℓ e := by
    by_cases hTe : T.Nonempty
    · set ℓs := T.max' hTe
      have hℓsT : ℓs ∈ T := T.max'_mem hTe
      have hℓsP : ℓs ∈ P := (Finset.mem_filter.1 hℓsT).1
      have hℓsc : (I.filter (X ℓs)).card = c ℓs := (Finset.mem_filter.1 hℓsT).2
      by_contra hne
      push Not at hne
      have hsub : J.filter (fun a => ¬ X ℓs a) ⊆ I.filter (fun a => ¬ X ℓs a) := by
        intro a ha
        rw [Finset.mem_filter] at ha ⊢
        by_contra haI
        have haI' : a ∉ I := fun h => haI ⟨h, ha.2⟩
        obtain ⟨ℓ, hℓT, hXa⟩ := hne a ha.1 haI'
        exact ha.2 (hX ℓ (Finset.mem_filter.1 hℓT).1 ℓs hℓsP (T.le_max' ℓ hℓT) a hXa)
      have h1 := Finset.card_filter_add_card_filter_not (s := J) (X ℓs)
      have h2 := Finset.card_filter_add_card_filter_not (s := I) (X ℓs)
      have h3 := Finset.card_le_card hsub
      have h4 := hJ ℓs hℓsP
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hTe
      obtain ⟨e, heJ, heI⟩ := Finset.exists_mem_notMem_of_card_lt_card hIJ
      exact ⟨e, heJ, heI, by simp [hTe]⟩
  obtain ⟨e, heJ, heI, he⟩ := key
  refine ⟨e, heJ, heI, fun ℓ hℓ => ?_⟩
  rw [Finset.filter_insert]
  split_ifs with hXe
  · have hnt : ℓ ∉ T := fun h => he ℓ h hXe
    have hlt : (I.filter (X ℓ)).card ≠ c ℓ := fun h => hnt (Finset.mem_filter.2 ⟨hℓ, h⟩)
    have := Finset.card_insert_le e (I.filter (X ℓ))
    have := hI ℓ hℓ
    omega
  · exact hI ℓ hℓ

end GreedNormP39

open GreedNorm in
theorem solution {U : Type} [Fintype U] [DecidableEq U] (m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (t : ℕ → ℝ) (ht : IsThreshold m ε t) (load : Fin m → Finset U → ℝ) :
    (∃ M : Matroid (Fin m × Finset U), M.E = Set.univ ∧
        ∀ A : Finset (Fin m × Finset U), M.Indep (↑A : Set (Fin m × Finset U)) ↔ IsValidConf A) ∧
      (∀ ℓ ∈ POS m ε, ∀ ℓ' ∈ POS m ε, ℓ ≤ ℓ' →
        Finset.univ.filter (fun c : Fin m × Finset U => t ℓ < load c.1 c.2) ⊆
          Finset.univ.filter (fun c : Fin m × Finset U => t ℓ' < load c.1 c.2)) ∧
      (∀ A : Finset (Fin m × Finset U), IsTBoundedConf ε load t A ↔
        ∀ ℓ ∈ POS m ε,
          (A ∩ Finset.univ.filter (fun c : Fin m × Finset U => t ℓ < load c.1 c.2)).card ≤ ℓ - 1) ∧
      (∃ M : Matroid (Fin m × Finset U), M.E = Set.univ ∧
        ∀ A : Finset (Fin m × Finset U),
          M.Indep (↑A : Set (Fin m × Finset U)) ↔ IsTBoundedConf ε load t A) := by
  classical
  have hmono : ∀ ℓ ∈ POS m ε, ∀ ℓ' ∈ POS m ε, ℓ ≤ ℓ' →
      ∀ c : Fin m × Finset U, t ℓ < load c.1 c.2 → t ℓ' < load c.1 c.2 :=
    fun ℓ hℓ ℓ' hℓ' hle c hc => lt_of_le_of_lt (ht.2 ℓ hℓ ℓ' hℓ' hle) hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨(Matroid.freeOn (Set.univ : Set (Fin m))).comap Prod.fst, by simp, fun A => ?_⟩
    simp only [Matroid.comap_indep_iff, Matroid.freeOn_indep_iff, Set.subset_univ, true_and]
    constructor
    · intro h i
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      rw [Finset.mem_filter] at ha hb
      exact h (Finset.mem_coe.2 ha.1) (Finset.mem_coe.2 hb.1) (ha.2.trans hb.2.symm)
    · intro h a ha b hb hab
      have hA := Finset.card_le_one.1 (h a.1) a (Finset.mem_filter.2 ⟨ha, rfl⟩) b
        (Finset.mem_filter.2 ⟨hb, hab.symm⟩)
      exact hA
  · intro ℓ hℓ ℓ' hℓ' hle c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hmono ℓ hℓ ℓ' hℓ' hle c hc.2⟩
  · intro A
    simp only [IsTBoundedConf, Finset.inter_filter, Finset.inter_univ]
  · let IM : IndepMatroid (Fin m × Finset U) :=
      IndepMatroid.ofFinset Set.univ (IsTBoundedConf ε load t)
        (fun ℓ _ => by simp)
        (fun I J hJ hIJ ℓ hℓ =>
          (Finset.card_le_card (Finset.filter_subset_filter _ hIJ)).trans (hJ ℓ hℓ))
        (fun I J hI hJ hIJ =>
          GreedNormP39.nested_aug (POS m ε) (fun ℓ (c : Fin m × Finset U) => t ℓ < load c.1 c.2) (fun ℓ => ℓ - 1)
            hmono hI hJ hIJ)
        (fun I _ => Set.subset_univ _)
    exact ⟨IM.matroid, rfl, fun A => by simp only [IM, IndepMatroid.matroid_Indep]; exact IndepMatroid.ofFinset_indep ..⟩
