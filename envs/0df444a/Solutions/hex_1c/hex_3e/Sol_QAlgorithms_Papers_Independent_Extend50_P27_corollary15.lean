-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P27.corollary15
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T05:07:39.788478+00:00
-- url     : https://prove2.me/submissions/673b298e-f926-44d5-be95-e452862dc2fb

import Definitions.hex_02.hex_85.Def_QAlgorithms_Papers_Independent_Extend50_P27

noncomputable section

open QAlgorithms.Schur
open QAlgorithms.Papers.Independent.Extend50.P27

attribute [local instance] Classical.propDecidable

private theorem teleport_nonneg {d N : ℕ} (μ ν : Partition d N) :
    0 ≤ teleportMatrix d N μ ν := by
  unfold teleportMatrix teleportEntry
  split
  · exact Nat.cast_nonneg _
  · split <;> norm_num

private theorem teleport_diagonal_pos {d N : ℕ} (hN : 0 < N) (μ : Partition d N) :
    0 < teleportMatrix d N μ μ := by
  have hnonempty : μ.val.cells.Nonempty := by
    apply Finset.card_pos.mp
    change 0 < μ.val.card
    rwa [μ.property.1]
  obtain ⟨p, hp⟩ := μ.val.cells.exists_maximal hnonempty
  have hi := (partition_cell_bound μ (YoungDiagram.mem_cells p |>.mp hp.prop)).1
  have hrow : p.2 < μ.val.rowLen p.1 := YoungDiagram.mem_iff_lt_rowLen.mp hp.prop
  have hnext : (p.1 + 1, p.2) ∉ μ.val := by
    intro hmem
    have hle : p ≤ (p.1 + 1, p.2) := ⟨Nat.le_succ _, le_rfl⟩
    have hback := hp.le_of_ge ((YoungDiagram.mem_cells _).mpr hmem) hle
    have := hback.1
    omega
  have hdrop : μ.val.rowLen (p.1 + 1) < μ.val.rowLen p.1 :=
    (Nat.le_of_not_gt (fun h => hnext (YoungDiagram.mem_iff_lt_rowLen.mpr h))).trans_lt hrow
  have hcount : 0 < removableCount μ.val := by
    apply Finset.card_pos.mpr
    exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (μ.property.1.symm ▸ hi), hdrop⟩⟩
  rw [teleportMatrix, teleportEntry, if_pos rfl]
  exact Nat.cast_pos.mpr hcount

private theorem partition_eq_of_cells_subset {d N : ℕ} {μ ν : Partition d N}
    (h : μ.val.cells ⊆ ν.val.cells) : μ = ν := by
  apply Subtype.ext
  apply YoungDiagram.ext
  apply Finset.eq_of_subset_of_card_le h
  change ν.val.card ≤ μ.val.card
  rw [μ.property.1, ν.property.1]

/-- A box move within the height bound fills one of the destination's missing cells. -/
private theorem boxMove_towards {d N : ℕ} (μ ν : Partition d N) (hne : μ ≠ ν) :
    ∃ ρ : Partition d N, BoxMove μ.val ρ.val ∧
      (ν.val.cells \ ρ.val.cells).card + 1 = (ν.val.cells \ μ.val.cells).card := by
  classical
  have hout : (μ.val.cells \ ν.val.cells).Nonempty :=
    Finset.sdiff_nonempty.mpr (fun h => hne (partition_eq_of_cells_subset h))
  have hin : (ν.val.cells \ μ.val.cells).Nonempty :=
    Finset.sdiff_nonempty.mpr (fun h => hne (partition_eq_of_cells_subset h).symm)
  obtain ⟨p, hp⟩ := (μ.val.cells \ ν.val.cells).exists_maximal hout
  obtain ⟨q, hq⟩ := (ν.val.cells \ μ.val.cells).exists_minimal hin
  obtain ⟨hpμ, hpν⟩ := Finset.mem_sdiff.mp hp.prop
  obtain ⟨hqν, hqμ⟩ := Finset.mem_sdiff.mp hq.prop
  let ρ : YoungDiagram :=
    { cells := insert q (μ.val.cells.erase p)
      isLowerSet := by
        intro x y hyx hx
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hx ⊢
        rcases hx with rfl | ⟨hxp, hxμ⟩
        · by_cases hyq : y = x
          · exact Or.inl hyq
          · have hyν : y ∈ ν.val.cells := ν.val.isLowerSet hyx hqν
            refine Or.inr ⟨fun hyp => hpν (hyp ▸ hyν), ?_⟩
            by_contra hyμ
            exact hyq (le_antisymm hyx (hq.le_of_le (Finset.mem_sdiff.mpr ⟨hyν, hyμ⟩) hyx))
        · have hyμ : y ∈ μ.val.cells := μ.val.isLowerSet hyx hxμ
          refine Or.inr ⟨?_, hyμ⟩
          rintro rfl
          have hxν : x ∉ ν.val.cells := fun hxν => hpν (ν.val.isLowerSet hyx hxν)
          exact hxp (le_antisymm (hp.le_of_ge (Finset.mem_sdiff.mpr ⟨hxμ, hxν⟩) hyx) hyx) }
  have hcard : ρ.card = N := by
    change (insert q (μ.val.cells.erase p)).card = N
    rw [Finset.card_insert_of_notMem (fun h => hqμ (Finset.mem_erase.mp h).2),
      Finset.card_erase_add_one hpμ]
    exact μ.property.1
  have hheight : ρ.colLen 0 ≤ d := by
    by_contra! h
    have hmem : (d, 0) ∈ ρ := YoungDiagram.mem_iff_lt_colLen.mpr h
    change (d, 0) ∈ insert q (μ.val.cells.erase p) at hmem
    rcases Finset.mem_insert.mp hmem with heq | herase
    · have hdν : (d, 0) ∈ ν.val := heq.symm ▸ hqν
      exact (Nat.not_lt_of_ge ν.property.2) (YoungDiagram.mem_iff_lt_colLen.mp hdν)
    · have hdμ : (d, 0) ∈ μ.val := (Finset.mem_erase.mp herase).2
      exact (Nat.not_lt_of_ge μ.property.2) (YoungDiagram.mem_iff_lt_colLen.mp hdμ)
  refine ⟨⟨ρ, hcard, hheight⟩, ?_, ?_⟩
  · change BoxMove μ.val ρ
    have hρq : q ∈ ρ.cells := Finset.mem_insert_self _ _
    have hne' : μ.val ≠ ρ := fun h => hqμ (h.symm ▸ hρq)
    have hremoved : μ.val.cells \ ρ.cells = {p} := by
      change μ.val.cells \ insert q (μ.val.cells.erase p) = {p}
      rw [Finset.sdiff_insert_of_notMem hqμ, Finset.sdiff_erase_self hpμ]
    have hadded : ρ.cells \ μ.val.cells = {q} := by
      change insert q (μ.val.cells.erase p) \ μ.val.cells = {q}
      rw [Finset.insert_sdiff_of_notMem _ hqμ,
        Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset _ _)]
      simp
    exact ⟨hne', by simp [hremoved], by simp [hadded]⟩
  · change (ν.val.cells \ insert q (μ.val.cells.erase p)).card + 1 = _
    have hsame : ν.val.cells \ μ.val.cells.erase p = ν.val.cells \ μ.val.cells := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, not_and]
      constructor
      · rintro ⟨hxν, hx⟩
        exact ⟨hxν, hx (fun heq => hpν (heq ▸ hxν))⟩
      · exact fun ⟨hxν, hxμ⟩ => ⟨hxν, fun _ => hxμ⟩
    rw [Finset.sdiff_insert, hsame, Finset.card_erase_add_one hq.prop]

/-- At most `N` box moves are needed, with diagonal steps filling the remaining length. -/
private theorem teleport_primitive (d N : ℕ) (hN : 0 < N) :
    (teleportMatrix d N).IsPrimitive := by
  let A := teleportMatrix d N
  have hn : ∀ μ ν, 0 ≤ A μ ν := teleport_nonneg
  have hpow (k : ℕ) (μ ν : Partition d N) (hle : (ν.val.cells \ μ.val.cells).card ≤ k) :
      0 < (A ^ k) μ ν := by
    induction k generalizing μ with
    | zero =>
        have hsub : ν.val.cells ⊆ μ.val.cells := by
          simpa only [Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] using hle
        have h := partition_eq_of_cells_subset hsub
        subst μ
        simp
    | succ k ih =>
        obtain ⟨ρ, hstep, hrest⟩ : ∃ ρ : Partition d N,
            0 < A μ ρ ∧ (ν.val.cells \ ρ.val.cells).card ≤ k := by
          by_cases heq : μ = ν
          · subst μ
            exact ⟨ν, teleport_diagonal_pos hN ν, by simp⟩
          · obtain ⟨ρ, hmove, hgap⟩ := boxMove_towards μ ν heq
            refine ⟨ρ, ?_, by omega⟩
            change 0 < teleportEntry μ.val ρ.val
            simp [teleportEntry, hmove.1, hmove]
        rw [pow_succ', Matrix.mul_apply]
        apply (Finset.sum_pos_iff_of_nonneg
          (fun x _ => mul_nonneg (hn μ x) (Matrix.pow_apply_nonneg hn k x ν))).mpr
        exact ⟨ρ, Finset.mem_univ _, mul_pos hstep (ih ρ hrest)⟩
  refine ⟨hn, N, hN, fun μ ν => hpow N μ ν ?_⟩
  exact (Finset.card_le_card Finset.sdiff_subset).trans_eq ν.property.1

theorem solution {d N : ℕ} (_hd : 0 < d) (hN : 0 < N) :
    (fullMatrix N).IsPrimitive ∧ (teleportMatrix d N).IsPrimitive :=
  ⟨teleport_primitive N N hN, teleport_primitive d N hN⟩

end
