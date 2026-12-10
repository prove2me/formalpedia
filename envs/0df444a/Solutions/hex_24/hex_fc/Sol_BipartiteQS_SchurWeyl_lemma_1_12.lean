-- Prove2me | solution 1 for BipartiteQS.SchurWeyl.lemma_1_12
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T17:45:38.196062+00:00
-- url     : https://prove2.me/submissions/60350a67-6e55-463c-a2e7-db0fef0c0d9a

/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import Mathlib
import Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra
import Definitions.hex_63.hex_78.Def_BipartiteQS_SchurWeyl_TensorActions
import Definitions.hex_61.hex_97.Def_BipartiteQS_SchurWeyl_Young

set_option autoImplicit false

namespace BipartiteQS.SchurWeyl
open Finset Matrix
open scoped BigOperators Kronecker

variable {k r : ℕ} {fr : Frame k r}

theorem fr_le_k (i : Fin r) : fr.1 i ≤ k := by
  calc fr.1 i ≤ ∑ t, fr.1 t := Finset.single_le_sum (fun t _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = k := fr.2.2

theorem card_rowOf_eq (T : Box fr ≃ Fin k) (i : Fin r) :
    (Finset.univ.filter fun j => rowOf T j = i).card = fr.1 i := by
  classical
  have hboxes : (Finset.univ.filter fun b : Box fr => b.1.1 = i).card = fr.1 i := by
    have hcard : (Finset.univ : Finset (Fin (fr.1 i))).card = fr.1 i := by simp
    rw [← hcard]
    refine Finset.card_bij (fun (b : Box fr) (hb : b ∈ Finset.univ.filter fun b : Box fr => b.1.1 = i) =>
      (⟨b.1.2.val, by
        have hb2 : b.1.1 = i := (Finset.mem_filter.mp hb).2
        rw [← hb2]; exact b.2⟩ : Fin (fr.1 i))) ?_ ?_ ?_
    · intro b _
      simp
    · intro b₁ hb₁ b₂ hb₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
      apply Subtype.ext
      apply Prod.ext
      · exact hb₁.trans hb₂.symm
      · apply Fin.ext
        have hv := congrArg Fin.val h
        simpa using hv
    · intro j _
      have hjk : j.val < k := j.2.trans_le (fr_le_k (fr := fr) i)
      refine ⟨⟨(i, ⟨j.val, hjk⟩), j.2⟩, ?_, Fin.ext rfl⟩
      simp
  have h1 : (Finset.univ.filter fun j => rowOf T j = i) =
      Finset.image T (Finset.univ.filter fun b : Box fr => b.1.1 = i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj
      refine ⟨T.symm j, ?_, Equiv.apply_symm_apply T j⟩
      show (T.symm j).1.1 = i
      exact hj
    · rintro ⟨b, hb, rfl⟩
      have hb' : b.1.1 = i := hb
      show rowOf T (T b) = i
      unfold rowOf
      rw [Equiv.symm_apply_apply]
      exact hb'
  rw [h1, Finset.card_image_of_injective _ T.injective, hboxes]


theorem card_colOf_eq (T : Box fr ≃ Fin k) (j : Fin k) :
    (Finset.univ.filter fun x => colOf T x = j).card =
      (Finset.univ.filter fun i : Fin r => j.val < fr.1 i).card := by
  classical
  have hboxes : (Finset.univ.filter fun b : Box fr => b.1.2 = j).card =
      (Finset.univ.filter fun i : Fin r => j.val < fr.1 i).card := by
    refine Finset.card_bij (fun (b : Box fr) (_ : b ∈ Finset.univ.filter fun b : Box fr => b.1.2 = j) => b.1.1) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter] at hb ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hb2 : b.1.2 = j := hb.2
      have : j.val < fr.1 b.1.1 := hb2 ▸ b.2
      simpa using this
    · intro b₁ hb₁ b₂ hb₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
      exact Subtype.ext (Prod.ext h (hb₁.trans hb₂.symm))
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨(i, j), hi⟩, ?_, rfl⟩
      simp
  have h1 : (Finset.univ.filter fun x => colOf T x = j) =
      Finset.image T (Finset.univ.filter fun b : Box fr => b.1.2 = j) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨T.symm x, hx, Equiv.apply_symm_apply T x⟩
    · rintro ⟨b, hb, rfl⟩
      show colOf T (T b) = j
      unfold colOf
      rw [Equiv.symm_apply_apply]
      exact hb
  rw [h1, Finset.card_image_of_injective _ T.injective, hboxes]

/-- Cell membership: row `i`, column `j` is a box iff `j < fr_i`. -/
theorem box_mem_iff {i : Fin r} {j : Fin k} :
    (∃ b : Box fr, b.1 = (i, j)) ↔ j.val < fr.1 i := by
  constructor
  · rintro ⟨b, hb⟩
    have : b.1.2.val < fr.1 b.1.1 := b.2
    rw [hb] at this
    exact this
  · intro hj
    exact ⟨⟨(i, j), hj⟩, rfl⟩

/-- Antitone consequence: rows beyond a large row are short. -/
theorem fr_apply_le_of_le {i₁ i₂ : Fin r} (h : i₁ ≤ i₂) : fr.1 i₂ ≤ fr.1 i₁ :=
  fr.2.1 h

theorem sum_fr_eq : ∑ i, fr.1 i = k := fr.2.2

/-- Number of labels in the first `m` rows (row index `< m`). -/
theorem card_rowOf_lt (T : Box fr ≃ Fin k) (m : ℕ) :
    (Finset.univ.filter fun x => (rowOf T x).val < m).card =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < m), fr.1 i := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := rowOf T) (s := Finset.univ.filter fun x => (rowOf T x).val < m)
    (t := Finset.univ.filter fun i : Fin r => i.val < m) (by
    intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, Set.mem_setOf_eq] at hx ⊢
    exact hx)
  rw [h]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i.val < m := (Finset.mem_filter.mp hi).2
  have : (Finset.univ.filter fun x => (rowOf T x).val < m).filter (fun x => rowOf T x = i) =
      Finset.univ.filter fun x => rowOf T x = i := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro x _
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨by rw [h]; exact hi', h⟩
  rw [this, card_rowOf_eq]

/-- Number of labels in the first `m` columns (column index `< m`). -/
theorem card_colOf_lt (T : Box fr ≃ Fin k) (m : ℕ) :
    (Finset.univ.filter fun x => (colOf T x).val < m).card =
      ∑ i : Fin r, min (fr.1 i) m := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := rowOf T) (s := Finset.univ.filter fun x => (colOf T x).val < m)
    (t := (Finset.univ : Finset (Fin r))) (by intro x _; simp)
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  have hsub : (Finset.univ.filter fun x => (colOf T x).val < m ∧ rowOf T x = i) ⊆
      Finset.univ.filter fun x => rowOf T x = i := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.2
  have hcard : ((Finset.univ.filter fun x => (colOf T x).val < m).filter fun x => rowOf T x = i).card =
      min (fr.1 i) m := by
    rw [Finset.filter_filter]
    have hswap : (Finset.univ.filter fun x => (colOf T x).val < m ∧ rowOf T x = i) =
        (Finset.univ.filter fun x => rowOf T x = i).filter fun x => (colOf T x).val < m := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro x _
      exact and_comm
    rw [hswap]
    have hbij : ((Finset.univ.filter fun x => rowOf T x = i).filter fun x => (colOf T x).val < m) =
        Finset.image T (Finset.univ.filter fun b : Box fr => b.1.1 = i ∧ b.1.2.val < m) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hrow, hcol⟩
        exact ⟨T.symm x, ⟨hrow, by simpa [colOf] using hcol⟩, Equiv.apply_symm_apply T x⟩
      · rintro ⟨b, ⟨hrow, hcol⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · show (T.symm (T b)).1.1 = i
          rw [Equiv.symm_apply_apply]; exact hrow
        · show (colOf T (T b)).val < m
          unfold colOf
          rw [Equiv.symm_apply_apply]
          exact hcol
    rw [hbij, Finset.card_image_of_injective _ T.injective]
    have hcard2 : (Finset.univ.filter fun b : Box fr => b.1.1 = i ∧ b.1.2.val < m).card = min (fr.1 i) m := by
      have hcardc : (Finset.univ : Finset (Fin (min (fr.1 i) m))).card = min (fr.1 i) m := by simp
      rw [← hcardc]
      refine Finset.card_bij (fun (b : Box fr) (hb : b ∈ Finset.univ.filter fun b : Box fr => b.1.1 = i ∧ b.1.2.val < m) =>
        (⟨b.1.2.val, lt_min (by have hb2 := (Finset.mem_filter.mp hb).2.1; rw [← hb2]; exact b.2) (Finset.mem_filter.mp hb).2.2⟩ : Fin (min (fr.1 i) m))) ?_ ?_ ?_
      · intro b _
        simp
      · intro b₁ hb₁ b₂ hb₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
        apply Subtype.ext
        apply Prod.ext
        · exact hb₁.1.trans hb₂.1.symm
        · apply Fin.ext
          have hv := congrArg Fin.val h
          simpa using hv
      · intro j _
        have hjk : j.val < k := j.2.trans_le (min_le_left _ _ |>.trans (fr_le_k (fr := fr) i))
        refine ⟨⟨(i, ⟨j.val, hjk⟩), ?_⟩, ?_, Fin.ext rfl⟩
        · exact j.2.trans_le (min_le_left _ _)
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, j.2.trans_le (min_le_right _ _)⟩
    rw [hcard2]
  exact hcard


theorem rowOf_colOf_injective (T : Box fr ≃ Fin k) :
    Function.Injective fun x => (rowOf T x, colOf T x) := by
  intro a b h
  simp only [Prod.mk.injEq] at h
  exact T.symm.injective (Subtype.ext (Prod.ext h.1 h.2))

theorem col_lt_fr_of_col_mem (T : Box fr ≃ Fin k) (x : Fin k) :
    (colOf T x).val < fr.1 (rowOf T x) := (T.symm x).2

theorem card_filter_col_lt_row_eq (T : Box fr ≃ Fin k) (i : Fin r) (m : ℕ) :
    (Finset.univ.filter fun y => (colOf T y).val < m ∧ rowOf T y = i).card = min (fr.1 i) m := by
  classical
  have hinj : Set.InjOn (colOf T)
      ↑(Finset.univ.filter fun y => (colOf T y).val < m ∧ rowOf T y = i) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, Set.mem_setOf_eq, true_and] at ha hb
    exact rowOf_colOf_injective T (Prod.ext (ha.2.trans hb.2.symm) hab)
  have himg : (Finset.univ.filter fun y => (colOf T y).val < m ∧ rowOf T y = i).image (colOf T) =
      (Finset.univ.filter fun j : Fin k => j.val < fr.1 i ∧ j.val < m) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨hy2 ▸ col_lt_fr_of_col_mem T y, hy1⟩
    · rintro ⟨hj1, hj2⟩
      have hbox : ∃ b : Box fr, b.1 = (i, j) := box_mem_iff.mpr hj1
      obtain ⟨b, hb⟩ := hbox
      refine ⟨T b, ⟨?_, ?_⟩, ?_⟩
      · unfold colOf; rw [Equiv.symm_apply_apply, hb]; exact hj2
      · unfold rowOf; rw [Equiv.symm_apply_apply, hb]
      · unfold colOf; rw [Equiv.symm_apply_apply, hb]
  have hcardj : (Finset.univ.filter fun j : Fin k => j.val < fr.1 i ∧ j.val < m).card = min (fr.1 i) m := by
    have hfr : fr.1 i ≤ k := fr_le_k i
    have e1 : (Finset.univ.filter fun j : Fin k => j.val < fr.1 i ∧ j.val < m) =
        Finset.image (fun j : Fin (min (fr.1 i) m) => (⟨j.val, j.2.trans_le (min_le_left _ _ |>.trans hfr)⟩ : Fin k)) Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Fin.mk j.val (lt_min h1 h2), rfl⟩
      · rintro ⟨j', _, rfl⟩
        exact ⟨j'.2.trans_le (min_le_left _ _), j'.2.trans_le (min_le_right _ _)⟩
    have hinj2 : Function.Injective (fun j : Fin (min (fr.1 i) m) => (⟨j.val, j.2.trans_le (min_le_left _ _ |>.trans hfr)⟩ : Fin k)) := by
      intro a b hab
      apply Fin.ext
      have hv := congrArg Fin.val hab
      simpa using hv
    rw [e1, Finset.card_image_of_injective _ hinj2]
    simp
  rw [← Finset.card_image_of_injOn hinj, himg, hcardj]


theorem card_fin_val_lt (k m : ℕ) :
    (Finset.univ.filter fun j : Fin k => j.val < m).card = min k m := by
  classical
  have e : (Finset.univ.filter fun j : Fin k => j.val < m) =
      Finset.image (fun j : Fin (min k m) => (⟨j.val, j.2.trans_le (min_le_left _ _)⟩ : Fin k)) Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro hj
      exact ⟨Fin.mk j.val (lt_min j.2 hj), rfl⟩
    · rintro ⟨j', _, rfl⟩
      exact j'.2.trans_le (min_le_right _ _)
  have hinj2 : Function.Injective (fun j : Fin (min k m) => (⟨j.val, j.2.trans_le (min_le_left _ _)⟩ : Fin k)) := by
    intro a b hab
    apply Fin.ext
    have hv := congrArg Fin.val hab
    simpa using hv
  rw [e, Finset.card_image_of_injective _ hinj2]
  simp

theorem card_filter_col_comp_le (T : Box fr ≃ Fin k) (u : Fin k → Fin k)
    (hu : Function.Injective fun x => (rowOf T x, colOf T (u x))) (i : Fin r) (m : ℕ) :
    (Finset.univ.filter fun y => (colOf T (u y)).val < m ∧ rowOf T y = i).card ≤ min (fr.1 i) m := by
  classical
  refine le_min ?_ ?_
  · rw [← card_rowOf_eq T i]
    refine Finset.card_le_card fun y hy => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.2
  · have hinj : Set.InjOn (fun y => colOf T (u y))
        ↑(Finset.univ.filter fun y => (colOf T (u y)).val < m ∧ rowOf T y = i) := by
      intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_univ, Set.mem_setOf_eq, true_and] at ha hb
      exact hu (Prod.ext (ha.2.trans hb.2.symm) hab)
    calc (Finset.univ.filter fun y => (colOf T (u y)).val < m ∧ rowOf T y = i).card
        = ((Finset.univ.filter fun y => (colOf T (u y)).val < m ∧ rowOf T y = i).image
            fun y => colOf T (u y)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.filter fun j : Fin k => j.val < m).card := by
            refine Finset.card_le_card fun j hj => ?_
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            obtain ⟨y, ⟨hy1, _⟩, rfl⟩ := hj
            exact hy1
      _ = min k m := card_fin_val_lt k m
      _ ≤ m := min_le_right _ _


theorem col_lt_fr_of_injective (T : Box fr ≃ Fin k) (u : Equiv.Perm (Fin k))
    (hu : Function.Injective fun x => (rowOf T x, colOf T (u x))) (x : Fin k) :
    (colOf T (u x)).val < fr.1 (rowOf T x) := by
  classical
  set m := fr.1 (rowOf T x) with hm
  have hmemS : ∀ y : Fin k, rowOf T y ∈ Finset.univ := fun y => Finset.mem_univ _
  have hcard_u : (Finset.univ.filter fun y => (colOf T (u y)).val < m).card =
      ∑ i : Fin r, (Finset.univ.filter fun y => (colOf T (u y)).val < m ∧ rowOf T y = i).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := rowOf T)
      (s := Finset.univ.filter fun y => (colOf T (u y)).val < m) (t := Finset.univ) (by intro y _; simp)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.filter_filter]
  have hcard_id : (Finset.univ.filter fun y => (colOf T y).val < m).card =
      ∑ i : Fin r, (Finset.univ.filter fun y => (colOf T y).val < m ∧ rowOf T y = i).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := rowOf T)
      (s := Finset.univ.filter fun y => (colOf T y).val < m) (t := Finset.univ) (by intro y _; simp)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.filter_filter]
  have htotal : (Finset.univ.filter fun y => (colOf T (u y)).val < m).card =
      (Finset.univ.filter fun y => (colOf T y).val < m).card := by
    have e := Finset.card_equiv (α := Fin k) (β := Fin k) u
      (s := Finset.univ.filter fun y => (colOf T (u y)).val < m)
      (t := Finset.univ.filter fun y => (colOf T y).val < m) (by
      intro y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    exact e
  have hsum_eq : (∑ i : Fin r, (Finset.univ.filter fun y => (colOf T (u y)).val < m ∧ rowOf T y = i).card) =
      (∑ i : Fin r, (Finset.univ.filter fun y => (colOf T y).val < m ∧ rowOf T y = i).card) := by
    rw [← hcard_u, ← hcard_id, htotal]
  have hi := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun i => (Finset.univ.filter fun y => (colOf T (u y)).val < m ∧ rowOf T y = i).card)
    (g := fun i => (Finset.univ.filter fun y => (colOf T y).val < m ∧ rowOf T y = i).card)
    (fun i _ => by rw [card_filter_col_lt_row_eq]; exact card_filter_col_comp_le T u hu i m)).mp hsum_eq (rowOf T x) (Finset.mem_univ _)
  rw [card_filter_col_lt_row_eq] at hi
  rw [min_self] at hi
  have hsub : (Finset.univ.filter fun y => (colOf T (u y)).val < m ∧ rowOf T y = rowOf T x) ⊆
      Finset.univ.filter fun y => rowOf T y = rowOf T x := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.2
  have hEq : (Finset.univ.filter fun y => (colOf T (u y)).val < m ∧ rowOf T y = rowOf T x) =
      Finset.univ.filter fun y => rowOf T y = rowOf T x :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [card_rowOf_eq, hi]))
  have hx : x ∈ Finset.univ.filter fun y => (colOf T (u y)).val < m ∧ rowOf T y = rowOf T x := by
    rw [hEq]
    simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact hx.1


theorem mem_rowGroup_iff {T : Box fr ≃ Fin k} {π : Equiv.Perm (Fin k)} :
    π ∈ rowGroup T ↔ ∀ j, rowOf T (π j) = rowOf T j := by
  simp [rowGroup]

theorem mem_colGroup_iff {T : Box fr ≃ Fin k} {π : Equiv.Perm (Fin k)} :
    π ∈ colGroup T ↔ ∀ j, colOf T (π j) = colOf T j := by
  simp [colGroup]

theorem one_mem_rowGroup (T : Box fr ≃ Fin k) : (1 : Equiv.Perm (Fin k)) ∈ rowGroup T := by
  rw [mem_rowGroup_iff]; intro j; rfl

theorem one_mem_colGroup (T : Box fr ≃ Fin k) : (1 : Equiv.Perm (Fin k)) ∈ colGroup T := by
  rw [mem_colGroup_iff]; intro j; rfl

theorem rowGroup_mul_mem {T : Box fr ≃ Fin k} {π ρ : Equiv.Perm (Fin k)}
    (hπ : π ∈ rowGroup T) (hρ : ρ ∈ rowGroup T) : π * ρ ∈ rowGroup T := by
  rw [mem_rowGroup_iff] at hπ hρ ⊢
  intro j
  rw [Equiv.Perm.mul_apply, hπ, hρ]

theorem colGroup_mul_mem {T : Box fr ≃ Fin k} {π ρ : Equiv.Perm (Fin k)}
    (hπ : π ∈ colGroup T) (hρ : ρ ∈ colGroup T) : π * ρ ∈ colGroup T := by
  rw [mem_colGroup_iff] at hπ hρ ⊢
  intro j
  rw [Equiv.Perm.mul_apply, hπ, hρ]

theorem rowGroup_inv_mem {T : Box fr ≃ Fin k} {π : Equiv.Perm (Fin k)}
    (hπ : π ∈ rowGroup T) : π⁻¹ ∈ rowGroup T := by
  rw [mem_rowGroup_iff] at hπ ⊢
  intro j
  have h := hπ (π⁻¹ j)
  have h2 : π (π⁻¹ j) = j := by simp
  rw [h2] at h
  exact h.symm

theorem colGroup_inv_mem {T : Box fr ≃ Fin k} {π : Equiv.Perm (Fin k)}
    (hπ : π ∈ colGroup T) : π⁻¹ ∈ colGroup T := by
  rw [mem_colGroup_iff] at hπ ⊢
  intro j
  have h := hπ (π⁻¹ j)
  have h2 : π (π⁻¹ j) = j := by simp
  rw [h2] at h
  exact h.symm

theorem rowSym_mul_single_of_mem (T : Box fr ≃ Fin k) {ρ : Equiv.Perm (Fin k)} (hρ : ρ ∈ rowGroup T) :
    rowSym T * MonoidAlgebra.single ρ (1 : ℂ) = rowSym T := by
  classical
  have himg : Finset.image (fun π => π * ρ) (rowGroup T) = rowGroup T := by
    ext σ
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨π, hπ, rfl⟩
      exact rowGroup_mul_mem hπ hρ
    · intro hσ
      exact ⟨σ * ρ⁻¹, rowGroup_mul_mem hσ (rowGroup_inv_mem hρ), by group⟩
  unfold rowSym
  rw [Finset.sum_mul]
  have hterm : ∀ π ∈ rowGroup T, MonoidAlgebra.single π (1 : ℂ) * MonoidAlgebra.single ρ (1 : ℂ) =
      MonoidAlgebra.single (π * ρ) (1 : ℂ) := by
    intro π _
    rw [MonoidAlgebra.single_mul_single, mul_one]
  rw [Finset.sum_congr rfl (fun π hπ => hterm π hπ)]
  conv_rhs => rw [← himg]
  rw [Finset.sum_image (fun π₁ _ π₂ _ h => mul_right_cancel h)]

theorem single_mul_rowSym_of_mem (T : Box fr ≃ Fin k) {ρ : Equiv.Perm (Fin k)} (hρ : ρ ∈ rowGroup T) :
    MonoidAlgebra.single ρ (1 : ℂ) * rowSym T = rowSym T := by
  classical
  have himg : Finset.image (fun π => ρ * π) (rowGroup T) = rowGroup T := by
    ext σ
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨π, hπ, rfl⟩
      exact rowGroup_mul_mem hρ hπ
    · intro hσ
      exact ⟨ρ⁻¹ * σ, rowGroup_mul_mem (rowGroup_inv_mem hρ) hσ, by group⟩
  unfold rowSym
  rw [Finset.mul_sum]
  have hterm : ∀ π ∈ rowGroup T, MonoidAlgebra.single ρ (1 : ℂ) * MonoidAlgebra.single π (1 : ℂ) =
      MonoidAlgebra.single (ρ * π) (1 : ℂ) := by
    intro π _
    rw [MonoidAlgebra.single_mul_single, mul_one]
  rw [Finset.sum_congr rfl (fun π hπ => hterm π hπ)]
  conv_rhs => rw [← himg]
  rw [Finset.sum_image (fun π₁ _ π₂ _ h => mul_left_cancel h)]

theorem single_mul_colSym_of_mem (T : Box fr ≃ Fin k) {ρ : Equiv.Perm (Fin k)} (hρ : ρ ∈ colGroup T) :
    MonoidAlgebra.single ρ (1 : ℂ) * colSym T =
      ((Equiv.Perm.sign ρ : ℤ) : ℂ) • colSym T := by
  classical
  have himg : Finset.image (fun π => ρ * π) (colGroup T) = colGroup T := by
    ext σ
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨π, hπ, rfl⟩
      exact colGroup_mul_mem hρ hπ
    · intro hσ
      exact ⟨ρ⁻¹ * σ, colGroup_mul_mem (colGroup_inv_mem hρ) hσ, by group⟩
  unfold colSym
  rw [Finset.mul_sum, Finset.smul_sum]
  have hterm : ∀ π ∈ colGroup T, MonoidAlgebra.single ρ (1 : ℂ) *
        MonoidAlgebra.single π ((Equiv.Perm.sign π : ℤ) : ℂ) =
      MonoidAlgebra.single (ρ * π) ((Equiv.Perm.sign π : ℤ) : ℂ) := by
    intro π _
    rw [MonoidAlgebra.single_mul_single, one_mul]
  rw [Finset.sum_congr rfl (fun π hπ => hterm π hπ)]
  conv_rhs => rw [← himg]
  rw [Finset.sum_image (fun π₁ _ π₂ _ h => mul_left_cancel h)]
  apply Finset.sum_congr rfl
  intro σ _
  have hcoeff2 : ((Equiv.Perm.sign (ρ * σ) : ℤ) : ℂ) =
      ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    have h2 : Equiv.Perm.sign (ρ * σ) = Equiv.Perm.sign ρ * Equiv.Perm.sign σ :=
      Equiv.Perm.sign_mul ρ σ
    have h3 := congrArg (fun u : ℤˣ => (u : ℤ)) h2
    have h4 : ((Equiv.Perm.sign (ρ * σ) : ℤ) : ℂ) =
        ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
      exact_mod_cast h3
    simpa [Units.val_mul] using h4
  have hsq : ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ) = 1 := by
    have h : (Equiv.Perm.sign ρ : ℤ) * (Equiv.Perm.sign ρ : ℤ) = 1 := by
      have hu := Int.units_mul_self (Equiv.Perm.sign ρ)
      have hv := congrArg (fun u : ℤˣ => (u : ℤ)) hu
      simpa [Units.val_mul, Units.val_one] using hv
    exact_mod_cast h
  rw [MonoidAlgebra.smul_single, smul_eq_mul, hcoeff2, ← mul_assoc, hsq, one_mul]

theorem colSym_mul_single_of_mem (T : Box fr ≃ Fin k) {ρ : Equiv.Perm (Fin k)} (hρ : ρ ∈ colGroup T) :
    colSym T * MonoidAlgebra.single ρ (1 : ℂ) =
      ((Equiv.Perm.sign ρ : ℤ) : ℂ) • colSym T := by
  classical
  have himg : Finset.image (fun π => π * ρ) (colGroup T) = colGroup T := by
    ext σ
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨π, hπ, rfl⟩
      exact colGroup_mul_mem hπ hρ
    · intro hσ
      exact ⟨σ * ρ⁻¹, colGroup_mul_mem hσ (colGroup_inv_mem hρ), by group⟩
  unfold colSym
  rw [Finset.sum_mul, Finset.smul_sum]
  have hterm : ∀ π ∈ colGroup T, MonoidAlgebra.single π ((Equiv.Perm.sign π : ℤ) : ℂ) *
        MonoidAlgebra.single ρ (1 : ℂ) =
      MonoidAlgebra.single (π * ρ) ((Equiv.Perm.sign π : ℤ) : ℂ) := by
    intro π _
    rw [MonoidAlgebra.single_mul_single, mul_one]
  rw [Finset.sum_congr rfl (fun π hπ => hterm π hπ)]
  conv_rhs => rw [← himg]
  rw [Finset.sum_image (fun π₁ _ π₂ _ h => mul_right_cancel h)]
  apply Finset.sum_congr rfl
  intro σ _
  have hcoeff2 : ((Equiv.Perm.sign (σ * ρ) : ℤ) : ℂ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
    have h2 : Equiv.Perm.sign (σ * ρ) = Equiv.Perm.sign σ * Equiv.Perm.sign ρ :=
      Equiv.Perm.sign_mul σ ρ
    have h3 := congrArg (fun u : ℤˣ => (u : ℤ)) h2
    have h4 : ((Equiv.Perm.sign (σ * ρ) : ℤ) : ℂ) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
      exact_mod_cast h3
    simpa [Units.val_mul] using h4
  have hsq : ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ) = 1 := by
    have h : (Equiv.Perm.sign ρ : ℤ) * (Equiv.Perm.sign ρ : ℤ) = 1 := by
      have hu := Int.units_mul_self (Equiv.Perm.sign ρ)
      have hv := congrArg (fun u : ℤˣ => (u : ℤ)) hu
      simpa [Units.val_mul, Units.val_one] using hv
    exact_mod_cast h
  rw [MonoidAlgebra.smul_single, smul_eq_mul, hcoeff2]
  congr 1
  have h := hsq
  linear_combination -(((Equiv.Perm.sign σ : ℤ) : ℂ)) * h


theorem swap_mem_rowGroup {T : Box fr ≃ Fin k} {x y : Fin k} (h : rowOf T x = rowOf T y) :
    Equiv.swap x y ∈ rowGroup T := by
  rw [mem_rowGroup_iff]
  intro j
  by_cases hj : j = x
  · subst hj
    simp [Equiv.swap_apply_left, h]
  · by_cases hj2 : j = y
    · subst hj2
      simp [Equiv.swap_apply_right, h]
    · simp [Equiv.swap_apply_of_ne_of_ne hj hj2]

theorem swap_mem_colGroup {T : Box fr ≃ Fin k} {x y : Fin k} (h : colOf T x = colOf T y) :
    Equiv.swap x y ∈ colGroup T := by
  rw [mem_colGroup_iff]
  intro j
  by_cases hj : j = x
  · subst hj
    simp [Equiv.swap_apply_left, h]
  · by_cases hj2 : j = y
    · subst hj2
      simp [Equiv.swap_apply_right, h]
    · simp [Equiv.swap_apply_of_ne_of_ne hj hj2]

/-- Key vanishing, cross-tableau form: if `rowOf T x = rowOf T y` and
`colOf T' (σ⁻¹ x) = colOf T' (σ⁻¹ y)` then `rowSym T * σ * colSym T' = 0`. -/
theorem sandwich_eq_zero_of_witness {fr' : Frame k r} (T : Box fr ≃ Fin k) (T' : Box fr' ≃ Fin k)
    (σ : Equiv.Perm (Fin k)) {x y : Fin k} (hxy : x ≠ y)
    (hrow : rowOf T x = rowOf T y)
    (hcol : colOf T' (σ⁻¹ x) = colOf T' (σ⁻¹ y)) :
    rowSym T * MonoidAlgebra.single σ (1 : ℂ) * colSym T' = 0 := by
  classical
  have hxy' : σ⁻¹ x ≠ σ⁻¹ y := fun h => hxy ((σ⁻¹ : Equiv.Perm (Fin k)).injective h)
  have habsorb : rowSym T * MonoidAlgebra.single (Equiv.swap x y) (1 : ℂ) = rowSym T :=
    rowSym_mul_single_of_mem T (swap_mem_rowGroup hrow)
  have hsign : MonoidAlgebra.single (Equiv.swap (σ⁻¹ x) (σ⁻¹ y)) (1 : ℂ) * colSym T' =
      ((Equiv.Perm.sign (Equiv.swap (σ⁻¹ x) (σ⁻¹ y)) : ℤ) : ℂ) • colSym T' :=
    single_mul_colSym_of_mem T' (swap_mem_colGroup hcol)
  have hswap : MonoidAlgebra.single (Equiv.swap x y) (1 : ℂ) * MonoidAlgebra.single σ (1 : ℂ) =
      MonoidAlgebra.single σ (1 : ℂ) *
        MonoidAlgebra.single (Equiv.swap (σ⁻¹ x) (σ⁻¹ y)) (1 : ℂ) := by
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one,
      Equiv.swap_mul_eq_mul_swap]
  have hneg : ((Equiv.Perm.sign (Equiv.swap (σ⁻¹ x) (σ⁻¹ y)) : ℤ) : ℂ) = -1 := by
    rw [Equiv.Perm.sign_swap hxy']
    simp
  have key : rowSym T * MonoidAlgebra.single σ (1 : ℂ) * colSym T' =
      -(rowSym T * MonoidAlgebra.single σ (1 : ℂ) * colSym T') := by
    calc rowSym T * MonoidAlgebra.single σ (1 : ℂ) * colSym T'
        = rowSym T * (MonoidAlgebra.single (Equiv.swap x y) (1 : ℂ) *
            MonoidAlgebra.single σ (1 : ℂ)) * colSym T' := by
          rw [← mul_assoc (rowSym T), habsorb]
      _ = rowSym T * MonoidAlgebra.single σ (1 : ℂ) *
            (MonoidAlgebra.single (Equiv.swap (σ⁻¹ x) (σ⁻¹ y)) (1 : ℂ) * colSym T') := by
          rw [hswap]
          simp only [mul_assoc]
      _ = -(rowSym T * MonoidAlgebra.single σ (1 : ℂ) * colSym T') := by
          rw [hsign, hneg, neg_one_smul, mul_neg]
  have h2 : (2 : ℂ) • (rowSym T * MonoidAlgebra.single σ (1 : ℂ) * colSym T') = 0 := by
    rw [two_smul]
    nth_rewrite 2 [key]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)


theorem factorization_aux (T : Box fr ≃ Fin k) (u : Equiv.Perm (Fin k))
    (hu : Function.Injective fun x => (rowOf T x, colOf T (u x))) :
    ∃ p ∈ rowGroup T, ∃ q ∈ colGroup T, u⁻¹ = p * q := by
  classical
  have hcell : ∀ x : Fin k, (colOf T (u x)).val < fr.1 (rowOf T x) := fun x =>
    col_lt_fr_of_injective T u (fun a b h => hu (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))) x
  set g : Fin k → Fin k := fun x =>
    T ⟨(rowOf T x, colOf T (u x)), hcell x⟩ with hg
  have hgrow : ∀ x, rowOf T (g x) = rowOf T x := fun x => by
    show rowOf T (T ⟨(rowOf T x, colOf T (u x)), hcell x⟩) = rowOf T x
    unfold rowOf
    rw [Equiv.symm_apply_apply]
  have hgcol : ∀ x, colOf T (g x) = colOf T (u x) := fun x => by
    show colOf T (T ⟨(rowOf T x, colOf T (u x)), hcell x⟩) = colOf T (u x)
    unfold colOf
    rw [Equiv.symm_apply_apply]
  have hginj : Function.Injective g := by
    intro a b hab
    exact hu (Prod.ext ((hgrow a).symm.trans (by rw [hab, hgrow])) ((hgcol a).symm.trans (by rw [hab, hgcol])))
  set p : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj) with hp
  have hpapply : ∀ x, p x = g x := fun x => by
    rw [hp, Equiv.coe_ofBijective]
  have hprow : p ∈ rowGroup T := by
    rw [mem_rowGroup_iff] at *
    intro j
    rw [hpapply, hgrow]
  have hqcol : u * p⁻¹ ∈ colGroup T := by
    rw [mem_colGroup_iff]
    intro j
    have h1 : colOf T (g (p⁻¹ j)) = colOf T (u (p⁻¹ j)) := hgcol (p⁻¹ j)
    have h2 : g (p⁻¹ j) = j := by
      rw [← hpapply]
      simp
    rw [h2] at h1
    rw [Equiv.Perm.mul_apply]
    exact h1.symm
  refine ⟨p⁻¹, rowGroup_inv_mem hprow, (u * p⁻¹)⁻¹, colGroup_inv_mem hqcol, by group⟩


theorem sandwich_single_eq (T : Box fr ≃ Fin k) (σ : Equiv.Perm (Fin k)) :
    ∃ κ : ℂ, rowSym T * MonoidAlgebra.single σ (1 : ℂ) * colSym T = κ • youngSym T := by
  classical
  by_cases hwit : ∃ x y : Fin k, x ≠ y ∧ rowOf T x = rowOf T y ∧
      colOf T (σ⁻¹ x) = colOf T (σ⁻¹ y)
  · obtain ⟨x, y, hxy, hrow, hcol⟩ := hwit
    exact ⟨0, by rw [sandwich_eq_zero_of_witness T T σ hxy hrow hcol, zero_smul]⟩
  · push Not at hwit
    have hu : Function.Injective fun x => (rowOf T x, colOf T (σ⁻¹ x)) := by
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      by_contra hne
      exact hwit a b hne hab.1 hab.2
    obtain ⟨p, hp, q, hq, hσ⟩ := factorization_aux T σ⁻¹ hu
    have hσ' : σ = p * q := by
      have : σ⁻¹⁻¹ = p * q := hσ
      simpa using this
    refine ⟨((Equiv.Perm.sign q : ℤ) : ℂ), ?_⟩
    have hrow_abs : rowSym T * MonoidAlgebra.single p (1 : ℂ) = rowSym T :=
      rowSym_mul_single_of_mem T hp
    have hcol_abs : MonoidAlgebra.single q (1 : ℂ) * colSym T =
        ((Equiv.Perm.sign q : ℤ) : ℂ) • colSym T :=
      single_mul_colSym_of_mem T hq
    have hpq : MonoidAlgebra.single (p * q) (1 : ℂ) =
        MonoidAlgebra.single p (1 : ℂ) * MonoidAlgebra.single q (1 : ℂ) := by
      rw [MonoidAlgebra.single_mul_single, mul_one]
    rw [hσ', hpq, ← mul_assoc, hrow_abs, mul_assoc, hcol_abs, mul_smul_comm]
    rfl

theorem sandwich_general (T : Box fr ≃ Fin k) (x : MonoidAlgebra ℂ (Equiv.Perm (Fin k))) :
    ∃ κ : ℂ, rowSym T * x * colSym T = κ • youngSym T := by
  classical
  have hspan : rowSym T * x * colSym T ∈ Submodule.span ℂ {youngSym T} := by
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      obtain ⟨κ, hκ⟩ := sandwich_single_eq T g
      rw [MonoidAlgebra.of_apply, hκ]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    | add f g hf hg =>
      rw [mul_add, add_mul]
      exact Submodule.add_mem _ hf hg
    | smul r f hf =>
      rw [mul_smul_comm, smul_mul_assoc]
      exact Submodule.smul_mem _ _ hf
  obtain ⟨κ, hκ⟩ := Submodule.mem_span_singleton.mp hspan
  exact ⟨κ, hκ.symm⟩

theorem youngSym_sq (T : Box fr ≃ Fin k) :
    ∃ n : ℂ, youngSym T * youngSym T = n • youngSym T := by
  classical
  obtain ⟨κ, hκ⟩ := sandwich_general T (colSym T * rowSym T)
  refine ⟨κ, ?_⟩
  rw [youngSym] at *
  calc (rowSym T * colSym T) * (rowSym T * colSym T)
      = rowSym T * (colSym T * rowSym T) * colSym T := by simp only [mul_assoc]
    _ = κ • (rowSym T * colSym T) := hκ


theorem card_le_of_lex (i0 : Fin k) :
    (Finset.univ.filter fun i : Fin k => i.val ≤ i0.val).card = i0.val + 1 := by
  classical
  have hset : (Finset.univ.filter fun i : Fin k => i.val ≤ i0.val) = Finset.Iic i0 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    exact Fin.le_iff_val_le_val
  rw [hset]
  simp

theorem exists_witness_of_lexLT {fr fr' : Frame k k} (hlex : LexLT fr'.toInt fr.toInt)
    (T : Box fr ≃ Fin k) (T' : Box fr' ≃ Fin k) (σ : Equiv.Perm (Fin k)) :
    ∃ x y : Fin k, x ≠ y ∧ rowOf T x = rowOf T y ∧
      colOf T' (σ⁻¹ x) = colOf T' (σ⁻¹ y) := by
  classical
  obtain ⟨i0, hi0eq, hi0lt⟩ := hlex
  have hi0lt' : fr'.1 i0 < fr.1 i0 := by
    simp only [Frame.toInt] at hi0lt
    exact_mod_cast hi0lt
  have hi0eq' : ∀ j, j < i0 → fr'.1 j = fr.1 j := by
    intro j hj
    have h := hi0eq j hj
    simp only [Frame.toInt] at h
    exact_mod_cast h
  have hanti' : ∀ {a b : Fin k}, a ≤ b → fr'.1 b ≤ fr'.1 a := fun h => fr'.2.1 h
  -- abbreviations
  set A : Finset (Fin k) := Finset.univ.filter fun u => (colOf T' u).val < fr'.1 i0 with hAdef
  set B : Finset (Fin k) := Finset.univ.filter fun x => (rowOf T x).val ≤ i0.val with hBdef
  have hAcard : A.card = ∑ i : Fin k, min (fr'.1 i) (fr'.1 i0) := card_colOf_lt T' (fr'.1 i0)
  have hBcard : B.card = ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < i0.val + 1), fr.1 i := by
    have h := card_rowOf_lt T (i0.val + 1)
    have hset : (Finset.univ.filter fun x => (rowOf T x).val < i0.val + 1) = B := by
      rw [hBdef]
      apply Finset.filter_congr
      intro x _
      constructor <;> intro hlt <;> omega
    rw [hset] at h
    exact h
  have hsplit : (∑ i : Fin k, min (fr'.1 i) (fr'.1 i0)) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val ≤ i0.val), min (fr'.1 i) (fr'.1 i0)) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i0.val < i.val), min (fr'.1 i) (fr'.1 i0)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i.val ≤ i0.val)]
    congr 1
    apply Finset.sum_congr
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    · intro i _
      rfl
  have hmin_le : ∀ i : Fin k, i.val ≤ i0.val → min (fr'.1 i) (fr'.1 i0) = fr'.1 i0 := by
    intro i hi
    have hle : i ≤ i0 := Fin.le_iff_val_le_val.mpr hi
    have hge : fr'.1 i0 ≤ fr'.1 i := hanti' hle
    exact min_eq_right hge
  have hmin_gt : ∀ i : Fin k, i0.val < i.val → min (fr'.1 i) (fr'.1 i0) = fr'.1 i := by
    intro i hi
    have hle : i0 ≤ i := Fin.le_iff_val_le_val.mpr (le_of_lt hi)
    have hle2 : fr'.1 i ≤ fr'.1 i0 := hanti' hle
    exact min_eq_left hle2
  have hAeq : A.card = (i0.val + 1) * (fr'.1 i0) + ∑ i ∈ Finset.univ.filter (fun i : Fin k => i0.val < i.val), fr'.1 i := by
    rw [hAcard, hsplit]
    have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val ≤ i0.val), min (fr'.1 i) (fr'.1 i0)) =
        (i0.val + 1) * (fr'.1 i0) := by
      rw [Finset.sum_congr rfl (fun i hi => hmin_le i (Finset.mem_filter.mp hi).2),
        Finset.sum_const, card_le_of_lex i0, smul_eq_mul]
    rw [h1]
    congr 1
    exact Finset.sum_congr rfl (fun i hi => hmin_gt i (Finset.mem_filter.mp hi).2)
  -- key numeric inequality: |A| + |B| > (i0+1)*fr'_i0 + k
  have hsum_fr : (∑ i, fr.1 i) = k := fr.2.2
  have hsum_fr' : (∑ i, fr'.1 i) = k := fr'.2.2
  have hsplit_fr : (∑ i : Fin k, fr.1 i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < i0.val + 1), fr.1 i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i0.val < i.val), fr.1 i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i.val < i0.val + 1)]
    congr 1
    apply Finset.sum_congr
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      omega
    · intro i _
      rfl
  have hsplit_fr' : (∑ i : Fin k, fr'.1 i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < i0.val + 1), fr'.1 i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i0.val < i.val), fr'.1 i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i.val < i0.val + 1)]
    congr 1
    apply Finset.sum_congr
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      omega
    · intro i _
      rfl
  have hle_eq : (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < i0.val + 1), fr'.1 i) <
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < i0.val + 1), fr.1 i) := by
    have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin k => i.val < i0.val + 1), fr'.1 i ≤ fr.1 i := by
      intro i hi
      have hi' : i.val < i0.val + 1 := (Finset.mem_filter.mp hi).2
      by_cases hieq : i.val = i0.val
      · have : i = i0 := Fin.ext hieq
        rw [this]
        exact le_of_lt hi0lt'
      · have hlt : i < i0 := by
          rw [Fin.lt_def]
          omega
        exact le_of_eq (hi0eq' i hlt)
    refine Finset.sum_lt_sum hterm ⟨i0, ?_, hi0lt'⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by omega⟩
  have hgt_A : (i0.val + 1) * (fr'.1 i0) + k < A.card + B.card := by
    rw [hAeq, hBcard]
    have hk1 : k = (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < i0.val + 1), fr.1 i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin k => i0.val < i.val), fr.1 i) :=
      hsum_fr.symm.trans hsplit_fr
    have hk2 : k = (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < i0.val + 1), fr'.1 i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin k => i0.val < i.val), fr'.1 i) :=
      hsum_fr'.symm.trans hsplit_fr'
    omega
  -- A' = A ∩ σ⁻¹(B), card > (i0+1)*fr'_i0
  set A' : Finset (Fin k) := A.filter fun u => σ u ∈ B with hA'def
  have hA'card : (i0.val + 1) * (fr'.1 i0) < A'.card := by
    have h1 : A'.card ≥ A.card + B.card - k := by
      have hpre : (Finset.univ.filter fun u => σ u ∈ B).card = B.card := by
        have e := Finset.card_equiv (α := Fin k) (β := Fin k) σ
          (s := Finset.univ.filter fun u => σ u ∈ B) (t := B) (by
          intro u
          simp [hBdef])
        exact e
      have hunion : (A ∪ Finset.univ.filter fun u => σ u ∈ B) ⊆ Finset.univ := Finset.subset_univ _
      have hcard_union := Finset.card_union_le A (Finset.univ.filter fun u => σ u ∈ B)
      have hcard_univ : (Finset.univ : Finset (Fin k)).card = k := by simp
      have hA'eq : A' = A ∩ (Finset.univ.filter fun u => σ u ∈ B) := by
        rw [hBdef] at *
        ext u
        simp [hA'def, hAdef]
      have h := Finset.card_union_add_card_inter A (Finset.univ.filter fun u => σ u ∈ B)
      have hcard_inter : (A ∩ (Finset.univ.filter fun u => σ u ∈ B)).card = A'.card := by
        congr 1
        rw [hA'eq]
      rw [hcard_inter, hpre] at h
      have hle2 : (A ∪ Finset.univ.filter fun u => σ u ∈ B).card ≤ k := by
        calc (A ∪ Finset.univ.filter fun u => σ u ∈ B).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card hunion
          _ = k := by simp
      have hle3 : A.card + B.card ≤ A'.card + k := by omega
      exact Nat.sub_le_iff_le_add.mpr hle3
    have hgt_A' : (i0.val + 1) * (fr'.1 i0) + k < A.card + B.card := hgt_A
    omega
  -- pigeonhole on A' via φ(u) = ((col_T' u).val, (row_T (σ u)).val) into Fin(fr'_i0) × Fin(i0+1)
  have hφ : ¬ Function.Injective (fun u => ((colOf T' u).val, (rowOf T (σ u)).val)) := by
    intro hinj
    have hle := Finset.card_le_card_of_injOn (fun u => ((colOf T' u).val, (rowOf T (σ u)).val))
      (s := A') (t := Finset.range (fr'.1 i0) ×ˢ Finset.range (i0.val + 1)) ?_ ?_
    · rw [Finset.card_product, Finset.card_range, Finset.card_range, mul_comm] at hle
      omega
    · intro u hu
      have huA : (colOf T' u).val < fr'.1 i0 := by
        have : u ∈ A := (Finset.mem_filter.mp hu).1
        exact (Finset.mem_filter.mp this).2
      have huB : (rowOf T (σ u)).val ≤ i0.val := by
        have hσB : σ u ∈ B := (Finset.mem_filter.mp hu).2
        exact (Finset.mem_filter.mp hσB).2
      simp [huA, huB]
    · intro a ha b hb hab
      exact hinj hab
  rw [Function.Injective] at hφ
  push Not at hφ
  obtain ⟨a, b, hab, hne⟩ := hφ
  refine ⟨σ a, σ b, ?_, ?_, ?_⟩
  · intro h
    exact hne (σ.injective h)
  · have h2 := congrArg Prod.snd hab
    exact Fin.ext h2
  · have h1 := congrArg Prod.fst hab
    have e1 : colOf T' a = colOf T' b := Fin.ext h1
    have e2 : σ⁻¹ (σ a) = a := by simp
    have e3 : σ⁻¹ (σ b) = b := by simp
    rw [e2, e3]
    exact e1


theorem youngSym_mul_eq_zero_of_lexLT {fr fr' : Frame k k} (hlex : LexLT fr'.toInt fr.toInt)
    (T : StdTableau fr) (T' : StdTableau fr') :
    youngSym T.1 * youngSym T'.1 = 0 := by
  classical
  have hsingle : ∀ σ : Equiv.Perm (Fin k),
      rowSym T.1 * MonoidAlgebra.single σ (1 : ℂ) * colSym T'.1 = 0 := by
    intro σ
    obtain ⟨x, y, hxy, hrow, hcol⟩ := exists_witness_of_lexLT hlex T.1 T'.1 σ
    exact sandwich_eq_zero_of_witness T.1 T'.1 σ hxy hrow hcol
  have hgen : ∀ x : MonoidAlgebra ℂ (Equiv.Perm (Fin k)),
      rowSym T.1 * x * colSym T'.1 = 0 := by
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      rw [MonoidAlgebra.of_apply]
      exact hsingle g
    | add f g hf hg =>
      rw [mul_add, add_mul, hf, hg, add_zero]
    | smul r f hf =>
      rw [mul_smul_comm, smul_mul_assoc, hf, smul_zero]
  have h := hgen (colSym T.1 * rowSym T'.1)
  rw [youngSym, youngSym] at *
  calc (rowSym T.1 * colSym T.1) * (rowSym T'.1 * colSym T'.1)
      = rowSym T.1 * (colSym T.1 * rowSym T'.1) * colSym T'.1 := by simp only [mul_assoc]
    _ = 0 := h


theorem lemma_1_12_aux (k : ℕ) (fr : Frame k k) (T : StdTableau fr) :
    (∀ r ∈ rowGroup T.1,
      MonoidAlgebra.single r (1 : ℂ) * rowSym T.1 = rowSym T.1 ∧
        rowSym T.1 * MonoidAlgebra.single r (1 : ℂ) = rowSym T.1) ∧
    (∀ c ∈ colGroup T.1,
      MonoidAlgebra.single c ((Equiv.Perm.sign c : ℤ) : ℂ) * colSym T.1 = colSym T.1 ∧
        colSym T.1 * MonoidAlgebra.single c ((Equiv.Perm.sign c : ℤ) : ℂ) = colSym T.1) ∧
    (∀ r ∈ rowGroup T.1, ∀ c ∈ colGroup T.1,
      MonoidAlgebra.single r (1 : ℂ) * youngSym T.1 *
        MonoidAlgebra.single c ((Equiv.Perm.sign c : ℤ) : ℂ) = youngSym T.1) ∧
    (∀ e : MonoidAlgebra ℂ (Equiv.Perm (Fin k)),
      (∀ r ∈ rowGroup T.1, ∀ c ∈ colGroup T.1,
        MonoidAlgebra.single r (1 : ℂ) * e *
          MonoidAlgebra.single c ((Equiv.Perm.sign c : ℤ) : ℂ) = e) →
      ∃ z : ℂ, e = z • youngSym T.1) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    exact ⟨single_mul_rowSym_of_mem T.1 hr, rowSym_mul_single_of_mem T.1 hr⟩
  · intro c hc
    have h1 : MonoidAlgebra.single c ((Equiv.Perm.sign c : ℤ) : ℂ) * colSym T.1 = colSym T.1 := by
      rw [show MonoidAlgebra.single c ((Equiv.Perm.sign c : ℤ) : ℂ) =
          ((Equiv.Perm.sign c : ℤ) : ℂ) • MonoidAlgebra.single c (1 : ℂ) from by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], smul_mul_assoc,
        single_mul_colSym_of_mem T.1 hc]
      have hsq : ((Equiv.Perm.sign c : ℤ) : ℂ) * ((Equiv.Perm.sign c : ℤ) : ℂ) = 1 := by
        have h : (Equiv.Perm.sign c : ℤ) * (Equiv.Perm.sign c : ℤ) = 1 := by
          have hu := Int.units_mul_self (Equiv.Perm.sign c)
          have hv := congrArg (fun u : ℤˣ => (u : ℤ)) hu
          simpa [Units.val_mul, Units.val_one] using hv
        exact_mod_cast h
      rw [smul_smul, hsq, one_smul]
    have h2 : colSym T.1 * MonoidAlgebra.single c ((Equiv.Perm.sign c : ℤ) : ℂ) = colSym T.1 := by
      rw [show MonoidAlgebra.single c ((Equiv.Perm.sign c : ℤ) : ℂ) =
          ((Equiv.Perm.sign c : ℤ) : ℂ) • MonoidAlgebra.single c (1 : ℂ) from by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], mul_smul_comm,
        colSym_mul_single_of_mem T.1 hc]
      have hsq : ((Equiv.Perm.sign c : ℤ) : ℂ) * ((Equiv.Perm.sign c : ℤ) : ℂ) = 1 := by
        have h : (Equiv.Perm.sign c : ℤ) * (Equiv.Perm.sign c : ℤ) = 1 := by
          have hu := Int.units_mul_self (Equiv.Perm.sign c)
          have hv := congrArg (fun u : ℤˣ => (u : ℤ)) hu
          simpa [Units.val_mul, Units.val_one] using hv
        exact_mod_cast h
      rw [smul_smul, hsq, one_smul]
    exact ⟨h1, h2⟩
  · intro r hr c hc
    -- single r * (rowSym*colSym) * single c^sgn = rowSym*colSym using parts above
    have hr1 : MonoidAlgebra.single r (1:ℂ) * rowSym T.1 = rowSym T.1 :=
      single_mul_rowSym_of_mem T.1 hr
    have hc2 : colSym T.1 * MonoidAlgebra.single c ((Equiv.Perm.sign c : ℤ) : ℂ) = colSym T.1 := by
      rw [show MonoidAlgebra.single c ((Equiv.Perm.sign c : ℤ) : ℂ) =
          ((Equiv.Perm.sign c : ℤ) : ℂ) • MonoidAlgebra.single c (1 : ℂ) from by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], mul_smul_comm,
        colSym_mul_single_of_mem T.1 hc]
      have hsq : ((Equiv.Perm.sign c : ℤ) : ℂ) * ((Equiv.Perm.sign c : ℤ) : ℂ) = 1 := by
        have h : (Equiv.Perm.sign c : ℤ) * (Equiv.Perm.sign c : ℤ) = 1 := by
          have hu := Int.units_mul_self (Equiv.Perm.sign c)
          have hv := congrArg (fun u : ℤˣ => (u : ℤ)) hu
          simpa [Units.val_mul, Units.val_one] using hv
        exact_mod_cast h
      rw [smul_smul, hsq, one_smul]
    rw [youngSym, ← mul_assoc, hr1, mul_assoc, hc2]
  · intro e he
    -- Averaging: sum over r∈R, c∈C of single r * e * single c^sgn = |R||C| e.
    -- LHS = rowSym * e * colSym = κ • youngSym by sandwich_general.
    -- Need rowGroup/colGroup nonempty (contain 1) to divide.
    have h1mem : (1 : Equiv.Perm (Fin k)) ∈ rowGroup T.1 := by
      simp [rowGroup]
    have hcmem : (1 : Equiv.Perm (Fin k)) ∈ colGroup T.1 := by
      simp [colGroup]
    have hRcard : ((rowGroup T.1).card : ℂ) ≠ 0 := by
      have : 0 < (rowGroup T.1).card := Finset.card_pos.mpr ⟨1, h1mem⟩
      exact_mod_cast Nat.pos_iff_ne_zero.mp this
    have hCcard : ((colGroup T.1).card : ℂ) ≠ 0 := by
      have : 0 < (colGroup T.1).card := Finset.card_pos.mpr ⟨1, hcmem⟩
      exact_mod_cast Nat.pos_iff_ne_zero.mp this
    have hsum : rowSym T.1 * e * colSym T.1 =
        (((rowGroup T.1).card : ℂ) * ((colGroup T.1).card : ℂ)) • e := by
      have hterm : ∀ r ∈ rowGroup T.1, ∀ c ∈ colGroup T.1,
          MonoidAlgebra.single r (1:ℂ) * e *
            MonoidAlgebra.single c ((Equiv.Perm.sign c : ℤ) : ℂ) = e := he
      have hleft : rowSym T.1 * e * colSym T.1 =
          ∑ r ∈ rowGroup T.1, ∑ c ∈ colGroup T.1,
            MonoidAlgebra.single r (1:ℂ) * e *
              MonoidAlgebra.single c ((Equiv.Perm.sign c : ℤ) : ℂ) := by
        unfold rowSym colSym
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.mul_sum]
      rw [hleft]
      rw [Finset.sum_congr rfl (fun r hr => Finset.sum_congr rfl (fun c hc => hterm r hr c hc))]
      simp only [Finset.sum_const]
      rw [smul_smul]
      rw [← Nat.cast_smul_eq_nsmul ℂ]
      have hcast : (((rowGroup T.1).card * (colGroup T.1).card : ℕ) : ℂ)
          • e = (((rowGroup T.1).card : ℂ) * ((colGroup T.1).card : ℂ)) • e := by
        congr 1
        push_cast
        ring
      exact hcast
    obtain ⟨κ, hκ⟩ := sandwich_general T.1 e
    rw [hsum] at hκ
    refine ⟨(((rowGroup T.1).card : ℂ) * ((colGroup T.1).card : ℂ))⁻¹ * κ, ?_⟩
    have hne : (((rowGroup T.1).card : ℂ) * ((colGroup T.1).card : ℂ)) ≠ 0 :=
      mul_ne_zero hRcard hCcard
    have : e = (((rowGroup T.1).card : ℂ) * ((colGroup T.1).card : ℂ))⁻¹ • (κ • youngSym T.1) := by
      rw [← hκ, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [this, smul_smul]

end BipartiteQS.SchurWeyl

theorem solution (k : ℕ) (fr : BipartiteQS.SchurWeyl.Frame k k) (T : BipartiteQS.SchurWeyl.StdTableau fr) :
    (∀ r ∈ BipartiteQS.SchurWeyl.rowGroup T.1,
      MonoidAlgebra.single r (1 : ℂ) * BipartiteQS.SchurWeyl.rowSym T.1 = BipartiteQS.SchurWeyl.rowSym T.1 ∧
        BipartiteQS.SchurWeyl.rowSym T.1 * MonoidAlgebra.single r (1 : ℂ) = BipartiteQS.SchurWeyl.rowSym T.1) ∧
    (∀ c ∈ BipartiteQS.SchurWeyl.colGroup T.1,
      MonoidAlgebra.single c ((Equiv.Perm.sign c : ℤ) : ℂ) * BipartiteQS.SchurWeyl.colSym T.1 = BipartiteQS.SchurWeyl.colSym T.1 ∧
        BipartiteQS.SchurWeyl.colSym T.1 * MonoidAlgebra.single c ((Equiv.Perm.sign c : ℤ) : ℂ) = BipartiteQS.SchurWeyl.colSym T.1) ∧
    (∀ r ∈ BipartiteQS.SchurWeyl.rowGroup T.1, ∀ c ∈ BipartiteQS.SchurWeyl.colGroup T.1,
      MonoidAlgebra.single r (1 : ℂ) * BipartiteQS.SchurWeyl.youngSym T.1 *
        MonoidAlgebra.single c ((Equiv.Perm.sign c : ℤ) : ℂ) = BipartiteQS.SchurWeyl.youngSym T.1) ∧
    (∀ e : MonoidAlgebra ℂ (Equiv.Perm (Fin k)),
      (∀ r ∈ BipartiteQS.SchurWeyl.rowGroup T.1, ∀ c ∈ BipartiteQS.SchurWeyl.colGroup T.1,
        MonoidAlgebra.single r (1 : ℂ) * e *
          MonoidAlgebra.single c ((Equiv.Perm.sign c : ℤ) : ℂ) = e) →
      ∃ z : ℂ, e = z • BipartiteQS.SchurWeyl.youngSym T.1) :=
  BipartiteQS.SchurWeyl.lemma_1_12_aux k fr T
