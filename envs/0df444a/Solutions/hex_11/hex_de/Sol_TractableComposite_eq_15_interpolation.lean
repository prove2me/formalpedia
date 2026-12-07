-- Prove2me | solution 1 for TractableComposite.eq_15_interpolation
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T21:44:29.762063+00:00
-- url     : https://prove2.me/submissions/75f08e21-2c80-4724-8b90-814f8d1f78a8

import Mathlib
import Definitions.hex_3d.hex_f7.Def_TractableComposite_ip
import Definitions.hex_0b.hex_a5.Def_TractableComposite_phiBar
import Definitions.hex_6e.hex_17.Def_TractableComposite_vtx
import Definitions.hex_1c.hex_c3.Def_TractableComposite_IsMovement
import Definitions.hex_5f.hex_fe.Def_TractableComposite_stairVtx
import Definitions.hex_18.hex_56.Def_TractableComposite_alphaPi
import Definitions.hex_e7.hex_fa.Def_TractableComposite_bPi

open TractableComposite

namespace Eq15Aux

lemma gridPt_card_le {d n : ℕ} {π : Fin (d * n) → Fin d} (hπ : IsMovement π) (k : ℕ) (i : Fin d) :
    (Finset.univ.filter (fun t : Fin (d * n) => t.val < k ∧ π t = i)).card ≤ n := by
  calc
    (Finset.univ.filter (fun t : Fin (d * n) => t.val < k ∧ π t = i)).card
      ≤ (Finset.univ.filter (fun t : Fin (d * n) => π t = i)).card := by
          apply Finset.card_le_card
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact ht.2
    _ = n := hπ i

lemma gridPt_val_eq_card {d n : ℕ} {π : Fin (d * n) → Fin d} (hπ : IsMovement π) (k : ℕ) (i : Fin d) :
    (gridPt π k i).val = (Finset.univ.filter (fun t : Fin (d * n) => t.val < k ∧ π t = i)).card := by
  simp only [gridPt]
  exact Nat.min_eq_left (gridPt_card_le hπ k i)

lemma gridPt_zero {d n : ℕ} (π : Fin (d * n) → Fin d) (i : Fin d) :
    gridPt π 0 i = 0 := by
  ext; simp [gridPt]

lemma gridPt_last {d n : ℕ} {π : Fin (d * n) → Fin d} (hπ : IsMovement π) (i : Fin d) :
    gridPt π (d * n) i = Fin.last n := by
  ext
  rw [gridPt_val_eq_card hπ]
  have : Finset.univ.filter (fun t : Fin (d * n) => t.val < d * n ∧ π t = i) =
      Finset.univ.filter (fun t : Fin (d * n) => π t = i) := by
    ext t; simp
  rw [this, hπ i]; rfl

lemma gridPt_mono {d n : ℕ} (π : Fin (d * n) → Fin d) (i : Fin d) :
    Monotone (fun k => gridPt π k i) := by
  intro k₁ k₂ hk
  change (gridPt π k₁ i).val ≤ (gridPt π k₂ i).val
  simp only [gridPt]
  apply min_le_min_right n
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact ⟨lt_of_lt_of_le ht.1 hk, ht.2⟩

lemma gridPt_succ_ne {d n : ℕ} {π : Fin (d * n) → Fin d} (hπ : IsMovement π)
    (t : Fin (d * n)) {i : Fin d} (hi : i ≠ π t) :
    gridPt π (t.val + 1) i = gridPt π t.val i := by
  ext
  rw [gridPt_val_eq_card hπ, gridPt_val_eq_card hπ]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hs, hpi⟩
    refine ⟨?_, hpi⟩
    by_contra hge
    have hseq : s = t := by ext; omega
    subst hseq
    exact hi hpi.symm
  · rintro ⟨hs, hpi⟩
    exact ⟨by omega, hpi⟩

lemma gridPt_succ_eq {d n : ℕ} {π : Fin (d * n) → Fin d} (hπ : IsMovement π)
    (t : Fin (d * n)) :
    (gridPt π (t.val + 1) (π t)).val = (gridPt π t.val (π t)).val + 1 := by
  rw [gridPt_val_eq_card hπ, gridPt_val_eq_card hπ]
  have hset : Finset.univ.filter (fun s : Fin (d * n) => s.val < t.val + 1 ∧ π s = π t) =
      insert t (Finset.univ.filter (fun s : Fin (d * n) => s.val < t.val ∧ π s = π t)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hs, hpi⟩
      by_cases hst : s = t
      · exact Or.inl hst
      · refine Or.inr ⟨?_, hpi⟩
        have : s.val ≠ t.val := fun h => hst (Fin.ext h)
        omega
    · rintro (rfl | ⟨hs, hpi⟩)
      · exact ⟨by omega, rfl⟩
      · exact ⟨by omega, hpi⟩
  rw [hset, Finset.card_insert_of_notMem]
  simp

lemma sInf_gridPt_eq_succ {d n : ℕ} {π : Fin (d * n) → Fin d} (hπ : IsMovement π)
    (t : Fin (d * n)) :
    sInf {k : ℕ | (gridPt π (t.val + 1) (π t)).val ≤ (gridPt π k (π t)).val} = t.val + 1 := by
  apply le_antisymm
  · exact Nat.sInf_le (show (gridPt π (t.val + 1) (π t)).val ≤ (gridPt π (t.val + 1) (π t)).val from le_rfl)
  · apply le_csInf
    · exact ⟨t.val + 1, show (gridPt π (t.val + 1) (π t)).val ≤ (gridPt π (t.val + 1) (π t)).val from le_rfl⟩
    · intro k hk
      change (gridPt π (t.val + 1) (π t)).val ≤ (gridPt π k (π t)).val at hk
      by_contra hlt
      push Not at hlt
      have hle : k ≤ t.val := by omega
      have h1 : (gridPt π k (π t)).val ≤ (gridPt π t.val (π t)).val :=
        gridPt_mono π (π t) hle
      have h2 := gridPt_succ_eq hπ t
      omega

lemma exists_step_for_coord {d n : ℕ} {π : Fin (d * n) → Fin d} (hπ : IsMovement π)
    (i : Fin d) (j : Fin (n + 1)) (hj : 1 ≤ j.val) :
    ∃ t : Fin (d * n), π t = i ∧ gridPt π (t.val + 1) i = j ∧
      sInf {k : ℕ | j.val ≤ (gridPt π k i).val} = t.val + 1 := by
  let S : Set ℕ := {k : ℕ | j.val ≤ (gridPt π k i).val}
  have hne : S.Nonempty := by
    refine ⟨d * n, ?_⟩
    show j.val ≤ (gridPt π (d * n) i).val
    rw [gridPt_last hπ i]
    simp; omega
  let m := sInf S
  have hm_mem : m ∈ S := Nat.sInf_mem hne
  have hm_le : m ≤ d * n := Nat.sInf_le (by
    show j.val ≤ (gridPt π (d * n) i).val
    rw [gridPt_last hπ i]; simp; omega)
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have : j.val ≤ (gridPt π 0 i).val := hm0 ▸ hm_mem
    rw [gridPt_zero] at this
    simp only [Fin.val_zero] at this
    omega
  let t : Fin (d * n) := ⟨m - 1, by omega⟩
  have htsucc : t.val + 1 = m := by dsimp [t]; omega
  have hm1_not : ¬ j.val ≤ (gridPt π t.val i).val := by
    intro hmem
    have := Nat.sInf_le (s := S) hmem
    omega
  have hpi : π t = i := by
    by_contra hne_i
    have heq := gridPt_succ_ne hπ t (Ne.symm hne_i)
    rw [htsucc] at heq
    have : j.val ≤ (gridPt π t.val i).val := by rw [← heq]; exact hm_mem
    exact hm1_not this
  have hsucc := gridPt_succ_eq hπ t
  rw [hpi, htsucc] at hsucc
  have hgrid_eq : gridPt π (t.val + 1) i = j := by
    ext
    rw [htsucc]
    change j.val ≤ (gridPt π m i).val at hm_mem
    omega
  exact ⟨t, hpi, hgrid_eq, htsucc.symm⟩

lemma ip_stairVtx_diff {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    {π : Fin (d * n) → Fin d} (hπ : IsMovement π)
    (α : Fin d → Fin (n + 1) → ℝ) (t : Fin (d * n)) :
    ip α (stairVtx (vtx a) π (t.val + 1)) - ip α (stairVtx (vtx a) π t.val) =
      (∑ l : Fin (n + 1) with gridPt π (t.val + 1) (π t) ≤ l, α (π t) l) *
        (a (π t) (gridPt π (t.val + 1) (π t)) - a (π t) (gridPt π t.val (π t))) := by
  simp only [ip, stairVtx]
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (π t)]
  · rw [← Finset.sum_sub_distrib]
    have hsucc := gridPt_succ_eq hπ t
    have hterm : ∀ l : Fin (n + 1),
        α (π t) l * vtx a (π t) (gridPt π (t.val + 1) (π t)) l -
          α (π t) l * vtx a (π t) (gridPt π t.val (π t)) l =
        if gridPt π (t.val + 1) (π t) ≤ l then
          α (π t) l * (a (π t) (gridPt π (t.val + 1) (π t)) - a (π t) (gridPt π t.val (π t)))
        else 0 := by
      intro l
      simp only [vtx]
      split_ifs with hle
      · have h1 : min l (gridPt π (t.val + 1) (π t)) = gridPt π (t.val + 1) (π t) := min_eq_right hle
        have h2 : min l (gridPt π t.val (π t)) = gridPt π t.val (π t) :=
          min_eq_right ((gridPt_mono π (π t) (Nat.le_succ t.val)).trans hle)
        rw [h1, h2]; ring
      · have hle' : l ≤ gridPt π t.val (π t) := by
          rw [Fin.le_iff_val_le_val] at hle ⊢
          omega
        have h1 : min l (gridPt π (t.val + 1) (π t)) = l :=
          min_eq_left (hle'.trans (gridPt_mono π (π t) (Nat.le_succ t.val)))
        have h2 : min l (gridPt π t.val (π t)) = l := min_eq_left hle'
        rw [h1, h2]; ring
    simp_rw [hterm]
    rw [← Finset.sum_filter, ← Finset.sum_mul]
  · intro i _ hne
    rw [gridPt_succ_ne hπ t hne, sub_self]
  · intro h; exact absurd (Finset.mem_univ (π t)) h

lemma sum_alphaPi_tail {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ) (φ : (Fin d → ℝ) → ℝ)
    (π : Fin (d * n) → Fin d) (i : Fin d) (j : Fin (n + 1)) (hj : 1 ≤ j.val) :
    ∑ l : Fin (n + 1) with j ≤ l, alphaPi a φ π i l = theta a φ π i j := by
  suffices ∀ r : ℕ, ∀ (hr : r < n),
      ∑ l : Fin (n + 1) with n - r ≤ l.val, alphaPi a φ π i l =
        theta a φ π i ⟨n - r, by omega⟩ by
    have h := this (n - j.val) (by omega)
    have hsub : n - (n - j.val) = j.val := by omega
    have hfilt : Finset.univ.filter (fun l : Fin (n + 1) => j ≤ l) =
        Finset.univ.filter (fun l : Fin (n + 1) => n - (n - j.val) ≤ l.val) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsub]
      rfl
    rw [hfilt, h]
    congr 1
    ext
    exact hsub
  intro r
  induction r with
  | zero =>
    intro hr
    have hfilt : Finset.univ.filter (fun l : Fin (n + 1) => n - 0 ≤ l.val) = {Fin.last n} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_last]
      omega
    rw [hfilt, Finset.sum_singleton]
    have hne0 : (Fin.last n).val ≠ 0 := by simp; omega
    have hnotlt : ¬ (Fin.last n).val < n := by simp
    simp only [alphaPi, hne0, ↓reduceIte, hnotlt, ↓reduceDIte]
    rfl
  | succ r ih =>
    intro hr
    let l₀ : Fin (n + 1) := ⟨n - (r + 1), by omega⟩
    have hfilt : Finset.univ.filter (fun l : Fin (n + 1) => n - (r + 1) ≤ l.val) =
        insert l₀ (Finset.univ.filter (fun l : Fin (n + 1) => n - r ≤ l.val)) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, l₀, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_insert]
    · rw [ih (by omega)]
      have hne0 : l₀.val ≠ 0 := by dsimp [l₀]; omega
      have hlt : l₀.val < n := by dsimp [l₀]; omega
      simp only [alphaPi, hne0, ↓reduceIte, hlt, ↓reduceDIte]
      have hnext : (⟨l₀.val + 1, by omega⟩ : Fin (n + 1)) = ⟨n - r, by omega⟩ := by
        ext; dsimp [l₀]; omega
      rw [hnext]
      ring
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, l₀]
      omega

lemma phiBar_stairVtx {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ) (φ : (Fin d → ℝ) → ℝ)
    (π : Fin (d * n) → Fin d) (k : ℕ) :
    phiBar φ (stairVtx (vtx a) π k) = φ (fun i => a i (gridPt π k i)) := by
  simp only [phiBar, stairVtx, vtx]
  congr 1
  ext i
  rw [min_eq_right (Fin.le_last _)]

end Eq15Aux

theorem solution {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i)) (φ : (Fin d → ℝ) → ℝ) (hφ : Continuous φ)
    (π : Fin (d * n) → Fin d) (hπ : IsMovement π) :
    (∀ i, alphaPi a φ π i 0 = 0) ∧
    (∀ k : Fin (d * n + 1),
      ip (alphaPi a φ π) (stairVtx (vtx a) π k) + bPi a φ π = phiBar φ (stairVtx (vtx a) π k)) ∧
    ∀ (α : Fin d → Fin (n + 1) → ℝ) (b : ℝ), (∀ i, α i 0 = 0) →
      (∀ k : Fin (d * n + 1), ip α (stairVtx (vtx a) π k) + b = phiBar φ (stairVtx (vtx a) π k)) →
      α = alphaPi a φ π ∧ b = bPi a φ π := by
  refine ⟨fun i => by simp [alphaPi], ?_, ?_⟩
  · -- Interpolation at all vertices
    have hind : ∀ k : ℕ, k ≤ d * n →
        ip (alphaPi a φ π) (stairVtx (vtx a) π k) + bPi a φ π =
          phiBar φ (stairVtx (vtx a) π k) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [Eq15Aux.phiBar_stairVtx]
        simp only [bPi, Eq15Aux.gridPt_zero]
        ring
      | succ k ih =>
        intro hk
        let t : Fin (d * n) := ⟨k, by omega⟩
        have hdiff := Eq15Aux.ip_stairVtx_diff a hπ (alphaPi a φ π) t
        have hsucc := Eq15Aux.gridPt_succ_eq hπ t
        have hjpos : 1 ≤ (gridPt π (k + 1) (π t)).val := by
          change 1 ≤ (gridPt π (t.val + 1) (π t)).val
          omega
        rw [Eq15Aux.sum_alphaPi_tail a φ π (π t) (gridPt π (t.val + 1) (π t)) hjpos] at hdiff
        have htheta : theta a φ π (π t) (gridPt π (t.val + 1) (π t)) =
            (phiBar φ (stairVtx (vtx a) π (t.val + 1)) - phiBar φ (stairVtx (vtx a) π t.val)) /
              (a (π t) (gridPt π (t.val + 1) (π t)) - a (π t) (gridPt π t.val (π t))) := by
          simp only [theta, Eq15Aux.sInf_gridPt_eq_succ hπ t, Eq15Aux.phiBar_stairVtx]
          have hsub : (⟨(gridPt π (t.val + 1) (π t)).val - 1, by omega⟩ : Fin (n + 1)) =
              gridPt π t.val (π t) := by
            ext; dsimp; omega
          rw [hsub]
          simp
        rw [htheta] at hdiff
        have hlt : gridPt π t.val (π t) < gridPt π (t.val + 1) (π t) := by
          change (gridPt π t.val (π t)).val < (gridPt π (t.val + 1) (π t)).val
          omega
        have hden : a (π t) (gridPt π (t.val + 1) (π t)) - a (π t) (gridPt π t.val (π t)) ≠ 0 :=
          sub_ne_zero.mpr (ne_of_gt (ha (π t) hlt))
        rw [div_mul_cancel₀ _ hden] at hdiff
        have hih := ih (by omega)
        dsimp [t] at hdiff
        linarith
    intro k
    exact hind k.val (Nat.le_of_lt_succ k.isLt)
  · -- Uniqueness
    intro α b hα0 hinterp
    have htail : ∀ (i : Fin d) (j : Fin (n + 1)), 1 ≤ j.val →
        ∑ l : Fin (n + 1) with j ≤ l, α i l = theta a φ π i j := by
      intro i j hj
      rcases Eq15Aux.exists_step_for_coord hπ i j hj with ⟨t, hpi, hgrid, hsInf⟩
      have h1 := hinterp ⟨t.val + 1, by omega⟩
      have h0 := hinterp ⟨t.val, by omega⟩
      have hdiff := Eq15Aux.ip_stairVtx_diff a hπ α t
      have hsucc := Eq15Aux.gridPt_succ_eq hπ t
      rw [hpi, hgrid] at hdiff hsucc
      have hprev : gridPt π t.val i = ⟨j.val - 1, by omega⟩ := by
        ext; dsimp; omega
      have hlt : gridPt π t.val i < j := by
        change (gridPt π t.val i).val < j.val
        omega
      have hden : a i j - a i (gridPt π t.val i) ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt (ha i hlt))
      have hval : (∑ l : Fin (n + 1) with j ≤ l, α i l) * (a i j - a i (gridPt π t.val i)) =
          phiBar φ (stairVtx (vtx a) π (t.val + 1)) - phiBar φ (stairVtx (vtx a) π t.val) := by
        linarith
      have htheta : theta a φ π i j =
          (phiBar φ (stairVtx (vtx a) π (t.val + 1)) - phiBar φ (stairVtx (vtx a) π t.val)) /
            (a i j - a i (gridPt π t.val i)) := by
        simp only [theta, hsInf, Eq15Aux.phiBar_stairVtx, hprev]
        simp
      rw [htheta, eq_div_iff hden]
      exact hval
    have hα_eq : α = alphaPi a φ π := by
      ext i j
      by_cases hj0 : j.val = 0
      · have hj : j = 0 := Fin.ext hj0
        rw [hj, hα0 i]
        simp [alphaPi]
      · by_cases hlt : j.val < n
        · simp only [alphaPi, hj0, ↓reduceIte, hlt, ↓reduceDIte]
          have h1 := htail i j (by omega)
          have h2 := htail i ⟨j.val + 1, by omega⟩ (by dsimp; omega)
          have hfilt : Finset.univ.filter (fun l : Fin (n + 1) => j ≤ l) =
              insert j (Finset.univ.filter (fun l : Fin (n + 1) => (⟨j.val + 1, by omega⟩ : Fin (n + 1)) ≤ l)) := by
            ext l
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.le_iff_val_le_val, Fin.ext_iff]
            omega
          rw [hfilt, Finset.sum_insert] at h1
          · linarith
          · simp [Fin.le_iff_val_le_val]
        · simp only [alphaPi, hj0, ↓reduceIte, hlt, ↓reduceDIte]
          have h1 := htail i j (by omega)
          have hfilt : Finset.univ.filter (fun l : Fin (n + 1) => j ≤ l) = {j} := by
            ext l
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.le_iff_val_le_val, Fin.ext_iff]
            omega
          rwa [hfilt, Finset.sum_singleton] at h1
    refine ⟨hα_eq, ?_⟩
    have h0 := hinterp 0
    rw [hα_eq, Eq15Aux.phiBar_stairVtx] at h0
    simp only [bPi, Fin.val_zero, Eq15Aux.gridPt_zero] at h0 ⊢
    linarith
