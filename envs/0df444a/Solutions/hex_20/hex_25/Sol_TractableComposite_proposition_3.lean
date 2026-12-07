-- Prove2me | solution 1 for TractableComposite.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T21:48:08.00826+00:00
-- url     : https://prove2.me/submissions/4a2b01de-83c0-4ea2-bc7a-529286b87afa

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Supermodularity_Monotonicity_SupermodularOn
import Definitions.hex_44.hex_8f.Def_TractableComposite_prodVert
import Definitions.hex_ca.hex_c2.Def_TractableComposite_concOn
import Definitions.hex_fb.hex_10.Def_TractableComposite_ConcaveExtendable
import Definitions.hex_1c.hex_c3.Def_TractableComposite_IsMovement
import Definitions.hex_5f.hex_fe.Def_TractableComposite_stairVtx
import Definitions.hex_4c.hex_31.Def_TractableComposite_stairSimplex
import Definitions.hex_29.hex_94.Def_TractableComposite_zeta
import Definitions.hex_d6.hex_d7.Def_TractableComposite_Delta

open TractableComposite

namespace Prop3Aux

lemma zeta_sup {n : ℕ} (j₁ j₂ : Fin (n + 1)) :
    zeta n j₁ ⊔ zeta n j₂ = zeta n (j₁ ⊔ j₂) := by
  ext l
  simp only [Pi.sup_apply, zeta]
  rcases le_total j₁ j₂ with h | h
  · rw [sup_eq_right.mpr h]
    by_cases h1 : l ≤ j₁
    · have h2 : l ≤ j₂ := h1.trans h
      simp [h1, h2]
    · by_cases h2 : l ≤ j₂ <;> simp [h1, h2]
  · rw [sup_eq_left.mpr h]
    by_cases h2 : l ≤ j₂
    · have h1 : l ≤ j₁ := h2.trans h
      simp [h1, h2]
    · by_cases h1 : l ≤ j₁ <;> simp [h1, h2]

lemma zeta_inf {n : ℕ} (j₁ j₂ : Fin (n + 1)) :
    zeta n j₁ ⊓ zeta n j₂ = zeta n (j₁ ⊓ j₂) := by
  ext l
  simp only [Pi.inf_apply, zeta]
  rcases le_total j₁ j₂ with h | h
  · rw [inf_eq_left.mpr h]
    by_cases h1 : l ≤ j₁
    · have h2 : l ≤ j₂ := h1.trans h
      simp [h1, h2]
    · by_cases h2 : l ≤ j₂ <;> simp [h1, h2]
  · rw [inf_eq_right.mpr h]
    by_cases h2 : l ≤ j₂
    · have h1 : l ≤ j₁ := h2.trans h
      simp [h1, h2]
    · by_cases h1 : l ≤ j₁ <;> simp [h1, h2]

lemma zeta_mono {n : ℕ} : Monotone (zeta n) := by
  intro j₁ j₂ h l
  simp only [zeta]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans h) h2
  · exact zero_le_one
  · exact le_rfl

lemma prodVert_zeta_lattice {d n : ℕ} :
    ∀ x ∈ prodVert (fun _ : Fin d => zeta n),
      ∀ y ∈ prodVert (fun _ : Fin d => zeta n),
        x ⊔ y ∈ prodVert (fun _ : Fin d => zeta n) ∧
        x ⊓ y ∈ prodVert (fun _ : Fin d => zeta n) := by
  rintro x ⟨g₁, rfl⟩ y ⟨g₂, rfl⟩
  constructor
  · refine ⟨fun i => g₁ i ⊔ g₂ i, ?_⟩
    ext i l
    simpa [Pi.sup_apply] using congr_fun (zeta_sup (g₁ i) (g₂ i)) l
  · refine ⟨fun i => g₁ i ⊓ g₂ i, ?_⟩
    ext i l
    simpa [Pi.inf_apply] using congr_fun (zeta_inf (g₁ i) (g₂ i)) l

lemma zeta_mem_Delta {d n : ℕ} (g : Fin d → Fin (n + 1)) :
    (fun i => zeta n (g i)) ∈ Delta d n := by
  intro i
  refine ⟨?_, ?_, ?_⟩
  · simp [zeta]
  · simp only [zeta]
    split_ifs <;> norm_num
  · intro j
    simp only [zeta]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ((Fin.castSucc_le_succ j).trans h1) h2
    · exact zero_le_one
    · exact le_rfl

lemma Delta_convex {d n : ℕ} : Convex ℝ (Delta d n) := by
  intro x hx y hy a b ha hb hab i
  rcases hx i with ⟨hx0, hxn, hxm⟩
  rcases hy i with ⟨hy0, hyn, hym⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [hx0, hy0, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  · intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : a * x i j.succ ≤ a * x i j.castSucc := mul_le_mul_of_nonneg_left (hxm j) ha
    have h2 : b * y i j.succ ≤ b * y i j.castSucc := mul_le_mul_of_nonneg_left (hym j) hb
    linarith

lemma Delta_antitone {d n : ℕ} {z : Fin d → Fin (n + 1) → ℝ} (hz : z ∈ Delta d n) (i : Fin d) :
    Antitone (z i) := by
  intro j₁ j₂ h
  have hstep : ∀ k : ℕ, ∀ (hk : k < n), z i ⟨k + 1, by omega⟩ ≤ z i ⟨k, by omega⟩ := fun k hk =>
    (hz i).2.2 ⟨k, hk⟩
  have hnat : ∀ m : ℕ, ∀ (hm : j₁.val + m ≤ n),
      z i ⟨j₁.val + m, by omega⟩ ≤ z i j₁ := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih =>
      intro hm
      have h1 : z i ⟨j₁.val + m + 1, by omega⟩ ≤ z i ⟨j₁.val + m, by omega⟩ :=
        hstep (j₁.val + m) (by omega)
      exact h1.trans (ih (by omega))
  have hdiff := hnat (j₂.val - j₁.val) (by omega)
  have heq : (⟨j₁.val + (j₂.val - j₁.val), by omega⟩ : Fin (n + 1)) = j₂ := by
    ext; dsimp; omega
  rwa [heq] at hdiff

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
  ext
  simp [gridPt]

lemma gridPt_last {d n : ℕ} {π : Fin (d * n) → Fin d} (hπ : IsMovement π) (i : Fin d) :
    gridPt π (d * n) i = Fin.last n := by
  ext
  rw [gridPt_val_eq_card hπ]
  have : Finset.univ.filter (fun t : Fin (d * n) => t.val < d * n ∧ π t = i) =
      Finset.univ.filter (fun t : Fin (d * n) => π t = i) := by
    ext t
    simp
  rw [this, hπ i]
  rfl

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

lemma exists_movement_mem_stairSimplex {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (z : Fin d → Fin (n + 1) → ℝ) (hz : z ∈ Delta d n) :
    ∃ π : Fin (d * n) → Fin d, IsMovement π ∧ z ∈ stairSimplex (fun _ => zeta n) π := by
  let key : Fin d × Fin n → ℝ ×ₗ (Fin n ×ₗ Fin d) :=
    fun p => toLex (- z p.1 p.2.succ, toLex (p.2, p.1))
  let f : Fin (d * n) → ℝ ×ₗ (Fin n ×ₗ Fin d) := fun t => key (finProdFinEquiv.symm t)
  let e : Equiv.Perm (Fin (d * n)) := Tuple.sort f
  let σ : Fin (d * n) ≃ Fin d × Fin n := e.trans finProdFinEquiv.symm
  have hmono : Monotone (key ∘ σ) := Tuple.monotone_sort f
  let π : Fin (d * n) → Fin d := fun t => (σ t).1
  have hπ : IsMovement π := by
    intro i
    have hbij : Finset.univ.filter (fun t : Fin (d * n) => π t = i) =
        Finset.univ.image (fun j : Fin n => σ.symm (i, j)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, π]
      constructor
      · intro h
        refine ⟨(σ t).2, ?_⟩
        apply σ.injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext h.symm rfl
      · rintro ⟨j, rfl⟩
        simp
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ h
      have := σ.symm.injective h
      exact (Prod.mk.inj this).2
  -- Key order property within each row: smaller j comes strictly earlier in σ
  have hrow_lt : ∀ {t₁ t₂ : Fin (d * n)}, (σ t₁).1 = (σ t₂).1 → (σ t₁).2 < (σ t₂).2 → t₁ < t₂ := by
    intro t₁ t₂ hi hj
    by_contra hle
    push Not at hle
    have hkey : key (σ t₂) ≤ key (σ t₁) := hmono hle
    have hzle : z (σ t₂).1 (σ t₂).2.succ ≤ z (σ t₁).1 (σ t₁).2.succ := by
      rw [← hi]
      exact Delta_antitone hz (σ t₁).1 (Fin.succ_le_succ_iff.mpr hj.le)
    rw [Prod.Lex.le_iff] at hkey
    simp only [key, ofLex_toLex] at hkey
    rcases hkey with hlt | ⟨heq, hlex2⟩
    · linarith
    · rw [Prod.Lex.le_iff] at hlex2
      simp only [ofLex_toLex] at hlex2
      rcases hlex2 with hlt2 | ⟨heq2, _⟩
      · exact not_lt_of_ge hlt2.le hj
      · exact ne_of_lt hj heq2.symm
  -- Equivalence: j.succ ≤ gridPt π k i ↔ (σ.symm (i, j)).val < k
  have hgrid_iff : ∀ (i : Fin d) (j : Fin n) (k : ℕ),
      j.succ ≤ gridPt π k i ↔ (σ.symm (i, j)).val < k := by
    intro i j k
    change j.val + 1 ≤ (gridPt π k i).val ↔ (σ.symm (i, j)).val < k
    rw [gridPt_val_eq_card hπ]
    constructor
    · intro hcard
      by_contra hk
      push Not at hk
      have hsub : Finset.univ.filter (fun s : Fin (d * n) => s.val < k ∧ π s = i) ⊆
          (Finset.univ.filter (fun j' : Fin n => j' < j)).image (fun j' => σ.symm (i, j')) := by
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hs ⊢
        refine ⟨(σ s).2, ?_, ?_⟩
        · by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with heq | hlt
          · have hs_eq : s = σ.symm (i, j) := by
              apply σ.injective
              rw [Equiv.apply_symm_apply]
              exact Prod.ext hs.2 heq.symm
            subst hs_eq
            omega
          · have hlt_s : σ.symm (i, j) < s := hrow_lt (by simpa [π] using hs.2.symm) (by simp [hlt])
            have : (σ.symm (i, j)).val < s.val := hlt_s
            omega
        · apply σ.injective
          rw [Equiv.apply_symm_apply]
          exact Prod.ext hs.2.symm rfl
      have hle_card := Finset.card_le_card hsub
      have hcard_img : ((Finset.univ.filter (fun j' : Fin n => j' < j)).image
          (fun j' => σ.symm (i, j'))).card ≤ j.val := by
        calc
          _ ≤ (Finset.univ.filter (fun j' : Fin n => j' < j)).card := Finset.card_image_le
          _ = j.val := by
              have : (Finset.univ.filter (fun j' : Fin n => j' < j)) = Finset.Iio j := by
                ext x; simp
              rw [this, Fin.card_Iio]
      omega
    · intro hlt
      have hsub : (Finset.univ.filter (fun j' : Fin n => j' ≤ j)).image (fun j' => σ.symm (i, j')) ⊆
          Finset.univ.filter (fun s : Fin (d * n) => s.val < k ∧ π s = i) := by
        intro s hs
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        rcases hs with ⟨j', hj', rfl⟩
        refine ⟨?_, by simp [π]⟩
        rcases eq_or_lt_of_le hj' with rfl | hlt'
        · exact hlt
        · have : σ.symm (i, j') < σ.symm (i, j) := hrow_lt (by simp) (by simp [hlt'])
          exact lt_trans this hlt
      have hle_card := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective] at hle_card
      · have hcard_Iic : (Finset.univ.filter (fun j' : Fin n => j' ≤ j)).card = j.val + 1 := by
          have : (Finset.univ.filter (fun j' : Fin n => j' ≤ j)) = Finset.Iic j := by
            ext x; simp
          rw [this, Fin.card_Iic]
        omega
      · intro j₁ j₂ h
        exact (Prod.mk.inj (σ.symm.injective h)).2
  -- Define telescoping sequence u : Fin (d * n + 2) → ℝ
  let u : Fin (d * n + 2) → ℝ := fun k =>
    if hk0 : k.val = 0 then 1
    else if hkl : k.val ≤ d * n then
      z (σ ⟨k.val - 1, by omega⟩).1 (σ ⟨k.val - 1, by omega⟩).2.succ
    else 0
  have hu_anti : ∀ k : Fin (d * n + 1), u k.succ ≤ u k.castSucc := by
    intro k
    by_cases hk0 : k.val = 0
    · have h1le : 1 ≤ d * n := Nat.mul_pos hd hn
      have hu0 : u k.castSucc = 1 := by
        dsimp only [u]; rw [dif_pos (by simp [hk0])]
      have hu1 : u k.succ = z (σ ⟨0, by omega⟩).1 (σ ⟨0, by omega⟩).2.succ := by
        dsimp only [u]
        rw [dif_neg (by simp [hk0]), dif_pos (by simp [hk0, h1le])]
        have hidx : (⟨k.succ.val - 1, by simp [hk0]; omega⟩ : Fin (d * n)) = ⟨0, by omega⟩ := by
          ext; simp [hk0]
        rw [hidx]
      rw [hu0, hu1]
      have := Delta_antitone hz (σ ⟨0, by omega⟩).1 (Fin.zero_le (σ ⟨0, by omega⟩).2.succ)
      rwa [(hz _).1] at this
    · by_cases hkl : k.val < d * n
      · have hu_c : u k.castSucc = z (σ ⟨k.val - 1, by omega⟩).1 (σ ⟨k.val - 1, by omega⟩).2.succ := by
          dsimp only [u]
          rw [dif_neg (by simpa using hk0), dif_pos (by simp [Nat.le_of_lt hkl])]
          rfl
        have hu_s : u k.succ = z (σ ⟨k.val, hkl⟩).1 (σ ⟨k.val, hkl⟩).2.succ := by
          dsimp only [u]
          rw [dif_neg (by simp), dif_pos (by simp [Nat.succ_le_of_lt hkl])]
          have hidx : (⟨k.succ.val - 1, by simp; omega⟩ : Fin (d * n)) = ⟨k.val, hkl⟩ := by
            ext; simp
          rw [hidx]
        rw [hu_c, hu_s]
        have hkey : key (σ ⟨k.val - 1, by omega⟩) ≤ key (σ ⟨k.val, hkl⟩) :=
          hmono (show (⟨k.val - 1, by omega⟩ : Fin (d * n)) ≤ ⟨k.val, hkl⟩ by
            change k.val - 1 ≤ k.val; omega)
        rw [Prod.Lex.le_iff] at hkey
        simp only [key, ofLex_toLex] at hkey
        rcases hkey with hlt | ⟨heq, _⟩ <;> linarith
      · have hkeq : k.val = d * n := by omega
        have hu_c : u k.castSucc = z (σ ⟨d * n - 1, by omega⟩).1 (σ ⟨d * n - 1, by omega⟩).2.succ := by
          dsimp only [u]
          rw [dif_neg (by simpa using hk0), dif_pos (by simp [hkeq])]
          have hidx : (⟨k.castSucc.val - 1, by simp [hkeq]; omega⟩ : Fin (d * n)) = ⟨d * n - 1, by omega⟩ := by
            ext; simp [hkeq]
          rw [hidx]
        have hu_s : u k.succ = 0 := by
          dsimp only [u]
          rw [dif_neg (by simp), dif_neg (by simp [hkeq])]
        rw [hu_c, hu_s]
        have h1 := Delta_antitone hz (σ ⟨d * n - 1, by omega⟩).1 (Fin.le_last (σ ⟨d * n - 1, by omega⟩).2.succ)
        exact le_trans (hz _).2.1 h1
  let w : Fin (d * n + 1) → ℝ := fun k => u k.castSucc - u k.succ
  have hw_nonneg : ∀ k : Fin (d * n + 1), 0 ≤ w k := fun k => sub_nonneg.mpr (hu_anti k)
  have htail_sum : ∀ m : Fin (d * n + 2),
      ∑ k : Fin (d * n + 1) with m.val ≤ k.val, w k = u m := by
    intro m
    -- Prove by reverse induction on d * n + 1 - m.val
    suffices ∀ r : ℕ, ∀ (hr : r ≤ d * n + 1),
        ∑ k : Fin (d * n + 1) with d * n + 1 - r ≤ k.val, w k =
          u ⟨d * n + 1 - r, by omega⟩ by
      have h := this (d * n + 1 - m.val) (by omega)
      have heq : d * n + 1 - (d * n + 1 - m.val) = m.val := by omega
      simp only [heq] at h
      exact h
    intro r
    induction r with
    | zero =>
      intro _
      have hempty : Finset.univ.filter (fun k : Fin (d * n + 1) => d * n + 1 - 0 ≤ k.val) = ∅ := by
        ext k; simp; omega
      rw [hempty, Finset.sum_empty]
      have : ¬ (d * n + 1 ≤ d * n) := by omega
      simp [u, this]
    | succ r ih =>
      intro hr
      let k₀ : Fin (d * n + 1) := ⟨d * n - r, by omega⟩
      have hfilt : Finset.univ.filter (fun k : Fin (d * n + 1) => d * n + 1 - (r + 1) ≤ k.val) =
          insert k₀ (Finset.univ.filter (fun k : Fin (d * n + 1) => d * n + 1 - r ≤ k.val)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k₀, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_insert]
      · rw [ih (by omega)]
        simp only [w, k₀]
        have h1 : (⟨d * n - r, by omega⟩ : Fin (d * n + 1)).castSucc =
            ⟨d * n + 1 - (r + 1), by omega⟩ := by ext; simp
        have h2 : (⟨d * n - r, by omega⟩ : Fin (d * n + 1)).succ =
            ⟨d * n + 1 - r, by omega⟩ := by ext; simp; omega
        rw [h1, h2]
        ring
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, k₀]
        omega
  have hw_sum : ∑ k : Fin (d * n + 1), w k = 1 := by
    have h := htail_sum 0
    have hfilt : Finset.univ.filter (fun k : Fin (d * n + 1) => (0 : Fin (d * n + 2)).val ≤ k.val) =
        Finset.univ := by ext k; simp
    rw [hfilt] at h
    simpa [u] using h
  have hz_eq : ∑ k : Fin (d * n + 1), w k • stairVtx (fun _ => zeta n) π k.val = z := by
    ext i l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stairVtx]
    refine Fin.cases ?_ ?_ l
    · simp only [zeta, Fin.zero_le, ↓reduceIte, mul_one, hw_sum, (hz i).1]
    · intro j
      let t₀ : Fin (d * n) := σ.symm (i, j)
      have hterm : ∀ k : Fin (d * n + 1),
          w k * zeta n (gridPt π k.val i) j.succ = if t₀.val + 1 ≤ k.val then w k else 0 := by
        intro k
        simp only [zeta, hgrid_iff i j k.val]
        by_cases hk : t₀.val < k.val
        · have hk' : t₀.val + 1 ≤ k.val := hk
          simp [hk, hk', t₀]
        · have hk' : ¬ t₀.val + 1 ≤ k.val := hk
          simp [hk, hk', t₀]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      have h := htail_sum ⟨t₀.val + 1, by omega⟩
      rw [h]
      have h1 : (t₀.val + 1 ≠ 0) := by omega
      have h2 : t₀.val + 1 ≤ d * n := by omega
      simp only [u, h1, h2, ↓reduceDIte]
      have ht₀ : (⟨t₀.val + 1 - 1, by omega⟩ : Fin (d * n)) = t₀ := by ext; simp
      rw [ht₀]
      simp [t₀]
  refine ⟨π, hπ, ?_⟩
  rw [stairSimplex, ← hz_eq]
  exact (convex_convexHull ℝ _).sum_mem (fun k _ => hw_nonneg k) hw_sum
    (fun k _ => subset_convexHull ℝ _ (Set.mem_range_self k))

end Prop3Aux

theorem solution {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (∀ x ∈ (prodVert (fun _ : Fin d => zeta n)), ∀ y ∈ (prodVert (fun _ : Fin d => zeta n)), x ⊔ y ∈ (prodVert (fun _ : Fin d => zeta n)) ∧ x ⊓ y ∈ (prodVert (fun _ : Fin d => zeta n))) ∧
    (∀ z ∈ Delta d n, ∃ π : Fin (d * n) → Fin d, IsMovement π ∧ z ∈ stairSimplex (fun _ => zeta n) π) ∧
    ∀ η : (Fin d → Fin (n + 1) → ℝ) → ℝ, Supermodularity.Monotonicity.SupermodularOn η (prodVert (fun _ : Fin d => zeta n)) →
      ConcaveExtendable (Delta d n) (prodVert (fun _ : Fin d => zeta n)) η →
      ∀ π : Fin (d * n) → Fin d, IsMovement π →
      ∀ w : Fin (d * n + 1) → ℝ, (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
        concOn (Delta d n) η (∑ k, w k • stairVtx (fun _ => zeta n) π k) =
          ∑ k, w k * η (stairVtx (fun _ => zeta n) π k) := by
  refine ⟨Prop3Aux.prodVert_zeta_lattice, Prop3Aux.exists_movement_mem_stairSimplex hd hn, ?_⟩
  intro η hsup hext π hπ w hw hw1
  let V : ℕ → Fin d → Fin (n + 1) → ℝ := fun k => stairVtx (fun _ => zeta n) π k
  let z : Fin d → Fin (n + 1) → ℝ := ∑ k : Fin (d * n + 1), w k • V k.val
  have hV_vert : ∀ k : ℕ, V k ∈ prodVert (fun _ : Fin d => zeta n) :=
    fun k => ⟨gridPt π k, rfl⟩
  have hV_Delta : ∀ k : ℕ, V k ∈ Delta d n := fun k => Prop3Aux.zeta_mem_Delta (gridPt π k)
  have hz_Delta : z ∈ Delta d n := by
    have := Prop3Aux.Delta_convex.sum_mem (fun k _ => hw k) hw1 (fun k _ => hV_Delta k.val)
    simpa [z] using this
  -- Define the affine upper bound L
  let L : (Fin d → Fin (n + 1) → ℝ) → ℝ := fun u =>
    η (V 0) + ∑ t : Fin (d * n),
      (η (V (t.val + 1)) - η (V t.val)) * u (π t) (gridPt π (t.val + 1) (π t))
  have hL_affine : ∀ (m : ℕ) (μ : Fin m → ℝ) (p : Fin m → (Fin d → Fin (n + 1) → ℝ)),
      ∑ r, μ r = 1 → L (∑ r, μ r • p r) = ∑ r, μ r * L (p r) := by
    intro m μ p hμ1
    simp only [L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hμ1, one_mul]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    ext r
    congr 1
    ext t
    ring
  have hV_eval : ∀ (m : ℕ) (t : Fin (d * n)),
      V m (π t) (gridPt π (t.val + 1) (π t)) = if t.val < m then 1 else 0 := by
    intro m t
    simp only [V, stairVtx, zeta]
    by_cases htm : t.val < m
    · have hle : gridPt π (t.val + 1) (π t) ≤ gridPt π m (π t) :=
        Prop3Aux.gridPt_mono π (π t) htm
      simp [htm, hle]
    · have hlt : gridPt π m (π t) < gridPt π (t.val + 1) (π t) := by
        have h1 : (gridPt π m (π t)).val ≤ (gridPt π t.val (π t)).val :=
          Prop3Aux.gridPt_mono π (π t) (Nat.le_of_not_lt htm)
        have h2 := Prop3Aux.gridPt_succ_eq hπ t
        change (gridPt π m (π t)).val < (gridPt π (t.val + 1) (π t)).val
        omega
      have hnot : ¬ gridPt π (t.val + 1) (π t) ≤ gridPt π m (π t) := not_le_of_gt hlt
      simp [htm, hnot]
  have hL_V : ∀ m : ℕ, m ≤ d * n → L (V m) = η (V m) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [L, hV_eval]
    | succ m ih =>
      intro hm
      have hdiff : L (V (m + 1)) - L (V m) = η (V (m + 1)) - η (V m) := by
        simp only [L]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        let t₀ : Fin (d * n) := ⟨m, by omega⟩
        rw [Finset.sum_eq_single t₀]
        · rw [hV_eval (m + 1) t₀, hV_eval m t₀]
          simp [t₀]
        · intro t _ hne
          rw [hV_eval (m + 1) t, hV_eval m t]
          have hval : t.val ≠ m := fun h => hne (Fin.ext h)
          by_cases hlt : t.val < m
          · have hlt1 : t.val < m + 1 := by omega
            simp [hlt, hlt1]
          · have hlt1 : ¬ t.val < m + 1 := by omega
            simp [hlt, hlt1]
        · intro h; exact absurd (Finset.mem_univ t₀) h
      linarith [ih (by omega)]
  have hL_major : ∀ x ∈ prodVert (fun _ : Fin d => zeta n), η x ≤ L x := by
    rintro x ⟨g, rfl⟩
    have hind : ∀ k : ℕ, k ≤ d * n →
        η ((fun i => zeta n (g i)) ⊓ V k) ≤
          η (V 0) + ∑ t : Fin (d * n) with t.val < k,
            (η (V (t.val + 1)) - η (V t.val)) *
              zeta n (g (π t)) (gridPt π (t.val + 1) (π t)) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hinf0 : (fun i => zeta n (g i)) ⊓ V 0 = V 0 := by
          ext i l
          have h := congr_fun (Prop3Aux.zeta_inf (g i) (gridPt π 0 i)) l
          simpa [V, stairVtx, Prop3Aux.gridPt_zero] using h
        rw [hinf0]
        simp
      | succ k ih =>
        intro hk
        let t₀ : Fin (d * n) := ⟨k, by omega⟩
        have hfilt : Finset.univ.filter (fun t : Fin (d * n) => t.val < k + 1) =
            insert t₀ (Finset.univ.filter (fun t : Fin (d * n) => t.val < k)) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, t₀, Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_insert]
        · have hstep : η ((fun i => zeta n (g i)) ⊓ V (k + 1)) -
              η ((fun i => zeta n (g i)) ⊓ V k) ≤
              (η (V (k + 1)) - η (V k)) * zeta n (g (π t₀)) (gridPt π (k + 1) (π t₀)) := by
            by_cases hle : gridPt π (k + 1) (π t₀) ≤ g (π t₀)
            · have hzeta1 : zeta n (g (π t₀)) (gridPt π (k + 1) (π t₀)) = 1 := by
                simp [zeta, hle]
              rw [hzeta1, mul_one]
              have ha_mem : (fun i => zeta n (g i)) ⊓ V (k + 1) ∈
                  prodVert (fun _ : Fin d => zeta n) :=
                (Prop3Aux.prodVert_zeta_lattice _ ⟨g, rfl⟩ _ (hV_vert (k + 1))).2
              have hinf_eq : ((fun i => zeta n (g i)) ⊓ V (k + 1)) ⊓ V k =
                  (fun i => zeta n (g i)) ⊓ V k := by
                have hVk_le : V k ≤ V (k + 1) := by
                  intro i
                  exact Prop3Aux.zeta_mono (Prop3Aux.gridPt_mono π i (Nat.le_succ k))
                rw [inf_assoc, inf_eq_right.mpr hVk_le]
              have hsup_eq : ((fun i => zeta n (g i)) ⊓ V (k + 1)) ⊔ V k = V (k + 1) := by
                ext i l
                simp only [Pi.sup_apply, Pi.inf_apply, V, stairVtx]
                have h1 := congr_fun (Prop3Aux.zeta_inf (g i) (gridPt π (k + 1) i)) l
                have h2 := congr_fun (Prop3Aux.zeta_sup (g i ⊓ gridPt π (k + 1) i) (gridPt π k i)) l
                simp only [Pi.inf_apply, Pi.sup_apply] at h1 h2
                rw [h1, h2]
                congr 1
                by_cases hi : i = π t₀
                · subst hi
                  rw [inf_eq_right.mpr hle]
                  exact sup_eq_left.mpr (Prop3Aux.gridPt_mono π (π t₀) (Nat.le_succ k))
                · rw [Prop3Aux.gridPt_succ_ne hπ t₀ hi]
                  exact sup_eq_right.mpr inf_le_right
              have hsm := hsup ha_mem (hV_vert k)
              rw [hsup_eq, hinf_eq] at hsm
              linarith
            · have hzeta0 : zeta n (g (π t₀)) (gridPt π (k + 1) (π t₀)) = 0 := by
                simp [zeta, hle]
              rw [hzeta0, mul_zero]
              have heq_inf : (fun i => zeta n (g i)) ⊓ V (k + 1) =
                  (fun i => zeta n (g i)) ⊓ V k := by
                ext i l
                simp only [Pi.inf_apply, V, stairVtx]
                have h1 := congr_fun (Prop3Aux.zeta_inf (g i) (gridPt π (k + 1) i)) l
                have h2 := congr_fun (Prop3Aux.zeta_inf (g i) (gridPt π k i)) l
                simp only [Pi.inf_apply] at h1 h2
                rw [h1, h2]
                congr 1
                by_cases hi : i = π t₀
                · subst hi
                  have hlt : g (π t₀) < gridPt π (k + 1) (π t₀) := lt_of_not_ge hle
                  have hsucc := Prop3Aux.gridPt_succ_eq hπ t₀
                  have ht₀_val : t₀.val = k := rfl
                  rw [ht₀_val] at hsucc
                  have hg_le : g (π t₀) ≤ gridPt π k (π t₀) := by
                    change (g (π t₀)).val ≤ (gridPt π k (π t₀)).val
                    change (g (π t₀)).val < (gridPt π (k + 1) (π t₀)).val at hlt
                    omega
                  rw [inf_eq_left.mpr hlt.le, inf_eq_left.mpr hg_le]
                · rw [Prop3Aux.gridPt_succ_ne hπ t₀ hi]
              rw [heq_inf, sub_self]
          linarith [ih (by omega)]
        · simp [t₀]
    have hfinal := hind (d * n) le_rfl
    have hinf_last : (fun i => zeta n (g i)) ⊓ V (d * n) = (fun i => zeta n (g i)) := by
      ext i l
      simp only [Pi.inf_apply, V, stairVtx, Prop3Aux.gridPt_last hπ]
      have h := congr_fun (Prop3Aux.zeta_inf (g i) (Fin.last n)) l
      simp only [Pi.inf_apply] at h
      rw [h, inf_eq_left.mpr (Fin.le_last (g i))]
    have hfilt_univ : Finset.univ.filter (fun t : Fin (d * n) => t.val < d * n) = Finset.univ := by
      ext t; simp
    rw [hinf_last, hfilt_univ] at hfinal
    exact hfinal
  -- Evaluate concOn
  rw [hext z hz_Delta, concOn]
  have htarget : L z = ∑ k : Fin (d * n + 1), w k * η (V k.val) := by
    rw [hL_affine (d * n + 1) w (fun k => V k.val) hw1]
    congr 1
    ext k
    rw [hL_V k.val (Nat.le_of_lt_succ k.isLt)]
  apply le_antisymm
  · apply csSup_le
    · exact ⟨∑ k : Fin (d * n + 1), w k * η (V k.val),
        d * n + 1, w, fun k => V k.val, hw, hw1, fun k => hV_vert k.val, rfl, rfl⟩
    · rintro y ⟨m, μ, p, hμ, hμ1, hp, hsum, rfl⟩
      calc
        ∑ r, μ r * η (p r)
          ≤ ∑ r, μ r * L (p r) :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hL_major (p r) (hp r)) (hμ r)
        _ = L (∑ r, μ r • p r) := (hL_affine m μ p hμ1).symm
        _ = L z := by rw [hsum]
        _ = ∑ k : Fin (d * n + 1), w k * η (V k.val) := htarget
  · apply le_csSup
    · refine ⟨∑ k : Fin (d * n + 1), w k * η (V k.val), ?_⟩
      rintro y ⟨m, μ, p, hμ, hμ1, hp, hsum, rfl⟩
      calc
        ∑ r, μ r * η (p r)
          ≤ ∑ r, μ r * L (p r) :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hL_major (p r) (hp r)) (hμ r)
        _ = L (∑ r, μ r • p r) := (hL_affine m μ p hμ1).symm
        _ = L z := by rw [hsum]
        _ = ∑ k : Fin (d * n + 1), w k * η (V k.val) := htarget
    · exact ⟨d * n + 1, w, fun k => V k.val, hw, hw1, fun k => hV_vert k.val, rfl, rfl⟩
