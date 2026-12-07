-- Prove2me | solution 1 for TractableComposite.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T22:40:19.037137+00:00
-- url     : https://prove2.me/submissions/1e1b16b3-bda4-45d7-a491-015e240f9649

import Mathlib
import Definitions.hex_3d.hex_f7.Def_TractableComposite_ip
import Definitions.hex_0b.hex_a5.Def_TractableComposite_phiBar
import Definitions.hex_14.hex_c4.Def_TractableComposite_P
import Definitions.hex_bd.hex_6c.Def_TractableComposite_Q
import Definitions.hex_ca.hex_c2.Def_TractableComposite_concOn
import Definitions.hex_f8.hex_ee.Def_TractableComposite_IsTightFacet
import Definitions.hex_08.hex_c4.Def_TractableComposite_FJ
import Definitions.hex_f2.hex_12.Def_TractableComposite_QJ
import Definitions.hex_60.hex_86.Def_TractableComposite_restrictJ
import Definitions.hex_b7.hex_90.Def_TractableComposite_padJ
import Definitions.hex_54.hex_54.Def_TractableComposite_phiBarJ
import Definitions.hex_4e.hex_6f.Def_TractableComposite_liftS
import Definitions.hex_54.hex_92.Def_TractableComposite_Jof
import Definitions.hex_c6.hex_3c.Def_TractableComposite_IsPolyhedralOn
import Definitions.hex_d5.hex_ef.Def_TractableComposite_liftProg
import Theorems.hex_48.hex_dd.Thm_TractableComposite_proposition_1
import Theorems.hex_11.hex_cd.Thm_TractableComposite_lemma_3

open TractableComposite

namespace Prop2Helpers

/-! ## Section 1: Monotone-chain upper hull (`liftProg` ticks and correctness) -/

private noncomputable def segLine {n : ℕ} (ai ui : Fin (n + 1) → ℝ)
    (l r : Fin (n + 1)) (x : ℝ) : ℝ :=
  ui l + ((x - ai l) / (ai r - ai l)) * (ui r - ui l)

private lemma segLine_left {n : ℕ} (ai ui : Fin (n + 1) → ℝ) (l r : Fin (n + 1)) :
    segLine ai ui l r (ai l) = ui l := by
  simp [segLine]

private lemma segLine_right {n : ℕ} (ai ui : Fin (n + 1) → ℝ) {l r : Fin (n + 1)}
    (hne : ai r - ai l ≠ 0) :
    segLine ai ui l r (ai r) = ui r := by
  unfold segLine
  field_simp [hne]
  ring

private lemma segLine_affine {n : ℕ} (ai ui : Fin (n + 1) → ℝ) (l r : Fin (n + 1))
    (w : Fin (n + 1) → ℝ) (hw1 : ∑ k, w k = 1) :
    ∑ k, w k * segLine ai ui l r (ai k) = segLine ai ui l r (∑ k, w k * ai k) := by
  unfold segLine
  set m := (ui r - ui l) / (ai r - ai l)
  have hterm : ∀ k, w k * (ui l + ((ai k - ai l) / (ai r - ai l)) * (ui r - ui l)) =
      w k * (ui l - m * ai l) + m * (w k * ai k) := by
    intro k; dsimp [m]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw1, one_mul]
  dsimp [m]; ring

private lemma segLine_le_of_endpoints {n : ℕ} (ai ui : Fin (n + 1) → ℝ)
    (ha : StrictMono ai) {l₁ r₁ l₂ r₂ j : Fin (n + 1)}
    (h1 : l₁ < r₁) (h2 : l₂ < r₂) (hlj : l₁ ≤ j) (hjr : j ≤ r₁)
    (hl : ui l₁ ≤ segLine ai ui l₂ r₂ (ai l₁))
    (hr : ui r₁ ≤ segLine ai ui l₂ r₂ (ai r₁)) :
    segLine ai ui l₁ r₁ (ai j) ≤ segLine ai ui l₂ r₂ (ai j) := by
  have hda1 : 0 < ai r₁ - ai l₁ := sub_pos.mpr (ha h1)
  have hda2 : 0 < ai r₂ - ai l₂ := sub_pos.mpr (ha h2)
  set t := (ai j - ai l₁) / (ai r₁ - ai l₁)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (ha.monotone hlj)) hda1.le
  have ht1 : t ≤ 1 := (div_le_one hda1).mpr (sub_le_sub_right (ha.monotone hjr) _)
  have hL1 : segLine ai ui l₁ r₁ (ai j) = (1 - t) * ui l₁ + t * ui r₁ := by
    unfold segLine; dsimp [t]; ring
  have hL2 : segLine ai ui l₂ r₂ (ai j) =
      (1 - t) * segLine ai ui l₂ r₂ (ai l₁) + t * segLine ai ui l₂ r₂ (ai r₁) := by
    unfold segLine; dsimp [t]; field_simp [hda1.ne', hda2.ne']; ring
  rw [hL1, hL2]
  nlinarith

private noncomputable def popSpec {n : ℕ} (ai ui : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    List (Fin (n + 1)) → List (Fin (n + 1))
  | t₁ :: t₂ :: rest =>
      if (ui t₁ - ui t₂) * (ai k - ai t₂) ≤ (ai t₁ - ai t₂) * (ui k - ui t₂) then
        popSpec ai ui k (t₂ :: rest)
      else t₁ :: t₂ :: rest
  | st => st

private lemma popSpec_length_le {n : ℕ} (ai ui : Fin (n + 1) → ℝ) (k : Fin (n + 1))
    (st : List (Fin (n + 1))) :
    (popSpec ai ui k st).length ≤ st.length := by
  induction st using popSpec.induct (ai := ai) (ui := ui) (k := k) with
  | case1 t₁ t₂ rest hcond ih =>
    simp only [popSpec, if_pos hcond]
    exact ih.trans (Nat.le_succ _)
  | case2 t₁ t₂ rest hcond =>
    simp only [popSpec, if_neg hcond, le_refl]
  | case3 st h =>
    cases st with
    | nil => simp [popSpec]
    | cons a l =>
      cases l with
      | nil => simp [popSpec]
      | cons b r => exact (h a b r rfl).elim

private lemma popSpec_stopped {n : ℕ} (ai ui : Fin (n + 1) → ℝ) (k : Fin (n + 1))
    (st : List (Fin (n + 1))) :
    ∀ t₁ t₂ rest, popSpec ai ui k st = t₁ :: t₂ :: rest →
      (ai t₁ - ai t₂) * (ui k - ui t₂) < (ui t₁ - ui t₂) * (ai k - ai t₂) := by
  induction st using popSpec.induct (ai := ai) (ui := ui) (k := k) with
  | case1 t₁ t₂ rest hcond ih =>
    simp only [popSpec, if_pos hcond]
    exact ih
  | case2 t₁ t₂ rest hcond =>
    simp only [popSpec, if_neg hcond]
    intro a b r heq
    injection heq with h1 h2
    injection h2 with h3 _
    subst h1; subst h3
    exact lt_of_not_ge hcond
  | case3 st h =>
    cases st with
    | nil => intro a b r heq; simp [popSpec] at heq
    | cons a l =>
      cases l with
      | nil => intro a' b r heq; simp [popSpec] at heq
      | cons b r => exact (h a b r rfl).elim

private structure StackInv {n : ℕ} (ai ui : Fin (n + 1) → ℝ) (m : ℕ) (hm : m ≤ n)
    (st : List (Fin (n + 1))) : Prop where
  ne_nil : st ≠ []
  decreasing : st.Pairwise (· > ·)
  head_eq : st.head ne_nil = ⟨m, Nat.lt_succ_of_le hm⟩
  last_eq : st.getLast ne_nil = 0
  concave : ∀ p (hp : p + 2 < st.length),
    (ai st[p + 1] - ai st[p + 2]) * (ui st[p] - ui st[p + 2]) <
      (ui st[p + 1] - ui st[p + 2]) * (ai st[p] - ai st[p + 2])
  dom : ∀ p (hp : p + 1 < st.length) (j : Fin (n + 1)),
    st[p + 1] ≤ j → j ≤ st[p] → ui j ≤ segLine ai ui st[p + 1] st[p] (ai j)

private structure PopInv {n : ℕ} (ai ui : Fin (n + 1) → ℝ) (m : ℕ) (k : Fin (n + 1))
    (st : List (Fin (n + 1))) : Prop where
  ne_nil : st ≠ []
  decreasing : st.Pairwise (· > ·)
  head_lt : st.head ne_nil < k
  last_eq : st.getLast ne_nil = 0
  concave : ∀ p (hp : p + 2 < st.length),
    (ai st[p + 1] - ai st[p + 2]) * (ui st[p] - ui st[p + 2]) <
      (ui st[p + 1] - ui st[p + 2]) * (ai st[p] - ai st[p + 2])
  dom : ∀ p (hp : p + 1 < st.length) (j : Fin (n + 1)),
    st[p + 1] ≤ j → j ≤ st[p] → ui j ≤ segLine ai ui st[p + 1] st[p] (ai j)
  tail_dom : ∀ j : Fin (n + 1), st.head ne_nil ≤ j → j.val ≤ m →
    ui j ≤ segLine ai ui (st.head ne_nil) k (ai j)

private lemma popSpec_preserves_PopInv {n : ℕ} (ai ui : Fin (n + 1) → ℝ)
    (ha : StrictMono ai) (m : ℕ) (k : Fin (n + 1)) (hk_val : k.val = m + 1)
    (st : List (Fin (n + 1))) (hinv : PopInv ai ui m k st) :
    PopInv ai ui m k (popSpec ai ui k st) := by
  induction st using popSpec.induct (ai := ai) (ui := ui) (k := k) with
  | case1 t₁ t₂ rest hcond ih =>
    simp only [popSpec, if_pos hcond]
    apply ih
    have hdec := hinv.decreasing
    have ht2_lt_t1 : t₂ < t₁ := (List.pairwise_cons.mp hdec).1 t₂ (List.mem_cons_self ..)
    have ht1_lt_k : t₁ < k := hinv.head_lt
    have ht2_lt_k : t₂ < k := ht2_lt_t1.trans ht1_lt_k
    have hda2k : 0 < ai k - ai t₂ := sub_pos.mpr (ha ht2_lt_k)
    have ht1_le : ui t₁ ≤ segLine ai ui t₂ k (ai t₁) := by
      unfold segLine
      have h2 : ui t₁ - ui t₂ ≤ ((ai t₁ - ai t₂) / (ai k - ai t₂)) * (ui k - ui t₂) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hda2k]
        exact hcond
      linarith
    refine ⟨List.cons_ne_nil t₂ rest, (List.pairwise_cons.mp hdec).2, ht2_lt_k, ?_, ?_, ?_, ?_⟩
    · simpa using hinv.last_eq
    · intro p hp; exact hinv.concave (p + 1) (by simpa using hp)
    · intro p hp j h1 h2; exact hinv.dom (p + 1) (by simpa using hp) j h1 h2
    · intro j hj1 hj2
      rcases le_total j t₁ with hjt1 | ht1j
      · exact (hinv.dom 0 (by simp) j hj1 hjt1).trans
          (segLine_le_of_endpoints ai ui ha ht2_lt_t1 ht2_lt_k hj1 hjt1
            (by change ui t₂ ≤ segLine ai ui t₂ k (ai t₂); rw [segLine_left]) ht1_le)
      · exact (hinv.tail_dom j ht1j hj2).trans
          (segLine_le_of_endpoints ai ui ha ht1_lt_k ht2_lt_k ht1j
            (show j ≤ k by show j.val ≤ k.val; omega)
            ht1_le (by change ui k ≤ segLine ai ui t₂ k (ai k); rw [segLine_right ai ui hda2k.ne']))
  | case2 t₁ t₂ rest hcond =>
    simp only [popSpec, if_neg hcond]; exact hinv
  | case3 st h =>
    cases st with
    | nil => exact (hinv.ne_nil rfl).elim
    | cons a l =>
      cases l with
      | nil => simp [popSpec]; exact hinv
      | cons b r => exact (h a b r rfl).elim

private lemma popSpec_step_StackInv {n : ℕ} (ai ui : Fin (n + 1) → ℝ)
    (ha : StrictMono ai) (m : ℕ) (hm : m + 1 ≤ n) (st : List (Fin (n + 1)))
    (hinv : StackInv ai ui m (Nat.le_of_succ_le hm) st) :
    StackInv ai ui (m + 1) hm (⟨m + 1, Nat.lt_succ_of_le hm⟩ ::
      popSpec ai ui ⟨m + 1, Nat.lt_succ_of_le hm⟩ st) := by
  set k : Fin (n + 1) := ⟨m + 1, Nat.lt_succ_of_le hm⟩
  have hpop0 : PopInv ai ui m k st := by
    refine ⟨hinv.ne_nil, hinv.decreasing, ?_, hinv.last_eq, hinv.concave, hinv.dom, ?_⟩
    · rw [hinv.head_eq]; exact Nat.lt_succ_self m
    · intro j hj1 hj2
      rw [hinv.head_eq] at hj1 ⊢
      have hjeq : j = ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ :=
        Fin.ext (le_antisymm hj2 hj1)
      rw [hjeq, segLine_left]
  have hpop : PopInv ai ui m k (popSpec ai ui k st) :=
    popSpec_preserves_PopInv ai ui ha m k rfl st hpop0
  set st' := popSpec ai ui k st
  have hst'_ne : st' ≠ [] := hpop.ne_nil
  have hk_gt_all : ∀ x ∈ st', k > x := by
    intro x hx
    cases hst'_eq : st' with
    | nil => exact (hst'_ne hst'_eq).elim
    | cons t₁ rest =>
      have ht1_lt_k : t₁ < k := by have := hpop.head_lt; simpa [hst'_eq] using this
      rw [hst'_eq] at hx
      rcases List.mem_cons.mp hx with rfl | hxrest
      · exact ht1_lt_k
      · have hdec := hpop.decreasing; rw [hst'_eq] at hdec
        exact lt_trans ((List.pairwise_cons.mp hdec).1 x hxrest) ht1_lt_k
  refine ⟨List.cons_ne_nil k st', List.pairwise_cons.mpr ⟨hk_gt_all, hpop.decreasing⟩,
    rfl, ?_, ?_, ?_⟩
  · simp [List.getLast_cons hst'_ne, hpop.last_eq]
  · intro p hp
    cases p with
    | zero =>
      obtain ⟨t₁, t₂, rest₂, hst'_eq⟩ : ∃ t₁ t₂ rest₂, st' = t₁ :: t₂ :: rest₂ := by
        rcases st' with _ | ⟨t₁, _ | ⟨t₂, rest₂⟩⟩
        · simp at hp
        · simp at hp
        · exact ⟨t₁, t₂, rest₂, rfl⟩
      have hconc := popSpec_stopped ai ui k st t₁ t₂ rest₂ hst'_eq
      have h0 : (k :: st')[0]'(by omega) = k := rfl
      have h1 : (k :: st')[0 + 1]'(by omega) = t₁ := by simp [hst'_eq]
      have h2 : (k :: st')[0 + 2]'(by omega) = t₂ := by simp [hst'_eq]
      rw [h0, h1, h2]
      exact hconc
    | succ p' => exact hpop.concave p' (by simp only [List.length_cons] at hp; omega)
  · intro p hp j h1 h2
    cases p with
    | zero =>
      have hhead : st'[0]'(List.length_pos_iff.mpr hst'_ne) = st'.head hst'_ne :=
        (List.head_eq_getElem hst'_ne).symm
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2 ⊢
      rw [hhead] at h1 ⊢
      rcases eq_or_lt_of_le h2 with rfl | hjk
      · have hda : ai k - ai (st'.head hst'_ne) ≠ 0 :=
          (sub_pos.mpr (ha hpop.head_lt)).ne'
        rw [segLine_right ai ui hda]
      · exact hpop.tail_dom j h1 (Nat.lt_succ_iff.mp hjk)
    | succ p' => exact hpop.dom p' (by simpa using hp) j h1 h2

private lemma stackInv_zero {n : ℕ} (ai ui : Fin (n + 1) → ℝ) :
    StackInv ai ui 0 (Nat.zero_le n) [0] := by
  refine ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _, rfl, rfl, ?_, ?_⟩
  · intro p hp; simp at hp
  · intro p hp; simp at hp

private noncomputable def buildStack {n : ℕ} (ai ui : Fin (n + 1) → ℝ)
    (st : List (Fin (n + 1))) : List (Fin (n + 1)) → List (Fin (n + 1))
  | [] => st
  | k :: ks => buildStack ai ui (k :: popSpec ai ui k st) ks

private lemma buildStack_append {n : ℕ} (ai ui : Fin (n + 1) → ℝ)
    (st : List (Fin (n + 1))) (L₁ L₂ : List (Fin (n + 1))) :
    buildStack ai ui st (L₁ ++ L₂) = buildStack ai ui (buildStack ai ui st L₁) L₂ := by
  induction L₁ generalizing st with
  | nil => rfl
  | cons k ks ih => exact ih _

private lemma buildStack_take_StackInv {n : ℕ} (ai ui : Fin (n + 1) → ℝ)
    (ha : StrictMono ai) (m : ℕ) (hm : m ≤ n) :
    StackInv ai ui m hm (buildStack ai ui [] ((List.finRange (n + 1)).take (m + 1))) := by
  induction m with
  | zero =>
    have htake : (List.finRange (n + 1)).take 1 = [0] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_singleton, Nat.lt_one_iff] at hi2
        subst hi2; simp [List.getElem_finRange]
    rw [htake]; simp only [buildStack, popSpec]; exact stackInv_zero ai ui
  | succ m ih =>
    have htake : (List.finRange (n + 1)).take (m + 2) =
        (List.finRange (n + 1)).take (m + 1) ++ [⟨m + 1, Nat.lt_succ_of_le hm⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp [List.getElem_finRange]
    rw [htake, buildStack_append]; simp only [buildStack]
    exact popSpec_step_StackInv ai ui ha m hm _ (ih (Nat.le_of_succ_le hm))

private lemma buildStack_length_le {n : ℕ} (ai ui : Fin (n + 1) → ℝ)
    (st L : List (Fin (n + 1))) :
    (buildStack ai ui st L).length ≤ st.length + L.length := by
  induction L generalizing st with
  | nil => simp [buildStack]
  | cons k ks ih =>
    simp only [buildStack, List.length_cons]
    have h1 := ih (k :: popSpec ai ui k st)
    have h2 := popSpec_length_le ai ui k st
    simp only [List.length_cons] at h1
    omega

private lemma segLine_gt_next {n : ℕ} (ai ui : Fin (n + 1) → ℝ) (ha : StrictMono ai)
    {t₂ t₁ t₀ : Fin (n + 1)} (h21 : t₂ < t₁) (h10 : t₁ < t₀)
    (hconc : (ai t₁ - ai t₂) * (ui t₀ - ui t₂) < (ui t₁ - ui t₂) * (ai t₀ - ai t₂)) :
    (ui t₀ - ui t₁) / (ai t₀ - ai t₁) < (ui t₁ - ui t₂) / (ai t₁ - ai t₂) := by
  have hda21 : 0 < ai t₁ - ai t₂ := sub_pos.mpr (ha h21)
  have hda10 : 0 < ai t₀ - ai t₁ := sub_pos.mpr (ha h10)
  rw [div_lt_div_iff₀ hda10 hda21]
  nlinarith

private lemma hull_tangent_ge_all {n : ℕ} (ai ui : Fin (n + 1) → ℝ) (ha : StrictMono ai)
    (st : List (Fin (n + 1))) (hinv : StackInv ai ui n (le_refl n) st) :
    let H := st.reverse
    ∀ (p : ℕ) (hp : p + 1 < H.length) (k : Fin (n + 1)),
      ui k ≤ segLine ai ui H[p] H[p + 1] (ai k) := by
  intro H
  have hH_len : H.length = st.length := List.length_reverse
  have hH_inc : H.Pairwise (· < ·) := by rw [List.pairwise_reverse]; exact hinv.decreasing
  have hH_mono : ∀ (i j : ℕ) (hi : i < H.length) (hj : j < H.length), i < j → H[i] < H[j] :=
    fun i j hi hj hij => List.pairwise_iff_getElem.mp hH_inc i j hi hj hij
  have hH_get : ∀ (i : ℕ) (hi : i < H.length),
      H[i] = st[st.length - 1 - i]'(by omega) := fun i hi => List.getElem_reverse hi
  have hH_slope_dec : ∀ (q : ℕ) (hq : q + 2 < H.length),
      (ui H[q + 2] - ui H[q + 1]) / (ai H[q + 2] - ai H[q + 1]) <
      (ui H[q + 1] - ui H[q]) / (ai H[q + 1] - ai H[q]) := by
    intro q hq
    have hlt1 : H[q] < H[q + 1] := hH_mono q (q + 1) (by omega) (by omega) (by omega)
    have hlt2 : H[q + 1] < H[q + 2] := hH_mono (q + 1) (q + 2) (by omega) (by omega) (by omega)
    set r := st.length - 1 - (q + 2)
    have hr : r + 2 < st.length := by omega
    have hconc := hinv.concave r hr
    have hr0 : st[r] = H[q + 2] := by rw [hH_get (q + 2) (by omega)]
    have hr1 : st[r + 1] = H[q + 1] := by rw [hH_get (q + 1) (by omega)]; congr 1; omega
    have hr2 : st[r + 2] = H[q] := by rw [hH_get q (by omega)]; congr 1; omega
    rw [hr0, hr1, hr2] at hconc
    exact segLine_gt_next ai ui ha hlt1 hlt2 hconc
  have hH_slope_anti : ∀ (q₁ q₂ : ℕ) (hq₁ : q₁ + 1 < H.length) (hq₂ : q₂ + 1 < H.length),
      q₁ ≤ q₂ →
      (ui H[q₂ + 1] - ui H[q₂]) / (ai H[q₂ + 1] - ai H[q₂]) ≤
      (ui H[q₁ + 1] - ui H[q₁]) / (ai H[q₁ + 1] - ai H[q₁]) := by
    intro q₁ q₂ hq₁ hq₂ hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => exact le_refl _
    | succ d ih =>
      exact (hH_slope_dec (q₁ + d) (by omega)).le.trans (ih (by omega) (by omega))
  have hH_vtx_le : ∀ (p : ℕ) (hp : p + 1 < H.length) (q : ℕ) (hq : q < H.length),
      ui H[q] ≤ segLine ai ui H[p] H[p + 1] (ai H[q]) := by
    intro p hp q hq
    set m := (ui H[p + 1] - ui H[p]) / (ai H[p + 1] - ai H[p])
    have hL : ∀ x, segLine ai ui H[p] H[p + 1] x = ui H[p] + m * (x - ai H[p]) := by
      intro x; unfold segLine; dsimp [m]; ring
    rw [hL]
    rcases le_total p q with hpq | hqp
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
      induction d with
      | zero => simp
      | succ d ih =>
        have ih' : ui H[p + d] ≤ ui H[p] + m * (ai H[p + d] - ai H[p]) :=
          ih (by omega) hL (by omega)
        have hstep_slope := hH_slope_anti p (p + d) hp (by omega) (Nat.le_add_right p d)
        have hda : 0 < ai H[p + d + 1] - ai H[p + d] :=
          sub_pos.mpr (ha (hH_mono (p + d) (p + d + 1) (by omega) (by omega) (by omega)))
        have hstep : ui H[p + d + 1] - ui H[p + d] ≤ m * (ai H[p + d + 1] - ai H[p + d]) :=
          (div_le_iff₀ hda).mp hstep_slope
        have hidx : p + (d + 1) = p + d + 1 := by omega
        simp only [hidx]
        linarith
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hqp
      induction d generalizing q with
      | zero =>
        have hqp_eq : q = p := by omega
        simp [hqp_eq]
      | succ d ih =>
        have ih' : ui H[q + 1] ≤ ui H[p] + m * (ai H[q + 1] - ai H[p]) :=
          ih (q + 1) (by omega) hL (by omega) (by omega)
        have hstep_slope := hH_slope_anti q p (by omega) hp (by omega)
        have hda : 0 < ai H[q + 1] - ai H[q] :=
          sub_pos.mpr (ha (hH_mono q (q + 1) (by omega) (by omega) (by omega)))
        have hstep : m * (ai H[q + 1] - ai H[q]) ≤ ui H[q + 1] - ui H[q] :=
          (le_div_iff₀ hda).mp hstep_slope
        linarith
  have hH_cover : ∀ k : Fin (n + 1), 1 < H.length →
      ∃ (q : ℕ) (hq : q + 1 < H.length), H[q] ≤ k ∧ k ≤ H[q + 1] := by
    intro k hlen
    have hH0 : H[0] = 0 := by
      rw [hH_get 0 (by omega)]
      simp only [Nat.sub_zero]
      have : st[st.length - 1]'(by omega) = st.getLast hinv.ne_nil :=
        (List.getLast_eq_getElem hinv.ne_nil).symm
      rw [this, hinv.last_eq]
    have hHlast : H[H.length - 1]'(by omega) = Fin.last n := by
      rw [hH_get (H.length - 1) (by omega)]
      have h0 : st.length - 1 - (H.length - 1) = 0 := by omega
      simp only [h0]
      have : st[0]'(by omega) = st.head hinv.ne_nil := (List.head_eq_getElem hinv.ne_nil).symm
      rw [this, hinv.head_eq]; rfl
    let S := Finset.univ.filter (fun q : Fin (H.length - 1) => H[q.val]'(by omega) ≤ k)
    have hSne : S.Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hH0]⟩⟩
    let qmax := S.max' hSne
    have h1 : H[qmax.val]'(by omega) ≤ k := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    refine ⟨qmax.val, by omega, h1, ?_⟩
    by_cases hlast : qmax.val + 1 = H.length - 1
    · simp only [hlast, hHlast]; exact Fin.le_last k
    · by_contra hgt; push Not at hgt
      let qnext : Fin (H.length - 1) := ⟨qmax.val + 1, by omega⟩
      have hle := Finset.le_max' S qnext (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩)
      have : qmax.val + 1 ≤ qmax.val := hle
      omega
  intro p hp k
  obtain ⟨q, hq, hq1, hq2⟩ := hH_cover k (by omega)
  have hdom_q : ui k ≤ segLine ai ui H[q] H[q + 1] (ai k) := by
    set r := st.length - 1 - (q + 1)
    have hr : r + 1 < st.length := by omega
    have hdom := hinv.dom r hr k
    have hr0 : st[r] = H[q + 1] := by rw [hH_get (q + 1) (by omega)]
    have hr1 : st[r + 1] = H[q] := by rw [hH_get q (by omega)]; congr 1; omega
    rw [hr0, hr1] at hdom
    exact hdom hq1 hq2
  exact hdom_q.trans (segLine_le_of_endpoints ai ui ha
    (hH_mono q (q + 1) (by omega) (by omega) (by omega))
    (hH_mono p (p + 1) (by omega) (by omega) (by omega))
    hq1 hq2 (hH_vtx_le p hp q (by omega)) (hH_vtx_le p hp (q + 1) (by omega)))

private lemma liftS_eq_segLine_of_hull {d n : ℕ} (a u : Fin d → Fin (n + 1) → ℝ)
    (ha : ∀ i, StrictMono (a i)) (i : Fin d)
    (st : List (Fin (n + 1))) (hinv : StackInv (a i) (u i) n (le_refl n) st)
    (p : ℕ) (hp : p + 1 < st.reverse.length) (j : Fin (n + 1))
    (h1 : st.reverse[p] ≤ j) (h2 : j ≤ st.reverse[p + 1]) :
    liftS a u i j = segLine (a i) (u i) st.reverse[p] st.reverse[p + 1] (a i j) := by
  set H := st.reverse
  have hH_inc : H.Pairwise (· < ·) := by rw [List.pairwise_reverse]; exact hinv.decreasing
  have hlt : H[p] < H[p + 1] := List.pairwise_iff_getElem.mp hH_inc p (p + 1)
    (by omega) (by omega) (by omega)
  have hda : 0 < a i H[p + 1] - a i H[p] := sub_pos.mpr (ha i hlt)
  have htall := hull_tangent_ge_all (a i) (u i) (ha i) st hinv p hp
  apply le_antisymm
  · unfold liftS
    apply csSup_le
    · refine ⟨u i j, fun k => if k = j then 1 else 0,
        fun k => by dsimp only; split_ifs <;> norm_num, by simp, by simp, by simp⟩
    · rintro y ⟨w, hw0, hw1, hwa, rfl⟩
      calc ∑ k, w k * u i k
          ≤ ∑ k, w k * segLine (a i) (u i) H[p] H[p + 1] (a i k) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (htall k) (hw0 k)
        _ = segLine (a i) (u i) H[p] H[p + 1] (∑ k, w k * a i k) :=
            segLine_affine (a i) (u i) H[p] H[p + 1] w hw1
        _ = segLine (a i) (u i) H[p] H[p + 1] (a i j) := by rw [hwa]
  · set t := (a i j - a i H[p]) / (a i H[p + 1] - a i H[p])
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ((ha i).monotone h1)) hda.le
    have ht1 : t ≤ 1 := (div_le_one hda).mpr (sub_le_sub_right ((ha i).monotone h2) _)
    let w : Fin (n + 1) → ℝ := fun k =>
      (if k = H[p] then 1 - t else 0) + (if k = H[p + 1] then t else 0)
    have hbdd : BddAbove {y : ℝ | ∃ w : Fin (n + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
        ∑ k, w k * a i k = a i j ∧ y = ∑ k, w k * u i k} := by
      refine ⟨segLine (a i) (u i) H[p] H[p + 1] (a i j), ?_⟩
      rintro y ⟨w', hw0', hw1', hwa', rfl⟩
      calc ∑ k, w' k * u i k
          ≤ ∑ k, w' k * segLine (a i) (u i) H[p] H[p + 1] (a i k) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (htall k) (hw0' k)
        _ = segLine (a i) (u i) H[p] H[p + 1] (a i j) := by
            rw [segLine_affine (a i) (u i) H[p] H[p + 1] w' hw1', hwa']
    unfold liftS
    refine le_csSup hbdd ⟨w, ?_, ?_, ?_, ?_⟩
    · intro k; dsimp [w]; split_ifs <;> linarith
    · simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    · simp only [w, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp [t]; field_simp [hda.ne']; ring
    · simp only [w, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      unfold segLine; dsimp [t]; ring

private lemma liftS_eq_u_of_hull_vtx {d n : ℕ} (hn : 1 ≤ n) (a u : Fin d → Fin (n + 1) → ℝ)
    (ha : ∀ i, StrictMono (a i)) (i : Fin d)
    (st : List (Fin (n + 1))) (hinv : StackInv (a i) (u i) n (le_refl n) st)
    (q : ℕ) (hq : q < st.reverse.length) :
    liftS a u i st.reverse[q] = u i st.reverse[q] := by
  set H := st.reverse
  have hHlen : H.length = st.length := List.length_reverse
  have hlen2 : 2 ≤ H.length := by
    have hH0 : H[0]'(by omega) = 0 := by
      rw [List.getElem_reverse]
      simp only [Nat.sub_zero]
      have : st[st.length - 1]'(by omega) = st.getLast hinv.ne_nil :=
        (List.getLast_eq_getElem hinv.ne_nil).symm
      rw [this, hinv.last_eq]
    have hHlast : H[H.length - 1]'(by omega) = Fin.last n := by
      rw [List.getElem_reverse]
      have h0 : st.length - 1 - (H.length - 1) = 0 := by omega
      simp only [h0]
      have : st[0]'(by omega) = st.head hinv.ne_nil := (List.head_eq_getElem hinv.ne_nil).symm
      rw [this, hinv.head_eq]; rfl
    by_contra hlt
    have hlen1 : H.length = 1 := by omega
    have : (0 : Fin (n + 1)) = Fin.last n := by
      calc (0 : Fin (n + 1)) = H[0]'(by omega) := hH0.symm
        _ = H[H.length - 1]'(by omega) := by congr 1; omega
        _ = Fin.last n := hHlast
    have hval : (0 : ℕ) = n := congrArg Fin.val this
    omega
  by_cases hq1 : q + 1 < H.length
  · have hlt : H[q] < H[q + 1] :=
      List.pairwise_iff_getElem.mp (by rw [List.pairwise_reverse]; exact hinv.decreasing)
        q (q + 1) (by omega) hq1 (by omega)
    rw [liftS_eq_segLine_of_hull a u ha i st hinv q hq1 H[q] (le_refl _) hlt.le]
    exact segLine_left (a i) (u i) H[q] H[q + 1]
  · have hqpos : 0 < q := by omega
    have hlt : H[q - 1]'(by omega) < H[q] :=
      List.pairwise_iff_getElem.mp (by rw [List.pairwise_reverse]; exact hinv.decreasing)
        (q - 1) q (by omega) hq (by omega)
    have hda : a i H[q] - a i (H[q - 1]'(by omega)) ≠ 0 := (sub_pos.mpr (ha i hlt)).ne'
    have hidx : (q - 1) + 1 = q := by omega
    have hseg := liftS_eq_segLine_of_hull a u ha i st hinv (q - 1) (by omega) H[q]
      (by exact hlt.le) (by simp only [hidx]; exact le_refl _)
    simp only [hidx] at hseg
    rw [hseg, segLine_right (a i) (u i) hda]

/-! ### Exact `StateM ℕ` execution of `liftProg` -/

private lemma sm_bind {α β : Type} (m : StateM ℕ α) (f : α → StateM ℕ β) (t : ℕ) :
    (m >>= f).run t = (f (m.run t).1).run (m.run t).2 := rfl

private lemma sm_pure {α : Type} (x : α) (t : ℕ) :
    (pure x : StateM ℕ α).run t = (x, t) := rfl

private lemma sm_forIn_nil {α β : Type} (b : β)
    (f : α → β → StateM ℕ (ForInStep β)) (t : ℕ) :
    (forIn ([] : List α) b f).run t = (b, t) := rfl

private lemma sm_forIn_cons {α β : Type} (x : α) (xs : List α) (b : β)
    (f : α → β → StateM ℕ (ForInStep β)) (t : ℕ) :
    (forIn (x :: xs) b f).run t =
      match (f x b).run t with
      | (ForInStep.done b', t') => (b', t')
      | (ForInStep.yield b', t') => (forIn xs b' f).run t' := by
  rw [List.forIn_cons, sm_bind]
  cases (f x b).run t with
  | mk step t' => cases step <;> rfl

private lemma sm_tick (k t : ℕ) : (LNTopology.Hermetization.tick k).run t = ((), t + k) := rfl
private lemma sm_rsub (x y : ℝ) (t : ℕ) : (rsub x y).run t = (x - y, t + 1) := rfl
private lemma sm_radd (x y : ℝ) (t : ℕ) : (radd x y).run t = (x + y, t + 1) := rfl
private lemma sm_rmul (x y : ℝ) (t : ℕ) : (LNTopology.Hermetization.rmul x y).run t = (x * y, t + 1) := rfl
private lemma sm_rdiv (x y : ℝ) (t : ℕ) : (LNTopology.Hermetization.rdiv x y).run t = (x / y, t + 1) := rfl
private lemma sm_rle (x y : ℝ) (t : ℕ) :
    (LNTopology.Hermetization.rle x y).run t = (decide (x ≤ y), t + 1) := rfl

private lemma liftProg_row_spec {d n : ℕ} (hn : 1 ≤ n)
    (a u : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i))
    (i : Fin d) (s0 : Fin d → Fin (n + 1) → ℝ) (t0 : ℕ) :
    let prog : StateM ℕ (Fin d → Fin (n + 1) → ℝ) := do
      let mut s := s0
      LNTopology.Hermetization.tick 1
      let mut st : List (Fin (n + 1)) := []
      for k in List.finRange (n + 1) do
        LNTopology.Hermetization.tick 1
        for _ in List.range k.val do
          LNTopology.Hermetization.tick 1
          match st with
          | t₁ :: t₂ :: rest =>
            let dx₁ ← rsub (a i t₁) (a i t₂)
            let dyk ← rsub (u i k) (u i t₂)
            let dy₁ ← rsub (u i t₁) (u i t₂)
            let dxk ← rsub (a i k) (a i t₂)
            let p₁ ← LNTopology.Hermetization.rmul dx₁ dyk
            let p₂ ← LNTopology.Hermetization.rmul dy₁ dxk
            let notAbove ← LNTopology.Hermetization.rle p₂ p₁
            if notAbove then st := t₂ :: rest else break
          | _ => break
        st := k :: st
      let mut hull : List (Fin (n + 1)) := []
      for _ in List.range (n + 1) do
        LNTopology.Hermetization.tick 1
        match st with
        | t :: rest =>
          hull := t :: hull
          st := rest
        | [] => break
      let mut lft : Fin (n + 1) := 0
      for j in List.finRange (n + 1) do
        LNTopology.Hermetization.tick 1
        match hull with
        | h :: tl =>
          if h = j then
            s := Function.update s i (Function.update (s i) j (u i j))
            lft := j
            hull := tl
          else
            let num ← rsub (a i j) (a i lft)
            let den ← rsub (a i h) (a i lft)
            let t ← LNTopology.Hermetization.rdiv num den
            let dy ← rsub (u i h) (u i lft)
            let inc ← LNTopology.Hermetization.rmul t dy
            let v ← radd (u i lft) inc
            s := Function.update s i (Function.update (s i) j v)
        | [] => pure ()
      return s
    let res := prog.run t0
    res.1 = Function.update s0 i (liftS a u i) ∧
    res.2 ≤ t0 + 1 + 25 * (n + 1) := by
  have hpop_loop : ∀ (k : Fin (n + 1)) (L : List ℕ) (st : List (Fin (n + 1))) (t : ℕ),
      let res := ((do
        let mut st := st
        for _ in L do
          LNTopology.Hermetization.tick 1
          match st with
          | t₁ :: t₂ :: rest =>
            let dx₁ ← rsub (a i t₁) (a i t₂)
            let dyk ← rsub (u i k) (u i t₂)
            let dy₁ ← rsub (u i t₁) (u i t₂)
            let dxk ← rsub (a i k) (a i t₂)
            let p₁ ← LNTopology.Hermetization.rmul dx₁ dyk
            let p₂ ← LNTopology.Hermetization.rmul dy₁ dxk
            let notAbove ← LNTopology.Hermetization.rle p₂ p₁
            if notAbove then st := t₂ :: rest else break
          | _ => break
        return st : StateM ℕ (List (Fin (n + 1))))).run t
      (st.length ≤ L.length → res.1 = popSpec (a i) (u i) k st) ∧
      res.2 + 8 * res.1.length ≤ t + 8 * st.length + 8 := by
    intro k L
    induction L with
    | nil =>
      intro st t
      dsimp only
      simp only [sm_bind, sm_pure, sm_forIn_nil]
      refine ⟨fun hlen => ?_, by omega⟩
      have hnil : st = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hnil; rfl
    | cons x L' ih =>
      intro st t
      cases st with
      | nil =>
        dsimp only
        simp only [sm_bind, sm_pure, sm_forIn_cons, sm_tick, popSpec]
        exact ⟨fun _ => trivial, by omega⟩
      | cons t₁ rest =>
        cases rest with
        | nil =>
          dsimp only
          simp only [sm_bind, sm_pure, sm_forIn_cons, sm_tick, popSpec]
          exact ⟨fun _ => trivial, by omega⟩
        | cons t₂ rest₂ =>
          dsimp only
          simp only [sm_bind, sm_pure, sm_forIn_cons, sm_tick, sm_rsub, sm_rmul, sm_rle,
            decide_eq_true_eq]
          by_cases hcond :
              (u i t₁ - u i t₂) * (a i k - a i t₂) ≤ (a i t₁ - a i t₂) * (u i k - u i t₂)
          · simp only [hcond, ↓reduceIte, sm_pure]
            have ht8 : t + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = t + 8 := by omega
            rw [ht8]
            have ih' := ih (t₂ :: rest₂) (t + 8)
            simp only [sm_bind, sm_pure] at ih'
            refine ⟨fun hlen => ?_, ?_⟩
            · simp only [popSpec, if_pos hcond]
              exact ih'.1 (by simp only [List.length_cons] at hlen ⊢; omega)
            · have h2 := ih'.2
              simp only [List.length_cons] at h2 ⊢; omega
          · simp only [hcond, ↓reduceIte, sm_pure, popSpec]
            exact ⟨fun _ => trivial, by omega⟩
  have hstep1 : ∀ (L : List (Fin (n + 1))) (st : List (Fin (n + 1))) (t : ℕ),
      (∀ (idx : ℕ) (hidx : idx < L.length), st.length + idx ≤ (L[idx]'hidx).val) →
      let res := ((do
        let mut st := st
        for k in L do
          LNTopology.Hermetization.tick 1
          for _ in List.range k.val do
            LNTopology.Hermetization.tick 1
            match st with
            | t₁ :: t₂ :: rest =>
              let dx₁ ← rsub (a i t₁) (a i t₂)
              let dyk ← rsub (u i k) (u i t₂)
              let dy₁ ← rsub (u i t₁) (u i t₂)
              let dxk ← rsub (a i k) (a i t₂)
              let p₁ ← LNTopology.Hermetization.rmul dx₁ dyk
              let p₂ ← LNTopology.Hermetization.rmul dy₁ dxk
              let notAbove ← LNTopology.Hermetization.rle p₂ p₁
              if notAbove then st := t₂ :: rest else break
            | _ => break
          st := k :: st
        return st : StateM ℕ (List (Fin (n + 1))))).run t
      res.1 = buildStack (a i) (u i) st L ∧
      res.2 + 8 * res.1.length ≤ t + 8 * st.length + 17 * L.length := by
    intro L
    induction L with
    | nil =>
      intro st t _
      dsimp only
      simp only [sm_bind, sm_pure, sm_forIn_nil, buildStack, List.length_nil]
      exact ⟨trivial, by omega⟩
    | cons k ks ih =>
      intro st t hL
      have hpop := hpop_loop k (List.range k.val) st (t + 1)
      simp only [sm_bind, sm_pure] at hpop
      dsimp only
      simp only [sm_bind, sm_pure, sm_forIn_cons, sm_tick]
      set r1 := ((do
        let mut st := st
        for _ in List.range k.val do
          LNTopology.Hermetization.tick 1
          match st with
          | t₁ :: t₂ :: rest =>
            let dx₁ ← rsub (a i t₁) (a i t₂)
            let dyk ← rsub (u i k) (u i t₂)
            let dy₁ ← rsub (u i t₁) (u i t₂)
            let dxk ← rsub (a i k) (a i t₂)
            let p₁ ← LNTopology.Hermetization.rmul dx₁ dyk
            let p₂ ← LNTopology.Hermetization.rmul dy₁ dxk
            let notAbove ← LNTopology.Hermetization.rle p₂ p₁
            if notAbove then st := t₂ :: rest else break
          | _ => break
        return st : StateM ℕ (List (Fin (n + 1))))).run (t + 1)
      have hst_le : st.length ≤ (List.range k.val).length := by
        rw [List.length_range]
        have h0 := hL 0 (by simp)
        simpa only [Nat.add_zero, List.getElem_cons_zero] using h0
      have hr1_val : r1.1 = popSpec (a i) (u i) k st := hpop.1 hst_le
      have hr1_len : r1.1.length ≤ st.length := hr1_val ▸ popSpec_length_le (a i) (u i) k st
      have ih' := ih (k :: r1.1) r1.2 (fun idx hidx => by
        have h := hL (idx + 1) (by simpa using hidx)
        simp only [List.length_cons, List.getElem_cons_succ] at h ⊢; omega)
      simp only [sm_bind, sm_pure] at ih'
      refine ⟨?_, ?_⟩
      · exact ih'.1.trans (by rw [hr1_val]; rfl)
      · have h1 := ih'.2
        have h2 : r1.2 + 8 * r1.1.length ≤ t + 1 + 8 * st.length + 8 := hpop.2
        simp only [List.length_cons] at h1 ⊢
        exact Nat.le_trans h1 (by omega)
  have hstep2 : ∀ (L : List ℕ) (st hull : List (Fin (n + 1))) (t : ℕ),
      let res := ((do
        let mut st := st
        let mut hull := hull
        for _ in L do
          LNTopology.Hermetization.tick 1
          match st with
          | t :: rest =>
            hull := t :: hull
            st := rest
          | [] => break
        return hull : StateM ℕ (List (Fin (n + 1))))).run t
      (st.length ≤ L.length → res.1 = st.reverse ++ hull) ∧
      res.2 ≤ t + L.length := by
    intro L
    induction L with
    | nil =>
      intro st hull t
      dsimp only
      simp only [sm_bind, sm_pure, sm_forIn_nil, List.length_nil]
      refine ⟨fun hlen => ?_, by omega⟩
      have hnil : st = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hnil; simp
    | cons x L' ih =>
      intro st hull t
      cases st with
      | nil =>
        dsimp only
        simp only [sm_bind, sm_pure, sm_forIn_cons, sm_tick, List.reverse_nil, List.nil_append,
          List.length_cons]
        exact ⟨fun _ => trivial, by omega⟩
      | cons a' rest =>
        dsimp only
        simp only [sm_bind, sm_pure, sm_forIn_cons, sm_tick]
        have ih' := ih rest (a' :: hull) (t + 1)
        simp only [sm_bind, sm_pure] at ih'
        refine ⟨fun hlen => ?_, ?_⟩
        · have h1 := ih'.1 (by simp only [List.length_cons] at hlen; omega)
          simpa [List.reverse_cons, List.append_assoc] using h1
        · have h2 := ih'.2; simp only [List.length_cons]; omega
  set stFin := buildStack (a i) (u i) [] (List.finRange (n + 1))
  have hstFin_inv : StackInv (a i) (u i) n (le_refl n) stFin := by
    have htake : (List.finRange (n + 1)).take (n + 1) = List.finRange (n + 1) := by
      simp [List.take_of_length_le]
    simpa [stFin, htake] using buildStack_take_StackInv (a i) (u i) (ha i) n (le_refl n)
  set H := stFin.reverse
  have hHlen : H.length = stFin.length := List.length_reverse
  have hH_inc : H.Pairwise (· < ·) := by rw [List.pairwise_reverse]; exact hstFin_inv.decreasing
  have hH_mono : ∀ (p q : ℕ) (hp : p < H.length) (hq : q < H.length), p < q → H[p] < H[q] :=
    fun p q hp hq hpq => List.pairwise_iff_getElem.mp hH_inc p q hp hq hpq
  have hH_len_pos : 0 < H.length := by
    rw [List.length_reverse]; exact List.length_pos_iff.mpr hstFin_inv.ne_nil
  have hH0 : H[0]'hH_len_pos = 0 := by
    rw [List.getElem_reverse]
    simp only [Nat.sub_zero]
    have : stFin[stFin.length - 1]'(by omega) = stFin.getLast hstFin_inv.ne_nil :=
      (List.getLast_eq_getElem hstFin_inv.ne_nil).symm
    rw [this, hstFin_inv.last_eq]
  have hHlast : H[H.length - 1]'(by omega) = Fin.last n := by
    rw [List.getElem_reverse]
    have h0 : stFin.length - 1 - (H.length - 1) = 0 := by omega
    simp only [h0]
    have : stFin[0]'(by omega) = stFin.head hstFin_inv.ne_nil :=
      (List.head_eq_getElem hstFin_inv.ne_nil).symm
    rw [this, hstFin_inv.head_eq]; rfl
  have hstep3 : ∀ (rem : ℕ) (hrem : rem ≤ n + 1)
      (s : Fin d → Fin (n + 1) → ℝ) (q : ℕ) (lft : Fin (n + 1)) (t : ℕ),
      (∀ (hrem_pos : 0 < rem), ∃ (hq : q < H.length),
        (⟨n + 1 - rem, by omega⟩ : Fin (n + 1)) ≤ H[q]'hq ∧
        ((⟨n + 1 - rem, by omega⟩ : Fin (n + 1)) < H[q]'hq →
          ∃ hqpos : 0 < q, lft = H[q - 1]'(by omega) ∧
            H[q - 1]'(by omega) < (⟨n + 1 - rem, by omega⟩ : Fin (n + 1)))) →
      let res := ((do
        let mut s := s
        let mut hull := H.drop q
        let mut lft := lft
        for j in (List.finRange (n + 1)).drop (n + 1 - rem) do
          LNTopology.Hermetization.tick 1
          match hull with
          | h :: tl =>
            if h = j then
              s := Function.update s i (Function.update (s i) j (u i j))
              lft := j
              hull := tl
            else
              let num ← rsub (a i j) (a i lft)
              let den ← rsub (a i h) (a i lft)
              let t ← LNTopology.Hermetization.rdiv num den
              let dy ← rsub (u i h) (u i lft)
              let inc ← LNTopology.Hermetization.rmul t dy
              let v ← radd (u i lft) inc
              s := Function.update s i (Function.update (s i) j v)
          | [] => pure ()
        return s : StateM ℕ (Fin d → Fin (n + 1) → ℝ))).run t
      (∀ i', i' ≠ i → res.1 i' = s i') ∧
      (∀ j : Fin (n + 1), j.val < n + 1 - rem → res.1 i j = s i j) ∧
      (∀ j : Fin (n + 1), n + 1 - rem ≤ j.val → res.1 i j = liftS a u i j) ∧
      res.2 ≤ t + 7 * rem := by
    intro rem
    induction rem with
    | zero =>
      intro hrem s q lft t _
      have hdrop : (List.finRange (n + 1)).drop (n + 1 - 0) = [] := by
        simp [List.drop_eq_nil_iff]
      dsimp only
      rw [hdrop]
      simp only [sm_bind, sm_pure, sm_forIn_nil, Nat.sub_zero, Nat.mul_zero, Nat.add_zero]
      exact ⟨fun _ _ => trivial, fun _ _ => trivial, fun j hj => by omega, le_refl _⟩
    | succ rem ih =>
      intro hrem s q lft t hinv_q
      obtain ⟨hq_lt, hj_le_Hq, hstrict⟩ := hinv_q (Nat.succ_pos rem)
      set j0 : Fin (n + 1) := ⟨n + 1 - (rem + 1), by omega⟩
      have hdrop_cons : (List.finRange (n + 1)).drop (n + 1 - (rem + 1)) =
          j0 :: (List.finRange (n + 1)).drop (n + 1 - rem) := by
        have hlen : n + 1 - (rem + 1) < (List.finRange (n + 1)).length := by simp
        rw [List.drop_eq_getElem_cons hlen]
        congr 1
        · simp [j0, List.getElem_finRange]
        · congr 1; omega
      have hHdrop : H.drop q = H[q]'hq_lt :: H.drop (q + 1) :=
        List.drop_eq_getElem_cons hq_lt
      dsimp only
      rw [hdrop_cons, hHdrop]
      simp only [sm_bind, sm_pure, sm_forIn_cons, sm_tick]
      by_cases heq : H[q]'hq_lt = j0
      · simp only [heq, ↓reduceIte, sm_pure]
        set s1 := Function.update s i (Function.update (s i) j0 (u i j0))
        have hnext : ∀ (hrem_pos : 0 < rem), ∃ (hq1_lt : q + 1 < H.length),
            (⟨n + 1 - rem, by omega⟩ : Fin (n + 1)) ≤ H[q + 1]'hq1_lt ∧
            ((⟨n + 1 - rem, by omega⟩ : Fin (n + 1)) < H[q + 1]'hq1_lt →
              ∃ hqpos : 0 < q + 1, j0 = H[q + 1 - 1]'(by omega) ∧
                H[q + 1 - 1]'(by omega) < (⟨n + 1 - rem, by omega⟩ : Fin (n + 1))) := by
          intro hrem_pos
          have hj0_lt_last : j0 < Fin.last n := by show j0.val < n; dsimp [j0]; omega
          have hq1_lt : q + 1 < H.length := by
            by_contra hge
            have hqlast : q = H.length - 1 := by omega
            have : H[q]'hq_lt = Fin.last n := by simp [hqlast, hHlast]
            rw [heq] at this; exact hj0_lt_last.ne this
          have hHq_lt : H[q]'hq_lt < H[q + 1]'hq1_lt := hH_mono q (q + 1) hq_lt hq1_lt (by omega)
          rw [heq] at hHq_lt
          refine ⟨hq1_lt, ?_, fun _ => ⟨Nat.succ_pos q, heq.symm, ?_⟩⟩
          · show n + 1 - rem ≤ (H[q + 1]'hq1_lt).val
            have : j0.val < (H[q + 1]'hq1_lt).val := hHq_lt
            dsimp [j0] at this; omega
          · simp only [Nat.add_sub_cancel, heq]
            show j0.val < n + 1 - rem; dsimp [j0]; omega
        have ih' := ih (Nat.le_of_succ_le hrem) s1 (q + 1) j0 (t + 1) hnext
        simp only [sm_bind, sm_pure] at ih'
        refine ⟨fun i' hi' => ?_, fun j hj => ?_, fun j hj => ?_, by omega⟩
        · rw [ih'.1 i' hi']; simp [s1, hi']
        · rw [ih'.2.1 j (by omega)]
          have hjne : j ≠ j0 := fun h => by subst h; dsimp [j0] at hj; omega
          simp [s1, hjne]
        · by_cases hjeq : j = j0
          · subst hjeq
            rw [ih'.2.1 j0 (by dsimp [j0]; omega)]
            simp only [s1, Function.update_self]
            rw [← heq]
            exact (liftS_eq_u_of_hull_vtx hn a u ha i stFin hstFin_inv q hq_lt).symm
          · exact ih'.2.2.1 j (by
              have : j.val ≠ j0.val := fun h => hjeq (Fin.ext h)
              dsimp [j0] at this; omega)
      · simp only [heq, ↓reduceIte, sm_bind, sm_pure, sm_rsub, sm_rdiv, sm_rmul, sm_radd]
        have ht7 : t + 1 + 1 + 1 + 1 + 1 + 1 + 1 = t + 7 := by omega
        rw [ht7]
        have hj_lt : j0 < H[q]'hq_lt := lt_of_le_of_ne hj_le_Hq (Ne.symm heq)
        obtain ⟨hqpos, hlft_eq, hlft_lt⟩ := hstrict hj_lt
        set v := u i lft + (a i j0 - a i lft) / (a i (H[q]'hq_lt) - a i lft) *
            (u i (H[q]'hq_lt) - u i lft)
        set s1 := Function.update s i (Function.update (s i) j0 v)
        have hv_eq : v = liftS a u i j0 := by
          have hidx : (q - 1) + 1 = q := by omega
          have hseg := liftS_eq_segLine_of_hull a u ha i stFin hstFin_inv (q - 1)
            (by rw [List.length_reverse]; omega) j0
            hlft_lt.le (by simp only [hidx]; exact hj_lt.le)
          simp only [hidx] at hseg
          rw [hseg]; dsimp [v, segLine]; rw [hlft_eq]
        have hnext : ∀ (hrem_pos : 0 < rem), ∃ (hq' : q < H.length),
            (⟨n + 1 - rem, by omega⟩ : Fin (n + 1)) ≤ H[q]'hq' ∧
            ((⟨n + 1 - rem, by omega⟩ : Fin (n + 1)) < H[q]'hq' →
              ∃ hqpos' : 0 < q, lft = H[q - 1]'(by omega) ∧
                H[q - 1]'(by omega) < (⟨n + 1 - rem, by omega⟩ : Fin (n + 1))) := by
          intro hrem_pos
          refine ⟨hq_lt, ?_, fun _ => ⟨hqpos, hlft_eq, ?_⟩⟩
          · show n + 1 - rem ≤ (H[q]'hq_lt).val
            have : j0.val < (H[q]'hq_lt).val := hj_lt
            dsimp [j0] at this; omega
          · exact lt_trans hlft_lt (by show j0.val < n + 1 - rem; dsimp [j0]; omega)
        have ih' := ih (Nat.le_of_succ_le hrem) s1 q lft (t + 7) hnext
        simp only [sm_bind, sm_pure, hHdrop] at ih'
        refine ⟨fun i' hi' => ?_, fun j hj => ?_, fun j hj => ?_, by omega⟩
        · rw [ih'.1 i' hi']; simp [s1, hi']
        · rw [ih'.2.1 j (by omega)]
          have hjne : j ≠ j0 := fun h => by subst h; dsimp [j0] at hj; omega
          simp [s1, hjne]
        · by_cases hjeq : j = j0
          · subst hjeq
            rw [ih'.2.1 j0 (by dsimp [j0]; omega)]
            simp only [s1, Function.update_self]
            exact hv_eq
          · exact ih'.2.2.1 j (by
              have : j.val ≠ j0.val := fun h => hjeq (Fin.ext h)
              dsimp [j0] at this; omega)
  dsimp only
  simp only [sm_bind, sm_pure, sm_tick]
  have hs1 := hstep1 (List.finRange (n + 1)) [] (t0 + 1) (fun idx hidx => by
    simp [List.getElem_finRange])
  simp only [sm_bind, sm_pure, List.length_nil, Nat.mul_zero, Nat.add_zero,
    List.length_finRange] at hs1
  set r1 := ((do
    let mut st : List (Fin (n + 1)) := []
    for k in List.finRange (n + 1) do
      LNTopology.Hermetization.tick 1
      for _ in List.range k.val do
        LNTopology.Hermetization.tick 1
        match st with
        | t₁ :: t₂ :: rest =>
          let dx₁ ← rsub (a i t₁) (a i t₂)
          let dyk ← rsub (u i k) (u i t₂)
          let dy₁ ← rsub (u i t₁) (u i t₂)
          let dxk ← rsub (a i k) (a i t₂)
          let p₁ ← LNTopology.Hermetization.rmul dx₁ dyk
          let p₂ ← LNTopology.Hermetization.rmul dy₁ dxk
          let notAbove ← LNTopology.Hermetization.rle p₂ p₁
          if notAbove then st := t₂ :: rest else break
        | _ => break
      st := k :: st
    return st : StateM ℕ (List (Fin (n + 1))))).run (t0 + 1)
  have hr1_eq : r1.1 = stFin := hs1.1
  have hr1_len : r1.1.length ≤ n + 1 := by
    rw [hr1_eq]
    simpa using buildStack_length_le (a i) (u i) [] (List.finRange (n + 1))
  have hs2 := hstep2 (List.range (n + 1)) r1.1 [] r1.2
  simp only [sm_bind, sm_pure, List.length_range, List.append_nil] at hs2
  set r2 := ((do
    let mut st := r1.1
    let mut hull : List (Fin (n + 1)) := []
    for _ in List.range (n + 1) do
      LNTopology.Hermetization.tick 1
      match st with
      | t :: rest =>
        hull := t :: hull
        st := rest
      | [] => break
    return (st, hull) : StateM ℕ (List (Fin (n + 1)) × List (Fin (n + 1))))).run r1.2
  have hr2_eq : r2.1.2 = H := (hs2.1 hr1_len).trans (by rw [hr1_eq])
  have hs3 := hstep3 (n + 1) (le_refl _) s0 0 0 r2.2 (fun _ =>
    ⟨hH_len_pos, by simp [hH0], fun hlt => by simp [hH0] at hlt⟩)
  simp only [sm_bind, sm_pure, Nat.sub_self, List.drop_zero] at hs3
  let step3At : List (Fin (n + 1)) → (Fin d → Fin (n + 1) → ℝ) × ℕ := fun hull0 =>
    ((do
      let mut s := s0
      let mut hull := hull0
      let mut lft : Fin (n + 1) := 0
      for j in List.finRange (n + 1) do
        LNTopology.Hermetization.tick 1
        match hull with
        | h :: tl =>
          if h = j then
            s := Function.update s i (Function.update (s i) j (u i j))
            lft := j
            hull := tl
          else
            let num ← rsub (a i j) (a i lft)
            let den ← rsub (a i h) (a i lft)
            let t ← LNTopology.Hermetization.rdiv num den
            let dy ← rsub (u i h) (u i lft)
            let inc ← LNTopology.Hermetization.rmul t dy
            let v ← radd (u i lft) inc
            s := Function.update s i (Function.update (s i) j v)
        | [] => pure ()
      return s : StateM ℕ (Fin d → Fin (n + 1) → ℝ))).run r2.2
  change (step3At r2.1.2).1 = Function.update s0 i (liftS a u i) ∧
    (step3At r2.1.2).2 ≤ t0 + 1 + 25 * (n + 1)
  rw [hr2_eq]
  refine ⟨?_, ?_⟩
  · funext i'
    by_cases hi' : i' = i
    · subst hi'
      simp only [Function.update_self]
      funext j
      exact hs3.2.2.1 j (Nat.zero_le _)
    · rw [Function.update_of_ne hi']
      exact hs3.1 i' hi'
  · have h1 : r1.2 + 8 * r1.1.length ≤ t0 + 1 + 17 * (n + 1) := hs1.2
    have h2 : r2.2 ≤ r1.2 + (n + 1) := hs2.2
    have h3 := hs3.2.2.2
    exact Nat.le_trans h3 (by omega)

private lemma liftProg_spec {d n : ℕ} (hn : 1 ≤ n)
    (a u : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i)) :
    ((liftProg a u).run 0).2 ≤ 51 * d * n ∧ ((liftProg a u).run 0).1 = liftS a u := by
  have houter : ∀ (L : List (Fin d)) (s0 : Fin d → Fin (n + 1) → ℝ) (t0 : ℕ),
      L.Nodup →
      let res := ((do
        let mut s := s0
        for i in L do
          LNTopology.Hermetization.tick 1
          let mut st : List (Fin (n + 1)) := []
          for k in List.finRange (n + 1) do
            LNTopology.Hermetization.tick 1
            for _ in List.range k.val do
              LNTopology.Hermetization.tick 1
              match st with
              | t₁ :: t₂ :: rest =>
                let dx₁ ← rsub (a i t₁) (a i t₂)
                let dyk ← rsub (u i k) (u i t₂)
                let dy₁ ← rsub (u i t₁) (u i t₂)
                let dxk ← rsub (a i k) (a i t₂)
                let p₁ ← LNTopology.Hermetization.rmul dx₁ dyk
                let p₂ ← LNTopology.Hermetization.rmul dy₁ dxk
                let notAbove ← LNTopology.Hermetization.rle p₂ p₁
                if notAbove then st := t₂ :: rest else break
              | _ => break
            st := k :: st
          let mut hull : List (Fin (n + 1)) := []
          for _ in List.range (n + 1) do
            LNTopology.Hermetization.tick 1
            match st with
            | t :: rest =>
              hull := t :: hull
              st := rest
            | [] => break
          let mut lft : Fin (n + 1) := 0
          for j in List.finRange (n + 1) do
            LNTopology.Hermetization.tick 1
            match hull with
            | h :: tl =>
              if h = j then
                s := Function.update s i (Function.update (s i) j (u i j))
                lft := j
                hull := tl
              else
                let num ← rsub (a i j) (a i lft)
                let den ← rsub (a i h) (a i lft)
                let t ← LNTopology.Hermetization.rdiv num den
                let dy ← rsub (u i h) (u i lft)
                let inc ← LNTopology.Hermetization.rmul t dy
                let v ← radd (u i lft) inc
                s := Function.update s i (Function.update (s i) j v)
            | [] => pure ()
        return s : StateM ℕ (Fin d → Fin (n + 1) → ℝ))).run t0
      (∀ i ∈ L, res.1 i = liftS a u i) ∧
      (∀ i ∉ L, res.1 i = s0 i) ∧
      res.2 ≤ t0 + (1 + 25 * (n + 1)) * L.length := by
    intro L
    induction L with
    | nil =>
      intro s0 t0 _
      dsimp only
      rw [sm_bind, sm_forIn_nil, sm_pure]
      exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ _ => rfl, by simp⟩
    | cons i is ih =>
      intro s0 t0 hnd
      obtain ⟨hi_not_mem, his_nd⟩ := List.nodup_cons.mp hnd
      have hrow := liftProg_row_spec hn a u ha i s0 t0
      dsimp only
      rw [sm_bind, sm_forIn_cons]
      have hbody_eq : (do
          let mut s := s0
          LNTopology.Hermetization.tick 1
          let mut st : List (Fin (n + 1)) := []
          for k in List.finRange (n + 1) do
            LNTopology.Hermetization.tick 1
            for _ in List.range k.val do
              LNTopology.Hermetization.tick 1
              match st with
              | t₁ :: t₂ :: rest =>
                let dx₁ ← rsub (a i t₁) (a i t₂)
                let dyk ← rsub (u i k) (u i t₂)
                let dy₁ ← rsub (u i t₁) (u i t₂)
                let dxk ← rsub (a i k) (a i t₂)
                let p₁ ← LNTopology.Hermetization.rmul dx₁ dyk
                let p₂ ← LNTopology.Hermetization.rmul dy₁ dxk
                let notAbove ← LNTopology.Hermetization.rle p₂ p₁
                if notAbove then st := t₂ :: rest else break
              | _ => break
            st := k :: st
          let mut hull : List (Fin (n + 1)) := []
          for _ in List.range (n + 1) do
            LNTopology.Hermetization.tick 1
            match st with
            | t :: rest =>
              hull := t :: hull
              st := rest
            | [] => break
          let mut lft : Fin (n + 1) := 0
          for j in List.finRange (n + 1) do
            LNTopology.Hermetization.tick 1
            match hull with
            | h :: tl =>
              if h = j then
                s := Function.update s i (Function.update (s i) j (u i j))
                lft := j
                hull := tl
              else
                let num ← rsub (a i j) (a i lft)
                let den ← rsub (a i h) (a i lft)
                let t ← LNTopology.Hermetization.rdiv num den
                let dy ← rsub (u i h) (u i lft)
                let inc ← LNTopology.Hermetization.rmul t dy
                let v ← radd (u i lft) inc
                s := Function.update s i (Function.update (s i) j v)
            | [] => pure ()
          pure (ForInStep.yield s) : StateM ℕ (ForInStep (Fin d → Fin (n + 1) → ℝ))).run t0 =
          (ForInStep.yield (Function.update s0 i (liftS a u i)),
            ((do
              let mut s := s0
              LNTopology.Hermetization.tick 1
              let mut st : List (Fin (n + 1)) := []
              for k in List.finRange (n + 1) do
                LNTopology.Hermetization.tick 1
                for _ in List.range k.val do
                  LNTopology.Hermetization.tick 1
                  match st with
                  | t₁ :: t₂ :: rest =>
                    let dx₁ ← rsub (a i t₁) (a i t₂)
                    let dyk ← rsub (u i k) (u i t₂)
                    let dy₁ ← rsub (u i t₁) (u i t₂)
                    let dxk ← rsub (a i k) (a i t₂)
                    let p₁ ← LNTopology.Hermetization.rmul dx₁ dyk
                    let p₂ ← LNTopology.Hermetization.rmul dy₁ dxk
                    let notAbove ← LNTopology.Hermetization.rle p₂ p₁
                    if notAbove then st := t₂ :: rest else break
                  | _ => break
                st := k :: st
              let mut hull : List (Fin (n + 1)) := []
              for _ in List.range (n + 1) do
                LNTopology.Hermetization.tick 1
                match st with
                | t :: rest =>
                  hull := t :: hull
                  st := rest
                | [] => break
              let mut lft : Fin (n + 1) := 0
              for j in List.finRange (n + 1) do
                LNTopology.Hermetization.tick 1
                match hull with
                | h :: tl =>
                  if h = j then
                    s := Function.update s i (Function.update (s i) j (u i j))
                    lft := j
                    hull := tl
                  else
                    let num ← rsub (a i j) (a i lft)
                    let den ← rsub (a i h) (a i lft)
                    let t ← LNTopology.Hermetization.rdiv num den
                    let dy ← rsub (u i h) (u i lft)
                    let inc ← LNTopology.Hermetization.rmul t dy
                    let v ← radd (u i lft) inc
                    s := Function.update s i (Function.update (s i) j v)
                | [] => pure ()
              return s : StateM ℕ (Fin d → Fin (n + 1) → ℝ)).run t0).2) := by
        simp only [sm_bind, sm_pure] at hrow ⊢
        exact Prod.ext (congrArg ForInStep.yield hrow.1) rfl
      rw [hbody_eq]
      simp only [sm_pure]
      set t1 := ((do
              let mut s := s0
              LNTopology.Hermetization.tick 1
              let mut st : List (Fin (n + 1)) := []
              for k in List.finRange (n + 1) do
                LNTopology.Hermetization.tick 1
                for _ in List.range k.val do
                  LNTopology.Hermetization.tick 1
                  match st with
                  | t₁ :: t₂ :: rest =>
                    let dx₁ ← rsub (a i t₁) (a i t₂)
                    let dyk ← rsub (u i k) (u i t₂)
                    let dy₁ ← rsub (u i t₁) (u i t₂)
                    let dxk ← rsub (a i k) (a i t₂)
                    let p₁ ← LNTopology.Hermetization.rmul dx₁ dyk
                    let p₂ ← LNTopology.Hermetization.rmul dy₁ dxk
                    let notAbove ← LNTopology.Hermetization.rle p₂ p₁
                    if notAbove then st := t₂ :: rest else break
                  | _ => break
                st := k :: st
              let mut hull : List (Fin (n + 1)) := []
              for _ in List.range (n + 1) do
                LNTopology.Hermetization.tick 1
                match st with
                | t :: rest =>
                  hull := t :: hull
                  st := rest
                | [] => break
              let mut lft : Fin (n + 1) := 0
              for j in List.finRange (n + 1) do
                LNTopology.Hermetization.tick 1
                match hull with
                | h :: tl =>
                  if h = j then
                    s := Function.update s i (Function.update (s i) j (u i j))
                    lft := j
                    hull := tl
                  else
                    let num ← rsub (a i j) (a i lft)
                    let den ← rsub (a i h) (a i lft)
                    let t ← LNTopology.Hermetization.rdiv num den
                    let dy ← rsub (u i h) (u i lft)
                    let inc ← LNTopology.Hermetization.rmul t dy
                    let v ← radd (u i lft) inc
                    s := Function.update s i (Function.update (s i) j v)
                | [] => pure ()
              return s : StateM ℕ (Fin d → Fin (n + 1) → ℝ)).run t0).2
      have ih' := ih (Function.update s0 i (liftS a u i)) t1 his_nd
      simp only [sm_bind, sm_pure] at ih'
      refine ⟨fun i' hi' => ?_, fun i' hi' => ?_, ?_⟩
      · rcases List.mem_cons.mp hi' with rfl | hi'is
        · rw [ih'.2.1 i' hi_not_mem, Function.update_self]
        · exact ih'.1 i' hi'is
      · have hne : i' ≠ i := fun h => hi' (h ▸ List.mem_cons_self ..)
        have hnot : i' ∉ is := fun h => hi' (List.mem_cons_of_mem i h)
        rw [ih'.2.1 i' hnot, Function.update_of_ne hne]
      · have h1 : t1 ≤ t0 + 1 + 25 * (n + 1) := hrow.2
        have h2 := ih'.2.2
        simp only [List.length_cons]
        nlinarith
  have h := houter (List.finRange d) (fun _ _ => 0) 0 (List.nodup_finRange d)
  refine ⟨?_, ?_⟩
  · have hticks := h.2.2
    rw [List.length_finRange, Nat.zero_add] at hticks
    have h1 : 1 + 25 * (n + 1) ≤ 51 * n := by omega
    calc ((liftProg a u).run 0).2
        ≤ (1 + 25 * (n + 1)) * d := hticks
      _ ≤ (51 * n) * d := Nat.mul_le_mul_right d h1
      _ = 51 * d * n := by ring
  · funext i
    exact h.1 i (List.mem_finRange i)

/-! ## Section 2: Simplex geometry, coordinate monotonicity, and facet lifting -/

private lemma mem_convexHull_range_iff {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Fin (m + 1) → E) (x : E) :
    x ∈ convexHull ℝ (Set.range f) ↔
      ∃ w : Fin (m + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ ∑ k, w k • f k = x := by
  classical
  constructor
  · intro hx
    have hrange : Set.range f = ↑(Finset.univ.image f) := by ext y; simp
    rw [hrange, Finset.convexHull_eq] at hx
    rcases hx with ⟨w', hw'0, hw'1, hcm⟩
    choose pre hpre using fun y : Finset.univ.image f => (Finset.mem_image.mp y.2)
    let w : Fin (m + 1) → ℝ := fun k =>
      ∑ y ∈ (Finset.univ.image f).attach, if pre y = k then w' y.1 else 0
    refine ⟨w, ?_, ?_, ?_⟩
    · intro k; exact Finset.sum_nonneg fun y _ => by split_ifs; exact hw'0 y.1 y.2; exact le_refl 0
    · calc ∑ k, w k
          = ∑ y ∈ (Finset.univ.image f).attach, ∑ k : Fin (m + 1), if pre y = k then w' y.1 else 0 :=
            Finset.sum_comm
        _ = ∑ y ∈ (Finset.univ.image f).attach, w' y.1 := Finset.sum_congr rfl fun _ _ => by simp
        _ = ∑ y ∈ Finset.univ.image f, w' y := Finset.sum_attach _ _
        _ = 1 := hw'1
    · calc ∑ k, w k • f k
          = ∑ k, ∑ y ∈ (Finset.univ.image f).attach, (if pre y = k then w' y.1 else 0) • f k :=
            Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_smul]
        _ = ∑ y ∈ (Finset.univ.image f).attach, ∑ k : Fin (m + 1),
              (if pre y = k then w' y.1 else 0) • f k := Finset.sum_comm
        _ = ∑ y ∈ (Finset.univ.image f).attach, w' y.1 • y.1 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have : ∀ k, (if pre y = k then w' y.1 else 0) • f k =
                if pre y = k then w' y.1 • f k else 0 := fun k => by split_ifs <;> simp
            simp_rw [this]; simp [(hpre y).2]
        _ = ∑ y ∈ Finset.univ.image f, w' y • y := Finset.sum_attach _ (fun y => w' y • y)
        _ = x := by rw [Finset.centerMass_eq_of_sum_1 _ id hw'1] at hcm; simpa using hcm
  · rintro ⟨w, hw0, hw1, hsum⟩
    rw [← hsum]
    exact (convex_convexHull ℝ (Set.range f)).sum_mem (fun k _ => hw0 k) hw1
      (fun k _ => subset_convexHull ℝ _ ⟨k, rfl⟩)

private def simplexB {m : ℕ} (b : Fin (m + 1) → ℝ) : Set (Fin (m + 1) → ℝ) :=
  convexHull ℝ (Set.range (fun k : Fin (m + 1) => fun l : Fin (m + 1) => b (min l k)))

private lemma mem_simplexB_iff {m : ℕ} (hm : 1 ≤ m) (b : Fin (m + 1) → ℝ) (hb : StrictMono b)
    (z : Fin (m + 1) → ℝ) :
    z ∈ simplexB b ↔
      z 0 = b 0 ∧
      0 ≤ (z (Fin.last m) - z ⟨m - 1, by omega⟩) / (b (Fin.last m) - b ⟨m - 1, by omega⟩) ∧
      (z ⟨1, by omega⟩ - z 0) / (b ⟨1, by omega⟩ - b 0) ≤ 1 ∧
      ∀ (r : ℕ) (hr : r + 1 < m),
        (z ⟨r + 2, by omega⟩ - z ⟨r + 1, by omega⟩) / (b ⟨r + 2, by omega⟩ - b ⟨r + 1, by omega⟩) ≤
        (z ⟨r + 1, by omega⟩ - z ⟨r, by omega⟩) / (b ⟨r + 1, by omega⟩ - b ⟨r, by omega⟩) := by
  rw [simplexB, mem_convexHull_range_iff]
  constructor
  · rintro ⟨w, hw0, hw1, hsum⟩
    have hz : ∀ l, z l = ∑ k, w k * b (min l k) := fun l => by
      have := congrFun hsum l
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this.symm
    have hslope : ∀ (r : ℕ) (hr : r < m),
        (z ⟨r + 1, by omega⟩ - z ⟨r, by omega⟩) / (b ⟨r + 1, by omega⟩ - b ⟨r, by omega⟩) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => r + 1 ≤ k.val), w k := by
      intro r hr
      have hda : b ⟨r + 1, by omega⟩ - b ⟨r, by omega⟩ ≠ 0 :=
        (sub_pos.mpr (hb (by show r < r + 1; omega))).ne'
      rw [div_eq_iff hda, hz, hz, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : r + 1 ≤ k.val
      · rw [if_pos hk]
        have h1 : min (⟨r + 1, by omega⟩ : Fin (m + 1)) k = ⟨r + 1, by omega⟩ :=
          min_eq_left (by show r + 1 ≤ k.val; exact hk)
        have h2 : min (⟨r, by omega⟩ : Fin (m + 1)) k = ⟨r, by omega⟩ :=
          min_eq_left (by show r ≤ k.val; omega)
        rw [h1, h2]; ring
      · rw [if_neg hk]
        have h1 : min (⟨r + 1, by omega⟩ : Fin (m + 1)) k = k :=
          min_eq_right (by show k.val ≤ r + 1; omega)
        have h2 : min (⟨r, by omega⟩ : Fin (m + 1)) k = k :=
          min_eq_right (by show k.val ≤ r; omega)
        rw [h1, h2]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hz 0]
      have : ∀ k, min (0 : Fin (m + 1)) k = 0 := fun k => min_eq_left (Fin.zero_le k)
      simp_rw [this, ← Finset.sum_mul, hw1, one_mul]
    · have heq : (⟨(m - 1) + 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp; omega
      have hs := hslope (m - 1) (by omega)
      simp only [heq] at hs
      rw [hs]
      exact Finset.sum_nonneg fun k _ => hw0 k
    · have hs := hslope 0 (by omega)
      have h0eq : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
      simp only [h0eq] at hs
      rw [hs, ← hw1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => hw0 k
    · intro r hr
      rw [hslope (r + 1) hr, hslope r (Nat.lt_of_succ_lt hr)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hw0 k
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      omega
  · rintro ⟨hz0, hlast, hfirst, hanti⟩
    let μ : Fin m → ℝ := fun r => (z r.succ - z r.castSucc) / (b r.succ - b r.castSucc)
    let μext : ℕ → ℝ := fun r =>
      if r = 0 then 1 else if h : r - 1 < m then μ ⟨r - 1, h⟩ else 0
    have hμext_anti : ∀ r, r < m + 1 → μext (r + 1) ≤ μext r := by
      intro r hr
      by_cases hr0 : r = 0
      · subst hr0
        simpa [μext, show (0 : ℕ) < m by omega, μ, Fin.succ_mk, Fin.castSucc_mk] using hfirst
      · by_cases hrm : r < m
        · have h1 : μext r = μ ⟨r - 1, by omega⟩ := by simp [μext, hr0, show r - 1 < m by omega]
          have h2 : μext (r + 1) = μ ⟨r, hrm⟩ := by simp [μext, hrm]
          rw [h1, h2]
          have hanti' := hanti (r - 1) (by omega)
          have heq1 : (⟨(r - 1) + 1, by omega⟩ : Fin (m + 1)) = ⟨r, by omega⟩ := by ext; simp; omega
          have heq2 : (⟨(r - 1) + 2, by omega⟩ : Fin (m + 1)) = ⟨r + 1, by omega⟩ := by ext; simp; omega
          simpa [μ, Fin.succ_mk, Fin.castSucc_mk, heq1, heq2] using hanti'
        · have hreq : r = m := by omega
          rw [hreq]
          have h1 : μext m = μ ⟨m - 1, by omega⟩ := by
            simp [μext, show m ≠ 0 by omega, show m - 1 < m by omega]
          have h2 : μext (m + 1) = 0 := by simp [μext]
          rw [h1, h2]
          have heq : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := by ext; simp; omega
          simpa [μ, heq, Fin.castSucc_mk] using hlast
    let w : Fin (m + 1) → ℝ := fun k => μext k.val - μext (k.val + 1)
    have ht : ∀ M : ℕ, ∑ k ∈ Finset.range M, (μext k - μext (k + 1)) = μext 0 - μext M := by
      intro M; induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, ih]; ring
    have hw1 : ∑ k : Fin (m + 1), w k = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => μext k - μext (k + 1)), ht (m + 1)]
      simp [μext]
    refine ⟨w, fun k => sub_nonneg.mpr (hμext_anti k.val k.isLt), hw1, ?_⟩
    ext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hstep : ∀ (r : ℕ) (hr : r ≤ m),
        ∑ k : Fin (m + 1), w k * b (min ⟨r, by omega⟩ k) = z ⟨r, by omega⟩ := by
      intro r
      induction r with
      | zero =>
        intro _
        have : ∀ k : Fin (m + 1), min (⟨0, by omega⟩ : Fin (m + 1)) k = 0 :=
          fun k => min_eq_left (Fin.zero_le k)
        simp_rw [this, ← Finset.sum_mul, hw1, one_mul]
        exact hz0.symm
      | succ r ih =>
        intro hr
        have ih' := ih (by omega)
        have hdiff : (∑ k : Fin (m + 1), w k * b (min ⟨r + 1, by omega⟩ k)) -
            (∑ k : Fin (m + 1), w k * b (min ⟨r, by omega⟩ k)) =
            z ⟨r + 1, by omega⟩ - z ⟨r, by omega⟩ := by
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ k : Fin (m + 1),
              w k * b (min ⟨r + 1, by omega⟩ k) - w k * b (min ⟨r, by omega⟩ k) =
              if r + 1 ≤ k.val then w k * (b ⟨r + 1, by omega⟩ - b ⟨r, by omega⟩) else 0 := by
            intro k
            by_cases hk : r + 1 ≤ k.val
            · rw [if_pos hk, min_eq_left (by show r + 1 ≤ k.val; exact hk),
                min_eq_left (by show r ≤ k.val; omega)]; ring
            · rw [if_neg hk, min_eq_right (by show k.val ≤ r + 1; omega),
                min_eq_right (by show k.val ≤ r; omega)]; ring
          simp_rw [hterm]
          rw [← Finset.sum_filter, ← Finset.sum_mul]
          have hhead : ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => ¬ r + 1 ≤ k.val), w k =
              1 - μext (r + 1) := by
            have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => ¬ r + 1 ≤ k.val), w k =
                ∑ j ∈ Finset.range (r + 1), (μext j - μext (j + 1)) := by
              refine Finset.sum_nbij (fun k => k.val) ?_ ?_ ?_ ?_
              · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
                exact Finset.mem_range.mpr hk
              · intro k₁ _ k₂ _ h; exact Fin.ext h
              · intro j hj
                have hj' := Finset.mem_range.mp hj
                refine ⟨⟨j, by omega⟩, ?_, rfl⟩
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
                exact hj'
              · intro k _; rfl
            rw [hbij, ht (r + 1)]; simp [μext]
          have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun k : Fin (m + 1) => r + 1 ≤ k.val) w
          have htail : ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => r + 1 ≤ k.val), w k =
              μext (r + 1) := by linarith
          rw [htail]
          have hμr : μext (r + 1) = μ ⟨r, by omega⟩ := by simp [μext, show r < m by omega]
          rw [hμr]
          dsimp only [μ, Fin.succ_mk, Fin.castSucc_mk]
          have hda : b ⟨r + 1, by omega⟩ - b ⟨r, by omega⟩ ≠ 0 :=
            (sub_pos.mpr (hb (by show r < r + 1; omega))).ne'
          field_simp [hda]
        linarith
    exact hstep l.val (Nat.lt_succ_iff.mp l.isLt)

private lemma lower_interior_mem_simplexB {m : ℕ} (hm : 1 ≤ m) (b : Fin (m + 1) → ℝ)
    (hb : StrictMono b) {z : Fin (m + 1) → ℝ} (hz : z ∈ simplexB b)
    (r : Fin (m + 1)) (hr0 : 0 < r.val) (hrm : r.val < m) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let rp : Fin (m + 1) := ⟨r.val - 1, by omega⟩
    let rn : Fin (m + 1) := ⟨r.val + 1, by omega⟩
    let γ := (b r - b rp) / (b rn - b rp)
    let L := (1 - γ) * z rp + γ * z rn
    Function.update z r ((1 - t) * z r + t * L) ∈ simplexB b := by
  intro rp rn γ L
  rw [mem_simplexB_iff hm b hb] at hz ⊢
  obtain ⟨hz0, hlast, hfirst, hanti⟩ := hz
  set z' := Function.update z r ((1 - t) * z r + t * L)
  have hz'_ne : ∀ k, k ≠ r → z' k = z k := fun k hk => Function.update_of_ne hk _ _
  have hr_ne0 : r ≠ 0 := fun h => by
    have hval : r.val = 0 := by simpa using congrArg Fin.val h
    omega
  have hr_nelast : r ≠ Fin.last m := fun h => by
    have : r.val = m := by simpa using congrArg Fin.val h
    omega
  have hda1 : 0 < b r - b rp := sub_pos.mpr (hb (by show r.val - 1 < r.val; omega))
  have hda2 : 0 < b rn - b r := sub_pos.mpr (hb (by show r.val < r.val + 1; omega))
  have hda12 : 0 < b rn - b rp := sub_pos.mpr (hb (by show r.val - 1 < r.val + 1; omega))
  set μ1 := (z r - z rp) / (b r - b rp)
  set μ2 := (z rn - z r) / (b rn - b r)
  set savg := (z rn - z rp) / (b rn - b rp)
  have hμ2_le_μ1 : μ2 ≤ μ1 := by
    have h := hanti (r.val - 1) (by omega)
    have h1 : (⟨r.val - 1, by omega⟩ : Fin (m + 1)) = rp := rfl
    have h2 : (⟨(r.val - 1) + 1, by omega⟩ : Fin (m + 1)) = r := by ext; simp; omega
    have h3 : (⟨(r.val - 1) + 2, by omega⟩ : Fin (m + 1)) = rn := by ext; simp [rn]; omega
    simpa [h1, h2, h3, μ1, μ2] using h
  have hsavg_between : μ2 ≤ savg ∧ savg ≤ μ1 := by
    have h1 : z r - z rp = μ1 * (b r - b rp) := by dsimp [μ1]; field_simp [hda1.ne']
    have h2 : z rn - z r = μ2 * (b rn - b r) := by dsimp [μ2]; field_simp [hda2.ne']
    have hsum : z rn - z rp = μ1 * (b r - b rp) + μ2 * (b rn - b r) := by linarith
    constructor
    · rw [le_div_iff₀ hda12]; nlinarith
    · rw [div_le_iff₀ hda12]; nlinarith
  have hμ1' : (z' r - z' rp) / (b r - b rp) = (1 - t) * μ1 + t * savg := by
    have hrp_ne : rp ≠ r := fun h => by have := congrArg Fin.val h; dsimp [rp] at this; omega
    rw [hz'_ne rp hrp_ne]
    simp only [z', Function.update_self]
    dsimp [L, γ, μ1, savg]
    field_simp [hda1.ne', hda12.ne']; ring
  have hμ2' : (z' rn - z' r) / (b rn - b r) = (1 - t) * μ2 + t * savg := by
    have hrn_ne : rn ≠ r := fun h => by have := congrArg Fin.val h; dsimp [rn] at this; omega
    rw [hz'_ne rn hrn_ne]
    simp only [z', Function.update_self]
    dsimp [L, γ, μ2, savg]
    field_simp [hda2.ne', hda12.ne']; ring
  have hμ1'_le : (z' r - z' rp) / (b r - b rp) ≤ μ1 := by rw [hμ1']; nlinarith
  have hμ2'_ge : μ2 ≤ (z' rn - z' r) / (b rn - b r) := by rw [hμ2']; nlinarith
  have hμ2'_le_μ1' : (z' rn - z' r) / (b rn - b r) ≤ (z' r - z' rp) / (b r - b rp) := by
    rw [hμ1', hμ2']; nlinarith
  have hslope_eq_or : ∀ (q : ℕ) (hq : q < m),
      let s' := (z' ⟨q + 1, by omega⟩ - z' ⟨q, by omega⟩) / (b ⟨q + 1, by omega⟩ - b ⟨q, by omega⟩)
      let s := (z ⟨q + 1, by omega⟩ - z ⟨q, by omega⟩) / (b ⟨q + 1, by omega⟩ - b ⟨q, by omega⟩)
      (q = r.val - 1 → s' = (z' r - z' rp) / (b r - b rp)) ∧
      (q = r.val → s' = (z' rn - z' r) / (b rn - b r)) ∧
      (q ≠ r.val - 1 → q ≠ r.val → s' = s) := by
    intro q hq
    refine ⟨fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
    · have e1 : (⟨q, by omega⟩ : Fin (m + 1)) = rp := by ext; simp [rp]; omega
      have e2 : (⟨q + 1, by omega⟩ : Fin (m + 1)) = r := by ext; simp; omega
      simp [e1, e2]
    · have e1 : (⟨q, by omega⟩ : Fin (m + 1)) = r := by ext; simp; omega
      have e2 : (⟨q + 1, by omega⟩ : Fin (m + 1)) = rn := by ext; simp [rn]; omega
      simp [e1, e2]
    · have ne1 : (⟨q, by omega⟩ : Fin (m + 1)) ≠ r := fun h => h2 (congrArg Fin.val h)
      have ne2 : (⟨q + 1, by omega⟩ : Fin (m + 1)) ≠ r := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [hz'_ne _ ne1, hz'_ne _ ne2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hz'_ne 0 hr_ne0.symm, hz0]
  · have hlast' : (⟨(m - 1) + 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp; omega
    have hq := hslope_eq_or (m - 1) (by omega)
    by_cases h1 : m - 1 = r.val
    · have h2 := hq.2.1 h1
      rw [hlast'] at h2
      have hμ2_eq : μ2 = (z (Fin.last m) - z ⟨m - 1, by omega⟩) /
          (b (Fin.last m) - b ⟨m - 1, by omega⟩) := by
        have er : r = ⟨m - 1, by omega⟩ := by ext; simp; omega
        have ern : rn = Fin.last m := by ext; simp [rn]; omega
        simp [μ2, er, ern]
      linarith
    · have h0 : m - 1 ≠ r.val - 1 := by omega
      have h2 := hq.2.2 h0 h1
      rw [hlast'] at h2; linarith
  · have hq := hslope_eq_or 0 (by omega)
    have h0eq : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
    by_cases h1 : 0 = r.val - 1
    · have h2 := hq.1 h1
      rw [h0eq] at h2
      have hμ1_eq : μ1 = (z ⟨1, by omega⟩ - z 0) / (b ⟨1, by omega⟩ - b 0) := by
        have er : r = ⟨1, by omega⟩ := by ext; simp; omega
        have erp : rp = 0 := by ext; simp [rp]; omega
        simp [μ1, er, erp]
      linarith
    · have h0 : 0 ≠ r.val := by omega
      have h2 := hq.2.2 h1 h0
      rw [h0eq] at h2; linarith
  · intro q hq
    have hq1 := hslope_eq_or q (Nat.lt_of_succ_lt hq)
    have hq2 := hslope_eq_or (q + 1) hq
    have hbase := hanti q hq
    by_cases c1 : q + 1 = r.val - 1
    · have hL := hq2.1 c1
      have hR := hq1.2.2 (by omega) (by omega)
      have hμ1_eq : μ1 = (z ⟨q + 2, by omega⟩ - z ⟨q + 1, by omega⟩) /
          (b ⟨q + 2, by omega⟩ - b ⟨q + 1, by omega⟩) := by
        have erp : rp = ⟨q + 1, by omega⟩ := by ext; simp [rp]; omega
        have er : r = ⟨q + 2, by omega⟩ := by ext; simp; omega
        simp [μ1, er, erp]
      linarith
    · by_cases c2 : q + 1 = r.val
      · have hL := hq2.2.1 c2
        have hR := hq1.1 (by omega)
        linarith
      · by_cases c3 : q = r.val
        · have hL := hq2.2.2 (by omega) (by omega)
          have hR := hq1.2.1 c3
          have hμ2_eq : μ2 = (z ⟨q + 1, by omega⟩ - z ⟨q, by omega⟩) /
              (b ⟨q + 1, by omega⟩ - b ⟨q, by omega⟩) := by
            have er : r = ⟨q, by omega⟩ := by ext; simp; omega
            have ern : rn = ⟨q + 1, by omega⟩ := by ext; simp [rn]; omega
            simp [μ2, er, ern]
          linarith
        · have hL := hq2.2.2 c1 c2
          have hR := hq1.2.2 (by omega) c3
          linarith

private lemma Jof_isJTuple {d n : ℕ} (a u : Fin d → Fin (n + 1) → ℝ)
    (ha : ∀ i, StrictMono (a i)) :
    IsJTuple (Jof a u) := by
  classical
  intro i
  constructor
  · rw [Jof, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    apply le_antisymm
    · unfold liftS
      apply le_csSup
      · refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun k => u i k), ?_⟩
        rintro y ⟨w, hw0, hw1, _, rfl⟩
        calc ∑ k, w k * u i k
            ≤ ∑ k, w k * Finset.univ.sup' Finset.univ_nonempty (fun m => u i m) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun m => u i m) (Finset.mem_univ k)) (hw0 k)
          _ = Finset.univ.sup' Finset.univ_nonempty (fun m => u i m) := by
              rw [← Finset.sum_mul, hw1, one_mul]
      · refine ⟨fun k => if k = 0 then 1 else 0,
          fun k => by dsimp only; split_ifs <;> norm_num, by simp, by simp, by simp⟩
    · unfold liftS
      apply csSup_le
      · refine ⟨u i 0, fun k => if k = 0 then 1 else 0,
          fun k => by dsimp only; split_ifs <;> norm_num, by simp, by simp, by simp⟩
      · rintro y ⟨w, hw0, hw1, hwa, rfl⟩
        have hsum0 : ∑ k, w k * (a i k - a i 0) = 0 := by
          have : ∑ k, w k * (a i k - a i 0) = ∑ k, w k * a i k - (∑ k, w k) * a i 0 := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
          rw [this, hw1, hwa]; ring
        have hwz : ∀ k, k ≠ 0 → w k = 0 := fun k hk => by
          have hnn : ∀ m ∈ Finset.univ, 0 ≤ w m * (a i m - a i 0) := fun m _ =>
            mul_nonneg (hw0 m) (sub_nonneg.mpr ((ha i).monotone (Fin.zero_le m)))
          have ht := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 k (Finset.mem_univ k)
          have hpos : 0 < a i k - a i 0 := sub_pos.mpr (ha i (Fin.pos_iff_ne_zero.mpr hk))
          rcases mul_eq_zero.mp ht with h1 | h2; exact h1; linarith
        have hw0_eq : w 0 = 1 := by
          have : ∑ k, w k = w 0 := Finset.sum_eq_single 0 (fun k _ hk => hwz k hk) (by simp)
          linarith
        rw [Finset.sum_eq_single 0 (fun k _ hk => by simp [hwz k hk]) (by simp), hw0_eq, one_mul]
  · rw [Jof, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    apply le_antisymm
    · unfold liftS
      apply le_csSup
      · refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun k => u i k), ?_⟩
        rintro y ⟨w, hw0, hw1, _, rfl⟩
        calc ∑ k, w k * u i k
            ≤ ∑ k, w k * Finset.univ.sup' Finset.univ_nonempty (fun m => u i m) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun m => u i m) (Finset.mem_univ k)) (hw0 k)
          _ = Finset.univ.sup' Finset.univ_nonempty (fun m => u i m) := by
              rw [← Finset.sum_mul, hw1, one_mul]
      · refine ⟨fun k => if k = Fin.last n then 1 else 0,
          fun k => by dsimp only; split_ifs <;> norm_num, by simp, by simp, by simp⟩
    · unfold liftS
      apply csSup_le
      · refine ⟨u i (Fin.last n), fun k => if k = Fin.last n then 1 else 0,
          fun k => by dsimp only; split_ifs <;> norm_num, by simp, by simp, by simp⟩
      · rintro y ⟨w, hw0, hw1, hwa, rfl⟩
        have hsum0 : ∑ k, w k * (a i (Fin.last n) - a i k) = 0 := by
          have : ∑ k, w k * (a i (Fin.last n) - a i k) =
              (∑ k, w k) * a i (Fin.last n) - ∑ k, w k * a i k := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
          rw [this, hw1, hwa]; ring
        have hwz : ∀ k, k ≠ Fin.last n → w k = 0 := fun k hk => by
          have hnn : ∀ m ∈ Finset.univ, 0 ≤ w m * (a i (Fin.last n) - a i m) := fun m _ =>
            mul_nonneg (hw0 m) (sub_nonneg.mpr ((ha i).monotone (Fin.le_last m)))
          have ht := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 k (Finset.mem_univ k)
          have hpos : 0 < a i (Fin.last n) - a i k :=
            sub_pos.mpr (ha i (lt_of_le_of_ne (Fin.le_last k) hk))
          rcases mul_eq_zero.mp ht with h1 | h2; exact h1; linarith
        have hwn_eq : w (Fin.last n) = 1 := by
          have : ∑ k, w k = w (Fin.last n) :=
            Finset.sum_eq_single (Fin.last n) (fun k _ hk => hwz k hk) (by simp)
          linarith
        rw [Finset.sum_eq_single (Fin.last n) (fun k _ hk => by simp [hwz k hk]) (by simp),
          hwn_eq, one_mul]

private lemma le_liftS {d n : ℕ} (a u : Fin d → Fin (n + 1) → ℝ)
    (i : Fin d) (j : Fin (n + 1)) :
    u i j ≤ liftS a u i j := by
  unfold liftS
  apply le_csSup
  · refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun k => u i k), ?_⟩
    rintro y ⟨w, hw0, hw1, _, rfl⟩
    calc ∑ k, w k * u i k
        ≤ ∑ k, w k * Finset.univ.sup' Finset.univ_nonempty (fun m => u i m) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun m => u i m) (Finset.mem_univ k)) (hw0 k)
      _ = Finset.univ.sup' Finset.univ_nonempty (fun m => u i m) := by
          rw [← Finset.sum_mul, hw1, one_mul]
  · refine ⟨fun k => if k = j then 1 else 0,
      fun k => by dsimp only; split_ifs <;> norm_num, by simp, by simp, by simp⟩

private lemma card_ge_two_of_isJTuple {n : ℕ} (hn : 1 ≤ n) (Ji : Finset (Fin (n + 1)))
    (h0 : (0 : Fin (n + 1)) ∈ Ji) (hlast : Fin.last n ∈ Ji) :
    2 ≤ Ji.card := by
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hsub : ({0, Fin.last n} : Finset (Fin (n + 1))) ⊆ Ji := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard : ({0, Fin.last n} : Finset (Fin (n + 1))).card = 2 := Finset.card_pair hne
  exact hcard ▸ Finset.card_le_card hsub

private lemma orderIso_zero_last {n m : ℕ} (Ji : Finset (Fin (n + 1)))
    (h0 : (0 : Fin (n + 1)) ∈ Ji) (hlast : Fin.last n ∈ Ji) (hcard : Ji.card = m + 1) :
    (Ji.orderIsoOfFin hcard 0).1 = 0 ∧ (Ji.orderIsoOfFin hcard (Fin.last m)).1 = Fin.last n := by
  set e := Ji.orderIsoOfFin hcard
  constructor
  · apply le_antisymm _ (Fin.zero_le _)
    have h : e 0 ≤ ⟨0, h0⟩ := by simpa using e.monotone (Fin.zero_le (e.symm ⟨0, h0⟩))
    exact h
  · apply le_antisymm (Fin.le_last _)
    have h : ⟨Fin.last n, hlast⟩ ≤ e (Fin.last m) := by
      simpa using e.monotone (Fin.le_last (e.symm ⟨Fin.last n, hlast⟩))
    exact h

private lemma mem_QJ_row_iff_simplexB {d n m : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (i : Fin d) (Ji : Finset (Fin (n + 1))) (hcard : Ji.card = m + 1) (yi : Ji → ℝ) :
    yi ∈ convexHull ℝ (Set.range (fun k : Ji => fun l : Ji => a i (min l.1 k.1))) ↔
      (fun r => yi (Ji.orderIsoOfFin hcard r)) ∈
        simplexB (fun r => a i (Ji.orderIsoOfFin hcard r).1) := by
  set e := Ji.orderIsoOfFin hcard
  let L : (Ji → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.toEquiv
  have hL : ∀ f : Ji → ℝ, L f = fun r => f (e r) := fun _ => rfl
  rw [← hL yi, simplexB]
  have himg : (L : (Ji → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) ''
      Set.range (fun k : Ji => fun l : Ji => a i (min l.1 k.1)) =
      Set.range (fun k : Fin (m + 1) => fun l : Fin (m + 1) => a i (min (e l).1 (e k).1)) := by
    ext v
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨e.symm k, ?_⟩
      ext l
      simp [L, e.apply_symm_apply]
    · rintro ⟨k, rfl⟩
      refine ⟨fun l : Ji => a i (min l.1 (e k).1), ⟨e k, rfl⟩, rfl⟩
  have hmin : (fun k : Fin (m + 1) => fun l : Fin (m + 1) => a i (min (e l).1 (e k).1)) =
      (fun k : Fin (m + 1) => fun l : Fin (m + 1) => a i (e (min l k)).1) := by
    ext k l; congr 1
    rcases le_total l k with h | h
    · have h' : (e l).1 ≤ (e k).1 := e.monotone h
      rw [min_eq_left h, min_eq_left h']
    · have h' : (e k).1 ≤ (e l).1 := e.monotone h
      rw [min_eq_right h, min_eq_right h']
  rw [← hmin, ← himg, ← LinearMap.image_convexHull]
  constructor
  · intro hy; exact ⟨yi, hy, rfl⟩
  · rintro ⟨y', hy', heq⟩
    have : y' = yi := L.injective heq
    exact this ▸ hy'

private lemma concOn_QJ_mono_interior {d n : ℕ} (hn : 1 ≤ n)
    (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i))
    (φ : (Fin d → ℝ) → ℝ) (J : Fin d → Finset (Fin (n + 1))) (hJ : IsJTuple J)
    {y₀ y' : (i : Fin d) → J i → ℝ} (hy₀ : y₀ ∈ QJ a J) (hy' : y' ∈ QJ a J)
    (i₀ : Fin d) (j₀ : J i₀) (hj0 : j₀.1 ≠ 0) (hjn : j₀.1 ≠ Fin.last n)
    (hagree : ∀ i (j : J i), (i ≠ i₀ ∨ j.1 ≠ j₀.1) → y' i j = y₀ i j)
    (hle : y' i₀ j₀ ≤ y₀ i₀ j₀)
    (hbdd : BddAbove {r : ℝ | ∃ (k : ℕ) (w : Fin k → ℝ) (p : Fin k → (i : Fin d) → J i → ℝ),
      (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧ (∀ c, p c ∈ QJ a J) ∧
      ∑ c, w c • p c = y' ∧ r = ∑ c, w c * phiBarJ φ J (p c)}) :
    concOn (QJ a J) (phiBarJ φ J) y₀ ≤ concOn (QJ a J) (phiBarJ φ J) y' := by
  classical
  have hcard_ge : 2 ≤ (J i₀).card := card_ge_two_of_isJTuple hn (J i₀) (hJ i₀).1 (hJ i₀).2
  set m := (J i₀).card - 1
  have hm : 1 ≤ m := by omega
  have hcard : (J i₀).card = m + 1 := by omega
  set e := (J i₀).orderIsoOfFin hcard
  set b : Fin (m + 1) → ℝ := fun r => a i₀ (e r).1
  have hb : StrictMono b := (ha i₀).comp (fun _ _ h => e.strictMono h)
  have he0n := orderIso_zero_last (J i₀) (hJ i₀).1 (hJ i₀).2 hcard
  set r₀ : Fin (m + 1) := e.symm j₀
  have hr₀_val0 : 0 < r₀.val := by
    by_contra h
    have hr0 : r₀ = 0 := Fin.ext (by show r₀.val = (0 : Fin (m + 1)).val; simp only [Fin.val_zero]; omega)
    have : j₀.1 = 0 := by
      calc j₀.1 = (e r₀).1 := by simp [r₀]
        _ = (e 0).1 := by rw [hr0]
        _ = 0 := he0n.1
    exact hj0 this
  have hr₀_valm : r₀.val < m := by
    by_contra h
    have hrm : r₀ = Fin.last m := Fin.ext (by show r₀.val = m; omega)
    have : j₀.1 = Fin.last n := by
      calc j₀.1 = (e r₀).1 := by simp [r₀]
        _ = (e (Fin.last m)).1 := by rw [hrm]
        _ = Fin.last n := he0n.2
    exact hjn this
  set rp : Fin (m + 1) := ⟨r₀.val - 1, by omega⟩
  set rn : Fin (m + 1) := ⟨r₀.val + 1, by omega⟩
  set γ := (b r₀ - b rp) / (b rn - b rp)
  let Lval : ((i : Fin d) → J i → ℝ) → ℝ :=
    fun y => (1 - γ) * y i₀ (e rp) + γ * y i₀ (e rn)
  have hLval_le : ∀ y ∈ QJ a J, Lval y ≤ y i₀ j₀ := by
    intro y hy
    have hz : (fun r => y i₀ (e r)) ∈ simplexB b :=
      (mem_QJ_row_iff_simplexB a i₀ (J i₀) hcard (y i₀)).mp (hy i₀)
    rw [mem_simplexB_iff hm b hb] at hz
    have hanti := hz.2.2.2 (r₀.val - 1) (by omega)
    have e1 : (⟨r₀.val - 1, by omega⟩ : Fin (m + 1)) = rp := rfl
    have e2 : (⟨(r₀.val - 1) + 1, by omega⟩ : Fin (m + 1)) = r₀ := by ext; simp; omega
    have e3 : (⟨(r₀.val - 1) + 2, by omega⟩ : Fin (m + 1)) = rn := by ext; simp [rn]; omega
    simp only [e1, e2, e3] at hanti
    have hda1 : 0 < b r₀ - b rp := sub_pos.mpr (hb (by show r₀.val - 1 < r₀.val; omega))
    have hda2 : 0 < b rn - b r₀ := sub_pos.mpr (hb (by show r₀.val < r₀.val + 1; omega))
    have hda12 : 0 < b rn - b rp := sub_pos.mpr (hb (by show r₀.val - 1 < r₀.val + 1; omega))
    rw [div_le_div_iff₀ hda2 hda1] at hanti
    have her0 : e r₀ = j₀ := e.apply_symm_apply j₀
    rw [her0] at hanti
    dsimp only [Lval, γ]
    have hmul : (b rn - b rp) * ((1 - (b r₀ - b rp) / (b rn - b rp)) * y i₀ (e rp) +
        (b r₀ - b rp) / (b rn - b rp) * y i₀ (e rn)) ≤ (b rn - b rp) * y i₀ j₀ := by
      have hsimp : (b rn - b rp) * ((1 - (b r₀ - b rp) / (b rn - b rp)) * y i₀ (e rp) +
          (b r₀ - b rp) / (b rn - b rp) * y i₀ (e rn)) =
          (b rn - b r₀) * y i₀ (e rp) + (b r₀ - b rp) * y i₀ (e rn) := by
        field_simp [hda12.ne']; ring
      linarith
    exact le_of_mul_le_mul_left hmul hda12
  have hLval_eq : Lval y' = Lval y₀ := by
    have hrp_ne : (e rp).1 ≠ j₀.1 := by
      intro h
      have : e rp = j₀ := Subtype.ext h
      have : rp = r₀ := e.injective (by simp [r₀, this])
      have := congrArg Fin.val this; dsimp [rp] at this; omega
    have hrn_ne : (e rn).1 ≠ j₀.1 := by
      intro h
      have : e rn = j₀ := Subtype.ext h
      have : rn = r₀ := e.injective (by simp [r₀, this])
      have := congrArg Fin.val this; dsimp [rn] at this; omega
    simp only [Lval, hagree i₀ (e rp) (Or.inr hrp_ne), hagree i₀ (e rn) (Or.inr hrn_ne)]
  -- Choose uniform interpolation factor t ∈ [0, 1]
  have hLy'_le : Lval y₀ ≤ y' i₀ j₀ := hLval_eq ▸ hLval_le y' hy'
  let t : ℝ := if y₀ i₀ j₀ = Lval y₀ then 0 else (y₀ i₀ j₀ - y' i₀ j₀) / (y₀ i₀ j₀ - Lval y₀)
  have ht0 : 0 ≤ t := by
    dsimp [t]; split_ifs with heq
    · exact le_refl 0
    · exact div_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hLval_le y₀ hy₀))
  have ht1 : t ≤ 1 := by
    dsimp [t]; split_ifs with heq
    · norm_num
    · have hpos : 0 < y₀ i₀ j₀ - Lval y₀ :=
        lt_of_le_of_ne (sub_nonneg.mpr (hLval_le y₀ hy₀)) (Ne.symm (sub_ne_zero.mpr heq))
      rw [div_le_one hpos]; linarith
  have ht_eq : (1 - t) * y₀ i₀ j₀ + t * Lval y₀ = y' i₀ j₀ := by
    dsimp [t]; split_ifs with heq
    · linarith
    · have hne : y₀ i₀ j₀ - Lval y₀ ≠ 0 := sub_ne_zero.mpr heq
      field_simp [hne]; ring
  -- Apply `csSup_le`: map each convex combination of y₀ to one of y' with identical value
  unfold concOn
  apply csSup_le
  · refine ⟨phiBarJ φ J y₀, 1, fun _ => 1, fun _ => y₀,
      fun _ => by norm_num, by simp, fun _ => hy₀, by simp, by simp⟩
  · rintro r ⟨k, w, p, hw0, hw1, hp, hsum, rfl⟩
    let q : Fin k → (i : Fin d) → J i → ℝ := fun c i j =>
      if i = i₀ ∧ j.1 = j₀.1 then (1 - t) * p c i₀ j₀ + t * Lval (p c) else p c i j
    refine le_csSup hbdd ⟨k, w, q, hw0, hw1, ?_, ?_, ?_⟩
    · intro c i
      by_cases hi : i = i₀
      · subst hi
        rw [mem_QJ_row_iff_simplexB a i (J i) hcard]
        have hpc : (fun r => p c i (e r)) ∈ simplexB b :=
          (mem_QJ_row_iff_simplexB a i (J i) hcard (p c i)).mp (hp c i)
        have hlow := lower_interior_mem_simplexB hm b hb hpc r₀ hr₀_val0 hr₀_valm ht0 ht1
        have hfun : (fun r => q c i (e r)) =
            Function.update (fun r => p c i (e r)) r₀
              ((1 - t) * p c i (e r₀) +
                t * ((1 - γ) * p c i (e rp) + γ * p c i (e rn))) := by
          ext r
          by_cases hr : r = r₀
          · subst hr
            simp only [Function.update_self, q, r₀, e.apply_symm_apply, and_self, ↓reduceIte, Lval]
          · rw [Function.update_of_ne hr]
            have hne : (e r).1 ≠ j₀.1 := fun h => hr (by
              have : e r = j₀ := Subtype.ext h
              simp [r₀, ← this])
            simp [q, hne]
        rw [hfun]
        exact hlow
      · have hrow : q c i = p c i := by ext j; simp [q, hi]
        rw [hrow]; exact hp c i
    · funext i j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases h : i = i₀ ∧ j.1 = j₀.1
      · rcases h with ⟨rfl, hjval⟩
        have hjeq : j = j₀ := Subtype.ext hjval
        subst hjeq
        have hq : ∀ c, q c i j = (1 - t) * p c i j + t * Lval (p c) := fun c => by simp [q]
        simp_rw [hq]
        have hsum_j : ∑ c, w c * p c i j = y₀ i j := by
          have := congrFun (congrFun hsum i) j
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
        have hsum_rp : ∑ c, w c * p c i (e rp) = y₀ i (e rp) := by
          have := congrFun (congrFun hsum i) (e rp)
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
        have hsum_rn : ∑ c, w c * p c i (e rn) = y₀ i (e rn) := by
          have := congrFun (congrFun hsum i) (e rn)
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
        calc ∑ c, w c * ((1 - t) * p c i j + t * Lval (p c))
            = (1 - t) * (∑ c, w c * p c i j) +
                t * ((1 - γ) * (∑ c, w c * p c i (e rp)) + γ * (∑ c, w c * p c i (e rn))) := by
              simp only [Lval, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun c _ => ?_; ring
          _ = (1 - t) * y₀ i j + t * Lval y₀ := by rw [hsum_j, hsum_rp, hsum_rn]
          _ = y' i j := ht_eq
      · have hq : ∀ c, q c i j = p c i j := fun c => by simp [q, h]
        simp_rw [hq]
        have hsum_ij : ∑ c, w c * p c i j = y₀ i j := by
          have := congrFun (congrFun hsum i) j
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
        rw [hsum_ij]
        have hdisj : i ≠ i₀ ∨ j.1 ≠ j₀.1 := by
          by_cases hi : i = i₀
          · exact Or.inr fun hj => h ⟨hi, hj⟩
          · exact Or.inl hi
        exact (hagree i j hdisj).symm
    · refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      unfold phiBarJ
      congr 1
      funext i
      rw [dif_pos (hJ i).2, dif_pos (hJ i).2]
      have hne : ¬ (i = i₀ ∧ (Fin.last n : Fin (n + 1)) = j₀.1) := by
        rintro ⟨_, hj⟩
        exact hjn hj.symm
      simp [q, hne]

private lemma concOn_le_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} {g : E → ℝ} {L : E →ₗ[ℝ] ℝ} {b : ℝ}
    (hvalid : ∀ x ∈ D, g x ≤ L x + b) {x : E} (hx : x ∈ D) :
    concOn D g x ≤ L x + b := by
  unfold concOn
  apply csSup_le
  · exact ⟨g x, 1, fun _ => 1, fun _ => x, fun _ => by norm_num, by simp, fun _ => hx, by simp, by simp⟩
  · rintro r ⟨k, w, p, hw0, hw1, hp, hsum, rfl⟩
    calc ∑ c, w c * g (p c)
        ≤ ∑ c, w c * (L (p c) + b) :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hvalid (p c) (hp c)) (hw0 c)
      _ = L (∑ c, w c • p c) + (∑ c, w c) * b := by
          simp only [mul_add, Finset.sum_add_distrib, map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
      _ = L x + b := by rw [hsum, hw1, one_mul]

private lemma le_concOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} {g : E → ℝ} {x : E} (hx : x ∈ D)
    (hbdd : BddAbove {r : ℝ | ∃ (k : ℕ) (w : Fin k → ℝ) (p : Fin k → E),
      (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧ (∀ c, p c ∈ D) ∧
      ∑ c, w c • p c = x ∧ r = ∑ c, w c * g (p c)}) :
    g x ≤ concOn D g x :=
  le_csSup hbdd ⟨1, fun _ => 1, fun _ => x, fun _ => by norm_num, by simp, fun _ => hx, by simp, by simp⟩

private lemma bddAbove_concOn_of_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} {g : E → ℝ} {L : E →ₗ[ℝ] ℝ} {b : ℝ}
    (hvalid : ∀ x ∈ D, g x ≤ L x + b) (x : E) :
    BddAbove {r : ℝ | ∃ (k : ℕ) (w : Fin k → ℝ) (p : Fin k → E),
      (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧ (∀ c, p c ∈ D) ∧
      ∑ c, w c • p c = x ∧ r = ∑ c, w c * g (p c)} := by
  refine ⟨L x + b, ?_⟩
  rintro r ⟨k, w, p, hw0, hw1, hp, hsum, rfl⟩
  calc ∑ c, w c * g (p c)
      ≤ ∑ c, w c * (L (p c) + b) :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hvalid (p c) (hp c)) (hw0 c)
    _ = L (∑ c, w c • p c) + (∑ c, w c) * b := by
        simp only [mul_add, Finset.sum_add_distrib, map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
    _ = L x + b := by rw [hsum, hw1, one_mul]

private lemma concOn_comb_ge {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} {g : E → ℝ} {L : E →ₗ[ℝ] ℝ} {b : ℝ}
    (hvalid : ∀ x ∈ D, g x ≤ L x + b)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc12 : c₁ + c₂ = 1) :
    c₁ * concOn D g x₁ + c₂ * concOn D g x₂ ≤ concOn D g (c₁ • x₁ + c₂ • x₂) := by
  -- Use approximation from below for both sSups
  have hne1 : {r : ℝ | ∃ (k : ℕ) (w : Fin k → ℝ) (p : Fin k → E),
      (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧ (∀ c, p c ∈ D) ∧
      ∑ c, w c • p c = x₁ ∧ r = ∑ c, w c * g (p c)}.Nonempty :=
    ⟨g x₁, 1, fun _ => 1, fun _ => x₁, fun _ => by norm_num, by simp, fun _ => hx₁, by simp, by simp⟩
  have hne2 : {r : ℝ | ∃ (k : ℕ) (w : Fin k → ℝ) (p : Fin k → E),
      (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧ (∀ c, p c ∈ D) ∧
      ∑ c, w c • p c = x₂ ∧ r = ∑ c, w c * g (p c)}.Nonempty :=
    ⟨g x₂, 1, fun _ => 1, fun _ => x₂, fun _ => by norm_num, by simp, fun _ => hx₂, by simp, by simp⟩
  have hpair : ∀ r₁ ∈ {r : ℝ | ∃ (k : ℕ) (w : Fin k → ℝ) (p : Fin k → E),
      (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧ (∀ c, p c ∈ D) ∧
      ∑ c, w c • p c = x₁ ∧ r = ∑ c, w c * g (p c)},
      ∀ r₂ ∈ {r : ℝ | ∃ (k : ℕ) (w : Fin k → ℝ) (p : Fin k → E),
      (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧ (∀ c, p c ∈ D) ∧
      ∑ c, w c • p c = x₂ ∧ r = ∑ c, w c * g (p c)},
      c₁ * r₁ + c₂ * r₂ ≤ concOn D g (c₁ • x₁ + c₂ • x₂) := by
    rintro r₁ ⟨k₁, w₁, p₁, hw10, hw11, hp1, hsum1, rfl⟩ r₂ ⟨k₂, w₂, p₂, hw20, hw21, hp2, hsum2, rfl⟩
    let w : Fin (k₁ + k₂) → ℝ := Fin.addCases (fun i => c₁ * w₁ i) (fun j => c₂ * w₂ j)
    let p : Fin (k₁ + k₂) → E := Fin.addCases p₁ p₂
    refine le_csSup (bddAbove_concOn_of_affine hvalid _) ⟨k₁ + k₂, w, p, ?_, ?_, ?_, ?_, ?_⟩
    · intro idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simp only [w, Fin.addCases_left]; exact mul_nonneg hc₁ (hw10 i)
      · simp only [w, Fin.addCases_right]; exact mul_nonneg hc₂ (hw20 j)
    · rw [Fin.sum_univ_add]
      simp only [w, Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, hw11, hw21, mul_one]
      exact hc12
    · intro idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simp only [p, Fin.addCases_left]; exact hp1 i
      · simp only [p, Fin.addCases_right]; exact hp2 j
    · rw [Fin.sum_univ_add]
      simp only [w, p, Fin.addCases_left, Fin.addCases_right, mul_smul, ← Finset.smul_sum,
        hsum1, hsum2]
    · rw [Fin.sum_univ_add]
      simp only [w, p, Fin.addCases_left, Fin.addCases_right, mul_assoc, ← Finset.mul_sum]
  -- Pass to sSup in both arguments
  have h1 : ∀ r₂ ∈ {r : ℝ | ∃ (k : ℕ) (w : Fin k → ℝ) (p : Fin k → E),
      (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧ (∀ c, p c ∈ D) ∧
      ∑ c, w c • p c = x₂ ∧ r = ∑ c, w c * g (p c)},
      c₁ * concOn D g x₁ + c₂ * r₂ ≤ concOn D g (c₁ • x₁ + c₂ • x₂) := by
    intro r₂ hr₂
    rcases eq_or_lt_of_le hc₁ with rfl | hc1_pos
    · have := hpair _ hne1.some_mem r₂ hr₂
      simpa using this
    · have hle : concOn D g x₁ ≤ (concOn D g (c₁ • x₁ + c₂ • x₂) - c₂ * r₂) / c₁ := by
        apply csSup_le hne1
        intro r₁ hr₁
        rw [le_div_iff₀ hc1_pos]
        linarith [hpair r₁ hr₁ r₂ hr₂]
      have := (le_div_iff₀ hc1_pos).mp hle
      linarith
  rcases eq_or_lt_of_le hc₂ with rfl | hc2_pos
  · have := h1 _ hne2.some_mem
    simpa using this
  · have hle : concOn D g x₂ ≤ (concOn D g (c₁ • x₁ + c₂ • x₂) - c₁ * concOn D g x₁) / c₂ := by
      apply csSup_le hne2
      intro r₂ hr₂
      rw [le_div_iff₀ hc2_pos]
      linarith [h1 r₂ hr₂]
    have := (le_div_iff₀ hc2_pos).mp hle
    linarith

private lemma exists_sub_smul_of_mem_vectorSpan {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : Set E} (hT : Convex ℝ T) {v : E} (hv : v ∈ vectorSpan ℝ T) (hne : v ≠ 0) :
    ∃ p ∈ T, ∃ q ∈ T, ∃ ε : ℝ, 0 < ε ∧ q = p - ε • v := by
  have hmain : v = 0 ∨ ∃ p ∈ T, ∃ q ∈ T, ∃ c : ℝ, 0 < c ∧ c • (p - q) = v := by
    rw [vectorSpan_def] at hv
    refine Submodule.span_induction (p := fun w _ =>
      w = 0 ∨ ∃ p ∈ T, ∃ q ∈ T, ∃ c : ℝ, 0 < c ∧ c • (p - q) = w) ?_ ?_ ?_ ?_ hv
    · rintro x hx
      rcases Set.mem_vsub.mp hx with ⟨p, hp, q, hq, rfl⟩
      exact Or.inr ⟨p, hp, q, hq, 1, one_pos, one_smul ℝ _⟩
    · exact Or.inl rfl
    · rintro x y _ _ (rfl | ⟨p₁, hp₁, q₁, hq₁, c₁, hc₁, h1⟩) (rfl | ⟨p₂, hp₂, q₂, hq₂, c₂, hc₂, h2⟩)
      · exact Or.inl (add_zero 0)
      · exact Or.inr ⟨p₂, hp₂, q₂, hq₂, c₂, hc₂, by rw [zero_add, h2]⟩
      · exact Or.inr ⟨p₁, hp₁, q₁, hq₁, c₁, hc₁, by rw [add_zero, h1]⟩
      · have hc : 0 < c₁ + c₂ := add_pos hc₁ hc₂
        have hw1 : 0 ≤ c₁ / (c₁ + c₂) := div_nonneg hc₁.le hc.le
        have hw2 : 0 ≤ c₂ / (c₁ + c₂) := div_nonneg hc₂.le hc.le
        have hw12 : c₁ / (c₁ + c₂) + c₂ / (c₁ + c₂) = 1 := by
          rw [← add_div, div_self hc.ne']
        refine Or.inr ⟨(c₁ / (c₁ + c₂)) • p₁ + (c₂ / (c₁ + c₂)) • p₂, hT hp₁ hp₂ hw1 hw2 hw12,
          (c₁ / (c₁ + c₂)) • q₁ + (c₂ / (c₁ + c₂)) • q₂, hT hq₁ hq₂ hw1 hw2 hw12,
          c₁ + c₂, hc, ?_⟩
        rw [← h1, ← h2]
        have hsub : ((c₁ / (c₁ + c₂)) • p₁ + (c₂ / (c₁ + c₂)) • p₂) -
            ((c₁ / (c₁ + c₂)) • q₁ + (c₂ / (c₁ + c₂)) • q₂) =
            (c₁ / (c₁ + c₂)) • (p₁ - q₁) + (c₂ / (c₁ + c₂)) • (p₂ - q₂) := by
          rw [smul_sub, smul_sub]; abel
        rw [hsub, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne']
    · rintro r x _ (rfl | ⟨p, hp, q, hq, c, hc, h1⟩)
      · exact Or.inl (smul_zero r)
      · rcases lt_trichotomy r 0 with hr | rfl | hr
        · refine Or.inr ⟨q, hq, p, hp, (-r) * c, mul_pos (neg_pos.mpr hr) hc, ?_⟩
          rw [← h1, ← neg_sub, smul_neg, mul_smul, neg_smul, neg_neg]
        · exact Or.inl (zero_smul ℝ x)
        · refine Or.inr ⟨p, hp, q, hq, r * c, mul_pos hr hc, ?_⟩
          rw [← h1, mul_smul]
  rcases hmain with rfl | ⟨p, hp, q, hq, c, hc, h1⟩
  · exact (hne rfl).elim
  · refine ⟨p, hp, q, hq, c⁻¹, inv_pos.mpr hc, ?_⟩
    have : p - q = c⁻¹ • v := by rw [← h1, inv_smul_smul₀ hc.ne']
    exact eq_sub_of_add_eq' (by rw [← this]; abel)

private lemma ip_linear {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (α : (i : ι) → κ i → ℝ) :
    ∃ L : ((i : ι) → κ i → ℝ) →ₗ[ℝ] ℝ, ∀ x, L x = ip α x := by
  refine ⟨{
    toFun := ip α
    map_add' := fun x y => by
      simp only [ip, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c x => by
      simp only [ip, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring
  }, fun _ => rfl⟩

private lemma phiBarJ_bddAbove_of_continuous {d n : ℕ} (_hn : 1 ≤ n)
    (a : Fin d → Fin (n + 1) → ℝ) (φ : (Fin d → ℝ) → ℝ) (hφ : Continuous φ)
    (J : Fin d → Finset (Fin (n + 1))) (hJ : IsJTuple J)
    (αJ : (i : Fin d) → J i → ℝ) (b : ℝ)
    (hvalid : ∀ y ∈ QJ a J, concOn (QJ a J) (phiBarJ φ J) y ≤ ip αJ y + b) :
    ∀ y ∈ QJ a J, phiBarJ φ J y ≤ ip αJ y + b := by
  -- Compactness of QJ a J implies phiBarJ φ J is bounded above on QJ a J, hence phiBarJ ≤ concOn
  have hcomp : IsCompact (QJ a J) := by
    have hQJ_eq : QJ a J = Set.pi Set.univ (fun i =>
        convexHull ℝ (Set.range (fun k : J i => fun l : J i => a i (min l.1 k.1)))) := by
      ext y; simp [QJ]
    rw [hQJ_eq]
    refine isCompact_univ_pi fun i => ?_
    exact (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)
  have hcont : Continuous (phiBarJ φ J) := by
    unfold phiBarJ
    refine hφ.comp (continuous_pi fun i => ?_)
    have hfun : (fun y : (i : Fin d) → J i → ℝ =>
        if h : Fin.last n ∈ J i then y i ⟨Fin.last n, h⟩ else 0) =
        fun y => y i ⟨Fin.last n, (hJ i).2⟩ := by
      funext y; exact dif_pos (hJ i).2
    rw [hfun]
    exact (continuous_apply (⟨Fin.last n, (hJ i).2⟩ : J i)).comp (continuous_apply i)
  have hbdd_val : BddAbove (phiBarJ φ J '' QJ a J) := (hcomp.image hcont).bddAbove
  rcases hbdd_val with ⟨M, hM⟩
  intro y hy
  have hbdd_y : BddAbove {r : ℝ | ∃ (k : ℕ) (w : Fin k → ℝ) (p : Fin k → (i : Fin d) → J i → ℝ),
      (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧ (∀ c, p c ∈ QJ a J) ∧
      ∑ c, w c • p c = y ∧ r = ∑ c, w c * phiBarJ φ J (p c)} := by
    refine ⟨M, ?_⟩
    rintro r ⟨k, w, p, hw0, hw1, hp, _, rfl⟩
    calc ∑ c, w c * phiBarJ φ J (p c)
        ≤ ∑ c, w c * M := Finset.sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (hM ⟨p c, hp c, rfl⟩) (hw0 c)
      _ = M := by rw [← Finset.sum_mul, hw1, one_mul]
  exact (le_concOn hy hbdd_y).trans (hvalid y hy)

private lemma QJ_convex {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (J : Fin d → Finset (Fin (n + 1))) :
    Convex ℝ (QJ a J) := by
  intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hc12 i
  exact (convex_convexHull ℝ _) (hy₁ i) (hy₂ i) hc₁ hc₂ hc12

private lemma stdJ_mem_vectorSpan_QJ {d n : ℕ} (hn : 1 ≤ n)
    (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i))
    (J : Fin d → Finset (Fin (n + 1))) (hJ : IsJTuple J)
    (i₀ : Fin d) (j₀ : J i₀) (hj0 : j₀.1 ≠ 0) :
    (fun i (j : J i) => if i = i₀ ∧ j.1 = j₀.1 then (1 : ℝ) else 0) ∈ vectorSpan ℝ (QJ a J) := by
  classical
  have hcard_ge : 2 ≤ (J i₀).card := card_ge_two_of_isJTuple hn (J i₀) (hJ i₀).1 (hJ i₀).2
  set m := (J i₀).card - 1
  have hm : 1 ≤ m := by omega
  have hcard : (J i₀).card = m + 1 := by omega
  set e := (J i₀).orderIsoOfFin hcard
  set b : Fin (m + 1) → ℝ := fun r => a i₀ (e r).1
  have hb : StrictMono b := (ha i₀).comp (fun _ _ h => e.strictMono h)
  have he0n := orderIso_zero_last (J i₀) (hJ i₀).1 (hJ i₀).2 hcard
  -- Vertex points q_k ∈ QJ a J varying only row i₀
  let qPt : Fin (m + 1) → (i : Fin d) → J i → ℝ := fun k i l =>
    if h : i = i₀ then a i₀ (min l.1 (e k).1) else a i 0
  have hqPt_mem : ∀ k, qPt k ∈ QJ a J := by
    intro k i
    by_cases hi : i = i₀
    · subst hi
      have hfun : qPt k i = fun l : J i => a i (min l.1 (e k).1) := by ext l; simp [qPt]
      rw [hfun]
      exact subset_convexHull ℝ _ ⟨e k, rfl⟩
    · have hfun : qPt k i = fun l : J i => a i (min l.1 (⟨0, (hJ i).1⟩ : J i).1) := by
        ext l; simp [qPt, hi]
      rw [hfun]
      exact subset_convexHull ℝ _ ⟨⟨0, (hJ i).1⟩, rfl⟩
  -- Step vectors d_r = (b (r+1) - b r)⁻¹ • (qPt (r+1) - qPt r) ∈ vectorSpan ℝ (QJ a J)
  let dVec : Fin m → (i : Fin d) → J i → ℝ := fun r =>
    (b r.succ - b r.castSucc)⁻¹ • (qPt r.succ - qPt r.castSucc)
  have hdVec_mem : ∀ r : Fin m, dVec r ∈ vectorSpan ℝ (QJ a J) := fun r =>
    Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (hqPt_mem r.succ) (hqPt_mem r.castSucc))
  have hdVec_eval : ∀ (r : Fin m) (i : Fin d) (l : J i),
      dVec r i l = if i = i₀ ∧ (e r.succ).1 ≤ l.1 then 1 else 0 := by
    intro r i l
    have hda : b r.succ - b r.castSucc ≠ 0 := (sub_pos.mpr (hb Fin.castSucc_lt_succ)).ne'
    by_cases hi : i = i₀
    · subst hi
      simp only [dVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, qPt, ↓reduceDIte, true_and]
      by_cases hl : e r.succ ≤ l
      · have hl' : (e r.succ).1 ≤ l.1 := hl
        rw [if_pos hl']
        have h1 : min l.1 (e r.succ).1 = (e r.succ).1 := min_eq_right hl'
        have h2 : min l.1 (e r.castSucc).1 = (e r.castSucc).1 :=
          min_eq_right (le_trans (e.monotone Fin.castSucc_lt_succ.le) hl')
        rw [h1, h2]; exact inv_mul_cancel₀ hda
      · have hl' : ¬ (e r.succ).1 ≤ l.1 := hl
        rw [if_neg hl']
        have hl_lt : l < e r.succ := lt_of_not_ge hl
        have hle_cast : l ≤ e r.castSucc := by
          have : e.symm l < r.succ := by simpa using e.symm.strictMono hl_lt
          have hval : e.symm l ≤ r.castSucc := by
            show (e.symm l).val ≤ r.val
            exact Nat.lt_succ_iff.mp this
          simpa using e.monotone hval
        have h1 : min l.1 (e r.succ).1 = l.1 := min_eq_left hl_lt.le
        have h2 : min l.1 (e r.castSucc).1 = l.1 := min_eq_left hle_cast
        rw [h1, h2, sub_self, mul_zero]
    · simp [dVec, qPt, hi]
  set r₀ : Fin (m + 1) := e.symm j₀
  have hr₀_pos : 0 < r₀.val := by
    by_contra h
    have hr0 : r₀ = 0 := Fin.ext (by show r₀.val = (0 : Fin (m + 1)).val; simp only [Fin.val_zero]; omega)
    have : j₀.1 = 0 := by
      calc j₀.1 = (e r₀).1 := by simp [r₀]
        _ = (e 0).1 := by rw [hr0]
        _ = 0 := he0n.1
    exact hj0 this
  by_cases hrm : r₀.val < m
  · -- stdJ = dVec (r₀ - 1) - dVec r₀
    have hmem : dVec ⟨r₀.val - 1, by omega⟩ - dVec ⟨r₀.val, hrm⟩ ∈ vectorSpan ℝ (QJ a J) :=
      Submodule.sub_mem _ (hdVec_mem _) (hdVec_mem _)
    have heq : dVec ⟨r₀.val - 1, by omega⟩ - dVec ⟨r₀.val, hrm⟩ =
        (fun i (j : J i) => if i = i₀ ∧ j.1 = j₀.1 then (1 : ℝ) else 0) := by
      funext i l
      simp only [Pi.sub_apply, hdVec_eval]
      have hsucc1 : (⟨r₀.val - 1, by omega⟩ : Fin m).succ = r₀ := by ext; simp; omega
      have her0 : e r₀ = j₀ := e.apply_symm_apply j₀
      rw [hsucc1, her0]
      by_cases hi : i = i₀
      · subst hi
        simp only [true_and]
        by_cases hle1 : j₀.1 ≤ l.1
        · by_cases hle2 : (e (⟨r₀.val, hrm⟩ : Fin m).succ).1 ≤ l.1
          · have hne : l.1 ≠ j₀.1 := by
              intro heq_val
              have hl_eq : l = j₀ := Subtype.ext heq_val
              rw [hl_eq] at hle2
              have hlt : r₀ < (⟨r₀.val, hrm⟩ : Fin m).succ := by show r₀.val < r₀.val + 1; omega
              exact not_lt_of_ge hle2 (by simpa [r₀] using e.strictMono hlt)
            rw [if_pos hle1, if_pos hle2, if_neg hne]; ring
          · have hl_lt : l < e (⟨r₀.val, hrm⟩ : Fin m).succ := lt_of_not_ge hle2
            have hl_le : e.symm l ≤ r₀ := by
              have : e.symm l < (⟨r₀.val, hrm⟩ : Fin m).succ := by
                simpa using e.symm.strictMono hl_lt
              show (e.symm l).val ≤ r₀.val
              exact Nat.lt_succ_iff.mp this
            have hl_eq : l = j₀ := le_antisymm (by simpa [r₀] using e.monotone hl_le) hle1
            rw [if_pos hle1, if_neg hle2, if_pos (congrArg Subtype.val hl_eq)]; ring
        · have hle2 : ¬ (e (⟨r₀.val, hrm⟩ : Fin m).succ).1 ≤ l.1 := by
            intro h
            have hlt : j₀ < e (⟨r₀.val, hrm⟩ : Fin m).succ := by
              have : r₀ < (⟨r₀.val, hrm⟩ : Fin m).succ := by show r₀.val < r₀.val + 1; omega
              simpa [r₀] using e.strictMono this
            exact hle1 (hlt.le.trans h)
          have hne : l.1 ≠ j₀.1 := fun heq_val => hle1 (le_of_eq heq_val.symm)
          rw [if_neg hle1, if_neg hle2, if_neg hne]; ring
      · simp [hi]
    exact heq ▸ hmem
  · -- r₀ = Fin.last m, so stdJ = dVec (m - 1)
    have hmem : dVec ⟨m - 1, by omega⟩ ∈ vectorSpan ℝ (QJ a J) := hdVec_mem _
    have heq : dVec ⟨m - 1, by omega⟩ =
        (fun i (j : J i) => if i = i₀ ∧ j.1 = j₀.1 then (1 : ℝ) else 0) := by
      funext i l
      rw [hdVec_eval]
      have hsucc : (⟨m - 1, by omega⟩ : Fin m).succ = r₀ := by ext; simp; omega
      rw [hsucc, e.apply_symm_apply]
      by_cases hi : i = i₀
      · subst hi
        simp only [true_and]
        have hjlast : j₀.1 = Fin.last n := by
          have hr_last : r₀ = Fin.last m := by ext; simp; omega
          calc j₀.1 = (e r₀).1 := by simp [r₀]
            _ = (e (Fin.last m)).1 := by rw [hr_last]
            _ = Fin.last n := he0n.2
        have hiff : j₀.1 ≤ l.1 ↔ l.1 = j₀.1 := by
          constructor
          · intro h; exact le_antisymm (hjlast ▸ Fin.le_last l.1) h
          · intro h; exact le_of_eq h.symm
        simp [hiff]
      · simp [hi]
    exact heq ▸ hmem

private lemma alphaJ_interior_nonpos {d n : ℕ} (hn : 1 ≤ n)
    (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i))
    (φ : (Fin d → ℝ) → ℝ) (hφ : Continuous φ)
    (J : Fin d → Finset (Fin (n + 1))) (hJ : IsJTuple J)
    (αJ : (i : Fin d) → J i → ℝ) (b : ℝ) {ybar : (i : Fin d) → J i → ℝ}
    (hfacet : IsTightFacet (QJ a J) (concOn (QJ a J) (phiBarJ φ J))
      (fun y => ip αJ y + b) ybar) :
    ∀ i (j : J i), j.1 ≠ 0 → j.1 ≠ Fin.last n → αJ i j ≤ 0 := by
  classical
  obtain ⟨L, hL⟩ := ip_linear αJ
  have hvalid_g : ∀ y ∈ QJ a J, phiBarJ φ J y ≤ L y + b := fun y hy => by
    rw [hL]; exact phiBarJ_bddAbove_of_continuous hn a φ hφ J hJ αJ b hfacet.1 y hy
  set T := {y ∈ QJ a J | concOn (QJ a J) (phiBarJ φ J) y = ip αJ y + b}
  have hT_conv : Convex ℝ T := by
    intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hc12
    have hyD : c₁ • y₁ + c₂ • y₂ ∈ QJ a J := QJ_convex a J hy₁.1 hy₂.1 hc₁ hc₂ hc12
    refine ⟨hyD, le_antisymm (hfacet.1 _ hyD) ?_⟩
    have hge := concOn_comb_ge hvalid_g hy₁.1 hy₂.1 hc₁ hc₂ hc12
    rw [hy₁.2, hy₂.2, ← hL, ← hL] at hge
    have haff : c₁ * (L y₁ + b) + c₂ * (L y₂ + b) = L (c₁ • y₁ + c₂ • y₂) + b := by
      simp only [map_add, map_smul, smul_eq_mul]; linear_combination b * hc12
    rw [← hL]; linarith
  have hspan_eq : vectorSpan ℝ T = vectorSpan ℝ (QJ a J) :=
    Submodule.eq_of_le_of_finrank_eq
      (vectorSpan_mono ℝ (fun _ hy => hy.1)) hfacet.2.2
  intro i₀ j₀ hj0 hjn
  let v : (i : Fin d) → J i → ℝ := fun i j => if i = i₀ ∧ j.1 = j₀.1 then 1 else 0
  have hv_mem : v ∈ vectorSpan ℝ T :=
    hspan_eq ▸ stdJ_mem_vectorSpan_QJ hn a ha J hJ i₀ j₀ hj0
  have hv_ne : v ≠ 0 := by
    intro h
    have := congrFun (congrFun h i₀) j₀
    simp [v] at this
  obtain ⟨p, hpT, q, hqT, ε, hε, hq_eq⟩ := exists_sub_smul_of_mem_vectorSpan hT_conv hv_mem hv_ne
  have hagree : ∀ i (j : J i), (i ≠ i₀ ∨ j.1 ≠ j₀.1) → q i j = p i j := by
    intro i j hdisj
    rw [hq_eq]
    have hv0 : v i j = 0 := by
      dsimp [v]; rw [if_neg]; rintro ⟨rfl, hj⟩
      rcases hdisj with h | h
      · exact h rfl
      · exact h hj
    simp [hv0]
  have hle : q i₀ j₀ ≤ p i₀ j₀ := by
    rw [hq_eq]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, v, and_self, ↓reduceIte, mul_one]
    linarith
  have hmono := concOn_QJ_mono_interior hn a ha φ J hJ hpT.1 hqT.1 i₀ j₀ hj0 hjn hagree hle
    (bddAbove_concOn_of_affine hvalid_g q)
  rw [hpT.2, hqT.2, hq_eq] at hmono
  have hip_sub : ip αJ (p - ε • v) = ip αJ p - ε * αJ i₀ j₀ := by
    rw [← hL, map_sub, map_smul, smul_eq_mul, hL, hL]
    have hip_v : ip αJ v = αJ i₀ j₀ := by
      unfold ip
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · simp [v]
        · intro j _ hj; simp [v, show j.1 ≠ j₀.1 from fun h => hj (Subtype.ext h)]
        · simp
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [v, hi]
      · simp
    rw [hip_v]
  rw [hip_sub] at hmono
  nlinarith

private lemma lift_to_QJ {d n : ℕ} (hn : 1 ≤ n)
    (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i))
    (J : Fin d → Finset (Fin (n + 1))) (hJ : IsJTuple J)
    {u' : Fin d → Fin (n + 1) → ℝ} (hu' : u' ∈ P a) :
    ∃ y' ∈ QJ a J,
      (∀ i, y' i ⟨0, (hJ i).1⟩ = u' i 0) ∧
      (∀ i, y' i ⟨Fin.last n, (hJ i).2⟩ = u' i (Fin.last n)) ∧
      (∀ i (j : J i), u' i j.1 ≤ y' i j) := by
  have hex : ∀ i : Fin d, ∃ yi : J i → ℝ,
      yi ∈ convexHull ℝ (Set.range (fun k : J i => fun l : J i => a i (min l.1 k.1))) ∧
      yi ⟨0, (hJ i).1⟩ = u' i 0 ∧
      yi ⟨Fin.last n, (hJ i).2⟩ = u' i (Fin.last n) ∧
      (∀ j : J i, u' i j.1 ≤ yi j) := by
    intro i
    have hcard_ge : 2 ≤ (J i).card := card_ge_two_of_isJTuple hn (J i) (hJ i).1 (hJ i).2
    set m := (J i).card - 1
    have hm : 1 ≤ m := by omega
    have hcard : (J i).card = m + 1 := by omega
    set e := (J i).orderIsoOfFin hcard
    set b : Fin (m + 1) → ℝ := fun r => a i (e r).1
    have hb : StrictMono b := (ha i).comp (fun _ _ h => e.strictMono h)
    have he0n := orderIso_zero_last (J i) (hJ i).1 (hJ i).2 hcard
    have he0 : (e 0).1 = 0 := he0n.1
    have hen : (e (Fin.last m)).1 = Fin.last n := he0n.2
    let a1 : Fin 1 → Fin (m + 1) → ℝ := fun _ => b
    let u1 : Fin 1 → Fin (m + 1) → ℝ := fun _ r => u' i (e r).1
    have hu1 : u1 ∈ P a1 := by
      intro _ r
      have hP := hu' i (e r).1
      refine ⟨?_, ?_, hP.2.2⟩
      · change u' i (e r).1 ≤ u' i (e (Fin.last m)).1
        rw [hen]; exact hP.1
      · change a i (e 0).1 ≤ u' i (e r).1
        rw [he0]; exact hP.2.1
    have hp1 := TractableComposite.proposition_1 (le_refl 1) hm a1 (fun _ => hb) u1 hu1
    have hsQ : liftS a1 u1 ∈ Q a1 := by
      have hmem := hp1.2.2.2
      rw [hp1.2.2.1] at hmem
      exact hmem.1
    have hJ1 := Jof_isJTuple a1 u1 (fun _ => hb)
    let yi : J i → ℝ := fun j => liftS a1 u1 0 (e.symm j)
    refine ⟨yi, ?_, ?_, ?_, ?_⟩
    · rw [mem_QJ_row_iff_simplexB a i (J i) hcard]
      have hfun : (fun r => yi (e r)) = liftS a1 u1 0 := by ext r; simp [yi]
      rw [hfun]
      exact hsQ 0
    · have h0_eq : e.symm ⟨0, (hJ i).1⟩ = 0 := by
        apply e.injective; apply Subtype.ext; rw [e.apply_symm_apply]; exact he0.symm
      dsimp only [yi]; rw [h0_eq]
      classical
      have := (Finset.mem_filter.mp (hJ1 0).1).2
      change liftS a1 u1 0 0 = u' i 0
      rw [← this]; change u' i (e 0).1 = u' i 0; rw [he0]
    · have hn_eq : e.symm ⟨Fin.last n, (hJ i).2⟩ = Fin.last m := by
        apply e.injective; apply Subtype.ext; rw [e.apply_symm_apply]; exact hen.symm
      dsimp only [yi]; rw [hn_eq]
      classical
      have := (Finset.mem_filter.mp (hJ1 0).2).2
      change liftS a1 u1 0 (Fin.last m) = u' i (Fin.last n)
      rw [← this]; change u' i (e (Fin.last m)).1 = u' i (Fin.last n); rw [hen]
    · intro j
      have hle := le_liftS a1 u1 0 (e.symm j)
      simpa [yi, u1] using hle
  choose y hyQ hy0 hyn hyle using hex
  exact ⟨y, hyQ, hy0, hyn, hyle⟩

private lemma ip_padJ_eq {d n : ℕ} (J : Fin d → Finset (Fin (n + 1)))
    (αJ : (i : Fin d) → J i → ℝ) (u' : Fin d → Fin (n + 1) → ℝ) :
    ip (padJ J αJ) u' = ip αJ (restrictJ J u') := by
  unfold ip padJ restrictJ
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.univ_eq_attach]
  have h1 : ∑ j ∈ (J i).attach, αJ i j * u' i j.1 =
      ∑ j ∈ J i, (if h : j ∈ J i then αJ i ⟨j, h⟩ else 0) * u' i j := by
    rw [← Finset.sum_attach (J i) (fun j => (if h : j ∈ J i then αJ i ⟨j, h⟩ else 0) * u' i j)]
    refine Finset.sum_congr rfl fun j _ => by simp [j.2]
  rw [h1]
  symm
  exact Finset.sum_subset (Finset.subset_univ (J i)) fun j _ hj => by simp [hj]

private lemma Q_subset_P {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i)) :
    Q a ⊆ P a := by
  intro s hs i j
  have hsi := hs i
  rw [mem_convexHull_range_iff] at hsi
  rcases hsi with ⟨w, hw0, hw1, hsum⟩
  have hcoord : ∀ l, s i l = ∑ k, w k * a i (min l k) := fun l => by
    have := congrFun hsum l
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vtx] using this.symm
  rw [hcoord j, hcoord (Fin.last n)]
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hw0 k)
    exact (ha i).monotone (min_le_min_right k (Fin.le_last j))
  · calc a i 0 = (∑ k, w k) * a i 0 := by rw [hw1, one_mul]
      _ = ∑ k, w k * a i 0 := Finset.sum_mul ..
      _ ≤ ∑ k, w k * a i (min j k) := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left ((ha i).monotone (Fin.zero_le _)) (hw0 k)
  · calc ∑ k, w k * a i (min j k)
        ≤ ∑ k, w k * a i j := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left ((ha i).monotone (min_le_left j k)) (hw0 k)
      _ = a i j := by rw [← Finset.sum_mul, hw1, one_mul]

private lemma FJ_subset_Q {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (J : Fin d → Finset (Fin (n + 1))) :
    FJ a J ⊆ Q a := by
  intro s hs i
  have hsub : vtx a i '' (J i : Set (Fin (n + 1))) ⊆ Set.range (vtx a i) := by
    rintro _ ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
  exact convexHull_mono hsub (hs i)

private lemma concOn_FJ_le_concOn_P_of_le {d n : ℕ}
    (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i))
    (φ : (Fin d → ℝ) → ℝ) (J : Fin d → Finset (Fin (n + 1)))
    {sbar w : Fin d → Fin (n + 1) → ℝ}
    (hsbar : sbar ∈ FJ a J) (hw : w ∈ P a)
    (hle : ∀ i j, w i j ≤ sbar i j)
    (hlast : ∀ i, w i (Fin.last n) = sbar i (Fin.last n))
    (hbddP : BddAbove {r : ℝ | ∃ (k : ℕ) (lam : Fin k → ℝ) (p : Fin k → Fin d → Fin (n + 1) → ℝ),
      (∀ c, 0 ≤ lam c) ∧ ∑ c, lam c = 1 ∧ (∀ c, p c ∈ P a) ∧
      ∑ c, lam c • p c = w ∧ r = ∑ c, lam c * phiBar φ (p c)}) :
    concOn (FJ a J) (phiBar φ) sbar ≤ concOn (P a) (phiBar φ) w := by
  unfold concOn
  apply csSup_le
  · exact ⟨phiBar φ sbar, 1, fun _ => 1, fun _ => sbar,
      fun _ => by norm_num, by simp, fun _ => hsbar, by simp, by simp⟩
  · rintro r ⟨k, lam, s, hlam0, hlam1, hsF, hsum, rfl⟩
    let p : Fin k → Fin d → Fin (n + 1) → ℝ := fun c i j =>
      if sbar i j = a i 0 then s c i j
      else a i 0 + ((w i j - a i 0) / (sbar i j - a i 0)) * (s c i j - a i 0)
    refine le_csSup hbddP ⟨k, lam, p, hlam0, hlam1, ?_, ?_, ?_⟩
    · intro c i j
      have hsP : s c ∈ P a := Q_subset_P a ha (FJ_subset_Q a J (hsF c))
      have hsc := hsP i j
      have hp_last : p c i (Fin.last n) = s c i (Fin.last n) := by
        dsimp only [p]
        split_ifs with heq
        · rfl
        · rw [hlast i, div_self (sub_ne_zero.mpr heq)]; ring
      have hp_bounds : a i 0 ≤ p c i j ∧ p c i j ≤ s c i j := by
        dsimp only [p]
        split_ifs with heq
        · exact ⟨hsc.2.1, le_refl _⟩
        · have hsbarP : sbar ∈ P a := Q_subset_P a ha (FJ_subset_Q a J hsbar)
          have hpos : 0 < sbar i j - a i 0 :=
            lt_of_le_of_ne (sub_nonneg.mpr (hsbarP i j).2.1) (Ne.symm (sub_ne_zero.mpr heq))
          have ht0 : 0 ≤ (w i j - a i 0) / (sbar i j - a i 0) :=
            div_nonneg (sub_nonneg.mpr (hw i j).2.1) hpos.le
          have ht1 : (w i j - a i 0) / (sbar i j - a i 0) ≤ 1 :=
            (div_le_one hpos).mpr (sub_le_sub_right (hle i j) _)
          have hsc0 : 0 ≤ s c i j - a i 0 := sub_nonneg.mpr hsc.2.1
          constructor <;> nlinarith
      rw [hp_last]
      exact ⟨hp_bounds.2.trans hsc.1, hp_bounds.1, hp_bounds.2.trans hsc.2.2⟩
    · funext i j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hsum_ij : ∑ c, lam c * s c i j = sbar i j := by
        have := congrFun (congrFun hsum i) j
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      dsimp only [p]
      split_ifs with heq
      · rw [hsum_ij, heq]
        have h1 := (hw i j).2.1
        have h2 := hle i j
        linarith
      · set t := (w i j - a i 0) / (sbar i j - a i 0)
        calc ∑ c, lam c * (a i 0 + t * (s c i j - a i 0))
            = (∑ c, lam c) * (a i 0 - t * a i 0) + t * (∑ c, lam c * s c i j) := by
              simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun c _ => ?_; ring
          _ = a i 0 + t * (sbar i j - a i 0) := by rw [hlam1, hsum_ij]; ring
          _ = w i j := by
              dsimp [t]; field_simp [sub_ne_zero.mpr heq]; ring
    · refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      unfold phiBar
      congr 1
      funext i
      dsimp only [p]
      split_ifs with heq
      · rfl
      · rw [hlast i, div_self (sub_ne_zero.mpr heq)]; ring

private noncomputable def AmapJLinear {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (J : Fin d → Finset (Fin (n + 1))) :
    ((i : Fin d) → J i → ℝ) →ₗ[ℝ] (Fin d → Fin (n + 1) → ℝ) where
  toFun := AmapJ a J
  map_add' y₁ y₂ := by
    funext i j
    unfold AmapJ gammaJ padJ
    by_cases h : j ∈ J i
    · simp [h]
    · simp only [if_neg h, Pi.add_apply]
      split_ifs <;> ring
  map_smul' c y := by
    funext i j
    unfold AmapJ gammaJ padJ
    by_cases h : j ∈ J i
    · simp [h]
    · simp only [if_neg h, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> ring

private lemma vectorSpan_map_le {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (S : Set E) :
    (vectorSpan ℝ S).map L ≤ vectorSpan ℝ (L '' S) := by
  rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  show L (x - y) ∈ vectorSpan ℝ (L '' S)
  rw [map_sub]
  exact vsub_mem_vectorSpan ℝ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

private lemma restrictJ_mem_FJ_to_QJ {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (J : Fin d → Finset (Fin (n + 1))) {s : Fin d → Fin (n + 1) → ℝ} (hs : s ∈ FJ a J) :
    restrictJ J s ∈ QJ a J := by
  intro i
  let R : (Fin (n + 1) → ℝ) →ₗ[ℝ] (J i → ℝ) :=
    { toFun := fun v j => v j.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hmem : R (s i) ∈ R '' convexHull ℝ (vtx a i '' (J i : Set (Fin (n + 1)))) := ⟨s i, hs i, rfl⟩
  rw [LinearMap.image_convexHull] at hmem
  have himg : R '' (vtx a i '' (J i : Set (Fin (n + 1)))) =
      Set.range (fun k : J i => fun l : J i => a i (min l.1 k.1)) := by
    ext y
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨vtx a i k.1, ⟨k.1, k.2, rfl⟩, rfl⟩
  rw [himg] at hmem
  exact hmem

end Prop2Helpers

theorem solution :
    ∃ C : ℕ, ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n → ∀ a : Fin d → Fin (n + 1) → ℝ, (∀ i, StrictMono (a i)) →
      ∀ φ : (Fin d → ℝ) → ℝ, Continuous φ →
      IsPolyhedralOn (Q a) (concOn (Q a) (phiBar φ)) →
      ∀ u ∈ P a,
        ((liftProg a u).run 0).2 ≤ C * d * n ∧
        ((liftProg a u).run 0).1 = liftS a u ∧
        liftS a u ∈ FJ a (Jof a u) ∧
        restrictJ (Jof a u) (liftS a u) ∈ QJ a (Jof a u) ∧
        ∀ (αJ : (i : Fin d) → Jof a u i → ℝ) (b : ℝ),
          IsTightFacet (QJ a (Jof a u)) (concOn (QJ a (Jof a u)) (phiBarJ φ (Jof a u)))
              (fun y => ip αJ y + b) (restrictJ (Jof a u) (liftS a u)) →
            IsTightFacet (P a) (concOn (P a) (phiBar φ))
              (fun u' => ip (padJ (Jof a u) αJ) u' + b) u := by
  refine ⟨51, ?_⟩
  intro d n hd hn a ha φ hφ hpoly u hu
  have hprog := Prop2Helpers.liftProg_spec hn a u ha
  have hp1 := TractableComposite.proposition_1 hd hn a ha u hu
  set sbar := liftS a u
  set J := Jof a u
  have hJ : IsJTuple J := Prop2Helpers.Jof_isJTuple a u ha
  have hsbar_FJ : sbar ∈ FJ a J := hp1.2.2.2
  have hybar_QJ : restrictJ J sbar ∈ QJ a J := Prop2Helpers.restrictJ_mem_FJ_to_QJ a J hsbar_FJ
  refine ⟨hprog.1, hprog.2, hsbar_FJ, hybar_QJ, ?_⟩
  intro αJ b hfacet
  classical
  have hαJ_le0 := Prop2Helpers.alphaJ_interior_nonpos hn a ha φ hφ J hJ αJ b hfacet
  set α := padJ J αJ
  obtain ⟨Lα, hLα⟩ := Prop2Helpers.ip_linear α
  obtain ⟨LαJ, hLαJ⟩ := Prop2Helpers.ip_linear αJ
  have hvalid_QJ_g : ∀ y ∈ QJ a J, phiBarJ φ J y ≤ LαJ y + b := fun y hy => by
    rw [hLαJ]
    exact Prop2Helpers.phiBarJ_bddAbove_of_continuous hn a φ hφ J hJ αJ b hfacet.1 y hy
  -- Step 1: Validity on P a
  have hvalid_P_g : ∀ u' ∈ P a, phiBar φ u' ≤ Lα u' + b := by
    intro u' hu'
    obtain ⟨y', hy'Q, hy'0, hy'n, hy'ge⟩ := Prop2Helpers.lift_to_QJ hn a ha J hJ hu'
    have hphi_eq : phiBar φ u' = phiBarJ φ J y' := by
      unfold phiBar phiBarJ; congr 1; funext i
      rw [dif_pos (hJ i).2, hy'n i]
    have hip_le : ip αJ y' ≤ ip αJ (restrictJ J u') := by
      unfold ip restrictJ
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hj0 : j.1 = 0
      · have hj_eq : j = ⟨0, (hJ i).1⟩ := Subtype.ext hj0
        rw [hj_eq, hy'0 i]
      · by_cases hjn : j.1 = Fin.last n
        · have hj_eq : j = ⟨Fin.last n, (hJ i).2⟩ := Subtype.ext hjn
          rw [hj_eq, hy'n i]
        · exact mul_le_mul_of_nonpos_left (hy'ge i j) (hαJ_le0 i j hj0 hjn)
    rw [hphi_eq, hLα, Prop2Helpers.ip_padJ_eq]
    have h1 := hvalid_QJ_g y' hy'Q
    rw [hLαJ] at h1
    linarith
  have hvalid_P : ∀ u' ∈ P a, concOn (P a) (phiBar φ) u' ≤ ip α u' + b := fun u' hu' => by
    rw [← hLα]; exact Prop2Helpers.concOn_le_affine hvalid_P_g hu'
  -- Step 2: Apply Lemma 3
  have hvalid_Q : ∀ s ∈ Q a, concOn (Q a) (phiBar φ) s ≤ ip α s + b := by
    intro s hs
    have hsP : s ∈ P a := Prop2Helpers.Q_subset_P a ha hs
    have hle : concOn (Q a) (phiBar φ) s ≤ concOn (P a) (phiBar φ) s := by
      unfold concOn
      apply csSup_le
      · exact ⟨phiBar φ s, 1, fun _ => 1, fun _ => s, fun _ => by norm_num, by simp,
          fun _ => hs, by simp, by simp⟩
      · rintro r ⟨k, w, p, hw0, hw1, hpQ, hsum, rfl⟩
        exact le_csSup (Prop2Helpers.bddAbove_concOn_of_affine hvalid_P_g s)
          ⟨k, w, p, hw0, hw1, fun c => Prop2Helpers.Q_subset_P a ha (hpQ c), hsum, rfl⟩
    exact hle.trans (hvalid_P s hsP)
  have hα_off : ∀ i j, j ∉ J i → α i j = 0 := fun i j hj => by simp [α, padJ, hj]
  have hlem3 := TractableComposite.lemma_3 hd hn a ha φ hφ hpoly J hJ
  have hlem3_img := (hlem3.2 α b hvalid_Q hα_off).1
  have hrestrict_α : restrictJ J α = αJ := by
    funext i j; simp [restrictJ, α, padJ, j.2]
  rw [hrestrict_α] at hlem3_img
  -- Step 3: Tightness at u and at sbar
  have hsbar_eq_u_on_J : ∀ i (j : J i), sbar i j.1 = u i j.1 := fun i j =>
    ((Finset.mem_filter.mp j.2).2).symm
  have hsbar_last : ∀ i, u i (Fin.last n) = sbar i (Fin.last n) := fun i =>
    (hsbar_eq_u_on_J i ⟨Fin.last n, (hJ i).2⟩).symm
  have hip_u_eq_sbar : ip α u = ip αJ (restrictJ J sbar) := by
    rw [Prop2Helpers.ip_padJ_eq]
    unfold ip restrictJ
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsbar_eq_u_on_J i j]
  have hsbar_conc_FJ : concOn (FJ a J) (phiBar φ) sbar = ip αJ (restrictJ J sbar) + b := by
    rw [hlem3.1 sbar hsbar_FJ, hfacet.2.1.2]
  have hu_tight : concOn (P a) (phiBar φ) u = ip α u + b := by
    apply le_antisymm (hvalid_P u hu)
    have hge := Prop2Helpers.concOn_FJ_le_concOn_P_of_le a ha φ J hsbar_FJ hu
      (fun i j => Prop2Helpers.le_liftS a u i j) hsbar_last
      (Prop2Helpers.bddAbove_concOn_of_affine hvalid_P_g u)
    rw [hsbar_conc_FJ, ← hip_u_eq_sbar] at hge
    exact hge
  -- Step 4: Full dimensionality of T_P
  set T_P := {u' ∈ P a | concOn (P a) (phiBar φ) u' = ip α u' + b}
  set T_FJ := {s ∈ FJ a J | concOn (FJ a J) (phiBar φ) s = ip α s + b}
  set T_QJ := {y ∈ QJ a J | concOn (QJ a J) (phiBarJ φ J) y = ip αJ y + b}
  have hTFJ_sub_TP : T_FJ ⊆ T_P := by
    intro s hs
    have hsP : s ∈ P a := Prop2Helpers.Q_subset_P a ha (Prop2Helpers.FJ_subset_Q a J hs.1)
    refine ⟨hsP, le_antisymm (hvalid_P s hsP) ?_⟩
    have hge : concOn (FJ a J) (phiBar φ) s ≤ concOn (P a) (phiBar φ) s := by
      unfold concOn
      apply csSup_le
      · exact ⟨phiBar φ s, 1, fun _ => 1, fun _ => s, fun _ => by norm_num, by simp,
          fun _ => hs.1, by simp, by simp⟩
      · rintro r ⟨k, w, p, hw0, hw1, hpF, hsum, rfl⟩
        exact le_csSup (Prop2Helpers.bddAbove_concOn_of_affine hvalid_P_g s)
          ⟨k, w, p, hw0, hw1,
            fun c => Prop2Helpers.Q_subset_P a ha (Prop2Helpers.FJ_subset_Q a J (hpF c)),
            hsum, rfl⟩
    linarith [hs.2]
  have hsbar_mem_TP : sbar ∈ T_P := by
    apply hTFJ_sub_TP
    refine ⟨hsbar_FJ, ?_⟩
    rw [hsbar_conc_FJ, Prop2Helpers.ip_padJ_eq]
  -- Coordinate unit vectors e_{i, j} for j ∉ J i lie in vectorSpan ℝ T_P
  have he_off_mem : ∀ (i₀ : Fin d) (j₀ : Fin (n + 1)), j₀ ∉ J i₀ →
      (fun i j => if i = i₀ ∧ j = j₀ then (1 : ℝ) else 0) ∈ vectorSpan ℝ T_P := by
    intro i₀ j₀ hj₀
    have hj0_ne_n : j₀ ≠ Fin.last n := fun h => hj₀ (h ▸ (hJ i₀).2)
    have hu_lt_sbar : u i₀ j₀ < sbar i₀ j₀ := by
      refine lt_of_le_of_ne (Prop2Helpers.le_liftS a u i₀ j₀) ?_
      intro heq
      exact hj₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, heq⟩)
    let w : Fin d → Fin (n + 1) → ℝ :=
      Function.update sbar i₀ (Function.update (sbar i₀) j₀ (u i₀ j₀))
    have hsbarP : sbar ∈ P a := Prop2Helpers.Q_subset_P a ha (Prop2Helpers.FJ_subset_Q a J hsbar_FJ)
    have hw_last : ∀ i, w i (Fin.last n) = sbar i (Fin.last n) := by
      intro i
      by_cases hi : i = i₀
      · subst hi; simp [w, Function.update_of_ne hj0_ne_n.symm]
      · simp [w, Function.update_of_ne hi]
    have hw_le : ∀ i j, w i j ≤ sbar i j := by
      intro i j
      by_cases hi : i = i₀
      · subst hi
        by_cases hj : j = j₀
        · subst hj; simp [w, hu_lt_sbar.le]
        · simp [w, Function.update_of_ne hj]
      · simp [w, Function.update_of_ne hi]
    have hwP : w ∈ P a := by
      intro i j
      rw [hw_last i]
      by_cases hi : i = i₀
      · subst hi
        by_cases hj : j = j₀
        · subst hj
          simp only [w, Function.update_self]
          exact ⟨hu_lt_sbar.le.trans (hsbarP i j).1, (hu i j).2.1, (hu i j).2.2⟩
        · simp only [w, Function.update_self, Function.update_of_ne hj]
          exact hsbarP i j
      · simp only [w, Function.update_of_ne hi]
        exact hsbarP i j
    have hip_w : ip α w = ip α sbar := by
      unfold ip
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : i = i₀
      · subst hi
        by_cases hj : j = j₀
        · subst hj; simp [hα_off i j hj₀]
        · simp [w, Function.update_of_ne hj]
      · simp [w, Function.update_of_ne hi]
    have hw_mem_TP : w ∈ T_P := by
      refine ⟨hwP, le_antisymm (hvalid_P w hwP) ?_⟩
      have hge := Prop2Helpers.concOn_FJ_le_concOn_P_of_le a ha φ J hsbar_FJ hwP hw_le hw_last
        (Prop2Helpers.bddAbove_concOn_of_affine hvalid_P_g w)
      rw [hsbar_conc_FJ, ← Prop2Helpers.ip_padJ_eq, ← hip_w] at hge
      exact hge
    have hdiff_mem : sbar - w ∈ vectorSpan ℝ T_P :=
      vsub_mem_vectorSpan ℝ hsbar_mem_TP hw_mem_TP
    have hpos : 0 < sbar i₀ j₀ - u i₀ j₀ := sub_pos.mpr hu_lt_sbar
    have hsmul_mem : (sbar i₀ j₀ - u i₀ j₀)⁻¹ • (sbar - w) ∈ vectorSpan ℝ T_P :=
      Submodule.smul_mem _ _ hdiff_mem
    have heq : (sbar i₀ j₀ - u i₀ j₀)⁻¹ • (sbar - w) =
        (fun i j => if i = i₀ ∧ j = j₀ then (1 : ℝ) else 0) := by
      funext i j
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      by_cases hi : i = i₀
      · subst hi
        by_cases hj : j = j₀
        · subst hj
          simp [w, inv_mul_cancel₀ hpos.ne']
        · simp [w, hj]
      · simp [w, hi]
    exact heq ▸ hsmul_mem
  -- Show vectorSpan ℝ (P a) ≤ vectorSpan ℝ T_P
  have hspan_TQJ : vectorSpan ℝ T_QJ = vectorSpan ℝ (QJ a J) :=
    Submodule.eq_of_le_of_finrank_eq
      (vectorSpan_mono ℝ (fun _ hy => hy.1)) hfacet.2.2
  have hspan_le : vectorSpan ℝ (P a) ≤ vectorSpan ℝ T_P := by
    intro v hv
    -- First, v i 0 = 0 for all i
    have hv0 : ∀ i, v i 0 = 0 := by
      intro i
      let eval0 : (Fin d → Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x => x i 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hker : vectorSpan ℝ (P a) ≤ LinearMap.ker eval0 := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        show x i 0 - y i 0 = 0
        have hx0 : x i 0 = a i 0 := le_antisymm (hx i 0).2.2 (hx i 0).2.1
        have hy0 : y i 0 = a i 0 := le_antisymm (hy i 0).2.2 (hy i 0).2.1
        linarith
      exact hker hv
    -- Hence restrictJ J v ∈ vectorSpan ℝ (QJ a J) = vectorSpan ℝ T_QJ
    have hvJ_mem : restrictJ J v ∈ vectorSpan ℝ T_QJ := by
      rw [hspan_TQJ]
      have hdecomp : restrictJ J v =
          ∑ i : Fin d, ∑ j : J i,
            (if j.1 = 0 then (0 : ℝ) else v i j.1) •
              (fun i' (j' : J i') => if i' = i ∧ j'.1 = j.1 then (1 : ℝ) else 0) := by
        funext i j
        simp only [restrictJ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · by_cases hj0 : j.1 = 0
            · simp [hj0, hv0 i]
            · simp [hj0]
          · intro j' _ hj'; simp [show j.1 ≠ j'.1 from fun h => hj' (Subtype.ext h.symm)]
          · simp
        · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ => by simp [hi'.symm]
        · simp
      rw [hdecomp]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
      by_cases hj0 : j.1 = 0
      · simp [hj0]
      · simp only [if_neg hj0]
        exact Submodule.smul_mem _ _ (Prop2Helpers.stdJ_mem_vectorSpan_QJ hn a ha J hJ i j hj0)
    -- Therefore AmapJ a J (restrictJ J v) ∈ vectorSpan ℝ T_P
    let Alin := Prop2Helpers.AmapJLinear a J
    have hAv_mem : Alin (restrictJ J v) ∈ vectorSpan ℝ T_P := by
      have h1 : Alin (restrictJ J v) ∈ (vectorSpan ℝ T_QJ).map Alin := ⟨restrictJ J v, hvJ_mem, rfl⟩
      have h2 := Prop2Helpers.vectorSpan_map_le Alin T_QJ h1
      have himg_eq : Alin '' T_QJ = T_FJ := hlem3_img
      rw [himg_eq] at h2
      exact vectorSpan_mono ℝ hTFJ_sub_TP h2
    -- And v - Alin (restrictJ J v) is supported on {(i, j) | j ∉ J i}
    have hrem_mem : v - Alin (restrictJ J v) ∈ vectorSpan ℝ T_P := by
      have hdecomp : v - Alin (restrictJ J v) =
          ∑ i : Fin d, ∑ j : Fin (n + 1),
            (if j ∈ J i then (0 : ℝ) else v i j - Alin (restrictJ J v) i j) •
              (fun i' j' => if i' = i ∧ j' = j then (1 : ℝ) else 0) := by
        funext i j
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · by_cases hj : j ∈ J i
            · simp only [if_pos hj, zero_mul]
              have hAv_eq : Alin (restrictJ J v) i j = v i j := by
                simp [Alin, Prop2Helpers.AmapJLinear, AmapJ, gammaJ, padJ, restrictJ, hj]
              linarith
            · simp [hj]
          · intro j' _ hj'; simp [hj'.symm]
          · simp
        · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ => by simp [hi'.symm]
        · simp
      rw [hdecomp]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : j ∈ J i
      · simp [hj]
      · simp only [if_neg hj]
        exact Submodule.smul_mem _ _ (he_off_mem i j hj)
    have hsum : Alin (restrictJ J v) + (v - Alin (restrictJ J v)) = v := add_sub_cancel _ _
    rw [← hsum]
    exact Submodule.add_mem _ hAv_mem hrem_mem
  have hspan_eq : vectorSpan ℝ T_P = vectorSpan ℝ (P a) :=
    le_antisymm (vectorSpan_mono ℝ (fun _ hu' => hu'.1)) hspan_le
  exact ⟨hvalid_P, ⟨hu, hu_tight⟩,
    congrArg (fun S : Submodule ℝ (Fin d → Fin (n + 1) → ℝ) => Module.finrank ℝ S) hspan_eq⟩
