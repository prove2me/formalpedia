-- Prove2me | Definitions.hex_0f.hex_ed.Def_CCT_SPC_U21
-- name    : CCT_SPC_U21
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:49:15.334268+00:00
-- url     : https://prove2.me/theorems/0fed523b-663f-4408-ab91-0378544ef921
-- title:
--   Schedule-and-packing word program, support unit 21
-- statement:
--   Support unit 21 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPN2`, `SPN3`, `SPN4`.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_48.hex_cc.Def_CCT_SPB_U0

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPN

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

theorem spn_real (ℓ C d g k n a c D : ℝ) (hℓ : 1 ≤ ℓ) (hC : 0 ≤ C) (hd : 1 ≤ d) (hg : 1 ≤ g)
    (hdg : d ≤ 3 * g) (hn : 0 < n) (hk : 0 ≤ k) (hkg : k * g ≤ (C * ℓ + 1) * n)
    (ha3 : 3 ≤ a) (ha : a ≤ 6 * ℓ) (hc0 : 0 ≤ c) (hc : c + 2 ≤ 5 * ℓ)
    (hD : D = 3 * d * (4 * d * a)) :
    1 + (c + 2) * (3 + (4 * D + 6) * k / n) ≤ d * (5000 * (C + 1) * ℓ ^ 3) := by
  have hCl0 : 0 ≤ C * ℓ + 1 := by positivity
  have hdk : d * k ≤ 3 * (C * ℓ + 1) * n := by
    have h1 : d * k ≤ 3 * g * k := mul_le_mul_of_nonneg_right hdg hk
    nlinarith
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have h4D : 4 * D + 6 ≤ 54 * d ^ 2 * a := by
    rw [hD]
    have : 1 ≤ d ^ 2 * a := by nlinarith
    nlinarith
  have hT : (4 * D + 6) * k / n ≤ 162 * a * d * (C * ℓ + 1) := by
    rw [div_le_iff₀ hn]
    calc (4 * D + 6) * k ≤ 54 * d ^ 2 * a * k := mul_le_mul_of_nonneg_right h4D hk
      _ = 54 * a * d * (d * k) := by ring
      _ ≤ 54 * a * d * (3 * (C * ℓ + 1) * n) := by
          apply mul_le_mul_of_nonneg_left hdk; positivity
      _ = 162 * a * d * (C * ℓ + 1) * n := by ring
  have hCl : C * ℓ + 1 ≤ (C + 1) * ℓ := by nlinarith
  have hT2 : (4 * D + 6) * k / n ≤ 972 * ((C + 1) * d * ℓ ^ 2) := by
    have : 162 * a * d * (C * ℓ + 1) ≤ 162 * (6 * ℓ) * d * ((C + 1) * ℓ) := by
      apply mul_le_mul _ hCl hCl0 (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      linarith
    have : 162 * (6 * ℓ) * d * ((C + 1) * ℓ) = 972 * ((C + 1) * d * ℓ ^ 2) := by ring
    linarith
  have hX : 1 ≤ (C + 1) * d * ℓ ^ 2 := by
    have h1 : 1 ≤ ℓ ^ 2 := one_le_pow₀ hℓ
    have h2 : 1 ≤ (C + 1) * d := by nlinarith
    nlinarith
  have hT0 : 0 ≤ (4 * D + 6) * k / n := by positivity
  have h3 : 3 + (4 * D + 6) * k / n ≤ 975 * ((C + 1) * d * ℓ ^ 2) := by linarith
  have h4 : (c + 2) * (3 + (4 * D + 6) * k / n) ≤ 5 * ℓ * (975 * ((C + 1) * d * ℓ ^ 2)) :=
    mul_le_mul hc h3 (by positivity) (by positivity)
  have h5 : 1 ≤ (C + 1) * d * ℓ ^ 3 := by
    have : (C + 1) * d * ℓ ^ 3 = ((C + 1) * d * ℓ ^ 2) * ℓ := by ring
    rw [this]; nlinarith
  have e1 : 5 * ℓ * (975 * ((C + 1) * d * ℓ ^ 2)) = 4875 * ((C + 1) * d * ℓ ^ 3) := by ring
  have e2 : d * (5000 * (C + 1) * ℓ ^ 3) = 5000 * ((C + 1) * d * ℓ ^ 3) := by ring
  rw [e2]; linarith

end ChenCapacityTerminals.Exact.SP.SPN


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPN

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

noncomputable def spnJ (Tf : ℕ → Finset ℕ) (Gp : IntegerInput) (r : ℕ) (A : Finset ℕ) (d : ℕ) :
    Finset ℕ :=
  if 1 < max 1 (d / 2) then Tf (max 1 (d / 2)) ∩ regionS Gp.n r A else regionS Gp.n r A

def spnBt (O : IntegerQuery → IntegerAnswer) (Gp : IntegerInput) (r : ℕ) (A : Finset ℕ) (L : ℕ)
    (J : Finset ℕ) : List IntegerQuery × List (ℕ × List ℕ) :=
  if listOf Gp.n J = [] then ([], []) else
    batchGo O (2 * L) Gp.n (msz Gp) ((listOf Gp.n J).length + 1) [bRoot Gp r A (listOf Gp.n J)]

theorem spn_unfold (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → Finset ℕ) (Gp : IntegerInput)
    (r L f d : ℕ) (A : Finset ℕ) (hR : regionS Gp.n r A ≠ ∅) (hT : testPass O Gp r A d L) :
    stageGo O Tf Gp r L (f + 1) d A = SOut.app ⟨testQ Gp r A d L :: (spnBt O Gp r A L (spnJ Tf Gp r A d)).1,
      (spnBt O Gp r A L (spnJ Tf Gp r A d)).2, 1,
      if 1 < max 1 (d / 2) then [(L, max 1 (d / 2))] else []⟩
      (if 1 < max 1 (d / 2) then stageGo O Tf Gp r L f (max 1 (d / 2)) (A ∪ spnJ Tf Gp r A d)
       else SOut.nil) := by
  rw [stageGo, if_neg hR, if_neg (not_not.mpr hT)]
  rfl

theorem spn_bt_bound (h1 : TestSound) (h6 : BatchCount) {C : ℝ} (hC : 0 < C)
    (O : IntegerQuery → IntegerAnswer) (Gp : IntegerInput) (r L : ℕ) (hO : LawfulWordOracle O)
    (hGp : GpOK Gp r) (hn2 : 2 ≤ Gp.n) (hL : 1 ≤ L) (A : Finset ℕ) (d : ℕ) (hd1 : 1 ≤ d)
    (hR : regionS Gp.n r A ≠ ∅) (hT : testPass O Gp r A d L)
    (J : Finset ℕ) (hJ : J ⊆ regionS Gp.n r A) (g : ℕ) (hg1 : 1 ≤ g) (hdg : d ≤ 3 * g)
    (hk : ((listOf Gp.n J).length : ℝ) * g ≤
      (C * Real.log (2 + (msz Gp : ℝ)) + 1) * Gp.n) :
    ((spnBt O Gp r A L J).1.length : ℝ) + 1 ≤
      d * (5000 * (C + 1) * Real.log (2 + (msz Gp : ℝ)) ^ 3) := by
  have hMn : Gp.n ≤ msz Gp := by unfold msz; omega
  have hℓ := spn_log_ge_one (msz Gp) (by omega)
  set ℓ := Real.log (2 + (msz Gp : ℝ)) with hℓdef
  have hcl := spn_ceilLog_le (msz Gp) Gp.n (by omega) hMn
  rw [← hℓdef] at hcl
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hg1' : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hdg' : (d : ℝ) ≤ 3 * g := by exact_mod_cast hdg
  have hn0 : (0 : ℝ) < Gp.n := by exact_mod_cast (show 0 < Gp.n by omega)
  have hcl0 : (0 : ℝ) ≤ ceilLog₂ Gp.n := Nat.cast_nonneg _
  have hDeq : ((testD Gp.n d : ℕ) : ℝ) = 3 * d * (4 * d * (3 + (ceilLog₂ Gp.n : ℝ))) := by
    unfold testD terminalCoefficient; push_cast; ring
  unfold spnBt
  split_ifs with hE
  · simp only [List.length_nil, Nat.cast_zero, zero_add]
    have := spn_real ℓ C d g 0 Gp.n (3 + ceilLog₂ Gp.n) 0 (testD Gp.n d) hℓ hC.le hd1' hg1' hdg' hn0
      le_rfl (by simp only [zero_mul]; positivity) (by linarith) (by linarith) le_rfl (by linarith) hDeq
    have h0 : (0 : ℝ) ≤ (0 + 2) * (3 + (4 * (testD Gp.n d : ℝ) + 6) * 0 / Gp.n) := by
      simp only [mul_zero, zero_div, add_zero]; norm_num
    linarith
  · have hJne : J.Nonempty := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hE
      simp only [listOf, List.mem_filter, decide_eq_true_eq] at hx
      exact ⟨x, hx.2⟩
    have hD1 : 1 ≤ testD Gp.n d := by
      unfold testD terminalCoefficient
      have : 1 ≤ 3 * d := by omega
      have : 1 ≤ 4 * d * (3 + ceilLog₂ Gp.n) := by
        have : 1 ≤ 4 * d := by omega
        exact le_trans this (Nat.le_mul_of_pos_right _ (by omega))
      exact le_trans (by omega) (Nat.mul_le_mul (show 1 ≤ 3 * d by omega) this)
    have hH : BatchHyp O Gp r A (listOf Gp.n J) L (testD Gp.n d) :=
      ⟨hO, hGp, hL, hD1, ⟨J, hJne, hJ, rfl⟩, h1 O Gp r A d L hO hGp hd1 hL hR hT⟩
    have hb := h6 O Gp r A (listOf Gp.n J) L (testD Gp.n d) hH
    have hkn : (listOf Gp.n J).length ≤ msz Gp := le_trans (spn_listOf_len_le _ _) hMn
    have hc := spn_clog_le (msz Gp) _ hkn
    rw [← hℓdef] at hc
    have := spn_real ℓ C d g ((listOf Gp.n J).length) Gp.n (3 + ceilLog₂ Gp.n)
      (Nat.clog 2 (listOf Gp.n J).length) (testD Gp.n d) hℓ hC.le hd1' hg1' hdg' hn0
      (Nat.cast_nonneg _) hk (by linarith) (by linarith) (Nat.cast_nonneg _) (by linarith) hDeq
    have e : (batchRes O Gp r A (listOf Gp.n J) L).1 =
      (batchGo O (2 * L) Gp.n (msz Gp) ((listOf Gp.n J).length + 1)
        [bRoot Gp r A (listOf Gp.n J)]).1 := rfl
    rw [e] at hb
    linarith

theorem spn_stage (h1 : TestSound) (h6 : BatchCount) {C : ℝ} (hC : 0 < C)
    (O : IntegerQuery → IntegerAnswer) (Gp : IntegerInput) (r L : ℕ) (Tf : ℕ → Finset ℕ)
    (hO : LawfulWordOracle O) (hGp : GpOK Gp r) (hn2 : 2 ≤ Gp.n) (hL : 1 ≤ L)
    (hTf : ∀ d, 1 ≤ d → d ≤ Gp.n → ((Tf d).card : ℝ) ≤
      (C * Real.log (2 + (msz Gp : ℝ)) + 1) * ((Gp.n : ℝ) / d)) :
    ∀ f d A, 1 ≤ d → d ≤ Gp.n →
      ((stageGo O Tf Gp r L f d A).trace.length : ℝ) ≤
        2 * d * (5000 * (C + 1) * Real.log (2 + (msz Gp : ℝ)) ^ 3) ∧
      (stageGo O Tf Gp r L f d A).stg ≤ Nat.log 2 d + 1 ∧
      (stageGo O Tf Gp r L f d A).bb.length ≤ Nat.log 2 d + 1 ∧
      (∀ p ∈ (stageGo O Tf Gp r L f d A).bb, p.1 = L ∧ 1 ≤ p.2 ∧ p.2 ≤ d) ∧
      ((stageGo O Tf Gp r L f d A).bb.map Prod.snd).sum ≤ d := by
  have hMn : Gp.n ≤ msz Gp := by unfold msz; omega
  have hℓ := spn_log_ge_one (msz Gp) (by omega)
  have hX1 : 1 ≤ 5000 * (C + 1) * Real.log (2 + (msz Gp : ℝ)) ^ 3 := by
    have : 1 ≤ Real.log (2 + (msz Gp : ℝ)) ^ 3 := one_le_pow₀ hℓ
    nlinarith
  intro f
  induction f with
  | zero =>
    intro d A hd1 _
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    simp only [stageGo, SOut.nil, List.length_nil, Nat.cast_zero, List.not_mem_nil,
      List.map_nil, List.sum_nil]
    refine ⟨by positivity, by omega, by omega, fun _ h => h.elim, by omega⟩
  | succ f ih =>
    intro d A hd1 hdn
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    by_cases hR : regionS Gp.n r A = ∅
    · rw [stageGo, if_pos hR]
      simp only [List.length_nil, Nat.cast_zero, List.not_mem_nil, List.map_nil, List.sum_nil]
      refine ⟨by positivity, by omega, by omega, fun _ h => h.elim, by omega⟩
    by_cases hT : testPass O Gp r A d L
    swap
    · rw [stageGo, if_neg hR, if_pos hT]
      simp only [List.length_cons, List.length_nil, List.not_mem_nil, List.map_nil, List.sum_nil]
      refine ⟨by push_cast; nlinarith, by omega, by omega, fun _ h => h.elim, by omega⟩
    rw [spn_unfold O Tf Gp r L f d A hR hT]
    by_cases hg : 1 < max 1 (d / 2)
    · have hgd : max 1 (d / 2) = d / 2 := by omega
      have hJ : spnJ Tf Gp r A d = Tf (max 1 (d / 2)) ∩ regionS Gp.n r A := by
        unfold spnJ; rw [if_pos hg]
      rw [if_pos hg, if_pos hg]
      obtain ⟨ihT, ihS, ihB, ihE, ihD⟩ := ih (max 1 (d / 2)) (A ∪ spnJ Tf Gp r A d) (by omega)
        (by omega)
      have hg1 : 1 ≤ max 1 (d / 2) := le_max_left _ _
      have hcard := hTf (max 1 (d / 2)) hg1 (by omega)
      have hk : ((listOf Gp.n (spnJ Tf Gp r A d)).length : ℝ) * (max 1 (d / 2) : ℕ) ≤
          (C * Real.log (2 + (msz Gp : ℝ)) + 1) * Gp.n := by
        have h1' : (listOf Gp.n (spnJ Tf Gp r A d)).length ≤ (Tf (max 1 (d / 2))).card := by
          refine le_trans (spn_listOf_len_card _ _) ?_
          rw [hJ]; exact Finset.card_le_card Finset.inter_subset_left
        have h2' : ((listOf Gp.n (spnJ Tf Gp r A d)).length : ℝ) ≤ (Tf (max 1 (d / 2))).card := by
          exact_mod_cast h1'
        have hgpos : (0 : ℝ) < ((max 1 (d / 2) : ℕ) : ℝ) := by exact_mod_cast hg1
        have h3' : ((listOf Gp.n (spnJ Tf Gp r A d)).length : ℝ) ≤
            (C * Real.log (2 + (msz Gp : ℝ)) + 1) * ((Gp.n : ℝ) / ((max 1 (d / 2) : ℕ) : ℝ)) :=
          le_trans h2' hcard
        rw [mul_div_assoc', le_div_iff₀ hgpos] at h3'
        exact h3'
      have hbt := spn_bt_bound h1 h6 hC O Gp r L hO hGp hn2 hL A d hd1 hR hT
        (spnJ Tf Gp r A d) (by rw [hJ]; exact Finset.inter_subset_right) (max 1 (d / 2)) hg1
        (by omega) hk
      have hlog : Nat.log 2 (max 1 (d / 2)) + 1 ≤ Nat.log 2 d := by
        rw [hgd, Nat.log_div_base]
        have := Nat.log_pos (b := 2) (n := d) (by norm_num) (by omega)
        omega
      simp only [SOut.app, List.length_append, List.length_cons, List.length_nil, List.mem_append,
        List.mem_singleton, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil]
      refine ⟨?_, by omega, by omega, ?_, by omega⟩
      · have h2g : (2 : ℝ) * ((max 1 (d / 2) : ℕ) : ℝ) ≤ d := by
          have : 2 * max 1 (d / 2) ≤ d := by omega
          exact_mod_cast this
        have hX0 : (0 : ℝ) ≤ 5000 * (C + 1) * Real.log (2 + (msz Gp : ℝ)) ^ 3 := by linarith
        have hm := mul_le_mul_of_nonneg_right h2g hX0
        push_cast
        linarith
      · intro p hp
        rcases hp with hp | hp
        · subst hp; exact ⟨rfl, hg1, by omega⟩
        · obtain ⟨a, b, c⟩ := ihE p hp; exact ⟨a, b, by omega⟩
    · have hg1 : max 1 (d / 2) = 1 := by omega
      have hJ : spnJ Tf Gp r A d = regionS Gp.n r A := by
        unfold spnJ; rw [if_neg hg]
      rw [if_neg hg, if_neg hg]
      have hk : ((listOf Gp.n (spnJ Tf Gp r A d)).length : ℝ) * (1 : ℕ) ≤
          (C * Real.log (2 + (msz Gp : ℝ)) + 1) * Gp.n := by
        have : ((listOf Gp.n (spnJ Tf Gp r A d)).length : ℝ) ≤ Gp.n := by
          exact_mod_cast spn_listOf_len_le _ _
        have hn0 : (0 : ℝ) ≤ Gp.n := Nat.cast_nonneg _
        have : 0 ≤ C * Real.log (2 + (msz Gp : ℝ)) := by positivity
        push_cast; nlinarith
      have hbt := spn_bt_bound h1 h6 hC O Gp r L hO hGp hn2 hL A d hd1 hR hT
        (spnJ Tf Gp r A d) (by rw [hJ]) 1 le_rfl (by omega) hk
      simp only [SOut.app, SOut.nil, List.length_append, List.length_cons, List.length_nil,
        List.append_nil, List.not_mem_nil, List.map_nil, List.sum_nil, add_zero]
      refine ⟨?_, by omega, by omega, fun _ h => h.elim, by omega⟩
      push_cast at hbt ⊢
      nlinarith

end ChenCapacityTerminals.Exact.SP.SPN


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPN

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

theorem spn_tf_card {C : ℝ} (hC : 0 < C) (Gp : IntegerInput) (r : ℕ) (Tf : ℕ → ℕ → Finset ℕ)
    (hTf : TfOK Gp r C Tf) (i : ℕ) (hi : i ≤ nScales Gp) (d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ Gp.n) :
    ((Tf (2 ^ i) d).card : ℝ) ≤ (C * Real.log (2 + (msz Gp : ℝ)) + 1) * ((Gp.n : ℝ) / d) := by
  obtain ⟨-, hcard, -⟩ := hTf i hi d hd1 hdn
  have hlog : Real.log (2 + (Gp.arcs.length : ℝ)) ≤ Real.log (2 + (msz Gp : ℝ)) := by
    apply Real.log_le_log (by positivity)
    have : (Gp.arcs.length : ℝ) ≤ msz Gp := by unfold msz; push_cast; linarith [Nat.cast_nonneg (α := ℝ) Gp.n]
    linarith
  have hd : (0 : ℝ) < d := by exact_mod_cast hd1
  have hnd : (0 : ℝ) ≤ (Gp.n : ℝ) / d := by positivity
  have h1 : C * ((Gp.n : ℝ) / d) * Real.log (2 + (Gp.arcs.length : ℝ)) ≤
      C * ((Gp.n : ℝ) / d) * Real.log (2 + (msz Gp : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have hm : (mass (amass Gp r) (Finset.range Gp.n) : ℝ) ≤ 3 * Gp.n := by
    exact_mod_cast spn_mass_le Gp r
  have h2 : (mass (amass Gp r) (Finset.range Gp.n) : ℝ) / ((3 * d + 1 : ℕ) : ℝ) ≤ (Gp.n : ℝ) / d := by
    have h3 : (0 : ℝ) < ((3 * d + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ h3 hd]
    push_cast
    have hn0 : (0 : ℝ) ≤ Gp.n := Nat.cast_nonneg _
    nlinarith
  have e : (C * Real.log (2 + (msz Gp : ℝ)) + 1) * ((Gp.n : ℝ) / d) =
      C * ((Gp.n : ℝ) / d) * Real.log (2 + (msz Gp : ℝ)) + (Gp.n : ℝ) / d := by ring
  rw [e]; linarith

theorem spn_scale (h1 : TestSound) (h6 : BatchCount) {C : ℝ} (hC : 0 < C)
    (O : IntegerQuery → IntegerAnswer) (Gp : IntegerInput) (r : ℕ) (Tf : ℕ → ℕ → Finset ℕ)
    (hO : LawfulWordOracle O) (hGp : GpOK Gp r) (hn2 : 2 ≤ Gp.n) (hTf : TfOK Gp r C Tf)
    (i : ℕ) (hi : i ≤ nScales Gp) :
    ((scaleOut O (Tf (2 ^ i)) Gp r (2 ^ i)).trace.length : ℝ) ≤
        30000 * (C + 1) * Real.sqrt Gp.n * Real.log (2 + (msz Gp : ℝ)) ^ 4 ∧
    ((scaleOut O (Tf (2 ^ i)) Gp r (2 ^ i)).stg : ℝ) ≤ 4 * Real.log (2 + (msz Gp : ℝ)) ∧
    ((scaleOut O (Tf (2 ^ i)) Gp r (2 ^ i)).bb.length : ℝ) ≤ 4 * Real.log (2 + (msz Gp : ℝ)) ∧
    (∀ p ∈ (scaleOut O (Tf (2 ^ i)) Gp r (2 ^ i)).bb, p.1 = 2 ^ i ∧ 1 ≤ p.2 ∧ p.2 ≤ Gp.n) ∧
    (((scaleOut O (Tf (2 ^ i)) Gp r (2 ^ i)).bb.map Prod.snd).sum : ℝ) ≤ 2 * (Real.sqrt Gp.n + 1) := by
  have hMn : Gp.n ≤ msz Gp := by unfold msz; omega
  have hℓ := spn_log_ge_one (msz Gp) (by omega)
  have hd01 := spn_ceilSqrt_pos Gp.n (by omega)
  have hd0n := spn_ceilSqrt_le_n Gp.n hn2
  have hst := spn_stage h1 h6 hC O Gp r (2 ^ i) (Tf (2 ^ i)) hO hGp hn2 Nat.one_le_two_pow
    (fun d hd1 hdn => spn_tf_card hC Gp r Tf hTf i hi d hd1 hdn) (Gp.n + 1) (ceilSqrt Gp.n)
    (Tf (2 ^ i) (ceilSqrt Gp.n)) hd01 hd0n
  obtain ⟨hT, hS, hB, hE, hD⟩ := hst
  have hcard := spn_tf_card hC Gp r Tf hTf i hi (ceilSqrt Gp.n) hd01 hd0n
  have hps : ((listOf Gp.n (Tf (2 ^ i) (ceilSqrt Gp.n))).length : ℝ) ≤
      (C * Real.log (2 + (msz Gp : ℝ)) + 1) * Real.sqrt Gp.n := by
    have h1' : ((listOf Gp.n (Tf (2 ^ i) (ceilSqrt Gp.n))).length : ℝ) ≤
        (Tf (2 ^ i) (ceilSqrt Gp.n)).card := by exact_mod_cast spn_listOf_len_card _ _
    have h2' := spn_div_ceilSqrt Gp.n (by omega)
    have : 0 ≤ C * Real.log (2 + (msz Gp : ℝ)) + 1 := by positivity
    have := mul_le_mul_of_nonneg_left h2' this
    linarith
  have hlogd := spn_natlog_le (msz Gp) (ceilSqrt Gp.n) (by omega)
  have hsq1 : 1 ≤ Real.sqrt Gp.n := by
    rw [Real.one_le_sqrt]; exact_mod_cast (show 1 ≤ Gp.n by omega)
  have hd0r := spn_ceilSqrt_real Gp.n
  simp only [scaleOut, SOut.app, List.length_append, List.length_map, List.length_cons,
    List.length_nil, List.mem_append, List.mem_singleton, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · push_cast
    set ℓ := Real.log (2 + (msz Gp : ℝ))
    set s := Real.sqrt Gp.n
    have hX0 : (0 : ℝ) ≤ 5000 * (C + 1) * ℓ ^ 3 := by positivity
    have hd0 : ((ceilSqrt Gp.n : ℕ) : ℝ) ≤ 2 * s := by linarith
    have h3 : 2 * ((ceilSqrt Gp.n : ℕ) : ℝ) * (5000 * (C + 1) * ℓ ^ 3) ≤
        2 * (2 * s) * (5000 * (C + 1) * ℓ ^ 3) := by
      apply mul_le_mul_of_nonneg_right _ hX0; linarith
    have hl34 : ℓ ^ 3 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ (by norm_num)
    have hl14 : ℓ ≤ ℓ ^ 4 := by
      calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
        _ ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ (by norm_num)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hCs : 0 ≤ (C + 1) * s := by positivity
    have e1 : (C * ℓ + 1) * s ≤ (C + 1) * s * ℓ ^ 4 := by
      have : C * ℓ + 1 ≤ (C + 1) * ℓ ^ 4 := by nlinarith
      nlinarith
    have e2 : 2 * (2 * s) * (5000 * (C + 1) * ℓ ^ 3) ≤ 20000 * ((C + 1) * s * ℓ ^ 4) := by
      have := mul_le_mul_of_nonneg_left hl34 hCs
      nlinarith
    have e3 : 30000 * (C + 1) * s * ℓ ^ 4 = 30000 * ((C + 1) * s * ℓ ^ 4) := by ring
    rw [e3]
    have : 0 ≤ (C + 1) * s * ℓ ^ 4 := by positivity
    linarith
  · push_cast
    have : ((Nat.log 2 (ceilSqrt Gp.n) : ℕ) : ℝ) + 1 ≥ ((stageGo O (Tf (2 ^ i)) Gp r (2 ^ i) (Gp.n + 1)
        (ceilSqrt Gp.n) (Tf (2 ^ i) (ceilSqrt Gp.n))).stg : ℝ) := by exact_mod_cast hS
    linarith
  · push_cast
    have : ((Nat.log 2 (ceilSqrt Gp.n) : ℕ) : ℝ) + 1 ≥ ((stageGo O (Tf (2 ^ i)) Gp r (2 ^ i) (Gp.n + 1)
        (ceilSqrt Gp.n) (Tf (2 ^ i) (ceilSqrt Gp.n))).bb.length : ℝ) := by exact_mod_cast hB
    linarith
  · intro p hp
    rcases hp with hp | hp
    · subst hp; exact ⟨rfl, hd01, hd0n⟩
    · obtain ⟨a, b, c⟩ := hE p hp; exact ⟨a, b, by omega⟩
  · push_cast
    have : ((List.map Prod.snd (stageGo O (Tf (2 ^ i)) Gp r (2 ^ i) (Gp.n + 1) (ceilSqrt Gp.n)
        (Tf (2 ^ i) (ceilSqrt Gp.n))).bb).sum : ℝ) ≤ (ceilSqrt Gp.n : ℕ) := by exact_mod_cast hD
    push_cast at this
    linarith

theorem spn_count_final (h1 : TestSound) (h6 : BatchCount) : SchedCount := by
  intro C hC
  refine ⟨30000 * (C + 1), by positivity, ?_⟩
  intro O G r Gp Tf hO hG hr hP hTf
  obtain ⟨hn, hprep, -, -, -⟩ := hP
  have hn2 : 2 ≤ Gp.n := by rw [hn]; exact hG.1
  have hGp : GpOK Gp r := ⟨hprep, by rw [hn]; exact hr⟩
  have hℓ := spn_log_ge_one (msz Gp) (by unfold msz; omega)
  set N := nScales Gp
  set l := (List.range (N + 1)).map fun i => scaleOut O (Tf (2 ^ i)) Gp r (2 ^ i)
  have hlen : (l.length : ℝ) = (N : ℝ) + 1 := by simp [l]
  have hmem : ∀ s ∈ l, ∃ i ≤ N, s = scaleOut O (Tf (2 ^ i)) Gp r (2 ^ i) := by
    intro s hs
    simp only [l, List.mem_map, List.mem_range] at hs
    obtain ⟨i, hi, rfl⟩ := hs
    exact ⟨i, by omega, rfl⟩
  have hsc : ∀ s ∈ l,
      (s.trace.length : ℝ) ≤ 30000 * (C + 1) * Real.sqrt Gp.n * Real.log (2 + (msz Gp : ℝ)) ^ 4 ∧
      (s.stg : ℝ) ≤ 4 * Real.log (2 + (msz Gp : ℝ)) ∧
      (s.bb.length : ℝ) ≤ 4 * Real.log (2 + (msz Gp : ℝ)) ∧
      ((s.bb.map Prod.snd).sum : ℝ) ≤ 2 * (Real.sqrt Gp.n + 1) := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := hmem s hs
    obtain ⟨a, b, c, -, e⟩ := spn_scale h1 h6 hC O Gp r Tf hO hGp hn2 hTf i hi
    exact ⟨a, b, c, e⟩
  have hsched : schedAll O Tf Gp r = l.foldr SOut.app SOut.nil := rfl
  rw [hsched, ← hn]
  have hN0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := spn_foldr_le (fun s => (s.trace.length : ℝ))
      (fun a b => by simp [SOut.app]) (by simp [SOut.nil])
      (30000 * (C + 1) * Real.sqrt Gp.n * Real.log (2 + (msz Gp : ℝ)) ^ 4) l
      (fun s hs => (hsc s hs).1)
    rw [hlen] at this
    have e : ((N : ℝ) + 1) * (30000 * (C + 1) * Real.sqrt Gp.n * Real.log (2 + (msz Gp : ℝ)) ^ 4) =
      30000 * (C + 1) * ((N : ℝ) + 1) * Real.sqrt Gp.n * Real.log (2 + (msz Gp : ℝ)) ^ 4 := by ring
    linarith
  · have := spn_foldr_le (fun s => (s.stg : ℝ))
      (fun a b => by simp [SOut.app]) (by simp [SOut.nil])
      (4 * Real.log (2 + (msz Gp : ℝ))) l (fun s hs => (hsc s hs).2.1)
    rw [hlen] at this
    have : ((N : ℝ) + 1) * (4 * Real.log (2 + (msz Gp : ℝ))) ≤
        30000 * (C + 1) * ((N : ℝ) + 1) * Real.log (2 + (msz Gp : ℝ)) := by
      have h0 : 0 ≤ ((N : ℝ) + 1) * Real.log (2 + (msz Gp : ℝ)) := by positivity
      nlinarith
    linarith
  · have := spn_foldr_le (fun s => (s.bb.length : ℝ))
      (fun a b => by simp [SOut.app]) (by simp [SOut.nil])
      (4 * Real.log (2 + (msz Gp : ℝ))) l (fun s hs => (hsc s hs).2.2.1)
    rw [hlen] at this
    have : ((N : ℝ) + 1) * (4 * Real.log (2 + (msz Gp : ℝ))) ≤
        30000 * (C + 1) * ((N : ℝ) + 1) * Real.log (2 + (msz Gp : ℝ)) := by
      have h0 : 0 ≤ ((N : ℝ) + 1) * Real.log (2 + (msz Gp : ℝ)) := by positivity
      nlinarith
    linarith
  · intro p hp
    obtain ⟨s, hs, hps⟩ := spn_foldr_bb l p hp
    obtain ⟨i, hi, rfl⟩ := hmem s hs
    obtain ⟨a, b, c⟩ := (spn_scale h1 h6 hC O Gp r Tf hO hGp hn2 hTf i hi).2.2.2.1 p hps
    exact ⟨⟨i, hi, a⟩, b, c⟩
  · have := spn_foldr_le (fun s => ((s.bb.map Prod.snd).sum : ℝ))
      (fun a b => by simp [SOut.app]) (by simp [SOut.nil])
      (2 * (Real.sqrt Gp.n + 1)) l (fun s hs => (hsc s hs).2.2.2)
    rw [hlen] at this
    have : ((N : ℝ) + 1) * (2 * (Real.sqrt Gp.n + 1)) ≤
        30000 * (C + 1) * ((N : ℝ) + 1) * (Real.sqrt Gp.n + 1) := by
      have h0 : 0 ≤ ((N : ℝ) + 1) * (Real.sqrt Gp.n + 1) := by positivity
      nlinarith
    linarith

end ChenCapacityTerminals.Exact.SP.SPN


end


