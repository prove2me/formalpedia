-- Prove2me | solution 1 for ContiguousCake597.Approximate.HD.foldAll_sound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:14:55.762238+00:00
-- url     : https://prove2.me/submissions/74860b61-46fc-4344-8be5-c5d068fdb15b

import Definitions.hex_aa.hex_38.Def_ContiguousCake597_Approximate_HDFold

namespace ContiguousCake597.Approximate.HD

theorem hf_fcell_c1 (s m : ℕ) : fcell s 1 m = if m = 2 ∨ m = 3 then 1 else 0 := by
  unfold fcell; split_ifs <;> first | rfl | omega

theorem hf_fsig_c1 (s : ℕ) (hs : 1 ≤ s) (m : ℕ) : fsig s 1 m = decide (m ≤ 2) := by
  unfold fsig; rw [hf_fcell_c1 s m]; split_ifs <;> (try contradiction) <;> rw [Bool.eq_iff_iff] <;>
    simp only [decide_eq_true_eq, Bool.false_eq_true, true_iff, false_iff] <;> omega

theorem hf_fcell_c2 (s : ℕ) (hs : 1 ≤ s) (m : ℕ) :
    fcell s 2 m = if m = 2 ∨ m = 3 then 2 else if m = 4 ∨ m = 5 then 2 * s
      else if m = 6 ∨ m = 7 then 2 * s + 1 else 0 := by
  unfold fcell; split_ifs <;> first | rfl | omega

theorem hf_fsig_c2 (s : ℕ) (hs : 1 ≤ s) (m : ℕ) : fsig s 2 m = decide (m ≤ 2) := by
  unfold fsig; rw [hf_fcell_c2 s hs m]; split_ifs <;> (try contradiction) <;> rw [Bool.eq_iff_iff] <;>
    simp only [decide_eq_true_eq, Bool.false_eq_true, true_iff, false_iff] <;> omega

theorem hf_fcell_cm (s j : ℕ) (h1 : 3 ≤ j) (h2 : j ≤ s + 1) (m : ℕ) :
    fcell s j m = if m = 2 ∨ m = 3 then j else if m = 4 ∨ m = 5 then 2 * s + 3 - j
      else if m = 6 ∨ m = 7 then 2 * s - 2 + j else 0 := by
  unfold fcell; split_ifs <;> first | rfl | omega

theorem hf_fsig_cm (s j : ℕ) (h1 : 3 ≤ j) (h2 : j ≤ s + 1) (m : ℕ) :
    fsig s j m = decide (m ≤ 2 ∨ m = 5 ∨ m = 6) := by
  unfold fsig; rw [hf_fcell_cm s j h1 h2 m]; split_ifs <;> (try contradiction) <;> rw [Bool.eq_iff_iff] <;>
    simp only [decide_eq_true_eq, Bool.false_eq_true, true_iff, false_iff] <;> omega

theorem hf_fcell_cs2 (s j : ℕ) (hs : 1 ≤ s) (h : j = s + 2) (m : ℕ) :
    fcell s j m = if m = 2 ∨ m = 3 then s + 1 else if m = 4 ∨ m = 5 then s + 2
      else if m = 6 ∨ m = 7 then 3 * s else 0 := by
  unfold fcell; split_ifs <;> first | rfl | omega

theorem hf_fsig_cs2 (s j : ℕ) (hs : 1 ≤ s) (h : j = s + 2) (m : ℕ) :
    fsig s j m = decide (m ≤ 6) := by
  unfold fsig; rw [hf_fcell_cs2 s j hs h m]; split_ifs <;> (try contradiction) <;> rw [Bool.eq_iff_iff] <;>
    simp only [decide_eq_true_eq, Bool.false_eq_true, true_iff, false_iff] <;> omega

theorem hf_fcell_cs3 (s j : ℕ) (hs : 1 ≤ s) (h : j = s + 3) (m : ℕ) :
    fcell s j m = if m = 6 ∨ m = 7 then 3 * s + 1 else 0 := by
  unfold fcell; split_ifs <;> first | rfl | omega

theorem hf_fsig_cs3 (s j : ℕ) (hs : 1 ≤ s) (h : j = s + 3) (m : ℕ) :
    fsig s j m = decide (m ≤ 6) := by
  unfold fsig; rw [hf_fcell_cs3 s j hs h m]; split_ifs <;> (try contradiction) <;> rw [Bool.eq_iff_iff] <;>
    simp only [decide_eq_true_eq, Bool.false_eq_true, true_iff, false_iff] <;> omega

theorem hf_window (s j0 m0 : ℕ) (hs : 1 ≤ s) (hj1 : 1 ≤ j0) (hj2 : j0 ≤ s + 2) (hm1 : 1 ≤ m0)
    (hm2 : m0 ≤ 7) :
    (fsig s j0 m0 = fsig s (j0+1) m0 ∧ fsig s j0 m0 = fsig s j0 (m0+1) ∧
      fsig s j0 m0 = fsig s (j0+1) (m0+1)) ∨
    (∀ t ∈ [fcell s j0 m0, fcell s (j0+1) m0, fcell s j0 (m0+1), fcell s (j0+1) (m0+1)],
      t ≠ 0 ∧ ∀ t' ∈ [fcell s j0 m0, fcell s (j0+1) m0, fcell s j0 (m0+1), fcell s (j0+1) (m0+1)],
        t ≤ t' + 1) := by
  rcases (by omega : j0 = 1 ∨ (j0 = 2 ∧ s = 1) ∨ (j0 = 2 ∧ 2 ≤ s) ∨ (3 ≤ j0 ∧ j0 ≤ s) ∨
      (j0 = s + 1 ∧ 2 ≤ s) ∨ j0 = s + 2) with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · subst h
    simp only [show (1:ℕ) + 1 = 2 from rfl, hf_fcell_c1, hf_fsig_c1 s hs, hf_fcell_c2 s hs, hf_fsig_c2 s hs]
    interval_cases m0 <;> simp <;> omega
  · subst h h'
    simp only [show (2:ℕ) + 1 = 1 + 2 from rfl, hf_fcell_c2 1 le_rfl, hf_fsig_c2 1 le_rfl,
      hf_fcell_cs2 1 (1+2) le_rfl rfl, hf_fsig_cs2 1 (1+2) le_rfl rfl]
    interval_cases m0 <;> simp
  · subst h
    simp only [hf_fcell_c2 s hs, hf_fsig_c2 s hs, hf_fcell_cm s (2+1) (by omega) (by omega),
      hf_fsig_cm s (2+1) (by omega) (by omega)]
    interval_cases m0 <;> simp <;> omega
  · simp only [hf_fcell_cm s j0 (by omega) (by omega), hf_fsig_cm s j0 (by omega) (by omega),
      hf_fcell_cm s (j0+1) (by omega) (by omega), hf_fsig_cm s (j0+1) (by omega) (by omega)]
    interval_cases m0 <;> simp <;> omega
  · simp only [hf_fcell_cm s j0 (by omega) (by omega), hf_fsig_cm s j0 (by omega) (by omega),
      hf_fcell_cs2 s (j0+1) hs (by omega), hf_fsig_cs2 s (j0+1) hs (by omega)]
    interval_cases m0 <;> simp <;> omega
  · simp only [hf_fcell_cs2 s j0 hs h, hf_fsig_cs2 s j0 hs h,
      hf_fcell_cs3 s (j0+1) hs (by omega), hf_fsig_cs3 s (j0+1) hs (by omega)]
    interval_cases m0 <;> simp <;> omega

theorem hf_win_mem (s J M j m : ℕ) (hj : J ≤ j ∧ j ≤ J + 1) (hm : M ≤ m ∧ m ≤ M + 1) :
    fcell s j m ∈ [fcell s J M, fcell s (J+1) M, fcell s J (M+1), fcell s (J+1) (M+1)] ∧
    (fsig s j m = fsig s J M ∨ fsig s j m = fsig s (J+1) M ∨ fsig s j m = fsig s J (M+1) ∨
      fsig s j m = fsig s (J+1) (M+1)) := by
  rcases (by omega : j = J ∨ j = J + 1) with h | h <;>
  rcases (by omega : m = M ∨ m = M + 1) with h' | h' <;> subst h h' <;> simp

theorem hf_core (s : ℕ) (hs : 1 ≤ s) (ja ma jb mb jc mc jd md : ℕ)
    (ha : 1 ≤ ja ∧ ja ≤ s + 3 ∧ 1 ≤ ma ∧ ma ≤ 8) (hb : 1 ≤ jb ∧ jb ≤ s + 3 ∧ 1 ≤ mb ∧ mb ≤ 8)
    (hc : 1 ≤ jc ∧ jc ≤ s + 3 ∧ 1 ≤ mc ∧ mc ≤ 8) (hd : 1 ≤ jd ∧ jd ≤ s + 3 ∧ 1 ≤ md ∧ md ≤ 8)
    (hab : ja ≤ jb + 1 ∧ jb ≤ ja + 1 ∧ ma ≤ mb + 1 ∧ mb ≤ ma + 1)
    (hac : ja ≤ jc + 1 ∧ jc ≤ ja + 1 ∧ ma ≤ mc + 1 ∧ mc ≤ ma + 1)
    (had : ja ≤ jd + 1 ∧ jd ≤ ja + 1 ∧ ma ≤ md + 1 ∧ md ≤ ma + 1)
    (hbc : jb ≤ jc + 1 ∧ jc ≤ jb + 1 ∧ mb ≤ mc + 1 ∧ mc ≤ mb + 1)
    (hbd : jb ≤ jd + 1 ∧ jd ≤ jb + 1 ∧ mb ≤ md + 1 ∧ md ≤ mb + 1)
    (hcd : jc ≤ jd + 1 ∧ jd ≤ jc + 1 ∧ mc ≤ md + 1 ∧ md ≤ mc + 1)
    (hσ : fsig s ja ma ≠ fsig s jb mb) :
    fcell s jc mc ≠ 0 ∧ fcell s jc mc ≤ fcell s jd md + 1 := by
  obtain ⟨J, hJ1, hJ2, hJa, hJb, hJc, hJd⟩ : ∃ J, 1 ≤ J ∧ J ≤ s + 2 ∧ (J ≤ ja ∧ ja ≤ J + 1) ∧
      (J ≤ jb ∧ jb ≤ J + 1) ∧ (J ≤ jc ∧ jc ≤ J + 1) ∧ (J ≤ jd ∧ jd ≤ J + 1) := by
    by_cases h : min (min ja jb) (min jc jd) = s + 3
    · exact ⟨s + 2, by omega⟩
    · exact ⟨min (min ja jb) (min jc jd), by omega⟩
  obtain ⟨M, hM1, hM2, hMa, hMb, hMc, hMd⟩ : ∃ M, 1 ≤ M ∧ M ≤ 7 ∧ (M ≤ ma ∧ ma ≤ M + 1) ∧
      (M ≤ mb ∧ mb ≤ M + 1) ∧ (M ≤ mc ∧ mc ≤ M + 1) ∧ (M ≤ md ∧ md ≤ M + 1) := by
    by_cases h : min (min ma mb) (min mc md) = 8
    · exact ⟨7, by omega⟩
    · exact ⟨min (min ma mb) (min mc md), by omega⟩
  have wa := hf_win_mem s J M ja ma hJa hMa
  have wb := hf_win_mem s J M jb mb hJb hMb
  have wc := hf_win_mem s J M jc mc hJc hMc
  have wd := hf_win_mem s J M jd md hJd hMd
  rcases hf_window s J M hs hJ1 hJ2 hM1 hM2 with ⟨e1, e2, e3⟩ | hw
  · exfalso; apply hσ
    rcases wa.2 with h | h | h | h <;> rcases wb.2 with h' | h' | h' | h' <;>
      rw [h, h'] <;> simp only [← e1, ← e2, ← e3]
  · exact ⟨(hw _ wc.1).1, (hw _ wc.1).2 _ wd.1⟩

theorem hf_fsig_m1 (s j : ℕ) : fsig s j 1 = true := by simp [fsig, fcell]

theorem hf_fsig_m8 (s j : ℕ) : fsig s j 8 = false := by simp [fsig, fcell]

theorem hf_fcell_left (s m : ℕ) (h : fcell s 1 m ≠ 0) : fcell s 1 m = 1 := by
  rw [hf_fcell_c1] at *; split_ifs at * <;> omega

theorem hf_fcell_right (s m : ℕ) (hs : 1 ≤ s) (h : fcell s (s + 3) m ≠ 0) :
    fcell s (s + 3) m = 3 * s + 1 := by
  rw [hf_fcell_cs3 s (s+3) hs rfl] at *; split_ifs at * <;> omega

end ContiguousCake597.Approximate.HD

namespace ContiguousCake597.Approximate.HD

theorem hf_xAt {n : ℕ} (x : Fin n → ℕ) (i : ℕ) (h : i < n) : xAt x i = x ⟨i, h⟩ := dif_pos h

theorem hf_wAt (I : SSInst) (i : ℕ) (h : i < I.N) : wAt I i = I.w ⟨i, h⟩ := dif_pos h

theorem hf_af_w_lt (I : SSInst) (i : ℕ) (r : Fin (I.N + 1)) (h : r.val < I.N) :
    (applyFold I i).w r = if r.val = i then fstep (I.w ⟨r.val, h⟩) else I.w ⟨r.val, h⟩ := dif_pos h

theorem hf_af_w_last (I : SSInst) (i : ℕ) : (applyFold I i).w (Fin.last I.N) = 8 :=
  dif_neg (by simp)

theorem hf_af_lab_lt (I : SSInst) (i : ℕ) (x : Fin (I.N + 1) → ℕ) (r : Fin (I.N + 1))
    (h : r.val < I.N) :
    (applyFold I i).lab x r =
      if fcell ((wAt I i + 1) / 3) (xAt x i) (x (Fin.last I.N)) = 0 then decide (x r = 1)
        else I.lab (backFold I i x) ⟨r.val, h⟩ := dif_pos h

theorem hf_af_lab_last (I : SSInst) (i : ℕ) (x : Fin (I.N + 1) → ℕ) :
    (applyFold I i).lab x (Fin.last I.N) = fsig ((wAt I i + 1) / 3) (xAt x i) (x (Fin.last I.N)) :=
  dif_neg (by simp)

theorem hf_bf_eq (I : SSInst) (i : ℕ) (x : Fin (I.N + 1) → ℕ) (q : Fin I.N) (hq : q.val = i) :
    backFold I i x q = min (fcell ((wAt I i + 1) / 3) (xAt x i) (x (Fin.last I.N))) (wAt I i) :=
  if_pos hq

theorem hf_bf_ne (I : SSInst) (i : ℕ) (x : Fin (I.N + 1) → ℕ) (q : Fin I.N) (hq : q.val ≠ i) :
    backFold I i x q = x q.castSucc := if_neg hq

theorem hf_af_range (I : SSInst) (i : ℕ) (hi : i < I.N) (x : Fin (I.N + 1) → ℕ)
    (hx : (applyFold I i).InBox x) :
    1 ≤ xAt x i ∧ xAt x i ≤ (wAt I i + 1) / 3 + 3 ∧ 1 ≤ x (Fin.last I.N) ∧ x (Fin.last I.N) ≤ 8 := by
  have h1 := hx (⟨i, by omega⟩ : Fin (I.N + 1))
  have h2 := hx (Fin.last I.N)
  rw [hf_af_w_lt I i ⟨i, by omega⟩ hi, if_pos rfl] at h1
  rw [hf_af_w_last] at h2
  dsimp only at h1
  rw [hf_xAt x i (by omega), hf_wAt I i hi]
  unfold fstep at h1
  omega

theorem hf_bf_inbox (I : SSInst) (i : ℕ) (hi : i < I.N) (hW : 1 ≤ wAt I i)
    (x : Fin (I.N + 1) → ℕ) (hx : (applyFold I i).InBox x)
    (ht : fcell ((wAt I i + 1) / 3) (xAt x i) (x (Fin.last I.N)) ≠ 0) :
    I.InBox (backFold I i x) := by
  intro q
  by_cases hq : q.val = i
  · rw [hf_bf_eq I i x q hq]
    have : I.w q = wAt I i := by rw [hf_wAt I i hi]; congr 1; exact Fin.ext hq
    rw [this]; omega
  · rw [hf_bf_ne I i x q hq]
    have h := hx q.castSucc
    rw [hf_af_w_lt I i q.castSucc (by simp), if_neg (by simpa using hq)] at h
    simpa using h

theorem hf_fold_boundary (I : SSInst) (i : ℕ) (hi : i < I.N) (hB : I.Boundary) :
    (applyFold I i).Boundary := by
  have hW : 2 ≤ wAt I i := by rw [hf_wAt I i hi]; exact hB.1 _
  have hs : 1 ≤ (wAt I i + 1) / 3 := by omega
  refine ⟨?_, ?_⟩
  · show ∀ r : Fin (I.N + 1), 2 ≤ (applyFold I i).w r
    intro r
    by_cases h : r.val < I.N
    · rw [hf_af_w_lt I i r h]
      have := hB.1 ⟨r.val, h⟩
      split_ifs
      · unfold fstep; omega
      · omega
    · have : r = Fin.last I.N := Fin.ext (by have := r.isLt; simp; omega)
      rw [this, hf_af_w_last]; omega
  · show ∀ x : Fin (I.N + 1) → ℕ, (applyFold I i).InBox x → ∀ r : Fin (I.N + 1),
      (x r = 1 → (applyFold I i).lab x r = true) ∧
        (x r = (applyFold I i).w r → (applyFold I i).lab x r = false)
    intro x hx r
    obtain ⟨hJ1, hJ2, hM1, hM2⟩ := hf_af_range I i hi x hx
    by_cases h : r.val < I.N
    · rw [hf_af_lab_lt I i x r h]
      by_cases hr : r.val = i
      · have hxr : x r = xAt x i := by rw [hf_xAt x i (by omega)]; congr 1; exact Fin.ext hr
        have hwr : (applyFold I i).w r = (wAt I i + 1) / 3 + 3 := by
          have e : (⟨r.val, h⟩ : Fin I.N) = ⟨i, hi⟩ := Fin.ext hr
          rw [hf_af_w_lt I i r h, if_pos hr, hf_wAt I i hi, e]; rfl
        rw [hwr, hxr]
        have hq : (⟨r.val, h⟩ : Fin I.N).val = i := hr
        refine ⟨fun h1 => ?_, fun h1 => ?_⟩
        · split_ifs with ht
          · simp [h1]
          · have hbox := hf_bf_inbox I i hi (by omega) x hx ht
            have hv : backFold I i x ⟨r.val, h⟩ = 1 := by
              rw [hf_bf_eq I i x _ hq, h1, hf_fcell_left _ _ (by rwa [h1] at ht)]; omega
            exact (hB.2 _ hbox _).1 hv
        · split_ifs with ht
          · simp [h1]
          · have hbox := hf_bf_inbox I i hi (by omega) x hx ht
            have hv : backFold I i x ⟨r.val, h⟩ = I.w ⟨r.val, h⟩ := by
              rw [hf_bf_eq I i x _ hq, h1, hf_fcell_right _ _ hs (by rwa [h1] at ht)]
              have : I.w ⟨r.val, h⟩ = wAt I i := by rw [hf_wAt I i hi]; congr 1; exact Fin.ext hr
              rw [this]; omega
            exact (hB.2 _ hbox _).2 hv
      · have hwr : (applyFold I i).w r = I.w ⟨r.val, h⟩ := by rw [hf_af_w_lt I i r h, if_neg hr]
        rw [hwr]
        have hq : (⟨r.val, h⟩ : Fin I.N).val ≠ i := hr
        have hcs : (⟨r.val, h⟩ : Fin I.N).castSucc = r := Fin.ext rfl
        have h2 := hB.1 ⟨r.val, h⟩
        refine ⟨fun h1 => ?_, fun h1 => ?_⟩
        · split_ifs with ht
          · simp [h1]
          · apply (hB.2 _ (hf_bf_inbox I i hi (by omega) x hx ht) _).1
            rw [hf_bf_ne I i x _ hq, hcs, h1]
        · split_ifs with ht
          · simp; omega
          · apply (hB.2 _ (hf_bf_inbox I i hi (by omega) x hx ht) _).2
            rw [hf_bf_ne I i x _ hq, hcs, h1]
    · have hl : r = Fin.last I.N := Fin.ext (by have := r.isLt; simp; omega)
      subst hl
      rw [hf_af_lab_last, hf_af_w_last]
      refine ⟨fun h1 => ?_, fun h1 => ?_⟩
      · rw [h1, hf_fsig_m1]
      · rw [h1, hf_fsig_m8]

theorem hf_fold_sol' (I : SSInst) (i : ℕ) (hi : i < I.N) (hB : I.Boundary)
    (X : List (Fin (I.N + 1) → ℕ)) (hX : (applyFold I i).Sol X) :
    I.Sol (X.map (backFold I i)) := by
  have hW : 2 ≤ wAt I i := by rw [hf_wAt I i hi]; exact hB.1 _
  have hs : 1 ≤ (wAt I i + 1) / 3 := by omega
  obtain ⟨hbox0, hpair0, hlab0⟩ := hX
  have hbox : ∀ x : Fin (I.N + 1) → ℕ, x ∈ X → (applyFold I i).InBox x := hbox0
  have hpair : ∀ x : Fin (I.N + 1) → ℕ, x ∈ X → ∀ y : Fin (I.N + 1) → ℕ, y ∈ X →
      ∀ r : Fin (I.N + 1), x r ≤ y r + 1 ∧ y r ≤ x r + 1 := hpair0
  have hlab : ∀ (r : Fin (I.N + 1)) (b : Bool), ∃ x : Fin (I.N + 1) → ℕ, x ∈ X ∧
      (applyFold I i).lab x r = b := hlab0
  clear hbox0 hpair0 hlab0
  obtain ⟨xp, hxp, hp⟩ := hlab (Fin.last I.N) true
  obtain ⟨xn, hxn, hn⟩ := hlab (Fin.last I.N) false
  rw [hf_af_lab_last] at hp hn
  have rng : ∀ a ∈ X, 1 ≤ xAt a i ∧ xAt a i ≤ (wAt I i + 1) / 3 + 3 ∧ 1 ≤ a (Fin.last I.N) ∧
      a (Fin.last I.N) ≤ 8 := fun a ha => hf_af_range I i hi a (hbox a ha)
  have pc : ∀ a ∈ X, ∀ b ∈ X, xAt a i ≤ xAt b i + 1 ∧ xAt b i ≤ xAt a i + 1 ∧
      a (Fin.last I.N) ≤ b (Fin.last I.N) + 1 ∧ b (Fin.last I.N) ≤ a (Fin.last I.N) + 1 := by
    intro a ha b hb
    have h1 := hpair a ha b hb (⟨i, by omega⟩ : Fin (I.N + 1))
    have h2 := hpair a ha b hb (Fin.last I.N)
    rw [hf_xAt a i (by omega), hf_xAt b i (by omega)]
    omega
  have key : ∀ c ∈ X, ∀ d ∈ X,
      fcell ((wAt I i + 1) / 3) (xAt c i) (c (Fin.last I.N)) ≠ 0 ∧
      fcell ((wAt I i + 1) / 3) (xAt c i) (c (Fin.last I.N)) ≤
        fcell ((wAt I i + 1) / 3) (xAt d i) (d (Fin.last I.N)) + 1 := by
    intro c hc d hd
    exact hf_core _ hs _ _ _ _ _ _ _ _ (rng xp hxp) (rng xn hxn) (rng c hc) (rng d hd)
      (pc xp hxp xn hxn) (pc xp hxp c hc) (pc xp hxp d hd) (pc xn hxn c hc) (pc xn hxn d hd)
      (pc c hc d hd) (by rw [hp, hn]; simp)
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    exact hf_bf_inbox I i hi (by omega) c (hbox c hc) (key c hc c hc).1
  · intro y hy z hz q
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hz
    by_cases hq : q.val = i
    · rw [hf_bf_eq I i c q hq, hf_bf_eq I i d q hq]
      have := key c hc d hd
      have := key d hd c hc
      omega
    · rw [hf_bf_ne I i c q hq, hf_bf_ne I i d q hq]
      exact hpair c hc d hd q.castSucc
  · intro q b
    obtain ⟨x, hx, hl⟩ := hlab q.castSucc b
    rw [hf_af_lab_lt I i x q.castSucc (by simp), if_neg (key x hx x hx).1] at hl
    exact ⟨_, List.mem_map_of_mem hx, hl⟩

theorem hf_fold_sol (I : SSInst) (i : ℕ) (hi : i < I.N) (hB : I.Boundary)
    (X : List (Fin (applyFold I i).N → ℕ)) (hX : (applyFold I i).Sol X) :
    I.Sol (X.map (backFold I i)) := hf_fold_sol' I i hi hB X hX

theorem hf_fold_sol_comp (I : SSInst) (i : ℕ) (hi : i < I.N) (hB : I.Boundary) {α : Type}
    (f : α → (Fin (I.N + 1) → ℕ)) (X : List α) (hX : (applyFold I i).Sol (X.map f)) :
    I.Sol (X.map (fun x => backFold I i (f x))) := by
  have h := hf_fold_sol' I i hi hB (X.map f) hX
  rw [List.map_map] at h
  exact h

end ContiguousCake597.Approximate.HD

namespace ContiguousCake597.Approximate.HD

theorem hf_pad_boundary (I : SSInst) (hB : I.Boundary) (h8 : ∀ q, I.w q ≤ 8) :
    (padAll I).Boundary := by
  refine ⟨fun _ => by show 2 ≤ 8; omega, ?_⟩
  show ∀ x : Fin I.N → ℕ, (padAll I).InBox x → ∀ r : Fin I.N,
    (x r = 1 → I.lab (fun q => min (x q) (I.w q)) r = true) ∧
      (x r = 8 → I.lab (fun q => min (x q) (I.w q)) r = false)
  intro x hx r
  have hy : I.InBox (fun q => min (x q) (I.w q)) := by
    intro q
    have h1 := hx q
    have h2 := hB.1 q
    change 1 ≤ x q ∧ x q ≤ 8 at h1
    simp only
    omega
  have h2 := hB.1 r
  have h3 := h8 r
  refine ⟨fun h1 => (hB.2 _ hy r).1 ?_, fun h1 => (hB.2 _ hy r).2 ?_⟩
  · simp only [h1]; omega
  · simp only [h1]; omega

theorem hf_pad_sol (I : SSInst) (hB : I.Boundary) (X : List (Fin (padAll I).N → ℕ))
    (hX : (padAll I).Sol X) : I.Sol (X.map (fun x q => min (x q) (I.w q))) := by
  obtain ⟨hbox, hpair, hlab⟩ := hX
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    intro q
    have h1 := hbox c hc q
    have h2 := hB.1 q
    change 1 ≤ c q ∧ c q ≤ 8 at h1
    simp only
    omega
  · intro y hy z hz q
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hz
    have := hpair c hc d hd q
    simp only
    omega
  · intro q b
    obtain ⟨x, hx, hl⟩ := hlab q b
    exact ⟨_, List.mem_map_of_mem hx, hl⟩

theorem hf_foldList (l : List ℕ) : ∀ I : SSInst, I.Boundary → (∀ i ∈ l, i < I.N) →
    (foldList I l).Boundary ∧
      ∀ {α : Type} (f : α → (Fin (foldList I l).N → ℕ)) (X : List α), (foldList I l).Sol (X.map f) →
        I.Sol (X.map (fun x => unfoldList I l (f x))) := by
  induction l with
  | nil =>
    intro I hB _
    exact ⟨hB, fun f X hX => hX⟩
  | cons i is ih =>
    intro I hB hl
    have hi : i < I.N := hl i (by simp)
    have hB' := hf_fold_boundary I i hi hB
    obtain ⟨h1, h2⟩ := ih (applyFold I i) hB' (fun j hj => by
      have := hl j (by simp [hj]); show j < I.N + 1; omega)
    refine ⟨h1, fun f X hX => ?_⟩
    exact hf_fold_sol_comp I i hi hB (fun x => unfoldList (applyFold I i) is (f x)) X (h2 f X hX)

theorem hf_foldList_append (l1 l2 : List ℕ) : ∀ I : SSInst,
    foldList I (l1 ++ l2) = foldList (foldList I l1) l2 := by
  induction l1 with
  | nil => intro I; rfl
  | cons i is ih => intro I; exact ih (applyFold I i)

theorem hf_foldList_N (l : List ℕ) : ∀ I : SSInst, (foldList I l).N = I.N + l.length := by
  induction l with
  | nil => intro I; rfl
  | cons i is ih =>
    intro I
    show (foldList (applyFold I i) is).N = _
    rw [ih]; show I.N + 1 + is.length = I.N + (is.length + 1); omega

theorem hf_wAt_af (I : SSInst) (i q : ℕ) :
    wAt (applyFold I i) q =
      if q < I.N then (if q = i then fstep (wAt I q) else wAt I q) else if q = I.N then 8 else 0 := by
  by_cases h : q < I.N
  · rw [hf_wAt (applyFold I i) q (show q < I.N + 1 by omega), if_pos h, hf_wAt I q h]
    exact hf_af_w_lt I i ⟨q, _⟩ h
  · rw [if_neg h]
    by_cases h' : q = I.N
    · subst h'
      rw [if_pos rfl, hf_wAt (applyFold I i) I.N (show I.N < I.N + 1 by omega)]
      exact hf_af_w_last I i
    · rw [if_neg h']
      unfold wAt
      rw [dif_neg]
      show ¬ q < I.N + 1
      omega

theorem hf_wAt_rep (i n : ℕ) : ∀ I : SSInst, i < I.N → ∀ q,
    wAt (foldList I (List.replicate n i)) q =
      if q < I.N then (if q = i then fstep^[n] (wAt I q) else wAt I q)
        else if q < I.N + n then 8 else 0 := by
  induction n with
  | zero =>
    intro I _ q
    show wAt I q = _
    by_cases h : q < I.N
    · rw [if_pos h]; split_ifs <;> rfl
    · rw [if_neg h, if_neg (by omega)]; unfold wAt; rw [dif_neg h]
  | succ n ih =>
    intro I hi q
    show wAt (foldList (applyFold I i) (List.replicate n i)) q = _
    rw [ih (applyFold I i) (by show i < I.N + 1; omega) q]
    show (if q < I.N + 1 then (if q = i then fstep^[n] (wAt (applyFold I i) q)
      else wAt (applyFold I i) q) else if q < I.N + 1 + n then 8 else 0) = _
    rw [hf_wAt_af, Function.iterate_succ_apply]
    split_ifs <;> first | rfl | omega

theorem hf_nfold_le (W : ℕ) : fstep^[nfold W] W ≤ 8 := by
  induction W using Nat.strong_induction_on with
  | _ W ih =>
    rw [nfold]
    by_cases h : W ≤ 8
    · rw [dif_pos h]; exact h
    · rw [dif_neg h, Function.iterate_succ_apply]
      exact ih _ (by unfold fstep; omega)

theorem hf_ofFn_getD (I : SSInst) (k : ℕ) : (List.ofFn I.w).getD k 0 = wAt I k := by
  unfold wAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : k < I.N
  · rw [dif_pos h]; simp [h]
  · rw [dif_neg h]; simp [h]

theorem hf_plan_inv (I : SSInst) (k : ℕ) (hk : k ≤ I.N) :
    let J := foldList I ((List.range k).flatMap
      (fun i => List.replicate (nfold ((List.ofFn I.w).getD i 0)) i))
    I.N ≤ J.N ∧ ∀ q, q < J.N →
      ((q < k ∨ I.N ≤ q) → wAt J q ≤ 8) ∧ ((k ≤ q ∧ q < I.N) → wAt J q = wAt I q) := by
  induction k with
  | zero =>
    refine ⟨le_rfl, fun q hq => ⟨fun h => ?_, fun _ => rfl⟩⟩
    exfalso; change q < I.N at hq; omega
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    intro J
    have hJ : J = foldList (foldList I ((List.range k).flatMap
        (fun i => List.replicate (nfold ((List.ofFn I.w).getD i 0)) i)))
        (List.replicate (nfold (wAt I k)) k) := by
      show foldList I _ = _
      rw [List.range_succ, List.flatMap_append, hf_foldList_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hf_ofFn_getD]
    rw [hJ]
    set K := foldList I ((List.range k).flatMap
        (fun i => List.replicate (nfold ((List.ofFn I.w).getD i 0)) i)) with hK
    have hkK : k < K.N := by omega
    have hKk : wAt K k = wAt I k := (ih2 k hkK).2 ⟨le_rfl, by omega⟩
    rw [hf_foldList_N, List.length_replicate]
    refine ⟨by omega, fun q hq => ?_⟩
    rw [hf_wAt_rep k _ K hkK q]
    by_cases h1 : q < K.N
    · rw [if_pos h1]
      by_cases h2 : q = k
      · subst h2; rw [if_pos rfl, hKk]
        exact ⟨fun _ => hf_nfold_le _, fun h => absurd h.1 (by omega)⟩
      · rw [if_neg h2]
        have := ih2 q h1
        exact ⟨fun h => this.1 (by omega), fun h => this.2 ⟨by omega, h.2⟩⟩
    · rw [if_neg h1, if_pos (by omega)]
      exact ⟨fun _ => le_rfl, fun h => by omega⟩

theorem hf_plan_valid (I : SSInst) : ∀ i ∈ foldPlan (List.ofFn I.w), i < I.N := by
  intro i hi
  unfold foldPlan at hi
  rw [List.mem_flatMap] at hi
  obtain ⟨a, ha, hia⟩ := hi
  rw [List.mem_range, List.length_ofFn] at ha
  rw [(List.mem_replicate.1 hia).2]; exact ha

theorem hf_plan_w8 (I : SSInst) : ∀ q, (foldList I (foldPlan (List.ofFn I.w))).w q ≤ 8 := by
  have e : foldPlan (List.ofFn I.w) = (List.range I.N).flatMap
      (fun i => List.replicate (nfold ((List.ofFn I.w).getD i 0)) i) := by
    unfold foldPlan; rw [List.length_ofFn]
  have key : ∀ q, q < (foldList I (foldPlan (List.ofFn I.w))).N →
      wAt (foldList I (foldPlan (List.ofFn I.w))) q ≤ 8 := by
    rw [e]
    intro q hq
    exact ((hf_plan_inv I I.N le_rfl).2 q hq).1 (by omega)
  intro q
  have := key q.val q.isLt
  rwa [hf_wAt _ _ q.isLt] at this

theorem foldAll_w (I : SSInst) (h : I.Boundary) : ∀ i, (foldAll I).w i = 8 := fun _ => rfl

theorem foldAll_boundary (I : SSInst) (h : I.Boundary) : (foldAll I).Boundary :=
  hf_pad_boundary _ ((hf_foldList _ I h (hf_plan_valid I)).1) (hf_plan_w8 I)

theorem foldAll_sound (I : SSInst) (h : I.Boundary) (X : List (Fin (foldAll I).N → ℕ))
    (hX : (foldAll I).Sol X) : I.Sol (X.map (unfoldAll I)) := by
  exact (hf_foldList _ I h (hf_plan_valid I)).2 _ X
    (hf_pad_sol _ (hf_foldList _ I h (hf_plan_valid I)).1 X hX)

end ContiguousCake597.Approximate.HD

open ContiguousCake597.Approximate.HD in
theorem solution (I : SSInst) (h : I.Boundary) (X : List (Fin (foldAll I).N → ℕ))
    (hX : (foldAll I).Sol X) : I.Sol (X.map (unfoldAll I)) :=
  foldAll_sound I h X hX
