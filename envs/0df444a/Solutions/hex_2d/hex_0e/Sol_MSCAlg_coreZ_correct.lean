-- Prove2me | solution 1 for MSCAlg.coreZ_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:42:19.359924+00:00
-- url     : https://prove2.me/submissions/9d950235-f434-4cb5-87d7-a276d2dc6edf

import Definitions.hex_2e.hex_76.Def_MultiSpinCounting_Positive_MSCAlgDefs
import Theorems.hex_af.hex_4e.Thm_MultiSpinCounting_Positive_soundness
import Theorems.hex_c1.hex_53.Thm_MultiSpinCounting_Positive_self_reduction
noncomputable section

namespace MSCAlg
open MultiSpinCounting.Positive OnlineCRS.Combine

namespace EXT

variable {q : ℕ}

def Cone (L U : Fin q → Fin q → ℚ) : Set (Fin q → ℝ) :=
  {w | (∀ a, 0 < w a) ∧ ∀ a b, a ≠ b → (L a b : ℝ) * w b ≤ w a ∧ w a ≤ (U a b : ℝ) * w b}

def lfR (α β : Fin q → ℝ) (w : Fin q → ℝ) : ℝ := (∑ c, α c * w c) / ∑ c, β c * w c

def scaleS (S : Finset (Fin q)) (s : ℝ) (w : Fin q → ℝ) : Fin q → ℝ :=
  fun a => if a ∈ S then s * w a else w a

def Tight (L U : Fin q → Fin q → ℚ) (w : Fin q → ℝ) (j : Fin 4) (c p : Fin q) : Prop :=
  w c = (tightRatio L U j c p : ℝ) * w p

lemma U_pos {L U : Fin q → Fin q → ℚ} {w : Fin q → ℝ} (hw : w ∈ Cone L U) {a b : Fin q}
    (hab : a ≠ b) : (0 : ℝ) < U a b := by
  have h1 := (hw.2 a b hab).2
  have ha := hw.1 a
  have hb := hw.1 b
  by_contra h
  push Not at h
  nlinarith [mul_le_mul_of_nonneg_right h hb.le]

lemma sum_scaleS (S : Finset (Fin q)) (s : ℝ) (w α : Fin q → ℝ) :
    ∑ c, α c * scaleS S s w c = s * ∑ c ∈ S, α c * w c + ∑ c ∈ Sᶜ, α c * w c := by
  rw [← Finset.sum_add_sum_compl S, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro c hc
    simp only [scaleS, hc, if_true]
    ring
  · apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.mem_compl] at hc
    simp only [scaleS, hc, if_false]

lemma lfR_scale_le (α β : Fin q → ℝ) (hβ : ∀ c, 0 < β c) (w : Fin q → ℝ) (hw : ∀ a, 0 < w a)
    (S : Finset (Fin q)) (hS : S.Nonempty) (s : ℝ) (hs : 0 < s)
    (h : (s - 1) * ((∑ c ∈ S, α c * w c) * (∑ c ∈ Sᶜ, β c * w c) -
      (∑ c ∈ Sᶜ, α c * w c) * (∑ c ∈ S, β c * w c)) ≤ 0) :
    lfR α β (scaleS S s w) ≤ lfR α β w := by
  unfold lfR
  rw [sum_scaleS, sum_scaleS, ← Finset.sum_add_sum_compl S (fun c => α c * w c),
    ← Finset.sum_add_sum_compl S (fun c => β c * w c)]
  have hQ1 : 0 < ∑ c ∈ S, β c * w c := Finset.sum_pos (fun c _ => mul_pos (hβ c) (hw c)) hS
  have hQ2 : 0 ≤ ∑ c ∈ Sᶜ, β c * w c :=
    Finset.sum_nonneg (fun c _ => (mul_pos (hβ c) (hw c)).le)
  generalize ∑ c ∈ S, α c * w c = P1 at *
  generalize ∑ c ∈ Sᶜ, α c * w c = P2 at *
  generalize ∑ c ∈ S, β c * w c = Q1 at *
  generalize ∑ c ∈ Sᶜ, β c * w c = Q2 at *
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e : (s * P1 + P2) * (Q1 + Q2) - (P1 + P2) * (s * Q1 + Q2) =
      (s - 1) * (P1 * Q2 - P2 * Q1) := by ring
  linarith

lemma scaleS_mem (L U : Fin q → Fin q → ℚ) (w : Fin q → ℝ) (hw : w ∈ Cone L U)
    (S : Finset (Fin q)) (s : ℝ) (hs : 0 < s)
    (hcross : ∀ a ∈ S, ∀ b ∉ S, (L a b : ℝ) * w b ≤ s * w a ∧ s * w a ≤ (U a b : ℝ) * w b ∧
       (L b a : ℝ) * (s * w a) ≤ w b ∧ w b ≤ (U b a : ℝ) * (s * w a)) :
    scaleS S s w ∈ Cone L U := by
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · unfold scaleS
    split_ifs
    · exact mul_pos hs (hw.1 a)
    · exact hw.1 a
  · obtain ⟨h1, h2⟩ := hw.2 a b hab
    unfold scaleS
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp only [ha, hb, if_true, if_false]
    · exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h1 hs.le],
        by nlinarith [mul_le_mul_of_nonneg_left h2 hs.le]⟩
    · exact ⟨(hcross a ha b hb).1, (hcross a ha b hb).2.1⟩
    · exact ⟨(hcross b hb a ha).2.2.1, (hcross b hb a ha).2.2.2⟩
    · exact ⟨h1, h2⟩

lemma scale_step (L U : Fin q → Fin q → ℚ) (hL : ∀ a b, a ≠ b → 0 < L a b)
    (α β : Fin q → ℝ) (hβ : ∀ c, 0 < β c)
    (w : Fin q → ℝ) (hw : w ∈ Cone L U) (S : Finset (Fin q)) (a0 : Fin q) (ha0 : a0 ∈ S)
    (b0 : Fin q) (hb0 : b0 ∉ S) :
    ∃ s : ℝ, 0 < s ∧ scaleS S s w ∈ Cone L U ∧ lfR α β (scaleS S s w) ≤ lfR α β w ∧
      ∃ c, c ∉ S ∧ ∃ p ∈ S, ∃ j : Fin 4, Tight L U (scaleS S s w) j c p := by
  have hpos := hw.1
  have hne : ∀ a ∈ S, ∀ b ∉ S, a ≠ b := fun a ha b hb h => hb (h ▸ ha)
  have hLR : ∀ a b, a ≠ b → (0 : ℝ) < L a b := fun a b h => by exact_mod_cast hL a b h
  have hUR : ∀ a b, a ≠ b → (0 : ℝ) < U a b := fun a b h => U_pos hw h
  set T : Finset (Fin q × Fin q × Bool) := S ×ˢ (Sᶜ ×ˢ Finset.univ) with hTdef
  have hT : T.Nonempty := ⟨(a0, b0, true), by simp [T, ha0, hb0]⟩
  have hmemT : ∀ a ∈ S, ∀ b ∉ S, ∀ t : Bool, (a, b, t) ∈ T := by
    intro a ha b hb t; simp [T, ha, hb]
  have hSne : S.Nonempty := ⟨a0, ha0⟩
  by_cases hD : (∑ c ∈ S, α c * w c) * (∑ c ∈ Sᶜ, β c * w c) -
      (∑ c ∈ Sᶜ, α c * w c) * (∑ c ∈ S, β c * w c) ≤ 0
  · 
    let up : Fin q × Fin q × Bool → ℝ := fun x =>
      if x.2.2 then (U x.1 x.2.1 : ℝ) * w x.2.1 / w x.1 else w x.2.1 / ((L x.2.1 x.1 : ℝ) * w x.1)
    obtain ⟨x0, hx0T, hx0⟩ := T.exists_min_image up hT
    have hup1 : ∀ x ∈ T, 1 ≤ up x := by
      rintro ⟨a, b, t⟩ hx
      simp only [T, Finset.mem_product, Finset.mem_compl] at hx
      have hab := hne a hx.1 b hx.2.1
      cases t
      · simp only [up, Bool.false_eq_true, if_false]
        rw [one_le_div (mul_pos (hLR b a hab.symm) (hpos a))]
        exact (hw.2 b a hab.symm).1
      · simp only [up, if_true]
        rw [one_le_div (hpos a)]
        exact (hw.2 a b hab).2
    set s := up x0 with hs
    have hs1 : 1 ≤ s := hup1 x0 hx0T
    have hs0 : 0 < s := by linarith
    refine ⟨s, hs0, ?_, ?_, ?_⟩
    · apply scaleS_mem L U w hw S s hs0
      intro a ha b hb
      have hab := hne a ha b hb
      have e1 := hx0 (a, b, true) (hmemT a ha b hb true)
      have e2 := hx0 (a, b, false) (hmemT a ha b hb false)
      simp only [up, if_true, Bool.false_eq_true, if_false] at e1 e2
      have f1 : s * w a ≤ (U a b : ℝ) * w b := (le_div_iff₀ (hpos a)).mp e1
      have f2 : s * ((L b a : ℝ) * w a) ≤ w b :=
        (le_div_iff₀ (mul_pos (hLR b a hab.symm) (hpos a))).mp e2
      have g1 := (hw.2 a b hab).1
      have g2 := (hw.2 b a hab.symm).2
      have hwa := hpos a
      have hU := hUR b a hab.symm
      have k1 : w a ≤ s * w a := by nlinarith
      have k2 : (U b a : ℝ) * w a ≤ (U b a : ℝ) * (s * w a) := mul_le_mul_of_nonneg_left k1 hU.le
      have k3 : (L b a : ℝ) * (s * w a) = s * ((L b a : ℝ) * w a) := by ring
      refine ⟨by linarith, f1, by linarith, by linarith⟩
    · exact lfR_scale_le α β hβ w hpos S hSne s hs0 (by nlinarith)
    · obtain ⟨a, b, t⟩ := x0
      simp only [T, Finset.mem_product, Finset.mem_compl] at hx0T
      have hab := hne a hx0T.1 b hx0T.2.1
      refine ⟨b, hx0T.2.1, a, hx0T.1, ?_⟩
      cases t
      · refine ⟨0, ?_⟩
        simp only [Tight, scaleS, hx0T.1, hx0T.2.1, if_true, if_false, tightRatio]
        simp only [hs, up, Bool.false_eq_true, if_false]
        norm_num
        have := hLR b a hab.symm
        have := hpos a
        field_simp
      · refine ⟨3, ?_⟩
        simp only [Tight, scaleS, hx0T.1, hx0T.2.1, if_true, if_false, tightRatio]
        simp only [hs, up, if_true]
        norm_num
        have := hUR a b hab
        have := hpos a
        field_simp
  · 
    push Not at hD
    let lw : Fin q × Fin q × Bool → ℝ := fun x =>
      if x.2.2 then (L x.1 x.2.1 : ℝ) * w x.2.1 / w x.1 else w x.2.1 / ((U x.2.1 x.1 : ℝ) * w x.1)
    obtain ⟨x0, hx0T, hx0⟩ := T.exists_max_image lw hT
    have hlw1 : ∀ x ∈ T, lw x ≤ 1 := by
      rintro ⟨a, b, t⟩ hx
      simp only [T, Finset.mem_product, Finset.mem_compl] at hx
      have hab := hne a hx.1 b hx.2.1
      cases t
      · simp only [lw, Bool.false_eq_true, if_false]
        rw [div_le_one (mul_pos (hUR b a hab.symm) (hpos a))]
        exact (hw.2 b a hab.symm).2
      · simp only [lw, if_true]
        rw [div_le_one (hpos a)]
        exact (hw.2 a b hab).1
    have hlw0 : ∀ x ∈ T, 0 < lw x := by
      rintro ⟨a, b, t⟩ hx
      simp only [T, Finset.mem_product, Finset.mem_compl] at hx
      have hab := hne a hx.1 b hx.2.1
      have := hpos a
      have := hpos b
      have := hLR a b hab
      have := hUR b a hab.symm
      cases t
      · simp only [lw, Bool.false_eq_true, if_false]; positivity
      · simp only [lw, if_true]; positivity
    set s := lw x0 with hs
    have hs1 : s ≤ 1 := hlw1 x0 hx0T
    have hs0 : 0 < s := hlw0 x0 hx0T
    refine ⟨s, hs0, ?_, ?_, ?_⟩
    · apply scaleS_mem L U w hw S s hs0
      intro a ha b hb
      have hab := hne a ha b hb
      have e1 := hx0 (a, b, true) (hmemT a ha b hb true)
      have e2 := hx0 (a, b, false) (hmemT a ha b hb false)
      simp only [lw, if_true, Bool.false_eq_true, if_false] at e1 e2
      have f1 : (L a b : ℝ) * w b ≤ s * w a := (div_le_iff₀ (hpos a)).mp e1
      have f2 : w b ≤ s * ((U b a : ℝ) * w a) :=
        (div_le_iff₀ (mul_pos (hUR b a hab.symm) (hpos a))).mp e2
      have g1 := (hw.2 a b hab).2
      have g2 := (hw.2 b a hab.symm).1
      have hwa := hpos a
      have hL' := hLR b a hab.symm
      have k1 : s * w a ≤ w a := by nlinarith
      have k2 : (L b a : ℝ) * (s * w a) ≤ (L b a : ℝ) * w a := mul_le_mul_of_nonneg_left k1 hL'.le
      have k3 : (U b a : ℝ) * (s * w a) = s * ((U b a : ℝ) * w a) := by ring
      refine ⟨f1, by linarith, by linarith, by linarith⟩
    · exact lfR_scale_le α β hβ w hpos S hSne s hs0 (by nlinarith)
    · obtain ⟨a, b, t⟩ := x0
      simp only [T, Finset.mem_product, Finset.mem_compl] at hx0T
      have hab := hne a hx0T.1 b hx0T.2.1
      refine ⟨b, hx0T.2.1, a, hx0T.1, ?_⟩
      cases t
      · refine ⟨1, ?_⟩
        simp only [Tight, scaleS, hx0T.1, hx0T.2.1, if_true, if_false, tightRatio]
        simp only [hs, lw, Bool.false_eq_true, if_false]
        norm_num
        have := hUR b a hab.symm
        have := hpos a
        field_simp
      · refine ⟨2, ?_⟩
        simp only [Tight, scaleS, hx0T.1, hx0T.2.1, if_true, if_false, tightRatio]
        simp only [hs, lw, if_true]
        norm_num
        have := hLR a b hab
        have := hpos a
        field_simp

lemma grow (L U : Fin q → Fin q → ℚ) (hL : ∀ a b, a ≠ b → 0 < L a b)
    (α β : Fin q → ℝ) (hβ : ∀ c, 0 < β c) (r : Fin q) (w : Fin q → ℝ) (hw : w ∈ Cone L U) :
    ∀ k, k + 1 ≤ q → ∃ w' ∈ Cone L U, lfR α β w' ≤ lfR α β w ∧
      ∃ S : Finset (Fin q), r ∈ S ∧ S.card = k + 1 ∧
      ∃ (π : Fin q → Fin q) (κ : Fin q → Fin 4) (d : Fin q → ℕ), d r = 0 ∧
        (∀ c ∈ S, d c ≤ k) ∧
        (∀ c ∈ S, c ≠ r → π c ∈ S ∧ d (π c) + 1 = d c ∧ Tight L U w' (κ c) c (π c)) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨w, hw, le_rfl, {r}, Finset.mem_singleton_self r, by simp, id, fun _ => 0,
      fun _ => 0, rfl, fun _ _ => le_rfl, ?_⟩
    intro c hc hcr
    exact absurd (Finset.mem_singleton.mp hc) hcr
  | succ k ih =>
    intro hk
    obtain ⟨w1, hw1, hF1, S, hrS, hcard, π, κ, d, hdr, hdk, htree⟩ := ih (by omega)
    obtain ⟨b0, hb0⟩ : ∃ b, b ∉ S := by
      by_contra h
      push Not at h
      have : S = Finset.univ := Finset.eq_univ_of_forall h
      rw [this, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨s, hs0, hw2, hF2, c, hcS, p, hpS, j, hj⟩ :=
      scale_step L U hL α β hβ w1 hw1 S r hrS b0 hb0
    have hcr : r ≠ c := fun h => hcS (h ▸ hrS)
    refine ⟨scaleS S s w1, hw2, le_trans hF2 hF1, insert c S, Finset.mem_insert_of_mem hrS,
      by rw [Finset.card_insert_of_notMem hcS, hcard], Function.update π c p,
      Function.update κ c j, Function.update d c (d p + 1), ?_, ?_, ?_⟩
    · rw [Function.update_of_ne hcr]; exact hdr
    · intro x hx
      rcases Finset.mem_insert.mp hx with h | h
      · subst h; simp only [Function.update_self]; have := hdk p hpS; omega
      · have hxc : x ≠ c := fun e => hcS (e ▸ h)
        rw [Function.update_of_ne hxc]; have := hdk x h; omega
    · intro x hx hxr
      rcases Finset.mem_insert.mp hx with h | h
      · subst h
        have hpc : p ≠ x := fun e => hcS (e ▸ hpS)
        refine ⟨?_, ?_, ?_⟩
        · rw [Function.update_self]; exact Finset.mem_insert_of_mem hpS
        · rw [Function.update_self, Function.update_self, Function.update_of_ne hpc]
        · rw [Function.update_self, Function.update_self]; exact hj
      · have hxc : x ≠ c := fun e => hcS (e ▸ h)
        obtain ⟨h1, h2, h3⟩ := htree x h hxr
        have hpc : π x ≠ c := fun e => hcS (e ▸ h1)
        simp only [Function.update_of_ne hxc, Function.update_of_ne hpc]
        refine ⟨Finset.mem_insert_of_mem h1, h2, ?_⟩
        unfold Tight at h3 ⊢
        simp only [scaleS, h, h1, if_true]
        rw [h3]; ring

lemma iter_eq (L U : Fin q → Fin q → ℚ) (r : Fin q) (π : Fin q → Fin q) (κ : Fin q → Fin 4)
    (d : Fin q → ℕ) (w : Fin q → ℝ) (hw : ∀ a, 0 < w a)
    (hd : ∀ c, c ≠ r → d (π c) + 1 = d c ∧ Tight L U w (κ c) c (π c)) :
    ∀ k c, d c < k → (((candStep L U r π κ)^[k] (fun _ => 1) c : ℚ) : ℝ) = w c / w r := by
  intro k
  induction k with
  | zero => intro c h; omega
  | succ k ih =>
    intro c hc
    rw [Function.iterate_succ_apply']
    by_cases hcr : c = r
    · subst hcr
      simp only [candStep, if_true, Rat.cast_one]
      exact (div_self (hw c).ne').symm
    · simp only [candStep, hcr, if_false]
      obtain ⟨h1, h2⟩ := hd c hcr
      push_cast
      rw [ih (π c) (by omega)]
      unfold Tight at h2
      rw [h2]; ring

lemma castQ_mem (L U : Fin q → Fin q → ℚ) (z : Fin q → ℚ) :
    InRatioSetQ L U z ↔ (fun a => (z a : ℝ)) ∈ ratioSet L U := by
  unfold InRatioSetQ ratioSet
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a => by exact_mod_cast h1 a, by exact_mod_cast h2, fun a b hab => ?_⟩
    obtain ⟨h4, h5⟩ := h3 a b hab
    exact ⟨by exact_mod_cast h4, by exact_mod_cast h5⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a => by exact_mod_cast h1 a, by exact_mod_cast h2, fun a b hab => ?_⟩
    obtain ⟨h4, h5⟩ := h3 a b hab
    exact ⟨by exact_mod_cast h4, by exact_mod_cast h5⟩

lemma ratioSet_pos (L U : Fin q → Fin q → ℚ) (hL : ∀ a b, a ≠ b → 0 < L a b)
    (z : Fin q → ℝ) (hz : z ∈ ratioSet L U) : ∀ a, 0 < z a := by
  obtain ⟨h0, h1, h2⟩ := hz
  obtain ⟨b, hb⟩ : ∃ b, 0 < z b := by
    by_contra h
    push Not at h
    have : ∑ a, z a ≤ 0 := Finset.sum_nonpos (fun a _ => h a)
    linarith
  intro a
  by_cases hab : a = b
  · subst hab; exact hb
  · have h3 := (h2 a b hab).1
    have h4 : (0:ℝ) < L a b := by exact_mod_cast hL a b hab
    exact lt_of_lt_of_le (mul_pos h4 hb) h3

lemma normalize_mem (L U : Fin q → Fin q → ℚ) (w : Fin q → ℝ) (hw : w ∈ Cone L U)
    (hW : 0 < ∑ d, w d) : (fun a => w a / ∑ d, w d) ∈ ratioSet L U := by
  refine ⟨fun a => (div_pos (hw.1 a) hW).le, ?_, fun a b hab => ?_⟩
  · rw [← Finset.sum_div]; exact div_self hW.ne'
  · obtain ⟨h1, h2⟩ := hw.2 a b hab
    simp only
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right h1 hW.le, div_le_div_of_nonneg_right h2 hW.le⟩

lemma lfR_div (α β w : Fin q → ℝ) (t : ℝ) (ht : t ≠ 0) :
    lfR α β (fun a => w a / t) = lfR α β w := by
  unfold lfR
  simp_rw [mul_div_assoc']
  rw [← Finset.sum_div, ← Finset.sum_div, div_div_div_cancel_right₀ ht]

lemma key (hq : 0 < q) (L U : Fin q → Fin q → ℚ) (hL : ∀ a b, a ≠ b → 0 < L a b)
    (α β : Fin q → ℝ) (hβ : ∀ c, 0 < β c) (z : Fin q → ℝ) (hz : z ∈ ratioSet L U) :
    ∃ c ∈ feasibleCands L U, lfR α β (fun a => (c a : ℝ)) ≤ lfR α β z := by
  have hzC : z ∈ Cone L U := ⟨ratioSet_pos L U hL z hz, fun a b hab => hz.2.2 a b hab⟩
  set r : Fin q := ⟨0, hq⟩
  obtain ⟨w, hw, hF, S, hrS, hcard, π, κ, d, hdr, hdk, htree⟩ :=
    grow L U hL α β hβ r z hzC (q - 1) (by omega)
  have hS : S = Finset.univ :=
    Finset.eq_univ_of_card S (by rw [hcard, Fintype.card_fin]; omega)
  have hmem : ∀ c, c ∈ S := fun c => hS ▸ Finset.mem_univ c
  have hiter := iter_eq L U r π κ d w hw.1
    (fun c hc => by obtain ⟨_, h1, h2⟩ := htree c (hmem c) hc; exact ⟨h1, h2⟩) q
  have hg : ∀ c, ((candRaw L U r π κ c : ℚ) : ℝ) = w c / w r := fun c =>
    hiter c (by have := hdk c (hmem c); omega)
  have hWpos : 0 < ∑ d, w d := Finset.sum_pos (fun a _ => hw.1 a) ⟨r, Finset.mem_univ _⟩
  have hn : (fun a => ((normalizeQ (candRaw L U r π κ) a : ℚ) : ℝ)) = fun a => w a / ∑ d, w d := by
    funext a
    simp only [normalizeQ]
    push_cast
    simp only [hg]
    rw [← Finset.sum_div]
    have := hw.1 r
    field_simp
  refine ⟨normalizeQ (candRaw L U r π κ), ?_, ?_⟩
  · unfold feasibleCands
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_image.mpr ⟨(r, π, κ), Finset.mem_univ _, rfl⟩, ?_⟩
    rw [castQ_mem, hn]
    exact normalize_mem L U w hw hWpos
  · rw [hn, lfR_div α β w _ hWpos.ne']
    exact hF

end EXT

open EXT in

theorem ext_minmax {q : ℕ} (hq : 0 < q) (L U : Fin q → Fin q → ℚ)
    (hL : ∀ a b, a ≠ b → 0 < L a b) (hne : (ratioSet L U).Nonempty)
    (α β : Fin q → ℚ) (hα : ∀ c, 0 ≤ α c) (hβ : ∀ c, 0 < β c) :
    IsLeast ((fun z : Fin q → ℝ => (∑ c, (α c : ℝ) * z c) / ∑ c, (β c : ℝ) * z c) '' ratioSet L U)
      ((candMin L U α β : ℚ) : ℝ) ∧
    IsGreatest ((fun z : Fin q → ℝ => (∑ c, (α c : ℝ) * z c) / ∑ c, (β c : ℝ) * z c) '' ratioSet L U)
      ((candMax L U α β : ℚ) : ℝ) := by
  classical
  have hβR : ∀ c, (0:ℝ) < β c := fun c => by exact_mod_cast hβ c
  have hFQ : ∀ c : Fin q → ℚ, lfR (fun c => (α c : ℝ)) (fun c => (β c : ℝ)) (fun a => (c a : ℝ))
      = ((lfQ α β c : ℚ) : ℝ) := by
    intro c; simp only [lfR, lfQ]; push_cast; rfl
  have hneg : ∀ w, lfR (fun c => -(α c : ℝ)) (fun c => (β c : ℝ)) w
      = -lfR (fun c => (α c : ℝ)) (fun c => (β c : ℝ)) w := by
    intro w; simp only [lfR, neg_mul, Finset.sum_neg_distrib, neg_div]
  have hmemR : ∀ c ∈ feasibleCands L U, (fun a => (c a : ℝ)) ∈ ratioSet L U :=
    fun c hc => (castQ_mem L U c).mp (Finset.mem_filter.mp hc).2
  obtain ⟨z0, hz0⟩ := hne
  obtain ⟨c0, hc0, -⟩ := key hq L U hL (fun c => (α c : ℝ)) (fun c => (β c : ℝ)) hβR z0 hz0
  have hNE : (feasibleCands L U).Nonempty := ⟨c0, hc0⟩
  have hminI : candMin L U α β ∈ (feasibleCands L U).image (lfQ α β) := by
    unfold candMin; rw [dif_pos hNE]; exact Finset.min'_mem _ _
  have hminL : ∀ c ∈ feasibleCands L U, candMin L U α β ≤ lfQ α β c := by
    intro c hc
    unfold candMin; rw [dif_pos hNE]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hc)
  have hmaxI : candMax L U α β ∈ (feasibleCands L U).image (lfQ α β) := by
    unfold candMax; rw [dif_pos hNE]; exact Finset.max'_mem _ _
  have hmaxL : ∀ c ∈ feasibleCands L U, lfQ α β c ≤ candMax L U α β := by
    intro c hc
    unfold candMax; rw [dif_pos hNE]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hc)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hminI
    refine ⟨_, hmemR c hc, ?_⟩
    change lfR _ _ _ = _
    rw [hFQ, hce]
  · rintro y ⟨z, hz, rfl⟩
    obtain ⟨c, hc, hle⟩ := key hq L U hL (fun c => (α c : ℝ)) (fun c => (β c : ℝ)) hβR z hz
    change _ ≤ lfR _ _ _
    rw [hFQ] at hle
    have := hminL c hc
    have h' : ((candMin L U α β : ℚ) : ℝ) ≤ ((lfQ α β c : ℚ) : ℝ) := by exact_mod_cast this
    linarith
  · obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hmaxI
    refine ⟨_, hmemR c hc, ?_⟩
    change lfR _ _ _ = _
    rw [hFQ, hce]
  · rintro y ⟨z, hz, rfl⟩
    obtain ⟨c, hc, hle⟩ := key hq L U hL (fun c => -(α c : ℝ)) (fun c => (β c : ℝ)) hβR z hz
    change lfR _ _ _ ≤ _
    rw [hneg, hneg, hFQ] at hle
    have := hmaxL c hc
    have h' : ((lfQ α β c : ℚ) : ℝ) ≤ ((candMax L U α β : ℚ) : ℝ) := by exact_mod_cast this
    linarith

end MSCAlg

end

noncomputable section

namespace MSCAlg
open MultiSpinCounting.Positive OnlineCRS.Combine
namespace ALGM

theorem roundStep_pos (P : ℕ) (x : ℝ) : (0:ℝ) < (roundStep P x : ℝ) := by
  unfold roundStep; push_cast; positivity

theorem roundStep_le (P : ℕ) (hP : 1 ≤ P) {x : ℝ} (hx : 0 < x) : (roundStep P x : ℝ) ≤ x := by
  unfold roundStep roundExponent
  push_cast
  set e : ℤ := ⌊Real.log x / Real.log 2⌋
  have he : (e:ℝ) ≤ Real.logb 2 x := Int.floor_le _
  have h2 : (2:ℝ)^(e:ℝ) ≤ x := (Real.le_logb_iff_rpow_le (by norm_num) hx).1 he
  calc (2:ℝ)^(e - (P:ℤ) + 1) ≤ (2:ℝ)^e := zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = (2:ℝ)^(e:ℝ) := (Real.rpow_intCast 2 e).symm
    _ ≤ x := h2

theorem roundDown_cast (P : ℕ) (x : ℝ) :
    (roundDown P x : ℝ) = (roundStep P x : ℝ) * (⌊x / (roundStep P x : ℝ)⌋ : ℝ) := by
  unfold roundDown; push_cast; ring

theorem roundDown_pos (P : ℕ) (hP : 1 ≤ P) {x : ℝ} (hx : 0 < x) : (0:ℝ) < (roundDown P x : ℝ) := by
  rw [roundDown_cast]
  have hs := roundStep_pos P x
  have h1 : (1:ℝ) ≤ x / (roundStep P x : ℝ) := by
    rw [le_div_iff₀ hs]; simpa using roundStep_le P hP hx
  have h2 : (1:ℤ) ≤ ⌊x / (roundStep P x : ℝ)⌋ := Int.le_floor.2 (by simpa using h1)
  have h3 : (1:ℝ) ≤ (⌊x / (roundStep P x : ℝ)⌋ : ℝ) := by exact_mod_cast h2
  positivity

theorem finiteMin_le {q : ℕ} (f : Fin q → ℚ) (c : Fin q) : finiteMin f ≤ f c := by
  classical
  have hne : (Finset.univ.image f).Nonempty := ⟨f c, Finset.mem_image_of_mem f (Finset.mem_univ c)⟩
  unfold finiteMin
  rw [dif_pos hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ c))

theorem le_finiteMax {q : ℕ} (f : Fin q → ℚ) (c : Fin q) : f c ≤ finiteMax f := by
  classical
  have hne : (Finset.univ.image f).Nonempty := ⟨f c, Finset.mem_image_of_mem f (Finset.mem_univ c)⟩
  unfold finiteMax
  rw [dif_pos hne]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem f (Finset.mem_univ c))

theorem exists_finiteMin {q : ℕ} (hq : 0 < q) (f : Fin q → ℚ) : ∃ c, finiteMin f = f c := by
  classical
  have hne : (Finset.univ.image f).Nonempty :=
    ⟨f ⟨0, hq⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  unfold finiteMin
  rw [dif_pos hne]
  obtain ⟨c, -, hc⟩ := Finset.mem_image.1 (Finset.min'_mem _ hne)
  exact ⟨c, hc.symm⟩

theorem exists_finiteMax {q : ℕ} (hq : 0 < q) (f : Fin q → ℚ) : ∃ c, finiteMax f = f c := by
  classical
  have hne : (Finset.univ.image f).Nonempty :=
    ⟨f ⟨0, hq⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  unfold finiteMax
  rw [dif_pos hne]
  obtain ⟨c, -, hc⟩ := Finset.mem_image.1 (Finset.max'_mem _ hne)
  exact ⟨c, hc.symm⟩

theorem cast_ite' (p : Prop) [Decidable p] (x y : ℚ) :
    (((if p then x else y : ℚ)) : ℝ) = if p then (x : ℝ) else (y : ℝ) := by
  split_ifs <;> rfl

attribute [local simp] cast_ite'

def rset {q : ℕ} (L U : Fin q → Fin q → ℚ) : Set (Fin q → ℝ) :=
  {z | (∀ a, 0 ≤ z a) ∧ ∑ a, z a = 1 ∧
    ∀ a b, b ≠ a → (L a b : ℝ) * z b ≤ z a ∧ z a ≤ (U a b : ℝ) * z b}

theorem row_neg {q : ℕ} (a : Fin q) (z : Fin q → ℝ) :
    ∑ c, (((if c = a then -1 else 0 : ℚ)) : ℝ) * z c = - z a := by
  simp [ite_mul]

theorem row_L {q : ℕ} (a b : Fin q) (l : ℚ) (z : Fin q → ℝ) :
    ∑ c, ((((if c = b then l else 0) - (if c = a then 1 else 0) : ℚ)) : ℝ) * z c
      = (l : ℝ) * z b - z a := by
  simp [sub_mul, ite_mul, Finset.sum_sub_distrib]

theorem row_U {q : ℕ} (a b : Fin q) (u : ℚ) (z : Fin q → ℝ) :
    ∑ c, ((((if c = a then 1 else 0) - (if c = b then u else 0) : ℚ)) : ℝ) * z c
      = z a - (u : ℝ) * z b := by
  simp [sub_mul, ite_mul, Finset.sum_sub_distrib]

theorem polySet_makePoly_nbr {n q : ℕ} (Φ : Instance n q ℚ) (v : Fin n)
    (L U : Fin q → Fin q → ℚ) (h : (neighbors Φ v).Nonempty) :
    polySet (makePoly Φ v L U) = rset L U := by
  ext z
  simp only [polySet, makePoly, if_pos h, Set.mem_ofPred_eq, rset]
  constructor
  · intro H
    refine ⟨fun a => ?_, ?_, fun a b hba => ⟨?_, ?_⟩⟩
    · have := H _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨a, List.mem_finRange a, rfl⟩)))
      rw [row_neg] at this; push_cast at this; linarith
    · have h1 := H (fun _ => 1, 1) (List.mem_append_left _ (List.mem_append_right _ (by simp)))
      have h2 := H (fun _ => -1, -1) (List.mem_append_left _ (List.mem_append_right _ (by simp)))
      simp only [Rat.cast_one, one_mul, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib] at h1 h2
      linarith
    · have := H _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, List.mem_finRange a,
        List.mem_flatMap.2 ⟨b, List.mem_filter.2 ⟨List.mem_finRange b, by simpa using hba⟩,
          List.mem_cons_self⟩⟩))
      rw [row_L] at this; push_cast at this; linarith
    · have := H _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, List.mem_finRange a,
        List.mem_flatMap.2 ⟨b, List.mem_filter.2 ⟨List.mem_finRange b, by simpa using hba⟩,
          List.mem_cons_of_mem _ List.mem_cons_self⟩⟩))
      rw [row_U] at this; push_cast at this; linarith
  · rintro ⟨h0, h1, h2⟩ r hr
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
      List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (⟨a, rfl⟩ | rfl | rfl) | ⟨a, b, hba, rfl | rfl⟩
    · rw [row_neg]; push_cast; linarith [h0 a]
    · simp [h1]
    · simp [h1]
    · rw [row_L]; push_cast; linarith [(h2 a b (by simpa using hba)).1]
    · rw [row_U]; push_cast; linarith [(h2 a b (by simpa using hba)).2]

theorem polySet_makePoly_iso {n q : ℕ} (Φ : Instance n q ℚ) (v : Fin n)
    (L U : Fin q → Fin q → ℚ) (h : ¬ (neighbors Φ v).Nonempty) :
    polySet (makePoly Φ v L U) =
      {fun a => ((Φ.field v a / ∑ c, Φ.field v c : ℚ) : ℝ)} := by
  ext z
  simp only [polySet, makePoly, if_neg h, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro H
    funext a
    have h1 := H _ (List.mem_flatMap.2 ⟨a, List.mem_finRange a, List.mem_cons_self⟩)
    have h2 := H _ (List.mem_flatMap.2 ⟨a, List.mem_finRange a,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
    simp only [cast_ite', Rat.cast_one, Rat.cast_zero, Rat.cast_neg, ite_mul, one_mul, zero_mul,
      neg_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1 h2
    linarith
  · rintro rfl r hr
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    obtain ⟨a, rfl | rfl⟩ := hr
    · simp [ite_mul]
    · simp [ite_mul]

theorem mem_neighbors {n q : ℕ} {R : Type} (Φ : Instance n q R) (v u : Fin n) :
    u ∈ neighbors Φ v ↔ u ∈ Φ.active ∧ Φ.graph.Adj v u := by
  classical
  unfold neighbors
  simp [Finset.mem_filter]

theorem child_active {n q : ℕ} {R : Type} [Mul R] (Φ : Instance n q R) (v i : Fin n)
    (a b : Fin q) : (child Φ v i a b).active = Φ.active.erase v := rfl

theorem isPositive_child {n q : ℕ} (Φ : Instance n q ℚ) (hΦ : IsPositive Φ) (v i : Fin n)
    (hv : v ∈ Φ.active) (a b : Fin q) : IsPositive (child Φ v i a b) := by
  classical
  refine ⟨fun u hu c => ?_, fun u hu w hw h => ?_⟩
  · rw [child_active, Finset.mem_erase] at hu
    have hu' := hu.2
    show 0 < (if u ∈ neighbors Φ v then
      if u < i then Φ.interaction v u a c * Φ.field u c
      else if i < u then Φ.interaction v u b c * Φ.field u c
      else Φ.field u c else Φ.field u c)
    split_ifs with h1 h2 h3
    · exact mul_pos (((hΦ.2 v hv u hu' ((mem_neighbors Φ v u).1 h1).2)).1 _ _) (hΦ.1 u hu' c)
    · exact mul_pos (((hΦ.2 v hv u hu' ((mem_neighbors Φ v u).1 h1).2)).1 _ _) (hΦ.1 u hu' c)
    · exact hΦ.1 u hu' c
    · exact hΦ.1 u hu' c
  · rw [child_active, Finset.mem_erase] at hu hw
    exact hΦ.2 u hu.2 w hw.2 h

theorem mem_child_active {n q : ℕ} (Φ : Instance n q ℚ) (v i : Fin n) (a b : Fin q)
    (hi : i ∈ neighbors Φ v) : i ∈ (child Φ v i a b).active := by
  rw [child_active, Finset.mem_erase]
  obtain ⟨h1, h2⟩ := (mem_neighbors Φ v i).1 hi
  exact ⟨fun h => (h ▸ h2 : Φ.graph.Adj v v).ne rfl, h1⟩

theorem mediant_lower {q : ℕ} (α β p : Fin q → ℝ) (m : ℝ) (hp : ∀ c, 0 ≤ p c)
    (hβ : 0 < ∑ c, β c * p c) (hm : ∀ c, m * β c ≤ α c) :
    m ≤ (∑ c, α c * p c) / ∑ c, β c * p c := by
  rw [le_div_iff₀ hβ, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => by
    have := mul_le_mul_of_nonneg_right (hm c) (hp c); linarith

theorem mediant_upper {q : ℕ} (α β p : Fin q → ℝ) (M : ℝ) (hp : ∀ c, 0 ≤ p c)
    (hβ : 0 < ∑ c, β c * p c) (hM : ∀ c, α c ≤ M * β c) :
    (∑ c, α c * p c) / ∑ c, β c * p c ≤ M := by
  rw [div_le_iff₀ hβ, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => by
    have := mul_le_mul_of_nonneg_right (hM c) (hp c); linarith

theorem intlog_cast (x : ℚ) (hx : 0 < x) : Int.log 2 (x : ℝ) = Int.log 2 x := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  apply le_antisymm
  · rw [← Int.zpow_le_iff_le_log (by norm_num) hx]
    have := Int.zpow_log_le_self (b := 2) (r := (x:ℝ)) (by norm_num) hx'
    rw [← Rat.cast_le (K := ℝ)]; push_cast; simpa using this
  · rw [← Int.zpow_le_iff_le_log (by norm_num) hx']
    have := Int.zpow_log_le_self (b := 2) (r := x) (by norm_num) hx
    have h2 : ((((2:ℕ):ℚ) ^ Int.log 2 x : ℚ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast this
    push_cast at h2; simpa using h2

theorem roundExponent_eq (x : ℚ) (hx : 0 < x) : roundExponent (x : ℝ) = Int.log 2 x := by
  have hx' : (0:ℝ) ≤ x := by exact_mod_cast hx.le
  unfold roundExponent
  rw [Real.log_div_log, ← intlog_cast x hx]
  have := Real.floor_logb_natCast (b := 2) hx'
  simpa using this

theorem ratioSet_congr {q : ℕ} {L U L' U' : Fin q → Fin q → ℚ}
    (hL : ∀ a b, a ≠ b → L a b = L' a b) (hU : ∀ a b, a ≠ b → U a b = U' a b) :
    ratioSet L U = ratioSet L' U' := by
  ext z
  simp only [ratioSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, fun a b hab => by rw [← hL a b hab, ← hU a b hab]; exact h2 a b hab⟩
  · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, fun a b hab => by rw [hL a b hab, hU a b hab]; exact h2 a b hab⟩

theorem rset_eq {q : ℕ} (L U : Fin q → Fin q → ℚ) : rset L U = ratioSet L U := by
  ext z
  simp only [rset, ratioSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, fun a b hab => h2 a b (Ne.symm hab)⟩
  · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, fun a b hab => h2 a b (Ne.symm hab)⟩

theorem ratioSet_iso {q : ℕ} (hq : 0 < q) (f : Fin q → ℚ) (hf : ∀ a, 0 < f a)
    (L U : Fin q → Fin q → ℚ) (hL : ∀ a b, a ≠ b → L a b = f a / f b)
    (hU : ∀ a b, a ≠ b → U a b = f a / f b) :
    ratioSet L U = {fun a => ((f a / ∑ c, f c : ℚ) : ℝ)} := by
  have hF : ∀ a, (0:ℝ) < (f a : ℝ) := fun a => Rat.cast_pos.2 (hf a)
  have hS : (0:ℝ) < ∑ c, (f c : ℝ) :=
    Finset.sum_pos (fun c _ => hF c) ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  ext z
  simp only [ratioSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have hrel : ∀ a b, z a * (f b : ℝ) = (f a : ℝ) * z b := by
      intro a b
      by_cases hab : a = b
      · subst hab; ring
      · have h := h2 a b hab
        rw [hL a b hab, hU a b hab] at h
        have he : z a = ((f a / f b : ℚ) : ℝ) * z b := le_antisymm h.2 h.1
        rw [he]; push_cast; field_simp [(hF b).ne']
    funext a
    have hsum : z a * ∑ c, (f c : ℝ) = (f a : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ c, z a * (f c : ℝ) = ∑ c, (f a : ℝ) * z c := Finset.sum_congr rfl fun c _ => hrel a c
        _ = (f a : ℝ) := by rw [← Finset.mul_sum, h1, mul_one]
    push_cast
    rw [eq_div_iff hS.ne']; exact hsum
  · rintro rfl
    refine ⟨fun a => ?_, ?_, fun a b hab => ?_⟩
    · push_cast; exact (div_pos (hF a) hS).le
    · push_cast; rw [← Finset.sum_div]; exact div_self hS.ne'
    · rw [hL a b hab, hU a b hab]
      have : ((f a / f b : ℚ) : ℝ) * (((f b / ∑ c, f c : ℚ)) : ℝ) = ((f a / ∑ c, f c : ℚ) : ℝ) := by
        push_cast; field_simp [(hF b).ne']
      rw [this]; exact ⟨le_rfl, le_rfl⟩

theorem polySet_makePoly_eq {n q : ℕ} (hq : 0 < q) (Φ : Instance n q ℚ) (v : Fin n)
    (hf : ∀ a, 0 < Φ.field v a) (Lp Up Lm Um : Fin q → Fin q → ℚ)
    (hL : ∀ a b, a ≠ b → Lp a b = Lm a b) (hU : ∀ a b, a ≠ b → Up a b = Um a b)
    (hiso : ¬ (neighbors Φ v).Nonempty → ∀ a b, a ≠ b →
      Lm a b = Φ.field v a / Φ.field v b ∧ Um a b = Φ.field v a / Φ.field v b) :
    polySet (makePoly Φ v Lp Up) = ratioSet Lm Um := by
  by_cases hn : (neighbors Φ v).Nonempty
  · rw [polySet_makePoly_nbr Φ v Lp Up hn, rset_eq]; exact ratioSet_congr hL hU
  · rw [polySet_makePoly_iso Φ v Lp Up hn]
    exact (ratioSet_iso hq _ hf Lm Um (fun a b h => (hiso hn a b h).1)
      (fun a b h => (hiso hn a b h).2)).symm

theorem sum_pos_of_mem {q : ℕ} {L U : Fin q → Fin q → ℚ} {z : Fin q → ℝ} (hz : z ∈ ratioSet L U)
    (α : Fin q → ℚ) (hα : ∀ c, 0 < α c) : 0 < ∑ c, (α c : ℝ) * z c := by
  obtain ⟨h0, h1, -⟩ := hz
  obtain ⟨c, hc⟩ : ∃ c, 0 < z c := by
    by_contra H; push Not at H
    have : ∑ a, z a ≤ 0 := Finset.sum_nonpos fun b _ => H b
    linarith
  refine lt_of_lt_of_le (mul_pos (Rat.cast_pos.2 (hα c)) hc) ?_
  exact Finset.single_le_sum (f := fun c => (α c : ℝ) * z c)
    (fun d _ => mul_nonneg (Rat.cast_pos.2 (hα d)).le (h0 d)) (Finset.mem_univ c)

theorem finiteMin_pos {q : ℕ} (hq : 0 < q) (f : Fin q → ℚ) (hf : ∀ c, 0 < f c) : 0 < finiteMin f := by
  obtain ⟨c, hc⟩ := exists_finiteMin hq f; rw [hc]; exact hf c

theorem finiteMax_pos {q : ℕ} (hq : 0 < q) (f : Fin q → ℚ) (hf : ∀ c, 0 < f c) : 0 < finiteMax f := by
  obtain ⟨c, hc⟩ := exists_finiteMax hq f; rw [hc]; exact hf c

theorem cand_facts {q : ℕ} (hq : 0 < q) (L U : Fin q → Fin q → ℚ)
    (hL : ∀ a b, a ≠ b → 0 < L a b) (hne : (ratioSet L U).Nonempty)
    (α β : Fin q → ℚ) (hα : ∀ c, 0 < α c) (hβ : ∀ c, 0 < β c) :
    sInf ((fun z : Fin q → ℝ => (∑ c, (α c : ℝ) * z c) / ∑ c, (β c : ℝ) * z c) '' ratioSet L U)
      = ((candMin L U α β : ℚ) : ℝ) ∧
    sSup ((fun z : Fin q → ℝ => (∑ c, (α c : ℝ) * z c) / ∑ c, (β c : ℝ) * z c) '' ratioSet L U)
      = ((candMax L U α β : ℚ) : ℝ) ∧
    0 < candMin L U α β ∧ candMin L U α β ≤ candMax L U α β := by
  obtain ⟨hmin, hmax⟩ := ext_minmax hq L U hL hne α β (fun c => (hα c).le) hβ
  refine ⟨hmin.csInf_eq, hmax.csSup_eq, ?_, ?_⟩
  · obtain ⟨z, hz, hzeq⟩ := hmin.1
    have : (0:ℝ) < ((candMin L U α β : ℚ) : ℝ) := by
      rw [← hzeq]; exact div_pos (sum_pos_of_mem hz α hα) (sum_pos_of_mem hz β hβ)
    exact_mod_cast this
  · have := hmin.2 hmax.1
    exact_mod_cast this

end ALGM

theorem rdownQ_eq (P : ℕ) (x : ℚ) (hx : 0 < x) : rdownQ P x = roundDown P (x : ℝ) := by
  unfold rdownQ roundDown roundStep
  rw [ALGM.roundExponent_eq x hx]
  congr 2
  rw [← Rat.floor_cast (α := ℝ)]; push_cast; rfl

theorem rupQ_eq (P : ℕ) (x : ℚ) (hx : 0 < x) : rupQ P x = roundUp P (x : ℝ) := by
  unfold rupQ roundUp roundStep
  rw [ALGM.roundExponent_eq x hx]
  congr 2
  rw [← Rat.ceil_cast (α := ℝ)]; push_cast; rfl

theorem polytope_eq {n q : ℕ} (hq : 3 ≤ q) (P : ℕ) (hP : 3 ≤ P) : ∀ (t : ℕ) (Φ : Instance n q ℚ),
    IsPositive Φ → ∀ v ∈ Φ.active,
    polytope P t Φ v = ratioSet (valM P t Φ v).1 (valM P t Φ v).2 ∧
      (∀ a b, a ≠ b → 0 < (valM P t Φ v).1 a b) := by
  have hq0 : 0 < q := by omega
  intro t
  induction t with
  | zero =>
    intro Φ hΦ v hv
    have hf := hΦ.1 v hv
    have hA : ∀ i ∈ neighbors Φ v, ∀ a c, 0 < Φ.interaction v i a c := fun i hi a c =>
      (hΦ.2 v hv i ((ALGM.mem_neighbors Φ v i).1 hi).1 ((ALGM.mem_neighbors Φ v i).1 hi).2).1 a c
    refine ⟨?_, ?_⟩
    · simp only [polytope, polyData]
      apply ALGM.polySet_makePoly_eq hq0 Φ v hf
      · intro a b hab; simp only [valM, if_neg hab]
      · intro a b hab; simp only [valM, if_neg hab]
      · intro hn a b hab
        have he : neighbors Φ v = ∅ := Finset.not_nonempty_iff_eq_empty.1 hn
        refine ⟨?_, ?_⟩ <;> simp [valM, hab, he]
    · intro a b hab
      simp only [valM, if_neg hab]
      exact mul_pos (div_pos (hf a) (hf b)) (Finset.prod_pos fun i hi =>
        ALGM.finiteMin_pos hq0 _ fun c => div_pos (hA i hi a c) (hA i hi b c))
  | succ t ih =>
    intro Φ hΦ v hv
    have hf := hΦ.1 v hv
    have hA : ∀ i ∈ neighbors Φ v, ∀ a c, 0 < Φ.interaction v i a c := fun i hi a c =>
      (hΦ.2 v hv i ((ALGM.mem_neighbors Φ v i).1 hi).1 ((ALGM.mem_neighbors Φ v i).1 hi).2).1 a c
    have key : ∀ a b, a ≠ b → ∀ i ∈ neighbors Φ v,
        sInf (rowRatio Φ v i a b '' polySet (polyData P t (child Φ v i a b) i)) =
          ((candMin (valM P t (child Φ v i a b) i).1 (valM P t (child Φ v i a b) i).2
            (Φ.interaction v i a) (Φ.interaction v i b) : ℚ) : ℝ) ∧
        sSup (rowRatio Φ v i a b '' polySet (polyData P t (child Φ v i a b) i)) =
          ((candMax (valM P t (child Φ v i a b) i).1 (valM P t (child Φ v i a b) i).2
            (Φ.interaction v i a) (Φ.interaction v i b) : ℚ) : ℝ) ∧
        0 < candMin (valM P t (child Φ v i a b) i).1 (valM P t (child Φ v i a b) i).2
            (Φ.interaction v i a) (Φ.interaction v i b) ∧
        candMin (valM P t (child Φ v i a b) i).1 (valM P t (child Φ v i a b) i).2
            (Φ.interaction v i a) (Φ.interaction v i b) ≤
        candMax (valM P t (child Φ v i a b) i).1 (valM P t (child Φ v i a b) i).2
            (Φ.interaction v i a) (Φ.interaction v i b) := by
      intro a b _ i hi
      have hΨ := ALGM.isPositive_child Φ hΦ v i hv a b
      have hi' := ALGM.mem_child_active Φ v i a b hi
      obtain ⟨heq, hLpos⟩ := ih (child Φ v i a b) hΨ i hi'
      have hne := (soundness hq (child Φ v i a b) hΨ P t hP i hi').1.1
      have hpe : polySet (polyData P t (child Φ v i a b) i) = polytope P t (child Φ v i a b) i := rfl
      rw [heq] at hne
      rw [hpe, heq]
      exact ALGM.cand_facts hq0 _ _ hLpos hne _ _ (hA i hi a) (hA i hi b)
    refine ⟨?_, ?_⟩
    · simp only [polytope, polyData]
      apply ALGM.polySet_makePoly_eq hq0 Φ v hf
      · intro a b hab; simp only [valM, if_neg hab]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        obtain ⟨h1, -, h3, -⟩ := key a b hab i hi
        rw [h1, rdownQ_eq _ _ h3]
      · intro a b hab; simp only [valM, if_neg hab]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        obtain ⟨-, h2, h3, h4⟩ := key a b hab i hi
        rw [h2, rupQ_eq _ _ (lt_of_lt_of_le h3 h4)]
      · intro hn a b hab
        have he : neighbors Φ v = ∅ := Finset.not_nonempty_iff_eq_empty.1 hn
        refine ⟨?_, ?_⟩ <;> simp [valM, hab, he]
    · intro a b hab
      simp only [valM, if_neg hab]
      refine mul_pos (div_pos (hf a) (hf b)) (Finset.prod_pos fun i hi => ?_)
      obtain ⟨-, -, h3, -⟩ := key a b hab i hi
      rw [rdownQ_eq _ _ h3]
      exact_mod_cast ALGM.roundDown_pos P (by omega) (x := ((_ : ℚ) : ℝ)) (by exact_mod_cast h3)

theorem lowMarg_eq {n q : ℕ} (hq : 3 ≤ q) (P R : ℕ) (hP : 3 ≤ P) (Ψ : Instance n q ℚ)
    (hΨ : IsPositive Ψ) (v : Fin n) (hv : v ∈ Ψ.active) (a : Fin q) :
    lowMarg P R Ψ v a = ((candMin (valM P R Ψ v).1 (valM P R Ψ v).2
      (fun c => if c = a then 1 else 0) (fun _ => 1) : ℚ) : ℝ) := by
  have hq0 : 0 < q := by omega
  obtain ⟨heq, hLpos⟩ := polytope_eq hq P hP R Ψ hΨ v hv
  have hne := (soundness hq Ψ hΨ P R hP v hv).1.1
  rw [heq] at hne
  obtain ⟨hmin, -⟩ := ext_minmax hq0 _ _ hLpos hne (fun c => if c = a then 1 else 0) (fun _ => 1)
    (fun c => by split_ifs <;> norm_num) (fun _ => one_pos)
  unfold lowMarg
  rw [heq, ← hmin.csInf_eq]
  congr 1
  refine Set.image_congr fun z hz => ?_
  obtain ⟨-, h1, -⟩ := hz
  simp [h1, ALGM.cast_ite', ite_mul]

theorem cand_range {n q : ℕ} (hq : 3 ≤ q) (P t : ℕ) (hP : 3 ≤ P) (Ψ : Instance n q ℚ)
    (hΨ : IsPositive Ψ) (v : Fin n) (hv : v ∈ Ψ.active) (α β : Fin q → ℚ)
    (hα : ∀ c, 0 < α c) (hβ : ∀ c, 0 < β c) :
    finiteMin (fun c => α c / β c) ≤ candMin (valM P t Ψ v).1 (valM P t Ψ v).2 α β ∧
    candMin (valM P t Ψ v).1 (valM P t Ψ v).2 α β ≤ candMax (valM P t Ψ v).1 (valM P t Ψ v).2 α β ∧
    candMax (valM P t Ψ v).1 (valM P t Ψ v).2 α β ≤ finiteMax (fun c => α c / β c) := by
  have hq0 : 0 < q := by omega
  obtain ⟨heq, hLpos⟩ := polytope_eq hq P hP t Ψ hΨ v hv
  have hne := (soundness hq Ψ hΨ P t hP v hv).1.1
  rw [heq] at hne
  obtain ⟨hmin, hmax⟩ := ext_minmax hq0 _ _ hLpos hne α β (fun c => (hα c).le) hβ
  have hF : ∀ c, (0:ℝ) < (β c : ℝ) := fun c => Rat.cast_pos.2 (hβ c)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨z, hz, hzeq⟩ := hmin.1
    have : ((finiteMin (fun c => α c / β c) : ℚ) : ℝ) ≤ _ :=
      ALGM.mediant_lower (fun c => (α c : ℝ)) (fun c => (β c : ℝ)) z _ hz.1
        (ALGM.sum_pos_of_mem hz β hβ) (fun c => by
          have h := ALGM.finiteMin_le (fun c => α c / β c) c
          have h' : ((finiteMin (fun c => α c / β c) : ℚ) : ℝ) ≤ ((α c / β c : ℚ) : ℝ) := by
            exact_mod_cast h
          push_cast at h'
          rwa [le_div_iff₀ (hF c)] at h')
    simp only at hzeq; rw [hzeq] at this; exact_mod_cast this
  · exact_mod_cast hmin.2 hmax.1
  · obtain ⟨z, hz, hzeq⟩ := hmax.1
    have : _ ≤ ((finiteMax (fun c => α c / β c) : ℚ) : ℝ) :=
      ALGM.mediant_upper (fun c => (α c : ℝ)) (fun c => (β c : ℝ)) z _ hz.1
        (ALGM.sum_pos_of_mem hz β hβ) (fun c => by
          have h := ALGM.le_finiteMax (fun c => α c / β c) c
          have h' : ((α c / β c : ℚ) : ℝ) ≤ ((finiteMax (fun c => α c / β c) : ℚ) : ℝ) := by
            exact_mod_cast h
          push_cast at h'
          rwa [div_le_iff₀ (hF c)] at h')
    simp only at hzeq; rw [hzeq] at this; exact_mod_cast this

end MSCAlg

end

noncomputable section

namespace MSCAlg
open MultiSpinCounting.Positive OnlineCRS.Combine

namespace CANDL

theorem foldl_const_iter {α β : Type} (F : α → α) (l : List β) (x : α) :
    l.foldl (fun h _ => F h) x = F^[l.length] x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp [List.foldl, ih, Function.iterate_succ_apply]

theorem mem_allFuns (k m : ℕ) (l : List ℕ) :
    l ∈ allFuns k m ↔ l.length = k ∧ ∀ x ∈ l, x < m := by
  induction k generalizing l with
  | zero => cases l <;> simp [allFuns]
  | succ k ih =>
    have e : allFuns (k+1) m =
        (allFuns k m).flatMap (fun l => (List.range m).map (fun x => x :: l)) := by
      simp [allFuns, List.range_succ, List.foldl_append]
    rw [e]
    cases l with
    | nil => simp
    | cons a l =>
      simp [ih]
      tauto

theorem tget_tabOf {q : ℕ} (L : Fin q → Fin q → ℚ) (a c : ℕ) (ha : a < q) (hc : c < q) :
    tget (tabOf L) a c = L ⟨a, ha⟩ ⟨c, hc⟩ := by
  simp [tget, tabOf, List.getD_eq_getElem?_getD, ha, hc]

theorem sumL_eq (xs : List ℚ) : sumL xs = xs.sum := by
  unfold sumL
  rw [List.sum_eq_foldl]

theorem sumL_ofFn {q : ℕ} (g : Fin q → ℚ) : sumL (List.ofFn g) = ∑ c, g c := by
  rw [sumL_eq, List.sum_ofFn]

def toL {q : ℕ} (s : Shape q) : ℕ × (List ℕ × List ℕ) :=
  (s.1.val, (List.ofFn (fun c => (s.2.1 c).val), List.ofFn (fun c => (s.2.2 c).val)))

theorem tightL_tabOf {q : ℕ} (L U : Fin q → Fin q → ℚ) (k : Fin 4) (c d : Fin q) :
    tightL (tabOf L) (tabOf U) k.val c.val d.val = tightRatio L U k c d := by
  simp [tightL, tightRatio, tget_tabOf, c.isLt, d.isLt]

theorem candStepL_toL {q : ℕ} (L U : Fin q → Fin q → ℚ) (s : Shape q) (g : Fin q → ℚ) :
    candStepL q (tabOf L) (tabOf U) (toL s) (List.ofFn g) =
      List.ofFn (candStep L U s.1 s.2.1 s.2.2 g) := by
  apply List.ext_getElem
  · simp [candStepL]
  · intro i h1 h2
    have hi : i < q := by simpa [candStepL] using h1
    simp [candStepL, toL, candStep, List.getD_eq_getElem?_getD, hi]
    have ht := tightL_tabOf L U (s.2.2 ⟨i, hi⟩) ⟨i, hi⟩ (s.2.1 ⟨i, hi⟩)
    by_cases hr : i = s.1.val
    · have : (⟨i, hi⟩ : Fin q) = s.1 := Fin.ext hr
      simp [hr]
    · have : (⟨i, hi⟩ : Fin q) ≠ s.1 := fun h => hr (by rw [← h])
      simp only [hr, this, if_false]
      rw [ht]

theorem candRawL_toL {q : ℕ} (L U : Fin q → Fin q → ℚ) (s : Shape q) :
    candRawL q (tabOf L) (tabOf U) (toL s) = List.ofFn (candRaw L U s.1 s.2.1 s.2.2) := by
  unfold candRawL candRaw
  rw [foldl_const_iter, List.length_range]
  have h0 : List.replicate q (1:ℚ) = List.ofFn (fun _ : Fin q => (1:ℚ)) := by
    rw [List.ofFn_const]
  rw [h0]
  suffices H : ∀ n (g : Fin q → ℚ), (candStepL q (tabOf L) (tabOf U) (toL s))^[n] (List.ofFn g) =
      List.ofFn ((candStep L U s.1 s.2.1 s.2.2)^[n] g) from H q _
  intro n
  induction n with
  | zero => intro g; rfl
  | succ n ih =>
    intro g
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, candStepL_toL, ih]

theorem normalizeL_ofFn {q : ℕ} (g : Fin q → ℚ) :
    normalizeL (List.ofFn g) = List.ofFn (normalizeQ g) := by
  unfold normalizeL normalizeQ
  rw [sumL_ofFn, List.map_ofFn]
  rfl

theorem allL_iff {α : Type} (p : α → Bool) (xs : List α) :
    allL p xs = true ↔ ∀ x ∈ xs, p x = true := by
  simp [allL, List.isEmpty_iff, List.filter_eq_nil_iff]

theorem mem_pairsL (q a b : ℕ) : (a, b) ∈ pairsL q ↔ a < q ∧ b < q ∧ b ≠ a := by
  simp [pairsL]

theorem feasibleL_ofFn {q : ℕ} (L U : Fin q → Fin q → ℚ) (z : Fin q → ℚ) :
    feasibleL q (tabOf L) (tabOf U) (List.ofFn z) = true ↔ InRatioSetQ L U z := by
  unfold feasibleL InRatioSetQ
  simp only [Bool.and_eq_true, allL_iff, decide_eq_true_eq, sumL_ofFn, Prod.forall, mem_pairsL,
    List.mem_range]
  have hz : ∀ a (ha : a < q), (List.ofFn z).getD a 0 = z ⟨a, ha⟩ := by
    intro a ha; simp [List.getD_eq_getElem?_getD, ha]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun a => by simpa [hz a a.isLt] using h1 a a.isLt, h2, fun a b hab => ?_⟩
    have := h3 a b ⟨a.isLt, b.isLt, fun h => hab (Fin.ext h.symm)⟩
    rw [hz _ a.isLt, hz _ b.isLt, tget_tabOf _ _ _ a.isLt b.isLt,
      tget_tabOf _ _ _ a.isLt b.isLt] at this
    simpa using this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun a ha => by rw [hz a ha]; exact h1 _, h2⟩, fun a b ⟨ha, hb, hab⟩ => ?_⟩
    rw [hz a ha, hz b hb, tget_tabOf _ _ _ ha hb, tget_tabOf _ _ _ ha hb]
    exact h3 _ _ (fun h => hab (congrArg Fin.val h).symm)

theorem zip_ofFn {q : ℕ} (α z : Fin q → ℚ) :
    (List.ofFn α).zip (List.ofFn z) = List.ofFn (fun c => (α c, z c)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem dotL_ofFn {q : ℕ} (α z : Fin q → ℚ) :
    dotL (List.ofFn α) (List.ofFn z) = ∑ c, α c * z c := by
  unfold dotL
  rw [zip_ofFn, List.map_ofFn, sumL_ofFn]
  rfl

theorem lfL_ofFn {q : ℕ} (α β z : Fin q → ℚ) :
    lfL (List.ofFn α) (List.ofFn β) (List.ofFn z) = lfQ α β z := by
  unfold lfL lfQ
  rw [dotL_ofFn, dotL_ofFn]

theorem toL_mem_shapesL {q : ℕ} (s : Shape q) : toL s ∈ shapesL q := by
  simp [shapesL, toL, mem_allFuns]

theorem exists_of_mem_shapesL {q : ℕ} (s : ℕ × (List ℕ × List ℕ)) (hs : s ∈ shapesL q) :
    ∃ s' : Shape q, toL s' = s := by
  obtain ⟨r, π, κ⟩ := s
  simp only [shapesL, List.mem_flatMap, List.mem_map, List.mem_range, mem_allFuns] at hs
  obtain ⟨r', hr, π', ⟨hπl, hπ⟩, κ', ⟨hκl, hκ⟩, he⟩ := hs
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  refine ⟨(⟨r', hr⟩, fun c => ⟨π'[c.val]'(by omega), hπ _ (List.getElem_mem _)⟩,
    fun c => ⟨κ'[c.val]'(by omega), hκ _ (List.getElem_mem _)⟩), ?_⟩
  simp only [toL, Prod.mk.injEq, true_and]
  constructor
  · apply List.ext_getElem <;> simp [hπl]
  · apply List.ext_getElem <;> simp [hκl]

theorem mem_feasibleCandsL {q : ℕ} (L U : Fin q → Fin q → ℚ) (w : List ℚ) :
    w ∈ feasibleCandsL q (tabOf L) (tabOf U) ↔ ∃ z ∈ feasibleCands L U, w = List.ofFn z := by
  classical
  unfold feasibleCandsL feasibleCands
  simp only [List.mem_filter, List.mem_map, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hf⟩
    obtain ⟨s', rfl⟩ := exists_of_mem_shapesL s hs
    rw [candRawL_toL, normalizeL_ofFn] at hf ⊢
    exact ⟨_, ⟨⟨s', rfl⟩, (feasibleL_ofFn L U _).1 hf⟩, rfl⟩
  · rintro ⟨z, ⟨⟨s', rfl⟩, hz⟩, rfl⟩
    refine ⟨⟨toL s', toL_mem_shapesL s', ?_⟩, ?_⟩
    · rw [candRawL_toL, normalizeL_ofFn]
    · exact (feasibleL_ofFn L U _).2 hz

theorem mem_vals {q : ℕ} (L U : Fin q → Fin q → ℚ) (α β : Fin q → ℚ) (x : ℚ) :
    x ∈ (feasibleCandsL q (tabOf L) (tabOf U)).map (lfL (List.ofFn α) (List.ofFn β)) ↔
      x ∈ (feasibleCands L U).image (lfQ α β) := by
  classical
  simp only [List.mem_map, mem_feasibleCandsL, Finset.mem_image]
  constructor
  · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, (lfL_ofFn α β z).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, lfL_ofFn α β z⟩

theorem foldl_min_spec (a : ℚ) (xs : List ℚ) :
    xs.foldl min a ∈ a :: xs ∧ xs.foldl min a ≤ a ∧ ∀ y ∈ xs, xs.foldl min a ≤ y := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨h1, h2, h3⟩ := ih (min a b)
    simp only [List.foldl_cons]
    refine ⟨?_, le_trans h2 (min_le_left _ _), ?_⟩
    · rcases List.mem_cons.1 h1 with h | h
      · rcases min_choice a b with h' | h' <;> rw [h, h'] <;> simp
      · simp [h]
    · intro y hy
      rcases List.mem_cons.1 hy with h | h
      · rw [h]; exact le_trans h2 (min_le_right _ _)
      · exact h3 y h

theorem foldl_max_spec (a : ℚ) (xs : List ℚ) :
    xs.foldl max a ∈ a :: xs ∧ a ≤ xs.foldl max a ∧ ∀ y ∈ xs, y ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨h1, h2, h3⟩ := ih (max a b)
    simp only [List.foldl_cons]
    refine ⟨?_, le_trans (le_max_left _ _) h2, ?_⟩
    · rcases List.mem_cons.1 h1 with h | h
      · rcases max_choice a b with h' | h' <;> rw [h, h'] <;> simp
      · simp [h]
    · intro y hy
      rcases List.mem_cons.1 hy with h | h
      · rw [h]; exact le_trans (le_max_right _ _) h2
      · exact h3 y h

theorem minL_eq_min' (xs : List ℚ) (S : Finset ℚ) (hS : ∀ x, x ∈ xs ↔ x ∈ S) (h : S.Nonempty) :
    minL xs = S.min' h := by
  cases xs with
  | nil => obtain ⟨x, hx⟩ := h; exact absurd ((hS x).2 hx) (by simp)
  | cons b xs =>
    obtain ⟨h1, -, h3⟩ := foldl_min_spec b (b :: xs)
    have hm : minL (b :: xs) ∈ b :: xs := by
      have := h1; simp only [List.mem_cons] at this ⊢
      unfold minL; simp only [List.headD_cons]; tauto
    apply le_antisymm
    · unfold minL; simp only [List.headD_cons]
      exact h3 _ ((hS _).2 (S.min'_mem h))
    · exact S.min'_le _ ((hS _).1 hm)

theorem maxL_eq_max' (xs : List ℚ) (S : Finset ℚ) (hS : ∀ x, x ∈ xs ↔ x ∈ S) (h : S.Nonempty) :
    maxL xs = S.max' h := by
  cases xs with
  | nil => obtain ⟨x, hx⟩ := h; exact absurd ((hS x).2 hx) (by simp)
  | cons b xs =>
    obtain ⟨h1, -, h3⟩ := foldl_max_spec b (b :: xs)
    have hm : maxL (b :: xs) ∈ b :: xs := by
      have := h1; simp only [List.mem_cons] at this ⊢
      unfold maxL; simp only [List.headD_cons]; tauto
    apply le_antisymm
    · exact S.le_max' _ ((hS _).1 hm)
    · unfold maxL; simp only [List.headD_cons]
      exact h3 _ ((hS _).2 (S.max'_mem h))

theorem nil_of_not_nonempty (xs : List ℚ) (S : Finset ℚ) (hS : ∀ x, x ∈ xs ↔ x ∈ S)
    (h : ¬ S.Nonempty) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons b xs => exact absurd ⟨b, (hS b).1 (by simp)⟩ h

end CANDL

theorem candMinL_eq {q : ℕ} (L U : Fin q → Fin q → ℚ) (α β : Fin q → ℚ) :
    candMinL q (tabOf L) (tabOf U) (List.ofFn α) (List.ofFn β) = candMin L U α β := by
  classical
  unfold candMinL candMin
  by_cases h : (feasibleCands L U).Nonempty
  · rw [dif_pos h]
    exact CANDL.minL_eq_min' _ _ (CANDL.mem_vals L U α β) _
  · rw [dif_neg h, CANDL.nil_of_not_nonempty _ ((feasibleCands L U).image (lfQ α β))
      (CANDL.mem_vals L U α β) (by simpa using h)]
    rfl

theorem candMaxL_eq {q : ℕ} (L U : Fin q → Fin q → ℚ) (α β : Fin q → ℚ) :
    candMaxL q (tabOf L) (tabOf U) (List.ofFn α) (List.ofFn β) = candMax L U α β := by
  classical
  unfold candMaxL candMax
  by_cases h : (feasibleCands L U).Nonempty
  · rw [dif_pos h]
    exact CANDL.maxL_eq_max' _ _ (CANDL.mem_vals L U α β) _
  · rw [dif_neg h, CANDL.nil_of_not_nonempty _ ((feasibleCands L U).image (lfQ α β))
      (CANDL.mem_vals L U α β) (by simpa using h)]
    rfl

end MSCAlg

end

noncomputable section

namespace MSCAlg
open MultiSpinCounting.Positive OnlineCRS.Combine

namespace LA

theorem finiteMin_le {q : ℕ} (f : Fin q → ℚ) (c : Fin q) : finiteMin f ≤ f c := by
  classical
  have hne : (Finset.univ.image f).Nonempty := ⟨f c, Finset.mem_image_of_mem f (Finset.mem_univ c)⟩
  unfold finiteMin
  rw [dif_pos hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ c))

theorem le_finiteMax {q : ℕ} (f : Fin q → ℚ) (c : Fin q) : f c ≤ finiteMax f := by
  classical
  have hne : (Finset.univ.image f).Nonempty := ⟨f c, Finset.mem_image_of_mem f (Finset.mem_univ c)⟩
  unfold finiteMax
  rw [dif_pos hne]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem f (Finset.mem_univ c))

theorem exists_finiteMin {q : ℕ} (hq : 0 < q) (f : Fin q → ℚ) : ∃ c, finiteMin f = f c := by
  classical
  have hne : (Finset.univ.image f).Nonempty :=
    ⟨f ⟨0, hq⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  unfold finiteMin
  rw [dif_pos hne]
  obtain ⟨c, -, hc⟩ := Finset.mem_image.1 (Finset.min'_mem _ hne)
  exact ⟨c, hc.symm⟩

theorem exists_finiteMax {q : ℕ} (hq : 0 < q) (f : Fin q → ℚ) : ∃ c, finiteMax f = f c := by
  classical
  have hne : (Finset.univ.image f).Nonempty :=
    ⟨f ⟨0, hq⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  unfold finiteMax
  rw [dif_pos hne]
  obtain ⟨c, -, hc⟩ := Finset.mem_image.1 (Finset.max'_mem _ hne)
  exact ⟨c, hc.symm⟩

theorem mem_neighbors {n q : ℕ} {R : Type} (Φ : Instance n q R) (v u : Fin n) :
    u ∈ neighbors Φ v ↔ u ∈ Φ.active ∧ Φ.graph.Adj v u := by
  classical
  unfold neighbors
  simp [Finset.mem_filter]

theorem child_active {n q : ℕ} {R : Type} [Mul R] (Φ : Instance n q R) (v i : Fin n)
    (a b : Fin q) : (child Φ v i a b).active = Φ.active.erase v := rfl

theorem child_interaction {n q : ℕ} {R : Type} [Mul R] (Φ : Instance n q R) (v i : Fin n)
    (a b : Fin q) : (child Φ v i a b).interaction = Φ.interaction := rfl

theorem child_graph {n q : ℕ} {R : Type} [Mul R] (Φ : Instance n q R) (v i : Fin n)
    (a b : Fin q) : (child Φ v i a b).graph = Φ.graph := rfl

theorem isPositive_child {n q : ℕ} (Φ : Instance n q ℚ) (hΦ : IsPositive Φ) (v i : Fin n)
    (hv : v ∈ Φ.active) (a b : Fin q) : IsPositive (child Φ v i a b) := by
  classical
  refine ⟨fun u hu c => ?_, fun u hu w hw h => ?_⟩
  · rw [child_active, Finset.mem_erase] at hu
    have hu' := hu.2
    show 0 < (if u ∈ neighbors Φ v then
      if u < i then Φ.interaction v u a c * Φ.field u c
      else if i < u then Φ.interaction v u b c * Φ.field u c
      else Φ.field u c else Φ.field u c)
    split_ifs with h1 h2 h3
    · exact mul_pos (((hΦ.2 v hv u hu' ((mem_neighbors Φ v u).1 h1).2)).1 _ _) (hΦ.1 u hu' c)
    · exact mul_pos (((hΦ.2 v hv u hu' ((mem_neighbors Φ v u).1 h1).2)).1 _ _) (hΦ.1 u hu' c)
    · exact hΦ.1 u hu' c
    · exact hΦ.1 u hu' c
  · rw [child_active, Finset.mem_erase] at hu hw
    exact hΦ.2 u hu.2 w hw.2 h

theorem mem_child_active {n q : ℕ} (Φ : Instance n q ℚ) (v i : Fin n) (a b : Fin q)
    (hi : i ∈ neighbors Φ v) : i ∈ (child Φ v i a b).active := by
  rw [child_active, Finset.mem_erase]
  obtain ⟨h1, h2⟩ := (mem_neighbors Φ v i).1 hi
  exact ⟨fun h => (h ▸ h2 : Φ.graph.Adj v v).ne rfl, h1⟩

theorem foldl_mul (a : ℚ) (xs : List ℚ) : xs.foldl (· * ·) a = a * xs.prod := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, mul_assoc]

theorem prodL_eq (xs : List ℚ) : prodL xs = xs.prod := by
  simp [prodL, foldl_mul]

theorem foldl_min_le (a : ℚ) (xs : List ℚ) :
    xs.foldl min a ≤ a ∧ ∀ y ∈ xs, xs.foldl min a ≤ y := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih (min a x)
    refine ⟨le_trans h1 (min_le_left _ _), ?_⟩
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact le_trans h1 (min_le_right _ _)
    · exact h2 y hy

theorem foldl_min_mem (a : ℚ) (xs : List ℚ) : xs.foldl min a ∈ a :: xs := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    have := ih (min a x)
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 this with h | h
    · rw [h]; rcases min_choice a x with h' | h' <;> simp [h']
    · simp [h]

theorem foldl_max_ge (a : ℚ) (xs : List ℚ) :
    a ≤ xs.foldl max a ∧ ∀ y ∈ xs, y ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih (max a x)
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact le_trans (le_max_right _ _) h1
    · exact h2 y hy

theorem foldl_max_mem (a : ℚ) (xs : List ℚ) : xs.foldl max a ∈ a :: xs := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    have := ih (max a x)
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 this with h | h
    · rw [h]; rcases max_choice a x with h' | h' <;> simp [h']
    · simp [h]

theorem range_map_eq {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = (List.finRange n).map (fun i => f i.val) := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl

theorem minL_eq {q : ℕ} (hq : 0 < q) (F : ℕ → ℚ) :
    minL ((List.range q).map F) = finiteMin (fun c : Fin q => F c.val) := by
  rw [range_map_eq]
  set xs := (List.finRange q).map (fun c : Fin q => F c.val) with hxs
  have hne : xs ≠ [] := by simp [hxs, List.finRange_eq_nil_iff]; omega
  have hhead : xs.headD 0 ∈ xs := by
    cases h : xs with
    | nil => exact absurd h hne
    | cons x t => simp
  have hmem : minL xs ∈ xs := by
    have := foldl_min_mem (xs.headD 0) xs
    unfold minL
    rcases List.mem_cons.1 this with h | h
    · rw [h]; exact hhead
    · exact h
  have hle := (foldl_min_le (xs.headD 0) xs).2
  apply le_antisymm
  · obtain ⟨c, hc⟩ := exists_finiteMin hq (fun c : Fin q => F c.val)
    rw [hc]; exact hle _ (by simp [hxs])
  · obtain ⟨c, -, hc⟩ := List.mem_map.1 hmem
    rw [← hc]; exact finiteMin_le _ c

theorem maxL_eq {q : ℕ} (hq : 0 < q) (F : ℕ → ℚ) :
    maxL ((List.range q).map F) = finiteMax (fun c : Fin q => F c.val) := by
  rw [range_map_eq]
  set xs := (List.finRange q).map (fun c : Fin q => F c.val) with hxs
  have hne : xs ≠ [] := by simp [hxs, List.finRange_eq_nil_iff]; omega
  have hhead : xs.headD 0 ∈ xs := by
    cases h : xs with
    | nil => exact absurd h hne
    | cons x t => simp
  have hmem : maxL xs ∈ xs := by
    have := foldl_max_mem (xs.headD 0) xs
    unfold maxL
    rcases List.mem_cons.1 this with h | h
    · rw [h]; exact hhead
    · exact h
  have hle := (foldl_max_ge (xs.headD 0) xs).2
  apply le_antisymm
  · obtain ⟨c, -, hc⟩ := List.mem_map.1 hmem
    rw [← hc]; exact le_finiteMax _ c
  · obtain ⟨c, hc⟩ := exists_finiteMax hq (fun c : Fin q => F c.val)
    rw [hc]; exact hle _ (by simp [hxs])

theorem getD_ofFn {α : Type} {q : ℕ} (f : Fin q → α) (d : α) (c : Fin q) :
    (List.ofFn f).getD c.val d = f c := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_finRange_map {α : Type} {q : ℕ} (f : Fin q → α) (d : α) (c : Fin q) :
    ((List.finRange q).map f).getD c.val d = f c := by
  rw [← List.ofFn_eq_map, getD_ofFn]

theorem getD_tabOf {q : ℕ} (A : Fin q → Fin q → ℚ) (a : Fin q) :
    (tabOf A).getD a.val [] = List.ofFn (A a) := by
  rw [tabOf, getD_finRange_map, List.ofFn_eq_map]

theorem tget_tabOf {q : ℕ} (A : Fin q → Fin q → ℚ) (a c : Fin q) :
    tget (tabOf A) a.val c.val = A a c := by
  rw [tget, getD_tabOf, getD_ofFn]

theorem adjL_iff (E : EdgeL) (u v : ℕ) : adjL E u v = true ↔ ∃ e ∈ E, e.1 = edgeKey u v := by
  unfold adjL
  constructor
  · intro h
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil (E.filter (fun e => decide (e.1 = edgeKey u v)))
      (by intro h0; simp [h0] at h)
    obtain ⟨hxE, hk⟩ := List.mem_filter.1 hx
    exact ⟨x, hxE, of_decide_eq_true hk⟩
  · rintro ⟨e, he, hk⟩
    have : e ∈ E.filter (fun e => decide (e.1 = edgeKey u v)) := List.mem_filter.2 ⟨he, decide_eq_true hk⟩
    cases h : E.filter (fun e => decide (e.1 = edgeKey u v)) with
    | nil => rw [h] at this; simp at this
    | cons _ _ => simp

section Edges
variable {n q : ℕ} (Φ : Instance n q ℚ)

theorem mem_edges (hact : Φ.active = Finset.univ) (e : Fin n × Fin n) :
    e ∈ edges Φ ↔ e.1 < e.2 ∧ Φ.graph.Adj e.1 e.2 := by
  classical
  unfold edges; simp [hact]

theorem key_cases (u v : Fin n) (e : Fin n × Fin n) (hk : (e.1.val, e.2.val) = edgeKey u.val v.val) :
    (u ≤ v ∧ e = (u, v)) ∨ (v ≤ u ∧ e = (v, u)) := by
  obtain ⟨a, b⟩ := e
  simp only [edgeKey, Prod.mk.injEq] at hk
  rcases le_total u v with h | h
  · left
    have h' : u.val ≤ v.val := h
    refine ⟨h, ?_⟩
    rw [min_eq_left h', max_eq_right h'] at hk
    simp only [Prod.mk.injEq]; exact ⟨Fin.ext hk.1, Fin.ext hk.2⟩
  · right
    have h' : v.val ≤ u.val := h
    refine ⟨h, ?_⟩
    rw [min_eq_right h', max_eq_left h'] at hk
    simp only [Prod.mk.injEq]; exact ⟨Fin.ext hk.1, Fin.ext hk.2⟩

theorem adjL_edgeL (hact : Φ.active = Finset.univ) (u v : Fin n) :
    adjL (edgeL Φ) u.val v.val = true ↔ Φ.graph.Adj u v := by
  rw [adjL_iff]
  constructor
  · rintro ⟨x, hx, hk⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    rw [edgesSorted, List.mem_mergeSort, Finset.mem_toList, mem_edges Φ hact] at he
    rcases key_cases u v e hk with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact he.2
    · exact he.2.symm
  · intro h
    rcases lt_trichotomy u v with h' | h' | h'
    · refine ⟨((u.val, v.val), tabOf (Φ.interaction u v)), List.mem_map.2 ⟨(u, v), ?_, rfl⟩, ?_⟩
      · rw [edgesSorted, List.mem_mergeSort, Finset.mem_toList, mem_edges Φ hact]; exact ⟨h', h⟩
      · have : u.val ≤ v.val := h'.le
        simp [edgeKey, this]
    · exact absurd h (h' ▸ Φ.graph.loopless.irrefl u)
    · refine ⟨((v.val, u.val), tabOf (Φ.interaction v u)), List.mem_map.2 ⟨(v, u), ?_, rfl⟩, ?_⟩
      · rw [edgesSorted, List.mem_mergeSort, Finset.mem_toList, mem_edges Φ hact]; exact ⟨h', h.symm⟩
      · have : v.val ≤ u.val := h'.le
        simp [edgeKey, this]

theorem interL_edgeL (hact : Φ.active = Finset.univ) (hΦ : IsPositive Φ) (u v : Fin n)
    (h : Φ.graph.Adj u v) : interL (edgeL Φ) u.val v.val = tabOf (Φ.interaction u v) := by
  unfold interL
  obtain ⟨e, he, hk⟩ := (adjL_iff _ _ _).1 ((adjL_edgeL Φ hact u v).2 h)
  have hne : (edgeL Φ).filter (fun e => decide (e.1 = edgeKey u.val v.val)) ≠ [] := by
    intro h0
    have : e ∈ (edgeL Φ).filter (fun e => decide (e.1 = edgeKey u.val v.val)) :=
      List.mem_filter.2 ⟨he, decide_eq_true hk⟩
    rw [h0] at this; simp at this
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (mt List.head?_eq_none_iff.1 hne)
  have hxm := List.mem_of_mem_head? hx
  rw [hx, Option.getD_some]
  obtain ⟨hxE, hxk⟩ := List.mem_filter.1 hxm
  obtain ⟨e', -, rfl⟩ := List.mem_map.1 hxE
  have hk' : (e'.1.val, e'.2.val) = edgeKey u.val v.val := by simpa using hxk
  rcases key_cases u v e' hk' with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rfl
  · show tabOf (Φ.interaction v u) = tabOf (Φ.interaction u v)
    have hs := (hΦ.2 v (by simp [hact]) u (by simp [hact]) h.symm).2.1
    congr 1; funext a b; exact hs a b

end Edges

section Nodes
variable {n q : ℕ}

theorem encNode_act_length (Ψ : Instance n q ℚ) (v : Fin n) : (encNode Ψ v).1.1.length = n := by
  simp [encNode]

theorem encNode_fields_length (Ψ : Instance n q ℚ) (v : Fin n) : (encNode Ψ v).1.2.length = n := by
  simp [encNode]

theorem encNode_act_getD (Ψ : Instance n q ℚ) (v u : Fin n) :
    (encNode Ψ v).1.1.getD u.val false = decide (u ∈ Ψ.active) := by
  simp only [encNode]; exact getD_finRange_map _ _ u

theorem encNode_fields_getD (Ψ : Instance n q ℚ) (v u : Fin n) :
    (encNode Ψ v).1.2.getD u.val [] = List.ofFn (Ψ.field u) := by
  simp only [encNode]; rw [getD_finRange_map, List.ofFn_eq_map]

theorem encNode_tget (Ψ : Instance n q ℚ) (v u : Fin n) (c : Fin q) :
    tget (encNode Ψ v).1.2 u.val c.val = Ψ.field u c := by
  rw [tget, encNode_fields_getD, getD_ofFn]

theorem nbrsL_eq (Φ : Instance n q ℚ) (hact : Φ.active = Finset.univ) (Ψ : Instance n q ℚ)
    (hg : Ψ.graph = Φ.graph) (v : Fin n) :
    nbrsL (edgeL Φ) (encNode Ψ v) = (nbrList Ψ v).map Fin.val := by
  unfold nbrsL nbrList
  rw [encNode_act_length, ← List.map_coe_finRange_eq_range, List.filter_map]
  congr 1
  apply List.filter_congr
  intro u _
  simp only [Function.comp, encNode_act_getD]
  show (decide (u ∈ Ψ.active) && adjL (edgeL Φ) v.val u.val) = decide (u ∈ neighbors Ψ v)
  rw [Bool.eq_iff_iff, Bool.and_eq_true, adjL_edgeL Φ hact]
  simp only [decide_eq_true_eq]
  rw [mem_neighbors, hg]

theorem prod_nbrList (Ψ : Instance n q ℚ) (v : Fin n) (g : Fin n → ℚ) :
    ((nbrList Ψ v).map g).prod = ∏ i ∈ neighbors Ψ v, g i := by
  classical
  unfold nbrList
  rw [← List.prod_toFinset _ ((List.nodup_finRange n).filter _)]
  congr 1; ext i; simp

theorem prodL_nbrsL (Φ : Instance n q ℚ) (hact : Φ.active = Finset.univ) (Ψ : Instance n q ℚ)
    (hg : Ψ.graph = Φ.graph) (v : Fin n) (g : ℕ → ℚ) :
    prodL ((nbrsL (edgeL Φ) (encNode Ψ v)).map g) = ∏ i ∈ neighbors Ψ v, g i.val := by
  rw [nbrsL_eq Φ hact Ψ hg, prodL_eq, List.map_map, prod_nbrList]; rfl

theorem tab_eq (F : ℕ → ℕ → ℚ) (G : Fin q → Fin q → ℚ) (h : ∀ a b : Fin q, F a.val b.val = G a b) :
    (List.range q).map (fun a => (List.range q).map (fun b => F a b)) = tabOf G := by
  rw [tabOf, range_map_eq]
  apply List.map_congr_left
  intro a _
  rw [range_map_eq]
  apply List.map_congr_left
  intro b _
  exact h a b

end Nodes

section Main
variable {n q : ℕ}

theorem zip_range_finRange {α : Type} (f : Fin n → α) :
    (List.range n).zip ((List.finRange n).map f) = (List.finRange n).map (fun u => (u.val, f u)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem rowMul_ofFn (f g : Fin q → ℚ) :
    rowMul (List.ofFn f) (List.ofFn g) = List.ofFn (fun c => f c * g c) := by
  unfold rowMul
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem pairsL_eq (q : ℕ) : pairsL q = (pairsF q).map (fun ab => (ab.1.val, ab.2.val)) := by
  unfold pairsL pairsF
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro a _
  rw [List.filter_map, List.map_map, List.map_map]
  congr 1
  · apply List.filter_congr
    intro b _
    simp [Fin.val_inj]

theorem childNode_eq (Φ : Instance n q ℚ) (hact : Φ.active = Finset.univ) (hΦ : IsPositive Φ)
    (Ψ : Instance n q ℚ) (hg : Ψ.graph = Φ.graph) (hi : Ψ.interaction = Φ.interaction)
    (v i : Fin n) (a b : Fin q) :
    childNode (edgeL Φ) (encNode Ψ v) i.val a.val b.val = encNode (child Ψ v i a b) i := by
  classical
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · show setFalse ((List.finRange n).map (fun u => decide (u ∈ Ψ.active))) v.val =
      (List.finRange n).map (fun u => decide (u ∈ (child Ψ v i a b).active))
    unfold setFalse
    rw [List.length_map, List.length_finRange, zip_range_finRange, List.map_map]
    apply List.map_congr_left
    intro u _
    simp only [Function.comp_apply, child_active, Finset.mem_erase]
    by_cases huv : u = v
    · subst huv; simp
    · have : u.val ≠ v.val := fun h => huv (Fin.ext h)
      simp [this, huv]
  · show ((List.range ((List.finRange n).map (fun u => (List.finRange q).map (Ψ.field u))).length).zip
        ((List.finRange n).map (fun u => (List.finRange q).map (Ψ.field u)))).map _ =
      (List.finRange n).map (fun u => (List.finRange q).map ((child Ψ v i a b).field u))
    rw [List.length_map, List.length_finRange, zip_range_finRange, List.map_map]
    apply List.map_congr_left
    intro u _
    simp only [Function.comp_apply]
    rw [encNode_act_getD, show (encNode Ψ v).2 = v.val from rfl]
    show _ = (List.finRange q).map (fun c => if u ∈ neighbors Ψ v then
      if u < i then Ψ.interaction v u a c * Ψ.field u c
      else if i < u then Ψ.interaction v u b c * Ψ.field u c
      else Ψ.field u c else Ψ.field u c)
    by_cases hu : u ∈ neighbors Ψ v
    · have hu' := (mem_neighbors Ψ v u).1 hu
      have hadj : Φ.graph.Adj v u := hg ▸ hu'.2
      have hcond : (decide (u ∈ Ψ.active) && adjL (edgeL Φ) v.val u.val) = true := by
        rw [Bool.and_eq_true, adjL_edgeL Φ hact]; exact ⟨decide_eq_true hu'.1, hadj⟩
      rw [if_pos hcond, interL_edgeL Φ hact hΦ v u hadj, ← hi, getD_tabOf, getD_tabOf,
        ← List.ofFn_eq_map, rowMul_ofFn, rowMul_ofFn]
      simp only [if_pos hu, List.ofFn_eq_map]
      have hlt : (u.val < i.val) = (u < i) := rfl
      have hgt : (i.val < u.val) = (i < u) := rfl
      by_cases h1 : u < i
      · rw [if_pos (show u.val < i.val from h1)]
        apply List.map_congr_left; intro c _; rw [if_pos h1, mul_comm]
      · rw [if_neg (show ¬ u.val < i.val from h1)]
        by_cases h2 : i < u
        · rw [if_pos (show i.val < u.val from h2)]
          apply List.map_congr_left; intro c _; rw [if_neg h1, if_pos h2, mul_comm]
        · rw [if_neg (show ¬ i.val < u.val from h2)]
          apply List.map_congr_left; intro c _; rw [if_neg h1, if_neg h2]
    · have hcond : (decide (u ∈ Ψ.active) && adjL (edgeL Φ) v.val u.val) = false := by
        rw [Bool.eq_false_iff]
        intro h
        rw [Bool.and_eq_true, adjL_edgeL Φ hact, decide_eq_true_iff] at h
        exact hu ((mem_neighbors Ψ v u).2 ⟨h.1, hg ▸ h.2⟩)
      rw [if_neg (by rw [hcond]; decide)]
      simp only [if_neg hu]

end Main

section Main2
variable {n q : ℕ}

theorem lookup_eq {α β : Type} [DecidableEq α] (l : List (α × β)) (t : α) (x : β) (d : α × β)
    (hmem : ∃ p ∈ l, p.1 = t) (hall : ∀ p ∈ l, p.1 = t → p.2 = x) :
    ((l.filter (fun p => decide (p.1 = t))).head?.getD d).2 = x := by
  obtain ⟨p, hp, hpt⟩ := hmem
  have hne : l.filter (fun p => decide (p.1 = t)) ≠ [] := by
    intro h0
    have : p ∈ l.filter (fun p => decide (p.1 = t)) := List.mem_filter.2 ⟨hp, decide_eq_true hpt⟩
    rw [h0] at this; simp at this
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (mt List.head?_eq_none_iff.1 hne)
  rw [hy, Option.getD_some]
  obtain ⟨hyl, hyt⟩ := List.mem_filter.1 (List.mem_of_mem_head? hy)
  exact hall y hyl (of_decide_eq_true hyt)

theorem ratioLo_ofFn (hq : 0 < q) (α β : Fin q → ℚ) :
    ratioLo q (List.ofFn α) (List.ofFn β) = finiteMin (fun c => α c / β c) := by
  unfold ratioLo
  rw [minL_eq hq]
  congr 1; funext c; rw [getD_ofFn, getD_ofFn]

theorem ratioHi_ofFn (hq : 0 < q) (α β : Fin q → ℚ) :
    ratioHi q (List.ofFn α) (List.ofFn β) = finiteMax (fun c => α c / β c) := by
  unfold ratioHi
  rw [maxL_eq hq]
  congr 1; funext c; rw [getD_ofFn, getD_ofFn]

theorem clampRound_true (P : ℕ) (x lo hi : ℚ) (h0 : 0 < lo) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    clampRound P true x lo hi = rdownQ P x := by
  unfold clampRound
  rw [if_pos ⟨h0, h1.trans h2⟩, if_pos rfl, min_eq_left h2, max_eq_right h1]

theorem clampRound_false (P : ℕ) (x lo hi : ℚ) (h0 : 0 < lo) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    clampRound P false x lo hi = rupQ P x := by
  unfold clampRound
  rw [if_pos ⟨h0, h1.trans h2⟩, if_neg (by decide), min_eq_left h2, max_eq_right h1]

theorem finiteMin_pos (hq : 0 < q) (f : Fin q → ℚ) (hf : ∀ c, 0 < f c) : 0 < finiteMin f := by
  obtain ⟨c, hc⟩ := exists_finiteMin hq f
  rw [hc]; exact hf c

end Main2

end LA

open LA in
theorem rootNode_eq {n q : ℕ} (hq : 3 ≤ q) (Φ : Instance n q ℚ) (hact : Φ.active = Finset.univ)
    (hΦ : IsPositive Φ) (ε : ℚ) (j : Fin n) :
    rootNode q (rawOf Φ ε) j.val = encNode (outerPinned Φ (fun _ => ⟨0, by omega⟩) j.val) j := by
  classical
  have hlen : (rawOf Φ ε).2.1.length = n := by simp [rawOf]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · show (List.range (rawOf Φ ε).2.1.length).map (fun u => decide (j.val ≤ u)) =
      (List.finRange n).map (fun u => decide (u ∈ (outerPinned Φ (fun _ => ⟨0, by omega⟩) j.val).active))
    rw [hlen, range_map_eq]
    apply List.map_congr_left
    intro u _
    simp [outerPinned, hact]
  · show (List.range (rawOf Φ ε).2.1.length).map (fun u => (List.range q).map (fun c =>
        tget (rawOf Φ ε).2.1 u c * prodL (((List.range (rawOf Φ ε).2.1.length).filter
          (fun w => decide (w < j.val) && adjL (rawOf Φ ε).2.2.1 w u)).map
          (fun w => tget (interL (rawOf Φ ε).2.2.1 w u) 0 c)))) =
      (List.finRange n).map (fun u => (List.finRange q).map
        ((outerPinned Φ (fun _ => ⟨0, by omega⟩) j.val).field u))
    rw [hlen, range_map_eq]
    apply List.map_congr_left
    intro u _
    rw [range_map_eq]
    apply List.map_congr_left
    intro c _
    have ht : tget (rawOf Φ ε).2.1 u.val c.val = Φ.field u c := by
      simp only [rawOf, tget]; rw [getD_finRange_map, getD_finRange_map]
    rw [ht]
    show _ = Φ.field u c * ∏ w ∈ Φ.active.filter (fun w => w.val < j.val ∧ Φ.graph.Adj w u),
      Φ.interaction w u ⟨0, by omega⟩ c
    congr 1
    show prodL (((List.range n).filter
          (fun w => decide (w < j.val) && adjL (edgeL Φ) w u.val)).map
          (fun w => tget (interL (edgeL Φ) w u.val) 0 c.val)) = _
    rw [← List.map_coe_finRange_eq_range, List.filter_map, List.map_map, prodL_eq,
      ← List.prod_toFinset _ ((List.nodup_finRange n).filter _)]
    apply Finset.prod_congr
    · ext w
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, Function.comp_apply,
        Bool.and_eq_true, adjL_edgeL Φ hact, hact, Finset.mem_univ, List.mem_finRange, true_and,
        decide_eq_true_eq]
    · intro w hw
      simp only [Finset.mem_filter] at hw
      simp only [Function.comp_apply]
      rw [interL_edgeL Φ hact hΦ w u hw.2.2]
      exact tget_tabOf (Φ.interaction w u) ⟨0, by omega⟩ c

open LA in
theorem childrenL_eq {n q : ℕ} (hq : 3 ≤ q) (Φ : Instance n q ℚ) (hact : Φ.active = Finset.univ)
    (hΦ : IsPositive Φ) (Ψ : Instance n q ℚ) (hg : Ψ.graph = Φ.graph)
    (hi : Ψ.interaction = Φ.interaction) (v : Fin n) :
    childrenL q (edgeL Φ) (encNode Ψ v) = (nbrList Ψ v).flatMap (fun i => (pairsF q).map
      (fun ab => ((i.val, (ab.1.val, ab.2.val)), encNode (child Ψ v i ab.1 ab.2) i))) := by
  unfold childrenL
  rw [nbrsL_eq Φ hact Ψ hg v, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  rw [pairsL_eq, List.map_map]
  apply List.map_congr_left
  intro ab _
  simp only [Function.comp_apply]
  rw [childNode_eq Φ hact hΦ Ψ hg hi v i ab.1 ab.2]

open LA in
theorem leafVal_eq {n q : ℕ} (hq : 3 ≤ q) (Φ : Instance n q ℚ) (hact : Φ.active = Finset.univ)
    (hΦ : IsPositive Φ) (Ψ : Instance n q ℚ) (hg : Ψ.graph = Φ.graph)
    (hi : Ψ.interaction = Φ.interaction) (v : Fin n) (P : ℕ) :
    leafVal q (edgeL Φ) (encNode Ψ v) = valOf (valM P 0 Ψ v) := by
  have hq0 : 0 < q := by omega
  have hrow : ∀ i ∈ neighbors Ψ v, interL (edgeL Φ) v.val i.val = tabOf (Ψ.interaction v i) := by
    intro i hi'
    rw [interL_edgeL Φ hact hΦ v i (hg ▸ ((mem_neighbors Ψ v i).1 hi').2), hi]
  refine Prod.ext ?_ ?_
  · apply tab_eq
    intro a b
    simp only [valM]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg (fun h => hab (Fin.ext h)), if_neg hab, show (encNode Ψ v).2 = v.val from rfl,
        encNode_tget, encNode_tget,
        prodL_nbrsL Φ hact Ψ hg v]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi'
      rw [hrow i hi', minL_eq hq0]
      congr 1; funext c; rw [tget_tabOf, tget_tabOf]
  · apply tab_eq
    intro a b
    simp only [valM]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg (fun h => hab (Fin.ext h)), if_neg hab, show (encNode Ψ v).2 = v.val from rfl,
        encNode_tget, encNode_tget,
        prodL_nbrsL Φ hact Ψ hg v]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi'
      rw [hrow i hi', maxL_eq hq0]
      congr 1; funext c; rw [tget_tabOf, tget_tabOf]

open LA in
theorem combineVal_eq {n q : ℕ} (hq : 3 ≤ q) (Φ : Instance n q ℚ) (hact : Φ.active = Finset.univ)
    (hΦ : IsPositive Φ) (Ψ : Instance n q ℚ) (hg : Ψ.graph = Φ.graph)
    (hi : Ψ.interaction = Φ.interaction) (hΨ : IsPositive Ψ) (v : Fin n) (hv : v ∈ Ψ.active)
    (P : ℕ) (hP : 3 ≤ P) (t : ℕ) :
    combineVal q P (edgeL Φ) (encNode Ψ v) ((nbrList Ψ v).flatMap (fun i => (pairsF q).map
      (fun ab => ((i.val, (ab.1.val, ab.2.val)), valOf (valM P t (child Ψ v i ab.1 ab.2) i))))) =
      valOf (valM P (t+1) Ψ v) := by
  have hq0 : 0 < q := by omega
  set cv := (nbrList Ψ v).flatMap (fun i => (pairsF q).map
      (fun ab => ((i.val, (ab.1.val, ab.2.val)), valOf (valM P t (child Ψ v i ab.1 ab.2) i))))
    with hcv
  have hrow : ∀ i ∈ neighbors Ψ v, interL (edgeL Φ) v.val i.val = tabOf (Ψ.interaction v i) := by
    intro i hi'
    rw [interL_edgeL Φ hact hΦ v i (hg ▸ ((mem_neighbors Ψ v i).1 hi').2), hi]
  have hlook : ∀ i ∈ neighbors Ψ v, ∀ a b : Fin q, a ≠ b →
      lookupVal cv (i.val, (a.val, b.val)) = valOf (valM P t (child Ψ v i a b) i) := by
    intro i hi' a b hab
    unfold lookupVal
    apply lookup_eq
    · refine ⟨((i.val, (a.val, b.val)), valOf (valM P t (child Ψ v i a b) i)), ?_, rfl⟩
      rw [hcv, List.mem_flatMap]
      refine ⟨i, by simp [nbrList, hi'], List.mem_map.2 ⟨(a, b), ?_, rfl⟩⟩
      simp [pairsF, Ne.symm hab]
    · intro p hp hpt
      rw [hcv, List.mem_flatMap] at hp
      obtain ⟨i', -, hp⟩ := hp
      obtain ⟨ab', -, rfl⟩ := List.mem_map.1 hp
      simp only [Prod.mk.injEq] at hpt
      have e1 : i' = i := Fin.ext hpt.1
      have e2 : ab'.1 = a := Fin.ext hpt.2.1
      have e3 : ab'.2 = b := Fin.ext hpt.2.2
      subst e1 e2 e3
      rfl
  have hpos : ∀ i ∈ neighbors Ψ v, ∀ a c : Fin q, 0 < Ψ.interaction v i a c := by
    intro i hi' a c
    obtain ⟨h1, h2⟩ := (mem_neighbors Ψ v i).1 hi'
    exact (hΨ.2 v hv i h1 h2).1 a c
  have hlo : ∀ i ∈ neighbors Ψ v, ∀ a b : Fin q,
      0 < finiteMin (fun c => Ψ.interaction v i a c / Ψ.interaction v i b c) :=
    fun i hi' a b => finiteMin_pos hq0 _ (fun c => div_pos (hpos i hi' a c) (hpos i hi' b c))
  refine Prod.ext ?_ ?_
  · apply tab_eq
    intro a b
    simp only [valM]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg (fun h => hab (Fin.ext h)), if_neg hab, show (encNode Ψ v).2 = v.val from rfl,
        encNode_tget, encNode_tget,
        prodL_nbrsL Φ hact Ψ hg v]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi'
      rw [hlook i hi' a b hab, hrow i hi', getD_tabOf, getD_tabOf]
      show clampRound P true (candMinL q (tabOf (valM P t (child Ψ v i a b) i).1)
        (tabOf (valM P t (child Ψ v i a b) i).2) _ _) _ _ = _
      rw [candMinL_eq, ratioLo_ofFn hq0, ratioHi_ofFn hq0]
      obtain ⟨r1, r2, r3⟩ := cand_range hq P t hP (child Ψ v i a b)
        (isPositive_child Ψ hΨ v i hv a b) i (mem_child_active Ψ v i a b hi')
        (Ψ.interaction v i a) (Ψ.interaction v i b) (hpos i hi' a) (hpos i hi' b)
      exact clampRound_true P _ _ _ (hlo i hi' a b) r1 (r2.trans r3)
  · apply tab_eq
    intro a b
    simp only [valM]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg (fun h => hab (Fin.ext h)), if_neg hab, show (encNode Ψ v).2 = v.val from rfl,
        encNode_tget, encNode_tget,
        prodL_nbrsL Φ hact Ψ hg v]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi'
      rw [hlook i hi' a b hab, hrow i hi', getD_tabOf, getD_tabOf]
      show clampRound P false (candMaxL q (tabOf (valM P t (child Ψ v i a b) i).1)
        (tabOf (valM P t (child Ψ v i a b) i).2) _ _) _ _ = _
      rw [candMaxL_eq, ratioLo_ofFn hq0, ratioHi_ofFn hq0]
      obtain ⟨r1, r2, r3⟩ := cand_range hq P t hP (child Ψ v i a b)
        (isPositive_child Ψ hΨ v i hv a b) i (mem_child_active Ψ v i a b hi')
        (Ψ.interaction v i a) (Ψ.interaction v i b) (hpos i hi' a) (hpos i hi' b)
      exact clampRound_false P _ _ _ (hlo i hi' a b) (r1.trans r2) r3

end MSCAlg

end

noncomputable section

namespace MSCAlg
open MultiSpinCounting.Positive OnlineCRS.Combine

namespace LB

def F (q : ℕ) (E : EdgeL) (lev : List Entry) : List Entry :=
  ((List.range lev.length).zip lev).flatMap (fun p =>
    (childrenL q E p.2.2).map (fun c => ((p.1, c.1), c.2)))

theorem nextLevel_eq (q : ℕ) (E : EdgeL) (pad : ℕ) (lev : List Entry) :
    nextLevel q E pad lev = (F q E lev).take pad := rfl

theorem sum_flatMap' {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem sum_F (q : ℕ) (E : EdgeL) (f : Node → ℕ) (lev : List Entry) :
    ((F q E lev).map (fun e => f e.2)).sum =
      (lev.map (fun e => ((childrenL q E e.2).map (fun c => f c.2)).sum)).sum := by
  unfold F
  rw [sum_flatMap']
  have h := List.map_snd_zip (l₁ := List.range lev.length) (l₂ := lev) (by simp)
  conv_rhs => rw [← h]
  simp [List.map_map, Function.comp_def]

theorem sum_F_desc (q : ℕ) (E : EdgeL) (j : ℕ) (lev : List Entry) :
    ((F q E lev).map (fun e => descCount q E j e.2)).sum =
      (lev.map (fun e => descCount q E (j+1) e.2)).sum := by
  rw [sum_F]; rfl

theorem sum_iter (q : ℕ) (E : EdgeL) (k : ℕ) : ∀ (j : ℕ) (lev : List Entry),
    (((F q E)^[k] lev).map (fun e => descCount q E j e.2)).sum =
      (lev.map (fun e => descCount q E (j+k) e.2)).sum := by
  induction k with
  | zero => intro j lev; rfl
  | succ k ih =>
    intro j lev
    rw [Function.iterate_succ_apply, ih, sum_F_desc]
    simp only [Nat.add_assoc]

theorem length_iter (q : ℕ) (E : EdgeL) (k : ℕ) (lev : List Entry) :
    ((F q E)^[k] lev).length = (lev.map (fun e => descCount q E k e.2)).sum := by
  have := sum_iter q E k 0 lev
  simp only [Nat.zero_add] at this
  rw [← this]
  simp [descCount]

theorem levelsRev_succ (q : ℕ) (E : EdgeL) (pad k : ℕ) (roots : List Entry) :
    levelsRev q E pad (k+1) roots =
      nextLevel q E pad ((levelsRev q E pad k roots).head?.getD []) :: levelsRev q E pad k roots := by
  unfold levelsRev; rw [List.range_succ, List.foldl_append]; rfl

theorem levelsRev_head (q : ℕ) (E : EdgeL) (pad k : ℕ) (roots : List Entry) :
    (levelsRev q E pad k roots).head?.getD [] = (nextLevel q E pad)^[k] roots := by
  induction k with
  | zero => rfl
  | succ k ih => rw [levelsRev_succ, Function.iterate_succ_apply', ← ih]; rfl

theorem iter_untrunc (q : ℕ) (E : EdgeL) (pad R : ℕ) (roots : List Entry)
    (hpad : ∀ r ≤ R, (roots.map (fun e => descCount q E r e.2)).sum ≤ pad) :
    ∀ k ≤ R, (nextLevel q E pad)^[k] roots = (F q E)^[k] roots := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega), nextLevel_eq,
      List.take_of_length_le]
    rw [← Function.iterate_succ_apply' (F q E), length_iter]
    exact hpad _ hk

theorem filter_zip_range'_nil {α : Type*} (lev : List α) (s idx : ℕ)
    (h : ∀ m ∈ List.range' s lev.length, m ≠ idx) :
    ((List.range' s lev.length).zip lev).filter (fun p => decide (p.1 = idx)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  have := (List.of_mem_zip hp).1
  simpa using h _ this

theorem filter_zip_range' {α : Type*} (lev : List α) : ∀ (s idx : ℕ) (h1 : s ≤ idx)
    (h2 : idx < s + lev.length),
    ((List.range' s lev.length).zip lev).filter (fun p => decide (p.1 = idx)) =
      [(idx, lev[idx - s]'(by omega))] := by
  induction lev with
  | nil => intro s idx h1 h2; simp at h2; omega
  | cons a l ih =>
    intro s idx h1 h2
    simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.filter_cons]
    by_cases hs : s = idx
    · subst hs
      simp only [decide_true, if_true, Nat.sub_self, List.getElem_cons_zero]
      rw [filter_zip_range'_nil]
      intro m hm
      simp [List.mem_range'] at hm
      omega
    · simp only [hs, decide_false]
      simp only [List.length_cons] at h2
      rw [ih (s+1) idx (by omega) (by omega)]
      have : idx - s = (idx - (s+1)) + 1 := by omega
      simp [this]

theorem flatMap_ite {α β : Type*} (ps : List α) (P : α → Prop) [DecidablePred P] (M : α → List β) :
    ps.flatMap (fun p => if P p then M p else []) = (ps.filter (fun p => decide (P p))).flatMap M := by
  induction ps with
  | nil => rfl
  | cons a l ih =>
    by_cases h : P a <;> simp [h, ih]

theorem filterF (q : ℕ) (E : EdgeL) (lev : List Entry) (i : ℕ) (hi : i < lev.length) :
    (F q E lev).filter (fun e => decide (e.1.1 = i)) =
      (childrenL q E (lev[i]).2).map (fun c => ((i, c.1), c.2)) := by
  unfold F
  rw [List.filter_flatMap]
  have hinner : ∀ p : ℕ × Entry, ((childrenL q E p.2.2).map (fun c => ((p.1, c.1), c.2))).filter
      (fun e => decide (e.1.1 = i)) =
      if p.1 = i then (childrenL q E p.2.2).map (fun c => ((p.1, c.1), c.2)) else [] := by
    intro p
    split_ifs with h
    · apply List.filter_eq_self.2
      intro e he
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 he
      simp [h]
    · apply List.filter_eq_nil_iff.2
      intro e he
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 he
      simp [h]
  simp only [hinner]
  rw [flatMap_ite, List.range_eq_range', filter_zip_range' lev 0 i (by omega) (by omega)]
  simp

theorem zip_map_self {α β : Type*} (l : List α) (g : α → β) :
    l.zip (l.map g) = l.map (fun e => (e, g e)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem levelVals_step (q P : ℕ) (E : EdgeL) (t : ℕ) (lev : List Entry) :
    levelVals q P E (F q E lev, (F q E lev).map (fun e => valRec q P E t e.2)) lev =
      (lev, lev.map (fun e => valRec q P E (t+1) e.2)) := by
  unfold levelVals
  dsimp only
  rw [zip_map_self]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_map, List.getElem_zip, List.getElem_range]
    have hf : ∀ (l : List Entry), (List.filter (fun e : Entry × Val => decide (e.1.1.1 = i))
        (l.map (fun e => (e, valRec q P E t e.2)))).map (fun e => (e.1.1.2, e.2)) =
        (l.filter (fun e => decide (e.1.1 = i))).map (fun e => (e.1.2, valRec q P E t e.2)) := by
      intro l
      rw [List.filter_map, List.map_map]
      rfl
    rw [hf, filterF q E lev i (by simpa using h2), List.map_map]
    rfl

theorem fold_main (q P : ℕ) (E : EdgeL) (pad : ℕ) (roots : List Entry) (R : ℕ)
    (hU : ∀ k ≤ R, (nextLevel q E pad)^[k] roots = (F q E)^[k] roots) :
    ∀ k, k + 1 ≤ R → ∀ t, (levelsRev q E pad k roots).foldl (levelVals q P E)
      ((F q E)^[k+1] roots, ((F q E)^[k+1] roots).map (fun e => valRec q P E t e.2)) =
      (roots, roots.map (fun e => valRec q P E (t+k+1) e.2)) := by
  intro k
  induction k with
  | zero =>
    intro _ t
    simp only [levelsRev, List.range_zero, List.foldl_nil, List.foldl_cons]
    rw [Function.iterate_one, levelVals_step]
  | succ k ih =>
    intro hk t
    rw [levelsRev_succ, levelsRev_head, List.foldl_cons,
      ← Function.iterate_succ_apply' (nextLevel q E pad), hU (k+1) (by omega),
      Function.iterate_succ_apply' (F q E) (k+1), levelVals_step, ih (by omega)]
    have e : t + 1 + k + 1 = t + (k + 1) + 1 := by omega
    rw [e]

end LB

theorem rootVals_eq (q P : ℕ) (E : EdgeL) (pad R : ℕ) (roots : List Entry)
    (hpad : ∀ r ≤ R, (roots.map (fun e => descCount q E r e.2)).sum ≤ pad) :
    rootVals q P E pad R roots = roots.map (fun e => valRec q P E R e.2) := by
  have hU := LB.iter_untrunc q E pad R roots hpad
  cases R with
  | zero => rfl
  | succ k =>
    unfold rootVals
    rw [LB.levelsRev_succ, List.tail_cons, List.head?_cons, Option.getD_some, LB.levelsRev_head,
      ← Function.iterate_succ_apply' (nextLevel q E pad), hU (k+1) le_rfl]
    have := LB.fold_main q P E pad roots (k+1) hU k le_rfl 0
    simp only [Nat.zero_add] at this
    rw [show (fun e : Entry => leafVal q E e.2) = (fun e => valRec q P E 0 e.2) from rfl, this]

end MSCAlg

end

noncomputable section

namespace MSCAlg
open MultiSpinCounting.Positive OnlineCRS.Combine

namespace LC

variable {n q : ℕ}

theorem child_active (Φ : Instance n q ℚ) (v i : Fin n) (a b : Fin q) :
    (child Φ v i a b).active = Φ.active.erase v := rfl

theorem child_graph (Φ : Instance n q ℚ) (v i : Fin n) (a b : Fin q) :
    (child Φ v i a b).graph = Φ.graph := rfl

theorem child_interaction (Φ : Instance n q ℚ) (v i : Fin n) (a b : Fin q) :
    (child Φ v i a b).interaction = Φ.interaction := rfl

theorem mem_neighbors {Φ : Instance n q ℚ} {v u : Fin n} :
    u ∈ neighbors Φ v ↔ u ∈ Φ.active ∧ Φ.graph.Adj v u := by
  unfold neighbors; simp

theorem child_pos (Φ : Instance n q ℚ) (hΦ : IsPositive Φ) (v : Fin n) (hv : v ∈ Φ.active)
    (i : Fin n) (a b : Fin q) : IsPositive (child Φ v i a b) := by
  obtain ⟨hf, hA⟩ := hΦ
  refine ⟨?_, ?_⟩
  · intro u hu c
    rw [child_active, Finset.mem_erase] at hu
    unfold child
    simp only
    split_ifs with h1 h2 h3
    · have := (hA v hv u (mem_neighbors.1 h1).1 (mem_neighbors.1 h1).2).1 a c
      exact mul_pos this (hf u hu.2 c)
    · have := (hA v hv u (mem_neighbors.1 h1).1 (mem_neighbors.1 h1).2).1 b c
      exact mul_pos this (hf u hu.2 c)
    · exact hf u hu.2 c
    · exact hf u hu.2 c
  · intro u hu w hw huw
    rw [child_active, Finset.mem_erase] at hu hw
    exact hA u hu.2 w hw.2 huw

theorem mem_child_active (Φ : Instance n q ℚ) (v i : Fin n) (a b : Fin q)
    (hi : i ∈ neighbors Φ v) : i ∈ (child Φ v i a b).active := by
  rw [child_active, Finset.mem_erase]
  obtain ⟨h1, h2⟩ := mem_neighbors.1 hi
  exact ⟨fun h => (h ▸ h2 : Φ.graph.Adj v v).ne rfl, h1⟩

open Classical in
theorem mem_saw {Φ : Instance n q ℚ} {v : Fin n} {l : ℕ} :
    sawCount Φ v l = (Finset.univ.filter (fun f : Fin (l+1) → Fin n =>
      f 0 = v ∧ Function.Injective f ∧ (∀ k, f k ∈ Φ.active) ∧
      ∀ k : Fin l, Φ.graph.Adj (f k.castSucc) (f k.succ))).card := by
  unfold sawCount; convert rfl

theorem saw_zero (Φ : Instance n q ℚ) (v : Fin n) (hv : v ∈ Φ.active) : sawCount Φ v 0 = 1 := by
  rw [mem_saw, Finset.card_eq_one]
  refine ⟨fun _ => v, ?_⟩
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨h0, -, -, -⟩; funext k; rw [Fin.fin_one_eq_zero k, h0]
  · rintro rfl
    exact ⟨rfl, fun x y _ => by rw [Fin.fin_one_eq_zero x, Fin.fin_one_eq_zero y], fun _ => hv, fun k => k.elim0⟩

theorem saw_succ (Φ : Instance n q ℚ) (v : Fin n) (hv : v ∈ Φ.active) (a b : Fin q) (l : ℕ) :
    ∑ i ∈ neighbors Φ v, sawCount (child Φ v i a b) i l = sawCount Φ v (l+1) := by
  rw [mem_saw]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g => g 1) (t := neighbors Φ v)]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [mem_saw]
    symm
    apply Finset.card_nbij' (fun g => fun k => g k.succ) (fun f => Fin.cons v f)
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter,
        Set.mem_ofPred_eq] at hg ⊢
      obtain ⟨⟨h0, hinj, hact, hadj⟩, h1⟩ := hg
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← h1]; rfl
      · intro x y hxy; exact Fin.succ_injective _ (hinj hxy)
      · intro k
        rw [child_active, Finset.mem_erase]
        refine ⟨?_, hact _⟩
        intro h; rw [← h0] at h; exact Fin.succ_ne_zero k (hinj h)
      · intro k
        have := hadj k.succ
        rw [← Fin.succ_castSucc] at this
        exact this
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter,
        Set.mem_ofPred_eq] at hf ⊢
      obtain ⟨h0, hinj, hact, hadj⟩ := hf
      have hact' : ∀ k, f k ∈ Φ.active ∧ f k ≠ v := by
        intro k; have := hact k; rw [child_active, Finset.mem_erase] at this; exact ⟨this.2, this.1⟩
      refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_⟩
      · rw [Fin.cons_injective_iff]
        exact ⟨fun ⟨k, hk⟩ => (hact' k).2 hk, hinj⟩
      · intro k
        refine Fin.cases ?_ ?_ k
        · exact hv
        · intro j; exact (hact' j).1
      · intro k
        refine Fin.cases ?_ ?_ k
        · show Φ.graph.Adj v (f 0)
          rw [h0]; exact (mem_neighbors.1 hi).2
        · intro j
          have := hadj j
          rw [child_graph] at this
          simpa [← Fin.succ_castSucc] using this
      · show f 0 = i; exact h0
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter,
        Set.mem_ofPred_eq] at hg
      rw [← hg.1.1]; exact Fin.cons_self_tail g
    · intro f _; rfl
  · intro g hg
    simp only [Finset.mem_univ, true_and, Finset.coe_filter] at hg
    obtain ⟨h0, hinj, hact, hadj⟩ := hg
    show g 1 ∈ (neighbors Φ v : Set (Fin n))
    rw [Finset.mem_coe, mem_neighbors]
    refine ⟨hact 1, ?_⟩
    have := hadj 0
    rw [← h0]; exact this

theorem mem_nbrList {Ψ : Instance n q ℚ} {v i : Fin n} : i ∈ nbrList Ψ v ↔ i ∈ neighbors Ψ v := by
  unfold nbrList; simp

theorem nbrList_sum (Ψ : Instance n q ℚ) (v : Fin n) (f : Fin n → ℕ) :
    ((nbrList Ψ v).map f).sum = ∑ i ∈ neighbors Ψ v, f i := by
  have hnd : (nbrList Ψ v).Nodup := (List.nodup_finRange n).filter _
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext i; simp [mem_nbrList]

theorem pairsF_length_le (q : ℕ) : (pairsF q).length ≤ q ^ 2 := by
  unfold pairsF
  rw [List.length_flatMap]
  calc ((List.finRange q).map (fun a => (((List.finRange q).filter (fun b => b ≠ a)).map
        (fun b => (a, b))).length)).sum ≤ ((List.finRange q).map (fun _ => q)).sum := by
        apply List.sum_le_sum
        intro a _
        simp only [List.length_map]
        exact (List.length_filter_le _ _).trans (by simp)
    _ = q ^ 2 := by simp [List.sum_replicate, sq]

theorem sum_flatMap' {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map (fun x => ((f x).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem finset_sum_list {α β : Type} (s : Finset α) (L : List β) (g : α → β → ℕ) :
    ∑ i ∈ s, (L.map (g i)).sum = (L.map (fun b => ∑ i ∈ s, g i b)).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [Finset.sum_add_distrib, ih]

theorem getD_map_finRange {α : Type} (f : Fin q → α) (a : ℕ) (h : a < q) (d : α) :
    ((List.finRange q).map f).getD a d = f ⟨a, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

theorem tget_tabOf (A : Fin q → Fin q → ℚ) (a c : ℕ) (ha : a < q) (hc : c < q) :
    tget (tabOf A) a c = A ⟨a, ha⟩ ⟨c, hc⟩ := by
  unfold tget tabOf
  rw [getD_map_finRange _ a ha, getD_map_finRange _ c hc]

theorem prodL_eq (xs : List ℚ) : prodL xs = xs.prod := by
  unfold prodL; exact List.prod_eq_foldl.symm

theorem prod_finRange {M : Type} [CommMonoid M] (f : Fin n → M) :
    ((List.finRange n).map f).prod = ∏ j, f j := by
  rw [← List.ofFn_eq_map, List.prod_ofFn]

theorem outer_mem_active (Φ : Instance n q ℚ) (σ : Fin n → Fin q) (j : ℕ) (u : Fin n) :
    u ∈ (outerPinned Φ σ j).active ↔ u ∈ Φ.active ∧ j ≤ u.val := by
  unfold outerPinned; simp

theorem outer_graph (Φ : Instance n q ℚ) (σ : Fin n → Fin q) (j : ℕ) :
    (outerPinned Φ σ j).graph = Φ.graph := rfl

theorem outer_interaction (Φ : Instance n q ℚ) (σ : Fin n → Fin q) (j : ℕ) :
    (outerPinned Φ σ j).interaction = Φ.interaction := rfl

theorem outer_pos (Φ : Instance n q ℚ) (hΦ : IsPositive Φ) (σ : Fin n → Fin q) (j : ℕ) :
    IsPositive (outerPinned Φ σ j) := by
  refine ⟨fun u hu a => ?_, fun u hu w hw h => ?_⟩
  · rw [outer_mem_active] at hu
    unfold outerPinned
    simp only
    refine mul_pos (hΦ.1 u hu.1 a) (Finset.prod_pos fun w hw => ?_)
    simp only [Finset.mem_filter] at hw
    exact (hΦ.2 w hw.1 u hu.1 hw.2.2).1 _ _
  · rw [outer_mem_active] at hu hw
    exact hΦ.2 u hu.1 w hw.1 h

theorem saw_mono (Ψ Φ : Instance n q ℚ) (hg : Ψ.graph = Φ.graph) (hs : Ψ.active ⊆ Φ.active)
    (v : Fin n) (l : ℕ) : sawCount Ψ v l ≤ sawCount Φ v l := by
  rw [mem_saw, mem_saw, hg]
  apply Finset.card_le_card
  intro f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨h0, h1, h2, h3⟩
  exact ⟨h0, h1, fun k => hs (h2 k), h3⟩

theorem saw_outer_le (Φ : Instance n q ℚ) (hact : Φ.active = Finset.univ) (σ : Fin n → Fin q)
    (j : Fin n) (r : ℕ) : sawCount (outerPinned Φ σ j.val) j r ≤ sawMax Φ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [saw_zero _ _ ((outer_mem_active _ _ _ _).2 ⟨hact ▸ Finset.mem_univ _, le_rfl⟩)]
    simp [sawMax]
  · unfold sawMax
    rw [if_neg (by omega)]
    refine (saw_mono (outerPinned Φ σ j.val) Φ rfl (fun u hu => ((outer_mem_active Φ σ j.val u).1 hu).1) j r).trans ?_
    exact Finset.le_sup (f := fun v => sawCount Φ v r) (hact ▸ Finset.mem_univ j)

theorem weight0_eq (hq : 3 ≤ q) (Φ : Instance n q ℚ) (hact : Φ.active = Finset.univ) (ε : ℚ) :
    ((weight0 (rawOf Φ ε) : ℚ) : ℝ) = weight (realInstance Φ) (fun _ => (⟨0, by omega⟩ : Fin q)) := by
  classical
  have h0 : 0 < q := by omega
  set a0 : Fin q := ⟨0, h0⟩ with ha0
  have h1 : ((List.finRange n).map (fun u => (List.finRange q).map (Φ.field u))).map
      (fun row => row.getD 0 0) = (List.finRange n).map (fun u => Φ.field u a0) := by
    rw [List.map_map]
    exact List.map_congr_left (fun u _ => getD_map_finRange _ 0 h0 0)
  have h2 : (edgeL Φ).map (fun e => tget e.2 0 0) =
      (edgesSorted Φ).map (fun e => Φ.interaction e.1 e.2 a0 a0) := by
    rw [edgeL, List.map_map]
    exact List.map_congr_left (fun e _ => tget_tabOf _ 0 0 h0 h0)
  have hw : weight0 (rawOf Φ ε) = (∏ u, Φ.field u a0) * ∏ e ∈ edges Φ, Φ.interaction e.1 e.2 a0 a0 := by
    show prodL (((List.finRange n).map (fun u => (List.finRange q).map (Φ.field u))).map
      (fun row => row.getD 0 0)) * prodL ((edgeL Φ).map (fun e => tget e.2 0 0)) = _
    rw [h1, h2, prodL_eq, prodL_eq, prod_finRange, edgesSorted,
      ((List.mergeSort_perm _ _).map _).prod_eq, Finset.prod_map_toList]
  rw [hw, Rat.cast_mul, Rat.cast_prod, Rat.cast_prod]
  unfold weight realInstance
  simp only
  congr 1
  · rw [Finset.prod_coe_sort Φ.active (fun u => ((Φ.field u a0 : ℚ) : ℝ)), hact]
  · rw [Finset.prod_congr rfl (fun (u : {u // u ∈ Φ.active}) _ => Finset.prod_coe_sort Φ.active (fun v =>
      if u.val < v ∧ Φ.graph.Adj u.val v then ((Φ.interaction u.val v a0 a0 : ℚ) : ℝ) else 1))]
    rw [Finset.prod_coe_sort Φ.active (fun u => ∏ v ∈ Φ.active,
      if u < v ∧ Φ.graph.Adj u v then ((Φ.interaction u v a0 a0 : ℚ) : ℝ) else 1)]
    unfold edges
    rw [Finset.prod_filter, Finset.prod_product]

section Main
variable (hq : 3 ≤ q) (Φ : Instance n q ℚ) (hact : Φ.active = Finset.univ) (hΦ : IsPositive Φ)
include hq hact hΦ

theorem valRec_eq (P : ℕ) (hP : 3 ≤ P) (t : ℕ) : ∀ (Ψ : Instance n q ℚ), Ψ.graph = Φ.graph →
    Ψ.interaction = Φ.interaction → IsPositive Ψ → ∀ v ∈ Ψ.active,
    valRec q P (edgeL Φ) t (encNode Ψ v) = valOf (valM P t Ψ v) := by
  induction t with
  | zero => intro Ψ hg hi _ v _; exact leafVal_eq hq Φ hact hΦ Ψ hg hi v P
  | succ t ih =>
    intro Ψ hg hi hΨ v hv
    rw [valRec, childrenL_eq hq Φ hact hΦ Ψ hg hi v, List.map_flatMap]
    rw [← combineVal_eq hq Φ hact hΦ Ψ hg hi hΨ v hv P hP t]
    congr 1
    apply List.flatMap_congr
    intro i hi'
    rw [mem_nbrList] at hi'
    rw [List.map_map]
    apply List.map_congr_left
    intro ab _
    simp only [Function.comp]
    rw [ih (child Ψ v i ab.1 ab.2) hg hi (child_pos Ψ hΨ v hv i _ _) i
      (mem_child_active Ψ v i _ _ hi')]

theorem descCount_le (r : ℕ) : ∀ (Ψ : Instance n q ℚ), Ψ.graph = Φ.graph →
    Ψ.interaction = Φ.interaction → ∀ v ∈ Ψ.active,
    descCount q (edgeL Φ) r (encNode Ψ v) ≤ q ^ (2 * r) * sawCount Ψ v r := by
  induction r with
  | zero => intro Ψ _ _ v hv; simp [descCount, saw_zero Ψ v hv]
  | succ r ih =>
    intro Ψ hg hi v hv
    rw [descCount, childrenL_eq hq Φ hact hΦ Ψ hg hi v, sum_flatMap']
    calc ((nbrList Ψ v).map (fun i => (((pairsF q).map (fun ab =>
            ((i.val, (ab.1.val, ab.2.val)), encNode (child Ψ v i ab.1 ab.2) i))).map
            (fun c => descCount q (edgeL Φ) r c.2)).sum)).sum
        ≤ ((nbrList Ψ v).map (fun i => ((pairsF q).map (fun ab =>
            q ^ (2 * r) * sawCount (child Ψ v i ab.1 ab.2) i r)).sum)).sum := by
          apply List.sum_le_sum
          intro i hi'
          rw [mem_nbrList] at hi'
          rw [List.map_map]
          apply List.sum_le_sum
          intro ab _
          exact ih (child Ψ v i ab.1 ab.2) hg hi i (mem_child_active Ψ v i _ _ hi')
      _ = ((pairsF q).map (fun ab => q ^ (2 * r) * sawCount Ψ v (r + 1))).sum := by
          rw [nbrList_sum, finset_sum_list]
          congr 1
          apply List.map_congr_left
          intro ab _
          rw [← Finset.mul_sum, saw_succ Ψ v hv]
      _ ≤ q ^ (2 * (r + 1)) * sawCount Ψ v (r + 1) := by
          rw [List.map_const', List.sum_replicate, smul_eq_mul]
          calc (pairsF q).length * (q ^ (2 * r) * sawCount Ψ v (r + 1))
              ≤ q ^ 2 * (q ^ (2 * r) * sawCount Ψ v (r + 1)) :=
                Nat.mul_le_mul_right _ (pairsF_length_le q)
            _ = _ := by ring

end Main

end LC

open LC in

theorem coreZ_correct (q : ℕ) (hq : 3 ≤ q) (cR cP : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (Φ : Instance n q ℚ) (hact : Φ.active = Finset.univ) (hΦ : IsPositive Φ) (ε : ℚ) (pad : ℕ)
    (hpad : ∀ r ≤ depthOf cR n ε, n * q ^ (2 * r) * sawMax Φ r ≤ pad) :
    (coreZ q cR cP (rawOf Φ ε) pad : ℝ) = zhatMath cR cP ⟨0, by omega⟩ Φ ε := by
  classical
  set a0 : Fin q := ⟨0, by omega⟩ with ha0
  set P := precOf cP n ε with hPdef
  set R := depthOf cR n ε with hRdef
  have hP : 3 ≤ P := by rw [hPdef]; unfold precOf; omega
  have hlen : (rawOf Φ ε).2.1.length = n := by simp [rawOf]
  set roots : List Entry := (List.finRange n).map (fun j : Fin n =>
    ((j.val, (0, (0, 0))), encNode (outerPinned Φ (fun _ => a0) j.val) j)) with hroots_def
  have hroots : (List.range (rawOf Φ ε).2.1.length).map
      (fun j => ((j, (0, (0, 0))), rootNode q (rawOf Φ ε) j)) = roots := by
    rw [hlen, ← List.map_coe_finRange_eq_range, List.map_map, hroots_def]
    apply List.map_congr_left
    intro j _
    simp only [Function.comp]
    rw [rootNode_eq hq Φ hact hΦ ε j]
  have hcore : coreZ q cR cP (rawOf Φ ε) pad = weight0 (rawOf Φ ε) *
      prodL ((rootVals q P (edgeL Φ) pad R roots).map
        (fun w => (candMinL q w.1 w.2 (e0L q) (onesL q))⁻¹)) := by
    unfold coreZ
    rw [hroots, hlen]
    rfl
  have hjact : ∀ j : Fin n, j ∈ (outerPinned Φ (fun _ => a0) j.val).active := fun j =>
    (outer_mem_active _ _ _ _).2 ⟨hact ▸ Finset.mem_univ _, le_rfl⟩
  have hpad' : ∀ r ≤ R, (roots.map (fun e => descCount q (edgeL Φ) r e.2)).sum ≤ pad := by
    intro r hr
    refine le_trans ?_ (hpad r hr)
    refine (List.sum_le_card_nsmul _ (q ^ (2 * r) * sawMax Φ r) ?_).trans ?_
    · intro x hx
      simp only [hroots_def, List.map_map, List.mem_map, Function.comp] at hx
      obtain ⟨j, _, rfl⟩ := hx
      refine (descCount_le hq Φ hact hΦ r (outerPinned Φ (fun _ => a0) j.val) rfl rfl j (hjact j)).trans ?_
      exact Nat.mul_le_mul_left _ (saw_outer_le Φ hact _ j r)
    · simp [hroots_def, mul_assoc]
  rw [hcore, rootVals_eq q P (edgeL Φ) pad R roots hpad', hroots_def, List.map_map, List.map_map]
  have he0 : e0L q = List.ofFn (fun c : Fin q => if c = a0 then (1 : ℚ) else 0) := by
    rw [List.ofFn_eq_map, e0L, ← List.map_coe_finRange_eq_range, List.map_map]
    apply List.map_congr_left
    intro c _
    simp [ha0, Fin.ext_iff]
  have hones : onesL q = List.ofFn (fun _ : Fin q => (1 : ℚ)) := by
    rw [List.ofFn_const]; rfl
  have hval : ∀ j : Fin n, (((fun w : Val => (candMinL q w.1 w.2 (e0L q) (onesL q))⁻¹) ∘
      (fun e : Entry => valRec q P (edgeL Φ) R e.2)) ∘ (fun j : Fin n =>
        ((j.val, (0, (0, 0))), encNode (outerPinned Φ (fun _ => a0) j.val) j))) j =
      (candMin (valM P R (outerPinned Φ (fun _ => a0) j.val) j).1
        (valM P R (outerPinned Φ (fun _ => a0) j.val) j).2
        (fun c => if c = a0 then 1 else 0) (fun _ => 1))⁻¹ := by
    intro j
    simp only [Function.comp]
    rw [valRec_eq hq Φ hact hΦ P hP R (outerPinned Φ (fun _ => a0) j.val) rfl rfl (outer_pos Φ hΦ _ _) j (hjact j)]
    simp only [valOf]
    rw [he0, hones, candMinL_eq]
  rw [List.map_congr_left (fun j _ => hval j), prodL_eq, prod_finRange, Rat.cast_mul,
    weight0_eq hq Φ hact ε, zhatMath, Rat.cast_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [lowMarg_eq hq P R hP _ (outer_pos Φ hΦ _ _) j (hjact j) a0, Rat.cast_inv]

end MSCAlg

end

open MultiSpinCounting.Positive OnlineCRS.Combine in
theorem solution (q : ℕ) (hq : 3 ≤ q) (cR cP : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (Φ : Instance n q ℚ) (hact : Φ.active = Finset.univ) (hΦ : IsPositive Φ) (ε : ℚ) (pad : ℕ)
    (hpad : ∀ r ≤ MultiSpinCounting.Positive.depthOf cR n ε, n * q ^ (2 * r) * sawMax Φ r ≤ pad) :
    (MSCAlg.coreZ q cR cP (MSCAlg.rawOf Φ ε) pad : ℝ) = zhatMath cR cP ⟨0, by omega⟩ Φ ε :=
  MSCAlg.coreZ_correct q hq cR cP hn Φ hact hΦ ε pad hpad
