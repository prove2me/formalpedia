-- Prove2me | solution 1 for HarmonicRanking.Main.Supplement.lemma_B_4
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T05:31:00.421966+00:00
-- url     : https://prove2.me/submissions/435a635d-e3a4-4c16-b890-4767d5e89ffc

import Definitions.hex_33.hex_58.Def_HarmonicRanking_Main_Supplement_PriceLP

set_option autoImplicit false

namespace Sol_HR_lemma_B_4

open HarmonicRanking.Main.Supplement

/-- `p`-independent points `x(h,r,p) = a h r` with `a ≥ 0` and `a 0 r ≥ 1/m` lie in `C_m`. -/
lemma cumY_const {m : ℕ} (a : Fin m → Fin m → ℝ) (ℓ r p : Fin m) :
    cumY (fun h r _ => a h r) ℓ r p = ∑ h : Fin m, if h ≤ ℓ then a h r else 0 := rfl

lemma inC_of_const {m : ℕ} (hm : 1 ≤ m) (a : Fin m → Fin m → ℝ) (ha : ∀ h r, 0 ≤ a h r)
    (h0 : ∀ r, 1 / (m : ℝ) ≤ a ⟨0, by omega⟩ r) :
    InC (fun h r (_ : Fin m) => a h r) := by
  have mono : ∀ (r : Fin m) (ℓ ℓ' : Fin m), ℓ ≤ ℓ' →
      (∑ h : Fin m, if h ≤ ℓ then a h r else 0) ≤ ∑ h : Fin m, if h ≤ ℓ' then a h r else 0 := by
    intro r ℓ ℓ' hle
    apply Finset.sum_le_sum
    intro h _
    by_cases h1 : h ≤ ℓ
    · simp [h1, le_trans h1 hle]
    · by_cases h2 : h ≤ ℓ' <;> simp [h1, h2, ha]
  have nonneg : ∀ (r ℓ : Fin m), 0 ≤ ∑ h : Fin m, if h ≤ ℓ then a h r else 0 := by
    intro r ℓ
    apply Finset.sum_nonneg
    intro h _
    split_ifs <;> simp [ha]
  have lower : ∀ (r ℓ : Fin m), 1 / (m : ℝ) ≤ ∑ h : Fin m, if h ≤ ℓ then a h r else 0 := by
    intro r ℓ
    have hle : ((⟨0, by omega⟩ : Fin m)) ≤ ℓ := by
      simp [Fin.le_iff_val_le_val]
    have := Finset.single_le_sum (f := fun h : Fin m => if h ≤ ℓ then a h r else 0)
      (fun h _ => by split_ifs <;> simp [ha]) (Finset.mem_univ ⟨0, by omega⟩)
    simp only [hle, if_true] at this
    exact (h0 r).trans this
  refine ⟨fun _ _ _ => ha _ _, ?_, ?_, ?_, ?_⟩
  · intro ℓ r p
    rw [cumY_const, cumY_const]
    linarith [lower r ℓ, nonneg ℓ r]
  · intro ℓ r p hℓ _
    rw [cumY_const, cumY_const]
    exact mono r _ _ (by simp [Fin.le_iff_val_le_val])
  · intro ℓ r p hℓ _
    rfl
  · intro ℓ r p hℓ _
    rw [cumY_const, cumY_const]
    exact mono r _ _ (by simp [Fin.le_iff_val_le_val])

lemma priced_const {m : ℕ} (hm : 1 ≤ m) (F a : Fin m → Fin m → ℝ) :
    pricedObjective F (fun h r (_ : Fin m) => a h r) = 2 * ∑ ℓ, ∑ r, F ℓ r * a ℓ r := by
  unfold pricedObjective
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro ℓ _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro r _
  field_simp

/-- The base feasible point. -/
noncomputable def base (m : ℕ) : Fin m → Fin m → ℝ := fun h _ => if h.val = 0 then 1 / (m : ℝ) else 0

lemma Rm_ne_top {m : ℕ} (hm : 1 ≤ m) (F : Fin m → Fin m → ℝ) : Rm F ≠ ⊤ := by
  have hfeas := inC_of_const hm (base m) (fun h r => by unfold base; split_ifs <;> positivity)
    (fun r => by simp [base])
  have : Rm F ≤ ((pricedObjective F (fun h r (_ : Fin m) => base m h r) : ℝ) : EReal) :=
    iInf₂_le _ hfeas
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) this

lemma Rm_nonneg {m : ℕ} (F : Fin m → Fin m → ℝ) (hF : ∀ ℓ r, 0 ≤ F ℓ r) : 0 ≤ Rm F := by
  unfold Rm
  refine le_iInf₂ fun x hx => ?_
  have : 0 ≤ pricedObjective F x := by
    unfold pricedObjective
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun r _ =>
      Finset.sum_nonneg fun p _ => mul_nonneg (hF ℓ r) (hx.1 ℓ r p)
  exact_mod_cast this

lemma Rm_eq_bot {m : ℕ} (hm : 1 ≤ m) (F : Fin m → Fin m → ℝ) (ℓ0 r0 : Fin m)
    (hneg : F ℓ0 r0 < 0) : Rm F = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]
  intro y
  set C : ℝ := 2 * ∑ ℓ, ∑ r, F ℓ r * base m ℓ r
  set t : ℝ := (|C| + |y| + 1) / (-(2 * F ℓ0 r0)) with ht
  have htpos : 0 < t := div_pos (by positivity) (by linarith)
  let a : Fin m → Fin m → ℝ := fun h r => base m h r + if h = ℓ0 ∧ r = r0 then t else 0
  have hfeas : InC (fun h r (_ : Fin m) => a h r) := by
    apply inC_of_const hm a
    · intro h r
      have : 0 ≤ base m h r := by unfold base; split_ifs <;> positivity
      dsimp [a]; split_ifs <;> linarith
    · intro r
      have : base m ⟨0, by omega⟩ r = 1 / (m : ℝ) := by simp [base]
      dsimp [a]; split_ifs <;> linarith
  have hval : pricedObjective F (fun h r (_ : Fin m) => a h r) = C + 2 * t * F ℓ0 r0 := by
    rw [priced_const hm]
    simp only [a, mul_add, Finset.sum_add_distrib, C]
    have : ∑ ℓ, ∑ r, F ℓ r * (if ℓ = ℓ0 ∧ r = r0 then t else 0) = F ℓ0 r0 * t := by
      rw [Finset.sum_eq_single ℓ0]
      · rw [Finset.sum_eq_single r0]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [this]; ring
  have hlt : C + 2 * t * F ℓ0 r0 < y := by
    have : 2 * t * F ℓ0 r0 = -(|C| + |y| + 1) := by
      have hf : F ℓ0 r0 ≠ 0 := hneg.ne
      rw [ht]; field_simp
    rw [this]
    linarith [le_abs_self C, neg_abs_le y]
  calc Rm F ≤ ((pricedObjective F (fun h r (_ : Fin m) => a h r) : ℝ) : EReal) :=
        iInf₂_le _ hfeas
    _ < (y : EReal) := by rw [hval]; exact_mod_cast hlt

/-! ### Capping -/

/-- Partial sums `P k = Σ_{h < k} x(h,r,p)`. -/
noncomputable def P {m : ℕ} (x : Fin m → Fin m → Fin m → ℝ) (r p : Fin m) (k : ℕ) : ℝ :=
  ∑ h : Fin m, if h.val < k then x h r p else 0

lemma cumY_eq_P {m : ℕ} (x : Fin m → Fin m → Fin m → ℝ) (ℓ r p : Fin m) :
    cumY x ℓ r p = P x r p (ℓ.val + 1) := by
  unfold cumY P
  apply Finset.sum_congr rfl
  intro h _
  have : h ≤ ℓ ↔ h.val < ℓ.val + 1 := by rw [Fin.le_iff_val_le_val]; omega
  simp only [this]

lemma P_zero {m : ℕ} (x : Fin m → Fin m → Fin m → ℝ) (r p : Fin m) : P x r p 0 = 0 := by
  simp [P]

lemma P_succ {m : ℕ} (x : Fin m → Fin m → Fin m → ℝ) (r p h : Fin m) :
    P x r p (h.val + 1) = P x r p h.val + x h r p := by
  unfold P
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h), ← Finset.add_sum_erase _ _ (Finset.mem_univ h)]
  simp only [lt_add_one, if_true, lt_irrefl, if_false]
  have : ∑ a ∈ Finset.univ.erase h, (if a.val < h.val + 1 then x a r p else 0) =
      ∑ a ∈ Finset.univ.erase h, (if a.val < h.val then x a r p else 0) := by
    apply Finset.sum_congr rfl
    intro a ha
    have hne : a.val ≠ h.val := fun e => (Finset.ne_of_mem_erase ha) (Fin.ext e)
    have : a.val < h.val + 1 ↔ a.val < h.val := by omega
    simp only [this]
  rw [this]; ring

lemma P_nonneg {m : ℕ} (x : Fin m → Fin m → Fin m → ℝ) (hx : ∀ ℓ r p, 0 ≤ x ℓ r p)
    (r p : Fin m) (k : ℕ) : 0 ≤ P x r p k :=
  Finset.sum_nonneg fun h _ => by split_ifs <;> simp [hx]

lemma sum_le_eq_range {m : ℕ} (f : ℕ → ℝ) (ℓ : Fin m) :
    (∑ h : Fin m, if h ≤ ℓ then f h.val else 0) = ∑ k ∈ Finset.range (ℓ.val + 1), f k := by
  have e1 : (∑ h : Fin m, if h ≤ ℓ then f h.val else 0) =
      ∑ h : Fin m, (fun k => if k < ℓ.val + 1 then f k else 0) h.val := by
    apply Finset.sum_congr rfl
    intro h _
    have : h ≤ ℓ ↔ h.val < ℓ.val + 1 := by rw [Fin.le_iff_val_le_val]; omega
    simp only [this]
  rw [e1, Fin.sum_univ_eq_sum_range (fun k => if k < ℓ.val + 1 then f k else 0) m,
    ← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  have := ℓ.isLt
  omega

/-- The capped point. -/
noncomputable def capX {m : ℕ} (x : Fin m → Fin m → Fin m → ℝ) : Fin m → Fin m → Fin m → ℝ :=
  fun h r p => min (P x r p (h.val + 1)) (1 / (m : ℝ)) - min (P x r p h.val) (1 / (m : ℝ))

lemma cumY_capX {m : ℕ} (x : Fin m → Fin m → Fin m → ℝ) (ℓ r p : Fin m) :
    cumY (capX x) ℓ r p = min (cumY x ℓ r p) (1 / (m : ℝ)) := by
  unfold cumY capX
  rw [sum_le_eq_range (fun k => min (P x r p (k + 1)) (1 / (m : ℝ)) - min (P x r p k) (1 / (m : ℝ))),
    Finset.sum_range_sub (fun k => min (P x r p k) (1 / (m : ℝ)))]
  have := cumY_eq_P x ℓ r p
  unfold cumY at this
  rw [this, P_zero]
  have : min (0 : ℝ) (1 / (m : ℝ)) = 0 := min_eq_left (by positivity)
  rw [this, sub_zero]

lemma inCcap_capX {m : ℕ} (x : Fin m → Fin m → Fin m → ℝ) (hx : InC x) : InCcap (capX x) := by
  obtain ⟨h0, h50, h51, h52, h53⟩ := hx
  have hc : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  have cumNN : ∀ ℓ r p, 0 ≤ cumY x ℓ r p := fun ℓ r p => by
    rw [cumY_eq_P]; exact P_nonneg x h0 r p _
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h r p
    unfold capX
    have : P x r p h.val ≤ P x r p (h.val + 1) := by
      rw [P_succ]; linarith [h0 h r p]
    linarith [min_le_min_right (1 / (m : ℝ)) this]
  · intro ℓ r p
    rw [cumY_capX, cumY_capX]
    have := h50 ℓ r p
    have a1 := cumNN ℓ r ℓ
    have a2 := cumNN r ℓ p
    rcases le_total (cumY x ℓ r ℓ) (1 / (m : ℝ)) with h1 | h1 <;>
    rcases le_total (cumY x r ℓ p) (1 / (m : ℝ)) with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, h1, h2] <;> linarith
  · intro ℓ r p hℓ hp
    rw [cumY_capX, cumY_capX]
    exact min_le_min_right _ (h51 ℓ r p hℓ hp)
  · intro ℓ r p hℓ hlt
    rw [cumY_capX, cumY_capX, h52 ℓ r p hℓ hlt]
  · intro ℓ r p hℓ hle
    rw [cumY_capX, cumY_capX]
    exact min_le_min_right _ (h53 ℓ r p hℓ hle)
  · intro ℓ r p
    rw [cumY_capX]
    exact ⟨le_min (cumNN ℓ r p) hc, min_le_right _ _⟩

lemma capX_le {m : ℕ} (x : Fin m → Fin m → Fin m → ℝ) (hx : ∀ ℓ r p, 0 ≤ x ℓ r p)
    (h r p : Fin m) : capX x h r p ≤ x h r p := by
  unfold capX
  rw [P_succ]
  have := hx h r p
  set a := P x r p h.val
  set c := 1 / (m : ℝ)
  rcases le_total (a + x h r p) c with h1 | h1 <;>
  rcases le_total a c with h2 | h2 <;>
  simp only [min_eq_left, min_eq_right, h1, h2] <;> linarith

lemma Rm_capped_eq {m : ℕ} (F : Fin m → Fin m → ℝ) (hF : ∀ ℓ r, 0 ≤ F ℓ r) :
    RmCapped F = Rm F := by
  apply le_antisymm
  · unfold Rm RmCapped
    refine le_iInf₂ fun x hx => ?_
    refine (iInf₂_le (capX x) (inCcap_capX x hx)).trans ?_
    have : pricedObjective F (capX x) ≤ pricedObjective F x := by
      unfold pricedObjective
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun r _ =>
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (capX_le x hx.1 ℓ r p) (hF ℓ r)
    exact_mod_cast this
  · unfold Rm RmCapped
    exact le_iInf₂ fun x hx => iInf₂_le x hx.1

end Sol_HR_lemma_B_4

open HarmonicRanking.Main.Supplement in
theorem solution (m : ℕ) (hm : 1 ≤ m) :
    (∀ F : Fin m → Fin m → ℝ, ⊥ < Rm F ↔ ∀ ℓ r, 0 ≤ F ℓ r) ∧
    (∀ F : Fin m → Fin m → ℝ, InD F →
      (Rm F ≠ ⊥ ∧ Rm F ≠ ⊤ ↔ ∀ ℓ r, 0 ≤ F ℓ r ∧ F ℓ r ≤ 1)) ∧
    (∀ F : Fin m → Fin m → ℝ, (∀ ℓ r, 0 ≤ F ℓ r) → RmCapped F = Rm F) := by
  have part1 : ∀ F : Fin m → Fin m → ℝ, ⊥ < Rm F ↔ ∀ ℓ r, 0 ≤ F ℓ r := by
    intro F
    constructor
    · intro h ℓ r
      by_contra hneg
      push Not at hneg
      rw [Sol_HR_lemma_B_4.Rm_eq_bot hm F ℓ r hneg] at h
      exact lt_irrefl _ h
    · intro hF
      exact lt_of_lt_of_le EReal.bot_lt_zero (Sol_HR_lemma_B_4.Rm_nonneg F hF)
  refine ⟨part1, ?_, fun F hF => Sol_HR_lemma_B_4.Rm_capped_eq F hF⟩
  intro F hD
  constructor
  · rintro ⟨hb, -⟩ ℓ r
    have hF := (part1 F).1 (bot_lt_iff_ne_bot.2 hb)
    refine ⟨hF ℓ r, ?_⟩
    have := hD ℓ r
    linarith [hF r ℓ]
  · intro h
    refine ⟨bot_lt_iff_ne_bot.1 ((part1 F).2 fun ℓ r => (h ℓ r).1), Sol_HR_lemma_B_4.Rm_ne_top hm F⟩
