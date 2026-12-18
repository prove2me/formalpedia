-- Prove2me | solution 1 for ChoresWMMS.claim_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:04:31.363487+00:00
-- url     : https://prove2.me/submissions/2b8c8d8b-8d4e-483c-88cd-bb19999bada6

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS.Grp

open Finset

/-- The rank of `orderEmbOfFin s i` in `s` is `i`. -/
theorem rank_orderEmb (s : Finset ℝ) (i : Fin s.card) :
    (s.filter (· < s.orderEmbOfFin rfl i)).card = i := by
  set f := s.orderEmbOfFin rfl
  have : s.filter (· < f i) = (univ.filter (fun j : Fin s.card => j < i)).image f := by
    ext u
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hu, hlt⟩
      have : u ∈ Set.range f := by rw [range_orderEmbOfFin]; exact hu
      obtain ⟨j, rfl⟩ := this
      exact ⟨j, f.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨orderEmbOfFin_mem s rfl j, f.lt_iff_lt.mpr hj⟩
  rw [this, Finset.card_image_of_injective _ f.injective]
  have : (univ.filter (fun j : Fin s.card => j < i)) = Finset.Iio i := by ext j; simp
  rw [this, Fin.card_Iio]

theorem card_lt_add_card_gt (s : Finset ℝ) (x : ℝ) (hx : x ∈ s) :
    (s.filter (· < x)).card + (s.filter (x < ·)).card + 1 = s.card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := s) (p := (· < x))
  have h2 : s.filter (fun u => ¬ u < x) = insert x (s.filter (x < ·)) := by
    ext u
    simp only [mem_filter, mem_insert, not_lt]
    constructor
    · rintro ⟨hu, hle⟩
      rcases eq_or_lt_of_le hle with h | h
      · left; exact h.symm
      · right; exact ⟨hu, h⟩
    · rintro (rfl | ⟨hu, h⟩)
      · exact ⟨hx, le_rfl⟩
      · exact ⟨hu, h.le⟩
  rw [h2, Finset.card_insert_of_notMem (by simp)] at h1
  omega

variable {n m : ℕ} [NeZero n]

theorem groupOf_le (I : Instance (Fin n) (Fin m)) (a : Fin n) :
    1 ≤ groupOf I a ∧ groupOf I a ≤ numGroups I := by
  unfold groupOf numGroups
  have hx : I.w a ∈ weightValues I := by unfold weightValues; simp
  have := card_lt_add_card_gt (weightValues I) (I.w a) hx
  constructor <;> omega

/-- The weight of an agent's group is her weight. -/
theorem groupWeight_groupOf (I : Instance (Fin n) (Fin m)) (a : Fin n) :
    groupWeight I (groupOf I a) = I.w a := by
  obtain ⟨h1, h2⟩ := groupOf_le I a
  unfold groupWeight
  rw [dif_pos ⟨h1, h2⟩]
  set s := weightValues I
  have hx : I.w a ∈ s := by simp [s, weightValues]
  obtain ⟨i, hi⟩ : ∃ i, s.orderEmbOfFin rfl i = I.w a := by
    have : I.w a ∈ Set.range (s.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hx
    exact this
  have hr := rank_orderEmb s i
  rw [hi] at hr
  have hc := card_lt_add_card_gt s (I.w a) hx
  rw [← hi]
  congr 1
  ext
  simp only [groupOf, numGroups] at *
  show s.card - (1 + (s.filter (fun u => I.w a < u)).card) = i.val
  omega

/-- Agents in a lower-indexed group have a strictly larger weight. -/
theorem w_lt_of_groupOf_lt (I : Instance (Fin n) (Fin m)) (a b : Fin n)
    (h : groupOf I a < groupOf I b) : I.w b < I.w a := by
  by_contra hle
  push Not at hle
  have : groupOf I b ≤ groupOf I a := by
    unfold groupOf
    have : (weightValues I).filter (fun u => I.w b < u) ⊆ (weightValues I).filter (fun u => I.w a < u) := by
      intro u hu; simp only [mem_filter] at hu ⊢; exact ⟨hu.1, lt_of_le_of_lt hle hu.2⟩
    have := Finset.card_le_card this
    omega
  omega

end ChoresWMMS.Grp

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS.C1

open Finset

variable {n m : ℕ} [NeZero n]

/-- Every group index `1 ≤ r ≤ k` is the group of some agent. -/
theorem exists_groupOf (I : Instance (Fin n) (Fin m)) (r : ℕ) (hr1 : 1 ≤ r)
    (hrk : r ≤ numGroups I) : ∃ b, groupOf I b = r := by
  set s := weightValues I
  have hk : numGroups I = s.card := rfl
  set idx : Fin s.card := ⟨numGroups I - r, by omega⟩
  set x := s.orderEmbOfFin rfl idx
  have hx : x ∈ s := orderEmbOfFin_mem s rfl _
  obtain ⟨b, -, hb⟩ : ∃ b ∈ (univ : Finset (Fin n)), I.w b = x := by
    simpa [s, weightValues] using hx
  refine ⟨b, ?_⟩
  have hr := Grp.rank_orderEmb s idx
  have hc := Grp.card_lt_add_card_gt s x hx
  unfold groupOf
  rw [hb]
  show 1 + (s.filter (fun u => x < u)).card = r
  have hr' : (s.filter (· < x)).card = numGroups I - r := hr
  have hc' : (s.filter (· < x)).card + (s.filter (x < ·)).card + 1 = numGroups I := hc
  omega

theorem groupOf_lt_iff (I : Instance (Fin n) (Fin m)) (a b : Fin n) :
    groupOf I a < groupOf I b ↔ I.w b < I.w a := by
  constructor
  · exact Grp.w_lt_of_groupOf_lt I a b
  · intro h
    unfold groupOf
    have hsub : (weightValues I).filter (fun u => I.w a < u) ⊂
        (weightValues I).filter (fun u => I.w b < u) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨I.w a, ?_, ?_⟩
        · simp [weightValues, h]
        · simp
      · intro u hu; simp only [mem_filter] at hu ⊢; exact ⟨hu.1, lt_trans h hu.2⟩
    have := Finset.card_lt_card hsub
    omega

theorem sum_groupTotal (I : Instance (Fin n) (Fin m)) (r : ℕ) (b0 : Fin n)
    (hb0 : groupOf I b0 = r) :
    ∑ j ∈ Ico 1 r, groupTotal I j = ∑ b ∈ univ.filter (fun b => I.w b0 < I.w b), I.w b := by
  have hfil : univ.filter (fun b => I.w b0 < I.w b) =
      univ.filter (fun b => groupOf I b ∈ Ico 1 r) := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_Ico]
    rw [← groupOf_lt_iff, hb0]
    have := (Grp.groupOf_le I b).1
    constructor
    · intro h; exact ⟨this, h⟩
    · intro h; exact h.2
  rw [hfil]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun b => groupOf I b ∈ Ico 1 r))
    (t := Ico 1 r) (g := groupOf I) (fun b hb => by simp only [mem_filter] at hb; exact hb.2)]
  apply Finset.sum_congr rfl
  intro j hj
  unfold groupTotal groupSize
  rw [Finset.filter_filter]
  have : (univ.filter fun b => groupOf I b ∈ Ico 1 r ∧ groupOf I b = j) =
      univ.filter fun b => groupOf I b = j := by
    ext b; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hj, h⟩
  rw [this]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [mem_filter] at hb
  rw [Nat.cast_one, one_mul, ← hb.2, Grp.groupWeight_groupOf]

theorem claim_1_main (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (a : Fin n) (e : Fin m) (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ numGroups I)
    (he : threshold I r < (e.val + 1 : ℕ)) :
    I.v a e ≤ groupWeight I r := by
  obtain ⟨⟨hw, hv⟩, -, -, -, -, -, hido, hwm⟩ := hI
  obtain ⟨b0, hb0⟩ := exists_groupOf I r hr1 hrk
  have hu : groupWeight I r = I.w b0 := by rw [← hb0, Grp.groupWeight_groupOf]
  rw [hu]
  set u := I.w b0 with hu_def
  have hupos : 0 < u := hw b0
  by_contra hgt
  push Not at hgt
  -- a WMMS-defining partition with bundles within the weights
  obtain ⟨P, _, hP⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := Fin m → Fin n))
    (fun A => unfairness I a A)
  have hun : unfairness I a P = 1 := by
    have h1 := hwm a
    unfold WMMS at h1
    rw [hP] at h1
    have := hw a
    field_simp at h1
    linarith
  have hPj : ∀ j, I.cost a (bundle P j) ≤ I.w j := by
    intro j
    have h := Finset.le_sup' (fun j => I.cost a (bundle P j) / I.w j) (mem_univ j)
    have h' : I.cost a (bundle P j) / I.w j ≤ unfairness I a P := h
    rw [hun, div_le_one (hw j)] at h'
    exact h'
  set T := univ.filter (fun e' : Fin m => e'.val ≤ e.val) with hT
  have hcardT : T.card = e.val + 1 := by
    have : T = Finset.Iic e := by
      ext e'; simp only [hT, mem_filter, mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
    rw [this, Fin.card_Iic]
  have hbig : ∀ e' ∈ T, u < I.v a e' := by
    intro e' he'
    simp only [hT, mem_filter, mem_univ, true_and] at he'
    exact lt_of_lt_of_le hgt (hido a (show e' ≤ e from Fin.le_def.mpr he'))
  have hinP : ∀ e' ∈ T, u < I.w (P e') := by
    intro e' he'
    have h1 : I.v a e' ≤ I.cost a (bundle P (P e')) :=
      Finset.single_le_sum (fun x _ => hv a x) (by simp [bundle])
    linarith [hbig e' he', hPj (P e')]
  -- upper bound
  have hup : ∑ e' ∈ T, I.v a e' ≤ ∑ j ∈ univ.filter (fun j => u < I.w j), I.w j := by
    calc ∑ e' ∈ T, I.v a e'
        ≤ ∑ e' ∈ univ.filter (fun e' => u < I.w (P e')), I.v a e' := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro e' he'; simp only [mem_filter, mem_univ, true_and]; exact hinP e' he'
          · intro x _ _; exact hv a x
      _ = ∑ j ∈ univ.filter (fun j => u < I.w j), I.cost a (bundle P j) := by
          unfold Instance.cost bundle
          rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun e' => u < I.w (P e')))
            (t := univ.filter (fun j => u < I.w j)) (g := P)
            (fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx)]
          apply Finset.sum_congr rfl
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          apply Finset.sum_congr
          · ext x; simp only [mem_filter, mem_univ, true_and]
            constructor
            · exact fun h => h.2
            · intro h; exact ⟨h ▸ hj, h⟩
          · intro _ _; rfl
      _ ≤ ∑ j ∈ univ.filter (fun j => u < I.w j), I.w j :=
          Finset.sum_le_sum (fun j _ => hPj j)
  have hsumW := sum_groupTotal I r b0 hb0
  have hthr : threshold I r * u = ∑ j ∈ univ.filter (fun j => u < I.w j), I.w j := by
    unfold threshold
    rw [hu, hsumW, div_mul_cancel₀ _ hupos.ne']
  -- lower bound
  have hlow : (e.val + 1 : ℝ) * u < ∑ e' ∈ T, I.v a e' := by
    have hT0 : T.Nonempty := ⟨e, by simp [hT]⟩
    have := Finset.sum_lt_sum_of_nonempty hT0 (fun e' he' => hbig e' he')
    rw [Finset.sum_const, hcardT, nsmul_eq_mul] at this
    push_cast at this
    exact this
  have : (e.val + 1 : ℝ) * u ≤ threshold I r * u := by
    rw [hthr]; linarith
  have h2 : threshold I r < (e.val + 1 : ℝ) := by exact_mod_cast he
  nlinarith

end ChoresWMMS.C1

open ChoresWMMS

theorem solution {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (a : Fin n) (e : Fin m) (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ numGroups I)
    (he : threshold I r < (e.val + 1 : ℕ)) :
    I.v a e ≤ groupWeight I r :=
  C1.claim_1_main I hI a e r hr1 hrk he
