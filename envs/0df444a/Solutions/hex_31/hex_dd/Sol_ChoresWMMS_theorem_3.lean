-- Prove2me | solution 1 for ChoresWMMS.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:18:50.879911+00:00
-- url     : https://prove2.me/submissions/b7f65deb-7ea9-4f07-bf33-45bc5b400f55

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg
import Theorems.hex_93.hex_89.Thm_ChoresWMMS_claim_2
import Theorems.hex_7d.hex_a1.Thm_ChoresWMMS_claim_5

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

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS.C6

open Finset

variable {n m : ℕ} [NeZero n]

theorem groupWeight_lt (I : Instance (Fin n) (Fin m)) {q q' : ℕ} (h1 : 1 ≤ q) (hqq : q < q')
    (hq' : q' ≤ numGroups I) : groupWeight I q' < groupWeight I q := by
  obtain ⟨b, hb⟩ := C1.exists_groupOf I q h1 (by omega)
  obtain ⟨b', hb'⟩ := C1.exists_groupOf I q' (by omega) hq'
  rw [← hb, ← hb', Grp.groupWeight_groupOf, Grp.groupWeight_groupOf]
  exact Grp.w_lt_of_groupOf_lt I b b' (by omega)

theorem groupWeight_anti (I : Instance (Fin n) (Fin m)) {q q' : ℕ} (h1 : 1 ≤ q) (hqq : q ≤ q')
    (hq' : q' ≤ numGroups I) : groupWeight I q' ≤ groupWeight I q := by
  rcases hqq.lt_or_eq with h | h
  · exact (groupWeight_lt I h1 h hq').le
  · rw [h]

theorem groupWeight_pos (I : Instance (Fin n) (Fin m)) (hv : I.Valid) {q : ℕ} (h1 : 1 ≤ q)
    (hq : q ≤ numGroups I) : 0 < groupWeight I q := by
  obtain ⟨b, hb⟩ := C1.exists_groupOf I q h1 hq
  rw [← hb, Grp.groupWeight_groupOf]
  exact hv.1 b

/-- `W_1 + ⋯ + W_{q−1}` is the total weight of the agents of groups `< q`. -/
theorem sum_groupTotal_lt (I : Instance (Fin n) (Fin m)) (q : ℕ) :
    ∑ j ∈ Ico 1 q, groupTotal I j = ∑ b ∈ univ.filter (fun b => groupOf I b < q), I.w b := by
  have hfil : univ.filter (fun b => groupOf I b < q) =
      univ.filter (fun b => groupOf I b ∈ Ico 1 q) := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_Ico]
    have := (Grp.groupOf_le I b).1
    constructor
    · intro h; exact ⟨this, h⟩
    · intro h; exact h.2
  rw [hfil]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun b => groupOf I b ∈ Ico 1 q))
    (t := Ico 1 q) (g := groupOf I) (fun b hb => by simp only [mem_filter] at hb; exact hb.2)]
  apply Finset.sum_congr rfl
  intro j hj
  unfold groupTotal groupSize
  rw [Finset.filter_filter]
  have : (univ.filter fun b => groupOf I b ∈ Ico 1 q ∧ groupOf I b = j) =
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

/-- On a canonical instance `L_r` is a natural number. -/
theorem threshold_nat (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I) (r : ℕ) (hr1 : 1 ≤ r)
    (hrk : r ≤ numGroups I) : ∃ N : ℕ, threshold I r = N := by
  obtain ⟨⟨hw, hv⟩, -, -, hwd, -, -, -, -⟩ := hI
  obtain ⟨b0, hb0⟩ := C1.exists_groupOf I r hr1 hrk
  have hu : groupWeight I r = I.w b0 := by rw [← hb0, Grp.groupWeight_groupOf]
  unfold threshold
  rw [C1.sum_groupTotal I r b0 hb0, hu, Finset.sum_div]
  obtain ⟨p0, hp0⟩ := hwd b0
  have hw0 : 0 < I.w 0 := hw 0
  have key : ∀ b ∈ univ.filter (fun b => I.w b0 < I.w b), ∃ k : ℕ, I.w b / I.w b0 = k := by
    intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    obtain ⟨pb, hpb⟩ := hwd b
    rw [hpb, hp0] at hb ⊢
    have hlt : pb < p0 := by
      by_contra hc
      push Not at hc
      have h2 : (2:ℝ) ^ p0 ≤ 2 ^ pb := pow_le_pow_right₀ (by norm_num) hc
      have h3 : I.w 0 / 2 ^ pb ≤ I.w 0 / 2 ^ p0 :=
        div_le_div_of_nonneg_left hw0.le (by positivity) h2
      linarith
    refine ⟨2 ^ (p0 - pb), ?_⟩
    have h4 : (2:ℝ) ^ p0 = 2 ^ pb * 2 ^ (p0 - pb) := by
      rw [← pow_add]; congr 1; omega
    rw [h4]
    push_cast
    field_simp
  choose! f hf using key
  refine ⟨∑ b ∈ univ.filter (fun b => I.w b0 < I.w b), f b, ?_⟩
  push_cast
  exact Finset.sum_congr rfl hf

theorem proxy_ge (I : Instance (Fin n) (Fin m)) (r q h : ℕ) (hr1 : 1 ≤ r) (hrq : r ≤ q)
    (hqk : q ≤ numGroups I)
    (hh : (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ)) :
    groupWeight I q ≤ proxyCost I r h := by
  unfold proxyCost
  simp only
  have hmem : q ∈ (Icc r (numGroups I)).filter (fun q =>
      (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ)) := by
    simp only [mem_filter, mem_Icc]; exact ⟨⟨hrq, hqk⟩, hh⟩
  split_ifs with hS
  · have hmin := Finset.min'_le _ q hmem
    have hm := Finset.min'_mem _ hS
    simp only [mem_filter, mem_Icc] at hm
    exact groupWeight_anti I (by omega) hmin hqk
  · exact absurd ⟨q, hmem⟩ hS

theorem proxy_le (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (r h : ℕ) (hr1 : 1 ≤ r)
    (hrk : r ≤ numGroups I) :
    0 ≤ proxyCost I r h ∧ proxyCost I r h ≤ groupWeight I r := by
  unfold proxyCost
  simp only
  split_ifs with hS
  · have hm := Finset.min'_mem _ hS
    simp only [mem_filter, mem_Icc] at hm
    exact ⟨(groupWeight_pos I hv (by omega) hm.1.2).le, groupWeight_anti I hr1 hm.1.1 hm.1.2⟩
  · exact ⟨le_refl 0, (groupWeight_pos I hv hr1 hrk).le⟩

/-- If `v*_r(e_h) < w_r`, then `h` lies beyond the block of some group `q ≥ r`, and the agents
whose weight exceeds `v*_r(e_h)` are exactly those of groups `≤ q`. -/
theorem proxy_struct (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (r h : ℕ) (hr1 : 1 ≤ r)
    (hrk : r ≤ numGroups I) (hlt : proxyCost I r h < groupWeight I r) :
    ∃ q, r ≤ q ∧ q ≤ numGroups I ∧
      threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ) < h ∧
      ∀ b, proxyCost I r h < I.w b ↔ groupOf I b < q + 1 := by
  unfold proxyCost at hlt ⊢
  simp only at hlt ⊢
  split_ifs at hlt ⊢ with hS
  · set q' := ((Icc r (numGroups I)).filter (fun q =>
      (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ))).min' hS with hq'
    have hm := Finset.min'_mem _ hS
    rw [← hq'] at hm
    simp only [mem_filter, mem_Icc] at hm
    have hne : q' ≠ r := by
      intro heq; rw [heq] at hlt; exact lt_irrefl _ hlt
    refine ⟨q' - 1, by omega, by omega, ?_, ?_⟩
    · by_contra hc
      push Not at hc
      have hmem : q' - 1 ∈ (Icc r (numGroups I)).filter (fun q =>
          (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ)) := by
        simp only [mem_filter, mem_Icc]; exact ⟨⟨by omega, by omega⟩, hc⟩
      have := Finset.min'_le _ _ hmem
      rw [← hq'] at this
      omega
    · intro b
      obtain ⟨b', hb'⟩ := C1.exists_groupOf I q' (by omega) hm.1.2
      rw [← hb', Grp.groupWeight_groupOf]
      have := C1.groupOf_lt_iff I b b'
      rw [hb'] at this
      rw [← this]
      omega
  · refine ⟨numGroups I, hrk, le_rfl, ?_, ?_⟩
    · by_contra hc
      push Not at hc
      exact hS ⟨numGroups I, by simp only [mem_filter, mem_Icc]; exact ⟨⟨hrk, le_rfl⟩, hc⟩⟩
    · intro b
      have := (Grp.groupOf_le I b).2
      have := hv.1 b
      constructor
      · intro _; omega
      · intro _; assumption

theorem proxy_block (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (r L : ℕ) (hr1 : 1 ≤ r)
    (hrk : r ≤ numGroups I) (hL : threshold I r = L) :
    ∀ q, r ≤ q → q ≤ numGroups I →
      (L : ℝ) * groupWeight I r + ∑ s ∈ Icc r q, groupTotal I s ≤
        ∑ h ∈ Ioc 0 (L + ∑ s ∈ Icc r q, groupSize I s), proxyCost I r h := by
  intro q hrq
  induction q, hrq using Nat.le_induction with
  | base =>
    intro hk
    rw [Finset.Icc_self, sum_singleton, sum_singleton]
    have hall : ∀ h ∈ Ioc 0 (L + groupSize I r), groupWeight I r ≤ proxyCost I r h := by
      intro h hh
      simp only [mem_Ioc] at hh
      apply proxy_ge I r r h hr1 le_rfl hk
      rw [hL, Icc_self, sum_singleton]
      exact_mod_cast hh.2
    have := Finset.card_nsmul_le_sum _ _ _ hall
    rw [Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero] at this
    unfold groupTotal
    push_cast at this ⊢
    have e : (Ioc 0 (L + groupSize I r)).sum (proxyCost I r) =
        ∑ h ∈ Ioc 0 (L + groupSize I r), proxyCost I r h := rfl
    linarith
  | succ q hrq ih =>
    intro hk
    have ih' := ih (by omega)
    set S := ∑ s ∈ Icc r q, groupSize I s with hSdef
    have hS1 : ∑ s ∈ Icc r (q + 1), groupSize I s = S + groupSize I (q + 1) :=
      Finset.sum_Icc_succ_top (by omega) _
    have hS2 : ∑ s ∈ Icc r (q + 1), groupTotal I s =
        ∑ s ∈ Icc r q, groupTotal I s + groupTotal I (q + 1) :=
      Finset.sum_Icc_succ_top (by omega) _
    have hidx : L + (S + groupSize I (q + 1)) = (L + S) + groupSize I (q + 1) := by ring
    rw [hS1, hS2, hidx]
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le (L + S)) (Nat.le_add_right _ _)]
    have hall : ∀ h ∈ Ioc (L + S) (L + S + groupSize I (q + 1)),
        groupWeight I (q + 1) ≤ proxyCost I r h := by
      intro h hh
      simp only [mem_Ioc] at hh
      apply proxy_ge I r (q + 1) h hr1 (by omega) hk
      rw [hL, Finset.sum_Icc_succ_top (by omega)]
      have : (h : ℝ) ≤ ((L + S + groupSize I (q + 1) : ℕ) : ℝ) := by exact_mod_cast hh.2
      push_cast at this
      rw [hSdef] at this
      push_cast at this
      linarith
    have := Finset.card_nsmul_le_sum _ _ _ hall
    rw [Nat.card_Ioc, nsmul_eq_mul] at this
    have hc : ((L + S + groupSize I (q + 1) - (L + S) : ℕ) : ℝ) = groupSize I (q + 1) := by
      congr 1; omega
    rw [hc] at this
    unfold groupTotal
    unfold groupTotal at ih'
    linarith

theorem V_succ (I : Instance (Fin n) (Fin m)) (a : Fin n) (j : ℕ) (hj : j < m) :
    I.cost a (itemInterval 1 (j + 1)) = I.cost a (itemInterval 1 j) + I.v a ⟨j, hj⟩ := by
  have h : (itemInterval 1 (j + 1) : Finset (Fin m)) = insert ⟨j, hj⟩ (itemInterval 1 j) := by
    ext e
    simp only [itemInterval, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  have hn : (⟨j, hj⟩ : Fin m) ∉ (itemInterval 1 j : Finset (Fin m)) := by
    simp [itemInterval]
  unfold Instance.cost
  rw [h, sum_insert hn]
  ring

theorem V_split (I : Instance (Fin n) (Fin m)) (a : Fin n) (d j : ℕ) (hdj : d ≤ j) :
    I.cost a (itemInterval (d + 1) j) =
      I.cost a (itemInterval 1 j) - I.cost a (itemInterval 1 d) := by
  have h := Finset.sum_filter_add_sum_filter_not (itemInterval 1 j)
    (fun e : Fin m => e.val + 1 ≤ d) (I.v a)
  have h1 : (itemInterval 1 j).filter (fun e : Fin m => e.val + 1 ≤ d) =
      (itemInterval 1 d : Finset (Fin m)) := by
    ext e; simp only [itemInterval, mem_filter, mem_univ, true_and]; omega
  have h2 : (itemInterval 1 j).filter (fun e : Fin m => ¬ (e.val + 1 ≤ d)) =
      (itemInterval (d + 1) j : Finset (Fin m)) := by
    ext e; simp only [itemInterval, mem_filter, mem_univ, true_and]; omega
  unfold Instance.cost
  rw [h1, h2] at h
  linarith

theorem P_split (I : Instance (Fin n) (Fin m)) (r d j : ℕ) (hdj : d ≤ j) :
    proxySum I r (d + 1) j = proxySum I r 1 j - proxySum I r 1 d := by
  unfold proxySum
  have e1 : (Icc 1 j : Finset ℕ) = Ioc 0 j := by ext; simp only [mem_Icc, mem_Ioc]; omega
  have e2 : (Icc 1 d : Finset ℕ) = Ioc 0 d := by ext; simp only [mem_Icc, mem_Ioc]; omega
  have e3 : (Icc (d + 1) j : Finset ℕ) = Ioc d j := by ext; simp only [mem_Icc, mem_Ioc]; omega
  rw [e1, e2, e3, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le d) hdj]
  ring

theorem P_succ (I : Instance (Fin n) (Fin m)) (r j : ℕ) :
    proxySum I r 1 (j + 1) = proxySum I r 1 j + proxyCost I r (j + 1) := by
  unfold proxySum
  exact Finset.sum_Icc_succ_top (by omega) _

/-- Capacity: if `v_a(e) > u`, the items `e_1, …, e` fit only into the WMMS bins of the agents
heavier than `u`, so they cost `a` at most the total weight of those agents. -/
theorem capacity (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I) (a : Fin n) (e : Fin m)
    (u : ℝ) (hgt : u < I.v a e) :
    I.cost a (itemInterval 1 (e.val + 1)) ≤ ∑ j ∈ univ.filter (fun j => u < I.w j), I.w j := by
  obtain ⟨⟨hw, hv⟩, -, -, -, -, -, hido, hwm⟩ := hI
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
  set T := (itemInterval 1 (e.val + 1) : Finset (Fin m)) with hT
  have hbig : ∀ e' ∈ T, u < I.v a e' := by
    intro e' he'
    simp only [hT, itemInterval, mem_filter, mem_univ, true_and] at he'
    exact lt_of_lt_of_le hgt (hido a (show e' ≤ e from Fin.le_def.mpr (by omega)))
  have hinP : ∀ e' ∈ T, u < I.w (P e') := by
    intro e' he'
    have h1 : I.v a e' ≤ I.cost a (bundle P (P e')) :=
      Finset.single_le_sum (fun x _ => hv a x) (by simp [bundle])
    linarith [hbig e' he', hPj (P e')]
  unfold Instance.cost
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

theorem le_of_gt_lastAbove' (I : Instance (Fin n) (Fin m)) (a : Fin n) (u : ℝ) (e : Fin m)
    (he : lastAbove I a u + 1 ≤ e.val + 1) : I.v a e ≤ u := by
  by_contra hlt
  push Not at hlt
  have : e.val + 1 ≤ lastAbove I a u := by
    unfold lastAbove
    exact Finset.le_sup (f := fun e : Fin m => e.val + 1) (by simp [hlt])
  omega

theorem lt_of_le_lastAbove (I : Instance (Fin n) (Fin m)) (hido : ∀ i, Antitone (I.v i))
    (a : Fin n) (u : ℝ) (e : Fin m) (he : e.val + 1 ≤ lastAbove I a u) : u < I.v a e := by
  have hne : (univ.filter fun e : Fin m => u < I.v a e).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have : lastAbove I a u = 0 := by unfold lastAbove; rw [hne]; rfl
    omega
  obtain ⟨e', he', hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun e : Fin m => e.val + 1)
  simp only [mem_filter, mem_univ, true_and] at he'
  have hsup' : lastAbove I a u = e'.val + 1 := hsup
  have : e ≤ e' := by rw [Fin.le_def]; omega
  exact lt_of_lt_of_le he' (hido a this)

theorem claim_6_main (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (a : Fin n) (j : ℕ) (hj : lastAbove I a (groupWeight I (groupOf I a)) < j) (hjm : j ≤ m) :
    I.cost a (itemInterval (lastAbove I a (groupWeight I (groupOf I a)) + 1) j) ≤
      proxySum I (groupOf I a) (lastAbove I a (groupWeight I (groupOf I a)) + 1) j := by
  have hI' := hI
  obtain ⟨hval, -, -, -, -, -, hido, -⟩ := hI'
  obtain ⟨hr1, hrk⟩ := Grp.groupOf_le I a
  set r := groupOf I a with hr
  set u := groupWeight I r with hu
  set d := lastAbove I a u with hd
  have hdm : d ≤ m := by
    rw [hd]; unfold lastAbove
    apply Finset.sup_le
    intro e _
    omega
  obtain ⟨L, hL⟩ := threshold_nat I hI r hr1 hrk
  have hpre : ∀ i, i ≤ d → proxySum I r 1 i ≤ I.cost a (itemInterval 1 i) := by
    intro i
    induction i with
    | zero =>
      intro _
      have h0 : (itemInterval 1 0 : Finset (Fin m)) = ∅ := by
        ext e; simp [itemInterval]
      simp [proxySum, Instance.cost, h0]
    | succ i ih =>
      intro hi
      rw [V_succ I a i (by omega), P_succ]
      have h1 := lt_of_le_lastAbove I hido a u ⟨i, by omega⟩ (by simp only; omega)
      have h2 := (proxy_le I hval r (i + 1) hr1 hrk).2
      linarith [ih (by omega)]
  have hmain : ∀ i, d ≤ i → i ≤ m →
      I.cost a (itemInterval 1 i) - proxySum I r 1 i ≤
        I.cost a (itemInterval 1 d) - proxySum I r 1 d := by
    intro i hdi
    induction i, hdi using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ i hdi ih =>
      intro him
      have ih' := ih (by omega)
      by_cases hc : I.v a ⟨i, by omega⟩ ≤ proxyCost I r (i + 1)
      · rw [V_succ I a i (by omega), P_succ]
        linarith
      · push Not at hc
        have hle : I.v a ⟨i, by omega⟩ ≤ u :=
          le_of_gt_lastAbove' I a u ⟨i, by omega⟩ (by simp only; omega)
        obtain ⟨q, hrq, hqk, hcq, hiff⟩ :=
          proxy_struct I hval r (i + 1) hr1 hrk (by linarith)
        have hcap : I.cost a (itemInterval 1 (i + 1)) ≤
            ∑ b ∈ univ.filter (fun b => proxyCost I r (i + 1) < I.w b), I.w b :=
          capacity I hI a ⟨i, by omega⟩ (proxyCost I r (i + 1)) hc
        have hfil : univ.filter (fun b => proxyCost I r (i + 1) < I.w b) =
            univ.filter (fun b => groupOf I b < q + 1) := by
          ext b; simp only [mem_filter, mem_univ, true_and]; exact hiff b
        rw [hfil, ← sum_groupTotal_lt] at hcap
        have hblk := proxy_block I hval r L hr1 hrk hL q hrq hqk
        have hupos : 0 < u := groupWeight_pos I hval hr1 hrk
        have hsplit : ∑ s ∈ Ico 1 (q + 1), groupTotal I s =
            L * u + ∑ s ∈ Icc r q, groupTotal I s := by
          rw [← Finset.sum_Ico_consecutive _ hr1 (by omega : r ≤ q + 1)]
          have h1 : ∑ s ∈ Ico 1 r, groupTotal I s = L * u := by
            have h2 : threshold I r * u = ∑ s ∈ Ico 1 r, groupTotal I s := by
              unfold threshold; rw [← hu, div_mul_cancel₀ _ hupos.ne']
            rw [← h2, hL]
          rw [h1]
          congr 1
        have hC : L + ∑ s ∈ Icc r q, groupSize I s ≤ i + 1 := by
          have h3 : ((L + ∑ s ∈ Icc r q, groupSize I s : ℕ) : ℝ) < ((i + 1 : ℕ) : ℝ) := by
            push_cast
            rw [hL] at hcq
            push_cast at hcq
            linarith
          have := Nat.cast_lt.mp h3
          omega
        have hmono : ∑ h ∈ Ioc 0 (L + ∑ s ∈ Icc r q, groupSize I s), proxyCost I r h ≤
            proxySum I r 1 (i + 1) := by
          unfold proxySum
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx; simp only [mem_Ioc, mem_Icc] at hx ⊢; omega
          · intro x _ _; exact (proxy_le I hval r x hr1 hrk).1
        have hd' := hpre d le_rfl
        linarith
  rw [V_split I a d j hj.le, P_split I r d j hj.le]
  have := hmain j hj.le hjm
  linarith

end ChoresWMMS.C6

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS.T3

open Finset

variable {n m : ℕ} [NeZero n]

theorem exists_pick (S : Finset (Fin n)) (hS : S.Nonempty) (f g : Fin n → ℝ) :
    ∃ a ∈ S, (∀ b ∈ S, f a ≤ f b) ∧ (∀ b ∈ S, f b = f a → g a ≤ g b) := by
  classical
  obtain ⟨a0, ha0, hmin0⟩ := S.exists_min_image f hS
  have hT : (S.filter (fun b => f b = f a0)).Nonempty := ⟨a0, by simp [ha0]⟩
  obtain ⟨a, haT, hmin⟩ := (S.filter (fun b => f b = f a0)).exists_min_image g hT
  simp only [mem_filter] at haT
  refine ⟨a, haT.1, fun b hb => ?_, fun b hb hfb => hmin b ?_⟩
  · rw [haT.2]; exact hmin0 b hb
  · simp only [mem_filter]; exact ⟨hb, by rw [hfb, haT.2]⟩

/-- One round of Algorithm 1: give `e` to an active agent of smallest cost, then smallest
weight; leave it unallocated if nobody is active. -/
def stepG (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n)) (e : Fin m) :
    Option (Fin n) :=
  if hS : (activeSet I own e).Nonempty then
    some (Classical.choose (exists_pick (activeSet I own e) hS (fun a => I.v a e)
      (fun a => I.w a)))
  else none

theorem bundleAfter_congr (own1 own2 : Fin m → Option (Fin n)) (t : ℕ) (a : Fin n)
    (h : ∀ e' : Fin m, e'.val < t → own1 e' = own2 e') :
    bundleAfter own1 t a = bundleAfter own2 t a := by
  ext e'
  simp only [bundleAfter, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h e' (by omega)]; exact h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h e' (by omega)]; exact h2⟩

theorem stepG_congr (I : Instance (Fin n) (Fin m)) (own1 own2 : Fin m → Option (Fin n))
    (e : Fin m) (h : ∀ e' : Fin m, e'.val < e.val → own1 e' = own2 e') :
    stepG I own1 e = stepG I own2 e := by
  have hb : ∀ a, bundleAfter own1 e.val a = bundleAfter own2 e.val a :=
    fun a => bundleAfter_congr own1 own2 e.val a h
  have hA : activeSet I own1 e = activeSet I own2 e := by
    simp only [activeSet, hb]
  unfold stepG
  simp only [hA]

/-- The rounds iterated `t` times from the empty run. -/
def iter (I : Instance (Fin n) (Fin m)) : ℕ → (Fin m → Option (Fin n))
  | 0 => fun _ => none
  | t + 1 => stepG I (iter I t)

theorem iter_stable (I : Instance (Fin n) (Fin m)) :
    ∀ t, ∀ e : Fin m, e.val < t → iter I (t + 1) e = iter I t e := by
  intro t
  induction t with
  | zero => intro e he; omega
  | succ t ih =>
    intro e he
    show stepG I (iter I (t + 1)) e = stepG I (iter I t) e
    apply stepG_congr
    intro e' he'
    exact ih e' (by omega)

theorem stepG_run (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n))
    (hfix : ∀ e, own e = stepG I own e) : IsAlgorithm1Run I own := by
  intro e
  rw [hfix e]
  unfold stepG
  split_ifs with hS
  · right
    obtain ⟨hm, h1, h2⟩ := Classical.choose_spec
      (exists_pick (activeSet I own e) hS (fun a => I.v a e) (fun a => I.w a))
    exact ⟨_, hm, rfl, h1, h2⟩
  · left
    exact ⟨Finset.not_nonempty_iff_eq_empty.mp hS, rfl⟩

theorem exists_run (I : Instance (Fin n) (Fin m)) : ∃ own, IsAlgorithm1Run I own := by
  refine ⟨iter I m, stepG_run I _ (fun e => ?_)⟩
  rw [← iter_stable I m e e.isLt]
  rfl

theorem all_allocated (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own) : ∀ e, own e ≠ none := by
  classical
  by_contra hcon
  push Not at hcon
  have hex : ∃ h, ∃ e : Fin m, e.val + 1 = h ∧ own e = none := by
    obtain ⟨e, he⟩ := hcon; exact ⟨_, e, rfl, he⟩
  obtain ⟨e0, he0, hnone⟩ := Nat.find_spec hex
  set h := Nat.find hex with hh
  have hmin : ∀ e : Fin m, e.val + 1 < h → own e ≠ none := by
    intro e he hn
    exact Nat.find_min hex he ⟨e, rfl, hn⟩
  have he0m := e0.isLt
  have hfirst : IsFirstUnallocated own h := by
    refine ⟨by omega, by omega, ?_, hmin⟩
    intro e he
    have : e = e0 := Fin.ext (by omega)
    rw [this]; exact hnone
  have hk1 : 1 ≤ numGroups I := le_trans (Grp.groupOf_le I 0).1 (Grp.groupOf_le I 0).2
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  set F := (Icc 1 (numGroups I)).filter (fun q => threshold I q ≤ (h : ℝ) - 1) with hF
  have hthr1 : threshold I 1 = 0 := by simp [threshold]
  have hFne : F.Nonempty := ⟨1, by
    simp only [hF, mem_filter, mem_Icc]
    exact ⟨⟨le_rfl, hk1⟩, by rw [hthr1]; linarith⟩⟩
  set p := F.max' hFne with hp
  have hpF := F.max'_mem hFne
  rw [← hp] at hpF
  simp only [hF, mem_filter, mem_Icc] at hpF
  obtain ⟨⟨hp1, hpk⟩, hpthr⟩ := hpF
  have hlast : IsLastGroupBefore I h p := by
    refine ⟨hp1, hpk, hpthr, ?_⟩
    intro q hpq hqk
    by_contra hc
    push Not at hc
    have hq : q ∈ F := by
      simp only [hF, mem_filter, mem_Icc]; exact ⟨⟨by omega, hqk⟩, hc⟩
    have := F.le_max' q hq
    rw [← hp] at this
    omega
  have hc5 := claim_5 I hI own hrun h p hfirst hlast
  have hact : activeSet I own e0 = ∅ := by
    rcases hrun e0 with ⟨h1, _⟩ | ⟨a, _, hsome, _⟩
    · exact h1
    · rw [hnone] at hsome; exact absurd hsome (by simp)
  have hval : I.Valid := hI.1
  have hexit : ∀ a, groupOf I a ≤ p → 3 * I.w a ≤ I.cost a (bundleAfter own (h - 1) a) := by
    intro a hap
    have hv : I.v a e0 ≤ I.w a := by
      have h1 := C1.claim_1_main I hI a e0 p hp1 hpk (by
        have : ((e0.val + 1 : ℕ) : ℝ) = h := by exact_mod_cast he0
        rw [this]; linarith)
      have h2 : groupWeight I p ≤ I.w a := by
        rw [← Grp.groupWeight_groupOf I a]
        exact C6.groupWeight_anti I (Grp.groupOf_le I a).1 hap hpk
      linarith
    by_contra hlt
    push Not at hlt
    have hmem : a ∈ activeSet I own e0 := by
      simp only [activeSet, mem_filter, mem_univ, true_and]
      have he : e0.val = h - 1 := by omega
      rw [he]; exact ⟨hlt, hv⟩
    rw [hact] at hmem
    simp at hmem
  have hcostnn : ∀ a, 0 ≤ I.cost a (bundleAfter own (h - 1) a) :=
    fun a => Finset.sum_nonneg (fun x _ => hval.2 a x)
  have hlow : 3 * ∑ s ∈ Icc 1 p, groupTotal I s ≤ socialCost I own (h - 1) univ := by
    have hIcc : (Icc 1 p : Finset ℕ) = Ico 1 (p + 1) := by
      ext x; simp only [mem_Icc, mem_Ico]; omega
    rw [hIcc, C6.sum_groupTotal_lt, Finset.mul_sum]
    unfold socialCost
    calc ∑ b ∈ univ.filter (fun b => groupOf I b < p + 1), 3 * I.w b
        ≤ ∑ b ∈ univ.filter (fun b => groupOf I b < p + 1),
            I.cost b (bundleAfter own (h - 1) b) := by
          apply Finset.sum_le_sum
          intro b hb
          simp only [mem_filter, mem_univ, true_and] at hb
          exact hexit b (by omega)
      _ ≤ ∑ b, I.cost b (bundleAfter own (h - 1) b) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun b _ _ => hcostnn b)
  linarith

theorem theorem_3_main (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I) :
    (∃ own, IsAlgorithm1Run I own) ∧
    ∀ own, IsAlgorithm1Run I own →
      ∃ A : Fin m → Fin n, (∀ e, own e = some (A e)) ∧ IsApproxWMMS I 3 A := by
  refine ⟨exists_run I, ?_⟩
  intro own hrun
  have hall := all_allocated I hI own hrun
  have hex : ∀ e, ∃ a, own e = some a := by
    intro e
    cases hc : own e with
    | none => exact absurd hc (hall e)
    | some a => exact ⟨a, rfl⟩
  choose A hA using hex
  refine ⟨A, hA, ?_⟩
  intro a
  have hb : bundle A a = bundleAfter own m a := by
    ext e
    simp only [bundle, bundleAfter, mem_filter, mem_univ, true_and, hA e]
    have := e.isLt
    constructor
    · intro h; exact ⟨by omega, by rw [h]⟩
    · rintro ⟨_, h⟩; exact Option.some_injective _ h
  rw [hb, hI.2.2.2.2.2.2.2 a]
  exact claim_2 I hI own hrun a

end ChoresWMMS.T3

open ChoresWMMS

theorem solution {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I) :
    (∃ own, IsAlgorithm1Run I own) ∧
    ∀ own, IsAlgorithm1Run I own →
      ∃ A : Fin m → Fin n, (∀ e, own e = some (A e)) ∧ IsApproxWMMS I 3 A :=
  T3.theorem_3_main I hI
