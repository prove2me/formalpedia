-- Prove2me | solution 1 for ProperEqExtensive.PPADRed.ratRound_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:32:49.442191+00:00
-- url     : https://prove2.me/submissions/913e2af6-b869-441a-8400-ff312637e2c5

import Mathlib
import Definitions.hex_df.hex_f7.Def_ProperEqExtensive_PPADRed_RatRound
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat


namespace RRP

open ProperEqExtensive.PPADRed

abbrev Mat := (ℤ × ℤ) × (ℤ × ℤ)
abbrev St := Bool × ℚ × Mat × List ℚ

def stp (s : St) : St :=
  if s.1 = true then s else
  (decide (s.2.1 - (⌊s.2.1⌋ : ℚ) ≤ 0), (s.2.1 - (⌊s.2.1⌋ : ℚ))⁻¹,
   ((s.2.2.1.1.1 * ⌊s.2.1⌋ + s.2.2.1.1.2, s.2.2.1.1.1), (s.2.2.1.2.1 * ⌊s.2.1⌋ + s.2.2.1.2.2, s.2.2.1.2.1)),
   s.2.2.2 ++ [((s.2.2.1.1.1 * ⌊s.2.1⌋ + s.2.2.1.1.2 : ℤ) : ℚ) / ((s.2.2.1.2.1 * ⌊s.2.1⌋ + s.2.2.1.2.2 : ℤ) : ℚ)])

def initS (r : ℚ) : St := (false, r, ((1, 0), (0, 1)), [])

def cnt (r : ℚ) : ℕ := 2 * r.den.size + 2

def convList (r : ℚ) : List ℚ := (stp^[cnt r] (initS r)).2.2.2

def cstep (r : ℚ) (best d : ℚ) : ℚ := if |d - r| < |best - r| then d else best

def rrAlg (r : ℚ) (H : ℕ) : ℚ :=
  ((convList r).filter (fun c => decide (c.den ≤ H))).tail.foldl (cstep r)
    (((convList r).filter (fun c => decide (c.den ≤ H))).headD 0)

def mob (M : Mat) (c : ℚ) : ℚ := ((M.1.1 : ℚ) * c + M.1.2) / ((M.2.1 : ℚ) * c + M.2.2)

def mstep (M : Mat) (a : ℤ) : Mat := ((M.1.1 * a + M.1.2, M.1.1), (M.2.1 * a + M.2.2, M.2.1))

lemma closestTo_eq (r : ℚ) (l : List ℚ) : closestTo r l = l.tail.foldl (cstep r) (l.headD 0) := by
  cases l with
  | nil => rfl
  | cons c cs => rfl

lemma fract_zero_of_den (x : ℚ) (h : x.den = 1) : Int.fract x = 0 := by
  have hx : x = (x.num : ℚ) := ((Rat.den_eq_one_iff x).mp h).symm
  rw [hx, Int.fract_intCast]

lemma den_of_fract_zero (x : ℚ) (h : Int.fract x = 0) : x.den = 1 := by
  have hx : x = (⌊x⌋ : ℚ) := by
    have := Int.floor_add_fract x
    rw [h, add_zero] at this
    exact this.symm
  rw [hx]; exact Rat.den_intCast _

lemma inv_den_lt (r : ℚ) (h : Int.fract r ≠ 0) : ((Int.fract r)⁻¹).den < r.den := by
  rw [Rat.den_inv_of_ne_zero h]
  have h0 : 0 < Int.fract r := lt_of_le_of_ne (Int.fract_nonneg r) (Ne.symm h)
  have h1 : Int.fract r < 1 := Int.fract_lt_one r
  have hlt := Rat.num_lt_denom_iff.mpr h1
  have hpos : 0 < (Int.fract r).num := Rat.num_pos.mpr h0
  rw [Rat.den_intFract] at hlt
  omega

lemma qconvs_fuel (f : ℕ) : ∀ (g : ℕ) (x : ℚ), x.den ≤ f + 1 → x.den ≤ g + 1 →
    qconvs f x = qconvs g x := by
  induction f with
  | zero =>
    intro g x hf hg
    have hd : x.den = 1 := by have := x.den_pos; omega
    cases g with
    | zero => rfl
    | succ g => simp [qconvs, fract_zero_of_den x hd]
  | succ f ih =>
    intro g x hf hg
    cases g with
    | zero =>
      have hd : x.den = 1 := by have := x.den_pos; omega
      simp [qconvs, fract_zero_of_den x hd]
    | succ g =>
      simp only [qconvs]
      by_cases h : Int.fract x = 0
      · simp [h]
      · simp only [h, if_false]
        have := inv_den_lt x h
        rw [ih g _ (by omega) (by omega)]

lemma qconvs_int (x : ℚ) (h : Int.fract x = 0) : qconvs x.den x = [(⌊x⌋ : ℚ)] := by
  rw [den_of_fract_zero x h]
  simp [qconvs, h]

lemma qconvs_unfold (x : ℚ) (h : Int.fract x ≠ 0) :
    qconvs x.den x = (⌊x⌋ : ℚ) :: (qconvs ((Int.fract x)⁻¹).den (Int.fract x)⁻¹).map
      (fun c => (⌊x⌋ : ℚ) + c⁻¹) := by
  have hd : x.den ≠ 1 := fun h1 => h (fract_zero_of_den x h1)
  have hd2 : 2 ≤ x.den := by have := x.den_pos; omega
  have hlt := inv_den_lt x h
  obtain ⟨f, hf⟩ : ∃ f, x.den = f + 1 := ⟨x.den - 1, by omega⟩
  rw [hf, qconvs, if_neg h, qconvs_fuel f ((Int.fract x)⁻¹.den) _ (by omega) (by omega)]

lemma qconvs_ge_one (f : ℕ) : ∀ x : ℚ, 1 ≤ x → ∀ c ∈ qconvs f x, 1 ≤ c := by
  induction f with
  | zero =>
    intro x hx c hc
    simp only [qconvs, List.mem_singleton] at hc
    rw [hc]; exact_mod_cast Int.le_floor.mpr (by exact_mod_cast hx)
  | succ f ih =>
    intro x hx c hc
    have hfl : (1 : ℚ) ≤ (⌊x⌋ : ℚ) := by exact_mod_cast Int.le_floor.mpr (by exact_mod_cast hx)
    simp only [qconvs] at hc
    by_cases h : Int.fract x = 0
    · simp only [h, if_true, List.mem_singleton] at hc; rw [hc]; exact hfl
    · simp only [h, if_false, List.mem_cons, List.mem_map] at hc
      rcases hc with hc | ⟨c', hc', rfl⟩
      · rw [hc]; exact hfl
      · have h0 : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm h)
        have h1 : Int.fract x < 1 := Int.fract_lt_one x
        have hx' : 1 ≤ (Int.fract x)⁻¹ := by
          rw [le_inv_comm₀ one_pos h0]; simpa using h1.le
        have := ih _ hx' c' hc'
        have : 0 ≤ c'⁻¹ := inv_nonneg.mpr (by linarith)
        linarith

lemma mob_comp (M : Mat) (a : ℤ) (c : ℚ) (hc : c ≠ 0) :
    mob M ((a : ℚ) + c⁻¹) = mob (mstep M a) c := by
  unfold mob mstep
  push_cast
  have e1 : (M.1.1 : ℚ) * (a + c⁻¹) + M.1.2 = ((M.1.1 * a + M.1.2) * c + M.1.1) / c := by
    field_simp
    ring
  have e2 : (M.2.1 : ℚ) * (a + c⁻¹) + M.2.2 = ((M.2.1 * a + M.2.2) * c + M.2.1) / c := by
    field_simp
    ring
  rw [e1, e2, div_div_div_cancel_right₀ hc]

lemma mob_id (c : ℚ) : mob ((1, 0), (0, 1)) c = c := by simp [mob]

lemma stp_done (s : St) (h : s.1 = true) : stp s = s := by simp [stp, h]

lemma fract_eq (x : ℚ) : x - (⌊x⌋ : ℚ) = Int.fract x := rfl

lemma stp_run (s : St) (h : s.1 = false) :
    stp s = (decide (Int.fract s.2.1 = 0), (Int.fract s.2.1)⁻¹, mstep s.2.2.1 ⌊s.2.1⌋,
      s.2.2.2 ++ [mob s.2.2.1 (⌊s.2.1⌋ : ℚ)]) := by
  have hdec : decide (s.2.1 - (⌊s.2.1⌋ : ℚ) ≤ 0) = decide (Int.fract s.2.1 = 0) := by
    rw [fract_eq]
    have := Int.fract_nonneg s.2.1
    by_cases h0 : Int.fract s.2.1 = 0
    · simp [h0]
    · have : ¬ Int.fract s.2.1 ≤ 0 := fun hle => h0 (le_antisymm hle this)
      simp [h0, this]
  simp only [stp, h, Bool.false_eq_true, if_false]
  rw [hdec, fract_eq]
  congr 3
  unfold mob
  push_cast
  ring_nf

def Inv (r : ℚ) (i : ℕ) (s : St) : Prop :=
  (s.1 = true → s.2.2.2 = qconvs r.den r) ∧
  (s.1 = false → qconvs r.den r = s.2.2.2 ++ (qconvs s.2.1.den s.2.1).map (mob s.2.2.1) ∧
    (i = 0 → s.2.1 = r) ∧
    (1 ≤ i → 1 < s.2.1 ∧ s.2.1.num.natAbs * s.2.1.den * 2 ^ (i - 1) ≤ r.den ^ 2))

lemma inv_init (r : ℚ) : Inv r 0 (initS r) := by
  refine ⟨fun h => by simp [initS] at h, fun _ => ⟨?_, fun _ => rfl, fun h => by omega⟩⟩
  have hid : mob ((1, 0), (0, 1)) = id := funext mob_id
  simp [initS, hid]

lemma fract_inv_facts (x : ℚ) (h : Int.fract x ≠ 0) :
    ((Int.fract x)⁻¹).num.natAbs = x.den ∧
    (((Int.fract x)⁻¹).den : ℤ) = x.num - ⌊x⌋ * x.den ∧
    0 < x.num - ⌊x⌋ * x.den ∧ x.num - ⌊x⌋ * x.den < x.den ∧ 1 < (Int.fract x)⁻¹ := by
  set q := Int.fract x with hq
  have h0 : 0 < q := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm h)
  have h1 : q < 1 := Int.fract_lt_one x
  have hqden : q.den = x.den := Rat.den_intFract x
  have hqnum : (q.num : ℚ) = x.num - ⌊x⌋ * x.den := by
    have e1 : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
    have e2 : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    rw [e1, e2, hqden, hq, Int.fract]
    ring
  have hqnum' : q.num = x.num - ⌊x⌋ * x.den := by exact_mod_cast hqnum
  have hpos : 0 < q.num := Rat.num_pos.mpr h0
  have hlt : q.num < q.den := Rat.num_lt_denom_iff.mpr h1
  have hne : q ≠ 0 := h
  have hden : (q⁻¹).den = q.num.natAbs := Rat.den_inv_of_ne_zero hne
  have hnum : (q⁻¹).num = q.den := by
    have e : ((q⁻¹).num : ℚ) = q⁻¹ * (q⁻¹).den := (Rat.mul_den_eq_num _).symm
    rw [hden] at e
    have e3 : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
      rw [Nat.cast_natAbs]; push_cast; rw [abs_of_pos (by exact_mod_cast hpos)]
    rw [e3] at e
    have e4 : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
    rw [e4, ← mul_assoc, inv_mul_cancel₀ hne, one_mul] at e
    exact_mod_cast e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hnum, hqden]; simp
  · rw [hden, ← hqnum']; omega
  · rw [← hqnum']; exact hpos
  · rw [← hqnum', ← hqden]; exact hlt
  · rw [lt_inv_comm₀ one_pos h0]; simpa using h1

lemma inv_step (r : ℚ) (i : ℕ) (s : St) (hs : Inv r i s) : Inv r (i + 1) (stp s) := by
  obtain ⟨hdone, hrun⟩ := hs
  cases hb : s.1 with
  | true =>
    rw [stp_done s hb]
    exact ⟨fun _ => hdone hb, fun h => by rw [hb] at h; exact absurd h (by simp)⟩
  | false =>
    obtain ⟨heq, hi0, hi1⟩ := hrun hb
    rw [stp_run s hb]
    by_cases hf : Int.fract s.2.1 = 0
    · refine ⟨fun _ => ?_, fun h => by simp [hf] at h⟩
      simp only
      rw [heq, qconvs_int _ hf]
      simp
    · obtain ⟨hn, hd, hm0, hmd, hgt⟩ := fract_inv_facts s.2.1 hf
      refine ⟨fun h => by simp [hf] at h, fun _ => ⟨?_, fun h => by omega, fun _ => ⟨hgt, ?_⟩⟩⟩
      · simp only
        rw [heq, qconvs_unfold _ hf, List.map_cons, List.map_map, List.append_assoc]
        congr 2
        apply List.map_congr_left
        intro c hc
        have hc1 := qconvs_ge_one _ _ hgt.le c hc
        simp only [Function.comp]
        exact mob_comp _ _ _ (by positivity)
      · simp only
        rw [hn]
        have hdn : ((Int.fract s.2.1)⁻¹).den = (s.2.1.num - ⌊s.2.1⌋ * s.2.1.den).toNat := by omega
        rw [hdn, Nat.add_sub_cancel]
        rcases Nat.eq_zero_or_pos i with h0 | hpos
        · subst h0
          have hx := hi0 rfl
          rw [hx] at hmd hm0 ⊢
          have : (r.num - ⌊r⌋ * r.den).toNat < r.den := by omega
          simp only [pow_zero, mul_one, sq]
          exact Nat.mul_le_mul_left _ this.le
        · obtain ⟨hx1, hpot⟩ := hi1 hpos
          have hfl : 1 ≤ ⌊s.2.1⌋ := Int.le_floor.mpr (by exact_mod_cast hx1.le)
          have hdpos : 0 < s.2.1.den := s.2.1.den_pos
          have h2m : 2 * (s.2.1.num - ⌊s.2.1⌋ * s.2.1.den) ≤ s.2.1.num := by nlinarith
          have hnpos : 0 < s.2.1.num := by omega
          have h2m' : 2 * (s.2.1.num - ⌊s.2.1⌋ * s.2.1.den).toNat ≤ s.2.1.num.natAbs := by omega
          have hpow : 2 ^ i = 2 * 2 ^ (i - 1) := by
            rw [← pow_succ']; congr 1; omega
          calc s.2.1.den * (s.2.1.num - ⌊s.2.1⌋ * s.2.1.den).toNat * 2 ^ i
              = s.2.1.den * (2 * (s.2.1.num - ⌊s.2.1⌋ * s.2.1.den).toNat) * 2 ^ (i - 1) := by
                rw [hpow]; ring
            _ ≤ s.2.1.den * s.2.1.num.natAbs * 2 ^ (i - 1) := by gcongr
            _ = s.2.1.num.natAbs * s.2.1.den * 2 ^ (i - 1) := by ring
            _ ≤ r.den ^ 2 := hpot

lemma inv_iter (r : ℚ) (i : ℕ) : Inv r i (stp^[i] (initS r)) := by
  induction i with
  | zero => exact inv_init r
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact inv_step r i _ ih

lemma inv_final (r : ℚ) (s : St) (hs : Inv r (cnt r) s) : s.1 = true := by
  by_contra hb
  have hb' : s.1 = false := by simpa using hb
  obtain ⟨_, _, hi1⟩ := hs.2 hb'
  obtain ⟨hx1, hpot⟩ := hi1 (by unfold cnt; omega)
  have hnpos : 0 < s.2.1.num := Rat.num_pos.mpr (by linarith)
  have h1 : 1 ≤ s.2.1.num.natAbs * s.2.1.den := Nat.mul_pos (by omega) s.2.1.den_pos
  have hD := Nat.lt_size_self r.den
  have hc : cnt r - 1 = 2 * r.den.size + 1 := by unfold cnt; omega
  rw [hc] at hpot
  have : 2 ^ (2 * r.den.size + 1) ≤ r.den ^ 2 := by
    calc 2 ^ (2 * r.den.size + 1) = 1 * 2 ^ (2 * r.den.size + 1) := by ring
      _ ≤ s.2.1.num.natAbs * s.2.1.den * 2 ^ (2 * r.den.size + 1) := Nat.mul_le_mul_right _ h1
      _ ≤ r.den ^ 2 := hpot
  have h3 : r.den ^ 2 < 2 ^ (2 * r.den.size) := by
    calc r.den ^ 2 < (2 ^ r.den.size) ^ 2 := Nat.pow_lt_pow_left hD (by norm_num)
      _ = 2 ^ (2 * r.den.size) := by rw [← pow_mul, mul_comm]
  have h4 : 2 ^ (2 * r.den.size) ≤ 2 ^ (2 * r.den.size + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem convList_eq (r : ℚ) : convList r = qconvs r.den r := by
  have h := inv_iter r (cnt r)
  exact h.1 (inv_final r _ h)

theorem rrAlg_eq (r : ℚ) (H : ℕ) : rrAlg r H = ratRound r H := by
  unfold rrAlg ratRound
  rw [closestTo_eq, convList_eq]

lemma div_bounds (m n : ℤ) :
    (((m : ℚ) / (n : ℚ)).num.natAbs ≤ m.natAbs) ∧ (((m : ℚ) / (n : ℚ)).den ≤ max n.natAbs 1) := by
  by_cases hn : n = 0
  · subst hn; simp
  rw [Rat.intCast_div_eq_divInt]
  refine ⟨?_, ?_⟩
  · by_cases hm : m = 0
    · subst hm; simp
    · exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd m hn) hm
  · have := Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd m n) hn
    simp only [Int.natAbs_natCast] at this
    exact le_trans this (le_max_left _ _)

lemma floor_natAbs_le (x : ℚ) : (⌊x⌋).natAbs ≤ x.num.natAbs := by
  rw [Rat.floor_def']; exact Int.natAbs_ediv_le_natAbs _ _

def TT (r : ℚ) : ℕ := r.num.natAbs + r.den ^ 2

def BB (r : ℚ) (i : ℕ) : ℕ := (TT r + 1) ^ i

def Sz (r : ℚ) (i : ℕ) (s : St) : Prop :=
  s.2.2.2.length ≤ i ∧ (∀ c ∈ s.2.2.2, c.num.natAbs ≤ BB r i ∧ c.den ≤ BB r i) ∧
  s.2.2.1.1.1.natAbs ≤ BB r i ∧ s.2.2.1.1.2.natAbs ≤ BB r i ∧
  s.2.2.1.2.1.natAbs ≤ BB r i ∧ s.2.2.1.2.2.natAbs ≤ BB r i ∧
  s.2.1.num.natAbs ≤ TT r ∧ s.2.1.den ≤ TT r

lemma BB_mono (r : ℚ) (i : ℕ) : BB r i ≤ BB r (i + 1) := by
  unfold BB; exact Nat.pow_le_pow_right (by omega) (by omega)

lemma BB_pos (r : ℚ) (i : ℕ) : 1 ≤ BB r i := Nat.one_le_pow _ _ (by omega)

lemma sz_init (r : ℚ) : Sz r 0 (initS r) := by
  have hd : r.den ≤ r.den ^ 2 := by nlinarith [r.den_pos]
  refine ⟨by simp [initS], by simp [initS], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [initS, BB, TT] <;> omega

lemma lin_bound (A B a : ℤ) (E T : ℕ) (hA : A.natAbs ≤ E) (hB : B.natAbs ≤ E) (ha : a.natAbs ≤ T) :
    (A * a + B).natAbs ≤ E * (T + 1) := by
  calc (A * a + B).natAbs ≤ (A * a).natAbs + B.natAbs := Int.natAbs_add_le _ _
    _ = A.natAbs * a.natAbs + B.natAbs := by rw [Int.natAbs_mul]
    _ ≤ E * T + E := by gcongr
    _ = E * (T + 1) := by ring

lemma sz_step (r : ℚ) (i : ℕ) (s : St) (hs : Sz r i s) : Sz r (i + 1) (stp s) := by
  obtain ⟨hl, hc, h11, h12, h21, h22, hxn, hxd⟩ := hs
  have hm := BB_mono r i
  cases hb : s.1 with
  | true =>
    rw [stp_done s hb]
    exact ⟨by omega, fun c h => ⟨le_trans (hc c h).1 hm, le_trans (hc c h).2 hm⟩,
      le_trans h11 hm, le_trans h12 hm, le_trans h21 hm, le_trans h22 hm, hxn, hxd⟩
  | false =>
    rw [stp_run s hb]
    have ha : (⌊s.2.1⌋).natAbs ≤ TT r := le_trans (floor_natAbs_le _) hxn
    have hBi : BB r (i + 1) = BB r i * (TT r + 1) := by unfold BB; ring
    have e1 := lin_bound _ _ _ _ _ h11 h12 ha
    have e2 := lin_bound _ _ _ _ _ h21 h22 ha
    have hx' : ((Int.fract s.2.1)⁻¹).num.natAbs ≤ TT r ∧ ((Int.fract s.2.1)⁻¹).den ≤ TT r := by
      by_cases hf : Int.fract s.2.1 = 0
      · rw [hf]; simp only [TT, inv_zero, Rat.num_zero, Int.natAbs_zero, Rat.den_zero]
        have := r.den_pos
        have h2 : 1 ≤ r.den ^ 2 := Nat.one_le_pow _ _ this
        exact ⟨by omega, by omega⟩
      · obtain ⟨hn, hd, hm0, hmd, _⟩ := fract_inv_facts s.2.1 hf
        refine ⟨by rw [hn]; exact hxd, ?_⟩
        have : ((Int.fract s.2.1)⁻¹).den < s.2.1.den := by omega
        omega
    refine ⟨by simp; omega, ?_, ?_, ?_, ?_, ?_, hx'.1, hx'.2⟩
    · intro c h
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact ⟨le_trans (hc c h).1 hm, le_trans (hc c h).2 hm⟩
      · have hmob : mob s.2.2.1 (⌊s.2.1⌋ : ℚ) = ((s.2.2.1.1.1 * ⌊s.2.1⌋ + s.2.2.1.1.2 : ℤ) : ℚ) /
            ((s.2.2.1.2.1 * ⌊s.2.1⌋ + s.2.2.1.2.2 : ℤ) : ℚ) := by unfold mob; push_cast; ring_nf
        rw [hmob]
        obtain ⟨d1, d2⟩ := div_bounds (s.2.2.1.1.1 * ⌊s.2.1⌋ + s.2.2.1.1.2) (s.2.2.1.2.1 * ⌊s.2.1⌋ + s.2.2.1.2.2)
        refine ⟨by rw [hBi]; exact le_trans d1 e1, ?_⟩
        rw [hBi]
        refine le_trans d2 (max_le e2 ?_)
        have := BB_pos r i
        nlinarith
    · simp only [mstep]; rw [hBi]; exact e1
    · simp only [mstep]; exact le_trans h11 hm
    · simp only [mstep]; rw [hBi]; exact e2
    · simp only [mstep]; exact le_trans h21 hm

end RRP


namespace RRP
open Turing.MultiTapeTM
open ProperEqExtensive.PPADRed

abbrev EM : Mat ↪ List Bool := encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin)
abbrev EA : List ℚ ↪ List Bool := Turing.MultiTapeTM.encList Encoding.encRat
abbrev ES : St ↪ List Bool := encPair encBool (encPair Encoding.encRat (encPair EM EA))

theorem stp_pt : ComputableInPolyTime stp ES ES := by
  unfold stp
  fun_prop

theorem cnt_pt : ComputableInPolyTime cnt Encoding.encRat encUnary := by
  unfold cnt
  fun_prop

theorem initS_pt : ComputableInPolyTime initS Encoding.encRat ES := by
  unfold initS
  fun_prop

theorem encRat_len (q : ℚ) :
    (Encoding.encRat q).length = 2 * (q.num.natAbs.size + 1) + 1 + q.den.size := by
  have e : Encoding.encRat q = Encoding.frame (decide (q.num < 0) :: q.num.natAbs.bits) ++ q.den.bits := rfl
  rw [e]
  simp only [Encoding.frame, List.length_append, List.length_flatMap, List.length_cons,
    List.length_nil, ← Nat.size_eq_bits_len]
  simp
  ring

theorem len_encList_le {β : Type} (enc : β ↪ List Bool) (l : List β) (B : ℕ)
    (h : ∀ a ∈ l, (enc a).length ≤ B) :
    (Turing.MultiTapeTM.encList enc l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    nlinarith

theorem size_of_le (X n : ℕ) (h : X < 2 ^ n) : X.size ≤ n := Nat.size_le.mpr h

theorem st_len (r : ℚ) (i : ℕ) (s : St) (hi : i ≤ cnt r) (hs : Sz r i s) :
    (ES s).length ≤ 1000 * ((Encoding.encRat r).length + 1) ^ 3 := by
  obtain ⟨hl, hc, h11, h12, h21, h22, hxn, hxd⟩ := hs
  set a := r.num.natAbs.size with ha
  set b := r.den.size with hb
  have hL : (Encoding.encRat r).length = 2 * (a + 1) + 1 + b := encRat_len r
  set P := a + 2 * b + 1 with hP
  have hT : TT r < 2 ^ P := by
    have h1 : r.num.natAbs < 2 ^ a := Nat.lt_size_self _
    have h2 : r.den < 2 ^ b := Nat.lt_size_self _
    have h3 : r.den ^ 2 < 2 ^ (2 * b) := by
      calc r.den ^ 2 < (2 ^ b) ^ 2 := Nat.pow_lt_pow_left h2 (by norm_num)
        _ = 2 ^ (2 * b) := by rw [← pow_mul, mul_comm]
    have hu : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have hv : 1 ≤ 2 ^ (2 * b) := Nat.one_le_two_pow
    have e : 2 ^ P = 2 * (2 ^ a * 2 ^ (2 * b)) := by rw [hP, ← pow_add, ← pow_succ']
    unfold TT
    rw [e]
    nlinarith
  have hT1 : TT r + 1 ≤ 2 ^ P := hT
  set c := cnt r with hcdef
  have hcnt : c = 2 * b + 2 := rfl
  set Q := P * c + 1 with hQ
  have hBB : ∀ X, X ≤ BB r i → X.size ≤ Q := by
    intro X hX
    apply size_of_le
    have h1 : BB r i ≤ 2 ^ (P * c) := by
      unfold BB
      calc (TT r + 1) ^ i ≤ (2 ^ P) ^ i := Nat.pow_le_pow_left hT1 i
        _ = 2 ^ (P * i) := by rw [← pow_mul]
        _ ≤ 2 ^ (P * c) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hi)
    calc X ≤ 2 ^ (P * c) := le_trans hX h1
      _ < 2 ^ Q := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hTs : ∀ X, X ≤ TT r → X.size ≤ P := fun X hX => size_of_le _ _ (lt_of_le_of_lt hX hT)
  have hx : (Encoding.encRat s.2.1).length ≤ 3 * P + 3 := by
    rw [encRat_len]; have := hTs _ hxn; have := hTs _ hxd; omega
  have hz : ∀ z : ℤ, z.natAbs ≤ BB r i → (encIntBin z).length ≤ Q + 1 := by
    intro z hz; rw [length_encIntBin]; have := hBB _ hz; omega
  have hM : (EM s.2.2.1).length ≤ 9 * Q + 13 := by
    simp only [EM, length_encPair]
    have := hz _ h11; have := hz _ h12; have := hz _ h21; have := hz _ h22
    omega
  have hA : (EA s.2.2.2).length ≤ c * (6 * Q + 7) := by
    have := len_encList_le Encoding.encRat s.2.2.2 (3 * Q + 3) (fun q hq => by
      rw [encRat_len]; have := hBB _ (hc q hq).1; have := hBB _ (hc q hq).2; omega)
    calc _ ≤ s.2.2.2.length * (2 * (3 * Q + 3) + 1) := this
      _ ≤ c * (2 * (3 * Q + 3) + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = c * (6 * Q + 7) := by ring
  have hS : (ES s).length ≤ 6 * P + 40 + 18 * Q + c * (6 * Q + 7) := by
    show (encPair encBool (encPair Encoding.encRat (encPair EM EA)) s).length ≤ _
    rw [length_encPair, length_encPair, length_encPair]
    have hb1 : (encBool s.1).length = 1 := rfl
    omega
  set L := (Encoding.encRat r).length with hLdef
  have hPL : P ≤ 2 * L := by omega
  have hcL : c ≤ 2 * L := by omega
  have hQL : Q ≤ 4 * L * L + 1 := by
    calc Q = P * c + 1 := rfl
      _ ≤ (2 * L) * (2 * L) + 1 := by gcongr
      _ = 4 * L * L + 1 := by ring
  calc (ES s).length ≤ 6 * P + 40 + 18 * Q + c * (6 * Q + 7) := hS
    _ ≤ 6 * (2 * L) + 40 + 18 * (4 * L * L + 1) + (2 * L) * (6 * (4 * L * L + 1) + 7) := by gcongr
    _ ≤ 1000 * (L + 1) ^ 3 := by nlinarith

theorem loop_pt : ComputableInPolyTime (fun r => stp^[cnt r] (initS r)) Encoding.encRat ES := by
  have key := ComputableTidilyInPolyTime.iterate_spec (encState := ES) cnt_pt.tidy initS_pt.tidy
    stp_pt.tidy (fun r i s => Sz r i s) (fun r => sz_init r)
    (fun r i s _ h => sz_step r i s h)
    (PolyBounded.of_forall_le 1000 3 (fun r => le_refl _))
    (fun r i s hi h => st_len r i s hi h)
  exact .of_tidy key.1

section
variable {α : Type} {e : α ↪ List Bool}

@[fun_prop]
theorem convList_pt' {f : α → ℚ} (hf : ComputableInPolyTime f e Encoding.encRat) :
    ComputableInPolyTime (fun x => convList (f x)) e EA := by
  have h1 := loop_pt.comp hf
  unfold convList
  fun_prop

theorem cstep_pt : ComputableInPolyTime (fun p : (ℚ × ℚ) × ℚ => cstep p.1.1 p.1.2 p.2)
    (encPair (encPair Encoding.encRat Encoding.encRat) Encoding.encRat) Encoding.encRat := by
  unfold cstep
  fun_prop

end

theorem foldl_mem (r : ℚ) : ∀ (l : List ℚ) (init : ℚ), l.foldl (cstep r) init ∈ init :: l := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons d ds ih =>
    intro init
    simp only [List.foldl_cons]
    have h := ih (cstep r init d)
    by_cases hlt : |d - r| < |init - r|
    · have hc : cstep r init d = d := by simp [cstep, hlt]
      rw [hc] at h ⊢
      simp only [List.mem_cons] at h ⊢
      tauto
    · have hc : cstep r init d = init := by simp [cstep, hlt]
      rw [hc] at h ⊢
      simp only [List.mem_cons] at h ⊢
      tauto

abbrev EI : ℚ × ℕ ↪ List Bool := encPair Encoding.encRat encNat

theorem rr_pt : ComputableInPolyTime (fun p : ℚ × ℕ => rrAlg p.1 p.2) EI Encoding.encRat := by
  have hfilt : ComputableInPolyTime (fun p : ℚ × ℕ => (convList p.1).filter (fun c => decide (c.den ≤ p.2)))
      EI EA := by fun_prop
  have htail : ComputableInPolyTime (fun p : ℚ × ℕ => ((convList p.1).filter (fun c => decide (c.den ≤ p.2))).tail)
      EI EA := by fun_prop
  have hhead : ComputableInPolyTime (fun p : ℚ × ℕ => ((convList p.1).filter (fun c => decide (c.den ≤ p.2))).headD 0)
      EI Encoding.encRat := by fun_prop
  have hpar : ComputableInPolyTime (fun p : ℚ × ℕ => p.1) EI Encoding.encRat := by fun_prop
  have key := ComputableTidilyInPolyTime.foldlWith hpar.tidy htail.tidy hhead.tidy cstep_pt.tidy
    (B := fun p => (EA ((convList p.1).filter (fun c => decide (c.den ≤ p.2)))).length + 10)
    (hfilt.polyBounded_length.add (PolyBounded.const 10)) (fun p i _ => by
      set l := (convList p.1).filter (fun c => decide (c.den ≤ p.2))
      have hm := foldl_mem p.1 (l.tail.take i) (l.headD 0)
      have hsub : ∀ q ∈ l.headD 0 :: l.tail.take i, q = 0 ∨ q ∈ l := by
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · cases l with
          | nil => left; rfl
          | cons c cs => right; simp
        · right; exact List.mem_of_mem_tail (List.mem_of_mem_take hq)
      rcases hsub _ hm with h0 | h1
      · rw [h0]; rw [encRat_len]; simp
      · have := length_le_encList_of_mem Encoding.encRat h1
        have e : (EA l).length = (Turing.MultiTapeTM.encList Encoding.encRat l).length := rfl
        omega)
  have h2 := ComputableInPolyTime.of_tidy key
  unfold rrAlg
  exact h2

theorem ratRound_pt : ComputableInPolyTime (fun p : ℚ × ℕ => ratRound p.1 p.2)
    (encPair Encoding.encRat encNat) Encoding.encRat := by
  have h : (fun p : ℚ × ℕ => ratRound p.1 p.2) = (fun p => rrAlg p.1 p.2) :=
    funext fun p => (rrAlg_eq p.1 p.2).symm
  rw [h]
  exact rr_pt

end RRP


open ProperEqExtensive.PPADRed in
theorem solution : Turing.MultiTapeTM.ComputableInPolyTime (fun p : ℚ × ℕ => ratRound p.1 p.2) (Turing.MultiTapeTM.encPair Encoding.encRat Turing.MultiTapeTM.encNat) Encoding.encRat :=
  RRP.ratRound_pt
