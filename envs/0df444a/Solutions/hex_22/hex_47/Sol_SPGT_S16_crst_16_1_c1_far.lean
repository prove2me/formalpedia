-- Prove2me | solution 1 for SPGT.S16.crst_16_1_c1_far
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:09:30.83702+00:00
-- url     : https://prove2.me/submissions/2624ff3d-e3d3-4a0a-9a34-9decd2868568

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_ed.hex_94.Def_SPGT_S16_Wheel
import Theorems.hex_98.hex_ae.Thm_SPGT_S14_crst_13_6_long
import Theorems.hex_3c.hex_d3.Thm_SPGT_S16_crst_15_3
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
structure RimHole (G : SimpleGraph V) (c : ℕ → V) (n : ℕ) : Prop where
  four : 4 ≤ n
  per : ∀ t, c (t + n) = c t
  inj : ∀ a b, c a = c b → a % n = b % n
  adj : ∀ a b, G.Adj (c a) (c b) ↔ ((a + 1) % n = b % n ∨ (b + 1) % n = a % n)
theorem RimHole.mod {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) (t : ℕ) :
    c (t % n) = c t := by
  conv_rhs => rw [← Nat.mod_add_div t n]
  induction t / n with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, h.per, ih]
theorem RimHole.shift {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) (s : ℕ) :
    RimHole G (fun t => c (s + t)) n := by
  refine ⟨h.four, fun t => by simp only [← Nat.add_assoc, h.per], fun a b hab => ?_, fun a b => ?_⟩
  · have := h.inj _ _ hab
    exact Nat.ModEq.add_left_cancel' s this
  · rw [h.adj]
    have e1 : ((s + a + 1) % n = (s + b) % n) ↔ ((a + 1) % n = b % n) := by
      rw [Nat.add_assoc]
      exact ⟨fun h => Nat.ModEq.add_left_cancel' s h, fun h => Nat.ModEq.add_left s h⟩
    have e2 : ((s + b + 1) % n = (s + a) % n) ↔ ((b + 1) % n = a % n) := by
      rw [Nat.add_assoc]
      exact ⟨fun h => Nat.ModEq.add_left_cancel' s h, fun h => Nat.ModEq.add_left s h⟩
    rw [e1, e2]
theorem mod_succ_eq_iff {n x y : ℕ} (hx : x < n) (hy : y < n) :
    (x + 1) % n = y % n ↔ (x + 1 = y ∨ (x + 1 = n ∧ y = 0)) := by
  rw [Nat.mod_eq_of_lt hy]
  by_cases h : x + 1 = n
  · rw [h, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
theorem RimHole.adj_lt {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) {x y : ℕ}
    (hx : x < n) (hy : y < n) :
    G.Adj (c x) (c y) ↔ (x + 1 = y ∨ y + 1 = x ∨ (x + 1 = n ∧ y = 0) ∨ (y + 1 = n ∧ x = 0)) := by
  rw [h.adj, mod_succ_eq_iff hx hy, mod_succ_eq_iff hy hx]; omega
theorem RimHole.inj_lt {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) {x y : ℕ}
    (hx : x < n) (hy : y < n) (he : c x = c y) : x = y := by
  have := h.inj _ _ he
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
theorem RimHole.ihole {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) :
    IHole G c n := by
  refine ⟨h.four, fun i j hi hj he => h.inj_lt hi hj he, fun i j hi hj => ?_⟩
  rw [h.adj_lt hi hj]; omega
theorem RimHole.ip {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) {k : ℕ}
    (hk : k + 2 ≤ n) : IP G c k := by
  refine ⟨fun i j hi hj he => h.inj_lt (by omega) (by omega) he, fun i j hi hj => ?_⟩
  rw [h.adj_lt (by omega) (by omega)]; omega
theorem RimHole.adj_win {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) (s : ℕ)
    {x y : ℕ} (hx : x < n) (hy : y < n) :
    G.Adj (c (s + x)) (c (s + y)) ↔
      (x + 1 = y ∨ y + 1 = x ∨ (x + 1 = n ∧ y = 0) ∨ (y + 1 = n ∧ x = 0)) :=
  (h.shift s).adj_lt hx hy
theorem RimHole.inj_win {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) (s : ℕ)
    {x y : ℕ} (hx : x < n) (hy : y < n) (he : c (s + x) = c (s + y)) : x = y :=
  (h.shift s).inj_lt hx hy he
theorem modeq_iff_zmod {n a b : ℕ} : a % n = b % n ↔ ((a : ZMod n) = (b : ZMod n)) :=
  (ZMod.natCast_eq_natCast_iff' a b n).symm
theorem refl_cast {n : ℕ} (hn : 0 < n) (s a : ℕ) :
    (((s + (n - a % n) : ℕ)) : ZMod n) = (s : ZMod n) - (a : ZMod n) := by
  have hle : a % n ≤ n := (Nat.mod_lt a hn).le
  push_cast [Nat.cast_add, Nat.cast_sub hle]
  rw [ZMod.natCast_self, ZMod.natCast_mod]; ring
theorem RimHole.refl {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) (s : ℕ) :
    RimHole G (fun t => c (s + (n - t % n))) n := by
  have hn : 0 < n := by have := h.four; omega
  refine ⟨h.four, fun t => by simp, fun a b hab => ?_, fun a b => ?_⟩
  · have := h.inj _ _ hab
    rw [modeq_iff_zmod, refl_cast hn, refl_cast hn] at this
    rw [modeq_iff_zmod]
    exact (sub_right_inj.mp this)
  · rw [h.adj]
    rw [modeq_iff_zmod, modeq_iff_zmod, modeq_iff_zmod, modeq_iff_zmod, Nat.cast_succ,
      Nat.cast_succ, Nat.cast_succ, Nat.cast_succ, refl_cast hn, refl_cast hn]
    constructor <;> rintro (h1 | h1)
    · right; linear_combination h1
    · left; linear_combination h1
    · right; linear_combination h1
    · left; linear_combination h1
def rim (cl : List V) (d : V) (t : ℕ) : V := cl.getD (t % cl.length) d
theorem cyc_eq_rim {cl : List V} (hne : cl ≠ []) (d : V) (i t : ℕ) :
    cyc cl i t = some (rim cl d (i + t)) := by
  have hpos : 0 < cl.length := List.length_pos_iff.mpr hne
  unfold cyc rim
  rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos), List.getElem?_eq_getElem (Nat.mod_lt _ hpos)]
theorem rim_lt {cl : List V} (d : V) {t : ℕ} (ht : t < cl.length) :
    rim cl d t = cl[t]'ht := by
  unfold rim; rw [Nat.mod_eq_of_lt ht, List.getD_eq_getElem]
theorem rimHole_of_isHole {G : SimpleGraph V} {cl : List V} (h : IsHole G cl) (d : V) :
    RimHole G (rim cl d) cl.length := by
  obtain ⟨h4, hnd, hadj⟩ := h
  have hpos : 0 < cl.length := by omega
  refine ⟨h4, fun t => by simp [rim], fun a b hab => ?_, fun a b => ?_⟩
  · unfold rim at hab
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos), List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]
      at hab
    exact (List.Nodup.getElem_inj_iff hnd).mp hab
  · have := hadj ⟨a % cl.length, Nat.mod_lt _ hpos⟩ ⟨b % cl.length, Nat.mod_lt _ hpos⟩
    simp only [List.get_eq_getElem] at this
    unfold rim
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos), List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos),
      this, Nat.mod_add_mod, Nat.mod_add_mod]
theorem mem_iff_rim {cl : List V} (d : V) {v : V} :
    v ∈ cl ↔ ∃ t, t < cl.length ∧ rim cl d t = v := by
  constructor
  · intro hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact ⟨i, hi, rim_lt d hi⟩
  · rintro ⟨t, ht, rfl⟩
    rw [rim_lt d ht]; exact List.getElem_mem ht
theorem rim_mem {cl : List V} (hne : cl ≠ []) (d : V) (t : ℕ) : rim cl d t ∈ cl := by
  have hpos : 0 < cl.length := List.length_pos_iff.mpr hne
  unfold rim; rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]; exact List.getElem_mem _
theorem idxOf_rim [DecidableEq V] {cl : List V} (hnd : cl.Nodup) (d : V) {t : ℕ} (ht : t < cl.length) :
    cl.idxOf (rim cl d t) = t := by
  rw [rim_lt d ht]; exact List.Nodup.idxOf_getElem hnd t ht
theorem cyc_range_map (c : ℕ → V) (m i t : ℕ) (hm : 0 < m) :
    cyc ((List.range m).map c) i t = some (c ((i + t) % m)) := by
  unfold cyc
  simp only [List.length_map, List.length_range]
  rw [List.getElem?_map, List.getElem?_range (Nat.mod_lt _ hm)]
  rfl
theorem isHole_of_IHole {H : SimpleGraph V} {c : ℕ → V} {m : ℕ} (h : IHole H c m) :
    IsHole H ((List.range m).map c) := by
  unfold StrongPerfectGraph.Main.IsHole
  refine ⟨by simpa using h.four, ?_, ?_⟩
  · refine List.Nodup.map_on ?_ (List.nodup_range)
    intro x hx y hy hxy
    exact h.inj x y (List.mem_range.mp hx) (List.mem_range.mp hy) hxy
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range]
    rw [h.adj i j hi hj, succ_mod_eq' hi, succ_mod_eq' hj]
    split_ifs <;> omega
noncomputable def yf [Fintype V] (Y : Set V) : Finset V := by classical exact Y.toFinset
@[simp] theorem mem_yf [Fintype V] {Y : Set V} {v : V} : v ∈ yf Y ↔ v ∈ Y := by
  classical
  unfold yf; simp
theorem ac_of_conn {G : SimpleGraph V} [Fintype V] {Y : Set V}
    (hne : Y.Nonempty) (hY : IsConnectedSet Gᶜ Y) : AC G (yf Y) := by
  refine ⟨by obtain ⟨y, hy⟩ := hne; exact ⟨y, by simpa using hy⟩, fun a ha b hb => ?_⟩
  rw [mem_yf] at ha hb
  have hr := hY a ha b hb
  let f : Gᶜ.induce Y →g Hgraph Gᶜ (yf Y) :=
    { toFun := fun x => x.1
      map_rel' := by
        intro x y hxy
        exact ⟨hxy, by simpa using x.2, by simpa using y.2⟩ }
  exact hr.map f
theorem xc_iff {G : SimpleGraph V} [Fintype V] {Y : Set V} {v : V} :
    XC G (yf Y) v ↔ v ∉ Y ∧ IsCompleteTo G v Y := by
  unfold XC IsCompleteTo; simp
theorem xc_of {G : SimpleGraph V} [Fintype V] {Y : Set V} {v : V}
    (h1 : v ∉ Y) (h2 : IsCompleteTo G v Y) : XC G (yf Y) v := xc_iff.mpr ⟨h1, h2⟩
theorem ecnt_shift (G : SimpleGraph V) (X : Finset V) (c : ℕ → V) (s a b : ℕ) :
    ecnt G X (fun t => c (s + t)) a b = ecnt G X c (s + a) (s + b) := by
  unfold ecnt
  rw [show s + a = a + s by ring, show s + b = b + s by ring, ← Finset.sum_Ico_add']
  apply Finset.sum_congr rfl
  intro t _
  rw [Nat.add_comm t s, Nat.add_assoc]
theorem ecnt_per {G : SimpleGraph V} {X : Finset V} {c : ℕ → V} {n : ℕ}
    (hper : ∀ t, c (t + n) = c t) (a b : ℕ) : ecnt G X c (a + n) (b + n) = ecnt G X c a b := by
  unfold ecnt
  rw [← Finset.sum_Ico_add']
  apply Finset.sum_congr rfl
  intro t _
  rw [Nat.add_right_comm, hper, hper]
theorem ecnt_full {G : SimpleGraph V} {X : Finset V} {c : ℕ → V} {n : ℕ}
    (hper : ∀ t, c (t + n) = c t) (s : ℕ) : ecnt G X c s (s + n) = ecnt G X c 0 n := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : ecnt G X c s (s + n + 1) = ecnt G X c s (s + 1) + ecnt G X c (s + 1) (s + n + 1) :=
      ecnt_split G X c (by omega) (by omega)
    have h2 : ecnt G X c s (s + n + 1) = ecnt G X c s (s + n) + ecnt G X c (s + n) (s + n + 1) :=
      ecnt_split G X c (by omega) (by omega)
    have h3 : ecnt G X c (s + n) (s + n + 1) = ecnt G X c s (s + 1) := by
      have := ecnt_per (G := G) (X := X) hper s (s + 1)
      rw [show s + 1 + n = s + n + 1 by omega] at this; exact this
    rw [show s + 1 + n = s + n + 1 by omega]
    omega
theorem ecnt_le_len (G : SimpleGraph V) (X : Finset V) (c : ℕ → V) (a b : ℕ) :
    ecnt G X c a b ≤ b - a := by
  unfold ecnt
  calc _ ≤ ∑ t ∈ Finset.Ico a b, 1 := Finset.sum_le_sum (fun t _ => by split_ifs <;> omega)
    _ = b - a := by simp
section parity
variable {G : SimpleGraph V} {X : Finset V} {c : ℕ → V} {n : ℕ}
theorem h23 (hG : IsBerge G) (hX : AC G X) (hc : RimHole G c n) (hcX : ∀ t, c t ∉ X) :
    ∀ d a, d + 2 ≤ n → XC G X (c a) → XC G X (c (a + d)) →
      (∃ e, d < e ∧ e < n ∧ XC G X (c (a + e))) → ecnt G X c a (a + d) % 2 = d % 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a hd ha hb ⟨e, he1, he2, he3⟩
    by_cases hm : ∃ m, 0 < m ∧ m < d ∧ XC G X (c (a + m))
    · obtain ⟨m, hm0, hmd, hmX⟩ := hm
      have e1 := ih m hmd a (by omega) ha hmX ⟨e, by omega, he2, he3⟩
      have e2 := ih (d - m) (by omega) (a + m) (by omega) hmX
        (by rw [show a + m + (d - m) = a + d by omega]; exact hb)
        ⟨e - m, by omega, by omega, by rw [show a + m + (e - m) = a + e by omega]; exact he3⟩
      rw [ecnt_split G X c (show a ≤ a + m by omega) (show a + m ≤ a + d by omega)]
      rw [show a + m + (d - m) = a + d by omega] at e2
      omega
    · push Not at hm
      rcases Nat.lt_or_ge d 2 with hd2 | hd2
      · interval_cases d
        · simp [ecnt]
        · rw [ecnt_one G X c ⟨ha, hb⟩]
      · have hz : ecnt G X c a (a + d) = 0 := by
          apply ecnt_zero
          intro t ht1 ht2 hh
          by_cases hta : t = a
          · subst hta; exact hm 1 (by omega) (by omega) hh.2
          · exact hm (t - a) (by omega) (by omega) (by rw [show a + (t - a) = t by omega]; exact hh.1)
        rw [hz]
        by_contra hodd
        have hodd' : Odd d := by rw [Nat.odd_iff]; omega
        have hp : IP G (fun t => c (a + t)) d := (hc.shift a).ip hd
        have hout := wonderful hG hX d (fun t => c (a + t)) hp hodd' (fun t _ => hcX _) ha hb
        have hno : ¬ ∃ i, i < d ∧ XC G X (c (a + i)) ∧ XC G X (c (a + (i + 1))) := by
          rintro ⟨i, hi, h1, h2⟩
          by_cases hi0 : i = 0
          · subst hi0; exact hm 1 (by omega) (by omega) h2
          · exact hm i (by omega) hi h1
        obtain ⟨u, hu1, hu2, hu3⟩ := cor21 hG hp hodd' (fun t _ => hcX _) hno hout he3
        rw [hc.adj_win a he2 (by omega)] at hu3
        omega
theorem total_even (hG : IsBerge G) (hX : AC G X) (hc : RimHole G c n) (hcX : ∀ t, c t ∉ X)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (hij1 : (i + 1) % n ≠ j)
    (hji1 : i ≠ (j + 1) % n) (hci : XC G X (c i)) (hci1 : XC G X (c (i + 1)))
    (hcj : XC G X (c j)) (hcj1 : XC G X (c (j + 1))) (s : ℕ) :
    ecnt G X c s (s + n) % 2 = 0 := by
  rw [ecnt_full hc.per s, ← ecnt_full (X := X) (G := G) hc.per i]
  have hn4 := hc.four
  set j' := (j + n - i) % n with hj'
  have hj'n : j' < n := Nat.mod_lt _ (by omega)
  have hmod : (i + j') % n = j % n := by
    rw [hj', Nat.add_mod_mod, show i + (j + n - i) = j + n by omega, Nat.add_mod_right]
  have hcj' : c (i + j') = c j := by rw [← hc.mod (i + j'), hmod, hc.mod]
  have hcj1' : c (i + (j' + 1)) = c (j + 1) := by
    rw [← hc.mod (i + (j' + 1)), ← Nat.add_assoc, Nat.add_mod, hmod, ← Nat.add_mod, hc.mod]
  have h2 : 2 ≤ j' := by
    by_contra hlt
    interval_cases j'
    · apply hij
      have := hmod
      rw [Nat.add_zero, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this; exact this
    · apply hij1
      have := hmod
      rw [Nat.mod_eq_of_lt hj] at this; exact this
  have h3 : j' + 2 ≤ n := by
    by_contra hlt
    have hj'e : j' = n - 1 := by omega
    apply hji1
    have := hc.inj _ _ hcj1'
    rw [hj'e, show i + (n - 1 + 1) = i + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi] at this
    exact this
  have hXj : XC G X (c (i + j')) := hcj' ▸ hcj
  have hXj1 : XC G X (c (i + (j' + 1))) := hcj1' ▸ hcj1
  have e1 := h23 hG hX hc hcX j' i h3 hci hXj ⟨j' + 1, by omega, by omega, hXj1⟩
  have e2 := h23 hG hX hc hcX (n - j') (i + j') (by omega) hXj
    (by rw [show i + j' + (n - j') = i + n by omega, hc.per]; exact hci)
    ⟨n - j' + 1, by omega, by omega,
      by rw [show i + j' + (n - j' + 1) = (i + 1) + n by omega, hc.per]; exact hci1⟩
  rw [ecnt_split G X c (show i ≤ i + j' by omega) (show i + j' ≤ i + n by omega)]
  rw [show i + j' + (n - j') = i + n by omega] at e2
  have hev : Even n := hc.ihole.even hG.1
  rw [Nat.even_iff] at hev
  omega
end parity
theorem rec_iff {G : SimpleGraph V} {cl : List V} (hne : cl ≠ []) (d : V) (Y : Set V) (k : ℕ) :
    RimEdgeComplete G cl Y k ↔
      IsCompleteTo G (rim cl d k) Y ∧ IsCompleteTo G (rim cl d (k + 1)) Y := by
  unfold RimEdgeComplete
  constructor
  · intro h
    exact ⟨h 0 (by omega) _ (by rw [cyc_eq_rim hne d, Nat.add_zero]), h 1 le_rfl _ (by rw [cyc_eq_rim hne d])⟩
  · rintro ⟨h0, h1⟩ t ht u hu
    rw [cyc_eq_rim hne d] at hu
    cases hu
    interval_cases t
    · simpa using h0
    · exact h1
theorem rec_iff_xc {G : SimpleGraph V} [Fintype V] {cl : List V} (hne : cl ≠ []) (d : V)
    {Y : Set V} (hY : ∀ v ∈ cl, v ∉ Y) (k : ℕ) :
    RimEdgeComplete G cl Y k ↔
      XC G (yf Y) (rim cl d k) ∧ XC G (yf Y) (rim cl d (k + 1)) := by
  rw [rec_iff hne d, xc_iff, xc_iff]
  have h1 := hY _ (rim_mem hne d k)
  have h2 := hY _ (rim_mem hne d (k + 1))
  tauto
theorem arcCount_eq {G : SimpleGraph V} [Fintype V] {cl : List V} (hne : cl ≠ []) (d : V)
    {Y : Set V} (hY : ∀ v ∈ cl, v ∉ Y) (i dd : ℕ) :
    arcCount G cl Y i dd = ecnt G (yf Y) (rim cl d) i (i + dd) := by
  classical
  unfold arcCount ecnt
  rw [Finset.card_filter, Finset.sum_Ico_eq_sum_range, show i + dd - i = dd by omega]
  apply Finset.sum_congr rfl
  intro t _
  have := rec_iff_xc (G := G) hne d hY (i + t)
  by_cases h : RimEdgeComplete G cl Y (i + t)
  · rw [if_pos h, if_pos (this.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]
section wheel
variable {G : SimpleGraph V} [Fintype V] {cl : List V} {Y : Set V}
theorem wh_ne_nil (hW : IsWheel G cl Y) : cl ≠ [] := by
  intro h; have := hW.2.1; simp [h] at this
theorem wh_rimHole (hW : IsWheel G cl Y) (d : V) : RimHole G (rim cl d) cl.length :=
  rimHole_of_isHole hW.1 d
theorem wh_ac (hW : IsWheel G cl Y) : AC G (yf Y) := ac_of_conn hW.2.2.1 hW.2.2.2.1
theorem wh_notX (hW : IsWheel G cl Y) (d : V) (t : ℕ) : rim cl d t ∉ yf Y := by
  rw [mem_yf]; exact hW.2.2.2.2.1 _ (rim_mem (wh_ne_nil hW) d t)
theorem wh_total_even (hG : IsBerge G) (hW : IsWheel G cl Y) (d : V) (s : ℕ) :
    ecnt G (yf Y) (rim cl d) s (s + cl.length) % 2 = 0 := by
  obtain ⟨h1, h6, hYn, hYc, hYd, i, j, hi, hj, hij, hij1, hji1, hri, hrj⟩ := hW
  have hne : cl ≠ [] := by intro h; simp [h] at h6
  rw [rec_iff_xc hne d hYd] at hri hrj
  exact total_even hG (ac_of_conn hYn hYc) (rimHole_of_isHole h1 d)
    (fun t => by rw [mem_yf]; exact hYd _ (rim_mem hne d t)) hi hj hij hij1 hji1
    hri.1 hri.2 hrj.1 hrj.2 s
theorem wh_swp_iff [DecidableEq V] (hG : IsBerge G) (hW : IsWheel G cl Y) (d : V) {x y : ℕ}
    (hx : x < cl.length) (hy : y < cl.length) :
    SameWheelParity G cl Y (rim cl d x) (rim cl d y) ↔
      ecnt G (yf Y) (rim cl d) 0 x % 2 = ecnt G (yf Y) (rim cl d) 0 y % 2 := by
  have hne := wh_ne_nil hW
  have hnd := hW.1.2.1
  have hYd := hW.2.2.2.2.1
  have hc := wh_rimHole hW d
  unfold SameWheelParity
  rw [idxOf_rim hnd d hx, idxOf_rim hnd d hy, arcCount_eq hne d hYd, arcCount_eq hne d hYd]
  have htot := wh_total_even hG hW d 0
  simp only [Nat.zero_add] at htot
  generalize hn : cl.length = n at *
  have key : ∀ a b, a < n → b < n → a ≤ b →
      ((Even (ecnt G (yf Y) (rim cl d) a (a + (b + n - a) % n)) ∨
        Even (ecnt G (yf Y) (rim cl d) b (b + (a + n - b) % n))) ↔
      ecnt G (yf Y) (rim cl d) 0 a % 2 = ecnt G (yf Y) (rim cl d) 0 b % 2) := by
    intro a b ha hb hab
    rcases Nat.eq_or_lt_of_le hab with h | h
    · subst h; simp [ecnt]
    · rw [show b + n - a = (b - a) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (show a + n - b < n by omega), show a + (b - a) = b by omega,
        show b + (a + n - b) = a + n by omega]
      have e1 := ecnt_split G (yf Y) (rim cl d) (Nat.zero_le a) h.le
      have e2 := ecnt_split G (yf Y) (rim cl d) h.le (show b ≤ n by omega)
      have e3 := ecnt_split G (yf Y) (rim cl d) (show b ≤ n by omega) (show n ≤ a + n by omega)
      have e4 := ecnt_split G (yf Y) (rim cl d) (Nat.zero_le b) (show b ≤ n by omega)
      have e5 := ecnt_per (G := G) (X := yf Y) hc.per 0 a
      rw [Nat.zero_add] at e5
      simp only [Nat.even_iff]
      omega
  rcases le_total x y with hxy | hxy
  · exact key x y hx hy hxy
  · rw [or_comm, eq_comm]; exact key y x hy hx hxy
end wheel
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem rim_mod (L : List V) (d : V) (t : ℕ) : rim L d (t % L.length) = rim L d t := by
  unfold rim; rw [Nat.mod_mod]
theorem rim_add_mod (L : List V) (d : V) (a t : ℕ) :
    rim L d (a % L.length + t) = rim L d (a + t) := by
  unfold rim; rw [Nat.mod_add_mod]
theorem rim_per (L : List V) (d : V) (t : ℕ) : rim L d (t + L.length) = rim L d t := by
  unfold rim; rw [Nat.add_mod_right]
theorem conn_insert {H : SimpleGraph V} {Y : Set V} (hY : IsConnectedSet H Y) {y0 v : V}
    (hy0 : y0 ∈ Y) (hadj : H.Adj v y0) : IsConnectedSet H (insert v Y) := by
  have hsub : Y ⊆ insert v Y := Set.subset_insert v Y
  let f : H.induce Y →g H.induce (insert v Y) :=
    { toFun := fun x => ⟨x.1, hsub x.2⟩
      map_rel' := fun h => h }
  have hv : ∀ a (ha : a ∈ Y), (H.induce (insert v Y)).Reachable ⟨v, Set.mem_insert v Y⟩
      ⟨a, hsub ha⟩ := by
    intro a ha
    have h1 : (H.induce (insert v Y)).Adj ⟨v, Set.mem_insert v Y⟩ ⟨y0, hsub hy0⟩ := hadj
    exact h1.reachable.trans ((hY y0 hy0 a ha).map f)
  intro a ha b hb
  rcases Set.mem_insert_iff.mp ha with rfl | ha'
  · rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · rfl
    · exact hv b hb'
  · rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · exact (hv a ha').symm
    · exact (hY a ha' b hb').map f
theorem isWheel_of_odd {G : SimpleGraph V} {cl : List V} {Y : Set V} (h : IsOddWheel G cl Y) :
    IsWheel G cl Y := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨i, j, hi, hj, a, b, c', _, e, f⟩, _⟩ := h
  exact ⟨h1, h2, h3, h4, h5, i, j, hi, hj, a, b, c', e, f⟩
theorem odd_seg_of {G : SimpleGraph V} {cl : List V} {Y : Set V} (h : IsOddWheel G cl Y) (d : V) :
    ∃ s k, s < cl.length ∧ Odd k ∧ k + 2 ≤ cl.length ∧
      (∀ t, t ≤ k → IsCompleteTo G (rim cl d (s + t)) Y) ∧
      ¬ IsCompleteTo G (rim cl d (s + cl.length - 1)) Y ∧
      ¬ IsCompleteTo G (rim cl d (s + k + 1)) Y := by
  have hne : cl ≠ [] := by intro h'; have := h.2.1; simp [h'] at this
  obtain ⟨_, _, _, _, _, _, s, k, hs, hk, hkn, hseg, hpre, hpost⟩ := h
  refine ⟨s, k, hs, hk, hkn, fun t ht => hseg t ht _ (cyc_eq_rim hne d s t), fun hc => hpre _
    (by rw [cyc_eq_rim hne d, Nat.add_sub_assoc (by omega)]) hc, fun hc => hpost _
    (by rw [cyc_eq_rim hne d, Nat.add_assoc]) hc⟩
theorem disj_mod {n i j : ℕ} (hi : i < n) (hij : i + 2 ≤ j) (hji : j + 2 ≤ i + n) :
    j % n < n ∧ i ≠ j % n ∧ (i + 1) % n ≠ j % n ∧ i ≠ (j % n + 1) % n ∧
      (i + 1) % n ≠ (j % n + 1) % n := by
  have hn : 0 < n := by omega
  rcases Nat.lt_or_ge j n with hjn | hjn
  · rw [Nat.mod_eq_of_lt hjn]
    refine ⟨hjn, by omega, ?_, ?_, ?_⟩ <;> (try rw [succ_mod_eq' hi]) <;>
      (try rw [succ_mod_eq' hjn]) <;> split_ifs <;> omega
  · have hj' : j % n = j - n := by
      rw [show j = (j - n) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hj']
    have hjl : j - n < n := by omega
    refine ⟨hjl, by omega, ?_, ?_, ?_⟩ <;> (try rw [succ_mod_eq' hi]) <;>
      (try rw [succ_mod_eq' hjl]) <;> split_ifs <;> omega
theorem isOddWheel_mk {G : SimpleGraph V} {L : List V} {Y : Set V} (hL : IsHole G L)
    (h6 : 6 ≤ L.length) (hYn : Y.Nonempty) (hYc : IsConnectedSet Gᶜ Y) (hYd : ∀ x ∈ L, x ∉ Y)
    (d : V) (i j : ℕ) (hi : i < L.length) (hij : i + 2 ≤ j) (hji : j + 2 ≤ i + L.length)
    (hci : IsCompleteTo G (rim L d i) Y) (hci1 : IsCompleteTo G (rim L d (i + 1)) Y)
    (hcj : IsCompleteTo G (rim L d j) Y) (hcj1 : IsCompleteTo G (rim L d (j + 1)) Y)
    (s k : ℕ) (hk : Odd k) (hkn : k + 2 ≤ L.length)
    (hseg : ∀ t, t ≤ k → IsCompleteTo G (rim L d (s + t)) Y)
    (hpre : ¬ IsCompleteTo G (rim L d (s + L.length - 1)) Y)
    (hpost : ¬ IsCompleteTo G (rim L d (s + k + 1)) Y) : IsOddWheel G L Y := by
  have hne : L ≠ [] := by intro h'; simp [h'] at h6
  have hpos : 0 < L.length := by omega
  obtain ⟨hjl, d1, d2, d3, d4⟩ := disj_mod hi hij hji
  refine ⟨hL, h6, hYn, hYc, hYd, ⟨i, j % L.length, hi, hjl, d1, d2, d3, d4, ?_, ?_⟩,
    ⟨s % L.length, k, Nat.mod_lt _ hpos, hk, hkn, ?_, ?_, ?_⟩⟩
  · intro t ht x hx
    rw [cyc_eq_rim hne d] at hx; cases hx
    interval_cases t
    · simpa using hci
    · exact hci1
  · intro t ht x hx
    rw [cyc_eq_rim hne d, rim_add_mod] at hx; cases hx
    interval_cases t
    · simpa using hcj
    · exact hcj1
  · intro t ht x hx
    rw [cyc_eq_rim hne d, rim_add_mod] at hx; cases hx
    exact hseg t ht
  · intro x hx hc
    rw [cyc_eq_rim hne d, rim_add_mod] at hx; cases hx
    exact hpre (by rw [Nat.add_sub_assoc (by omega)]; exact hc)
  · intro x hx hc
    rw [cyc_eq_rim hne d, rim_add_mod] at hx; cases hx
    exact hpost (by rw [Nat.add_assoc]; exact hc)
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
section comb
variable {G : SimpleGraph V} {X : Finset V} {c : ℕ → V}
theorem ecnt_run (s t : ℕ) (hst : s ≤ t) (h : ∀ r, s ≤ r → r ≤ t → XC G X (c r)) :
    ecnt G X c s t = t - s := by
  unfold ecnt
  rw [Finset.sum_congr rfl (g := fun _ => 1)]
  · simp
  · intro r hr
    rw [Finset.mem_Ico] at hr
    rw [if_pos ⟨h r hr.1 (by omega), h (r + 1) (by omega) (by omega)⟩]
theorem per_mod {n : ℕ} (hper : ∀ t, c (t + n) = c t) (t : ℕ) : c (t % n) = c t := by
  conv_rhs => rw [← Nat.mod_add_div t n]
  induction t / n with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
theorem run_parity : ∀ (m a b : ℕ), b - a = m → a ≤ b → ¬ XC G X (c a) → ¬ XC G X (c b) →
    (∀ s t, a < s → s ≤ t → t < b → (∀ r, s ≤ r → r ≤ t → XC G X (c r)) →
      ¬ XC G X (c (s - 1)) → ¬ XC G X (c (t + 1)) → Even (t - s)) →
    Even (ecnt G X c a b) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a b hm hab ha hb H
    by_cases hex : ∃ r, a < r ∧ r < b ∧ XC G X (c r)
    · obtain ⟨s, ⟨hs1, hs2, hs3⟩, hmin⟩ : ∃ s, (a < s ∧ s < b ∧ XC G X (c s)) ∧
          ∀ r, a < r → r < s → ¬ XC G X (c r) :=
        ⟨Nat.find hex, Nat.find_spec hex, fun r h1 h2 hr => Nat.find_min hex h2 ⟨h1, by
          have := Nat.find_spec hex; omega, hr⟩⟩
      have hex2 : ∃ e, s < e ∧ ¬ XC G X (c e) := ⟨b, hs2, hb⟩
      obtain ⟨e, ⟨he1, he2⟩, hemin, heb⟩ : ∃ e, (s < e ∧ ¬ XC G X (c e)) ∧
          (∀ r, s < r → r < e → XC G X (c r)) ∧ e ≤ b :=
        ⟨Nat.find hex2, Nat.find_spec hex2, fun r h1 h2 => by
          by_contra hr; exact Nat.find_min hex2 h2 ⟨h1, hr⟩, Nat.find_min' hex2 ⟨hs2, hb⟩⟩
      obtain ⟨t, rfl⟩ : ∃ t, e = t + 1 := ⟨e - 1, by omega⟩
      have hrun : ∀ r, s ≤ r → r ≤ t → XC G X (c r) := by
        intro r h1 h2
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · subst h; exact hs3
        · exact hemin r h (by omega)
      have hev := H s t hs1 (by omega) (by omega) hrun
        (by
          rcases Nat.eq_or_lt_of_le (show a ≤ s - 1 by omega) with h | h
          · rw [← h]; exact ha
          · exact hmin _ h (by omega)) he2
      have e1 := ecnt_split G X c (show a ≤ s by omega) (show s ≤ t by omega)
      have e2 := ecnt_split G X c (show a ≤ t by omega) (show t ≤ t + 1 by omega)
      have e3 := ecnt_split G X c (show a ≤ t + 1 by omega) (show t + 1 ≤ b by omega)
      have z1 : ecnt G X c a s = 0 := by
        apply ecnt_zero; intro r h1 h2 hh
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · subst h; exact ha hh.1
        · exact hmin r h h2 hh.1
      have z2 : ecnt G X c t (t + 1) = 0 := by
        apply ecnt_zero; intro r h1 h2 hh
        have : r = t := by omega
        subst this; exact he2 hh.2
      have r1 := ecnt_run (G := G) (X := X) (c := c) s t (by omega) hrun
      have ih' := ih (b - (t + 1)) (by omega) (t + 1) b rfl (by omega) he2 hb
        (fun s' t' h1 h2 h3 h4 h5 h6 => H s' t' (by omega) h2 h3 h4 h5 h6)
      rw [e3, e2, e1, z1, z2, r1]
      rcases hev with ⟨x, hx⟩
      rcases ih' with ⟨y, hy⟩
      exact ⟨x + y, by omega⟩
    · push Not at hex
      have : ecnt G X c a b = 0 := by
        apply ecnt_zero; intro r h1 h2 hh
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · subst h; exact ha hh.1
        · exact hex r h h2 hh.1
      rw [this]; exact ⟨0, rfl⟩
end comb
section scan
variable {G : SimpleGraph V} {X Yf : Finset V} {c : ℕ → V} {v : V} {n : ℕ}
theorem prev_nb (hper : ∀ t, c (t + n) = c t) (hn : 0 < n) (hNb0 : ∃ x0, G.Adj v (c x0))
    (b : ℕ) (hb : n ≤ b) :
    ∃ p, p ≤ b ∧ b < p + n ∧ G.Adj v (c p) ∧ ∀ r, p < r → r ≤ b → ¬ G.Adj v (c r) := by
  classical
  obtain ⟨x0, hx0⟩ := hNb0
  have hex : ∃ j, j < n ∧ G.Adj v (c (b - j)) := by
    refine ⟨(b + n - x0 % n) % n, Nat.mod_lt _ hn, ?_⟩
    have hx := Nat.mod_lt x0 hn
    have hjl := Nat.mod_lt (b + n - x0 % n) hn
    have : (b - (b + n - x0 % n) % n) % n = x0 % n := by
      have h1 : (b - (b + n - x0 % n) % n) + (b + n - x0 % n) % n = b := by omega
      have h2 := Nat.mod_add_div (b + n - x0 % n) n
      have key : ((b - (b + n - x0 % n) % n : ℕ) : ZMod n) = ((x0 % n : ℕ) : ZMod n) := by
        have e1 : ((b - (b + n - x0 % n) % n : ℕ) : ZMod n) =
            (b : ZMod n) - (((b + n - x0 % n) % n : ℕ) : ZMod n) := by
          rw [Nat.cast_sub (by omega)]
        rw [e1, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]
        ring
      rw [ZMod.natCast_eq_natCast_iff'] at key
      rw [key, Nat.mod_mod]
    rw [← per_mod hper, this, per_mod hper]; exact hx0
  refine ⟨b - Nat.find hex, by omega, ?_, (Nat.find_spec hex).2, ?_⟩
  · have := (Nat.find_spec hex).1; omega
  · intro r h1 h2 hr
    have := Nat.find_min hex (show b - r < Nat.find hex by omega)
    exact this ⟨by have := (Nat.find_spec hex).1; omega, by rw [show b - (b - r) = r by omega]; exact hr⟩
theorem next_nb (hnext : ∀ p, G.Adj v (c p) → ∃ r, p < r ∧ r + 2 ≤ p + n ∧ G.Adj v (c r))
    (p : ℕ) (hp : G.Adj v (c p)) :
    ∃ q, p < q ∧ q + 2 ≤ p + n ∧ G.Adj v (c q) ∧ ∀ r, p < r → r < q → ¬ G.Adj v (c r) := by
  classical
  obtain ⟨r0, h1, h2, h3⟩ := hnext p hp
  have hex : ∃ j, G.Adj v (c (p + 1 + j)) := ⟨r0 - p - 1, by rw [show p + 1 + (r0 - p - 1) = r0 by omega]; exact h3⟩
  have hle : Nat.find hex ≤ r0 - p - 1 :=
    Nat.find_min' hex (by rw [show p + 1 + (r0 - p - 1) = r0 by omega]; exact h3)
  refine ⟨p + 1 + Nat.find hex, by omega, by omega, Nat.find_spec hex, ?_⟩
  intro r hr1 hr2 hr
  exact Nat.find_min hex (show r - p - 1 < Nat.find hex by omega)
    (by rw [show p + 1 + (r - p - 1) = r by omega]; exact hr)
theorem scan (hper : ∀ t, c (t + n) = c t) (hn : 0 < n)
    (hXc : ∀ r, XC G X (c r) ↔ XC G Yf (c r) ∧ G.Adj v (c r))
    (hNb0 : ∃ x0, G.Adj v (c x0))
    (hnext : ∀ p, G.Adj v (c p) → ∃ r, p < r ∧ r + 2 ≤ p + n ∧ G.Adj v (c r))
    (hA : ∀ p q s t, p ≤ s → s ≤ t → t ≤ q → p + 2 ≤ q → q + 2 ≤ p + n → G.Adj v (c p) →
      G.Adj v (c q) → (∀ r, p < r → r < q → ¬ G.Adj v (c r)) →
      (∀ r, s ≤ r → r ≤ t → XC G Yf (c r)) → (s = p ∨ ¬ XC G Yf (c (s - 1))) →
      (t = q ∨ ¬ XC G Yf (c (t + 1))) → Even (t - s))
    (a k : ℕ) (han : n ≤ a) (hS : ∀ r, a ≤ r → r ≤ a + k → XC G Yf (c r))
    (hpre : ¬ XC G Yf (c (a - 1))) (hpost : ¬ XC G Yf (c (a + k + 1))) :
    ecnt G X c a (a + k) % 2 = k % 2 := by
  classical
  suffices H : ∀ m b, a + k - b = m → a ≤ b → b ≤ a + k → (b = a ∨ G.Adj v (c b)) →
      ecnt G X c b (a + k) % 2 = (a + k - b) % 2 by
    have := H k a (by omega) le_rfl (by omega) (Or.inl rfl)
    rwa [show a + k - a = k by omega] at this
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro b hm hab hbk hbn
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · have : b = a + k := by omega
      subst this; simp [ecnt]
    obtain ⟨p, hpb, hbp, hpN, hpmax⟩ : ∃ p, p ≤ b ∧ b < p + n ∧ G.Adj v (c p) ∧
        ∀ r, p < r → r ≤ b → ¬ G.Adj v (c r) := by
      by_cases hNb : G.Adj v (c b)
      · exact ⟨b, le_rfl, by omega, hNb, fun r h1 h2 => absurd h2 (by omega)⟩
      · exact prev_nb hper hn hNb0 b (by omega)
    obtain ⟨q, hpq, hqn, hqN, hqmin⟩ := next_nb hnext p hpN
    have hpre' : b = p ∨ ¬ XC G Yf (c (b - 1)) := by
      rcases hbn with h | h
      · subst h; exact Or.inr hpre
      · left; by_contra hne; exact hpmax b (by omega) le_rfl h
    by_cases hqk : q ≤ a + k
    · 
      have hbq : b < q := by
        by_contra hh
        exact hpmax q hpq (by omega) hqN
      by_cases hedge : q = b + 1 ∧ G.Adj v (c b)
      · obtain ⟨rfl, hNb⟩ := hedge
        have h1 : ecnt G X c b (b + 1) = 1 :=
          ecnt_one G X c ⟨(hXc b).mpr ⟨hS b hab (by omega), hNb⟩,
            (hXc (b + 1)).mpr ⟨hS (b + 1) (by omega) hqk, hqN⟩⟩
        have ih' := ih (a + k - (b + 1)) (by omega) (b + 1) rfl (by omega) hqk (Or.inr hqN)
        rw [ecnt_split G X c (show b ≤ b + 1 by omega) hqk, h1]
        omega
      · have hp2 : p + 2 ≤ q := by
          by_contra hh
          have hq1 : q = p + 1 := by omega
          have hbp' : b = p := by omega
          subst hbp'
          exact hedge ⟨hq1, hpN⟩
        have hev := hA p q b q hpb hbq.le le_rfl hp2 hqn hpN hqN hqmin
          (fun r h1 h2 => hS r (by omega) (by omega)) hpre' (Or.inl rfl)
        have z : ecnt G X c b q = 0 := by
          apply ecnt_zero; intro r h1 h2 hh
          have hN1 := ((hXc (r + 1)).mp hh.2).2
          have hN0 := ((hXc r).mp hh.1).2
          by_cases hr : r + 1 < q
          · exact hqmin (r + 1) (by omega) hr hN1
          · have : r + 1 = q := by omega
            by_cases hrb : r = b
            · subst hrb; exact hedge ⟨this.symm, hN0⟩
            · exact (hqmin r (by omega) (by omega)) hN0
        have ih' := ih (a + k - q) (by omega) q rfl (by omega) hqk (Or.inr hqN)
        rw [ecnt_split G X c hbq.le hqk, z]
        rcases hev with ⟨x, hx⟩
        omega
    · 
      have hp2 : p + 2 ≤ q := by omega
      have hev := hA p q b (a + k) hpb hbk (by omega) hp2 hqn hpN hqN hqmin
        (fun r h1 h2 => hS r (by omega) h2) hpre' (Or.inr hpost)
      have z : ecnt G X c b (a + k) = 0 := by
        apply ecnt_zero; intro r h1 h2 hh
        have hN1 := ((hXc (r + 1)).mp hh.2).2
        exact hqmin (r + 1) (by omega) (by omega) hN1
      rw [z]
      rcases hev with ⟨x, hx⟩
      omega
end scan
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem rim_range_map (h : ℕ → V) (m : ℕ) (d : V) (t : ℕ) (hm : 0 < m) :
    rim ((List.range m).map h) d t = h (t % m) := by
  unfold rim
  simp only [List.length_map, List.length_range]
  rw [List.getD_eq_getElem _ _ (by simp; exact Nat.mod_lt _ hm)]
  simp
theorem getElem?_range_map (h : ℕ → V) (m i : ℕ) (x : V)
    (hx : ((List.range m).map h)[i]? = some x) : i < m ∧ h i = x := by
  rw [List.getElem?_map] at hx
  by_cases hi : i < m
  · rw [List.getElem?_range hi] at hx
    simp at hx; exact ⟨hi, hx⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at hx; simp at hx
theorem getElem?_range_map_of_lt (h : ℕ → V) (m i : ℕ) (hi : i < m) :
    ((List.range m).map h)[i]? = some (h i) := by
  rw [List.getElem?_map, List.getElem?_range hi]; rfl
theorem sub_mod_eq {n p q : ℕ} (hpq : p ≤ q) (hq : q < p + n) :
    (q % n + n - p % n) % n = q - p := by
  have hn : 0 < n := by omega
  have h1 : (((q % n + n - p % n : ℕ)) : ZMod n) = ((q - p : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by have := Nat.mod_lt p hn; omega), Nat.cast_sub hpq, Nat.cast_add,
      ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_self]
    ring
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rw [h1, Nat.mod_eq_of_lt (by omega)]
theorem ecnt_congr {G : SimpleGraph V} {X : Finset V} {f g : ℕ → V} {a b : ℕ}
    (h : ∀ r, a ≤ r → r ≤ b → f r = g r) : ecnt G X f a b = ecnt G X g a b := by
  unfold ecnt
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_Ico] at hr
  rw [h r hr.1 (by omega), h (r + 1) (by omega) (by omega)]
theorem rot_idx {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (hc : RimHole G c n) (s t : ℕ) :
    (t + n - s % n) % n < n ∧ c (s + (t + n - s % n) % n) = c t := by
  have hn : 0 < n := by have := hc.four; omega
  refine ⟨Nat.mod_lt _ hn, ?_⟩
  rw [← hc.mod (s + _), ← hc.mod t]
  congr 1
  have : (((s + (t + n - s % n) % n : ℕ)) : ZMod n) = (t : ZMod n) := by
    rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (by have := Nat.mod_lt s hn; omega),
      Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_self]
    ring
  rwa [ZMod.natCast_eq_natCast_iff'] at this
section wheelpot
variable {G : SimpleGraph V} [Fintype V] {cl : List V} {Y : Set V}
theorem pot_mod (hG : IsBerge G) (hW : IsWheel G cl Y) (d : V) (t : ℕ) :
    ecnt G (yf Y) (rim cl d) 0 t % 2 = ecnt G (yf Y) (rim cl d) 0 (t % cl.length) % 2 := by
  conv_lhs => rw [← Nat.mod_add_div t cl.length]
  induction t / cl.length with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    have := ecnt_split G (yf Y) (rim cl d) (Nat.zero_le (t % cl.length + cl.length * k))
      (show t % cl.length + cl.length * k ≤ t % cl.length + cl.length * k + cl.length by omega)
    have h2 := wh_total_even hG hW d (t % cl.length + cl.length * k)
    omega
theorem swp_iff' [DecidableEq V] (hG : IsBerge G) (hW : IsWheel G cl Y) (d : V) (x y : ℕ) :
    SameWheelParity G cl Y (rim cl d x) (rim cl d y) ↔
      ecnt G (yf Y) (rim cl d) 0 x % 2 = ecnt G (yf Y) (rim cl d) 0 y % 2 := by
  have hpos : 0 < cl.length := by have := hW.2.1; omega
  rw [← rim_mod cl d x, ← rim_mod cl d y, wh_swp_iff hG hW d (Nat.mod_lt _ hpos)
    (Nat.mod_lt _ hpos), ← pot_mod hG hW d, ← pot_mod hG hW d]
theorem swp_iff_arc [DecidableEq V] (hG : IsBerge G) (hW : IsWheel G cl Y) (d : V) {x y : ℕ}
    (hxy : x ≤ y) :
    SameWheelParity G cl Y (rim cl d x) (rim cl d y) ↔
      ecnt G (yf Y) (rim cl d) x y % 2 = 0 := by
  rw [swp_iff' hG hW d, ecnt_split G (yf Y) (rim cl d) (Nat.zero_le x) hxy]
  omega
end wheelpot
theorem hnext_of {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (hc : RimHole G c n) {v : V}
    {x y : ℕ} (hvx : G.Adj v (c x)) (hvy : G.Adj v (c y)) (hxy : c x ≠ c y)
    (hn : ¬ G.Adj (c x) (c y)) :
    ∀ p, G.Adj v (c p) → ∃ r, p < r ∧ r + 2 ≤ p + n ∧ G.Adj v (c r) := by
  intro p hp
  have hn4 := hc.four
  obtain ⟨hx1, hx2⟩ := rot_idx hc p x
  obtain ⟨hy1, hy2⟩ := rot_idx hc p y
  set dx := (x + n - p % n) % n
  set dy := (y + n - p % n) % n
  by_cases h1 : 1 ≤ dx ∧ dx + 2 ≤ n
  · exact ⟨p + dx, by omega, by omega, by rw [hx2]; exact hvx⟩
  by_cases h2 : 1 ≤ dy ∧ dy + 2 ≤ n
  · exact ⟨p + dy, by omega, by omega, by rw [hy2]; exact hvy⟩
  exfalso
  have hne : dx ≠ dy := fun h => hxy (by rw [← hx2, ← hy2, h])
  have hadj := (hc.adj_win p hx1 hy1)
  rw [hx2, hy2] at hadj
  exact hn (hadj.mpr (by omega))
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem succ_mod_iff' {m a b : ℕ} (hm : 0 < m) :
    (a + 1) % m = b % m ↔ (a % m + 1 = b % m ∨ (a % m + 1 = m ∧ b % m = 0)) := by
  rw [← Nat.mod_add_mod a m 1]
  have ha := Nat.mod_lt a hm
  have hb := Nat.mod_lt b hm
  rw [succ_mod_eq' ha]
  split_ifs <;> omega
theorem hole_close {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (hc : RimHole G c n) {v : V}
    (hvC : ∀ t, c t ≠ v) {d : ℕ} (hd2 : 2 ≤ d) (hdn : d + 2 ≤ n)
    (hva : ∀ t, t ≤ d → (G.Adj v (c t) ↔ t = 0 ∨ t = d)) :
    RimHole G (fun t => if t % (d + 2) ≤ d then c (t % (d + 2)) else v) (d + 2) := by
  have hm : 0 < d + 2 := by omega
  have key : ∀ x y, x < d + 2 → y < d + 2 →
      (G.Adj (if x ≤ d then c x else v) (if y ≤ d then c y else v) ↔
        (x + 1 = y ∨ y + 1 = x ∨ (x + 1 = d + 2 ∧ y = 0) ∨ (y + 1 = d + 2 ∧ x = 0))) := by
    intro x y hx hy
    split_ifs with h1 h2 h2
    · rw [hc.adj_lt (by omega) (by omega)]; omega
    · rw [G.adj_comm, hva x h1]; omega
    · rw [hva y h2]; omega
    · simp only [SimpleGraph.irrefl, false_iff]; omega
  refine ⟨by omega, fun t => by simp only [Nat.add_mod_right], fun a b hab => ?_, fun a b => ?_⟩
  · have ha := Nat.mod_lt a hm
    have hb := Nat.mod_lt b hm
    split_ifs at hab with h1 h2 h2
    · exact hc.inj_lt (by omega) (by omega) hab
    · exact absurd hab (hvC _)
    · exact absurd hab.symm (hvC _)
    · omega
  · show G.Adj (if a % (d + 2) ≤ d then c (a % (d + 2)) else v)
      (if b % (d + 2) ≤ d then c (b % (d + 2)) else v) ↔ _
    have ha := Nat.mod_lt a hm
    have hb := Nat.mod_lt b hm
    rw [key _ _ ha hb, succ_mod_iff' hm, succ_mod_iff' hm]
    generalize a % (d + 2) = x at ha ⊢
    generalize b % (d + 2) = y at hb ⊢
    omega
theorem two_only {G : SimpleGraph V} (hB : IsBerge G) {X : Finset V} (hX : AC G X)
    {h : ℕ → V} {m : ℕ} (hh : RimHole G h m) (hhX : ∀ t, h t ∉ X)
    (hodd : ecnt G X h 0 m % 2 = 1) {s E : ℕ} (hs : XC G X (h s)) (hs1 : XC G X (h (s + 1)))
    (hE1 : s + 2 ≤ E) (hE2 : E + 1 ≤ s + m) (hE : XC G X (h E)) : False := by
  have hev : Even m := hh.ihole.even hB.1
  have hm4 := hh.four
  have e1 := h23 hB hX hh hhX (E - (s + 1)) (s + 1) (by omega) hs1
    (by rw [show s + 1 + (E - (s + 1)) = E by omega]; exact hE)
    ⟨m - 1, by omega, by omega, by rw [show s + 1 + (m - 1) = s + m by omega, hh.per]; exact hs⟩
  have e2 := h23 hB hX hh hhX (s + m - E) E (by omega) hE
    (by rw [show E + (s + m - E) = s + m by omega, hh.per]; exact hs)
    ⟨s + m + 1 - E, by omega, by omega,
      by rw [show E + (s + m + 1 - E) = (s + 1) + m by omega, hh.per]; exact hs1⟩
  rw [show s + 1 + (E - (s + 1)) = E by omega] at e1
  rw [show E + (s + m - E) = s + m by omega] at e2
  have e0 := ecnt_one G X h ⟨hs, hs1⟩
  have hf := ecnt_full (G := G) (X := X) hh.per s
  have sp1 := ecnt_split G X h (show s ≤ s + 1 by omega) (show s + 1 ≤ E by omega)
  have sp2 := ecnt_split G X h (show s ≤ E by omega) (show E ≤ s + m by omega)
  obtain ⟨k, hk⟩ := hev
  omega
theorem coe_yf [Fintype V] (Y : Set V) : ((yf Y : Finset V) : Set V) = Y := by
  ext x; simp
theorem yf_coe [Fintype V] (Z : Finset V) : yf (Z : Set V) = Z := by
  ext x; simp
theorem conn_single (H : SimpleGraph V) (y : V) : IsConnectedSet H (({y} : Finset V) : Set V) := by
  intro p hp q hq
  have hp' : p = y := by simpa using hp
  have hq' : q = y := by simpa using hq
  subst hp'
  subst hq'
  exact SimpleGraph.Reachable.refl _
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
def intl (q : ℕ → V) (m : ℕ) : List V := (List.range m).map (fun t => q (t + 1))
theorem range_map_split (q : ℕ → V) (ℓ : ℕ) (h : 1 ≤ ℓ) :
    (List.range (ℓ + 1)).map q = q 0 :: intl q (ℓ - 1) ++ [q ℓ] := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  unfold intl
  rw [List.range_succ, List.map_append, List.range_succ_eq_map]
  simp
theorem mem_intl {q : ℕ → V} {m : ℕ} {x : V} :
    x ∈ intl q m ↔ ∃ t, 1 ≤ t ∧ t ≤ m ∧ q t = x := by
  unfold intl
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t + 1, by omega, by omega, rfl⟩
  · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t - 1, by omega, by rw [Nat.sub_add_cancel h1]⟩
theorem intl_length (q : ℕ → V) (m : ℕ) : (intl q m).length = m := by simp [intl]
theorem mem_intl_dropLast {q : ℕ → V} {m : ℕ} {x : V} :
    x ∈ (intl q m).dropLast ↔ ∃ t, 1 ≤ t ∧ t + 1 ≤ m ∧ q t = x := by
  unfold intl
  rw [List.dropLast_eq_take, List.length_map, List.length_range, ← List.map_take,
    List.take_range]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t + 1, by omega, by omega, rfl⟩
  · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t - 1, by omega, by rw [Nat.sub_add_cancel h1]⟩
theorem mem_intl_tail {q : ℕ → V} {m : ℕ} {x : V} :
    x ∈ (intl q m).tail ↔ ∃ t, 2 ≤ t ∧ t ≤ m ∧ q t = x := by
  unfold intl
  rw [← List.drop_one, ← List.map_drop]
  simp only [List.mem_map, List.mem_drop_iff_getElem, List.length_range, List.getElem_range]
  constructor
  · rintro ⟨t, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨1 + i + 1, by omega, by omega, rfl⟩
  · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t - 1, ⟨t - 2, by omega, by omega⟩, by rw [Nat.sub_add_cancel (by omega)]⟩
theorem seg_conn' {G : SimpleGraph V} {wk : ℕ → V} {i j : ℕ}
    (hadj : ∀ t, i ≤ t → t + 1 ≤ j → G.Adj (wk t) (wk (t + 1))) :
    IsConnectedSet G {z | ∃ t, i ≤ t ∧ t ≤ j ∧ wk t = z} := by
  have key : ∀ d t (ht : i ≤ t) (htd : t + d ≤ j),
      (G.induce {z | ∃ t, i ≤ t ∧ t ≤ j ∧ wk t = z}).Reachable ⟨wk t, t, ht, by omega, rfl⟩
        ⟨wk (t + d), t + d, by omega, htd, rfl⟩ := by
    intro d
    induction d with
    | zero => intro t ht htd; rfl
    | succ d ih =>
      intro t ht htd
      refine (ih t ht (by omega)).trans ?_
      refine SimpleGraph.Adj.reachable ?_
      show G.Adj (wk (t + d)) (wk (t + (d + 1)))
      exact hadj (t + d) (by omega) (by omega)
  rintro u ⟨a, ha1, ha2, rfl⟩ v ⟨b, hb1, hb2, rfl⟩
  rcases le_total a b with hab | hab
  · have := key (b - a) a ha1 (by omega)
    simp only [Nat.add_sub_cancel' hab] at this
    exact this
  · have := key (a - b) b hb1 (by omega)
    simp only [Nat.add_sub_cancel' hab] at this
    exact this.symm
theorem conn_congr {G : SimpleGraph V} {A B : Set V} (h : A = B) (hA : IsConnectedSet G A) :
    IsConnectedSet G B := h ▸ hA
theorem hreach_of_conn {G : SimpleGraph V} {F : Set V} (hF : IsConnectedSet G F) (T : Finset V)
    (hFT : ∀ x ∈ F, x ∈ T) {a b : V} (ha : a ∈ F) (hb : b ∈ F) : (Hgraph G T).Reachable a b := by
  have hr := hF a ha b hb
  let f : G.induce F →g Hgraph G T :=
    { toFun := fun x => x.1
      map_rel' := by
        intro x y hxy
        exact ⟨hxy, hFT _ x.2, hFT _ y.2⟩ }
  exact hr.map f
theorem path_through [Fintype V] [DecidableEq V] {G : SimpleGraph V} {F : Set V}
    (hF : IsConnectedSet G F) {a b fa fb : V} (hfa : fa ∈ F) (hfb : fb ∈ F)
    (ha : G.Adj fa a) (hb : G.Adj fb b) (haF : a ∉ F) (hbF : b ∉ F) (hab : a ≠ b)
    (hnab : ¬ G.Adj a b) :
    ∃ (q : ℕ → V) (ℓ : ℕ), 2 ≤ ℓ ∧ IP G q ℓ ∧ q 0 = a ∧ q ℓ = b ∧
      ∀ t, 1 ≤ t → t + 1 ≤ ℓ → q t ∈ F := by
  classical
  let T : Finset V := insert a (insert b F.toFinset)
  have hFT : ∀ x ∈ F, x ∈ T := fun x hx => by simp [T, hx]
  have haT : a ∈ T := by simp [T]
  have hbT : b ∈ T := by simp [T]
  have hr : (Hgraph G T).Reachable a b := by
    have h1 : (Hgraph G T).Adj a fa := ⟨ha.symm, haT, hFT _ hfa⟩
    have h2 : (Hgraph G T).Adj fb b := ⟨hb, hFT _ hfb, hbT⟩
    exact h1.reachable.trans ((hreach_of_conn hF T hFT hfa hfb).trans h2.reachable)
  obtain ⟨ℓ, q, hq, h0, hℓ, hT⟩ := exists_induced_path G T haT hbT hr
  have hℓ1 : ℓ ≠ 0 := by rintro rfl; exact hab (h0.symm.trans hℓ)
  have hℓ2 : ℓ ≠ 1 := by
    rintro rfl
    have := (hq.adj 0 1 (by omega) le_rfl).mpr (Or.inl rfl)
    rw [h0, hℓ] at this; exact hnab this
  refine ⟨q, ℓ, by omega, hq, h0, hℓ, fun t ht1 ht2 => ?_⟩
  have := hT t (by omega)
  simp only [T, Finset.mem_insert, Set.mem_toFinset] at this
  rcases this with h | h | h
  · exact absurd (hq.inj t 0 (by omega) (by omega) (h.trans h0.symm)) (by omega)
  · exact absurd (hq.inj t ℓ (by omega) le_rfl (h.trans hℓ.symm)) (by omega)
  · exact h
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem pot_nc [Fintype V] {G : SimpleGraph V} {cl : List V} {Y : Set V} (d : V) (x : ℕ)
    (h : ¬ IsCompleteTo G (rim cl d x) Y ∨ ¬ IsCompleteTo G (rim cl d (x + 1)) Y) :
    ecnt G (yf Y) (rim cl d) 0 (x + 1) = ecnt G (yf Y) (rim cl d) 0 x := by
  rw [ecnt_split G (yf Y) (rim cl d) (Nat.zero_le x) (Nat.le_succ x),
    ecnt_zero G (yf Y) (rim cl d) (i := x) (j := x + 1) (fun t h1 h2 hh => by
      have : t = x := by omega
      subst this
      rcases h with h | h
      · exact h (xc_iff.mp hh.1).2
      · exact h (xc_iff.mp hh.2).2), Nat.add_zero]
theorem pot_c [Fintype V] {G : SimpleGraph V} {cl : List V} {Y : Set V} (d : V) (x : ℕ)
    (hY : ∀ t, rim cl d t ∉ Y)
    (h0 : IsCompleteTo G (rim cl d x) Y) (h1 : IsCompleteTo G (rim cl d (x + 1)) Y) :
    ecnt G (yf Y) (rim cl d) 0 (x + 1) = ecnt G (yf Y) (rim cl d) 0 x + 1 := by
  rw [ecnt_split G (yf Y) (rim cl d) (Nat.zero_le x) (Nat.le_succ x),
    ecnt_one G (yf Y) (rim cl d) ⟨xc_of (hY x) h0, xc_of (hY (x + 1)) h1⟩]
section wheelfacts
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {cl : List V} {Y : Set V}
theorem rel_pos (hW : IsWheel G cl Y) (d : V) (k : ℕ) {u : V} (hu : u ∈ cl) :
    ∃ s, s < cl.length ∧ rim cl d (k + s) = u := by
  obtain ⟨t, ht, rfl⟩ := (mem_iff_rim d).mp hu
  obtain ⟨h1, h2⟩ := rot_idx (wh_rimHole hW d) k t
  exact ⟨_, h1, h2⟩
theorem rel_inj (hW : IsWheel G cl Y) (d : V) (k : ℕ) {s s' : ℕ} (hs : s < cl.length)
    (hs' : s' < cl.length) (h : rim cl d (k + s) = rim cl d (k + s')) : s = s' :=
  ((wh_rimHole hW d).shift k).inj_lt hs hs' h
theorem rel_adj (hW : IsWheel G cl Y) (d : V) (k : ℕ) {s s' : ℕ} (hs : s < cl.length)
    (hs' : s' < cl.length) :
    G.Adj (rim cl d (k + s)) (rim cl d (k + s')) ↔
      (s + 1 = s' ∨ s' + 1 = s ∨ (s + 1 = cl.length ∧ s' = 0) ∨ (s' + 1 = cl.length ∧ s = 0)) :=
  ((wh_rimHole hW d).shift k).adj_lt hs hs'
theorem swp_rel (hG : IsBerge G) (hW : IsWheel G cl Y) (d : V) (x y : ℕ) :
    SameWheelParity G cl Y (rim cl d x) (rim cl d y) ↔
      ecnt G (yf Y) (rim cl d) 0 x % 2 = ecnt G (yf Y) (rim cl d) 0 y % 2 := swp_iff' hG hW d x y
theorem swp_refl' (hG : IsBerge G) (hW : IsWheel G cl Y) {u : V} (hu : u ∈ cl) :
    SameWheelParity G cl Y u u := by
  obtain ⟨t, ht, h⟩ := (mem_iff_rim u).mp hu
  have := (swp_rel hG hW u t t).mpr rfl
  rwa [h] at this
theorem edge_complete_of_opp (hW : IsWheel G cl Y) (d : V) (x : ℕ)
    (h : ecnt G (yf Y) (rim cl d) 0 (x + 1) % 2 ≠ ecnt G (yf Y) (rim cl d) 0 x % 2) :
    IsCompleteTo G (rim cl d x) Y ∧ IsCompleteTo G (rim cl d (x + 1)) Y := by
  by_contra hc
  rw [not_and_or] at hc
  exact h (by rw [pot_nc d x hc])
theorem pot_edge (hW : IsWheel G cl Y) (d : V) (x : ℕ)
    (h0 : IsCompleteTo G (rim cl d x) Y) (h1 : IsCompleteTo G (rim cl d (x + 1)) Y) :
    ecnt G (yf Y) (rim cl d) 0 (x + 1) % 2 ≠ ecnt G (yf Y) (rim cl d) 0 x % 2 := by
  have hne := wh_ne_nil hW
  rw [pot_c d x (fun t => hW.2.2.2.2.1 _ (rim_mem hne d t)) h0 h1]
  omega
end wheelfacts
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
structure Rim [Fintype V] (G : SimpleGraph V) (Y : Set V) (c : ℕ → V) (n : ℕ) (P : ℕ → Bool) :
    Prop where
  F : F6 G
  Yne : Y.Nonempty
  Yc : IsConnectedSet Gᶜ Y
  hc : RimHole G c n
  n6 : 6 ≤ n
  cY : ∀ t, c t ∉ Y
  Pper : ∀ t, P (t + n) = P t
  Pflip : ∀ t, P (t + 1) ≠ P t ↔ (XC G (yf Y) (c t) ∧ XC G (yf Y) (c (t + 1)))
structure Std [Fintype V] (G : SimpleGraph V) (Y : Set V) (c : ℕ → V) (n : ℕ) (P : ℕ → Bool)
    (p : ℕ → V) (k m : ℕ) : Prop extends Rim G Y c n P where
  hp : IP G p (k + 1)
  k2 : 2 ≤ k
  p0 : p 0 = c 0
  pm : p (k + 1) = c m
  m2 : 2 ≤ m
  mn : m + 2 ≤ n
  par : P m ≠ P 0
  off : ∀ i t, 1 ≤ i → i ≤ k → p i ≠ c t
  pY : ∀ i, 1 ≤ i → i ≤ k → p i ∉ Y
  pnc : ∀ i, 1 ≤ i → i ≤ k → ¬ IsCompleteTo G (p i) Y
section std
variable [Fintype V] {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
  {p : ℕ → V} {k m : ℕ}
theorem Rim.B (S : Rim G Y c n P) : IsBerge G := S.F.1.1.1
theorem Rim.ac (S : Rim G Y c n P) : AC G (yf Y) := ac_of_conn S.Yne S.Yc
theorem Rim.cX (S : Rim G Y c n P) (t : ℕ) : c t ∉ yf Y := by rw [mem_yf]; exact S.cY t
theorem Std.pX (S : Std G Y c n P p k m) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) : p i ∉ yf Y := by
  rw [mem_yf]; exact S.pY i h1 h2
theorem Std.pnx (S : Std G Y c n P p k m) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) :
    ¬ XC G (yf Y) (p i) := fun h => S.pnc i h1 h2 (xc_iff.mp h).2
theorem Rim.npos (S : Rim G Y c n P) : 0 < n := by have := S.n6; omega
theorem Rim.cmod (S : Rim G Y c n P) (t : ℕ) : c (t % n) = c t := S.hc.mod t
theorem Rim.cn (S : Rim G Y c n P) : c n = c 0 := by
  have := S.hc.per 0; simpa using this
theorem Rim.Pmod (S : Rim G Y c n P) (t : ℕ) : P (t % n) = P t := by
  conv_rhs => rw [← Nat.mod_add_div t n]
  induction t / n with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ, ← Nat.add_assoc, S.Pper, ih]
theorem Rim.Pn (S : Rim G Y c n P) : P n = P 0 := by
  have := S.Pper 0; simpa using this
theorem Rim.even_n (S : Rim G Y c n P) : Even n := S.hc.ihole.even S.B.1
theorem Rim.flip_c (S : Rim G Y c n P) {t : ℕ} (h : XC G (yf Y) (c t))
    (h' : XC G (yf Y) (c (t + 1))) : P (t + 1) ≠ P t := (S.Pflip t).mpr ⟨h, h'⟩
theorem Rim.flip_n (S : Rim G Y c n P) {t : ℕ}
    (h : ¬ (XC G (yf Y) (c t) ∧ XC G (yf Y) (c (t + 1)))) : P (t + 1) = P t := by
  by_contra h'; exact h ((S.Pflip t).mp h')
theorem Rim.opp_c (S : Rim G Y c n P) {t : ℕ} (h : P (t + 1) ≠ P t) :
    XC G (yf Y) (c t) ∧ XC G (yf Y) (c (t + 1)) := (S.Pflip t).mp h
theorem Rim.arc_par (S : Rim G Y c n P) (a L : ℕ) :
    P (a + L) = P a ↔ Even (ecnt G (yf Y) c a (a + L)) := by
  induction L with
  | zero => simp [ecnt]
  | succ L ih =>
    rw [show a + (L + 1) = (a + L) + 1 by ring,
      ecnt_split G (yf Y) c (show a ≤ a + L by omega) (show a + L ≤ a + L + 1 by omega)]
    by_cases h : XC G (yf Y) (c (a + L)) ∧ XC G (yf Y) (c (a + L + 1))
    · rw [ecnt_one G (yf Y) c h, Nat.even_add_one, ← ih]
      have := (S.Pflip (a + L)).mpr h
      revert this; cases P (a + L + 1) <;> cases P (a + L) <;> cases P a <;> simp
    · rw [ecnt_zero G (yf Y) c (i := a + L) (j := a + L + 1) (fun t h1 h2 => by
        have : t = a + L := by omega
        subst this; exact h), add_zero, ← ih, S.flip_n h]
theorem Rim.exists_edge (S : Rim G Y c n P) {a b : ℕ} (hab : a ≤ b) (h : P b ≠ P a) :
    ∃ s, a ≤ s ∧ s < b ∧ XC G (yf Y) (c s) ∧ XC G (yf Y) (c (s + 1)) := by
  by_contra hno
  push Not at hno
  apply h
  have := (S.arc_par a (b - a)).mpr (by
    rw [ecnt_zero G (yf Y) c (fun t h1 h2 hh => hno t h1 (by omega) hh.1 hh.2)]; exact ⟨0, rfl⟩)
  rwa [show a + (b - a) = b by omega] at this
theorem Rim.par_const (S : Rim G Y c n P) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ s, a ≤ s → s < b → ¬ (XC G (yf Y) (c s) ∧ XC G (yf Y) (c (s + 1)))) : P b = P a := by
  by_contra h'
  obtain ⟨s, h1, h2, h3, h4⟩ := S.exists_edge hab h'
  exact h s h1 h2 ⟨h3, h4⟩
theorem Rim.c_inj (S : Rim G Y c n P) {a b : ℕ} (ha : a < n) (hb : b < n) (h : c a = c b) :
    a = b := S.hc.inj_lt ha hb h
theorem Rim.c_adj (S : Rim G Y c n P) {a b : ℕ} (ha : a < n) (hb : b < n) :
    G.Adj (c a) (c b) ↔ (a + 1 = b ∨ b + 1 = a ∨ (a + 1 = n ∧ b = 0) ∨ (b + 1 = n ∧ a = 0)) :=
  S.hc.adj_lt ha hb
theorem Std.p_inj (S : Std G Y c n P p k m) {a b : ℕ} (ha : a ≤ k + 1) (hb : b ≤ k + 1)
    (h : p a = p b) : a = b := S.hp.inj a b ha hb h
theorem Std.p_adj (S : Std G Y c n P p k m) {a b : ℕ} (ha : a ≤ k + 1) (hb : b ≤ k + 1) :
    G.Adj (p a) (p b) ↔ (a + 1 = b ∨ b + 1 = a) := S.hp.adj a b ha hb
theorem Rim.c_idx (S : Rim G Y c n P) (t : ℕ) : ∃ s, s < n ∧ c s = c t ∧ P s = P t :=
  ⟨t % n, Nat.mod_lt _ S.npos, S.cmod t, S.Pmod t⟩
theorem Rim.P_congr (S : Rim G Y c n P) {a b : ℕ} (h : c a = c b) : P a = P b := by
  have := S.hc.inj a b h
  rw [← S.Pmod a, ← S.Pmod b, this]
end std
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem ihole_rim {G : SimpleGraph V} {h : ℕ → V} {M : ℕ} (hH : IHole G h M) :
    RimHole G (fun t => h (t % M)) M := by
  have hM : 0 < M := by have := hH.four; omega
  refine ⟨hH.four, fun t => by simp, fun a b hab => hH.inj _ _ (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) hab,
    fun a b => ?_⟩
  rw [hH.adj _ _ (Nat.mod_lt _ hM) (Nat.mod_lt _ hM)]
  have ha := Nat.mod_lt a hM
  have hb := Nat.mod_lt b hM
  rw [Nat.add_mod a 1, Nat.add_mod b 1]
  rcases Nat.lt_or_ge 1 M with h1 | h1
  · rw [Nat.mod_eq_of_lt h1, succ_mod_eq' ha, succ_mod_eq' hb]
    split_ifs <;> omega
  · have := hH.four; omega
theorem hole_odd_two {G : SimpleGraph V} {X : Finset V} {h : ℕ → V} {M : ℕ} (hB : IsBerge G)
    (hX : AC G X) (hc : RimHole G h M) (hhX : ∀ t, h t ∉ X) (hodd : ecnt G X h 0 M % 2 = 1) :
    ∃ s, s < M ∧ XC G X (h s) ∧ XC G X (h (s + 1)) ∧
      ∀ t, t < M → XC G X (h t) → t = s ∨ t = s + 1 ∨ (s + 1 = M ∧ t = 0) := by
  obtain ⟨s, -, hsM, h1, h2⟩ := ecnt_pos G X h hodd
  refine ⟨s, hsM, h1, h2, fun t ht htX => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨hts, hts1, hts2⟩ := hne
  have hM4 := hc.four
  have hevM : Even M := hc.ihole.even hB.1
  obtain ⟨e1, e2⟩ := rot_idx hc (s + 1) t
  set e := (t + M - (s + 1) % M) % M with he
  have hcE : h (s + 1 + e) = h t := e2
  have he1 : 1 ≤ e := by
    by_contra h0
    have : e = 0 := by omega
    rw [this, Nat.add_zero] at hcE
    have := hc.inj _ _ hcE
    rw [Nat.mod_eq_of_lt ht] at this
    rcases Nat.lt_or_ge (s + 1) M with h3 | h3
    · rw [Nat.mod_eq_of_lt h3] at this; exact hts1 this.symm
    · have hM' : s + 1 = M := by omega
      rw [hM', Nat.mod_self] at this; exact hts2 hM' this.symm
  have he2 : e + 2 ≤ M := by
    by_contra h0
    have : e = M - 1 := by omega
    rw [this, show s + 1 + (M - 1) = s + M by omega, hc.per] at hcE
    have := hc.inj _ _ hcE
    rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hsM] at this
    exact hts this.symm
  have hXe : XC G X (h (s + 1 + e)) := hcE ▸ htX
  have q1 := h23 hB hX hc hhX e (s + 1) he2 h2 hXe
    ⟨M - 1, by omega, by omega, by rw [show s + 1 + (M - 1) = s + M by omega, hc.per]; exact h1⟩
  have q2 := h23 hB hX hc hhX (M - 1 - e) (s + 1 + e) (by omega) hXe
    (by rw [show s + 1 + e + (M - 1 - e) = s + M by omega, hc.per]; exact h1)
    ⟨M - e, by omega, by omega,
      by rw [show s + 1 + e + (M - e) = (s + 1) + M by omega, hc.per]; exact h2⟩
  have q3 := ecnt_one G X h ⟨h1, h2⟩
  have tot := ecnt_full (G := G) (X := X) hc.per s
  rw [ecnt_split G X h (show s ≤ s + 1 by omega) (show s + 1 ≤ s + M by omega),
    ecnt_split G X h (show s + 1 ≤ s + 1 + e by omega) (show s + 1 + e ≤ s + M by omega)] at tot
  rw [show s + 1 + e + (M - 1 - e) = s + M by omega] at q2
  obtain ⟨r, hr⟩ := hevM
  omega
section arc
variable [Fintype V] {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
theorem Rim.arc_hole (S : Rim G Y c n P) {a L r : ℕ} {q : ℕ → V} (hq : IP G q r)
    (hL1 : 1 ≤ L) (hLn : L + 2 ≤ n) (h4 : 2 ≤ L + r)
    (qoff : ∀ t s, t ≤ r → q t ≠ c s)
    (qX : ∀ t, t ≤ r → q t ∉ yf Y)
    (qnx : ∀ t, t ≤ r → ¬ XC G (yf Y) (q t))
    (qadj : ∀ t s, t ≤ r → s ≤ L →
      (G.Adj (q t) (c (a + s)) ↔ ((t = 0 ∧ s = 0) ∨ (t = r ∧ s = L)))) :
    Even (L + r) ∧ (P (a + L) ≠ P a → ∃ s, s < L ∧ ∀ s', s' ≤ L →
      (XC G (yf Y) (c (a + s')) ↔ (s' = s ∨ s' = s + 1))) := by
  have h1 : IP G (fun t => c (a + t)) L := (S.hc.shift a).ip hLn
  have h2 : IP G (fun t => q (r - t)) r := hq.rev
  have hd : ∀ i j, i ≤ L → j ≤ r → c (a + i) ≠ q (r - j) := fun i j hi hj h =>
    qoff (r - j) (a + i) (by omega) h.symm
  have hcc : ∀ i j, i ≤ L → j ≤ r → (G.Adj (c (a + i)) (q (r - j)) ↔
      ((i = L ∧ j = 0) ∨ (i = 0 ∧ j = r))) := by
    intro i j hi hj
    rw [G.adj_comm, qadj (r - j) i (by omega) hi]
    omega
  have hH := hole_of_append h1 h2 hd hcc (by omega)
  have hevn : Even (L + r) := by
    have := hH.even S.B.1
    rw [show L + r + 2 = (L + r) + 2 by ring, Nat.even_add] at this
    exact this.mpr (by decide)
  refine ⟨hevn, fun hP => ?_⟩
  set M := L + r + 2 with hMdef
  set H := app (fun t => c (a + t)) L (fun t => q (r - t)) with hHdef
  have hR := ihole_rim hH
  have hHX : ∀ t, H (t % M) ∉ yf Y := by
    intro t
    by_cases ht : t % M ≤ L
    · rw [hHdef, app_le ht]; exact S.cX _
    · rw [hHdef, app_gt (by omega)]
      exact qX _ (by omega)
  have hval : ∀ t, t ≤ L → H (t % M) = c (a + t) := fun t ht => by
    rw [Nat.mod_eq_of_lt (by omega), hHdef, app_le ht]
  have hnx : ∀ t, L < t → t < M → ¬ XC G (yf Y) (H (t % M)) := fun t h1 h2 => by
    rw [Nat.mod_eq_of_lt h2, hHdef, app_gt h1]; exact qnx _ (by omega)
  have e1 : ecnt G (yf Y) (fun t => H (t % M)) 0 M = ecnt G (yf Y) c a (a + L) := by
    rw [ecnt_split G (yf Y) _ (Nat.zero_le L) (show L ≤ M by omega)]
    have z : ecnt G (yf Y) (fun t => H (t % M)) L M = 0 := by
      apply ecnt_zero
      intro t ht1 ht2 hh
      by_cases hte : t + 1 = M
      · exact hnx t (by omega) ht2 hh.1
      · exact hnx (t + 1) (by omega) (by omega) hh.2
    rw [z, Nat.add_zero, show ecnt G (yf Y) c a (a + L) = ecnt G (yf Y) (fun t => c (a + t)) 0 L by
      rw [ecnt_shift]; simp]
    exact ecnt_congr (fun r _ hr => hval r hr)
  have hodd : ecnt G (yf Y) (fun t => H (t % M)) 0 M % 2 = 1 := by
    rw [e1]
    have := (S.arc_par a L).not.mp hP
    rw [Nat.not_even_iff_odd, Nat.odd_iff] at this; exact this
  obtain ⟨s, hs, hs1, hs2, hall⟩ := hole_odd_two S.B S.ac hR hHX hodd
  have hsL : s < L := by
    by_contra hge
    by_cases hsl : s = L
    · subst hsl; exact hnx (s + 1) (by omega) (by omega) hs2
    · exact hnx s (by omega) hs hs1
  refine ⟨s, hsL, fun s' hs' => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [← hval s' hs'] at hx
    rcases hall s' (by omega) (by simpa using hx) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · omega
  · rcases hx with rfl | rfl
    · rw [← hval s' hs']; exact hs1
    · rw [← hval (s + 1) hs']; exact hs2
end arc
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem link_triangle {G : SimpleGraph V} (hB : IsBerge G) (v : V) (p : Fin 3 → ℕ → V)
    (k : Fin 3 → ℕ) (hp : ∀ i, IP G (p i) (k i)) (hv : ∀ i t, t ≤ k i → v ≠ p i t)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, s ≤ k i → t ≤ k j → p i s ≠ p j t)
    (hedge : ∀ i j, i ≠ j → ∀ s t, s ≤ k i → t ≤ k j →
      (G.Adj (p i s) (p j t) ↔ (s = 0 ∧ t = 0)))
    (hnb : ∀ i, ∃ t, t ≤ k i ∧ G.Adj v (p i t)) :
    ∃ i j, i ≠ j ∧ G.Adj v (p i 0) ∧ G.Adj v (p j 0) := by
  classical
  have hmin : ∀ i, ∃ t, t ≤ k i ∧ G.Adj v (p i t) ∧ ∀ s, s < t → ¬ G.Adj v (p i s) := by
    intro i
    obtain ⟨w, -, hw1, hw2, hw3⟩ := exists_min (P := fun t => t ≤ k i ∧ G.Adj v (p i t))
      (i := 0) (j := k i) (by obtain ⟨t, ht, ha⟩ := hnb i; exact ⟨t, by omega, ht, ⟨ht, ha⟩⟩)
    exact ⟨w, hw2.1, hw2.2, fun s hs ha => hw3 s (by omega) hs ⟨by omega, ha⟩⟩
  choose t ht hta htm using hmin
  have key : ∀ i j, i ≠ j → t i % 2 = t j % 2 → G.Adj v (p i 0) ∧ G.Adj v (p j 0) := by
    intro i j hij hpar
    by_cases h00 : t i = 0 ∧ t j = 0
    · exact ⟨by simpa [h00.1] using hta i, by simpa [h00.2] using hta j⟩
    exfalso
    have hti := ht i
    have htj := ht j
    have hrev := (hp i).sub 0 (t i) (Nat.zero_le _) (ht i) |>.rev
    have hpj := (hp j).sub 0 (t j) (Nat.zero_le _) (ht j)
    simp only [Nat.zero_add, Nat.sub_zero] at hrev hpj
    have happ := IP.append hrev hpj
      (fun s u hs hu => hdisj i j hij _ _ (by omega) (by omega))
      (fun s u hs hu => by
        rw [hedge i j hij _ _ (by omega) (by omega)]
        omega)
    have := apex_even hB.1 happ (by omega) v
      (fun s hs => by
        by_cases h1 : s ≤ t i
        · rw [app_le h1]; exact hv i _ (by omega)
        · rw [app_gt (by omega)]; exact hv j _ (by omega))
      (by rw [app_le (Nat.zero_le _)]; simpa using hta i)
      (by
        rw [app_gt (by omega)]
        have : t i + t j + 1 - t i - 1 = t j := by omega
        rw [this]; exact hta j)
      (fun s h1 h2 => by
        by_cases h3 : s ≤ t i
        · rw [app_le h3]; exact htm i _ (by omega)
        · rw [app_gt (by omega)]; exact htm j _ (by omega))
    rw [Nat.even_iff] at this
    omega
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  by_cases e1 : t 0 % 2 = t 1 % 2
  · exact ⟨0, 1, h01, key 0 1 h01 e1⟩
  by_cases e2 : t 0 % 2 = t 2 % 2
  · exact ⟨0, 2, h02, key 0 2 h02 e2⟩
  exact ⟨1, 2, h12, key 1 2 h12 (by omega)⟩
section paths
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
theorem Rim.path_even (S : Rim G Y c n P) {q : ℕ → V} {ℓ : ℕ} (hq : IP G q ℓ) (hℓ : 2 ≤ ℓ)
    (hqX : ∀ t, t ≤ ℓ → q t ∉ yf Y) (h0 : XC G (yf Y) (q 0)) (hl : XC G (yf Y) (q ℓ))
    (hint : ∀ t, 0 < t → t < ℓ → ¬ XC G (yf Y) (q t)) {v : V} (hv : XC G (yf Y) v)
    (hvn : ∀ t, 0 < t → t < ℓ → ¬ G.Adj v (q t)) : Even ℓ := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨t, h1, h2, h3⟩ := corollary_2_1 S.B S.ac hq hodd hqX h0 hl (by
    rintro ⟨i, hi, hi1, hi2⟩
    by_cases hi0 : i = 0
    · subst hi0; exact hint 1 (by omega) (by omega) hi2
    · exact hint i (by omega) hi hi1) hv
  exact hvn t h1 h2 h3
theorem Rim.path_adj (S : Rim G Y c n P) {q : ℕ → V} {ℓ : ℕ} (hq : IP G q ℓ) (hℓ : 2 ≤ ℓ)
    (hodd : Odd ℓ)
    (hqX : ∀ t, t ≤ ℓ → q t ∉ yf Y) (h0 : XC G (yf Y) (q 0)) (hl : XC G (yf Y) (q ℓ))
    (hint : ∀ t, 0 < t → t < ℓ → ¬ XC G (yf Y) (q t)) {v : V} (hv : XC G (yf Y) v) :
    ∃ t, 0 < t ∧ t < ℓ ∧ G.Adj v (q t) := by
  by_contra hno
  push Not at hno
  exact (Nat.not_even_iff_odd.mpr hodd) (S.path_even hq hℓ hqX h0 hl hint hv hno)
theorem Rim.len3 (S : Rim G Y c n P) {q : ℕ → V} {ℓ : ℕ} (hq : IP G q ℓ) (hℓ : 2 ≤ ℓ)
    (hodd : Odd ℓ)
    (hqX : ∀ t, t ≤ ℓ → q t ∉ yf Y) (h0 : XC G (yf Y) (q 0)) (hl : XC G (yf Y) (q ℓ))
    (hint : ∀ t, 0 < t → t < ℓ → ¬ XC G (yf Y) (q t)) : ℓ = 3 := by
  by_contra h3
  have h5 : 5 ≤ ℓ := by obtain ⟨r, hr⟩ := hodd; omega
  apply SPGT.S14.crst_13_6_long G S.F.1 Y S.Yc ((List.range (ℓ + 1)).map q)
    (isInducedPath_of_IP hq) (by simpa using hodd) (by simp; omega)
  · intro v hv
    obtain ⟨t, ht, rfl⟩ : ∃ t, t < ℓ + 1 ∧ q t = v := by simpa using hv
    have := hqX t (by omega); rw [mem_yf] at this; exact this
  · intro v hv
    rcases hv with hv | hv
    · rw [List.head?_eq_getElem?] at hv
      obtain ⟨-, hv⟩ := getElem?_range_map q (ℓ + 1) 0 v hv
      rw [← hv]; exact (xc_iff.mp h0).2
    · rw [List.getLast?_eq_getElem?] at hv
      simp only [List.length_map, List.length_range, Nat.add_sub_cancel] at hv
      obtain ⟨-, hv⟩ := getElem?_range_map q (ℓ + 1) ℓ v hv
      rw [← hv]; exact (xc_iff.mp hl).2
  · intro i u w hu hw ⟨hcu, hcw⟩
    obtain ⟨hi1, rfl⟩ := getElem?_range_map q (ℓ + 1) i u hu
    obtain ⟨hi2, rfl⟩ := getElem?_range_map q (ℓ + 1) (i + 1) w hw
    by_cases hi0 : i = 0
    · subst hi0
      exact hint 1 (by omega) (by omega) (xc_of (by have := hqX 1 (by omega); rwa [mem_yf] at this) hcw)
    · exact hint i (by omega) (by omega) (xc_of (by have := hqX i (by omega); rwa [mem_yf] at this) hcu)
end paths
theorem long_prism3 {G : SimpleGraph V} (hLP : ¬ ContainsLongPrism G) (q : Fin 3 → ℕ → V)
    (l : Fin 3 → ℕ) (hq : ∀ i, IP G (q i) (l i)) (hl : ∀ i, 1 ≤ l i)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, s ≤ l i → t ≤ l j → q i s ≠ q j t)
    (hedge : ∀ i j, i ≠ j → ∀ s t, s ≤ l i → t ≤ l j →
      (G.Adj (q i s) (q j t) ↔ ((s = 0 ∧ t = 0) ∨ (s = l i ∧ t = l j))))
    (hlong : ∃ i, 2 ≤ l i) : False := by
  apply hLP
  refine ⟨fun i => (List.range (l i + 1)).map (q i), ⟨⟨fun i => ⟨isInducedPath_of_IP (hq i),
    by simp; have := hl i; omega⟩, ?_, ?_⟩, ?_⟩⟩
  · intro i j hij x hx hy
    obtain ⟨s, hs, rfl⟩ : ∃ s, s < l i + 1 ∧ q i s = x := by simpa using hx
    obtain ⟨t, ht, he⟩ : ∃ t, t < l j + 1 ∧ q j t = q i s := by simpa using hy
    exact hdisj i j hij s t (by omega) (by omega) he.symm
  · intro i j hij x hx y hy
    obtain ⟨s, hs, rfl⟩ : ∃ s, s < l i + 1 ∧ q i s = x := by simpa using hx
    obtain ⟨t, ht, rfl⟩ : ∃ t, t < l j + 1 ∧ q j t = y := by simpa using hy
    rw [hedge i j hij s t (by omega) (by omega)]
    simp only [List.head?_eq_getElem?, List.getLast?_eq_getElem?, List.length_map,
      List.length_range, Nat.add_sub_cancel, List.getElem?_map,
      List.getElem?_range (show 0 < l i + 1 by omega), List.getElem?_range (show 0 < l j + 1 by omega),
      List.getElem?_range (show l i < l i + 1 by omega), List.getElem?_range (show l j < l j + 1 by omega),
      Option.map_some, Option.some.injEq]
    have i1 : q i 0 = q i s ↔ s = 0 :=
      ⟨fun h => ((hq i).inj 0 s (by omega) (by omega) h).symm, fun h => by rw [h]⟩
    have i2 : q j 0 = q j t ↔ t = 0 :=
      ⟨fun h => ((hq j).inj 0 t (by omega) (by omega) h).symm, fun h => by rw [h]⟩
    have i3 : q i (l i) = q i s ↔ s = l i :=
      ⟨fun h => ((hq i).inj _ s (by omega) (by omega) h).symm, fun h => by rw [h]⟩
    have i4 : q j (l j) = q j t ↔ t = l j :=
      ⟨fun h => ((hq j).inj _ t (by omega) (by omega) h).symm, fun h => by rw [h]⟩
    rw [i1, i2, i3, i4]
  · obtain ⟨i, hi⟩ := hlong
    exact ⟨i, by simp; omega⟩
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
structure S153 (G : SimpleGraph V) (X : Finset V) (c : ℕ → V) (n ch i cj : ℕ) (f : ℕ → V)
    (L : ℕ) : Prop where
  h0 : 0 < ch
  hi : ch < i
  ij : i + 1 < cj
  jn : cj + 1 < n
  inj : ∀ a b, a < n → b < n → c a = c b → a = b
  adj : ∀ a b, a < n → b < n → ¬ (a = ch ∧ b = cj) → ¬ (a = cj ∧ b = ch) →
    (G.Adj (c a) (c b) ↔ (a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b + 1 = n) ∨ (b = 0 ∧ a + 1 = n)))
  cX : ∀ a, a < n → c a ∉ X
  xc : ∀ a, a < n → (XC G X (c a) ↔ (a + 1 = n ∨ a = 0 ∨ a = i ∨ a = i + 1))
  fip : IP G f L
  f0 : f 0 = c ch
  fL : f L = c cj
  fX : ∀ t, t ≤ L → f t ∉ X
  fxc : ∀ t, t ≤ L → ¬ XC G X (f t)
  fd : ∀ t a, 0 < t → t < L → a < n → f t ≠ c a
  fn : ∀ t a, 0 < t → t < L → a < n → a ≠ ch → a ≠ cj → ¬ G.Adj (f t) (c a)
theorem S153.false [Fintype V] [DecidableEq V] {G : SimpleGraph V} {Y : Set V} {c : ℕ → V}
    {n ch i cj : ℕ} {f : ℕ → V} {L : ℕ} (S : S153 G (yf Y) c n ch i cj f L) (hF : F6 G)
    (hYne : Y.Nonempty) (hYc : IsConnectedSet Gᶜ Y) : False := by
  have hn : 0 < n := by have := S.jn; omega
  have hY : ∀ a, a < n → c a ∉ Y := fun a ha => by have := S.cX a ha; rwa [mem_yf] at this
  have hL : 1 ≤ L := by
    by_contra h0
    have : L = 0 := by omega
    subst this
    have := S.inj ch cj (by have := S.jn; have := S.ij; have := S.hi; omega) (by have := S.jn; omega)
      (by rw [← S.f0, ← S.fL])
    have := S.hi; have := S.ij; omega
  obtain ⟨x, hx, hxc⟩ := SPGT.S16.crst_15_3 G hF ((List.range n).map c)
    (by simp; have := S.jn; have := S.ij; have := S.hi; have := S.h0; omega)
    (List.Nodup.map_on (fun a ha b hb hab => S.inj a b (List.mem_range.mp ha) (List.mem_range.mp hb) hab)
      List.nodup_range) ch i cj S.h0 S.hi S.ij (by simpa using S.jn)
    (by
      intro a b u w hu hw h1 h2
      obtain ⟨ha, rfl⟩ := getElem?_range_map c n a u hu
      obtain ⟨hb, rfl⟩ := getElem?_range_map c n b w hw
      simp only [List.length_map, List.length_range]
      rw [S.adj a b ha hb h1 h2, succ_mod_eq' ha, succ_mod_eq' hb]
      split_ifs <;> omega)
    Y hYne hYc
    (by
      intro v hv
      obtain ⟨a, ha, rfl⟩ : ∃ a, a < n ∧ c a = v := by simpa using hv
      exact hY a ha)
    (by
      intro a u hu
      obtain ⟨ha, rfl⟩ := getElem?_range_map c n a u hu
      simp only [List.length_map, List.length_range]
      rw [← S.xc a ha, xc_iff]
      exact ⟨fun h => ⟨hY a ha, h⟩, fun h => h.2⟩)
    ((List.range (L + 1)).map f) (c ch) (c cj)
    (getElem?_range_map_of_lt c n ch (by have := S.jn; have := S.ij; have := S.hi; omega))
    (getElem?_range_map_of_lt c n cj (by have := S.jn; omega))
    (isInducedPath_of_IP S.fip)
    (by rw [List.head?_eq_getElem?, getElem?_range_map_of_lt f (L + 1) 0 (by omega), S.f0])
    (by rw [List.getLast?_eq_getElem?]; simp [S.fL])
    (by
      intro x hx
      obtain ⟨t, ht, rfl⟩ : ∃ t, t < L + 1 ∧ f t = x := by simpa using hx
      have := S.fX t (by omega); rwa [mem_yf] at this)
    (by
      intro x hx hx1 hx2
      obtain ⟨t, ht, rfl⟩ : ∃ t, t < L + 1 ∧ f t = x := by simpa using hx
      have ht0 : 0 < t := by
        by_contra h0; have : t = 0 := by omega
        subst this; exact hx1 S.f0
      have htL : t < L := by
        by_contra h0; have : t = L := by omega
        subst this; exact hx2 S.fL
      refine ⟨fun hmem => ?_, fun a u hu ha1 ha2 => ?_⟩
      · obtain ⟨a, ha, he⟩ : ∃ a, a < n ∧ c a = f t := by simpa using hmem
        exact S.fd t a ht0 htL ha he.symm
      · obtain ⟨ha, rfl⟩ := getElem?_range_map c n a u hu
        exact S.fn t a ht0 htL ha ha1 ha2)
  obtain ⟨t, ht, rfl⟩ : ∃ t, t < L + 1 ∧ f t = x := by simpa using hx
  exact S.fxc t (by omega) (xc_iff.mpr ⟨by have := S.fX t (by omega); rwa [mem_yf] at this, hxc⟩)
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem RimHole.eq_of_mod {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) {a b : ℕ}
    (hab : a % n = b % n) : c a = c b := by rw [← h.mod a, ← h.mod b, hab]
theorem RimHole.succ_congr {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) {a b : ℕ}
    (hab : c a = c b) : c (a + 1) = c (b + 1) := by
  apply h.eq_of_mod
  rw [Nat.add_mod, h.inj a b hab, ← Nat.add_mod]
theorem refl_mod_succ {n t : ℕ} (hn : 0 < n) :
    (n - t % n) % n = (n - (t + 1) % n + 1) % n := by
  have ht := Nat.mod_lt t hn
  rw [Nat.add_mod t 1]
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1, succ_mod_eq' ht]
    split_ifs with h
    · rw [show n - t % n = 1 by omega, Nat.sub_zero, Nat.add_mod_left]
    · rw [show n - (t % n + 1) + 1 = n - t % n by omega]
  · have : n = 1 := by omega
    subst this; simp
section rimops
variable [Fintype V] {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
  {p : ℕ → V} {k m : ℕ}
theorem Rim.shift (S : Rim G Y c n P) (s : ℕ) :
    Rim G Y (fun t => c (s + t)) n (fun t => P (s + t)) := by
  refine ⟨S.F, S.Yne, S.Yc, S.hc.shift s, S.n6, fun t => S.cY _, fun t => by
    rw [← Nat.add_assoc, S.Pper], fun t => by
    rw [← Nat.add_assoc]; exact S.Pflip (s + t)⟩
theorem Rim.refl (S : Rim G Y c n P) :
    Rim G Y (fun t => c (n - t % n)) n (fun t => P (n - t % n)) := by
  have hn := S.npos
  have hc' : RimHole G (fun t => c (n - t % n)) n := by
    have := S.hc.refl 0; simpa using this
  have key : ∀ t, c (n - t % n) = c (n - (t + 1) % n + 1) ∧ P (n - t % n) = P (n - (t + 1) % n + 1) :=
    fun t => ⟨S.hc.eq_of_mod (refl_mod_succ hn), by
      rw [← S.Pmod (n - t % n), ← S.Pmod (n - (t + 1) % n + 1), refl_mod_succ hn]⟩
  refine ⟨S.F, S.Yne, S.Yc, hc', S.n6, fun t => S.cY _, fun t => by
    simp only [Nat.add_mod_right], fun t => ?_⟩
  · show (P (n - (t + 1) % n) ≠ P (n - t % n)) ↔ (XC G (yf Y) (c (n - t % n)) ∧ XC G (yf Y) (c (n - (t + 1) % n)))
    rw [(key t).1, (key t).2]
    rw [ne_comm, S.Pflip]
    tauto
theorem Std.refl (S : Std G Y c n P p k m) :
    Std G Y (fun t => c (n - t % n)) n (fun t => P (n - t % n)) p k (n - m) := by
  have hn := S.npos
  have hm := S.m2
  have hmn := S.mn
  refine ⟨S.toRim.refl, S.hp, S.k2, ?_, ?_, by omega, by omega, ?_, fun i t h1 h2 => S.off i _ h1 h2,
    S.pY, S.pnc⟩
  · simp only [Nat.zero_mod, Nat.sub_zero]; rw [S.cn]; exact S.p0
  · show p (k + 1) = c (n - (n - m) % n)
    rw [Nat.mod_eq_of_lt (by omega), show n - (n - m) = m by omega]; exact S.pm
  · show P (n - (n - m) % n) ≠ P (n - 0 % n)
    rw [Nat.mod_eq_of_lt (by omega), show n - (n - m) = m by omega, Nat.zero_mod,
      Nat.sub_zero, S.Pn]; exact S.par
theorem Std.rev (S : Std G Y c n P p k m) :
    Std G Y (fun t => c (m + t)) n (fun t => P (m + t)) (fun t => p (k + 1 - t)) k (n - m) := by
  have hm := S.m2
  have hmn := S.mn
  refine ⟨S.toRim.shift m, S.hp.rev, S.k2, ?_, ?_, by omega, by omega, ?_,
    fun i t h1 h2 => S.off _ _ (by omega) (by omega), fun i h1 h2 => S.pY _ (by omega) (by omega),
    fun i h1 h2 => S.pnc _ (by omega) (by omega)⟩
  · simp only [Nat.sub_zero, Nat.add_zero]; exact S.pm
  · simp only [Nat.sub_self]; rw [show m + (n - m) = n by omega, S.cn]; exact S.p0
  · simp only [Nat.add_zero]; rw [show m + (n - m) = n by omega, S.Pn]; exact S.par.symm
end rimops
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem ip_congr {H : SimpleGraph V} {p q : ℕ → V} {k : ℕ} (hp : IP H p k)
    (h : ∀ t, t ≤ k → p t = q t) : IP H q k :=
  ⟨fun a b ha hb hab => hp.inj a b ha hb (by rw [h a ha, h b hb]; exact hab),
   fun a b ha hb => by rw [← h a ha, ← h b hb]; exact hp.adj a b ha hb⟩
theorem ip_app {H : SimpleGraph V} {p q : ℕ → V} {k l : ℕ} (h1 : IP H p k) (h2 : IP H q l)
    (hd : ∀ i j, i ≤ k → j ≤ l → p i ≠ q j)
    (hc : ∀ i j, i ≤ k → j ≤ l → H.Adj (p i) (q j) → (i = k ∧ j = 0))
    (hj : H.Adj (p k) (q 0)) : IP H (app p k q) (k + l + 1) :=
  IP.append h1 h2 hd (fun i j hi hj' => ⟨hc i j hi hj', fun ⟨e1, e2⟩ => by rw [e1, e2]; exact hj⟩)
section rimw
variable [Fintype V] {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
theorem Rim.norm_w (S : Rim G Y c n P) (s : ℕ) {a : ℕ} (h1 : s ≤ a) (h2 : a ≤ s + n) :
    c a = c (s + (if a = s + n then 0 else a - s)) := by
  split_ifs with h
  · rw [h, Nat.add_zero, S.hc.per]
  · congr 1; omega
theorem Rim.adj_w (S : Rim G Y c n P) (s : ℕ) {a b : ℕ} (ha1 : s ≤ a) (ha2 : a ≤ s + n)
    (hb1 : s ≤ b) (hb2 : b ≤ s + n) :
    G.Adj (c a) (c b) ↔ (a + 1 = b ∨ b + 1 = a ∨ (a = s ∧ b + 1 = s + n) ∨
      (b = s ∧ a + 1 = s + n) ∨ (a = s + n ∧ b = s + 1) ∨ (b = s + n ∧ a = s + 1)) := by
  have hn := S.n6
  have hx : (if a = s + n then 0 else a - s) < n := by split_ifs <;> omega
  have hy : (if b = s + n then 0 else b - s) < n := by split_ifs <;> omega
  rw [S.norm_w s ha1 ha2, S.norm_w s hb1 hb2, S.hc.adj_win s hx hy]
  split_ifs at hx hy ⊢ <;> constructor <;> intro h <;> (try simp only [false_or, or_false] at h) <;> omega
theorem Rim.eq_w (S : Rim G Y c n P) (s : ℕ) {a b : ℕ} (ha1 : s ≤ a) (ha2 : a ≤ s + n)
    (hb1 : s ≤ b) (hb2 : b ≤ s + n) :
    c a = c b ↔ (a = b ∨ (a = s ∧ b = s + n) ∨ (a = s + n ∧ b = s)) := by
  have hn := S.n6
  constructor
  · intro h
    rw [S.norm_w s ha1 ha2, S.norm_w s hb1 hb2] at h
    have := S.hc.inj_win s (by split_ifs <;> omega) (by split_ifs <;> omega) h
    revert this; split_ifs <;> omega
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [S.hc.per]
    · rw [S.hc.per]
theorem Rim.fwd (S : Rim G Y c n P) (a L : ℕ) (hL : L + 2 ≤ n) : IP G (fun t => c (a + t)) L :=
  (S.hc.shift a).ip hL
theorem Rim.bwd (S : Rim G Y c n P) {b L : ℕ} (hLb : L ≤ b) (hL : L + 2 ≤ n) :
    IP G (fun t => c (b - t)) L :=
  ip_congr ((S.fwd (b - L) L hL).rev) (fun t ht => by congr 1; omega)
end rimw
theorem long_prism_abd {G : SimpleGraph V} (hLP : ¬ ContainsLongPrism G) (a b d : ℕ → V)
    (la lb ld : ℕ) (ha : IP G a la) (hb : IP G b lb) (hd : IP G d ld) (h1a : 1 ≤ la)
    (h1b : 1 ≤ lb) (h1d : 1 ≤ ld) (hlong : 2 ≤ la ∨ 2 ≤ lb ∨ 2 ≤ ld)
    (hab : ∀ s t, s ≤ la → t ≤ lb → a s ≠ b t ∧
      (G.Adj (a s) (b t) ↔ ((s = 0 ∧ t = 0) ∨ (s = la ∧ t = lb))))
    (had : ∀ s t, s ≤ la → t ≤ ld → a s ≠ d t ∧
      (G.Adj (a s) (d t) ↔ ((s = 0 ∧ t = 0) ∨ (s = la ∧ t = ld))))
    (hbd : ∀ s t, s ≤ lb → t ≤ ld → b s ≠ d t ∧
      (G.Adj (b s) (d t) ↔ ((s = 0 ∧ t = 0) ∨ (s = lb ∧ t = ld)))) : False := by
  have sym : ∀ (x y : ℕ → V) (lx ly : ℕ), (∀ s t, s ≤ lx → t ≤ ly → x s ≠ y t ∧
      (G.Adj (x s) (y t) ↔ ((s = 0 ∧ t = 0) ∨ (s = lx ∧ t = ly)))) →
      ∀ s t, s ≤ ly → t ≤ lx → y s ≠ x t ∧
      (G.Adj (y s) (x t) ↔ ((s = 0 ∧ t = 0) ∨ (s = ly ∧ t = lx))) := by
    intro x y lx ly h s t hs ht
    obtain ⟨h1, h2⟩ := h t s ht hs
    refine ⟨fun e => h1 e.symm, ?_⟩
    rw [G.adj_comm, h2]; tauto
  apply long_prism3 hLP ![a, b, d] ![la, lb, ld]
    (fun i => by fin_cases i <;> simpa) (fun i => by fin_cases i <;> simpa)
  · intro i j hij s t hs ht
    fin_cases i <;> fin_cases j <;> simp at hij hs ht ⊢
    · exact (hab s t hs ht).1
    · exact (had s t hs ht).1
    · exact (sym _ _ _ _ hab s t hs ht).1
    · exact (hbd s t hs ht).1
    · exact (sym _ _ _ _ had s t hs ht).1
    · exact (sym _ _ _ _ hbd s t hs ht).1
  · intro i j hij s t hs ht
    fin_cases i <;> fin_cases j <;> simp at hij hs ht ⊢
    · exact (hab s t hs ht).2
    · exact (had s t hs ht).2
    · exact (sym _ _ _ _ hab s t hs ht).2
    · exact (hbd s t hs ht).2
    · exact (sym _ _ _ _ had s t hs ht).2
    · exact (sym _ _ _ _ hbd s t hs ht).2
  · rcases hlong with h | h | h
    · exact ⟨0, by simpa⟩
    · exact ⟨1, by simpa⟩
    · exact ⟨2, by simpa⟩
theorem link_abd {G : SimpleGraph V} (hB : IsBerge G) (v : V) (a b d : ℕ → V) (la lb ld : ℕ)
    (ha : IP G a la) (hb : IP G b lb) (hd : IP G d ld)
    (hva : ∀ t, t ≤ la → v ≠ a t) (hvb : ∀ t, t ≤ lb → v ≠ b t) (hvd : ∀ t, t ≤ ld → v ≠ d t)
    (hab : ∀ s t, s ≤ la → t ≤ lb → a s ≠ b t ∧ (G.Adj (a s) (b t) ↔ (s = 0 ∧ t = 0)))
    (had : ∀ s t, s ≤ la → t ≤ ld → a s ≠ d t ∧ (G.Adj (a s) (d t) ↔ (s = 0 ∧ t = 0)))
    (hbd : ∀ s t, s ≤ lb → t ≤ ld → b s ≠ d t ∧ (G.Adj (b s) (d t) ↔ (s = 0 ∧ t = 0)))
    (na : ∃ t, t ≤ la ∧ G.Adj v (a t)) (nb : ∃ t, t ≤ lb ∧ G.Adj v (b t))
    (nd : ∃ t, t ≤ ld ∧ G.Adj v (d t)) :
    (G.Adj v (a 0) ∧ G.Adj v (b 0)) ∨ (G.Adj v (a 0) ∧ G.Adj v (d 0)) ∨
      (G.Adj v (b 0) ∧ G.Adj v (d 0)) := by
  have sym : ∀ (x y : ℕ → V) (lx ly : ℕ), (∀ s t, s ≤ lx → t ≤ ly → x s ≠ y t ∧
      (G.Adj (x s) (y t) ↔ (s = 0 ∧ t = 0))) →
      ∀ s t, s ≤ ly → t ≤ lx → y s ≠ x t ∧ (G.Adj (y s) (x t) ↔ (s = 0 ∧ t = 0)) := by
    intro x y lx ly h s t hs ht
    obtain ⟨h1, h2⟩ := h t s ht hs
    refine ⟨fun e => h1 e.symm, ?_⟩
    rw [G.adj_comm, h2]; tauto
  obtain ⟨i, j, hij, hi, hj⟩ := link_triangle hB v ![a, b, d] ![la, lb, ld]
    (fun i => by fin_cases i <;> simpa)
    (fun i t ht => by fin_cases i <;> simp at ht ⊢ <;> solve_by_elim)
    (by
      intro i j hij s t hs ht
      fin_cases i <;> fin_cases j <;> simp at hij hs ht ⊢
      · exact (hab s t hs ht).1
      · exact (had s t hs ht).1
      · exact (sym _ _ _ _ hab s t hs ht).1
      · exact (hbd s t hs ht).1
      · exact (sym _ _ _ _ had s t hs ht).1
      · exact (sym _ _ _ _ hbd s t hs ht).1)
    (by
      intro i j hij s t hs ht
      fin_cases i <;> fin_cases j <;> simp at hij hs ht ⊢
      · exact (hab s t hs ht).2
      · exact (had s t hs ht).2
      · exact (sym _ _ _ _ hab s t hs ht).2
      · exact (hbd s t hs ht).2
      · exact (sym _ _ _ _ had s t hs ht).2
      · exact (sym _ _ _ _ hbd s t hs ht).2)
    (fun i => by fin_cases i <;> simpa)
  fin_cases i <;> fin_cases j <;> simp at hij hi hj ⊢ <;> tauto
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
section w6
variable [Fintype V] {G : SimpleGraph V} {Y : Set V} {c : ℕ → V} {n : ℕ} {P : ℕ → Bool}
  {p : ℕ → V} {k m : ℕ}
theorem Rim.eq0 (S : Rim G Y c n P) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    c a = c b ↔ (a = b ∨ (a = 0 ∧ b = n) ∨ (a = n ∧ b = 0)) := by
  have := S.eq_w 0 (Nat.zero_le a) (by omega) (Nat.zero_le b) (by omega)
  simpa using this
theorem Rim.adj0 (S : Rim G Y c n P) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    G.Adj (c a) (c b) ↔ (a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b + 1 = n) ∨
      (b = 0 ∧ a + 1 = n) ∨ (a = n ∧ b = 1) ∨ (b = n ∧ a = 1)) := by
  have := S.adj_w 0 (Nat.zero_le a) (by omega) (Nat.zero_le b) (by omega)
  simpa using this
theorem Rim.no_tri (S : Rim G Y c n P) {x y z : ℕ} (h1 : G.Adj (c x) (c y))
    (h2 : G.Adj (c y) (c z)) (h3 : G.Adj (c x) (c z)) : False := by
  rw [← S.cmod x, ← S.cmod y] at h1
  rw [← S.cmod y, ← S.cmod z] at h2
  rw [← S.cmod x, ← S.cmod z] at h3
  have hx := Nat.mod_lt x S.npos
  have hy := Nat.mod_lt y S.npos
  have hz := Nat.mod_lt z S.npos
  rw [S.c_adj hx hy] at h1
  rw [S.c_adj hy hz] at h2
  rw [S.c_adj hx hz] at h3
  have := S.n6
  omega
theorem Std.prism01 (S : Std G Y c n P p k m) {a : ℕ} (ha : 2 ≤ a) (ha' : a + 2 ≤ n)
    (h11 : G.Adj (p 1) (c 1)) (hka : G.Adj (p k) (c a)) (hka1 : G.Adj (p k) (c (a + 1)))
    (n1 : ∀ t, G.Adj (p 1) (c t) → c t = c 0 ∨ c t = c 1)
    (ni : ∀ i t, 2 ≤ i → i + 1 ≤ k → ¬ G.Adj (p i) (c t))
    (nk : ∀ t, G.Adj (p k) (c t) → c t = c a ∨ c t = c (a + 1)) : False := by
  have hk := S.k2
  have hn := S.n6
  have h10 : G.Adj (p 1) (c 0) := by
    rw [← S.p0]; exact (S.p_adj (by omega) (by omega)).mpr (Or.inr rfl)
  refine long_prism_abd S.F.1.2.1 (fun t => p (1 + t)) (fun t => c (1 + t)) (fun t => c (n - t))
    (k - 1) (a - 1) (n - a - 1) (S.hp.sub 1 k (by omega) (by omega)) (S.fwd 1 (a - 1) (by omega))
    (S.bwd (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_
  · intro s t hs ht
    refine ⟨S.off _ _ (by omega) (by omega), ⟨fun hadj => ?_, ?_⟩⟩
    · by_cases hs0 : s = 0
      · subst hs0
        rcases n1 _ hadj with h | h
        · rw [S.eq0 (by omega) (by omega)] at h; omega
        · rw [S.eq0 (by omega) (by omega)] at h; omega
      · by_cases hsk : 1 + s = k
        · rw [hsk] at hadj
          rcases nk _ hadj with h | h
          · rw [S.eq0 (by omega) (by omega)] at h; omega
          · rw [S.eq0 (by omega) (by omega)] at h; omega
        · exact absurd hadj (ni _ _ (by omega) (by omega))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h11
      · rw [show 1 + (k - 1) = k by omega, show 1 + (a - 1) = a by omega]; exact hka
  · intro s t hs ht
    refine ⟨S.off _ _ (by omega) (by omega), ⟨fun hadj => ?_, ?_⟩⟩
    · by_cases hs0 : s = 0
      · subst hs0
        rcases n1 _ hadj with h | h
        · rw [S.eq0 (by omega) (by omega)] at h; omega
        · rw [S.eq0 (by omega) (by omega)] at h; omega
      · by_cases hsk : 1 + s = k
        · rw [hsk] at hadj
          rcases nk _ hadj with h | h
          · rw [S.eq0 (by omega) (by omega)] at h; omega
          · rw [S.eq0 (by omega) (by omega)] at h; omega
        · exact absurd hadj (ni _ _ (by omega) (by omega))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp only [Nat.add_zero, Nat.sub_zero]; rw [S.cn]; exact h10
      · rw [show 1 + (k - 1) = k by omega, show n - (n - a - 1) = a + 1 by omega]; exact hka1
  · intro s t hs ht
    refine ⟨fun h => ?_, ?_⟩
    · rw [S.eq0 (by omega) (by omega)] at h; omega
    · rw [S.adj0 (by omega) (by omega)]; omega
end w6
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
structure CH [Fintype V] (G : SimpleGraph V) (c : ℕ → V) (n : ℕ) (Y : Set V) (v : V) (d i : ℕ) :
    Prop where
  F : F6 G
  hc : RimHole G c n
  n6 : 6 ≤ n
  Yne : Y.Nonempty
  Yc : IsConnectedSet Gᶜ Y
  cY : ∀ t, c t ∉ Y
  vC : ∀ t, c t ≠ v
  vY : v ∉ Y
  vc : ¬ IsCompleteTo G v Y
  d2 : 2 ≤ d
  dn : d + 2 ≤ n
  v0 : G.Adj v (c 0)
  vd : G.Adj v (c d)
  vint : ∀ t, 0 < t → t < d → ¬ G.Adj v (c t)
  id : i + 1 < d
  ie : Even i
  YP : ∀ t, t ≤ d → (IsCompleteTo G (c t) Y ↔ t = i ∨ t = i + 1)
  far : ∃ t, d + 2 ≤ t ∧ t + 2 ≤ n ∧ IsCompleteTo G (c t) Y
  min : ∀ y ∈ Y, (∀ t, t ≤ d → (G.Adj y (c t) ↔ t = i ∨ t = i + 1)) → ¬ G.Adj y v → Y = {y}
theorem vpath {G : SimpleGraph V} {c : ℕ → V} (v : V) (α β : ℕ → ℕ) (k l : ℕ)
    (hα : IP G (fun t => c (α t)) k) (hβ : IP G (fun t => c (β t)) l)
    (hd : ∀ s t, s ≤ k → t ≤ l → c (α s) ≠ c (β t))
    (hcc : ∀ s t, s ≤ k → t ≤ l → ¬ G.Adj (c (α s)) (c (β t)))
    (hva : ∀ s, s ≤ k → c (α s) ≠ v) (hvb : ∀ t, t ≤ l → c (β t) ≠ v)
    (hva' : ∀ s, s ≤ k → (G.Adj (c (α s)) v ↔ s = k))
    (hvb' : ∀ t, t ≤ l → (G.Adj v (c (β t)) ↔ t = 0)) :
    IP G (app (fun t => c (α t)) k (app (fun _ => v) 0 (fun t => c (β t)))) (k + (0 + l + 1) + 1) := by
  have h2 : IP G (app (fun _ => v) 0 (fun t => c (β t))) (0 + l + 1) :=
    ip_app (IP.single G v) hβ (fun s t hs ht e => hvb t ht e.symm)
      (fun s t hs ht hadj => ⟨by omega, (hvb' t ht).mp hadj⟩) ((hvb' 0 (by omega)).mpr rfl)
  refine ip_app hα h2 ?_ ?_ ?_
  · intro s t hs ht e
    by_cases h0 : t ≤ 0
    · rw [app_le h0] at e; exact hva s hs e
    · rw [app_gt (by omega)] at e; exact hd s (t - 0 - 1) hs (by omega) e
  · intro s t hs ht hadj
    by_cases h0 : t ≤ 0
    · rw [app_le h0] at hadj; exact ⟨(hva' s hs).mp hadj, by omega⟩
    · rw [app_gt (by omega)] at hadj; exact absurd hadj (hcc s _ hs (by omega))
  · rw [app_le (le_refl 0)]; exact (hva' k le_rfl).mpr rfl
theorem vpath_val {c : ℕ → V} (v : V) (α β : ℕ → ℕ) (k t : ℕ) :
    (t ≤ k ∧ app (fun t => c (α t)) k (app (fun _ => v) 0 (fun t => c (β t))) t = c (α t)) ∨
    (t = k + 1 ∧ app (fun t => c (α t)) k (app (fun _ => v) 0 (fun t => c (β t))) t = v) ∨
    (k + 2 ≤ t ∧ app (fun t => c (α t)) k (app (fun _ => v) 0 (fun t => c (β t))) t =
      c (β (t - k - 2))) := by
  by_cases h1 : t ≤ k
  · left; exact ⟨h1, app_le h1⟩
  · right
    rw [app_gt (by omega)]
    by_cases h2 : t - k - 1 ≤ 0
    · left; exact ⟨by omega, app_le h2⟩
    · right; refine ⟨by omega, ?_⟩; rw [app_gt (by omega)]; congr 2 <;> omega
section ch
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} {Y : Set V} {v : V}
  {d i : ℕ}
noncomputable def CH.P (S : CH G c n Y v d i) : ℕ → Bool :=
  fun t => decide (ecnt G (yf Y) c 0 t % 2 = 1)
theorem CH.B (S : CH G c n Y v d i) : IsBerge G := S.F.1.1.1
theorem CH.ac (S : CH G c n Y v d i) : AC G (yf Y) := ac_of_conn S.Yne S.Yc
theorem CH.cX (S : CH G c n Y v d i) (t : ℕ) : c t ∉ yf Y := by rw [mem_yf]; exact S.cY t
theorem CH.vX (S : CH G c n Y v d i) : v ∉ yf Y := by rw [mem_yf]; exact S.vY
theorem CH.vnx (S : CH G c n Y v d i) : ¬ XC G (yf Y) v := fun h => S.vc (xc_iff.mp h).2
theorem CH.xc (S : CH G c n Y v d i) (t : ℕ) : XC G (yf Y) (c t) ↔ IsCompleteTo G (c t) Y := by
  rw [xc_iff]; exact ⟨fun h => h.2, fun h => ⟨S.cY t, h⟩⟩
theorem CH.xP (S : CH G c n Y v d i) {t : ℕ} (ht : t ≤ d) :
    XC G (yf Y) (c t) ↔ t = i ∨ t = i + 1 := by rw [S.xc]; exact S.YP t ht
theorem CH.npos (S : CH G c n Y v d i) : 0 < n := by have := S.n6; omega
theorem CH.tot (S : CH G c n Y v d i) : ecnt G (yf Y) c 0 n % 2 = 0 := by
  obtain ⟨f, hf1, hf2, hfc⟩ := S.far
  have hi := S.id
  by_contra hodd
  exact two_only S.B S.ac S.hc S.cX (by omega) ((S.xP (by omega)).mpr (Or.inl rfl))
    ((S.xP (by omega)).mpr (Or.inr rfl)) (E := f) (by omega) (by omega) ((S.xc f).mpr hfc)
theorem CH.rim (S : CH G c n Y v d i) : Rim G Y c n S.P := by
  refine ⟨S.F, S.Yne, S.Yc, S.hc, S.n6, S.cY, fun t => ?_, fun t => ?_⟩
  · have h1 := ecnt_split G (yf Y) c (Nat.zero_le t) (show t ≤ t + n by omega)
    have h2 := ecnt_full (G := G) (X := yf Y) S.hc.per t
    have h3 := S.tot
    unfold CH.P
    simp only [decide_eq_decide]
    omega
  · have h1 := ecnt_split G (yf Y) c (Nat.zero_le t) (show t ≤ t + 1 by omega)
    unfold CH.P
    by_cases hx : XC G (yf Y) (c t) ∧ XC G (yf Y) (c (t + 1))
    · rw [ecnt_one G _ c hx] at h1
      rw [iff_true_intro hx, iff_true]
      simp only [ne_eq, decide_eq_decide]
      omega
    · rw [ecnt_zero G _ c (i := t) (j := t + 1)
        (fun s h1 h2 => by obtain rfl : s = t := (by omega); exact hx)] at h1
      rw [iff_false_intro hx, iff_false]
      simp only [ne_eq, decide_eq_decide, not_not]
      omega
theorem CH.nev (S : CH G c n Y v d i) : n % 2 = 0 := by
  have := S.hc.ihole.even S.B.1; rw [Nat.even_iff] at this; exact this
theorem CH.dev (S : CH G c n Y v d i) : d % 2 = 0 := by
  have R := S.rim
  have hd2 := S.d2
  have hdn := S.dn
  have := (R.arc_hole (a := 0) (L := d) (r := 0) (q := fun _ => v) (IP.single G v) (by omega)
    (by omega) (by omega) (fun t s _ => (S.vC s).symm) (fun t _ => S.vX) (fun t _ => S.vnx)
    (fun t s ht hs => by
      obtain rfl : t = 0 := by omega
      simp only [Nat.zero_add, true_and]
      constructor
      · intro h; by_contra hh; exact S.vint s (by omega) (by omega) h
      · rintro (rfl | rfl)
        · exact S.v0
        · exact S.vd)).1
  rw [Nat.even_iff] at this; omega
theorem CH.ie2 (S : CH G c n Y v d i) : i % 2 = 0 := Nat.even_iff.mp S.ie
theorem CH.adj (S : CH G c n Y v d i) {a b : ℕ} (ha : a < n) (hb : b < n) :
    G.Adj (c a) (c b) ↔ (a + 1 = b ∨ b + 1 = a ∨ (a + 1 = n ∧ b = 0) ∨ (b + 1 = n ∧ a = 0)) :=
  S.hc.adj_lt ha hb
theorem CH.eq (S : CH G c n Y v d i) {a b : ℕ} (ha : a < n) (hb : b < n) :
    c a = c b ↔ a = b :=
  ⟨S.hc.inj_lt ha hb, fun h => by rw [h]⟩
end ch
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
section t2
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} {Y : Set V} {v : V}
  {d i : ℕ}
theorem CH.gap_even (S : CH G c n Y v d i) {a e : ℕ} (hae : a + 2 ≤ e) (hen : e + 2 ≤ n + a)
    (ha : G.Adj v (c a)) (he : G.Adj v (c e)) (hmid : ∀ t, a < t → t < e → ¬ G.Adj v (c t)) :
    (e - a) % 2 = 0 := by
  have R := S.rim
  have hn := S.n6
  have := (R.arc_hole (a := a) (L := e - a) (r := 0) (q := fun _ => v) (IP.single G v) (by omega)
    (by omega) (by omega) (fun t s _ => (S.vC s).symm) (fun t _ => S.vX) (fun t _ => S.vnx)
    (fun t s ht hs => by
      obtain rfl : t = 0 := by omega
      constructor
      · intro h; by_contra hh; exact hmid (a + s) (by omega) (by omega) h
      · rintro (⟨-, rfl⟩ | ⟨-, hs'⟩)
        · simpa using ha
        · rw [hs', show a + (e - a) = e by omega]; exact he)).1
  rw [Nat.even_iff] at this; omega
theorem CH.not_last (S : CH G c n Y v d i)
    (hvno : ∀ t, d + 1 ≤ t → t + 2 ≤ n → ¬ G.Adj v (c t)) : ¬ G.Adj v (c (n - 1)) := by
  intro hadj
  have hn := S.n6
  have hdn := S.dn
  obtain ⟨f, hf1, hf2, -⟩ := S.far
  have hd2 := S.d2
  have := S.gap_even (a := d) (e := n - 1) (by omega) (by omega)
    S.vd hadj (fun t h1 h2 => hvno t (by omega) (by omega))
  have := S.nev
  have := S.dev
  omega
theorem CH.first (S : CH G c n Y v d i) :
    ∃ k, d + 1 ≤ k ∧ k + 2 ≤ n ∧ XC G (yf Y) (c k) ∧ k % 2 = 1 ∧
      ∀ t, t < k → t ≠ i → t ≠ i + 1 → ¬ XC G (yf Y) (c t) := by
  obtain ⟨f, hf1, hf2, hfc⟩ := S.far
  have hid := S.id
  obtain ⟨k, hk1, hk2, hkc, hkmin⟩ := exists_min (P := fun t => XC G (yf Y) (c t)) (i := d + 1)
    (j := f) ⟨f, by omega, le_rfl, (S.xc f).mpr hfc⟩
  have hnx : ∀ t, t < k → t ≠ i → t ≠ i + 1 → ¬ XC G (yf Y) (c t) := by
    intro t ht h1 h2 hx
    by_cases htd : t ≤ d
    · have := (S.xP htd).mp hx; omega
    · exact hkmin t (by omega) ht hx
  refine ⟨k, hk1, by omega, hkc, ?_, hnx⟩
  have e := h23 S.B S.ac S.hc S.cX (k - (i + 1)) (i + 1) (by omega)
    ((S.xP (by omega)).mpr (Or.inr rfl)) (by rw [show i + 1 + (k - (i + 1)) = k by omega]; exact hkc)
    ⟨n - 1, by omega, by omega, by
      rw [show i + 1 + (n - 1) = i + n by omega, S.hc.per]; exact (S.xP (by omega)).mpr (Or.inl rfl)⟩
  rw [show i + 1 + (k - (i + 1)) = k by omega] at e
  have z : ecnt G (yf Y) c (i + 1) k = 0 := by
    apply ecnt_zero
    intro t h1 h2 hh
    by_cases ht : t = i + 1
    · subst ht; exact hnx (i + 2) (by omega) (by omega) (by omega) hh.2
    · exact hnx t h2 (by omega) ht hh.1
  rw [z] at e
  have := S.ie2
  omega
theorem CH.two (S : CH G c n Y v d i) (hvno : ∀ t, d + 1 ≤ t → t + 2 ≤ n → ¬ G.Adj v (c t)) :
    False := by
  have R := S.rim
  have hn := S.n6
  have hdn := S.dn
  have hid := S.id
  have hd2 := S.d2
  have hie := S.ie2
  have hdev := S.dev
  obtain ⟨f, hf1, hf2, hfc⟩ := S.far
  obtain ⟨k, hk1, hk2, hkc, hkodd, hnx⟩ := S.first
  have hkf : k ≤ f := by
    by_contra h
    exact hnx f (by omega) (by omega) (by omega) ((S.xc f).mpr hfc)
  have hQ := vpath (G := G) (c := c) v (fun t => i - t) (fun t => d + t) i (k - d)
    (R.bwd (b := i) (L := i) le_rfl (by omega)) (R.fwd d (k - d) (by omega))
    (fun s t hs ht => by rw [Ne, S.eq (by omega) (by omega)]; omega)
    (fun s t hs ht => by rw [S.adj (by omega) (by omega)]; omega)
    (fun s _ => S.vC _) (fun t _ => S.vC _)
    (fun s hs => by
      rw [G.adj_comm]
      constructor
      · intro h; by_contra hh; exact S.vint (i - s) (by omega) (by omega) h
      · rintro rfl; rw [Nat.sub_self]; exact S.v0)
    (fun t ht => by
      constructor
      · intro h; by_contra hh; exact hvno (d + t) (by omega) (by omega) h
      · rintro rfl; simpa using S.vd)
  try dsimp only at hQ
  have hval := fun t => vpath_val (c := c) v (fun t => i - t) (fun t => d + t) i t
  try dsimp only at hval
  have hqX : ∀ t, t ≤ i + (0 + (k - d) + 1) + 1 →
      app (fun t => c (i - t)) i (app (fun _ => v) 0 (fun t => c (d + t))) t ∉ yf Y := by
    intro t _
    rcases hval t with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact S.cX _
    · exact S.vX
    · exact S.cX _
  have h0 : XC G (yf Y) (app (fun t => c (i - t)) i (app (fun _ => v) 0 (fun t => c (d + t))) 0) := by
    rcases hval 0 with ⟨-, e⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rw [e, Nat.sub_zero]; exact (S.xP (by omega)).mpr (Or.inl rfl)
    · omega
    · omega
  have hl : XC G (yf Y) (app (fun t => c (i - t)) i (app (fun _ => v) 0 (fun t => c (d + t)))
      (i + (0 + (k - d) + 1) + 1)) := by
    rcases hval (i + (0 + (k - d) + 1) + 1) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, e⟩
    · omega
    · omega
    · rw [e, show d + (i + (0 + (k - d) + 1) + 1 - i - 2) = k by omega]; exact hkc
  have hint : ∀ t, 0 < t → t < i + (0 + (k - d) + 1) + 1 →
      ¬ XC G (yf Y) (app (fun t => c (i - t)) i (app (fun _ => v) 0 (fun t => c (d + t))) t) := by
    intro t h1 h2
    rcases hval t with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact hnx _ (by omega) (by omega) (by omega)
    · exact S.vnx
    · exact hnx _ (by omega) (by omega) (by omega)
  have hl3 := R.len3 hQ (by omega) (Nat.odd_iff.mpr (by omega)) hqX h0 hl hint
  obtain ⟨t, ht1, ht2, hadj⟩ := R.path_adj hQ (by omega) (Nat.odd_iff.mpr (by omega)) hqX h0 hl
    hint ((S.xc f).mpr hfc)
  rcases hval t with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] at hadj
  · omega
  · exact hvno f (by omega) (by omega) (G.adj_symm hadj)
  · rw [S.adj (by omega) (by omega)] at hadj; omega
end t2
theorem c1_two_proof {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : F6 G)
    (c : ℕ → V) (n : ℕ) (hn : 6 ≤ n) (hper : ∀ t, c (t + n) = c t)
    (hinj : ∀ a b, c a = c b → a % n = b % n)
    (hadj : ∀ a b, G.Adj (c a) (c b) ↔ ((a + 1) % n = b % n ∨ (b + 1) % n = a % n))
    (Y : Set V) (hYne : Y.Nonempty) (hYc : IsConnectedSet Gᶜ Y) (hYC : ∀ t, c t ∉ Y)
    (v : V) (hvC : ∀ t, c t ≠ v) (hvY : v ∉ Y) (hvc : ¬ IsCompleteTo G v Y)
    (d i : ℕ) (hd2 : 2 ≤ d) (hdn : d + 2 ≤ n) (hv0 : G.Adj v (c 0)) (hvd : G.Adj v (c d))
    (hvint : ∀ t, 0 < t → t < d → ¬ G.Adj v (c t))
    (hid : i + 1 < d) (hie : Even i)
    (hYP : ∀ t, t ≤ d → (IsCompleteTo G (c t) Y ↔ t = i ∨ t = i + 1))
    (hfar : ∃ t, d + 2 ≤ t ∧ t + 2 ≤ n ∧ IsCompleteTo G (c t) Y)
    (hmin : ∀ y ∈ Y, (∀ t, t ≤ d → (G.Adj y (c t) ↔ t = i ∨ t = i + 1)) → ¬ G.Adj y v →
      Y = {y})
    (hvno : ∀ t, d + 1 ≤ t → t + 2 ≤ n → ¬ G.Adj v (c t)) : False :=
  CH.two ⟨hG, ⟨by omega, hper, hinj, hadj⟩, hn, hYne, hYc, hYC, hvC, hvY, hvc, hd2, hdn, hv0, hvd,
    hvint, hid, hie, hYP, hfar, hmin⟩ hvno
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem vpath' {G : SimpleGraph V} {c : ℕ → V} (v : V) (α β : ℕ → ℕ) (k l : ℕ)
    (hα : IP G (fun t => c (α t)) k) (hβ : IP G (fun t => c (β t)) l)
    (hd : ∀ s t, s ≤ k → t ≤ l → c (α s) ≠ c (β t))
    (hcc : ∀ s t, s ≤ k → t ≤ l → ¬ G.Adj (c (α s)) (c (β t)))
    (hva : ∀ s, s ≤ k → c (α s) ≠ v) (hvb : ∀ t, t ≤ l → c (β t) ≠ v)
    (hva' : ∀ s, s ≤ k → (G.Adj (c (α s)) v ↔ s = k))
    (hvb' : ∀ t, t ≤ l → (G.Adj v (c (β t)) ↔ t = 0)) :
    ∃ q : ℕ → V, IP G q (k + l + 2) ∧ ∀ t, (t ≤ k ∧ q t = c (α t)) ∨ (t = k + 1 ∧ q t = v) ∨
      (k + 2 ≤ t ∧ q t = c (β (t - k - 2))) := by
  have h := vpath v α β k l hα hβ hd hcc hva hvb hva' hvb'
  rw [show k + (0 + l + 1) + 1 = k + l + 2 by omega] at h
  exact ⟨_, h, fun t => vpath_val v α β k t⟩
theorem ecnt_congrX {G : SimpleGraph V} {X X' : Finset V} {p : ℕ → V} {a b : ℕ}
    (h : ∀ t, a ≤ t → t < b →
      ((XC G X (p t) ∧ XC G X (p (t + 1))) ↔ (XC G X' (p t) ∧ XC G X' (p (t + 1))))) :
    ecnt G X p a b = ecnt G X' p a b := by
  unfold ecnt
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mem_Ico] at ht
  by_cases h1 : XC G X (p t) ∧ XC G X (p (t + 1))
  · rw [if_pos h1, if_pos ((h t ht.1 ht.2).mp h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 ((h t ht.1 ht.2).mpr h2))]
theorem tot_even_nonadj {G : SimpleGraph V} (hB : IsBerge G) {X : Finset V} (hX : AC G X)
    {c : ℕ → V} {n : ℕ} (hc : RimHole G c n) (hcX : ∀ t, c t ∉ X) {x y : ℕ} (hx : x < n)
    (hy : y < n) (hxy : x ≠ y) (hna : ¬ G.Adj (c x) (c y)) (hcx : XC G X (c x))
    (hcy : XC G X (c y)) : ecnt G X c 0 n % 2 = 0 := by
  have hn4 := hc.four
  by_contra hodd
  have hodd' : ecnt G X c 0 n % 2 = 1 := by omega
  obtain ⟨s, -, hs, h1, h2⟩ := ecnt_pos G X c hodd'
  rw [hc.adj_lt hx hy] at hna
  have key : ∀ w, w < n → XC G X (c w) → w ≠ s → w ≠ (if s + 1 = n then 0 else s + 1) → False := by
    intro w hw hcw h1' h2'
    by_cases hws : s < w
    · exact two_only hB hX hc hcX hodd' h1 h2 (E := w) (by split_ifs at h2' <;> omega) (by omega) hcw
    · exact two_only hB hX hc hcX hodd' h1 h2 (E := w + n) (by split_ifs at h2' <;> omega)
        (by omega) (by rw [hc.per]; exact hcw)
  by_cases hxs : x ≠ s ∧ x ≠ (if s + 1 = n then 0 else s + 1)
  · exact key x hx hcx hxs.1 hxs.2
  by_cases hys : y ≠ s ∧ y ≠ (if s + 1 = n then 0 else s + 1)
  · exact key y hy hcy hys.1 hys.2
  split_ifs at hxs hys <;> omega
section t3
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} {Y : Set V} {v : V}
  {d i : ℕ}
theorem CH.far_path (S : CH G c n Y v d i)
    (hvfar : ∃ t, d + 2 ≤ t ∧ t + 2 ≤ n ∧ G.Adj v (c t)) :
    ∃ (β : ℕ → ℕ) (L : ℕ), IP G (fun t => c (β t)) L ∧
      (∀ t, t ≤ L → d + 2 ≤ β t ∧ β t + 2 ≤ n) ∧ (∀ t, t ≤ L → (G.Adj v (c (β t)) ↔ t = 0)) ∧
      (∀ t, t ≤ L → (XC G (yf Y) (c (β t)) ↔ t = L)) := by
  have R := S.rim
  have hn := S.n6
  obtain ⟨g0, hg1, hg2, hvg0⟩ := hvfar
  obtain ⟨f0, hf1, hf2, hfc0⟩ := S.far
  rcases le_or_gt g0 f0 with hle | hlt
  · obtain ⟨f, hfa, hfb, hfc, hfmin⟩ := exists_min (P := fun t => XC G (yf Y) (c t)) (i := g0)
      (j := f0) ⟨f0, hle, le_rfl, (S.xc f0).mpr hfc0⟩
    obtain ⟨g, hga, hgb, hvg, hgmax⟩ := exists_max (P := fun t => G.Adj v (c t)) (i := g0) (j := f)
      ⟨g0, le_rfl, hfa, hvg0⟩
    refine ⟨fun t => g + t, f - g, R.fwd g (f - g) (by omega), fun t ht => by dsimp only; constructor <;> omega,
      fun t ht => ⟨fun h => ?_, fun h => ?_⟩, fun t ht => ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
      try dsimp only at h ⊢
    · by_contra h0; exact hgmax (g + t) (by omega) (by omega) h
    · subst h; simpa using hvg
    · by_contra h0; exact hfmin (g + t) (by omega) (by omega) h
    · rw [h, show g + (f - g) = f by omega]; exact hfc
  · obtain ⟨f, hfa, hfb, hfc, hfmax⟩ := exists_max (P := fun t => XC G (yf Y) (c t)) (i := f0)
      (j := g0) ⟨f0, le_rfl, hlt.le, (S.xc f0).mpr hfc0⟩
    obtain ⟨g, hga, hgb, hvg, hgmin⟩ := exists_min (P := fun t => G.Adj v (c t)) (i := f) (j := g0)
      ⟨g0, hfb, le_rfl, hvg0⟩
    refine ⟨fun t => g - t, g - f, R.bwd (b := g) (L := g - f) (by omega) (by omega),
      fun t ht => by dsimp only; constructor <;> omega,
      fun t ht => ⟨fun h => ?_, fun h => ?_⟩, fun t ht => ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
      try dsimp only at h ⊢
    · by_contra h0; exact hgmin (g - t) (by omega) (by omega) h
    · subst h; simpa using hvg
    · by_contra h0; exact hfmax (g - t) (by omega) (by omega) h
    · rw [h, show g - (g - f) = f by omega]; exact hfc
theorem CH.far_case (S : CH G c n Y v d i)
    (hvfar : ∃ t, d + 2 ≤ t ∧ t + 2 ≤ n ∧ G.Adj v (c t)) : False := by
  have R := S.rim
  have hn := S.n6
  have hdn := S.dn
  have hid := S.id
  have hd2 := S.d2
  have hie := S.ie2
  have hdev := S.dev
  obtain ⟨β, L, hβ, hβr, hβv, hβx⟩ := S.far_path hvfar
  obtain ⟨q1, hq1, hq1v⟩ := vpath' (G := G) (c := c) v (fun t => i - t) β i L
    (R.bwd (b := i) (L := i) le_rfl (by omega)) hβ
    (fun s t hs ht => by have := hβr t ht; rw [Ne, S.eq (by omega) (by omega)]; omega)
    (fun s t hs ht => by have := hβr t ht; rw [S.adj (by omega) (by omega)]; omega)
    (fun s _ => S.vC _) (fun t _ => S.vC _)
    (fun s hs => by
      rw [G.adj_comm]
      constructor
      · intro h; by_contra hh; exact S.vint (i - s) (by omega) (by omega) h
      · rintro rfl; rw [Nat.sub_self]; exact S.v0)
    hβv
  have hLev : L % 2 = 0 := by
    have hq1X : ∀ t, t ≤ i + L + 2 → q1 t ∉ yf Y := by
      intro t _
      rcases hq1v t with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      · exact S.cX _
      · exact S.vX
      · exact S.cX _
    have h0 : XC G (yf Y) (q1 0) := by
      rcases hq1v 0 with ⟨-, e⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rw [e]; (try dsimp only); rw [Nat.sub_zero]; exact (S.xP (by omega)).mpr (Or.inl rfl)
      · omega
      · omega
    have hl : XC G (yf Y) (q1 (i + L + 2)) := by
      rcases hq1v (i + L + 2) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, e⟩
      · omega
      · omega
      · rw [e, show i + L + 2 - i - 2 = L by omega]; exact (hβx L le_rfl).mpr rfl
    have hint : ∀ t, 0 < t → t < i + L + 2 → ¬ XC G (yf Y) (q1 t) := by
      intro t h1 h2 hx
      rcases hq1v t with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] at hx <;> try dsimp only at hx
      · have := (S.xP (by omega)).mp hx; omega
      · exact S.vnx hx
      · have := (hβx _ (by omega)).mp hx; omega
    have hvn : ∀ t, 0 < t → t < i + L + 2 → ¬ G.Adj (c (i + 1)) (q1 t) := by
      intro t h1 h2 hx
      rcases hq1v t with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] at hx <;> try dsimp only at hx
      · rw [S.adj (by omega) (by omega)] at hx; omega
      · exact S.vint (i + 1) (by omega) (by omega) (G.adj_symm hx)
      · have := hβr (t - i - 2) (by omega)
        rw [S.adj (by omega) (by omega)] at hx; omega
    have := R.path_even hq1 (by omega) hq1X h0 hl hint ((S.xP (by omega)).mpr (Or.inr rfl)) hvn
    rw [Nat.even_iff] at this; omega
  obtain ⟨q2, hq2, hq2v⟩ := vpath' (G := G) (c := c) v (fun t => i + 1 + t) β (d - i - 1) L
    (R.fwd (i + 1) (d - i - 1) (by omega)) hβ
    (fun s t hs ht => by have := hβr t ht; rw [Ne, S.eq (by omega) (by omega)]; omega)
    (fun s t hs ht => by have := hβr t ht; rw [S.adj (by omega) (by omega)]; omega)
    (fun s _ => S.vC _) (fun t _ => S.vC _)
    (fun s hs => by
      rw [G.adj_comm]
      constructor
      · intro h; by_contra hh; exact S.vint (i + 1 + s) (by omega) (by omega) h
      · rintro rfl; rw [show i + 1 + (d - i - 1) = d by omega]; exact S.vd)
    hβv
  have hq2X : ∀ t, t ≤ d - i - 1 + L + 2 → q2 t ∉ yf Y := by
    intro t _
    rcases hq2v t with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact S.cX _
    · exact S.vX
    · exact S.cX _
  have h20 : XC G (yf Y) (q2 0) := by
    rcases hq2v 0 with ⟨-, e⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rw [e]; (try dsimp only); rw [Nat.add_zero]; exact (S.xP (by omega)).mpr (Or.inr rfl)
    · omega
    · omega
  have h2l : XC G (yf Y) (q2 (d - i - 1 + L + 2)) := by
    rcases hq2v (d - i - 1 + L + 2) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, e⟩
    · omega
    · omega
    · rw [e, show d - i - 1 + L + 2 - (d - i - 1) - 2 = L by omega]; exact (hβx L le_rfl).mpr rfl
  have h2int : ∀ t, 0 < t → t < d - i - 1 + L + 2 → ¬ XC G (yf Y) (q2 t) := by
    intro t h1 h2 hx
    rcases hq2v t with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] at hx <;> try dsimp only at hx
    · have := (S.xP (by omega)).mp hx; omega
    · exact S.vnx hx
    · have := (hβx _ (by omega)).mp hx; omega
  have hodd2 : Odd (d - i - 1 + L + 2) := Nat.odd_iff.mpr (by omega)
  have hl3 := R.len3 hq2 (by omega) hodd2 hq2X h20 h2l h2int
  have hL0 : L = 0 := by omega
  have hdi : d = i + 2 := by omega
  have hi0 : i = 0 := by
    obtain ⟨t, ht1, ht2, hadj⟩ := R.path_adj hq2 (by omega) hodd2 hq2X h20 h2l h2int
      ((S.xP (by omega)).mpr (Or.inl rfl))
    rcases hq2v t with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] at hadj <;> try dsimp only at hadj
    · rw [S.adj (by omega) (by omega)] at hadj; omega
    · by_contra hi; exact S.vint i (by omega) (by omega) (G.adj_symm hadj)
    · omega
  subst hi0
  subst hdi
  subst hL0
  have hD : ∀ t, t < n → XC G (yf Y) (c t) → t ≠ 1 → t ≠ 3 → G.Adj v (c t) := by
    intro t ht hx h1 h3
    obtain ⟨s, hs1, hs2, hadj⟩ := R.path_adj hq2 (by omega) hodd2 hq2X h20 h2l h2int hx
    rcases hq2v s with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] at hadj <;> try dsimp only at hadj
    · rw [S.adj ht (by omega)] at hadj; omega
    · exact G.adj_symm hadj
    · omega
  have hf := hβr 0 le_rfl
  have hvf : G.Adj v (c (β 0)) := (hβv 0 le_rfl).mpr rfl
  have hxf : XC G (yf Y) (c (β 0)) := (hβx 0 le_rfl).mpr rfl
  have hvc := S.vc
  unfold IsCompleteTo at hvc
  push Not at hvc
  obtain ⟨y0, hy0, hny0⟩ := hvc
  have hX'c : IsConnectedSet Gᶜ (insert v Y) :=
    conn_insert S.Yc hy0 (by rw [SimpleGraph.compl_adj]; exact ⟨fun e => S.vY (e ▸ hy0), hny0⟩)
  have hAC' : AC G (yf (insert v Y)) := ac_of_conn (Set.insert_nonempty v Y) hX'c
  have hxc' : ∀ t, XC G (yf (insert v Y)) (c t) ↔ XC G (yf Y) (c t) ∧ G.Adj (c t) v := by
    intro t
    rw [xc_iff, xc_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun h => h1 (Or.inr h), fun x hx => h2 x (Or.inr hx)⟩, h2 v (Or.inl rfl)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun h => ?_, fun x hx => ?_⟩
      · rcases h with h | h
        · exact S.vC t h
        · exact h1 h
      · rcases hx with rfl | hx
        · exact h3
        · exact h2 x hx
  have hcX' : ∀ t, c t ∉ yf (insert v Y) := by
    intro t h
    rw [mem_yf] at h
    rcases h with h | h
    · exact S.vC t h
    · exact S.cY t h
  have x0 : XC G (yf Y) (c 0) := (S.xP (by omega)).mpr (Or.inl rfl)
  have x1 : XC G (yf Y) (c 1) := (S.xP (by omega)).mpr (Or.inr rfl)
  have nx2 : ¬ XC G (yf Y) (c 2) := fun h => by have := (S.xP (by omega)).mp h; omega
  have tX' := tot_even_nonadj S.B hAC' S.hc hcX' (x := 0) (y := β 0) (by omega) (by omega)
    (by omega) (by rw [S.adj (by omega) (by omega)]; omega)
    ((hxc' 0).mpr ⟨x0, G.adj_symm S.v0⟩) ((hxc' _).mpr ⟨hxf, G.adj_symm hvf⟩)
  have tY := S.tot
  have hc34 : XC G (yf Y) (c 3) ∧ XC G (yf Y) (c 4) ∧ ¬ G.Adj v (c 3) := by
    by_contra hneg
    have e1 := ecnt_split G (yf Y) c (show 0 ≤ 1 by omega) (show 1 ≤ n by omega)
    have e2 := ecnt_split G (yf (insert v Y)) c (show 0 ≤ 1 by omega) (show 1 ≤ n by omega)
    have e3 := ecnt_one G (yf Y) c (i := 0) ⟨x0, x1⟩
    have e4 : ecnt G (yf (insert v Y)) c 0 1 = 0 := by
      apply ecnt_zero
      intro t h1 h2 hh
      obtain rfl : t = 0 := by omega
      exact S.vint 1 (by omega) (by omega) (G.adj_symm ((hxc' 1).mp hh.2).2)
    have e5 : ecnt G (yf Y) c 1 n = ecnt G (yf (insert v Y)) c 1 n := by
      apply ecnt_congrX
      intro t h1 h2
      rw [hxc', hxc']
      constructor
      · rintro ⟨ha, hb⟩
        have ht2 : t ≠ 2 := fun h => nx2 (h ▸ ha)
        have ht1 : t ≠ 1 := fun h => nx2 (by rw [h] at hb; exact hb)
        refine ⟨⟨ha, ?_⟩, ⟨hb, ?_⟩⟩
        · by_cases ht3 : t = 3
          · subst ht3
            by_contra hn3
            exact hneg ⟨ha, hb, fun h => hn3 (G.adj_symm h)⟩
          · exact G.adj_symm (hD t h2 ha ht1 ht3)
        · by_cases htn : t + 1 = n
          · rw [htn, show n = 0 + n by omega, S.hc.per]; exact G.adj_symm S.v0
          · exact G.adj_symm (hD (t + 1) (by omega) hb (by omega) (by omega))
      · rintro ⟨⟨ha, -⟩, ⟨hb, -⟩⟩
        exact ⟨ha, hb⟩
    simp only [Nat.zero_add] at e3
    omega
  obtain ⟨x3, x4, hnv3⟩ := hc34
  have hv4 : G.Adj v (c 4) := hD 4 (by omega) x4 (by omega) (by omega)
  have a12 : G.Adj (c 1) (c 2) := by rw [S.adj (by omega) (by omega)]; omega
  have a23 : G.Adj (c 2) (c 3) := by rw [S.adj (by omega) (by omega)]; omega
  have a34 : G.Adj (c 3) (c 4) := by rw [S.adj (by omega) (by omega)]; omega
  have a01 : G.Adj (c 0) (c 1) := by rw [S.adj (by omega) (by omega)]; omega
  have n13 : ¬ G.Adj (c 1) (c 3) := by rw [S.adj (by omega) (by omega)]; omega
  have n14 : ¬ G.Adj (c 1) (c 4) := by rw [S.adj (by omega) (by omega)]; omega
  have n24 : ¬ G.Adj (c 2) (c 4) := by rw [S.adj (by omega) (by omega)]; omega
  have n02 : ¬ G.Adj (c 0) (c 2) := by rw [S.adj (by omega) (by omega)]; omega
  have n03 : ¬ G.Adj (c 0) (c 3) := by rw [S.adj (by omega) (by omega)]; omega
  have n04 : ¬ G.Adj (c 0) (c 4) := by rw [S.adj (by omega) (by omega)]; omega
  have nv1 : ¬ G.Adj v (c 1) := S.vint 1 (by omega) (by omega)
  have av0 := S.v0
  have av2 := S.vd
  have e01 : c 0 ≠ c 1 := by rw [Ne, S.eq (by omega) (by omega)]; omega
  have e02 : c 0 ≠ c 2 := by rw [Ne, S.eq (by omega) (by omega)]; omega
  have e03 : c 0 ≠ c 3 := by rw [Ne, S.eq (by omega) (by omega)]; omega
  have e04 : c 0 ≠ c 4 := by rw [Ne, S.eq (by omega) (by omega)]; omega
  have e12 : c 1 ≠ c 2 := by rw [Ne, S.eq (by omega) (by omega)]; omega
  have e13 : c 1 ≠ c 3 := by rw [Ne, S.eq (by omega) (by omega)]; omega
  have e14 : c 1 ≠ c 4 := by rw [Ne, S.eq (by omega) (by omega)]; omega
  have e23 : c 2 ≠ c 3 := by rw [Ne, S.eq (by omega) (by omega)]; omega
  have e24 : c 2 ≠ c 4 := by rw [Ne, S.eq (by omega) (by omega)]; omega
  have e34 : c 3 ≠ c 4 := by rw [Ne, S.eq (by omega) (by omega)]; omega
  have ev : ∀ t, c t ≠ v := S.vC
  have nxv := S.vnx
  let c' : ℕ → V := fun t => if t = 0 then c 1 else if t = 1 then c 2 else if t = 2 then c 3 else
    if t = 3 then c 4 else if t = 4 then v else c 0
  let f' : ℕ → V := fun t => if t = 0 then c 2 else v
  have S3 : S153 G (yf Y) c' 6 1 2 4 f' 1 := by
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b ha hb hab
      interval_cases a <;> interval_cases b <;> simp [c', ev, e01, e02, e03, e04, e12, e13, e14,
        e23, e24, e34, e01.symm, e02.symm, e03.symm, e04.symm, e12.symm, e13.symm, e14.symm,
        e23.symm, e24.symm, e34.symm, (ev _).symm] at hab ⊢
    · intro a b ha hb h1 h2
      interval_cases a <;> interval_cases b <;> simp [c', a12, a23, a34, a01, n13, n14, n24, n02, n03,
        n04, nv1, av0, av2, hv4, hnv3, SimpleGraph.adj_comm] at h1 h2 ⊢
    · intro a ha
      interval_cases a <;> simp [c', S.cX, S.vX]
    · intro a ha
      interval_cases a <;> simp [c', x0, x1, nx2, x3, x4, nxv]
    · refine ⟨fun a b ha hb hab => ?_, fun a b ha hb => ?_⟩
      · interval_cases a <;> interval_cases b <;> simp [f', ev, (ev _).symm] at hab ⊢
      · interval_cases a <;> interval_cases b <;> simp [f', av2, SimpleGraph.adj_comm]
    · simp [f', c']
    · simp [f', c']
    · intro t ht
      interval_cases t <;> simp [f', S.cX, S.vX]
    · intro t ht
      interval_cases t <;> simp [f', nx2, nxv]
    · intro t a h0 h1; omega
    · intro t a h0 h1; omega
  exact S3.false S.F S.Yne S.Yc
end t3
theorem c1_far_proof {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : F6 G)
    (c : ℕ → V) (n : ℕ) (hn : 6 ≤ n) (hper : ∀ t, c (t + n) = c t)
    (hinj : ∀ a b, c a = c b → a % n = b % n)
    (hadj : ∀ a b, G.Adj (c a) (c b) ↔ ((a + 1) % n = b % n ∨ (b + 1) % n = a % n))
    (Y : Set V) (hYne : Y.Nonempty) (hYc : IsConnectedSet Gᶜ Y) (hYC : ∀ t, c t ∉ Y)
    (v : V) (hvC : ∀ t, c t ≠ v) (hvY : v ∉ Y) (hvc : ¬ IsCompleteTo G v Y)
    (d i : ℕ) (hd2 : 2 ≤ d) (hdn : d + 2 ≤ n) (hv0 : G.Adj v (c 0)) (hvd : G.Adj v (c d))
    (hvint : ∀ t, 0 < t → t < d → ¬ G.Adj v (c t))
    (hid : i + 1 < d) (hie : Even i)
    (hYP : ∀ t, t ≤ d → (IsCompleteTo G (c t) Y ↔ t = i ∨ t = i + 1))
    (hfar : ∃ t, d + 2 ≤ t ∧ t + 2 ≤ n ∧ IsCompleteTo G (c t) Y)
    (hmin : ∀ y ∈ Y, (∀ t, t ≤ d → (G.Adj y (c t) ↔ t = i ∨ t = i + 1)) → ¬ G.Adj y v →
      Y = {y})
    (hvfar : ∃ t, d + 2 ≤ t ∧ t + 2 ≤ n ∧ G.Adj v (c t)) : False :=
  CH.far_case ⟨hG, ⟨by omega, hper, hinj, hadj⟩, hn, hYne, hYc, hYC, hvC, hvY, hvc, hd2, hdn, hv0,
    hvd, hvint, hid, hie, hYP, hfar, hmin⟩ hvfar
end SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.S16
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : F6 G)
    (c : ℕ → V) (n : ℕ) (hn : 6 ≤ n) (hper : ∀ t, c (t + n) = c t)
    (hinj : ∀ a b, c a = c b → a % n = b % n)
    (hadj : ∀ a b, G.Adj (c a) (c b) ↔ ((a + 1) % n = b % n ∨ (b + 1) % n = a % n))
    (Y : Set V) (hYne : Y.Nonempty) (hYc : IsConnectedSet Gᶜ Y) (hYC : ∀ t, c t ∉ Y)
    (v : V) (hvC : ∀ t, c t ≠ v) (hvY : v ∉ Y) (hvc : ¬ IsCompleteTo G v Y)
    (d i : ℕ) (hd2 : 2 ≤ d) (hdn : d + 2 ≤ n) (hv0 : G.Adj v (c 0)) (hvd : G.Adj v (c d))
    (hvint : ∀ t, 0 < t → t < d → ¬ G.Adj v (c t))
    (hid : i + 1 < d) (hie : Even i)
    (hYP : ∀ t, t ≤ d → (IsCompleteTo G (c t) Y ↔ t = i ∨ t = i + 1))
    (hfar : ∃ t, d + 2 ≤ t ∧ t + 2 ≤ n ∧ IsCompleteTo G (c t) Y)
    (hmin : ∀ y ∈ Y, (∀ t, t ≤ d → (G.Adj y (c t) ↔ t = i ∨ t = i + 1)) → ¬ G.Adj y v →
      Y = {y})
    (hvfar : ∃ t, d + 2 ≤ t ∧ t + 2 ≤ n ∧ G.Adj v (c t)) : False :=
  SPGT.S16.L.c1_far_proof G hG c n hn hper hinj hadj Y hYne hYc hYC v hvC hvY hvc d i hd2 hdn hv0 hvd hvint hid hie hYP hfar hmin hvfar
