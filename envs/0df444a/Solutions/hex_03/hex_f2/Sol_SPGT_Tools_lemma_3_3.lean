-- Prove2me | solution 1 for SPGT.Tools.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:05:25.518517+00:00
-- url     : https://prove2.me/submissions/efa7f524-d650-438c-86c6-72cd691f5ceb

import Mathlib
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
open StrongPerfectGraph.Main SPGT SPGT.RR
namespace TOOLSAux
section L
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
end L
theorem isInducedPath_reverse {V : Type*} (G : SimpleGraph V) (P : List V) :
    IsInducedPath G P.reverse ↔ IsInducedPath G P := by
  suffices h : ∀ P : List V, IsInducedPath G P → IsInducedPath G P.reverse by
    exact ⟨fun h' => by simpa using h _ h', h P⟩
  intro P ⟨hne, hnd, hadj⟩
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hadj ⟨P.length - 1 - i, by omega⟩ ⟨P.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]; omega
theorem succ_mod_iff {x y n : ℕ} (hx : x < n) (hy : y < n) :
    (x + 1) % n = y ↔ (x + 1 = y ∨ (x + 1 = n ∧ y = 0)) := by
  rcases Nat.lt_or_ge (x + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show x + 1 = n by omega, Nat.mod_self]; omega
theorem isHole_reverse {V : Type*} (G : SimpleGraph V) (c : List V) (h : IsHole G c) :
    IsHole G c.reverse := by
  obtain ⟨h4, hnd, hadj⟩ := h
  refine ⟨by simpa using h4, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_reverse] at hi hj ⊢
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hadj ⟨c.length - 1 - i, by omega⟩ ⟨c.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this, succ_mod_iff (by omega) (by omega), succ_mod_iff (by omega) (by omega),
    succ_mod_iff hi hj, succ_mod_iff hj hi]
  omega
theorem succ_mod_ite {x n : ℕ} (hx : x < n) :
    (x + 1) % n = if x + 1 = n then 0 else x + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)
theorem succ_mod_spec {x n : ℕ} (hx : x < n) :
    (x + 1 = n ∧ (x + 1) % n = 0) ∨ (x + 1 < n ∧ (x + 1) % n = x + 1) := by
  rcases Nat.lt_or_ge (x + 1) n with h | h
  · exact Or.inr ⟨h, Nat.mod_eq_of_lt h⟩
  · exact Or.inl ⟨by omega, by rw [show x + 1 = n by omega, Nat.mod_self]⟩
theorem rot_key (a b n : ℕ) (ha : a < n) (hb : b < n) :
    (((a + 1) % n + 1) % n = (b + 1) % n ∨ ((b + 1) % n + 1) % n = (a + 1) % n) ↔
      ((a + 1) % n = b ∨ (b + 1) % n = a) := by
  have s1 := succ_mod_spec ha
  have s2 := succ_mod_spec hb
  have l1 := Nat.mod_lt (a + 1) (show 0 < n by omega)
  have l2 := Nat.mod_lt (b + 1) (show 0 < n by omega)
  generalize (a + 1) % n = A at *
  generalize (b + 1) % n = B at *
  have s3 := succ_mod_spec l1
  have s4 := succ_mod_spec l2
  generalize (A + 1) % n = A' at *
  generalize (B + 1) % n = B' at *
  omega
theorem isHole_rotate_one {V : Type*} (G : SimpleGraph V) (c : List V) (h : IsHole G c) :
    IsHole G (c.rotate 1) := by
  obtain ⟨h4, hnd, hadj⟩ := h
  have hn : 0 < c.length := by omega
  refine ⟨by simpa using h4, List.nodup_rotate.mpr hnd, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_rotate] at hi hj ⊢
  simp only [List.get_eq_getElem, List.getElem_rotate]
  have := hadj ⟨(i + 1) % c.length, Nat.mod_lt _ hn⟩ ⟨(j + 1) % c.length, Nat.mod_lt _ hn⟩
  simp only [List.get_eq_getElem] at this
  rw [this]
  exact rot_key _ _ _ hi hj
theorem isHole_rotate {V : Type*} (G : SimpleGraph V) (c : List V) (k : ℕ) (h : IsHole G c) :
    IsHole G (c.rotate k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [← List.rotate_rotate]
    exact isHole_rotate_one G _ ih
theorem hole_map {V W : Type*} (H : SimpleGraph V) (G : SimpleGraph W) (f : V → W)
    (hf : Function.Injective f) (hadj : ∀ x y, G.Adj (f x) (f y) ↔ H.Adj x y) (L : List V)
    (h : IsHole H L) : IsHole G (L.map f) := by
  obtain ⟨h4, hnd, ha⟩ := h
  refine ⟨by simpa using h4, hnd.map hf, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_map] at hi hj ⊢
  simp only [List.get_eq_getElem, List.getElem_map, hadj]
  exact ha ⟨i, hi⟩ ⟨j, hj⟩
theorem isBerge_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsBerge Gᶜ ↔ IsBerge G := by
  unfold IsBerge; rw [compl_compl]; exact And.comm
theorem isBerge_of_embedding {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {W : Type*}
    (H : SimpleGraph W) (f : H ↪g G) (hG : IsBerge G) : IsBerge H := by
  refine ⟨fun L hL => ?_, fun L hL => ?_⟩
  · have := hG.1 _ (hole_map H G f f.injective (fun x y => f.map_adj_iff) L hL)
    simpa using this
  · have := hG.2 _ (hole_map Hᶜ Gᶜ f f.injective (fun x y => by
      simp only [SimpleGraph.compl_adj, f.map_adj_iff, ne_eq, f.injective.eq_iff]) L hL)
    simpa using this
theorem mjoin_compl_imp {V : Type*} (G : SimpleGraph V) : IsMJoin G → IsMJoin Gᶜ := by
  rintro ⟨A, B, hA, hB, hAB, hA1, hB1, hout, ⟨v1, a1, b1, c1, d1⟩, ⟨v2, a2, b2, c2, d2⟩,
    ⟨v3, a3, b3, c3, d3⟩, ⟨v4, a4, b4, c4, d4⟩⟩
  have neAB : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h => hAB.ne_of_mem ha hb h
  have cc : ∀ v (X : Set V), v ∉ X → (IsCompleteTo Gᶜ v X ↔ IsAnticompleteTo G v X) := by
    intro v X hv
    exact ⟨fun h x hx => by have := h x hx; rw [SimpleGraph.compl_adj] at this; exact this.2,
      fun h x hx => by rw [SimpleGraph.compl_adj]; exact ⟨fun e => hv (e ▸ hx), h x hx⟩⟩
  have ac : ∀ v (X : Set V), v ∉ X → (IsAnticompleteTo Gᶜ v X ↔ IsCompleteTo G v X) := by
    intro v X hv
    exact ⟨fun h x hx => by
      have := h x hx; rw [SimpleGraph.compl_adj] at this; push Not at this
      exact this (fun e => hv (e ▸ hx)),
      fun h x hx => by rw [SimpleGraph.compl_adj]; exact fun h' => h'.2 (h x hx)⟩
  refine ⟨A, B, hA, hB, hAB, fun a ha => ?_, fun b hb => ?_, fun v hvA hvB => ?_,
    ⟨v4, a4, b4, ?_, ?_⟩, ⟨v3, a3, b3, ?_, ?_⟩, ⟨v2, a2, b2, ?_, ?_⟩, ⟨v1, a1, b1, ?_, ?_⟩⟩
  · obtain ⟨⟨b, hb, h1⟩, ⟨b', hb', h2⟩⟩ := hA1 a ha
    refine ⟨⟨b', hb', ?_⟩, ⟨b, hb, ?_⟩⟩
    · rw [SimpleGraph.compl_adj]; exact ⟨neAB a ha b' hb', h2⟩
    · rw [SimpleGraph.compl_adj]; push Not; exact fun _ => h1
  · obtain ⟨⟨a, ha, h1⟩, ⟨a', ha', h2⟩⟩ := hB1 b hb
    refine ⟨⟨a', ha', ?_⟩, ⟨a, ha, ?_⟩⟩
    · rw [SimpleGraph.compl_adj]; exact ⟨(neAB a' ha' b hb).symm, h2⟩
    · rw [SimpleGraph.compl_adj]; push Not; exact fun _ => h1
  · obtain ⟨h1, h2⟩ := hout v hvA hvB
    rw [cc v A hvA, ac v A hvA, cc v B hvB, ac v B hvB]
    exact ⟨h1.symm, h2.symm⟩
  all_goals first
    | (rw [cc _ A ‹_›]; assumption)
    | (rw [ac _ A ‹_›]; assumption)
    | (rw [cc _ B ‹_›]; assumption)
    | (rw [ac _ B ‹_›]; assumption)
theorem mjoin_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsMJoin Gᶜ ↔ IsMJoin G :=
  ⟨fun h => by simpa using mjoin_compl_imp _ h, mjoin_compl_imp G⟩
def ddσ : Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4
  | Sum.inl 0 => Sum.inl 2 | Sum.inl 1 => Sum.inl 3 | Sum.inl 2 => Sum.inr 0 | Sum.inl 3 => Sum.inr 1
  | Sum.inr 0 => Sum.inr 3 | Sum.inr 1 => Sum.inr 2 | Sum.inr 2 => Sum.inl 1 | Sum.inr 3 => Sum.inl 0
theorem ddσ_inj : Function.Injective ddσ := by
  intro x y h
  rcases x with x | x <;> rcases y with y | y <;> fin_cases x <;> fin_cases y <;>
    simp_all [ddσ]
theorem ddσ_adj : ∀ x y, (ddσ x ≠ ddσ y ∧ ¬ DDAdj (ddσ x) (ddσ y)) ↔ DDAdj x y := by
  intro x y
  rcases x with x | x <;> rcases y with y | y <;> fin_cases x <;> fin_cases y <;>
    simp [ddσ, DDAdj]
theorem doubleDiamond_compl_imp {V : Type*} (G : SimpleGraph V) :
    ContainsDoubleDiamond G → ContainsDoubleDiamond Gᶜ := by
  rintro ⟨f, hf, hadj⟩
  refine ⟨f ∘ ddσ, hf.comp ddσ_inj, fun x y => ?_⟩
  simp only [Function.comp_apply, SimpleGraph.compl_adj, hadj, ne_eq, hf.eq_iff]
  exact ddσ_adj x y
theorem doubleDiamond_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ContainsDoubleDiamond Gᶜ ↔ ContainsDoubleDiamond G :=
  ⟨fun h => by simpa using doubleDiamond_compl_imp _ h, doubleDiamond_compl_imp G⟩
theorem ends_ne {V : Type*} {H : SimpleGraph V} {p : List V} {u v : V} (hp : IsInducedPath H p)
    (hl : 2 ≤ p.length) (hu : p.head? = some u) (hv : p.getLast? = some v) : u ≠ v := by
  intro huv
  subst huv
  rw [List.head?_eq_getElem?] at hu
  rw [List.getLast?_eq_getElem?] at hv
  rw [List.getElem?_eq_getElem (by omega)] at hu hv
  have := hp.2.1.getElem_inj_iff.mp ((Option.some.inj hu).trans (Option.some.inj hv).symm)
  omega
theorem bsp_compl_imp {V : Type*} (G : SimpleGraph V) :
    AdmitsBalancedSkewPartition G → AdmitsBalancedSkewPartition Gᶜ := by
  rintro ⟨A, B, ⟨hd, hu, hA, hB⟩, h1, h2⟩
  refine ⟨B, A, ⟨hd.symm, by rw [Set.union_comm]; exact hu, hB, by rwa [compl_compl]⟩, ?_, ?_⟩
  · intro p u v hp hodd hu' hv' huA hvA hnadj hint
    have hl : 2 ≤ p.length := by
      rcases hodd with ⟨r, hr⟩; omega
    have hne := ends_ne hp hl hu' hv'
    have hadj : G.Adj u v := by
      rw [SimpleGraph.compl_adj] at hnadj; push Not at hnadj; exact hnadj hne
    exact h2 p u v hp hodd hu' hv' huA hvA hadj hint
  · intro p u v hp hodd hu' hv' huB hvB hadj hint
    rw [compl_compl] at hp
    exact h1 p u v hp hodd hu' hv' huB hvB (by rw [SimpleGraph.compl_adj] at hadj; exact hadj.2) hint
theorem bsp_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    AdmitsBalancedSkewPartition Gᶜ ↔ AdmitsBalancedSkewPartition G :=
  ⟨fun h => by simpa using bsp_compl_imp _ h, bsp_compl_imp G⟩
section G2
variable {V : Type*}
theorem getD_head {P : List V} {u d : V} (h : P.head? = some u) : P.getD 0 d = u := by
  rw [List.head?_eq_getElem?] at h; exact getD_of_getElem? h
theorem getD_last {P : List V} {w d : V} (h : P.getLast? = some w) :
    P.getD (P.length - 1) d = w := by
  rw [List.getLast?_eq_getElem?] at h; exact getD_of_getElem? h
theorem getD_mem {P : List V} {s : ℕ} (d : V) (hs : s < P.length) : P.getD s d ∈ P := by
  rw [getD_eq_getElem' d hs]; exact List.getElem_mem hs
theorem head_iff {P : List V} (hnd : P.Nodup) {s : ℕ} (d : V) (hs : s < P.length) :
    P.head? = some (P.getD s d) ↔ s = 0 := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), getD_eq_getElem' d hs,
    Option.some_inj, hnd.getElem_inj_iff]; omega
theorem last_iff {P : List V} (hnd : P.Nodup) {s : ℕ} (d : V) (hs : s < P.length) :
    P.getLast? = some (P.getD s d) ↔ s + 1 = P.length := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), getD_eq_getElem' d hs,
    Option.some_inj, hnd.getElem_inj_iff]; omega
theorem prism_parity {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (P : Fin 3 → List V) (hP : IsPrism G P) (i j : Fin 3) :
    Even ((P i).length - 1) ↔ Even ((P j).length - 1) := by
  by_cases hij : i = j
  · subst hij; rfl
  obtain ⟨hpath, hdisj, hadj⟩ := hP
  obtain ⟨hPi, hli⟩ := hpath i
  obtain ⟨hPj, hlj⟩ := hpath j
  have d : V := (P i).head hPi.1
  have h1 := IP_of_isInducedPath hPi d
  have h2 := (IP_of_isInducedPath hPj d).rev
  have hd : ∀ s t, s ≤ (P i).length - 1 → t ≤ (P j).length - 1 →
      (P i).getD s d ≠ (P j).getD ((P j).length - 1 - t) d := by
    intro s t hs ht he
    exact hdisj i j hij _ (getD_mem (s := s) d (by omega))
      (he ▸ getD_mem (s := (P j).length - 1 - t) d (by omega))
  have hc : ∀ s t, s ≤ (P i).length - 1 → t ≤ (P j).length - 1 →
      (G.Adj ((P i).getD s d) ((P j).getD ((P j).length - 1 - t) d) ↔
        ((s = (P i).length - 1 ∧ t = 0) ∨ (s = 0 ∧ t = (P j).length - 1))) := by
    intro s t hs ht
    rw [hadj i j hij _ (getD_mem (s := s) d (by omega)) _
      (getD_mem (s := (P j).length - 1 - t) d (by omega)),
      head_iff hPi.2.1 d (by omega), head_iff hPj.2.1 d (by omega),
      last_iff hPi.2.1 d (by omega), last_iff hPj.2.1 d (by omega)]
    omega
  have hh := hole_of_append h1 h2 hd hc (by omega)
  have := hh.even hG.1
  rw [Nat.even_iff] at this
  rw [Nat.even_iff, Nat.even_iff]
  omega
theorem apex_path {V : Type*} {H : SimpleGraph V} (hB : NoOdd H) (p : List V) (u w z : V)
    (hp : IsInducedPath H p) (hodd : Odd (p.length - 1)) (hu : p.head? = some u)
    (hw : p.getLast? = some w) (hnuw : ¬ H.Adj u w) (hzu : H.Adj z u) (hzw : H.Adj z w)
    (hzp : z ∉ p) (hint : ∀ x ∈ p, x ≠ u → x ≠ w → ¬ H.Adj z x) : False := by
  have hne := hp.1
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  have d := u
  have hq := IP_of_isInducedPath hp d
  have e0 := getD_head (d := d) hu
  have el := getD_last (d := d) hw
  have hℓ : 2 ≤ p.length - 1 := by
    obtain ⟨r, hr⟩ := hodd
    by_contra hlt
    have : p.length - 1 = 1 := by omega
    apply hnuw
    rw [← e0, ← el, hq.adj 0 _ (by omega) (by omega)]; omega
  have := apex_even hB hq hℓ z (fun t ht he => hzp (he ▸ getD_mem d (by omega)))
    (by rw [e0]; exact hzu) (by rw [el]; exact hzw) (fun t h1 h2 => by
      apply hint _ (getD_mem d (by omega))
      · rw [← e0]; intro he; have := hq.inj _ _ (by omega) (by omega) he; omega
      · rw [← el]; intro he; have := hq.inj _ _ (by omega) (by omega) he; omega)
  rw [Nat.even_iff] at this; rw [Nat.odd_iff] at hodd; omega
theorem lemma_2_6 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (A B : Set V) (hAB : Disjoint A B) (v : V)
    (hvA : v ∉ A) (hvB : v ∉ B) (hcB : IsCompleteTo G v B) (haA : IsAnticompleteTo G v A) :
    IsBalanced G A B := by
  refine ⟨fun p a b hp hodd ha hb haB hbB hab hint => ?_,
    fun p a b hp hodd ha hb haA' hbA hab hint => ?_⟩
  · refine apex_path hG.1 p a b v hp hodd ha hb hab (hcB a haB) (hcB b hbB) ?_ ?_
    · intro hv
      by_cases h1 : v = a
      · exact hvB (h1 ▸ haB)
      by_cases h2 : v = b
      · exact hvB (h2 ▸ hbB)
      exact hvA (hint v hv h1 h2)
    · intro x hx h1 h2; exact haA x (hint x hx h1 h2)
  · have hBc : NoOdd Gᶜ := hG.2
    refine apex_path hBc p a b v hp hodd ha hb ?_ ?_ ?_ ?_ ?_
    · rw [SimpleGraph.compl_adj]; tauto
    · rw [SimpleGraph.compl_adj]; exact ⟨fun e => hvA (e ▸ haA'), haA a haA'⟩
    · rw [SimpleGraph.compl_adj]; exact ⟨fun e => hvA (e ▸ hbA), haA b hbA⟩
    · intro hv
      by_cases h1 : v = a
      · exact hvA (h1 ▸ haA')
      by_cases h2 : v = b
      · exact hvA (h2 ▸ hbA)
      exact hvB (hint v hv h1 h2)
    · intro x hx h1 h2 hh
      rw [SimpleGraph.compl_adj] at hh; exact hh.2 (hcB x (hint x hx h1 h2))
end G2
section G3
variable {V : Type*}
theorem conn_yf [Fintype V] {G : SimpleGraph V} {X : Set V} (hX : IsConnectedSet Gᶜ X)
    (hne : X.Nonempty) : (Gᶜ.induce ((yf X : Finset V) : Set V)).Connected := by
  have e : ((yf X : Finset V) : Set V) = X := by ext; simp
  rw [e]
  haveI : Nonempty X := hne.to_subtype
  exact ⟨fun a b => hX a.1 a.2 b.1 b.2⟩
theorem lemma_2_1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (X : Set V) (hX : IsConnectedSet Gᶜ X) (P : List V) (hP : IsInducedPath G P)
    (hPX : ∀ v ∈ P, v ∉ X) (hodd : Odd (P.length - 1)) (u w : V) (hu : P.head? = some u)
    (hw : P.getLast? = some w) (huX : IsCompleteTo G u X) (hwX : IsCompleteTo G w X) :
    HasCompleteEdge G X P ∨
      (6 ≤ P.length ∧ ∃ a ∈ X, ∃ b ∈ X, IsLeap G P a b) ∨
      (P.length = 4 ∧ ∃ Q x y, P[1]? = some x ∧ P[2]? = some y ∧ IsPathVia Gᶜ Q x y X ∧
        Odd (Q.length - 1)) := by
  have hne := hP.1
  have hpos : 0 < P.length := List.length_pos_iff.mpr hne
  have hlen2 : 2 ≤ P.length := by obtain ⟨r, hr⟩ := hodd; omega
  rcases X.eq_empty_or_nonempty with hXe | hXne
  · left
    refine ⟨0, P[0], P[1], List.getElem?_eq_getElem _, List.getElem?_eq_getElem _, ?_, ?_⟩ <;>
      intro x hx <;> simp [hXe] at hx
  have hev : Even P.length := by
    rw [Nat.even_iff]; rw [Nat.odd_iff] at hodd; omega
  rcases wonderful_lists hG (conn_yf hX hXne) hP hev (fun v hv => by rw [mem_yf]; exact hPX v hv)
      hu hw (fun x hx => huX x (by simpa using hx)) (fun x hx => hwX x (by simpa using hx)) with
    ⟨i, a, b, h1, h2, h3, h4⟩ | ⟨h6, a, ha, b, hb, hab, hnab, ha', hb'⟩ |
      ⟨hl4, Q, hQ, hQe, ⟨v1, v2, h1, h2, h3, h4⟩, hQX⟩
  · exact Or.inl ⟨i, a, b, h1, h2, fun x hx => h3 x (by simpa using hx),
      fun x hx => h4 x (by simpa using hx)⟩
  · exact Or.inr (Or.inl ⟨h6, a, by simpa using ha, b, by simpa using hb, hnab, ha', hb'⟩)
  · refine Or.inr (Or.inr ⟨hl4, Q, v1, v2, h1, h2, ⟨hQ, h3, h4, ?_⟩, ?_⟩)
    · rintro y ⟨i, hi0, hi1, hy⟩
      exact mem_yf.mp (hQX i y hy hi0 hi1)
    · have := List.length_pos_iff.mpr hQ.1
      rw [Nat.odd_iff]; rw [Nat.even_iff] at hQe; omega
theorem lemma_2_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (X : Set V) (hX : IsConnectedSet Gᶜ X) (P : List V) (hP : IsInducedPath G P)
    (hPX : ∀ v ∈ P, v ∉ X) (hodd : Odd (P.length - 1)) (u w : V) (hu : P.head? = some u)
    (hw : P.getLast? = some w) (huX : IsCompleteTo G u X) (hwX : IsCompleteTo G w X)
    (hno : ¬ HasCompleteEdge G X P) (v : V) (hv : IsCompleteTo G v X) :
    ∃ p ∈ Interior P, G.Adj v p := by
  have hne := hP.1
  have hpos : 0 < P.length := List.length_pos_iff.mpr hne
  have hlen2 : 2 ≤ P.length := by obtain ⟨r, hr⟩ := hodd; omega
  rcases X.eq_empty_or_nonempty with hXe | hXne
  · exfalso; apply hno
    refine ⟨0, P[0], P[1], List.getElem?_eq_getElem _, List.getElem?_eq_getElem _, ?_, ?_⟩ <;>
      intro x hx <;> simp [hXe] at hx
  have hAC := ac_of_conn hXne hX
  have hp := IP_of_isInducedPath hP u
  have hpX : ∀ i, i ≤ P.length - 1 → P.getD i u ∉ yf X := fun i hi => by
    rw [mem_yf]; exact hPX _ (getD_mem u (by omega))
  have h0 : XC G (yf X) (P.getD 0 u) := by
    rw [getD_head hu]; exact xc_of (hPX u (List.mem_of_mem_head? hu)) huX
  have hkX : XC G (yf X) (P.getD (P.length - 1) u) := by
    rw [getD_last hw]; exact xc_of (hPX w (List.mem_of_mem_getLast? hw)) hwX
  have hnoI : ¬ ∃ i, i < P.length - 1 ∧ XC G (yf X) (P.getD i u) ∧
      XC G (yf X) (P.getD (i + 1) u) := by
    rintro ⟨i, hi, h1, h2⟩
    exact hno ⟨i, _, _, getElem?_getD_of_lt u (by omega), getElem?_getD_of_lt u (by omega),
      (xc_iff.mp h1).2, (xc_iff.mp h2).2⟩
  have hvX : v ∉ X := fun h => G.irrefl (hv v h)
  obtain ⟨t, ht0, htk, hadj⟩ := corollary_2_1 hG hAC hp hodd hpX h0 hkX hnoI (xc_of hvX hv)
  exact ⟨P.getD t u, ⟨t, ht0, by omega, getElem?_getD_of_lt u (by omega)⟩, hadj⟩
theorem no_interior_complete {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : IsBerge G)
    (X : Set V) (hX : IsConnectedSet Gᶜ X) (P : List V) (hP : IsInducedPath G P)
    (hPX : ∀ v ∈ P, v ∉ X) (hodd : Odd (P.length - 1)) (u w : V) (hu : P.head? = some u)
    (hw : P.getLast? = some w) (huX : IsCompleteTo G u X) (hwX : IsCompleteTo G w X)
    (hno : ¬ HasCompleteEdge G X P) (t : ℕ) (ht0 : 0 < t) (htl : t + 1 < P.length) (x : V)
    (hx : P[t]? = some x) : ¬ IsCompleteTo G x X := by
  intro hxX
  have hne := hP.1
  have hpos : 0 < P.length := List.length_pos_iff.mpr hne
  rcases X.eq_empty_or_nonempty with hXe | hXne
  · apply hno
    refine ⟨0, P[0], P[1], List.getElem?_eq_getElem _, List.getElem?_eq_getElem _, ?_, ?_⟩ <;>
      intro x hx <;> simp [hXe] at hx
  have hAC := ac_of_conn hXne hX
  have hp := IP_of_isInducedPath hP u
  have hpX : ∀ i, i ≤ P.length - 1 → P.getD i u ∉ yf X := fun i hi => by
    rw [mem_yf]; exact hPX _ (getD_mem u (by omega))
  have h0 : XC G (yf X) (P.getD 0 u) := by
    rw [getD_head hu]; exact xc_of (hPX u (List.mem_of_mem_head? hu)) huX
  have hkX : XC G (yf X) (P.getD (P.length - 1) u) := by
    rw [getD_last hw]; exact xc_of (hPX w (List.mem_of_mem_getLast? hw)) hwX
  have hm : XC G (yf X) (P.getD t u) := by
    rw [getD_of_getElem? hx]; exact xc_of (hPX x (List.mem_of_getElem? hx)) hxX
  have := corollary_2_3 hG hAC hp hodd hpX h0 hkX t ht0 (by omega) hm
  obtain ⟨s, -, hs, h1, h2⟩ := ecnt_pos G _ _ (by rw [this])
  exact hno ⟨s, _, _, getElem?_getD_of_lt u (by omega), getElem?_getD_of_lt u (by omega),
    (xc_iff.mp h1).2, (xc_iff.mp h2).2⟩
end G3
section G4
variable {V : Type*}
theorem pair2_IP {H : SimpleGraph V} {x y : V} (hxy : H.Adj x y) : IP H (pair2 x y) 1 := by
  refine ⟨fun i j hi hj he => ?_, fun i j hi hj => ?_⟩
  · interval_cases i <;> interval_cases j <;> simp_all [pair2, hxy.ne, hxy.ne.symm]
  · interval_cases i <;> interval_cases j <;> simp [hxy, hxy.symm]
theorem lemma_2_5 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (X : Set V) (hX : IsConnectedSet Gᶜ X) (P : List V) (hP : IsInducedPath G P)
    (hPX : ∀ v ∈ P, v ∉ X) (hodd : Odd (P.length - 1)) (u w : V) (hu : P.head? = some u)
    (hw : P.getLast? = some w) (huX : IsCompleteTo G u X) (hwX : IsCompleteTo G w X)
    (hno : ¬ HasCompleteEdge G X P) (v : V) (hv : IsCompleteTo G v X) :
    (∃ i x, i ≤ 1 ∧ P[i]? = some x ∧ G.Adj v x) ∨
      (∀ i x, 0 < i → i + 1 < P.length → P[i]? = some x → (G.Adj v x ↔ i + 2 = P.length)) := by
  have hne := hP.1
  have hpos : 0 < P.length := List.length_pos_iff.mpr hne
  have hlen2 : 2 ≤ P.length := by obtain ⟨r, hr⟩ := hodd; omega
  have hpa := hP.2.2
  have hadjI : ∀ i j (hi : i < P.length) (hj : j < P.length),
      (G.Adj P[i] P[j] ↔ (i + 1 = j ∨ j + 1 = i)) := fun i j hi hj => hpa ⟨i, hi⟩ ⟨j, hj⟩
  have hvX : v ∉ X := fun h => G.irrefl (hv v h)
  by_cases hvP : v ∈ P
  · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hvP
    by_cases ht0 : t = 0
    · subst ht0
      exact Or.inl ⟨1, P[1], le_rfl, List.getElem?_eq_getElem _, (hadjI 0 1 ht (by omega)).mpr
        (Or.inl rfl)⟩
    by_cases htl : t + 1 = P.length
    · right
      intro i x hi0 hi1 hx
      rw [List.getElem?_eq_getElem (by omega), Option.some_inj] at hx
      subst hx
      rw [hadjI t i ht (by omega)]; omega
    · exact absurd hv (no_interior_complete G hG X hX P hP hPX hodd u w hu hw huX hwX hno t
        (by omega) (by omega) _ (List.getElem?_eq_getElem ht))
  by_contra hcon
  push Not at hcon
  obtain ⟨hc1, i', x', hi0', hi1', hx', hxne⟩ := hcon
  have hnb : ∃ t, 0 < t ∧ t + 3 ≤ P.length ∧ G.Adj v (P.getD t u) := by
    rcases hxne with ⟨hva, hne2⟩ | ⟨hva, hi2⟩
    · refine ⟨i', hi0', by omega, ?_⟩
      rw [getD_of_getElem? hx']; exact hva
    · obtain ⟨p, ⟨i, hi0, hi1, hpi⟩, hvp⟩ :=
        lemma_2_2 G hG X hX P hP hPX hodd u w hu hw huX hwX hno v hv
      refine ⟨i, hi0, ?_, ?_⟩
      · by_contra h
        have : i = i' := by omega
        subst this; rw [hx', Option.some_inj] at hpi; subst hpi; exact hva hvp
      · rw [getD_of_getElem? hpi]; exact hvp
  obtain ⟨t, ht0, ht3, hvt⟩ := hnb
  have ht1 : 2 ≤ t := by
    by_contra h
    have : t = 1 := by omega
    subst this
    exact hc1 1 _ le_rfl (getElem?_getD_of_lt u (by omega)) hvt
  have hl6 : 6 ≤ P.length := by
    rw [Nat.odd_iff] at hodd; omega
  rcases lemma_2_1 G hG X hX P hP hPX hodd u w hu hw huX hwX with hce | ⟨-, a, ha, b, hb, hl⟩ |
    ⟨hl4, -⟩
  · exact hno hce
  swap
  · omega
  obtain ⟨hnab, haP', hbP'⟩ := hl
  have haP : ∀ i (hi : i < P.length), (G.Adj a P[i] ↔ (i = 0 ∨ i = 1 ∨ i + 1 = P.length)) :=
    fun i hi => haP' i _ (List.getElem?_eq_getElem hi)
  have hbP : ∀ i (hi : i < P.length), (G.Adj b P[i] ↔ (i = 0 ∨ i + 2 = P.length ∨
      i + 1 = P.length)) := fun i hi => hbP' i _ (List.getElem?_eq_getElem hi)
  have haPm : ∀ x ∈ P, x ≠ a := fun x hx he => hPX x hx (he ▸ ha)
  have hbPm : ∀ x ∈ P, x ≠ b := fun x hx he => hPX x hx (he ▸ hb)
  have hab : a ≠ b := by
    intro he; subst he
    have h1 := (haP 1 (by omega)).mpr (Or.inr (Or.inl rfl))
    rw [hbP 1 (by omega)] at h1; omega
  have hP0b : G.Adj P[0] b := ((hbP 0 hpos).mpr (Or.inl rfl)).symm
  have hp1 := (IP_of_isInducedPath hP u).sub 1 (P.length - 3) (by omega) (by omega)
  set m := P.length - 3 - 1 with hm
  have hgd : ∀ s (hs : s ≤ m), P.getD (1 + s) u = P[1 + s]'(by omega) :=
    fun s hs => getD_eq_getElem' u (by omega)
  let p : Fin 3 → ℕ → V := fun i =>
    if i.val = 0 then pair2 P[0] b else if i.val = 1 then (fun s => P.getD (1 + s) u)
    else (fun _ => a)
  let k : Fin 3 → ℕ := fun i => if i.val = 0 then 1 else if i.val = 1 then m else 0
  have hp0 : p 0 = pair2 P[0] b := rfl
  have hp1' : p 1 = (fun s => P.getD (1 + s) u) := rfl
  have hp2 : p 2 = (fun _ => a) := rfl
  have hk0 : k 0 = 1 := rfl
  have hk1 : k 1 = m := rfl
  have hk2 : k 2 = 0 := rfl
  have hall : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have hIP : ∀ i, IP G (p i) (k i) := by
    intro i; rcases hall i with rfl | rfl | rfl
    · rw [hp0, hk0]; exact pair2_IP hP0b
    · rw [hp1', hk1]; exact hp1
    · rw [hp2, hk2]; exact IP.single G a
  have hvp : ∀ i t, t ≤ k i → v ≠ p i t := by
    intro i t ht; rcases hall i with rfl | rfl | rfl
    · rw [hk0] at ht; rw [hp0]
      interval_cases t
      · rw [pair2_zero]; intro he; exact hvP (he ▸ List.getElem_mem _)
      · rw [pair2_one]; intro he; exact hvX (he ▸ hb)
    · rw [hk1] at ht; rw [hp1']
      intro he; exact hvP (he ▸ getD_mem u (by omega))
    · rw [hp2]; intro he; exact hvX (he ▸ ha)
  have e01 : ∀ s t, s ≤ 1 → t ≤ m →
      (pair2 P[0] b s ≠ P.getD (1 + t) u) ∧
      (G.Adj (pair2 P[0] b s) (P.getD (1 + t) u) ↔ (s = 0 ∧ t = 0)) := by
    intro s t hs ht
    rw [hgd t ht]
    interval_cases s
    · rw [pair2_zero]
      refine ⟨fun he => ?_, ?_⟩
      · have := hP.2.1.getElem_inj_iff.mp he; omega
      · rw [hadjI 0 (1 + t) hpos (by omega)]; omega
    · rw [pair2_one]
      refine ⟨fun he => hbPm _ (List.getElem_mem _) he.symm, ?_⟩
      rw [hbP (1 + t) (by omega)]; omega
  have e02 : ∀ s, s ≤ 1 → (pair2 P[0] b s ≠ a) ∧ (G.Adj (pair2 P[0] b s) a ↔ s = 0) := by
    intro s hs
    interval_cases s
    · rw [pair2_zero]
      exact ⟨haPm _ (List.getElem_mem _), by
        exact iff_of_true ((haP 0 hpos).mpr (Or.inl rfl)).symm rfl⟩
    · rw [pair2_one]
      exact ⟨hab.symm, by simp only [one_ne_zero, iff_false]; exact fun h => hnab h.symm⟩
  have e12 : ∀ t, t ≤ m →
      (P.getD (1 + t) u ≠ a) ∧ (G.Adj (P.getD (1 + t) u) a ↔ t = 0) := by
    intro t ht
    rw [hgd t ht]
    refine ⟨haPm _ (List.getElem_mem _), ?_⟩
    rw [G.adj_comm, haP (1 + t) (by omega)]; omega
  have hdisj : ∀ i j, i ≠ j → ∀ s t, s ≤ k i → t ≤ k j → p i s ≠ p j t := by
    intro i j hij s t hs ht
    rcases hall i with rfl | rfl | rfl <;> rcases hall j with rfl | rfl | rfl <;>
      first | exact absurd rfl hij | skip
    · rw [hk0] at hs; rw [hk1] at ht; rw [hp0, hp1']; exact (e01 s t hs ht).1
    · rw [hk0] at hs; rw [hk2] at ht; rw [hp0, hp2]; exact (e02 s hs).1
    · rw [hk1] at hs; rw [hk0] at ht; rw [hp0, hp1']; exact fun he => (e01 t s ht hs).1 he.symm
    · rw [hk1] at hs; rw [hp1', hp2]; exact (e12 s hs).1
    · rw [hk0] at ht; rw [hp0, hp2]; exact fun he => (e02 t ht).1 he.symm
    · rw [hk1] at ht; rw [hp1', hp2]; exact fun he => (e12 t ht).1 he.symm
  have hedge : ∀ i j, i ≠ j → ∀ s t, s ≤ k i → t ≤ k j →
      (G.Adj (p i s) (p j t) ↔ (s = 0 ∧ t = 0)) := by
    intro i j hij s t hs ht
    rcases hall i with rfl | rfl | rfl <;> rcases hall j with rfl | rfl | rfl <;>
      first | exact absurd rfl hij | skip
    · rw [hk0] at hs; rw [hk1] at ht; rw [hp0, hp1']; exact (e01 s t hs ht).2
    · rw [hk0] at hs; rw [hk2] at ht; rw [hp0, hp2]; rw [(e02 s hs).2]; omega
    · rw [hk1] at hs; rw [hk0] at ht; rw [hp0, hp1']
      show G.Adj (P.getD (1 + s) u) (pair2 P[0] b t) ↔ _
      rw [G.adj_comm, (e01 t s ht hs).2]; tauto
    · rw [hk1] at hs; rw [hk2] at ht; rw [hp1', hp2]
      show G.Adj (P.getD (1 + s) u) a ↔ _
      rw [(e12 s hs).2]; omega
    · rw [hk2] at hs; rw [hk0] at ht; rw [hp0, hp2]
      show G.Adj a (pair2 P[0] b t) ↔ _
      rw [G.adj_comm, (e02 t ht).2]; omega
    · rw [hk2] at hs; rw [hk1] at ht; rw [hp1', hp2]
      show G.Adj a (P.getD (1 + t) u) ↔ _
      rw [G.adj_comm, (e12 t ht).2]; omega
  have hnbs : ∀ i, ∃ t, t ≤ k i ∧ G.Adj v (p i t) := by
    intro i; rcases hall i with rfl | rfl | rfl
    · exact ⟨1, by rw [hk0], by rw [hp0, pair2_one]; exact hv b hb⟩
    · refine ⟨t - 1, by rw [hk1]; omega, ?_⟩
      rw [hp1']; show G.Adj v (P.getD (1 + (t - 1)) u)
      rw [show 1 + (t - 1) = t by omega]; exact hvt
    · exact ⟨0, by rw [hk2], by rw [hp2]; exact hv a ha⟩
  obtain ⟨i, j, hij, hvi, hvj⟩ := link_triangle hG v p k hIP hvp hdisj hedge hnbs
  have h0 : ¬ G.Adj v (p 0 0) := by
    rw [hp0, pair2_zero]; exact hc1 0 _ (by omega) (List.getElem?_eq_getElem hpos)
  have h1 : ¬ G.Adj v (p 1 0) := by
    rw [hp1']; show ¬ G.Adj v (P.getD (1 + 0) u)
    exact hc1 1 _ le_rfl (getElem?_getD_of_lt u (by omega))
  rcases hall i with rfl | rfl | rfl
  · exact h0 hvi
  · exact h1 hvi
  · rcases hall j with rfl | rfl | rfl
    · exact h0 hvj
    · exact h1 hvj
    · exact hij rfl
end G4
section G7
variable {V : Type*}
theorem list_IP_facts {H : SimpleGraph V} {q : ℕ → V} {ℓ : ℕ} :
    ((List.range (ℓ + 1)).map q).length = ℓ + 1 ∧
    ((List.range (ℓ + 1)).map q).head? = some (q 0) ∧
    ((List.range (ℓ + 1)).map q).getLast? = some (q ℓ) ∧
    (∀ w, w ∈ (List.range (ℓ + 1)).map q ↔ ∃ t, t ≤ ℓ ∧ q t = w) := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [List.head?_eq_getElem?]; simp
  · rw [List.getLast?_eq_getElem?]; simp
  · intro w; simp [List.mem_map, List.mem_range, Nat.lt_succ_iff]
theorem bal_path {G : SimpleGraph V} {A B : Set V} (hbal : IsBalanced G A B) {q : ℕ → V} {ℓ : ℕ}
    (hq : IP G q ℓ) (hodd : Odd ℓ) (h0 : q 0 ∈ B) (hl : q ℓ ∈ B) (hna : ¬ G.Adj (q 0) (q ℓ))
    (hint : ∀ t, 0 < t → t < ℓ → q t ∈ A) : False := by
  obtain ⟨hlen, hh, hlast, hmem⟩ := list_IP_facts (H := G) (q := q) (ℓ := ℓ)
  refine hbal.1 _ (q 0) (q ℓ) (isInducedPath_of_IP hq) (by rw [hlen]; simpa using hodd) hh hlast
    h0 hl hna (fun w hw h1 h2 => ?_)
  obtain ⟨t, ht, rfl⟩ := (hmem w).mp hw
  refine hint t ?_ ?_
  · rcases Nat.eq_zero_or_pos t with h | h
    · subst h; exact absurd rfl h1
    · exact h
  · rcases Nat.lt_or_ge t ℓ with h | h
    · exact h
    · exact absurd (by rw [show t = ℓ by omega]) h2
theorem bal_anti {G : SimpleGraph V} {A B : Set V} (hbal : IsBalanced G A B) {q : ℕ → V} {ℓ : ℕ}
    (hq : IP Gᶜ q ℓ) (hodd : Odd ℓ) (h0 : q 0 ∈ A) (hl : q ℓ ∈ A) (ha : G.Adj (q 0) (q ℓ))
    (hint : ∀ t, 0 < t → t < ℓ → q t ∈ B) : False := by
  obtain ⟨hlen, hh, hlast, hmem⟩ := list_IP_facts (H := Gᶜ) (q := q) (ℓ := ℓ)
  refine hbal.2 _ (q 0) (q ℓ) (isInducedPath_of_IP hq) (by rw [hlen]; simpa using hodd) hh hlast
    h0 hl ha (fun w hw h1 h2 => ?_)
  obtain ⟨t, ht, rfl⟩ := (hmem w).mp hw
  refine hint t ?_ ?_
  · rcases Nat.eq_zero_or_pos t with h | h
    · subst h; exact absurd rfl h1
    · exact h
  · rcases Nat.lt_or_ge t ℓ with h | h
    · exact h
    · exact absurd (by rw [show t = ℓ by omega]) h2
theorem bal_swap {G : SimpleGraph V} {A B : Set V} (h : IsBalanced G A B) : IsBalanced Gᶜ B A := by
  refine ⟨fun p u v hp hodd hu hv huA hvA hnadj hint => ?_,
    fun p u v hp hodd hu hv huB hvB hadj hint => ?_⟩
  · have hl : 2 ≤ p.length := by rcases hodd with ⟨r, hr⟩; omega
    have hne := ends_ne hp hl hu hv
    have hadj : G.Adj u v := by
      rw [SimpleGraph.compl_adj] at hnadj; push Not at hnadj; exact hnadj hne
    exact h.2 p u v hp hodd hu hv huA hvA hadj hint
  · rw [compl_compl] at hp
    exact h.1 p u v hp hodd hu hv huB hvB (by rw [SimpleGraph.compl_adj] at hadj; exact hadj.2) hint
theorem bal_swap_iff {G : SimpleGraph V} {A B : Set V} : IsBalanced Gᶜ B A ↔ IsBalanced G A B :=
  ⟨fun h => by simpa using bal_swap h, bal_swap⟩
theorem anti_through [Fintype V] [DecidableEq V] {G : SimpleGraph V} {B : Set V} {u v : V}
    (hB : IsConnectedSet Gᶜ B) (huB : u ∉ B) (hvB : v ∉ B) (huv : u ≠ v)
    (hu : ∃ b ∈ B, ¬ G.Adj u b) (hv : ∃ b ∈ B, ¬ G.Adj v b) :
    ∃ ℓ q, IP Gᶜ q ℓ ∧ q 0 = u ∧ q ℓ = v ∧ ∀ t, 0 < t → t < ℓ → q t ∈ B := by
  classical
  obtain ⟨b1, hb1, hub1⟩ := hu
  obtain ⟨b2, hb2, hvb2⟩ := hv
  let T : Finset V := insert u (insert v (yf B))
  have hT : ∀ w, w ∈ T ↔ w = u ∨ w = v ∨ w ∈ B := by intro w; simp [T]
  have hr : (Hgraph Gᶜ T).Reachable u v := by
    have h1 : (Hgraph Gᶜ T).Adj u b1 := ⟨by
      rw [SimpleGraph.compl_adj]; exact ⟨fun e => huB (e ▸ hb1), hub1⟩,
      (hT u).mpr (Or.inl rfl), (hT b1).mpr (Or.inr (Or.inr hb1))⟩
    have h2 : (Hgraph Gᶜ T).Adj b2 v := ⟨by
      rw [SimpleGraph.compl_adj]; exact ⟨fun e => hvB (e ▸ hb2), fun h => hvb2 h.symm⟩,
      (hT b2).mpr (Or.inr (Or.inr hb2)), (hT v).mpr (Or.inr (Or.inl rfl))⟩
    have h3 : (Hgraph Gᶜ T).Reachable b1 b2 := by
      have := hB b1 hb1 b2 hb2
      let f : Gᶜ.induce B →g Hgraph Gᶜ T :=
        { toFun := fun x => x.1
          map_rel' := by
            intro x y hxy
            exact ⟨hxy, (hT _).mpr (Or.inr (Or.inr x.2)), (hT _).mpr (Or.inr (Or.inr y.2))⟩ }
      exact this.map f
    exact h1.reachable.trans (h3.trans h2.reachable)
  obtain ⟨ℓ, q, hq, h0, hl, hqT⟩ := exists_induced_path Gᶜ T ((hT u).mpr (Or.inl rfl))
    ((hT v).mpr (Or.inr (Or.inl rfl))) hr
  refine ⟨ℓ, q, hq, h0, hl, fun t ht0 htl => ?_⟩
  rcases (hT _).mp (hqT t htl.le) with h | h | h
  · exfalso; rw [← h0] at h; have := hq.inj _ _ (by omega) (by omega) h; omega
  · exfalso; rw [← hl] at h; have := hq.inj _ _ (by omega) (by omega) h; omega
  · exact h
theorem l272_anti [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : IsBerge G) {A B C : Set V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (hbal : IsBalanced G A B)
    (hB : IsConnectedSet Gᶜ B) (hAB' : ∀ a ∈ A, ¬ IsCompleteTo G a B)
    (hBC' : ∀ b ∈ B, IsCompleteTo G b C) {p : ℕ → V} {k : ℕ} (hp : IP Gᶜ p k) (hk : Odd k)
    (h0 : p 0 ∈ A) (hk' : p k ∈ A) (hadj : G.Adj (p 0) (p k))
    (hint : ∀ t, 0 < t → t < k → p t ∈ C) : False := by
  have hnc : ∀ a ∈ A, ∃ b ∈ B, ¬ G.Adj a b := by
    intro a ha; have := hAB' a ha; unfold IsCompleteTo at this; push Not at this; exact this
  have hne : p 0 ≠ p k := hadj.ne
  have hk3 : 3 ≤ k := by
    obtain ⟨r, hr⟩ := hk
    by_contra h
    have : k = 1 := by omega
    subst this
    have := (hp.adj 0 1 (by omega) le_rfl).mpr (Or.inl rfl)
    rw [SimpleGraph.compl_adj] at this; exact this.2 hadj
  obtain ⟨ℓ, q, hq, hq0, hql, hqB⟩ := anti_through hB (Set.disjoint_left.mp hAB h0)
    (Set.disjoint_left.mp hAB hk') hne (hnc _ h0) (hnc _ hk')
  have hℓ2 : 2 ≤ ℓ := by
    rcases Nat.lt_or_ge ℓ 2 with h | h
    · interval_cases ℓ
      · exact absurd (hq0.symm.trans hql) hne
      · have := (hq.adj 0 1 (by omega) le_rfl).mpr (Or.inl rfl)
        rw [hq0, hql, SimpleGraph.compl_adj] at this; exact absurd hadj this.2
    · exact h
  have hℓev : Even ℓ := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    exact bal_anti hbal hq hodd (hq0 ▸ h0) (hql ▸ hk') (by rw [hq0, hql]; exact hadj) hqB
  have hr := (hq.sub 1 (ℓ - 1) (by omega) (by omega)).rev
  set r : ℕ → V := fun t => q (1 + (ℓ - 1 - 1 - t)) with hrdef
  have hrq : ∀ t, t ≤ ℓ - 2 → r t = q (ℓ - 1 - t) := by
    intro t ht; simp only [hrdef]; congr 1; omega
  have hrB : ∀ t, t ≤ ℓ - 2 → r t ∈ B := fun t ht => by
    rw [hrq t ht]; exact hqB _ (by omega) (by omega)
  have hpB : ∀ i, i ≤ k → p i ∉ B := by
    intro i hi hB'
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; exact Set.disjoint_left.mp hAB h0 hB'
    rcases Nat.lt_or_ge i k with h' | h'
    · exact Set.disjoint_left.mp hBC hB' (hint i h h')
    · rw [show i = k by omega] at hB'; exact Set.disjoint_left.mp hAB hk' hB'
  have hhole := hole_of_append hp (show IP Gᶜ r (ℓ - 1 - 1) from hr)
    (fun i j hi hj he => hpB i hi (he ▸ hrB j (by omega)))
    (fun i j hi hj => by
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h
        rw [hrq j (by omega), ← hq0, hq.adj 0 _ (by omega) (by omega)]; omega
      rcases Nat.lt_or_ge i k with h' | h'
      · have hc := hBC' _ (hrB j (by omega)) _ (hint i h h')
        rw [SimpleGraph.compl_adj]
        constructor
        · rintro ⟨-, hn⟩; exact absurd hc.symm hn
        · intro hh; omega
      · rw [show i = k by omega, hrq j (by omega), ← hql, hq.adj ℓ _ le_rfl (by omega)]; omega)
    (by omega)
  have := hhole.even hG.2
  rw [Nat.even_iff] at this hℓev
  rw [Nat.odd_iff] at hk
  omega
theorem idx_interior {G : SimpleGraph V} {P : List V} {u v : V} (hP : IsInducedPath G P) (hu : P.head? = some u)
    (hv : P.getLast? = some v) {S : Set V} (hint : ∀ w ∈ P, w ≠ u → w ≠ v → w ∈ S) (t : ℕ)
    (ht0 : 0 < t) (htk : t < P.length - 1) : P.getD t u ∈ S := by
  have hpos : 0 < P.length := List.length_pos_iff.mpr hP.1
  have hp := IP_of_isInducedPath hP u
  have e0 := getD_head (d := u) hu
  have el := getD_last (d := u) hv
  refine hint _ (getD_mem (s := t) u (by omega)) ?_ ?_
  · intro he; have := hp.inj t 0 (by omega) (by omega) (he.trans e0.symm); omega
  · intro he; have := hp.inj t (P.length - 1) (by omega) (by omega) (he.trans el.symm); omega
theorem lemma_2_7_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (A B C : Set V) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (hbal : IsBalanced G A B)
    (hB : IsConnectedSet Gᶜ B) (hAB' : ∀ a ∈ A, ¬ IsCompleteTo G a B)
    (hBC' : ∀ b ∈ B, IsCompleteTo G b C) : IsBalanced G A C := by
  refine ⟨fun P u v hP hodd hu hv huC hvC hna hint => ?_,
    fun P u v hP hodd hu hv huA hvA hadj hint => ?_⟩
  · have hpos : 0 < P.length := List.length_pos_iff.mpr hP.1
    have hp := IP_of_isInducedPath hP u
    set k := P.length - 1 with hkdef
    set p : ℕ → V := fun t => P.getD t u with hpdef
    have e0 : p 0 = u := getD_head hu
    have el : p k = v := getD_last hv
    have hpA : ∀ t, 0 < t → t < k → p t ∈ A := fun t h1 h2 => idx_interior hP hu hv hint t h1 h2
    have hpC : ∀ t, t ≤ k → p t ∈ A ∨ p t ∈ C := by
      intro t ht
      rcases Nat.eq_zero_or_pos t with h | h
      · subst h; right; rw [e0]; exact huC
      rcases Nat.lt_or_ge t k with h' | h'
      · left; exact hpA t h h'
      · right; rw [show t = k by omega, el]; exact hvC
    have hk3 : 3 ≤ k := by
      obtain ⟨r, hr⟩ := hodd
      by_contra h
      have : k = 1 := by omega
      apply hna; rw [← e0, ← el, hp.adj 0 k (by omega) (by omega)]; omega
    rcases Nat.lt_or_ge k 5 with hk5 | hk5
    · 
      have hk : k = 3 := by rw [Nat.odd_iff] at hodd; omega
      have hcadj : ∀ a b, a ≤ 3 → b ≤ 3 → (Gᶜ.Adj (p a) (p b) ↔ (a ≠ b ∧ ¬ (a + 1 = b ∨ b + 1 = a))) := by
        intro a b ha hb
        rw [SimpleGraph.compl_adj, hp.adj a b (by omega) (by omega)]
        constructor
        · rintro ⟨hne, h⟩; exact ⟨fun e => hne (e ▸ rfl), h⟩
        · rintro ⟨hne, h⟩; exact ⟨fun e => hne (hp.inj a b (by omega) (by omega) e), h⟩
      let q : ℕ → V := fun t => if t = 0 then p 1 else if t = 1 then p 3 else if t = 2 then p 0
        else p 2
      have hq0 : q 0 = p 1 := rfl
      have hq1 : q 1 = p 3 := rfl
      have hq2 : q 2 = p 0 := rfl
      have hq3 : q 3 = p 2 := rfl
      have hq : IP Gᶜ q 3 := by
        refine ⟨fun i j hi hj he => ?_, fun i j hi hj => ?_⟩
        · interval_cases i <;> interval_cases j <;> simp only [hq0, hq1, hq2, hq3] at he <;>
            first | rfl | (have := hp.inj _ _ (by omega) (by omega) he; omega)
        · interval_cases i <;> interval_cases j <;> simp only [hq0, hq1, hq2, hq3] <;>
            rw [hcadj _ _ (by omega) (by omega)] <;> decide
      exact l272_anti hG hAB hAC hBC hbal hB hAB' hBC' hq ⟨1, rfl⟩
        (hpA 1 (by omega) (by omega)) (hpA 2 (by omega) (by omega))
        ((hp.adj 1 2 (by omega) (by omega)).mpr (Or.inl rfl))
        (fun t h1 h2 => by
          interval_cases t
          · show p 3 ∈ C; rw [← hk, el]; exact hvC
          · show p 0 ∈ C; rw [e0]; exact huC)
    · have hBne : B.Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        exact hAB' _ (hpA 1 (by omega) (by omega)) (fun x hx => by simp [h] at hx)
      have hAC' := ac_of_conn hBne hB
      have hpX : ∀ i, i ≤ k → p i ∉ yf B := by
        intro i hi; rw [mem_yf]
        rcases hpC i hi with h | h
        · exact Set.disjoint_left.mp hAB h
        · exact Set.disjoint_right.mp hBC h
      have hXC : ∀ w ∈ C, XC G (yf B) w := fun w hw =>
        xc_of (Set.disjoint_right.mp hBC hw) (fun b hb => (hBC' b hb w hw).symm)
      rcases wonderful hG hAC' k p hp hodd hpX (e0 ▸ hXC u huC) (el ▸ hXC v hvC) with
        ⟨i, hi, h1, h2⟩ | ⟨-, a, b, hl⟩ | ⟨hk3', -⟩
      · rcases Nat.eq_zero_or_pos i with h | h
        · subst h
          exact hAB' _ (hpA 1 (by omega) (by omega)) (xc_iff.mp h2).2
        · exact hAB' _ (hpA i h hi) (xc_iff.mp h1).2
      · have hlp := leapPath_IP hp hk5 hpX hl
        obtain ⟨ha, hb, -, hnab, -, -⟩ := hl
        refine bal_path hbal hlp hodd ?_ ?_ ?_ ?_
        · rw [leapPath_zero]; exact mem_yf.mp ha
        · rw [leapPath_last p (by omega)]; exact mem_yf.mp hb
        · rw [leapPath_zero, leapPath_last p (by omega)]; exact hnab
        · intro t h1 h2; rw [leapPath_mid p h1 h2]; exact hpA t h1 h2
      · omega
  · have hpos : 0 < P.length := List.length_pos_iff.mpr hP.1
    have hp := IP_of_isInducedPath hP u
    exact l272_anti hG hAB hAC hBC hbal hB hAB' hBC' hp hodd (by rw [getD_head hu]; exact huA)
      (by rw [getD_last hv]; exact hvA) (by rw [getD_head hu, getD_last hv]; exact hadj)
      (fun t h1 h2 => idx_interior hP hu hv hint t h1 h2)
theorem lemma_2_7_1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (A B C : Set V) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (hbal : IsBalanced G A B)
    (hA : IsConnectedSet G A) (hBA : ∀ b ∈ B, ∃ a ∈ A, G.Adj b a)
    (hAC' : ∀ a ∈ A, IsAnticompleteTo G a C) : IsBalanced G C B := by
  have hGc : IsBerge Gᶜ := by unfold IsBerge; rw [compl_compl]; exact ⟨hG.2, hG.1⟩
  have := lemma_2_7_2 Gᶜ hGc B A C hAB.symm hBC hAC (bal_swap hbal) (by rwa [compl_compl])
    (fun b hb hc => by
      obtain ⟨a, ha, hba⟩ := hBA b hb
      have := hc a ha; rw [SimpleGraph.compl_adj] at this; exact this.2 hba)
    (fun a ha c hc => by
      rw [SimpleGraph.compl_adj]
      exact ⟨fun e => Set.disjoint_left.mp hAC ha (e ▸ hc), hAC' a ha c hc⟩)
  exact bal_swap_iff.mp this
end G7
section G9
variable {V : Type*}
theorem rangeMap_get {q : ℕ → V} {m t : ℕ} (ht : t ≤ m) :
    ((List.range (m + 1)).map q)[t]? = some (q t) := by
  rw [List.getElem?_map, List.getElem?_range (by omega)]; rfl
theorem rangeMap_get_none {q : ℕ → V} {m t : ℕ} {w : V}
    (h : ((List.range (m + 1)).map q)[t]? = some w) : t ≤ m ∧ q t = w := by
  have ht : t ≤ m := by
    by_contra hh
    rw [List.getElem?_eq_none (by simp; omega)] at h; exact absurd h (by simp)
  rw [rangeMap_get ht, Option.some_inj] at h
  exact ⟨ht, h⟩
theorem l28_pair [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : IsBerge G) {X : Set V}
    (hX : IsConnectedSet Gᶜ X) (a b : Fin 3 → V) (P : Fin 3 → List V)
    (hP : ∀ i, IsInducedPath G (P i))
    (ha : ∀ i, (P i).head? = some (a i)) (hb : ∀ i, (P i).getLast? = some (b i))
    (hdisj : ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j)
    (hedge : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, (G.Adj x y ↔ x = a i ∧ y = a j))
    (hPX : ∀ i, ∀ x ∈ P i, x ∉ X)
    (hbX : ∀ i, ∀ x ∈ P i, (IsCompleteTo G x X ↔ x = b i))
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hpar : ((P i).length - 1) % 2 = ((P j).length - 1) % 2)
    (hge : (P j).length ≤ (P i).length) (hXne : X.Nonempty) :
    (∃ i j, i ≠ j ∧ (P i).length = 1 ∧ (P j).length = 1) ∨
      (∃ k i j, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (P k).length = 1 ∧ (P i).length = 2 ∧ (P j).length = 2 ∧
        ∀ v, IsCompleteTo G v X → G.Adj v (a i) ∨ G.Adj v (a j)) := by
  classical
  have hpos : ∀ l, 0 < (P l).length := fun l => List.length_pos_iff.mpr (hP l).1
  set k1 := (P i).length - 1 with hk1
  set k2 := (P j).length - 1 with hk2
  have hpi := hpos i
  have hpj := hpos j
  by_cases h00 : k1 = 0
  · left; exact ⟨i, j, hij, by omega, by omega⟩
  set p1 : ℕ → V := fun t => (P i).getD t (a i) with hp1
  set p2 : ℕ → V := fun t => (P j).getD t (a j) with hp2
  have hp1I := IP_of_isInducedPath (hP i) (a i)
  have hp2I := IP_of_isInducedPath (hP j) (a j)
  have hp1mem : ∀ t, t ≤ k1 → p1 t ∈ P i := fun t ht => getD_mem _ (by have := hpos i; omega)
  have hp2mem : ∀ t, t ≤ k2 → p2 t ∈ P j := fun t ht => getD_mem _ (by have := hpos j; omega)
  have hp1a : ∀ t, t ≤ k1 → (p1 t = a i ↔ t = 0) := by
    intro t ht
    have h := head_iff (hP i).2.1 (a i) (s := t) (by have := hpos i; omega)
    rw [ha i, Option.some_inj] at h; rw [eq_comm]; exact h
  have hp2a : ∀ t, t ≤ k2 → (p2 t = a j ↔ t = 0) := by
    intro t ht
    have h := head_iff (hP j).2.1 (a j) (s := t) (by have := hpos j; omega)
    rw [ha j, Option.some_inj] at h; rw [eq_comm]; exact h
  have hp1b : ∀ t, t ≤ k1 → (p1 t = b i ↔ t = k1) := by
    intro t ht
    have h := last_iff (hP i).2.1 (a i) (s := t) (by have := hpos i; omega)
    rw [hb i, Option.some_inj] at h; rw [eq_comm, h]; have := hpos i; omega
  have hp2b : ∀ t, t ≤ k2 → (p2 t = b j ↔ t = k2) := by
    intro t ht
    have h := last_iff (hP j).2.1 (a j) (s := t) (by have := hpos j; omega)
    rw [hb j, Option.some_inj] at h; rw [eq_comm, h]; have := hpos j; omega
  have hQ := IP.append hp1I.rev hp2I
    (fun s t hs ht he => hdisj i j hij _ (hp1mem (k1 - s) (by omega))
      (Eq.mpr (congrArg (· ∈ P j) he) (hp2mem t ht)))
    (fun s t hs ht => by
      rw [hedge i j hij _ (hp1mem _ (by omega)) _ (hp2mem t ht), hp1a _ (by omega), hp2a t ht]
      omega)
  set f := app (fun t => p1 (k1 - t)) k1 p2 with hfdef
  set m := k1 + k2 + 1 with hm
  have hmodd : Odd m := by rw [Nat.odd_iff]; omega
  have hf : ∀ t, t ≤ m → (t ≤ k1 ∧ f t = p1 (k1 - t)) ∨ (k1 < t ∧ f t = p2 (t - k1 - 1)) := by
    intro t ht
    rcases Nat.lt_or_ge k1 t with h | h
    · right; exact ⟨h, app_gt h⟩
    · left; exact ⟨h, app_le h⟩
  have hf0 : f 0 = b i := by rw [hfdef, app_le (Nat.zero_le _)]; exact (hp1b _ (by omega)).mpr (by omega)
  have hfm : f m = b j := by
    rw [hfdef, app_gt (show k1 < m by omega)]; exact (hp2b _ (by omega)).mpr (by omega)
  have hfX : ∀ t, t ≤ m → f t ∉ X := by
    intro t ht
    rcases hf t ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]; exact hPX i _ (hp1mem _ (by omega))
    · rw [h2]; exact hPX j _ (hp2mem _ (by omega))
  have hfint : ∀ t, 0 < t → t < m → ¬ IsCompleteTo G (f t) X := by
    intro t h0 hm' hc
    rcases hf t (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at hc
      have := (hp1b _ (by omega)).mp ((hbX i _ (hp1mem _ (by omega))).mp hc); omega
    · rw [h2] at hc
      have := (hp2b _ (by omega)).mp ((hbX j _ (hp2mem _ (by omega))).mp hc); omega
  have hbiX : IsCompleteTo G (b i) X := (hbX i _ (List.mem_of_mem_getLast? (hb i))).mpr rfl
  have hbjX : IsCompleteTo G (b j) X := (hbX j _ (List.mem_of_mem_getLast? (hb j))).mpr rfl
  have hbkX : IsCompleteTo G (b k) X := (hbX k _ (List.mem_of_mem_getLast? (hb k))).mpr rfl
  have hAC := ac_of_conn hXne hX
  have hno : ¬ ∃ t, t < m ∧ XC G (yf X) (f t) ∧ XC G (yf X) (f (t + 1)) := by
    rintro ⟨t, ht, h1, h2⟩
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      exact hfint 1 (by omega) (by omega) (xc_iff.mp h2).2
    · exact hfint t h (by omega) (xc_iff.mp h1).2
  have hcor : ∀ v, IsCompleteTo G v X → ∃ t, 0 < t ∧ t < m ∧ G.Adj v (f t) := by
    intro v hv
    have hvX : v ∉ X := fun h => G.irrefl (hv v h)
    exact corollary_2_1 hG hAC hQ hmodd (fun t ht => by rw [mem_yf]; exact hfX t ht)
      (by rw [hf0]; exact xc_of (hfX 0 (by omega) ∘ (hf0 ▸ ·)) hbiX)
      (by rw [hfm]; exact xc_of (fun h => hfX m le_rfl (hfm ▸ h)) hbjX) hno (xc_of hvX hv)
  have hbk : b k = a k := by
    obtain ⟨t, h0, hm', hadj⟩ := hcor (b k) hbkX
    have hbkmem : b k ∈ P k := List.mem_of_mem_getLast? (hb k)
    rcases hf t (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at hadj
      exact ((hedge k i (Ne.symm hik) _ hbkmem _ (hp1mem _ (by omega))).mp hadj).1
    · rw [h2] at hadj
      exact ((hedge k j (Ne.symm hjk) _ hbkmem _ (hp2mem _ (by omega))).mp hadj).1
  have hk1len : (P k).length = 1 := by
    by_contra h
    have h2 : 2 ≤ (P k).length := by have := hpos k; omega
    exact ends_ne (hP k) h2 (ha k) (hb k) hbk.symm
  by_cases h20 : k2 = 0
  · left; exact ⟨j, k, hjk, by omega, hk1len⟩
  by_cases hm3 : m = 3
  · right
    refine ⟨k, i, j, hij, hik, hjk, hk1len, by omega, by omega, fun v hv => ?_⟩
    obtain ⟨t, h0, hm', hadj⟩ := hcor v hv
    have : t = 1 ∨ t = 2 := by omega
    rcases this with rfl | rfl
    · left
      rw [hfdef, app_le (show 1 ≤ k1 by omega), show k1 - 1 = 0 by omega] at hadj
      rwa [(hp1a 0 (by omega)).mpr rfl] at hadj
    · right
      rw [hfdef, app_gt (show k1 < 2 by omega), show 2 - k1 - 1 = 0 by omega] at hadj
      rwa [(hp2a 0 (by omega)).mpr rfl] at hadj
  exfalso
  have hk1' : 2 ≤ k1 := by omega
  set L := (List.range (m + 1)).map f with hLdef
  have hL := isInducedPath_of_IP hQ
  have hLlen : L.length = m + 1 := by simp [hLdef]
  have h25 := lemma_2_5 G hG X hX L hL (fun w hw => by
      obtain ⟨t, ht, rfl⟩ := (list_IP_facts (H := G) (q := f) (ℓ := m)).2.2.2 w |>.mp hw
      exact hfX t ht) (by rw [hLlen]; simpa using hmodd) (b i) (b j)
    (by rw [(list_IP_facts (H := G) (q := f) (ℓ := m)).2.1, hf0])
    (by rw [(list_IP_facts (H := G) (q := f) (ℓ := m)).2.2.1, hfm]) hbiX hbjX
    (by
      rintro ⟨t, u, w, hu, hw, hu', hw'⟩
      obtain ⟨ht, rfl⟩ := rangeMap_get_none hu
      obtain ⟨ht1, rfl⟩ := rangeMap_get_none hw
      rcases Nat.eq_zero_or_pos t with h | h
      · subst h; exact hfint 1 (by omega) (by omega) hw'
      · exact hfint t h (by omega) hu')
    (a k) (hbk ▸ hbkX)
  have hakP : a k ∈ P k := List.mem_of_mem_head? (ha k)
  rcases h25 with ⟨t, x, ht, hx, hadj⟩ | hall
  · obtain ⟨-, rfl⟩ := rangeMap_get_none hx
    rcases hf t (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at hadj
      have := ((hedge k i (Ne.symm hik) _ hakP _ (hp1mem _ (by omega))).mp hadj).2
      have := (hp1a _ (by omega)).mp this; omega
    · omega
  · have hka : G.Adj (a k) (f k1) := by
      rw [hfdef, app_le le_rfl, Nat.sub_self, (hp1a 0 (by omega)).mpr rfl]
      exact (hedge k i (Ne.symm hik) _ hakP _ (List.mem_of_mem_head? (ha i))).mpr ⟨rfl, rfl⟩
    have := (hall k1 (f k1) (by omega) (by rw [hLlen]; omega) (rangeMap_get (by omega))).mp hka
    rw [hLlen] at this; omega
theorem lemma_2_8 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (X : Set V) (hX : IsConnectedSet Gᶜ X)
    (a b : Fin 3 → V) (P : Fin 3 → List V) (hP : ∀ i, IsInducedPath G (P i))
    (ha : ∀ i, (P i).head? = some (a i)) (hb : ∀ i, (P i).getLast? = some (b i))
    (hdisj : ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j)
    (hedge : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, (G.Adj x y ↔ x = a i ∧ y = a j))
    (hPX : ∀ i, ∀ x ∈ P i, x ∉ X)
    (hbX : ∀ i, ∀ x ∈ P i, (IsCompleteTo G x X ↔ x = b i)) :
    (∃ i j, i ≠ j ∧ (P i).length = 1 ∧ (P j).length = 1) ∨
      (∃ k i j, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (P k).length = 1 ∧ (P i).length = 2 ∧ (P j).length = 2 ∧
        ∀ v, IsCompleteTo G v X → G.Adj v (a i) ∨ G.Adj v (a j)) := by
  rcases X.eq_empty_or_nonempty with hXe | hXne
  · left
    have h1 : ∀ l, (P l).length = 1 := by
      intro l
      have hpos := List.length_pos_iff.mpr (hP l).1
      by_contra h
      have h2 : 2 ≤ (P l).length := by omega
      have e0 := (hbX l _ (List.mem_of_mem_head? (ha l))).mp (fun x hx => by simp [hXe] at hx)
      exact ends_ne (hP l) h2 (ha l) (hb l) e0
    exact ⟨0, 1, by decide, h1 0, h1 1⟩
  have key : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      ((P i).length - 1) % 2 = ((P j).length - 1) % 2 →
      (∃ i j, i ≠ j ∧ (P i).length = 1 ∧ (P j).length = 1) ∨
      (∃ k i j, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (P k).length = 1 ∧ (P i).length = 2 ∧ (P j).length = 2 ∧
        ∀ v, IsCompleteTo G v X → G.Adj v (a i) ∨ G.Adj v (a j)) := by
    intro i j k hij hik hjk hpar
    rcases le_total (P j).length (P i).length with h | h
    · exact l28_pair hG hX a b P hP ha hb hdisj hedge hPX hbX i j k hij hik hjk hpar h hXne
    · exact l28_pair hG hX a b P hP ha hb hdisj hedge hPX hbX j i k (Ne.symm hij) hjk hik
        hpar.symm h hXne
  by_cases e1 : ((P 0).length - 1) % 2 = ((P 1).length - 1) % 2
  · exact key 0 1 2 (by decide) (by decide) (by decide) e1
  by_cases e2 : ((P 0).length - 1) % 2 = ((P 2).length - 1) % 2
  · exact key 0 2 1 (by decide) (by decide) (by decide) e2
  exact key 1 2 0 (by decide) (by decide) (by decide) (by omega)
end G9
variable {V : Type*}
section comp
variable {G : SimpleGraph V}
theorem c_reach_inv {S P : Set V} (hP : ∀ b ∈ P, ∀ c ∈ S, G.Adj b c → c ∈ P) {p z : V}
    (hp : p ∈ S) (hz : z ∈ S) (hpP : p ∈ P)
    (h : (G.induce S).Reachable ⟨p, hp⟩ ⟨z, hz⟩) : z ∈ P := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  have key : ∀ w : S, Relation.ReflTransGen (G.induce S).Adj ⟨p, hp⟩ w → w.1 ∈ P := by
    intro w hw
    induction hw with
    | refl => exact hpP
    | tail _ hbc ih => exact hP _ ih _ (Subtype.prop _) hbc
  exact key _ h
theorem c_reach_mono {S T : Set V} (hST : S ⊆ T) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (h : (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    (G.induce T).Reachable ⟨u, hST hu⟩ ⟨v, hST hv⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
  have key : ∀ w : S, Relation.ReflTransGen (G.induce S).Adj ⟨u, hu⟩ w →
      Relation.ReflTransGen (G.induce T).Adj ⟨u, hST hu⟩ ⟨w.1, hST w.2⟩ := by
    intro w hw
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail hbc
  exact key _ h
theorem c_reach_of_adj {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) (h : G.Adj u v) :
    (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h)
def RSet (G : SimpleGraph V) (X : Set V) (x : V) : Set V :=
  {z | ∃ (hx : x ∈ X) (hz : z ∈ X), (G.induce X).Reachable ⟨x, hx⟩ ⟨z, hz⟩}
theorem rset_sub {X : Set V} {x : V} : RSet G X x ⊆ X := fun _ ⟨_, hz, _⟩ => hz
theorem self_mem_rset {X : Set V} {x : V} (hx : x ∈ X) : x ∈ RSet G X x :=
  ⟨hx, hx, SimpleGraph.Reachable.refl _⟩
theorem rset_reach {X : Set V} {x : V} (hx : x ∈ X) {z : V} (hz : z ∈ RSet G X x) :
    (G.induce (RSet G X x)).Reachable ⟨x, self_mem_rset hx⟩ ⟨z, hz⟩ := by
  obtain ⟨-, hzX, hr⟩ := hz
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have key : ∀ w : X, Relation.ReflTransGen (G.induce X).Adj ⟨x, hx⟩ w →
      ∃ hw : w.1 ∈ RSet G X x,
        (G.induce (RSet G X x)).Reachable ⟨x, self_mem_rset hx⟩ ⟨w.1, hw⟩ := by
    intro w hw
    induction hw with
    | refl => exact ⟨self_mem_rset hx, SimpleGraph.Reachable.refl _⟩
    | @tail b c hab hbc ih =>
      obtain ⟨hb, hrb⟩ := ih
      have hc : c.1 ∈ RSet G X x :=
        ⟨hx, c.2, (SimpleGraph.reachable_iff_reflTransGen _ _).2 (hab.tail hbc)⟩
      exact ⟨hc, hrb.trans (c_reach_of_adj hb hc hbc)⟩
  obtain ⟨_, h⟩ := key ⟨z, hzX⟩ hr
  exact h
theorem rset_conn {X : Set V} {x : V} (hx : x ∈ X) : IsConnectedSet G (RSet G X x) := by
  intro u hu v hv
  exact (rset_reach hx hu).symm.trans (rset_reach hx hv)
theorem conn_reach {S T : Set V} (hS : IsConnectedSet G S) (hST : S ⊆ T) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) : (G.induce T).Reachable ⟨u, hST hu⟩ ⟨v, hST hv⟩ :=
  c_reach_mono hST hu hv (hS u hu v hv)
theorem rset_comp {X : Set V} {x : V} (hx : x ∈ X) : IsComponentOf G X (RSet G X x) := by
  refine ⟨⟨x, self_mem_rset hx⟩, rset_sub, rset_conn hx, ?_⟩
  intro D hRD hDX hD z hz
  exact ⟨hx, hDX hz, conn_reach hD hDX (hRD (self_mem_rset hx)) hz⟩
theorem comp_eq_rset {X C0 : Set V} (hC : IsComponentOf G X C0) {x : V} (hx : x ∈ C0) :
    C0 = RSet G X x := by
  have hxX := hC.2.1 hx
  have h1 : C0 ⊆ RSet G X x := fun z hz => ⟨hxX, hC.2.1 hz, conn_reach hC.2.2.1 hC.2.1 hx hz⟩
  exact Set.Subset.antisymm h1 (hC.2.2.2 _ h1 rset_sub (rset_conn hxX))
theorem comp_adj {X C0 : Set V} (hC : IsComponentOf G X C0) {z y : V} (hz : z ∈ C0)
    (hy : y ∈ X) (h : G.Adj z y) : y ∈ C0 := by
  rw [comp_eq_rset hC hz]
  exact ⟨hC.2.1 hz, hy, c_reach_of_adj _ _ h⟩
theorem comp_reach {X C0 : Set V} (hC : IsComponentOf G X C0) {z y : V} (hz : z ∈ C0)
    (hy : y ∈ X) (h : (G.induce X).Reachable ⟨z, hC.2.1 hz⟩ ⟨y, hy⟩) : y ∈ C0 := by
  rw [comp_eq_rset hC hz]
  exact ⟨hC.2.1 hz, hy, h⟩
theorem not_conn_split {S P Q : Set V} (hS : S = P ∪ Q) (hPQ : Disjoint P Q)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hno : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) :
    ¬ IsConnectedSet G S := by
  intro hc
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  have hpS : p ∈ S := hS ▸ Or.inl hp
  have hqS : q ∈ S := hS ▸ Or.inr hq
  have := c_reach_inv (P := P) (fun b hb c hc' hbc => by
      rw [hS] at hc'
      rcases hc' with h | h
      · exact h
      · exact absurd hbc (hno b hb c h)) hpS hqS hp (hc p hpS q hqS)
  exact Set.disjoint_left.1 hPQ this hq
theorem comp_sub_part {S P Q C0 : Set V} (hS : S = P ∪ Q)
    (hno : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) (hC : IsComponentOf G S C0) {p : V}
    (hp : p ∈ C0) (hpP : p ∈ P) : C0 ⊆ P := by
  intro z hz
  exact c_reach_inv (P := P) (fun b hb c hc' hbc => by
      rw [hS] at hc'
      rcases hc' with h | h
      · exact h
      · exact absurd hbc (hno b hb c h)) (hC.2.1 hp) (hC.2.1 hz) hpP
    (conn_reach hC.2.2.1 hC.2.1 hp hz)
end comp
section conn
variable {G : SimpleGraph V}
theorem rset_eq {X : Set V} {x y : V} (hy : y ∈ RSet G X x) : RSet G X y = RSet G X x := by
  obtain ⟨hx, hyX, hr⟩ := hy
  ext z; constructor
  · rintro ⟨_, hz, hr'⟩; exact ⟨hx, hz, hr.trans hr'⟩
  · rintro ⟨_, hz, hr'⟩; exact ⟨hyX, hz, hr.symm.trans hr'⟩
theorem rset_adj {X : Set V} {x y z : V} (hy : y ∈ RSet G X x) (hz : z ∈ X) (h : G.Adj y z) :
    z ∈ RSet G X x := by
  obtain ⟨hx, hyX, hr⟩ := hy
  exact ⟨hx, hz, hr.trans (c_reach_of_adj hyX hz h)⟩
theorem conn_hub {X : Set V} {z : V} (hz : z ∈ X)
    (h : ∀ x ∈ X, ∃ T ⊆ X, x ∈ T ∧ z ∈ T ∧ IsConnectedSet G T) : IsConnectedSet G X := by
  have key : ∀ x (hx : x ∈ X), (G.induce X).Reachable ⟨z, hz⟩ ⟨x, hx⟩ := by
    intro x hx
    obtain ⟨T, hTX, hxT, hzT, hT⟩ := h x hx
    exact c_reach_mono hTX hzT hxT (hT z hzT x hxT)
  intro u hu v hv
  exact (key u hu).symm.trans (key v hv)
theorem conn_union {S T : Set V} (hS : IsConnectedSet G S) (hT : IsConnectedSet G T) {x : V}
    (hxS : x ∈ S) (hxT : x ∈ T) : IsConnectedSet G (S ∪ T) := by
  apply conn_hub (z := x) (Or.inl hxS)
  intro y hy
  rcases hy with hy | hy
  · exact ⟨S, Set.subset_union_left, hy, hxS, hS⟩
  · exact ⟨T, Set.subset_union_right, hy, hxT, hT⟩
theorem conn_insert {Y : Set V} (hY : IsConnectedSet G Y) {y0 v : V}
    (hy0 : y0 ∈ Y) (hadj : G.Adj v y0) : IsConnectedSet G (insert v Y) := by
  have hsub : Y ⊆ insert v Y := Set.subset_insert v Y
  let f : G.induce Y →g G.induce (insert v Y) :=
    { toFun := fun x => ⟨x.1, hsub x.2⟩
      map_rel' := fun h => h }
  have hv : ∀ a (ha : a ∈ Y), (G.induce (insert v Y)).Reachable ⟨v, Set.mem_insert v Y⟩
      ⟨a, hsub ha⟩ := by
    intro a ha
    have h1 : (G.induce (insert v Y)).Adj ⟨v, Set.mem_insert v Y⟩ ⟨y0, hsub hy0⟩ := hadj
    exact h1.reachable.trans ((hY y0 hy0 a ha).map f)
  intro a ha b hb
  rcases Set.mem_insert_iff.mp ha with rfl | ha'
  · rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · rfl
    · exact hv b hb'
  · rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · exact (hv a ha').symm
    · exact (hY a ha' b hb').map f
theorem conn_union_adj {S T : Set V} (hS : IsConnectedSet G S) (hT : IsConnectedSet G T)
    {x y : V} (hx : x ∈ S) (hy : y ∈ T) (hxy : G.Adj x y) : IsConnectedSet G (S ∪ T) := by
  have h1 : IsConnectedSet G (insert y S) := conn_insert hS hx hxy.symm
  have he : S ∪ T = insert y S ∪ T := by
    ext w; simp only [Set.mem_union, Set.mem_insert_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((rfl | h) | h)
      · exact Or.inr hy
      · exact Or.inl h
      · exact Or.inr h
  rw [he]; exact conn_union h1 hT (Set.mem_insert _ _) hy
theorem conn_single (x : V) : IsConnectedSet G {x} := by
  intro u hu v hv
  simp only [Set.mem_singleton_iff] at hu hv
  subst hu; subst hv; rfl
theorem conn_of_chain : ∀ (l : List V),
    (∀ i (h : i + 1 < l.length), G.Adj (l[i]'(by omega)) (l[i + 1]'h)) →
    IsConnectedSet G {v | v ∈ l}
  | [], _ => by intro u hu; simp at hu
  | [x], _ => by
    intro u hu v hv
    simp only [List.mem_singleton, Set.mem_ofPred_eq] at hu hv
    subst hu; subst hv; rfl
  | x :: y :: l, h => by
    have ih := conn_of_chain (y :: l) (fun i hi => by
      have := h (i + 1) (by simp at hi ⊢; omega)
      simpa using this)
    have hxy : G.Adj x y := by simpa using h 0 (by simp)
    have := conn_insert ih (y0 := y) (by simp) hxy
    convert this using 1
    ext v; simp
theorem chain_of_ip {l : List V} (hl : IsInducedPath G l) :
    ∀ i (h : i + 1 < l.length), G.Adj (l[i]'(by omega)) (l[i + 1]'h) := by
  intro i h
  have := (hl.2.2 ⟨i, by omega⟩ ⟨i + 1, h⟩).2 (Or.inl rfl)
  simpa using this
theorem comp_eq_of_conn {X C : Set V} (hX : IsConnectedSet G X) (hC : IsComponentOf G X C) :
    C = X :=
  Set.Subset.antisymm hC.2.1 (hC.2.2.2 X hC.2.1 le_rfl hX)
theorem comp_meets {X P Q : Set V}
    (h : ∀ c ∈ X, ∃ T ⊆ X, c ∈ T ∧ IsConnectedSet G T ∧ (T ∩ P).Nonempty ∧ (T ∩ Q).Nonempty)
    (C : Set V) (hC : IsComponentOf G X C) : (C ∩ P).Nonempty ∧ (C ∩ Q).Nonempty := by
  obtain ⟨c, hc⟩ := hC.1
  obtain ⟨T, hTX, hcT, hT, ⟨p, hpT, hp⟩, ⟨q, hqT, hq⟩⟩ := h c (hC.2.1 hc)
  have hu : IsConnectedSet G (C ∪ T) := conn_union hC.2.2.1 hT hc hcT
  have hsub := hC.2.2.2 (C ∪ T) Set.subset_union_left (Set.union_subset hC.2.1 hTX) hu
  exact ⟨⟨p, hsub (Or.inr hpT), hp⟩, ⟨q, hsub (Or.inr hqT), hq⟩⟩
end conn
section G10
variable {V : Type*}
theorem not_conn_sub {H : SimpleGraph V} {S P : Set V} (hPS : P ⊆ S) (hP : P.Nonempty)
    (hQ : ∃ q ∈ S, q ∉ P) (hno : ∀ p ∈ P, ∀ q ∈ S, q ∉ P → ¬ H.Adj p q) :
    ¬ IsConnectedSet H S := by
  intro hc
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hqS, hqP⟩ := hQ
  exact hqP (c_reach_inv (P := P) (fun b hb c hc' hbc => by
      by_contra h; exact hno b hb c hc' h hbc) (hPS hp) hqS hp (hc p (hPS hp) q hqS))
theorem comp_disj {H : SimpleGraph V} {X C D : Set V} (hC : IsComponentOf H X C)
    (hD : IsComponentOf H X D) (hne : C ≠ D) {x : V} (hxC : x ∈ C) (hxD : x ∈ D) : False :=
  hne ((comp_eq_rset hC hxC).trans (comp_eq_rset hD hxD).symm)
theorem comp_nadj {H : SimpleGraph V} {X C D : Set V} (hC : IsComponentOf H X C)
    (hD : IsComponentOf H X D) (hne : C ≠ D) {x y : V} (hx : x ∈ C) (hy : y ∈ D) :
    ¬ H.Adj x y :=
  fun h => comp_disj hC hD hne (comp_adj hC hx (hD.2.1 hy) h) hy
theorem anti_complete {G : SimpleGraph V} {X C D : Set V} (hC : IsComponentOf Gᶜ X C)
    (hD : IsComponentOf Gᶜ X D) (hne : C ≠ D) {x y : V} (hx : x ∈ C) (hy : y ∈ D) :
    G.Adj x y := by
  by_contra h
  have hxy : x ≠ y := fun e => comp_disj hC hD hne hx (e ▸ hy)
  exact comp_nadj hC hD hne hx hy (by rw [SimpleGraph.compl_adj]; exact ⟨hxy, h⟩)
theorem exists_other_comp {H : SimpleGraph V} {X C : Set V} (hX : ¬ IsConnectedSet H X)
    (hC : IsComponentOf H X C) : ∃ D, IsComponentOf H X D ∧ D ≠ C := by
  by_contra h
  apply hX
  have h' : ∀ D, IsComponentOf H X D → D = C := fun D hD => by
    by_contra hne; exact h ⟨D, hD, hne⟩
  have hsub : X ⊆ C := fun x hx => by
    rw [← h' _ (rset_comp hx)]; exact self_mem_rset hx
  have heq : C = X := Set.Subset.antisymm hC.2.1 hsub
  rw [← heq]; exact hC.2.2.1
theorem comp_two {H : SimpleGraph V} {X C : Set V} (hC : IsComponentOf H X C)
    (hns : ∀ a, ¬ IsComponentOf H X {a}) (x : V) : ∃ y ∈ C, y ≠ x := by
  by_contra h
  have hsub : C ⊆ {x} := fun y hy => by
    by_contra hne; exact h ⟨y, hy, hne⟩
  obtain ⟨c, hc⟩ := hC.1
  have hcx : c = x := hsub hc
  subst hcx
  have : C = {c} := Set.Subset.antisymm hsub (by simpa using hc)
  exact hns c (this ▸ hC)
theorem ip_interior_rset {H : SimpleGraph V} {S : Set V} {q : ℕ → V} {ℓ : ℕ} (hq : IP H q ℓ)
    (hint : ∀ t, 0 < t → t < ℓ → q t ∈ S) :
    ∀ t, 0 < t → t < ℓ → q t ∈ RSet H S (q 1) := by
  intro t h0 hl
  induction t with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; exact self_mem_rset (hint 1 (by omega) hl)
    · exact rset_adj (ih hn (by omega)) (hint _ h0 hl)
        ((hq.adj n (n + 1) (by omega) (by omega)).mpr (Or.inl rfl))
theorem bal_of_IP {G : SimpleGraph V} {A B : Set V}
    (h1 : ∀ (q : ℕ → V) (ℓ : ℕ), IP G q ℓ → Odd ℓ → q 0 ∈ B → q ℓ ∈ B →
      ¬ G.Adj (q 0) (q ℓ) → (∀ t, 0 < t → t < ℓ → q t ∈ A) → False)
    (h2 : ∀ (q : ℕ → V) (ℓ : ℕ), IP Gᶜ q ℓ → Odd ℓ → q 0 ∈ A → q ℓ ∈ A →
      G.Adj (q 0) (q ℓ) → (∀ t, 0 < t → t < ℓ → q t ∈ B) → False) :
    IsBalanced G A B := by
  refine ⟨fun p u v hp hodd hu hv huB hvB hna hint => ?_,
    fun p u v hp hodd hu hv huA hvA ha hint => ?_⟩
  · refine h1 (fun t => p.getD t u) (p.length - 1) (IP_of_isInducedPath hp u) hodd ?_ ?_ ?_ ?_
    · show p.getD 0 u ∈ B; rw [getD_head hu]; exact huB
    · show p.getD (p.length - 1) u ∈ B; rw [getD_last hv]; exact hvB
    · show ¬ G.Adj (p.getD 0 u) (p.getD (p.length - 1) u)
      rw [getD_head hu, getD_last hv]; exact hna
    · intro t h0 hl; exact idx_interior hp hu hv hint t h0 hl
  · refine h2 (fun t => p.getD t u) (p.length - 1) (IP_of_isInducedPath hp u) hodd ?_ ?_ ?_ ?_
    · show p.getD 0 u ∈ A; rw [getD_head hu]; exact huA
    · show p.getD (p.length - 1) u ∈ A; rw [getD_last hv]; exact hvA
    · show G.Adj (p.getD 0 u) (p.getD (p.length - 1) u)
      rw [getD_head hu, getD_last hv]; exact ha
    · intro t h0 hl; exact idx_interior hp hu hv hint t h0 hl
theorem anti_len {G : SimpleGraph V} {q : ℕ → V} {ℓ : ℕ} (hq : IP Gᶜ q ℓ) (hodd : Odd ℓ)
    (ha : G.Adj (q 0) (q ℓ)) : 3 ≤ ℓ := by
  rcases hodd with ⟨r, hr⟩
  by_contra h
  have h1 : ℓ = 1 := by omega
  subst h1
  have := (hq.adj 0 1 (by omega) le_rfl).mpr (Or.inl rfl)
  rw [SimpleGraph.compl_adj] at this; exact this.2 ha
theorem path_len {G : SimpleGraph V} {q : ℕ → V} {ℓ : ℕ} (hq : IP G q ℓ) (hodd : Odd ℓ)
    (hna : ¬ G.Adj (q 0) (q ℓ)) : 3 ≤ ℓ := by
  rcases hodd with ⟨r, hr⟩
  by_contra h
  have h1 : ℓ = 1 := by omega
  subst h1
  exact hna ((hq.adj 0 1 (by omega) le_rfl).mpr (Or.inl rfl))
theorem int_nb {H : SimpleGraph V} {q : ℕ → V} {ℓ : ℕ} (hq : IP H q ℓ) (h3 : 3 ≤ ℓ) (t : ℕ)
    (h0 : 0 < t) (hl : t < ℓ) : ∃ s, 0 < s ∧ s < ℓ ∧ H.Adj (q t) (q s) := by
  rcases Nat.lt_or_ge 1 t with h | h
  · exact ⟨t - 1, by omega, by omega, (hq.adj t (t - 1) (by omega) (by omega)).mpr (Or.inr (by omega))⟩
  · exact ⟨t + 1, by omega, by omega, (hq.adj t (t + 1) (by omega) (by omega)).mpr (Or.inl rfl)⟩
theorem bal_global {G : SimpleGraph V} {A B : Set V}
    (h : ∀ C D, IsComponentOf G A C → IsComponentOf Gᶜ B D → IsBalanced G C D) :
    IsBalanced G A B := by
  refine bal_of_IP (fun q ℓ hq hodd h0 hl hna hint => ?_)
    (fun q ℓ hq hodd h0 hl ha hint => ?_)
  · have h3 := path_len hq hodd hna
    have hne : q 0 ≠ q ℓ := fun e => by have := hq.inj 0 ℓ (by omega) le_rfl e; omega
    have h1A : q 1 ∈ A := hint 1 (by omega) (by omega)
    refine bal_path (h _ _ (rset_comp h1A) (rset_comp h0)) hq hodd (self_mem_rset h0)
      (rset_adj (self_mem_rset h0) hl ?_) hna (ip_interior_rset hq hint)
    rw [SimpleGraph.compl_adj]; exact ⟨hne, hna⟩
  · have h3 := anti_len hq hodd ha
    have h1B : q 1 ∈ B := hint 1 (by omega) (by omega)
    exact bal_anti (h _ _ (rset_comp h0) (rset_comp h1B)) hq hodd (self_mem_rset h0)
      (rset_adj (self_mem_rset h0) hl ha) ha (ip_interior_rset hq hint)
theorem bal_mono {G : SimpleGraph V} {A B A' B' : Set V} (h : IsBalanced G A B) (hA : A' ⊆ A)
    (hB : B' ⊆ B) : IsBalanced G A' B' :=
  ⟨fun p u v hp ho hu hv hu' hv' hn hi =>
      h.1 p u v hp ho hu hv (hB hu') (hB hv') hn (fun w hw h1 h2 => hA (hi w hw h1 h2)),
    fun p u v hp ho hu hv hu' hv' hn hi =>
      h.2 p u v hp ho hu hv (hA hu') (hA hv') hn (fun w hw h1 h2 => hB (hi w hw h1 h2))⟩
theorem bal_drop_complete {G : SimpleGraph V} {C B : Set V}
    (h : IsBalanced G {a | a ∈ C ∧ ¬ IsCompleteTo G a B} B) : IsBalanced G C B := by
  refine bal_of_IP (fun q ℓ hq hodd h0 hl hna hint => ?_)
    (fun q ℓ hq hodd h0 hl ha hint => ?_)
  · refine bal_path h hq hodd h0 hl hna (fun t h1 h2 => ⟨hint t h1 h2, fun hc => ?_⟩)
    have a0 := (hq.adj t 0 (by omega) (by omega)).mp (hc _ h0)
    have a1 := (hq.adj t ℓ (by omega) le_rfl).mp (hc _ hl)
    rcases hodd with ⟨r, hr⟩; omega
  · have h3 := anti_len hq hodd ha
    refine bal_anti h hq hodd ⟨h0, fun hc => ?_⟩ ⟨hl, fun hc => ?_⟩ ha hint
    · have := (hq.adj 0 1 (by omega) (by omega)).mpr (Or.inl rfl)
      rw [SimpleGraph.compl_adj] at this; exact this.2 (hc _ (hint 1 (by omega) (by omega)))
    · have := (hq.adj ℓ (ℓ - 1) le_rfl (by omega)).mpr (Or.inr (by omega))
      rw [SimpleGraph.compl_adj] at this
      exact this.2 (hc _ (hint (ℓ - 1) (by omega) (by omega)))
theorem bal_star [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : IsBerge G) {S : Set V}
    {a1 : V} (ha1 : a1 ∉ S) (hN : ∀ v, G.Adj a1 v → v ∈ S)
    (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v → G.Adj a1 u ∧ G.Adj a1 v) :
    IsBalanced G Sᶜ S := by
  have h26 : IsBalanced G (Sᶜ \ {a1}) {v | G.Adj a1 v} := by
    refine lemma_2_6 G hG _ _ ?_ a1 (fun h => h.2 rfl) (fun h => G.irrefl h)
      (fun x hx => hx) (fun x hx h => hx.1 (hN x h))
    exact Set.disjoint_left.mpr (fun x hx hx' => hx.1 (hN x hx'))
  refine bal_of_IP (fun q ℓ hq hodd h0 hl hna hint => ?_)
    (fun q ℓ hq hodd h0 hl ha hint => ?_)
  · have h3 := path_len hq hodd hna
    have hne : q 0 ≠ q ℓ := fun e => by have := hq.inj 0 ℓ (by omega) le_rfl e; omega
    obtain ⟨e0, el⟩ := hS _ h0 _ hl hne hna
    refine bal_path h26 hq hodd e0 el hna (fun t h1 h2 => ⟨hint t h1 h2, fun he => ?_⟩)
    have he' : q t = a1 := he
    have a0 := (hq.adj t 0 (by omega) (by omega)).mp (he' ▸ e0)
    have a1' := (hq.adj t ℓ (by omega) le_rfl).mp (he' ▸ el)
    rcases hodd with ⟨r, hr⟩; omega
  · have h3 := anti_len hq hodd ha
    have hintN : ∀ t, 0 < t → t < ℓ → G.Adj a1 (q t) := by
      intro t h1 h2
      obtain ⟨s, hs1, hs2, hadj⟩ := int_nb hq h3 t h1 h2
      rw [SimpleGraph.compl_adj] at hadj
      exact (hS _ (hint t h1 h2) _ (hint s hs1 hs2) hadj.1 hadj.2).1
    refine bal_anti h26 hq hodd ⟨h0, fun he => ?_⟩ ⟨hl, fun he => ?_⟩ ha hintN
    · have he' : q 0 = a1 := he
      have := (hq.adj 0 1 (by omega) (by omega)).mpr (Or.inl rfl)
      rw [SimpleGraph.compl_adj, he'] at this
      exact this.2 (hintN 1 (by omega) (by omega))
    · have he' : q ℓ = a1 := he
      have := (hq.adj ℓ (ℓ - 1) le_rfl (by omega)).mpr (Or.inr (by omega))
      rw [SimpleGraph.compl_adj, he'] at this
      exact this.2 (hintN (ℓ - 1) (by omega) (by omega))
theorem l41_main [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : IsBerge G) {A B : Set V}
    (hAB : IsSkewPartition G A B) {a1 : V} (h1 : IsComponentOf G A {a1}) :
    AdmitsBalancedSkewPartition G := by
  obtain ⟨hdisj, hcov, hAc, hBc⟩ := hAB
  have ha1A : a1 ∈ A := h1.2.1 rfl
  have hN : ∀ v, G.Adj a1 v → v ∈ B := by
    intro v hv
    have hv' : v ∈ A ∪ B := hcov ▸ Set.mem_univ v
    rcases hv' with h | h
    · have h2 : v ∈ ({a1} : Set V) := comp_adj h1 rfl h hv
      rw [Set.mem_singleton_iff] at h2; subst h2; exact absurd hv (G.irrefl)
    · exact h
  have ha2 : ∃ a2 ∈ A, a2 ≠ a1 := by
    by_contra h; apply hAc
    have : A = {a1} := Set.Subset.antisymm
      (fun x hx => by by_contra hx'; exact h ⟨x, hx, hx'⟩) (by simpa using ha1A)
    rw [this]; exact conn_single a1
  obtain ⟨a2, ha2A, ha2ne⟩ := ha2
  have key : ∀ S : Set V, S ⊆ B → (∀ v, G.Adj a1 v → v ∈ S) → ¬ IsConnectedSet Gᶜ S →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v → G.Adj a1 u ∧ G.Adj a1 v) →
      AdmitsBalancedSkewPartition G := by
    intro S hSB hNS hSc hS
    have ha1S : a1 ∉ S := fun h => Set.disjoint_left.1 hdisj ha1A (hSB h)
    refine ⟨Sᶜ, S, ⟨disjoint_compl_left, Set.compl_union_self S, ?_, hSc⟩,
      bal_star hG ha1S hNS hS⟩
    refine not_conn_sub (P := {a1}) (fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; exact ha1S)
      ⟨a1, rfl⟩ ⟨a2, fun h => Set.disjoint_left.1 hdisj ha2A (hSB h), ha2ne⟩ ?_
    intro p hp q hq hqP hadj
    rw [Set.mem_singleton_iff] at hp; subst hp
    exact hq (hNS q hadj)
  by_cases hNc : IsConnectedSet Gᶜ {v | G.Adj a1 v}
  swap
  · exact key {v | G.Adj a1 v} (fun v hv => hN v hv) (fun v hv => hv) hNc
      (fun u hu v hv _ _ => ⟨hu, hv⟩)
  have hBne : B.Nonempty := by
    by_contra h; apply hBc
    rw [Set.not_nonempty_iff_eq_empty] at h; subst h
    intro u hu; simp at hu
  have hb1 : ∃ b1 ∈ B, (∀ v, G.Adj a1 v → v ∈ RSet Gᶜ B b1) ∧
      ((∃ v, G.Adj a1 v) → G.Adj a1 b1) := by
    by_cases hne : ∃ v, G.Adj a1 v
    · obtain ⟨v, hv⟩ := hne
      exact ⟨v, hN v hv, fun w hw => ⟨hN v hv, hN w hw,
        conn_reach hNc (fun x hx => hN x hx) hv hw⟩, fun _ => hv⟩
    · obtain ⟨b, hb⟩ := hBne
      exact ⟨b, hb, fun w hw => absurd ⟨w, hw⟩ hne, fun h => absurd h hne⟩
  obtain ⟨b1, hb1B, hNB1, hb1N⟩ := hb1
  have hB1 := rset_comp (G := Gᶜ) hb1B
  obtain ⟨D, hD, hDne⟩ := exists_other_comp hBc hB1
  obtain ⟨b2, hb2⟩ := hD.1
  have hb2c : ∀ x ∈ RSet Gᶜ B b1, G.Adj b2 x := fun x hx => anti_complete hD hB1 hDne hb2 hx
  have hb2B1 : b2 ∉ RSet Gᶜ B b1 := fun h => comp_disj hD hB1 hDne hb2 h
  have hI : ∀ x ∈ insert b1 {v | G.Adj a1 v}, x ∈ RSet Gᶜ B b1 := by
    intro x hx
    rcases hx with rfl | hx
    · exact self_mem_rset hb1B
    · exact hNB1 x hx
  refine key (insert b2 (insert b1 {v | G.Adj a1 v})) ?_ ?_ ?_ ?_
  · intro x hx
    rcases hx with rfl | hx
    · exact hD.2.1 hb2
    · exact rset_sub (hI x hx)
  · intro v hv; exact Or.inr (Or.inr hv)
  · refine not_conn_sub (P := {b2}) (fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; exact Or.inl rfl)
      ⟨b2, rfl⟩ ⟨b1, Or.inr (Or.inl rfl), fun h => hb2B1 (by rw [Set.mem_singleton_iff] at h; rw [← h]; exact self_mem_rset hb1B)⟩ ?_
    intro p hp q hq hqP hadj
    rw [Set.mem_singleton_iff] at hp; subst hp
    have hq' : q ∈ insert b1 {v | G.Adj a1 v} := by
      rcases hq with h | h
      · exact absurd (by rw [h]; rfl) hqP
      · exact h
    rw [SimpleGraph.compl_adj] at hadj
    exact hadj.2 (hb2c q (hI q hq'))
  · intro u hu v hv huv hna
    have hu' : u ∈ insert b1 {v | G.Adj a1 v} := by
      rcases hu with rfl | h
      · rcases hv with rfl | hv'
        · exact absurd rfl huv
        · exact absurd (hb2c v (hI v hv')) hna
      · exact h
    have hv' : v ∈ insert b1 {v | G.Adj a1 v} := by
      rcases hv with rfl | h
      · exact absurd (hb2c u (hI u hu')).symm hna
      · exact h
    rcases hu' with rfl | hu''
    · rcases hv' with rfl | hv''
      · exact absurd rfl huv
      · exact ⟨hb1N ⟨v, hv''⟩, hv''⟩
    · rcases hv' with rfl | hv''
      · exact ⟨hu'', hb1N ⟨u, hu''⟩⟩
      · exact ⟨hu'', hv''⟩
theorem lemma_4_1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (A B : Set V) (hAB : IsSkewPartition G A B)
    (h1 : (∃ a, IsComponentOf G A {a}) ∨ (∃ b, IsComponentOf Gᶜ B {b})) :
    AdmitsBalancedSkewPartition G := by
  rcases h1 with ⟨a, ha⟩ | ⟨b, hb⟩
  · exact l41_main hG hAB ha
  · rw [← bsp_compl]
    have hAB' : IsSkewPartition Gᶜ B A := ⟨hAB.1.symm, by rw [Set.union_comm]; exact hAB.2.1,
      hAB.2.2.2, by rw [compl_compl]; exact hAB.2.2.1⟩
    exact l41_main ((isBerge_compl G).mpr hG) hAB' hb
end G10
section G11
variable {V : Type*}
theorem l42_core [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : IsBerge G) :
    ∀ n : ℕ, ∀ A B A1 B1 : Set V, ∀ b1 : V, IsSkewPartition G A B → IsComponentOf G A A1 →
      IsComponentOf Gᶜ B B1 → b1 ∈ B1 → (∀ a ∈ A1, ¬ G.Adj b1 a) →
      B.ncard + 2 * Fintype.card V - 2 * B1.ncard = n → AdmitsBalancedSkewPartition G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro A B A1 B1 b1 hAB hA1 hB1 hb1 hb1A hn
  have hcard : ∀ S : Set V, S.ncard ≤ Fintype.card V := fun S => by
    have := Set.ncard_le_card S; rwa [Nat.card_eq_fintype_card] at this
  by_cases hs : (∃ a, IsComponentOf G A {a}) ∨ (∃ b, IsComponentOf Gᶜ B {b})
  · exact lemma_4_1 G hG A B hAB hs
  have hsA : ∀ a, ¬ IsComponentOf G A {a} := fun a h => hs (Or.inl ⟨a, h⟩)
  have hsB : ∀ b, ¬ IsComponentOf Gᶜ B {b} := fun b h => hs (Or.inr ⟨b, h⟩)
  by_contra hfin
  obtain ⟨hdisj, hcov, hAc, hBc⟩ := hAB
  have memAB : ∀ x, x ∈ A ∨ x ∈ B := fun x => by
    have : x ∈ A ∪ B := hcov ▸ Set.mem_univ x
    exact this
  have notAB : ∀ x, x ∈ A → x ∉ B := fun x h1 h2 => Set.disjoint_left.1 hdisj h1 h2
  have hb1B : b1 ∈ B := hB1.2.1 hb1
  have hB1n := hcard B1
  have c1a : ∀ D, IsComponentOf Gᶜ B D → D ≠ B1 → ∀ v ∈ A, IsCompleteTo G v D →
      IsCompleteTo G v B1 := by
    intro D hD hDne v hvA hvD
    by_contra hvB1
    apply hfin
    have hvB : v ∉ B := notAB v hvA
    have hAB' : IsSkewPartition G (A \ {v}) (insert v B) := by
      refine ⟨Set.disjoint_left.mpr (fun x hx hx' => ?_), ?_, ?_, ?_⟩
      · rcases hx' with h | h
        · exact hx.2 h
        · exact notAB x hx.1 h
      · ext x; simp only [Set.mem_union, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_univ, iff_true]
        by_cases hxv : x = v
        · exact Or.inr (Or.inl hxv)
        · rcases memAB x with h | h
          · exact Or.inl ⟨h, hxv⟩
          · exact Or.inr (Or.inr h)
      · have hC0 := rset_comp (G := G) hvA
        obtain ⟨C2, hC2, hC2ne⟩ := exists_other_comp hAc hC0
        obtain ⟨y, hy, hyv⟩ := comp_two hC0 hsA v
        have hvC2 : v ∉ C2 := fun h => comp_disj hC2 hC0 hC2ne h (self_mem_rset hvA)
        refine not_conn_sub (P := C2) (fun x hx => ⟨hC2.2.1 hx, fun e => hvC2 (by
            rw [Set.mem_singleton_iff] at e; rw [← e]; exact hx)⟩) hC2.1
          ⟨y, ⟨rset_sub hy, hyv⟩, fun h => comp_disj hC2 hC0 hC2ne h hy⟩ ?_
        intro p hp q hq hqP hadj
        exact hqP (comp_adj hC2 hp hq.1 hadj)
      · obtain ⟨d, hd⟩ := hD.1
        refine not_conn_sub (P := D) (fun x hx => Or.inr (hD.2.1 hx)) hD.1
          ⟨b1, Or.inr hb1B, fun h => comp_disj hD hB1 hDne h hb1⟩ ?_
        intro p hp q hq hqP hadj
        rcases hq with rfl | hq
        · rw [SimpleGraph.compl_adj] at hadj; exact hadj.2 (hvD p hp).symm
        · exact hqP (comp_adj hD hp hq hadj)
    obtain ⟨x, hxA1, hxv⟩ := comp_two hA1 hsA v
    have hxA' : x ∈ A \ {v} := ⟨hA1.2.1 hxA1, hxv⟩
    have hA1' := rset_comp (G := G) hxA'
    have hA1'sub : RSet G (A \ {v}) x ⊆ A1 := by
      intro z hz
      obtain ⟨_, hzA', hr⟩ := hz
      exact comp_reach hA1 hxA1 hzA'.1 (c_reach_mono Set.diff_subset hxA' hzA' hr)
    have hb1B' : b1 ∈ insert v B := Or.inr hb1B
    have hB1' := rset_comp (G := Gᶜ) hb1B'
    have hsub : insert v B1 ⊆ RSet Gᶜ (insert v B) b1 := by
      have hB1sub : B1 ⊆ RSet Gᶜ (insert v B) b1 := by
        intro z hz
        exact ⟨hb1B', Or.inr (hB1.2.1 hz),
          conn_reach hB1.2.2.1 (fun x hx => Or.inr (hB1.2.1 hx)) hb1 hz⟩
      intro z hz
      rcases hz with rfl | hz
      · have : ∃ w ∈ B1, ¬ G.Adj z w := by
          by_contra h; apply hvB1; intro w hw; by_contra h'; exact h ⟨w, hw, h'⟩
        obtain ⟨w, hw, hnw⟩ := this
        refine rset_adj (hB1sub hw) (Set.mem_insert z B) ?_
        rw [SimpleGraph.compl_adj]
        exact ⟨fun e => hvB (e ▸ hB1.2.1 hw), fun h => hnw h.symm⟩
      · exact hB1sub hz
    have h1 : (insert v B1).ncard = B1.ncard + 1 :=
      Set.ncard_insert_of_notMem (fun h => hvB (hB1.2.1 h))
    have h2 : (insert v B).ncard = B.ncard + 1 := Set.ncard_insert_of_notMem hvB
    have h3 := Set.ncard_le_ncard hsub
    have h4 := hcard (RSet Gᶜ (insert v B) b1)
    exact IH _ (by omega) (A \ {v}) (insert v B) _ _ b1 hAB' hA1' hB1' (self_mem_rset hb1B')
      (fun a ha => hb1A a (hA1'sub ha)) rfl
  have c1b : ∀ D, IsComponentOf Gᶜ B D → D ≠ B1 → ∀ v ∈ D, ∃ a ∈ A1, G.Adj v a := by
    intro D hD hDne v hvD
    by_contra hno
    apply hfin
    have hvB : v ∈ B := hD.2.1 hvD
    have hvA : v ∉ A := fun h => notAB v h hvB
    have hvB1 : v ∉ B1 := fun h => comp_disj hD hB1 hDne hvD h
    have hvA1 : v ∉ A1 := fun h => hvA (hA1.2.1 h)
    have hAB' : IsSkewPartition G (insert v A) (B \ {v}) := by
      refine ⟨Set.disjoint_left.mpr (fun x hx hx' => ?_), ?_, ?_, ?_⟩
      · rcases hx with rfl | h
        · exact hx'.2 rfl
        · exact notAB x h hx'.1
      · ext x; simp only [Set.mem_union, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_univ, iff_true]
        by_cases hxv : x = v
        · exact Or.inl (Or.inl hxv)
        · rcases memAB x with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨h, hxv⟩
      · refine not_conn_sub (P := A1) (fun x hx => Or.inr (hA1.2.1 hx)) hA1.1
          ⟨v, Or.inl rfl, hvA1⟩ ?_
        intro p hp q hq hqP hadj
        rcases hq with rfl | hq
        · exact hno ⟨p, hp, hadj.symm⟩
        · exact hqP (comp_adj hA1 hp hq hadj)
      · obtain ⟨y, hy, hyv⟩ := comp_two hD hsB v
        refine not_conn_sub (P := B1) (fun x hx => ⟨hB1.2.1 hx, fun e => hvB1 (by
            rw [Set.mem_singleton_iff] at e; rw [← e]; exact hx)⟩) hB1.1
          ⟨y, ⟨hD.2.1 hy, hyv⟩, fun h => comp_disj hD hB1 hDne hy h⟩ ?_
        intro p hp q hq hqP hadj
        exact hqP (comp_adj hB1 hp hq.1 hadj)
    have hA1' : IsComponentOf G (insert v A) A1 := by
      refine ⟨hA1.1, fun x hx => Or.inr (hA1.2.1 hx), hA1.2.2.1, ?_⟩
      intro D' hA1D hD'A hD'
      obtain ⟨a, ha⟩ := hA1.1
      intro z hz
      exact c_reach_inv (P := A1) (fun b hb c hc hbc => by
          rcases hD'A hc with rfl | hcA
          · exact absurd ⟨b, hb, hbc.symm⟩ hno
          · exact comp_adj hA1 hb hcA hbc) (hA1D ha) hz ha (hD' a (hA1D ha) z hz)
    have hB1' : IsComponentOf Gᶜ (B \ {v}) B1 := by
      refine ⟨hB1.1, fun x hx => ⟨hB1.2.1 hx, fun e => hvB1 (by
          rw [Set.mem_singleton_iff] at e; rw [← e]; exact hx)⟩, hB1.2.2.1, ?_⟩
      intro D' h1 h2 h3
      exact hB1.2.2.2 D' h1 (fun x hx => (h2 hx).1) h3
    have h1 : (B \ {v}).ncard = B.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hvB
    have h2 : 0 < B.ncard := by
      have := Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hvB)
      rw [Set.ncard_singleton] at this; omega
    have h5 : B1.ncard ≤ B.ncard := Set.ncard_le_ncard hB1.2.1
    have h6 : (insert v A).ncard ≤ Fintype.card V := hcard _
    exact IH _ (by omega) (insert v A) (B \ {v}) A1 B1 b1 hAB' hA1' hB1' hb1 hb1A rfl
  have hpairD : ∀ C D, IsComponentOf G A C → IsComponentOf Gᶜ B D → D ≠ B1 →
      IsBalanced G C D := by
    intro C D hC hD hDne
    have hb1D : b1 ∉ D := fun h => comp_disj hD hB1 hDne h hb1
    have hA1D : Disjoint A1 D :=
      Set.disjoint_left.mpr (fun x hx hx' => notAB x (hA1.2.1 hx) (hD.2.1 hx'))
    have hbal1 : IsBalanced G A1 D :=
      lemma_2_6 G hG A1 D hA1D b1 (fun h => notAB b1 (hA1.2.1 h) hb1B) hb1D
        (fun x hx => anti_complete hB1 hD (Ne.symm hDne) hb1 hx) (fun x hx => hb1A x hx)
    by_cases hCA1 : C = A1
    · subst hCA1; exact hbal1
    · exact lemma_2_7_1 G hG A1 D C hA1D
        (Set.disjoint_left.mpr (fun x hx hx' => comp_disj hA1 hC (Ne.symm hCA1) hx hx'))
        (Set.disjoint_left.mpr (fun x hx hx' => notAB x (hC.2.1 hx') (hD.2.1 hx)))
        hbal1 hA1.2.2.1 (c1b D hD hDne)
        (fun a ha x hx => comp_nadj hA1 hC (Ne.symm hCA1) ha hx)
  obtain ⟨D2, hD2, hD2ne⟩ := exists_other_comp hBc hB1
  have hpair : ∀ C D, IsComponentOf G A C → IsComponentOf Gᶜ B D → IsBalanced G C D := by
    intro C D hC hD
    by_cases hDB1 : D = B1
    · subst hDB1
      apply bal_drop_complete
      have hb2 : IsBalanced G {a | a ∈ C ∧ ¬ IsCompleteTo G a D} D2 :=
        bal_mono (hpairD C D2 hC hD2 hD2ne) (fun x hx => hx.1) le_rfl
      exact lemma_2_7_2 G hG _ D2 D
        (Set.disjoint_left.mpr (fun x hx hx' => notAB x (hC.2.1 hx.1) (hD2.2.1 hx')))
        (Set.disjoint_left.mpr (fun x hx hx' => notAB x (hC.2.1 hx.1) (hD.2.1 hx')))
        (Set.disjoint_left.mpr (fun x hx hx' => comp_disj hD2 hD hD2ne hx hx'))
        hb2 hD2.2.2.1
        (fun a ha hc => ha.2 (c1a D2 hD2 hD2ne a (hC.2.1 ha.1) hc))
        (fun b hb x hx => anti_complete hD2 hD hD2ne hb hx)
    · exact hpairD C D hC hD hDB1
  exact hfin ⟨A, B, ⟨hdisj, hcov, hAc, hBc⟩, bal_global hpair⟩
theorem lemma_4_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (A B : Set V) (hAB : IsSkewPartition G A B) (hl : IsLoose G A B) :
    AdmitsBalancedSkewPartition G := by
  have main : ∀ (G : SimpleGraph V), IsBerge G → ∀ A B : Set V, IsSkewPartition G A B →
      (∃ b ∈ B, ∃ C, IsComponentOf G A C ∧ ∀ c ∈ C, ¬ G.Adj b c) →
      AdmitsBalancedSkewPartition G := by
    intro G hG A B hAB h
    obtain ⟨b, hb, C, hC, hbC⟩ := h
    exact l42_core hG _ A B C (RSet Gᶜ B b) b hAB hC (rset_comp hb) (self_mem_rset hb) hbC rfl
  rcases hl with h | ⟨a, ha, D, hD, haD⟩
  · exact main G hG A B hAB h
  · rw [← bsp_compl]
    have hAB' : IsSkewPartition Gᶜ B A := ⟨hAB.1.symm, by rw [Set.union_comm]; exact hAB.2.1,
      hAB.2.2.2, by rw [compl_compl]; exact hAB.2.2.1⟩
    refine main Gᶜ ((isBerge_compl G).mpr hG) B A hAB' ⟨a, ha, D, hD, fun c hc h => ?_⟩
    rw [SimpleGraph.compl_adj] at h; exact h.2 (haD c hc)
end G11
section G12
variable {V : Type*}
theorem two_paths_even {H : SimpleGraph V} (hB : NoOdd H) {p q : ℕ → V} {k l : ℕ}
    (hp : IP H p k) (hq : IP H q l) (hk : 2 ≤ k) (hl : 2 ≤ l) (h0 : p 0 = q 0)
    (hkl : p k = q l)
    (hd : ∀ i j, 0 < i → i < k → 0 < j → j < l → p i ≠ q j)
    (ha : ∀ i j, 0 < i → i < k → 0 < j → j < l → ¬ H.Adj (p i) (q j)) : Even (k + l) := by
  have hr := (hq.sub 1 (l - 1) (by omega) (by omega)).rev
  have e : ∀ j, (fun t => (fun t => q (1 + t)) (l - 1 - 1 - t)) j = q (1 + (l - 2 - j)) := by
    intro j; show q (1 + (l - 1 - 1 - j)) = _; congr 2
  have hd' : ∀ i j, i ≤ k → j ≤ l - 1 - 1 →
      p i ≠ (fun t => (fun t => q (1 + t)) (l - 1 - 1 - t)) j := by
    intro i j hi hj
    rw [e]
    by_cases hi0 : i = 0
    · subst hi0; rw [h0]; intro h
      have := hq.inj 0 (1 + (l - 2 - j)) (by omega) (by omega) h; omega
    by_cases hik : i = k
    · subst hik; rw [hkl]; intro h
      have := hq.inj l (1 + (l - 2 - j)) le_rfl (by omega) h; omega
    exact hd i _ (by omega) (by omega) (by omega) (by omega)
  have hc' : ∀ i j, i ≤ k → j ≤ l - 1 - 1 →
      (H.Adj (p i) ((fun t => (fun t => q (1 + t)) (l - 1 - 1 - t)) j) ↔
        ((i = k ∧ j = 0) ∨ (i = 0 ∧ j = l - 1 - 1))) := by
    intro i j hi hj
    rw [e]
    by_cases hi0 : i = 0
    · subst hi0; rw [h0, hq.adj 0 _ (by omega) (by omega)]; omega
    by_cases hik : i = k
    · subst hik; rw [hkl, hq.adj l _ le_rfl (by omega)]; omega
    constructor
    · intro h; exact absurd h (ha i _ (by omega) (by omega) (by omega) (by omega))
    · intro h; omega
  have hh := (hole_of_append hp hr hd' hc' (by omega)).even hB
  have : k + (l - 1 - 1) + 2 = k + l := by omega
  rwa [this] at hh
theorem via_IP {H : SimpleGraph V} {P : List V} {u v : V} {S : Set V}
    (h : IsPathVia H P u v S) :
    ∃ p k, IP H p k ∧ p 0 = u ∧ p k = v ∧ k = P.length - 1 ∧
      ∀ t, 0 < t → t < k → p t ∈ S := by
  obtain ⟨hP, hu, hv, hint⟩ := h
  have hpos : 0 < P.length := List.length_pos_iff.mpr hP.1
  refine ⟨fun t => P.getD t u, P.length - 1, IP_of_isInducedPath hP u, getD_head hu,
    getD_last hv, rfl, fun t h0 h1 => hint ⟨t, h0, by omega, getElem?_getD_of_lt u (by omega)⟩⟩
theorem path_through [Fintype V] {G : SimpleGraph V} {S : Set V} (hS : IsConnectedSet G S)
    {u v a b : V} (ha : a ∈ S) (hb : b ∈ S) (hua : G.Adj u a) (hvb : G.Adj v b) :
    ∃ m r, IP G r m ∧ r 0 = u ∧ r m = v ∧ ∀ t, 0 < t → t < m → r t ∈ S := by
  classical
  let T : Set V := insert u (insert v S)
  have hST : yf S ⊆ yf T := fun x hx => by
    rw [mem_yf] at hx ⊢; exact Or.inr (Or.inr hx)
  have hab : (Hgraph G (yf S)).Reachable a b := by
    let f : G.induce S →g Hgraph G (yf S) :=
      { toFun := fun x => x.1
        map_rel' := by
          intro x y hxy
          exact ⟨hxy, by simpa using x.2, by simpa using y.2⟩ }
    exact (hS a ha b hb).map f
  have huT : u ∈ yf T := by rw [mem_yf]; exact Or.inl rfl
  have hvT : v ∈ yf T := by rw [mem_yf]; exact Or.inr (Or.inl rfl)
  have haT : a ∈ yf T := hST (by rw [mem_yf]; exact ha)
  have hbT : b ∈ yf T := hST (by rw [mem_yf]; exact hb)
  have hr : (Hgraph G (yf T)).Reachable u v :=
    (SimpleGraph.Adj.reachable (show (Hgraph G (yf T)).Adj u a from ⟨hua, huT, haT⟩)).trans
      ((reach_mono G hST hab).trans
        (SimpleGraph.Adj.reachable (show (Hgraph G (yf T)).Adj b v from ⟨hvb.symm, hbT, hvT⟩)))
  obtain ⟨m, r, hIP, h0, hm, hmem⟩ := exists_induced_path G (yf T) huT hvT hr
  refine ⟨m, r, hIP, h0, hm, fun t ht0 htm => ?_⟩
  have h := hmem t htm.le
  rw [mem_yf] at h
  rcases h with h | h | h
  · rw [← h0] at h; have := hIP.inj t 0 htm.le (by omega) h; omega
  · rw [← hm] at h; have := hIP.inj t m htm.le le_rfl h; omega
  · exact h
theorem l43_core [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : IsBerge G) {A B : Set V}
    (hAB : IsSkewPartition G A B) {u v : V} (hu : u ∈ B) (hv : v ∈ B) {P Q : List V}
    (hP : IsPathVia G P u v A) (hQ : IsPathVia G Q u v A) (hPo : Odd (P.length - 1))
    (hQe : Even (Q.length - 1)) :
    ∃ b ∈ B, ∃ C, IsComponentOf G A C ∧ ∀ c ∈ C, ¬ G.Adj b c := by
  obtain ⟨p, k, hp, hp0, hpk, hkdef, hpi⟩ := via_IP hP
  obtain ⟨q, l, hq, hq0, hql, hldef, hqi⟩ := via_IP hQ
  rw [← hkdef] at hPo
  rw [← hldef] at hQe
  have notAB : ∀ x, x ∈ A → x ∉ B := fun x h1 h2 => Set.disjoint_left.1 hAB.1 h1 h2
  have huv : u ≠ v := by
    intro e
    rcases hPo with ⟨r, hr⟩
    have := hp.inj 0 k (by omega) le_rfl (by rw [hp0, hpk, e]); omega
  have hl2 : 2 ≤ l := by
    rcases hQe with ⟨r, hr⟩
    by_contra h
    have : l = 0 := by omega
    subst this; exact huv (hq0.symm.trans hql)
  have hna : ¬ G.Adj u v := by
    rw [← hq0, ← hql, hq.adj 0 l (by omega) le_rfl]; omega
  have hk3 : 3 ≤ k := by
    rcases hPo with ⟨r, hr⟩
    by_contra h
    have : k = 1 := by omega
    subst this
    exact hna (by rw [← hp0, ← hpk]; exact (hp.adj 0 1 (by omega) le_rfl).mpr (Or.inl rfl))
  have hp1 : p 1 ∈ A := hpi 1 (by omega) (by omega)
  have hq1 : q 1 ∈ A := hqi 1 (by omega) (by omega)
  have hpC := ip_interior_rset hp hpi
  have hqC := ip_interior_rset hq hqi
  have hCp := rset_comp (G := G) hp1
  have hCq := rset_comp (G := G) hq1
  have parity : ∀ a b : ℕ, Even (a + b) → Odd a → Even b → False := by
    intro a b h1 h2 h3
    rcases h1 with ⟨x, hx⟩; rcases h2 with ⟨y, hy⟩; rcases h3 with ⟨z, hz⟩; omega
  have hsame : RSet G A (p 1) = RSet G A (q 1) := by
    by_contra hne
    exact parity k l (two_paths_even hG.1 hp hq (by omega) hl2 (hp0.trans hq0.symm)
      (hpk.trans hql.symm)
      (fun i j h1 h2 h3 h4 e => comp_disj hCp hCq hne (hpC i h1 h2) (e ▸ hqC j h3 h4))
      (fun i j h1 h2 h3 h4 => comp_nadj hCp hCq hne (hpC i h1 h2) (hqC j h3 h4))) hPo hQe
  obtain ⟨A2, hA2, hA2ne⟩ := exists_other_comp hAB.2.2.1 hCq
  by_contra hcon
  have hnb : ∀ w ∈ B, ∃ a ∈ A2, G.Adj w a := by
    intro w hw
    by_contra h
    exact hcon ⟨w, hw, A2, hA2, fun c hc hadj => h ⟨c, hc, hadj⟩⟩
  obtain ⟨a, ha, hua⟩ := hnb u hu
  obtain ⟨b, hb, hvb⟩ := hnb v hv
  obtain ⟨m, r, hr, hr0, hrm, hri⟩ := path_through hA2.2.2.1 ha hb hua hvb
  have hm2 : 2 ≤ m := by
    by_contra h
    rcases Nat.lt_or_ge m 1 with h1 | h1
    · have : m = 0 := by omega
      subst this; exact huv (hr0.symm.trans hrm)
    · have : m = 1 := by omega
      subst this
      exact hna (by rw [← hr0, ← hrm]; exact (hr.adj 0 1 (by omega) le_rfl).mpr (Or.inl rfl))
  have hpA1 : ∀ t, 0 < t → t < k → p t ∈ RSet G A (q 1) := fun t h1 h2 => hsame ▸ hpC t h1 h2
  have e1 := two_paths_even hG.1 hp hr (by omega) hm2 (hp0.trans hr0.symm) (hpk.trans hrm.symm)
    (fun i j h1 h2 h3 h4 e => comp_disj hCq hA2 (Ne.symm hA2ne) (hpA1 i h1 h2) (e ▸ hri j h3 h4))
    (fun i j h1 h2 h3 h4 => comp_nadj hCq hA2 (Ne.symm hA2ne) (hpA1 i h1 h2) (hri j h3 h4))
  have e2 := two_paths_even hG.1 hq hr hl2 hm2 (hq0.trans hr0.symm) (hql.trans hrm.symm)
    (fun i j h1 h2 h3 h4 e => comp_disj hCq hA2 (Ne.symm hA2ne) (hqC i h1 h2) (e ▸ hri j h3 h4))
    (fun i j h1 h2 h3 h4 => comp_nadj hCq hA2 (Ne.symm hA2ne) (hqC i h1 h2) (hri j h3 h4))
  rcases e1 with ⟨x, hx⟩; rcases e2 with ⟨y, hy⟩; rcases hPo with ⟨z, hz⟩; rcases hQe with ⟨w, hw⟩
  omega
theorem lemma_4_3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (A B : Set V) (hAB : IsSkewPartition G A B)
    (h : (∃ u ∈ B, ∃ v ∈ B, ∃ P Q, IsPathVia G P u v A ∧ IsPathVia G Q u v A ∧
          Odd (P.length - 1) ∧ Even (Q.length - 1)) ∨
        (∃ u ∈ A, ∃ v ∈ A, ∃ P Q, IsPathVia Gᶜ P u v B ∧ IsPathVia Gᶜ Q u v B ∧
          Odd (P.length - 1) ∧ Even (Q.length - 1))) :
    IsLoose G A B ∧ AdmitsBalancedSkewPartition G := by
  have hl : IsLoose G A B := by
    rcases h with ⟨u, hu, v, hv, P, Q, hP, hQ, hPo, hQe⟩ | ⟨u, hu, v, hv, P, Q, hP, hQ, hPo, hQe⟩
    · exact Or.inl (l43_core hG hAB hu hv hP hQ hPo hQe)
    · have hAB' : IsSkewPartition Gᶜ B A := ⟨hAB.1.symm, by rw [Set.union_comm]; exact hAB.2.1,
        hAB.2.2.2, by rw [compl_compl]; exact hAB.2.2.1⟩
      obtain ⟨b, hb, C, hC, hbC⟩ :=
        l43_core ((isBerge_compl G).mpr hG) hAB' hu hv hP hQ hPo hQe
      refine Or.inr ⟨b, hb, C, hC, fun c hc => ?_⟩
      by_contra h
      refine hbC c hc ?_
      rw [SimpleGraph.compl_adj]
      exact ⟨fun e => Set.disjoint_left.1 hAB.1 hb (e ▸ hC.2.1 hc), h⟩
  exact ⟨hl, lemma_4_2 G hG A B hAB hl⟩
end G12
section G13
variable {V : Type*}
theorem pathPair_of_IP {G : SimpleGraph V} {C D : Set V} {r : ℕ → V} {m : ℕ} (hr : IP G r m)
    (ho : Odd m) (h0 : r 0 ∈ D) (hm : r m ∈ D) (hna : ¬ G.Adj (r 0) (r m))
    (hint : ∀ t, 0 < t → t < m → r t ∈ C) : IsPathPair G C D := by
  obtain ⟨hlen, hh, hlast, -⟩ := list_IP_facts (H := G) (q := r) (ℓ := m)
  refine ⟨(List.range (m + 1)).map r, r 0, r m, ⟨isInducedPath_of_IP hr, hh, hlast, ?_⟩,
    h0, hm, hna, by rw [hlen]; simpa using ho⟩
  rintro w ⟨i, hi0, hi1, hw⟩
  obtain ⟨hi, rfl⟩ := rangeMap_get_none hw
  rw [hlen] at hi1
  exact hint i hi0 (by omega)
def perm3 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 0
  | _ => 2
theorem perm3_le (t : ℕ) : perm3 t ≤ 3 := by
  unfold perm3; split <;> omega
theorem ip_perm3 {H : SimpleGraph V} {r : ℕ → V} (hr : IP H r 3) :
    IP Hᶜ (fun t => r (perm3 t)) 3 := by
  refine ⟨fun i j hi hj h => ?_, fun i j hi hj => ?_⟩
  · have := hr.inj _ _ (perm3_le i) (perm3_le j) h
    interval_cases i <;> interval_cases j <;> simp_all [perm3]
  · show Hᶜ.Adj (r (perm3 i)) (r (perm3 j)) ↔ _
    rw [SimpleGraph.compl_adj, hr.adj _ _ (perm3_le i) (perm3_le j)]
    have hinj : r (perm3 i) ≠ r (perm3 j) ↔ perm3 i ≠ perm3 j :=
      ⟨fun h e => h (by rw [e]), fun h e => h (hr.inj _ _ (perm3_le i) (perm3_le j) e)⟩
    rw [hinj]
    interval_cases i <;> interval_cases j <;> simp [perm3]
theorem l44_step1 [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : IsBerge G) {A B : Set V}
    (hdisj : Disjoint A B)
    (NL1 : ∀ b ∈ B, ∀ C, IsComponentOf G A C → ∃ c ∈ C, G.Adj b c)
    (NL2 : ∀ a ∈ A, ∀ D, IsComponentOf Gᶜ B D → ¬ IsCompleteTo G a D)
    {C1 D1 : Set V} (hC1 : IsComponentOf G A C1) (hD1 : IsComponentOf Gᶜ B D1)
    {q : ℕ → V} {ℓ : ℕ} (hq : IP G q ℓ) (hodd : Odd ℓ) (h5 : 5 ≤ ℓ) (h0 : q 0 ∈ D1)
    (hl : q ℓ ∈ D1) (hint : ∀ t, 0 < t → t < ℓ → q t ∈ C1) :
    ∀ C D, IsComponentOf G A C → IsComponentOf Gᶜ B D → IsPathPair G C D := by
  have notAB : ∀ x, x ∈ A → x ∉ B := fun x h1 h2 => Set.disjoint_left.1 hdisj h1 h2
  have hA : ∀ D, IsComponentOf Gᶜ B D → ∃ r : ℕ → V, IP G r ℓ ∧ r 0 ∈ D ∧ r ℓ ∈ D ∧
      ∀ t, 0 < t → t < ℓ → r t = q t := by
    intro D hD
    by_cases hDD : D = D1
    · subst hDD; exact ⟨q, hq, h0, hl, fun _ _ _ => rfl⟩
    have hAC := ac_of_conn (G := G) hD.1 hD.2.2.1
    have hnD : ∀ x ∈ D1, x ∉ D := fun x hx h => comp_disj hD hD1 hDD h hx
    have hpX : ∀ i, i ≤ ℓ → q i ∉ yf D := by
      intro i hi h
      rw [mem_yf] at h
      rcases Nat.eq_zero_or_pos i with h1 | h1
      · subst h1; exact hnD _ h0 h
      rcases Nat.lt_or_ge i ℓ with h2 | h2
      · exact notAB _ (hC1.2.1 (hint i h1 h2)) (hD.2.1 h)
      · have : i = ℓ := by omega
        subst this; exact hnD _ hl h
    have hcD : ∀ x ∈ D1, IsCompleteTo G x D := fun x hx y hy =>
      anti_complete hD1 hD (Ne.symm hDD) hx hy
    have h0X : XC G (yf D) (q 0) := xc_of (hnD _ h0) (hcD _ h0)
    have hlX : XC G (yf D) (q ℓ) := xc_of (hnD _ hl) (hcD _ hl)
    have hintX : ∀ t, 0 < t → t < ℓ → ¬ XC G (yf D) (q t) := by
      intro t h1 h2 hx
      exact NL2 _ (hC1.2.1 (hint t h1 h2)) D hD (xc_iff.mp hx).2
    rcases wonderful hG hAC ℓ q hq hodd hpX h0X hlX with ⟨i, hi, hx1, hx2⟩ | ⟨-, a, b, hleap⟩ |
      ⟨h3, -⟩
    · rcases Nat.eq_zero_or_pos i with h1 | h1
      · subst h1; exact absurd hx2 (hintX 1 (by omega) (by omega))
      · exact absurd hx1 (hintX i h1 hi)
    · refine ⟨leapPath q ℓ a b, leapPath_IP hq h5 hpX hleap, ?_, ?_,
        fun t h1 h2 => leapPath_mid q h1 h2 a b⟩
      · rw [leapPath_zero]; exact mem_yf.mp hleap.1
      · rw [leapPath_last q (by omega)]; exact mem_yf.mp hleap.2.1
    · omega
  intro C D hC hD
  obtain ⟨r, hr, hr0, hrl, hrm⟩ := hA D hD
  have hrint : ∀ t, 0 < t → t < ℓ → r t ∈ C1 := fun t h1 h2 => (hrm t h1 h2) ▸ hint t h1 h2
  have hna : ¬ G.Adj (r 0) (r ℓ) := by rw [hr.adj 0 ℓ (by omega) le_rfl]; omega
  by_cases hCC : C = C1
  · subst hCC; exact pathPair_of_IP hr hodd hr0 hrl hna hrint
  obtain ⟨c, hc, hac⟩ := NL1 _ (hD.2.1 hr0) C hC
  obtain ⟨c', hc', hbc⟩ := NL1 _ (hD.2.1 hrl) C hC
  obtain ⟨m, s, hs, hs0, hsm, hsi⟩ := path_through hC.2.2.1 hc hc' hac hbc
  have hne : r 0 ≠ r ℓ := fun e => by have := hr.inj 0 ℓ (by omega) le_rfl e; omega
  have hm2 : 2 ≤ m := by
    by_contra h
    rcases Nat.lt_or_ge m 1 with h1 | h1
    · have : m = 0 := by omega
      subst this; exact hne (hs0.symm.trans hsm)
    · have : m = 1 := by omega
      subst this
      exact hna (by rw [← hs0, ← hsm]; exact (hs.adj 0 1 (by omega) le_rfl).mpr (Or.inl rfl))
  have he := two_paths_even hG.1 hr hs (by omega) hm2 hs0.symm hsm.symm
    (fun i j h1 h2 h3 h4 e => comp_disj hC1 hC (Ne.symm hCC) (hrint i h1 h2) (e ▸ hsi j h3 h4))
    (fun i j h1 h2 h3 h4 => comp_nadj hC1 hC (Ne.symm hCC) (hrint i h1 h2) (hsi j h3 h4))
  have hmo : Odd m := by
    rcases he with ⟨x, hx⟩; rcases hodd with ⟨y, hy⟩; exact ⟨x - y - 1, by omega⟩
  refine pathPair_of_IP hs hmo (by rw [hs0]; exact hr0) (by rw [hsm]; exact hrl) (by rw [hs0, hsm]; exact hna) hsi
theorem lemma_4_4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (A B : Set V) (hAB : IsSkewPartition G A B) :
    (IsLoose G A B ∨ IsBalanced G A B) ∨
      (∀ C D, IsComponentOf G A C → IsComponentOf Gᶜ B D → IsPathPair G C D) ∨
      (∀ C D, IsComponentOf G A C → IsComponentOf Gᶜ B D → IsAntipathPair G C D) := by
  by_cases hlo : IsLoose G A B
  · exact Or.inl (Or.inl hlo)
  by_cases hba : IsBalanced G A B
  · exact Or.inl (Or.inr hba)
  right
  obtain ⟨hdisj, hcov, hAc, hBc⟩ := hAB
  have notAB : ∀ x, x ∈ A → x ∉ B := fun x h1 h2 => Set.disjoint_left.1 hdisj h1 h2
  have NL1 : ∀ b ∈ B, ∀ C, IsComponentOf G A C → ∃ c ∈ C, G.Adj b c := by
    intro b hb C hC
    by_contra h
    exact hlo (Or.inl ⟨b, hb, C, hC, fun c hc hadj => h ⟨c, hc, hadj⟩⟩)
  have NL2 : ∀ a ∈ A, ∀ D, IsComponentOf Gᶜ B D → ¬ IsCompleteTo G a D :=
    fun a ha D hD hc => hlo (Or.inr ⟨a, ha, D, hD, hc⟩)
  have hGc : IsBerge Gᶜ := (isBerge_compl G).mpr hG
  have NL1c : ∀ a ∈ A, ∀ D, IsComponentOf Gᶜ B D → ∃ d ∈ D, Gᶜ.Adj a d := by
    intro a ha D hD
    by_contra h
    apply NL2 a ha D hD
    intro d hd
    by_contra hn
    exact h ⟨d, hd, by
      rw [SimpleGraph.compl_adj]; exact ⟨fun e => notAB a ha (e ▸ hD.2.1 hd), hn⟩⟩
  have NL2c : ∀ b ∈ B, ∀ C, IsComponentOf Gᶜᶜ A C → ¬ IsCompleteTo Gᶜ b C := by
    intro b hb C hC hc
    rw [compl_compl] at hC
    obtain ⟨c, hcC, hbc⟩ := NL1 b hb C hC
    have := hc c hcC
    rw [SimpleGraph.compl_adj] at this; exact this.2 hbc
  by_cases hL : ∃ C1 D1, IsComponentOf G A C1 ∧ IsComponentOf Gᶜ B D1 ∧ ∃ (q : ℕ → V) (ℓ : ℕ),
      IP G q ℓ ∧ Odd ℓ ∧ 5 ≤ ℓ ∧ q 0 ∈ D1 ∧ q ℓ ∈ D1 ∧ ∀ t, 0 < t → t < ℓ → q t ∈ C1
  · obtain ⟨C1, D1, hC1, hD1, q, ℓ, hq, ho, h5, h0, hl, hi⟩ := hL
    exact Or.inl (l44_step1 hG hdisj NL1 NL2 hC1 hD1 hq ho h5 h0 hl hi)
  by_cases hL' : ∃ C1 D1, IsComponentOf G A C1 ∧ IsComponentOf Gᶜ B D1 ∧ ∃ (q : ℕ → V) (ℓ : ℕ),
      IP Gᶜ q ℓ ∧ Odd ℓ ∧ 5 ≤ ℓ ∧ q 0 ∈ C1 ∧ q ℓ ∈ C1 ∧ ∀ t, 0 < t → t < ℓ → q t ∈ D1
  · obtain ⟨C1, D1, hC1, hD1, q, ℓ, hq, ho, h5, h0, hl, hi⟩ := hL'
    have hC1' : IsComponentOf Gᶜᶜ A C1 := by rwa [compl_compl]
    have hpp := l44_step1 hGc hdisj.symm NL1c NL2c hD1 hC1' hq ho h5 h0 hl hi
    refine Or.inr (fun C D hC hD => ?_)
    obtain ⟨P, u, v, hP, hu, hv, hna, ho'⟩ := hpp D C hD (by rwa [compl_compl])
    have hne : u ≠ v := ends_ne hP.1 (by rcases ho' with ⟨r, hr⟩; omega) hP.2.1 hP.2.2.1
    refine ⟨P, u, v, hP, hu, hv, ?_, ho'⟩
    by_contra h
    exact hna (by rw [SimpleGraph.compl_adj]; exact ⟨hne, h⟩)
  have S1 : ∀ C D, IsComponentOf G A C → IsComponentOf Gᶜ B D → ∀ (q : ℕ → V) (ℓ : ℕ),
      IP G q ℓ → Odd ℓ → q 0 ∈ D → q ℓ ∈ D → (∀ t, 0 < t → t < ℓ → q t ∈ C) → ℓ ≤ 3 := by
    intro C D hC hD q ℓ hq ho h0 hl hi
    by_contra h
    exact hL ⟨C, D, hC, hD, q, ℓ, hq, ho, by rcases ho with ⟨r, hr⟩; omega, h0, hl, hi⟩
  have S2 : ∀ C D, IsComponentOf G A C → IsComponentOf Gᶜ B D → ∀ (q : ℕ → V) (ℓ : ℕ),
      IP Gᶜ q ℓ → Odd ℓ → q 0 ∈ C → q ℓ ∈ C → (∀ t, 0 < t → t < ℓ → q t ∈ D) → ℓ ≤ 3 := by
    intro C D hC hD q ℓ hq ho h0 hl hi
    by_contra h
    exact hL' ⟨C, D, hC, hD, q, ℓ, hq, ho, by rcases ho with ⟨r, hr⟩; omega, h0, hl, hi⟩
  have seed : ∃ C0 D0, IsComponentOf G A C0 ∧ IsComponentOf Gᶜ B D0 ∧ ∃ r : ℕ → V,
      IP G r 3 ∧ r 0 ∈ D0 ∧ r 3 ∈ D0 ∧ r 1 ∈ C0 ∧ r 2 ∈ C0 := by
    by_contra hseed
    apply hba
    refine bal_of_IP (fun q ℓ hq hodd h0 hl hna hint => ?_)
      (fun q ℓ hq hodd h0 hl ha hint => ?_)
    · have h3 := path_len hq hodd hna
      have hne : q 0 ≠ q ℓ := fun e => by have := hq.inj 0 ℓ (by omega) le_rfl e; omega
      have h1A : q 1 ∈ A := hint 1 (by omega) (by omega)
      have hlD : q ℓ ∈ RSet Gᶜ B (q 0) :=
        rset_adj (self_mem_rset h0) hl (by rw [SimpleGraph.compl_adj]; exact ⟨hne, hna⟩)
      have hle := S1 _ _ (rset_comp h1A) (rset_comp h0) q ℓ hq hodd (self_mem_rset h0) hlD
        (ip_interior_rset hq hint)
      have : ℓ = 3 := by omega
      subst this
      exact hseed ⟨_, _, rset_comp h1A, rset_comp h0, q, hq, self_mem_rset h0, hlD,
        ip_interior_rset hq hint 1 (by omega) (by omega),
        ip_interior_rset hq hint 2 (by omega) (by omega)⟩
    · have h3 := anti_len hq hodd ha
      have h1B : q 1 ∈ B := hint 1 (by omega) (by omega)
      have hlC : q ℓ ∈ RSet G A (q 0) := rset_adj (self_mem_rset h0) hl ha
      have hle := S2 _ _ (rset_comp h0) (rset_comp h1B) q ℓ hq hodd (self_mem_rset h0) hlC
        (ip_interior_rset hq hint)
      have : ℓ = 3 := by omega
      subst this
      have hr := ip_perm3 hq
      rw [compl_compl] at hr
      exact hseed ⟨_, _, rset_comp h0, rset_comp h1B, _, hr,
        ip_interior_rset hq hint 1 (by omega) (by omega),
        ip_interior_rset hq hint 2 (by omega) (by omega), hlC, self_mem_rset h0⟩
  obtain ⟨C0, D0, hC0, hD0, s, hs, hs0, hs3, hs1, hs2⟩ := seed
  have hsne : s 0 ≠ s 3 := fun e => by have := hs.inj 0 3 (by omega) le_rfl e; omega
  have hsna : ¬ G.Adj (s 0) (s 3) := by rw [hs.adj 0 3 (by omega) le_rfl]; omega
  have P1 : ∀ C, IsComponentOf G A C → ∃ r : ℕ → V, IP G r 3 ∧ r 0 ∈ D0 ∧ r 3 ∈ D0 ∧
      r 1 ∈ C ∧ r 2 ∈ C := by
    intro C hC
    by_cases hCC : C = C0
    · subst hCC; exact ⟨s, hs, hs0, hs3, hs1, hs2⟩
    obtain ⟨c, hc, hac⟩ := NL1 _ (hD0.2.1 hs0) C hC
    obtain ⟨c', hc', hbc⟩ := NL1 _ (hD0.2.1 hs3) C hC
    obtain ⟨m, t, ht, ht0, htm, hti⟩ := path_through hC.2.2.1 hc hc' hac hbc
    have hm2 : 2 ≤ m := by
      by_contra h
      rcases Nat.lt_or_ge m 1 with h1 | h1
      · have : m = 0 := by omega
        subst this; exact hsne (ht0.symm.trans htm)
      · have : m = 1 := by omega
        subst this
        exact hsna (by rw [← ht0, ← htm]; exact (ht.adj 0 1 (by omega) le_rfl).mpr (Or.inl rfl))
    have hsint : ∀ i, 0 < i → i < 3 → s i ∈ C0 := by
      intro i h1 h2
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
      · exact hs1
      · exact hs2
    have he := two_paths_even hG.1 hs ht (by omega) hm2 ht0.symm htm.symm
      (fun i j h1 h2 h3 h4 e => comp_disj hC0 hC (Ne.symm hCC) (hsint i h1 h2) (e ▸ hti j h3 h4))
      (fun i j h1 h2 h3 h4 => comp_nadj hC0 hC (Ne.symm hCC) (hsint i h1 h2) (hti j h3 h4))
    have hmo : Odd m := by rcases he with ⟨x, hx⟩; exact ⟨x - 2, by omega⟩
    have hle := S1 C D0 hC hD0 t m ht hmo (by rw [ht0]; exact hs0) (by rw [htm]; exact hs3) hti
    have : m = 3 := by rcases hmo with ⟨x, hx⟩; omega
    subst this
    exact ⟨t, ht, by rw [ht0]; exact hs0, by rw [htm]; exact hs3, hti 1 (by omega) (by omega), hti 2 (by omega) (by omega)⟩
  have P2 : ∀ C D, IsComponentOf G A C → IsComponentOf Gᶜ B D → ∃ a : ℕ → V, IP Gᶜ a 3 ∧
      a 0 ∈ C ∧ a 3 ∈ C ∧ a 1 ∈ D ∧ a 2 ∈ D := by
    intro C D hC hD
    obtain ⟨r, hr, hr0, hr3, hr1, hr2⟩ := P1 C hC
    have ha := ip_perm3 hr
    have e0 : (fun t => r (perm3 t)) 0 = r 1 := rfl
    have e1 : (fun t => r (perm3 t)) 1 = r 3 := rfl
    have e2 : (fun t => r (perm3 t)) 2 = r 0 := rfl
    have e3 : (fun t => r (perm3 t)) 3 = r 2 := rfl
    by_cases hDD : D = D0
    · subst hDD; exact ⟨_, ha, hr1, hr2, hr3, hr0⟩
    set a := fun t => r (perm3 t) with hadef
    have hane : a 0 ≠ a 3 := fun e => by have := ha.inj 0 3 (by omega) le_rfl e; omega
    have hana : ¬ Gᶜ.Adj (a 0) (a 3) := by rw [ha.adj 0 3 (by omega) le_rfl]; omega
    have haint : ∀ i, 0 < i → i < 3 → a i ∈ D0 := by
      intro i h1 h2
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
      · rw [e1]; exact hr3
      · rw [e2]; exact hr0
    obtain ⟨d, hd, had⟩ := NL1c _ (hC.2.1 hr1) D hD
    obtain ⟨d', hd', hbd⟩ := NL1c _ (hC.2.1 hr2) D hD
    obtain ⟨m, t, ht, ht0, htm, hti⟩ := path_through hD.2.2.1 hd hd' had hbd
    have hm2 : 2 ≤ m := by
      by_contra h
      rcases Nat.lt_or_ge m 1 with h1 | h1
      · have : m = 0 := by omega
        subst this; exact hane (ht0.symm.trans htm)
      · have : m = 1 := by omega
        subst this
        exact hana (by
          show Gᶜ.Adj (r 1) (r 2)
          rw [← ht0, ← htm]; exact (ht.adj 0 1 (by omega) le_rfl).mpr (Or.inl rfl))
    have he := two_paths_even hG.2 ha ht (by omega) hm2 ht0.symm htm.symm
      (fun i j h1 h2 h3 h4 e => comp_disj hD0 hD (Ne.symm hDD) (haint i h1 h2) (e ▸ hti j h3 h4))
      (fun i j h1 h2 h3 h4 => comp_nadj hD0 hD (Ne.symm hDD) (haint i h1 h2) (hti j h3 h4))
    have hmo : Odd m := by rcases he with ⟨x, hx⟩; exact ⟨x - 2, by omega⟩
    have hle := S2 C D hC hD t m ht hmo (by rw [ht0]; exact hr1) (by rw [htm]; exact hr2) hti
    have : m = 3 := by rcases hmo with ⟨x, hx⟩; omega
    subst this
    exact ⟨t, ht, by rw [ht0]; exact hr1, by rw [htm]; exact hr2, hti 1 (by omega) (by omega),
      hti 2 (by omega) (by omega)⟩
  refine Or.inl (fun C D hC hD => ?_)
  obtain ⟨a, ha, ha0, ha3, ha1, ha2⟩ := P2 C D hC hD
  have hr := ip_perm3 ha
  rw [compl_compl] at hr
  refine pathPair_of_IP hr ⟨1, rfl⟩ ha1 ha2 ?_ ?_
  · intro h
    have := (hr.adj 0 3 (by omega) le_rfl).mp h
    omega
  · intro t h1 h2
    rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
    · exact ha3
    · exact ha0
end G13
section G14
variable {V : Type*}
theorem rset_sub_part {H : SimpleGraph V} {P Q : Set V} {x : V} (hx : x ∈ P)
    (hno : ∀ p ∈ P, ∀ q ∈ Q, ¬ H.Adj p q) : RSet H (P ∪ Q) x ⊆ P := by
  intro z hz
  obtain ⟨hxS, hzS, hr⟩ := hz
  exact c_reach_inv (P := P) (fun b hb c hc hbc => by
      rcases hc with h | h
      · exact h
      · exact absurd hbc (hno b hb c h)) hxS hzS hx hr
theorem mem_interior {P : List V} {u v w : V} (hu : P.head? = some u) (hv : P.getLast? = some v)
    (hw : w ∈ P) (hwu : w ≠ u) (hwv : w ≠ v) : w ∈ Interior P := by
  obtain ⟨i, hi, hwi⟩ := List.mem_iff_getElem.mp hw
  refine ⟨i, ?_, ?_, by rw [List.getElem?_eq_getElem hi, hwi]⟩
  · rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi, hwi] at hu
      exact absurd (Option.some_inj.mp hu) hwu
    · exact h
  · by_contra h
    have : i = P.length - 1 := by omega
    subst this
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hi, hwi] at hv
    exact absurd (Option.some_inj.mp hv) hwv
theorem lemma_4_5 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (X Y L R : Set V)
    (hXn : X.Nonempty) (hYn : Y.Nonempty) (hLn : L.Nonempty) (hRn : R.Nonempty)
    (hcover : X ∪ Y ∪ L ∪ R = Set.univ) (hXY : Disjoint X Y) (hXL : Disjoint X L)
    (hXR : Disjoint X R) (hYL : Disjoint Y L) (hYR : Disjoint Y R) (hLR : Disjoint L R)
    (hLRe : ∀ l ∈ L, ∀ r ∈ R, ¬ G.Adj l r) (hXYc : ∀ x ∈ X, IsCompleteTo G x Y)
    (h : (∃ v ∈ X ∪ Y, IsAnticompleteTo G v L ∨ IsAnticompleteTo G v R) ∨
      (∃ v ∈ L ∪ R, IsCompleteTo G v X ∨ IsCompleteTo G v Y) ∨ IsBalanced G L Y) :
    AdmitsBalancedSkewPartition G := by
  have hRLe : ∀ r ∈ R, ∀ l ∈ L, ¬ G.Adj r l := fun r hr l hl h => hLRe l hl r hr h.symm
  have hXYn : ∀ x ∈ X, ∀ y ∈ Y, ¬ Gᶜ.Adj x y := by
    intro x hx y hy h; rw [SimpleGraph.compl_adj] at h; exact h.2 (hXYc x hx y hy)
  have hYXn : ∀ y ∈ Y, ∀ x ∈ X, ¬ Gᶜ.Adj y x := fun y hy x hx h => hXYn x hx y hy h.symm
  have hskew : IsSkewPartition G (L ∪ R) (X ∪ Y) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Set.disjoint_left.mpr (fun z hz hz' => ?_)
      rcases hz with h1 | h1 <;> rcases hz' with h2 | h2
      · exact Set.disjoint_left.1 hXL h2 h1
      · exact Set.disjoint_left.1 hYL h2 h1
      · exact Set.disjoint_left.1 hXR h2 h1
      · exact Set.disjoint_left.1 hYR h2 h1
    · ext z; constructor
      · intro _; trivial
      · intro _
        have : z ∈ X ∪ Y ∪ L ∪ R := hcover ▸ Set.mem_univ z
        rcases this with ((h | h) | h) | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
    · obtain ⟨r, hr⟩ := hRn
      refine not_conn_sub (P := L) (fun z hz => Or.inl hz) hLn
        ⟨r, Or.inr hr, fun h => Set.disjoint_left.1 hLR h hr⟩ ?_
      intro p hp q hq hqP hadj
      rcases hq with hq | hq
      · exact hqP hq
      · exact hLRe p hp q hq hadj
    · obtain ⟨y, hy⟩ := hYn
      refine not_conn_sub (P := X) (fun z hz => Or.inl hz) hXn
        ⟨y, Or.inr hy, fun h => Set.disjoint_left.1 hXY h hy⟩ ?_
      intro p hp q hq hqP hadj
      rcases hq with hq | hq
      · exact hqP hq
      · exact hXYn p hp q hq hadj
  have compL : ∀ l ∈ L, RSet G (L ∪ R) l ⊆ L := fun l hl => rset_sub_part hl hLRe
  have compR : ∀ r ∈ R, RSet G (L ∪ R) r ⊆ R := fun r hr => by
    rw [Set.union_comm]; exact rset_sub_part hr hRLe
  have compX : ∀ x ∈ X, RSet Gᶜ (X ∪ Y) x ⊆ X := fun x hx => rset_sub_part hx hXYn
  have compY : ∀ y ∈ Y, RSet Gᶜ (X ∪ Y) y ⊆ Y := fun y hy => by
    rw [Set.union_comm]; exact rset_sub_part hy hYXn
  have hLR' : L ∪ R = R ∪ L := Set.union_comm L R
  have hXY' : X ∪ Y = Y ∪ X := Set.union_comm X Y
  have loose : IsLoose G (L ∪ R) (X ∪ Y) → AdmitsBalancedSkewPartition G :=
    fun hl => lemma_4_2 G hG _ _ hskew hl
  rcases h with ⟨v, hv, hvL | hvR⟩ | ⟨v, hv, hvX | hvY⟩ | hbal
  · obtain ⟨l, hl⟩ := hLn
    exact loose (Or.inl ⟨v, hv, _, rset_comp (Or.inl hl), fun c hc => hvL c (compL l hl hc)⟩)
  · obtain ⟨r, hr⟩ := hRn
    have hC := rset_comp (G := G) (show r ∈ L ∪ R from Or.inr hr)
    exact loose (Or.inl ⟨v, hv, _, hC, fun c hc => hvR c (compR r hr hc)⟩)
  · obtain ⟨x, hx⟩ := hXn
    exact loose (Or.inr ⟨v, hv, _, rset_comp (Or.inl hx), fun c hc => hvX c (compX x hx hc)⟩)
  · obtain ⟨y, hy⟩ := hYn
    have hD := rset_comp (G := Gᶜ) (show y ∈ X ∪ Y from Or.inr hy)
    exact loose (Or.inr ⟨v, hv, _, hD, fun c hc => hvY c (compY y hy hc)⟩)
  · obtain ⟨l, hl⟩ := hLn
    obtain ⟨y, hy⟩ := hYn
    have hA1 := rset_comp (G := G) (show l ∈ L ∪ R from Or.inl hl)
    have hB1 := rset_comp (G := Gᶜ) (show y ∈ X ∪ Y from Or.inr hy)
    have hA1L := compL l hl
    have hB1Y : RSet Gᶜ (X ∪ Y) y ⊆ Y := compY y hy
    rcases lemma_4_4 G hG _ _ hskew with (hlo | hb) | hpp | hap
    · exact loose hlo
    · exact ⟨_, _, hskew, hb⟩
    · obtain ⟨P, u, v, ⟨hP, hu, hv, hint⟩, huB, hvB, hna, ho⟩ := hpp _ _ hA1 hB1
      exact (hbal.1 P u v hP ho hu hv (hB1Y huB) (hB1Y hvB) hna
        (fun w hw h1 h2 => hA1L (hint (mem_interior hu hv hw h1 h2)))).elim
    · obtain ⟨P, u, v, ⟨hP, hu, hv, hint⟩, huA, hvA, ha, ho⟩ := hap _ _ hA1 hB1
      exact (hbal.2 P u v hP ho hu hv (hA1L huA) (hA1L hvA) ha
        (fun w hw h1 h2 => hB1Y (hint (mem_interior hu hv hw h1 h2)))).elim
end G14
section G15
variable {V : Type*}
structure Cfg33 (G : SimpleGraph V) (c a : ℕ → V) (z : V) (m n : ℕ) : Prop where
  hc : RimHole G c m
  m6 : 6 ≤ m
  ha : IP Gᶜ a (n + 1)
  a0 : a 0 = c 0
  an : a (n + 1) = c 1
  nodd : Odd n
  n3 : 3 ≤ n
  za : ∀ j, j ≤ n + 1 → G.Adj z (a j)
  zc : ∀ i, 2 ≤ i → i < m → ¬ G.Adj z (c i)
def X33 (a : ℕ → V) (lo hi : ℕ) : Set V := {v | ∃ j, lo ≤ j ∧ j ≤ hi ∧ a j = v}
theorem ip_shift {H : SimpleGraph V} {p : ℕ → V} {k : ℕ} (h : IP H p k) (s l : ℕ)
    (hl : s + l ≤ k) : IP H (fun t => p (s + t)) l :=
  ⟨fun i j hi hj e => by have := h.inj (s + i) (s + j) (by omega) (by omega) e; omega,
   fun i j hi hj => by rw [h.adj (s + i) (s + j) (by omega) (by omega)]; omega⟩
theorem ip_restr {H : SimpleGraph V} {p : ℕ → V} {k : ℕ} (h : IP H p k) (l : ℕ)
    (hl : l ≤ k) : IP H p l :=
  ⟨fun i j hi hj e => h.inj i j (by omega) (by omega) e,
   fun i j hi hj => h.adj i j (by omega) (by omega)⟩
theorem X33_conn {H : SimpleGraph V} {a : ℕ → V} {k : ℕ} (ha : IP H a k) {lo hi : ℕ}
    (hk : hi ≤ k) : IsConnectedSet H (X33 a lo hi) := by
  have key : ∀ t, lo ≤ t → t ≤ hi → a t ∈ RSet H (X33 a lo hi) (a lo) := by
    intro t h1 h2
    induction t with
    | zero =>
      have : lo = 0 := by omega
      subst this; exact self_mem_rset ⟨0, le_rfl, h2, rfl⟩
    | succ s ih =>
      rcases Nat.lt_or_ge s lo with hs | hs
      · have : lo = s + 1 := by omega
        subst this; exact self_mem_rset ⟨s + 1, le_rfl, h2, rfl⟩
      · exact rset_adj (ih hs (by omega)) ⟨s + 1, h1, h2, rfl⟩
          ((ha.adj s (s + 1) (by omega) (by omega)).mpr (Or.inl rfl))
  intro u hu v hv
  obtain ⟨i, hi1, hi2, rfl⟩ := hu
  obtain ⟨j, hj1, hj2, rfl⟩ := hv
  obtain ⟨_, _, r1⟩ := key i hi1 hi2
  obtain ⟨_, _, r2⟩ := key j hj1 hj2
  exact r1.symm.trans r2
theorem cor21_seg [Fintype V] {G : SimpleGraph V} (hG : IsBerge G) {S : Set V}
    (hSn : S.Nonempty) (hSc : IsConnectedSet Gᶜ S) {p : ℕ → V} {k : ℕ} (hp : IP G p k)
    (hk : Odd k) (hk3 : 3 ≤ k) (hpS : ∀ i, i ≤ k → p i ∉ S) (h0 : IsCompleteTo G (p 0) S)
    (hk' : IsCompleteTo G (p k) S) (hint : ∀ t, 0 < t → t < k → ¬ IsCompleteTo G (p t) S)
    {v : V} (hvS : v ∉ S) (hv : IsCompleteTo G v S) :
    ∃ t, 0 < t ∧ t < k ∧ G.Adj v (p t) := by
  have hAC := ac_of_conn hSn hSc
  refine corollary_2_1 hG hAC hp hk (fun i hi h => hpS i hi (mem_yf.mp h))
    (xc_of (hpS 0 (by omega)) h0) (xc_of (hpS k le_rfl) hk') ?_ (xc_of hvS hv)
  rintro ⟨i, hi, h1, h2⟩
  rcases Nat.eq_zero_or_pos i with hi0 | hi0
  · subst hi0; exact hint 1 (by omega) (by omega) (xc_iff.mp h2).2
  · exact hint i hi0 hi (xc_iff.mp h1).2
variable {G : SimpleGraph V} {c a : ℕ → V} {z : V} {m n : ℕ}
theorem Cfg33.gadj (h : Cfg33 G c a z m n) {i j : ℕ} (hi : i ≤ n + 1) (hj : j ≤ n + 1) :
    G.Adj (a i) (a j) ↔ (i ≠ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i) := by
  have h1 := h.ha.adj i j hi hj
  rw [SimpleGraph.compl_adj] at h1
  constructor
  · intro hadj
    refine ⟨fun e => by subst e; exact G.irrefl hadj, ?_⟩
    by_contra hc
    have : i + 1 = j ∨ j + 1 = i := by omega
    exact (h1.mpr this).2 hadj
  · rintro ⟨hne, h2, h3⟩
    by_contra hn
    have := h1.mp ⟨fun e => hne (h.ha.inj i j hi hj e), hn⟩
    omega
theorem Cfg33.zne (h : Cfg33 G c a z m n) {i : ℕ} (hi : i < m) : z ≠ c i := by
  intro e
  have hm6 := h.m6
  have h0 : G.Adj z (c 0) := by rw [← h.a0]; exact h.za 0 (by omega)
  have h1 : G.Adj z (c 1) := by rw [← h.an]; exact h.za (n + 1) le_rfl
  rw [e, h.hc.adj_lt hi (by omega)] at h0
  rw [e, h.hc.adj_lt hi (by omega)] at h1
  omega
theorem Cfg33.ane (h : Cfg33 G c a z m n) {i j : ℕ} (hi : i < m) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    a j ≠ c i := by
  intro e
  rcases Nat.lt_or_ge i 2 with hi2 | hi2
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have := h.ha.inj j 0 (by omega) (by omega) (e.trans h.a0.symm); omega
    · have := h.ha.inj j (n + 1) (by omega) le_rfl (e.trans h.an.symm); omega
  · exact h.zc i hi2 hi (by rw [← e]; exact h.za j (by omega))
theorem Cfg33.cnX (h : Cfg33 G c a z m n) (t : ℕ) {lo hi : ℕ} (hlo : 1 ≤ lo) (hhi : hi ≤ n) :
    c t ∉ X33 a lo hi := by
  rintro ⟨j, hj1, hj2, e⟩
  rw [← h.hc.mod t] at e
  exact h.ane (Nat.mod_lt _ (by have := h.m6; omega)) (by omega) (by omega) e
theorem Cfg33.znX (h : Cfg33 G c a z m n) {lo hi : ℕ} (hhi : hi ≤ n + 1) : z ∉ X33 a lo hi := by
  rintro ⟨j, hj1, hj2, e⟩
  have := h.za j (by omega)
  rw [e] at this; exact G.irrefl this
theorem Cfg33.zX (h : Cfg33 G c a z m n) {lo hi : ℕ} (hhi : hi ≤ n + 1) :
    IsCompleteTo G z (X33 a lo hi) := by
  rintro _ ⟨j, hj1, hj2, rfl⟩; exact h.za j (by omega)
theorem Cfg33.c1X1 (h : Cfg33 G c a z m n) : IsCompleteTo G (c 1) (X33 a 1 (n - 1)) := by
  rintro _ ⟨j, hj1, hj2, rfl⟩
  rw [← h.an, h.gadj le_rfl (by omega)]; have := h.n3; omega
theorem Cfg33.c0X2 (h : Cfg33 G c a z m n) : IsCompleteTo G (c 0) (X33 a 2 n) := by
  rintro _ ⟨j, hj1, hj2, rfl⟩
  rw [← h.a0, h.gadj (by omega) (by omega)]; omega
theorem Cfg33.cm (h : Cfg33 G c a z m n) : c m = c 0 := by
  have := h.hc.per 0; rwa [Nat.zero_add] at this
theorem Cfg33.X1ne (h : Cfg33 G c a z m n) : (X33 a 1 (n - 1)).Nonempty :=
  ⟨a 1, 1, le_rfl, by have := h.n3; omega, rfl⟩
theorem Cfg33.X2ne (h : Cfg33 G c a z m n) : (X33 a 2 n).Nonempty :=
  ⟨a 2, 2, le_rfl, by have := h.n3; omega, rfl⟩
theorem Cfg33.Xne (h : Cfg33 G c a z m n) : (X33 a 1 n).Nonempty :=
  ⟨a 1, 1, le_rfl, by have := h.n3; omega, rfl⟩
theorem Cfg33.full (h : Cfg33 G c a z m n) {v : V} (h1 : IsCompleteTo G v (X33 a 1 (n - 1)))
    (h2 : IsCompleteTo G v (X33 a 2 n)) : IsCompleteTo G v (X33 a 1 n) := by
  rintro _ ⟨j, hj1, hj2, rfl⟩
  have := h.n3
  rcases Nat.lt_or_ge j n with hj | hj
  · exact h1 _ ⟨j, hj1, by omega, rfl⟩
  · exact h2 _ ⟨j, by omega, hj2, rfl⟩
theorem Cfg33.miss1 (h : Cfg33 G c a z m n) {v : V} (h1 : ¬ IsCompleteTo G v (X33 a 1 (n - 1)))
    (h2 : IsCompleteTo G v (X33 a 2 n)) : ¬ G.Adj v (a 1) := by
  intro hadj; apply h1
  rintro _ ⟨j, hj1, hj2, rfl⟩
  rcases Nat.lt_or_ge j 2 with hj | hj
  · have : j = 1 := by omega
    subst this; exact hadj
  · exact h2 _ ⟨j, hj, by omega, rfl⟩
theorem Cfg33.missn (h : Cfg33 G c a z m n) {v : V} (h1 : IsCompleteTo G v (X33 a 1 (n - 1)))
    (h2 : ¬ IsCompleteTo G v (X33 a 2 n)) : ¬ G.Adj v (a n) := by
  intro hadj; apply h2
  have := h.n3
  rintro _ ⟨j, hj1, hj2, rfl⟩
  rcases Nat.lt_or_ge j n with hj | hj
  · exact h1 _ ⟨j, by omega, by omega, rfl⟩
  · have : j = n := by omega
    subst this; exact hadj
theorem Cfg33.one_a (hG : IsBerge G) (h : Cfg33 G c a z m n) {i : ℕ} (hi2 : 2 ≤ i)
    (him : i < m) (h1 : IsCompleteTo G (c i) (X33 a 1 (n - 1)))
    (h2 : ¬ IsCompleteTo G (c i) (X33 a 2 n)) : i + 1 = m := by
  by_contra hne
  have hm6 := h.m6
  have hn3 := h.n3
  have hn := h.missn h1 h2
  have hev := apex_even hG.2 (ip_restr h.ha n (by omega)) (by omega) (c i) ?_ ?_ ?_ ?_
  · exact (Nat.not_even_iff_odd.mpr h.nodd) hev
  · intro t ht e
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; rw [h.a0] at e
      have := h.hc.inj_lt him (by omega) e; omega
    · exact h.ane him h0 ht e.symm
  · rw [SimpleGraph.compl_adj, h.a0]
    refine ⟨fun e => by have := h.hc.inj_lt him (by omega) e; omega, ?_⟩
    rw [h.hc.adj_lt him (by omega)]; omega
  · rw [SimpleGraph.compl_adj]
    exact ⟨fun e => h.ane him (by omega) le_rfl e.symm, hn⟩
  · intro t h0 ht hadj
    rw [SimpleGraph.compl_adj] at hadj
    exact hadj.2 (h1 _ ⟨t, h0, by omega, rfl⟩)
theorem Cfg33.one_b (hG : IsBerge G) (h : Cfg33 G c a z m n) {i : ℕ} (hi2 : 2 ≤ i)
    (him : i < m) (h2 : IsCompleteTo G (c i) (X33 a 2 n))
    (h1 : ¬ IsCompleteTo G (c i) (X33 a 1 (n - 1))) : i = 2 := by
  by_contra hne
  have hm6 := h.m6
  have hn3 := h.n3
  have hn := h.miss1 h1 h2
  have hev := apex_even hG.2 (ip_shift h.ha 1 n (by omega)) (by omega) (c i) ?_ ?_ ?_ ?_
  · exact (Nat.not_even_iff_odd.mpr h.nodd) hev
  · intro t ht e
    change c i = a (1 + t) at e
    rcases Nat.lt_or_ge t n with h0 | h0
    · exact h.ane him (by omega) (by omega) e.symm
    · have : t = n := by omega
      subst this
      rw [show 1 + t = t + 1 by omega, h.an] at e
      have := h.hc.inj_lt him (by omega) e; omega
  · show Gᶜ.Adj (c i) (a (1 + 0))
    rw [SimpleGraph.compl_adj]
    exact ⟨fun e => h.ane him le_rfl (by omega) e.symm, hn⟩
  · show Gᶜ.Adj (c i) (a (1 + n))
    rw [show 1 + n = n + 1 by omega, h.an, SimpleGraph.compl_adj]
    refine ⟨fun e => by have := h.hc.inj_lt him (by omega) e; omega, ?_⟩
    rw [h.hc.adj_lt him (by omega)]; omega
  · intro t h0 ht hadj
    change Gᶜ.Adj (c i) (a (1 + t)) at hadj
    rw [SimpleGraph.compl_adj] at hadj
    exact hadj.2 (h2 _ ⟨1 + t, by omega, by omega, rfl⟩)
theorem Cfg33.two [Fintype V] (hG : IsBerge G) (h : Cfg33 G c a z m n)
    (hex : ∃ i, 2 ≤ i ∧ i ≤ m - 2 ∧ IsCompleteTo G (c i) (X33 a 1 (n - 1))) :
    IsCompleteTo G (c 2) (X33 a 1 (n - 1)) ∧ IsCompleteTo G (c 2) (X33 a 2 n) := by
  have hm6 := h.m6
  have hn3 := h.n3
  obtain ⟨i0, hi2, hile, hY, hmin⟩ := exists_min hex
  have hY2 : IsCompleteTo G (c i0) (X33 a 2 n) := by
    by_contra hn
    have := h.one_a hG hi2 (by omega) hY hn
    omega
  by_cases hi02 : i0 = 2
  · subst hi02; exact ⟨hY, hY2⟩
  exfalso
  have hmE : Even m := h.hc.ihole.even hG.1
  have X1c : IsConnectedSet Gᶜ (X33 a 1 (n - 1)) := X33_conn h.ha (by omega)
  have X2c : IsConnectedSet Gᶜ (X33 a 2 n) := X33_conn h.ha (by omega)
  have Xc : IsConnectedSet Gᶜ (X33 a 1 n) := X33_conn h.ha (by omega)
  by_cases hpar : Even i0
  · have hp := (h.hc.shift 1).ip (k := i0 - 1) (by omega)
    have hodd : Odd (i0 - 1) := by rcases hpar with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
    have hi4 : 4 ≤ i0 := by rcases hpar with ⟨r, hr⟩; omega
    obtain ⟨t, ht0, htk, hadj⟩ := cor21_seg hG h.X1ne X1c hp hodd (by omega)
      (fun i _ => h.cnX _ le_rfl (by omega))
      (by show IsCompleteTo G (c (1 + 0)) _; exact h.c1X1)
      (by show IsCompleteTo G (c (1 + (i0 - 1))) _; rw [show 1 + (i0 - 1) = i0 by omega]; exact hY)
      (fun t h1 h2 => hmin (1 + t) (by omega) (by omega)) (h.znX (by omega)) (h.zX (by omega))
    exact h.zc (1 + t) (by omega) (by omega) hadj
  · have hi0o : Odd i0 := Nat.not_even_iff_odd.mp hpar
    have hp := (h.hc.shift i0).ip (k := m - i0) (by omega)
    have hodd : Odd (m - i0) := by
      rcases hmE with ⟨r, hr⟩; rcases hi0o with ⟨s, hs⟩; exact ⟨r - s - 1, by omega⟩
    have hk3 : 3 ≤ m - i0 := by rcases hodd with ⟨r, hr⟩; omega
    have hex2 : ∃ t, 0 < t ∧ t < m - i0 ∧ IsCompleteTo G (c (i0 + t)) (X33 a 2 n) := by
      by_contra hno
      obtain ⟨t, ht0, htk, hadj⟩ := cor21_seg hG h.X2ne X2c hp hodd hk3
        (fun i _ => h.cnX _ (by omega) le_rfl)
        (by show IsCompleteTo G (c (i0 + 0)) _; exact hY2)
        (by show IsCompleteTo G (c (i0 + (m - i0))) _
            rw [show i0 + (m - i0) = m by omega, h.cm]; exact h.c0X2)
        (fun t h1 h2 hc => hno ⟨t, h1, h2, hc⟩) (h.znX (by omega)) (h.zX (by omega))
      exact h.zc (i0 + t) (by omega) (by omega) hadj
    obtain ⟨t, ht0, htk, hct⟩ := hex2
    have hs1 : IsCompleteTo G (c (i0 + t)) (X33 a 1 (n - 1)) := by
      by_contra hn
      have := h.one_b hG (by omega) (by omega) hct hn
      omega
    have hsX := h.full hs1 hct
    have hi0X := h.full hY hY2
    have hq := (h.hc.shift 1).ip (k := i0 - 1) (by omega)
    have he := IP.append (IP.single G z) hq
      (fun i j _ hj e => h.zne (show 1 + j < m by omega) e)
      (fun i j hi hj => by
        have : i = 0 := by omega
        subst this
        show G.Adj z (c (1 + j)) ↔ (0 = 0 ∧ j = 0)
        rcases Nat.eq_zero_or_pos j with hj0 | hj0
        · subst hj0
          refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
          rw [← h.an]; exact h.za _ le_rfl
        · exact ⟨fun hadj => absurd hadj (h.zc (1 + j) (by omega) (by omega)),
            fun h' => by omega⟩)
    rw [show 0 + (i0 - 1) + 1 = i0 by omega] at he
    have hev : ∀ s, 0 < s → s ≤ i0 → app (fun _ => z) 0 (fun t => c (1 + t)) s = c s := by
      intro s h1 h2
      rw [app_gt h1]; show c (1 + (s - 0 - 1)) = c s; congr 1; omega
    have he0 : app (fun _ => z) 0 (fun t => c (1 + t)) 0 = z := app_le le_rfl
    obtain ⟨u, hu0, hui, hadj⟩ := cor21_seg hG h.Xne Xc he hi0o (by omega)
      (fun i hi => by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0; rw [he0]; exact h.znX (by omega)
        · rw [hev i h0 hi]; exact h.cnX _ le_rfl le_rfl)
      (by rw [he0]; exact h.zX (by omega))
      (by rw [hev i0 (by omega) le_rfl]; exact hi0X)
      (fun s h1 h2 hc => by
        rw [hev s h1 h2.le] at hc
        rcases Nat.lt_or_ge s 2 with hs | hs
        · have : s = 1 := by omega
          subst this
          have := hc _ ⟨n, by omega, le_rfl, rfl⟩
          rw [← h.an, h.gadj le_rfl (by omega)] at this; omega
        · exact hmin s hs h2 (fun x hx => hc x (by
            obtain ⟨j, hj1, hj2, rfl⟩ := hx; exact ⟨j, hj1, by omega, rfl⟩)))
      (h.cnX _ le_rfl le_rfl) hsX
    rw [hev u hu0 hui.le, h.hc.adj_lt (by omega) (by omega)] at hadj
    omega
theorem Cfg33.notboth (hG : IsBerge G) (h : Cfg33 G c a z m n)
    (h21 : IsCompleteTo G (c 2) (X33 a 1 (n - 1))) (h22 : IsCompleteTo G (c 2) (X33 a 2 n))
    (hm1 : IsCompleteTo G (c (m - 1)) (X33 a 1 (n - 1)))
    (hm2 : IsCompleteTo G (c (m - 1)) (X33 a 2 n)) : False := by
  have hm6 := h.m6
  have hn3 := h.n3
  have h2X := h.full h21 h22
  have hmX := h.full hm1 hm2
  have hev := close_even hG.2 h.ha (by omega) (x := c (m - 1)) (y := c 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rcases hev with ⟨r, hr⟩; rcases h.nodd with ⟨s, hs⟩; omega
  · rw [SimpleGraph.compl_adj]
    refine ⟨fun e => by have := h.hc.inj_lt (by omega) (by omega) e; omega, ?_⟩
    rw [h.hc.adj_lt (by omega) (by omega)]; omega
  · intro t ht e
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; rw [h.a0] at e; have := h.hc.inj_lt (by omega) (by omega) e; omega
    rcases Nat.lt_or_ge t (n + 1) with h1 | h1
    · exact h.ane (by omega) h0 (by omega) e
    · have : t = n + 1 := by omega
      subst this; rw [h.an] at e; have := h.hc.inj_lt (by omega) (by omega) e; omega
  · intro t ht e
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; rw [h.a0] at e; have := h.hc.inj_lt (by omega) (by omega) e; omega
    rcases Nat.lt_or_ge t (n + 1) with h1 | h1
    · exact h.ane (by omega) h0 (by omega) e
    · have : t = n + 1 := by omega
      subst this; rw [h.an] at e; have := h.hc.inj_lt (by omega) (by omega) e; omega
  · rw [h.a0, SimpleGraph.compl_adj]
    refine ⟨fun e => by have := h.hc.inj_lt (by omega) (by omega) e; omega, ?_⟩
    rw [h.hc.adj_lt (by omega) (by omega)]; omega
  · rw [h.an, SimpleGraph.compl_adj]
    refine ⟨fun e => by have := h.hc.inj_lt (by omega) (by omega) e; omega, ?_⟩
    rw [h.hc.adj_lt (by omega) (by omega)]; omega
  · intro t ht hadj
    rw [SimpleGraph.compl_adj] at hadj
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; rw [h.a0, h.hc.adj_lt (by omega) (by omega)] at hadj; omega
    · exact hadj.2 (hmX _ ⟨t, h0, by omega, rfl⟩).symm
  · intro t h0 ht hadj
    rw [SimpleGraph.compl_adj] at hadj
    rcases Nat.lt_or_ge t (n + 1) with h1 | h1
    · exact hadj.2 (h2X _ ⟨t, h0, by omega, rfl⟩).symm
    · have : t = n + 1 := by omega
      subst this; rw [h.an, h.hc.adj_lt (by omega) (by omega)] at hadj; omega
theorem Cfg33.antiA (hG : IsBerge G) (h : Cfg33 G c a z m n)
    (h22 : IsCompleteTo G (c 2) (X33 a 2 n)) (h21 : ¬ IsCompleteTo G (c 2) (X33 a 1 (n - 1)))
    (hm1 : IsCompleteTo G (c (m - 1)) (X33 a 1 (n - 1)))
    (hm2 : ¬ IsCompleteTo G (c (m - 1)) (X33 a 2 n)) : False := by
  have hm6 := h.m6
  have hn3 := h.n3
  have hy := h.miss1 h21 h22
  have hx := h.missn hm1 hm2
  have hev := close_even hG.2 (ip_shift h.ha 1 (n - 1) (by omega)) (by omega)
    (x := c (m - 1)) (y := c 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rcases hev with ⟨r, hr⟩; rcases h.nodd with ⟨s, hs⟩; omega
  · rw [SimpleGraph.compl_adj]
    refine ⟨fun e => by have := h.hc.inj_lt (by omega) (by omega) e; omega, ?_⟩
    rw [h.hc.adj_lt (by omega) (by omega)]; omega
  · intro t ht e; exact h.ane (by omega) (by omega) (by omega) e
  · intro t ht e; exact h.ane (by omega) (by omega) (by omega) e
  · show Gᶜ.Adj (a (1 + 0)) (c 2)
    rw [SimpleGraph.compl_adj]
    exact ⟨h.ane (by omega) (by omega) (by omega), fun h' => hy h'.symm⟩
  · show Gᶜ.Adj (a (1 + (n - 1))) (c (m - 1))
    rw [show 1 + (n - 1) = n by omega, SimpleGraph.compl_adj]
    exact ⟨h.ane (by omega) (by omega) le_rfl, fun h' => hx h'.symm⟩
  · intro t ht hadj
    change Gᶜ.Adj (a (1 + t)) (c (m - 1)) at hadj
    rw [SimpleGraph.compl_adj] at hadj
    exact hadj.2 (hm1 _ ⟨1 + t, by omega, by omega, rfl⟩).symm
  · intro t h0 ht hadj
    change Gᶜ.Adj (a (1 + t)) (c 2) at hadj
    rw [SimpleGraph.compl_adj] at hadj
    exact hadj.2 (h22 _ ⟨1 + t, by omega, by omega, rfl⟩).symm
theorem Cfg33.path_mid [Fintype V] (hG : IsBerge G) (h : Cfg33 G c a z m n) {lo hi : ℕ}
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ n)
    (h2 : IsCompleteTo G (c 2) (X33 a lo hi)) (hm1 : IsCompleteTo G (c (m - 1)) (X33 a lo hi))
    (hmid : ∀ i, 3 ≤ i → i ≤ m - 2 → ¬ IsCompleteTo G (c i) (X33 a lo hi)) : False := by
  have hm6 := h.m6
  have hmE : Even m := h.hc.ihole.even hG.1
  have hp := (h.hc.shift 2).ip (k := m - 3) (by omega)
  have hodd : Odd (m - 3) := by rcases hmE with ⟨r, hr⟩; exact ⟨r - 2, by omega⟩
  obtain ⟨t, ht0, htk, hadj⟩ := cor21_seg hG (S := X33 a lo hi) ⟨a lo, lo, le_rfl, hlh, rfl⟩
    (X33_conn h.ha (by omega)) hp hodd (by omega)
    (fun i _ => h.cnX _ hlo hhi) (by show IsCompleteTo G (c (2 + 0)) _; exact h2)
    (by show IsCompleteTo G (c (2 + (m - 3))) _; rw [show 2 + (m - 3) = m - 1 by omega]; exact hm1)
    (fun t h1 h2 => hmid (2 + t) (by omega) (by omega)) (h.znX (by omega)) (h.zX (by omega))
  exact h.zc (2 + t) (by omega) (by omega) hadj
theorem Cfg33.refl (h : Cfg33 G c a z m n) :
    Cfg33 G (fun t => c (1 + (m - t % m))) (fun t => a (n + 1 - t)) z m n := by
  have hm6 := h.m6
  refine ⟨h.hc.refl 1, h.m6, h.ha.rev, ?_, ?_, h.nodd, h.n3, ?_, ?_⟩
  · show a (n + 1 - 0) = c (1 + (m - 0 % m))
    rw [Nat.zero_mod, Nat.sub_zero, Nat.sub_zero, h.an, h.hc.per 1]
  · show a (n + 1 - (n + 1)) = c (1 + (m - 1 % m))
    rw [Nat.sub_self, Nat.mod_eq_of_lt (by omega), show 1 + (m - 1) = m by omega, h.cm, h.a0]
  · intro j hj; exact h.za _ (by omega)
  · intro i hi2 him
    show ¬ G.Adj z (c (1 + (m - i % m)))
    rw [Nat.mod_eq_of_lt him]
    exact h.zc _ (by omega) (by omega)
theorem X33_refl1 {a : ℕ → V} {n : ℕ} (hn : 3 ≤ n) :
    X33 (fun t => a (n + 1 - t)) 1 (n - 1) = X33 a 2 n := by
  ext v; constructor
  · rintro ⟨j, h1, h2, e⟩; exact ⟨n + 1 - j, by omega, by omega, e⟩
  · rintro ⟨j, h1, h2, e⟩
    refine ⟨n + 1 - j, by omega, by omega, ?_⟩
    show a (n + 1 - (n + 1 - j)) = v
    rw [show n + 1 - (n + 1 - j) = j by omega]; exact e
theorem X33_refl2 {a : ℕ → V} {n : ℕ} (hn : 3 ≤ n) :
    X33 (fun t => a (n + 1 - t)) 2 n = X33 a 1 (n - 1) := by
  ext v; constructor
  · rintro ⟨j, h1, h2, e⟩; exact ⟨n + 1 - j, by omega, by omega, e⟩
  · rintro ⟨j, h1, h2, e⟩
    refine ⟨n + 1 - j, by omega, by omega, ?_⟩
    show a (n + 1 - (n + 1 - j)) = v
    rw [show n + 1 - (n + 1 - j) = j by omega]; exact e
theorem Cfg33.two_b [Fintype V] (hG : IsBerge G) (h : Cfg33 G c a z m n)
    (hex : ∃ i, 3 ≤ i ∧ i ≤ m - 1 ∧ IsCompleteTo G (c i) (X33 a 2 n)) :
    IsCompleteTo G (c (m - 1)) (X33 a 1 (n - 1)) ∧ IsCompleteTo G (c (m - 1)) (X33 a 2 n) := by
  have hm6 := h.m6
  have hn3 := h.n3
  have h' := h.refl
  have ce : ∀ t, 2 ≤ t → t < m → c (1 + (m - t % m)) = c (m + 1 - t) := by
    intro t h1 h2; rw [Nat.mod_eq_of_lt h2]; congr 1; omega
  obtain ⟨i, hi3, him, hi⟩ := hex
  have := h'.two hG ⟨m + 1 - i, by omega, by omega, by
    rw [X33_refl1 hn3, ce _ (by omega) (by omega), show m + 1 - (m + 1 - i) = i by omega]
    exact hi⟩
  rw [X33_refl1 hn3, X33_refl2 hn3, ce 2 le_rfl (by omega),
    show m + 1 - 2 = m - 1 by omega] at this
  exact ⟨this.2, this.1⟩
theorem Cfg33.main [Fintype V] (hG : IsBerge G) (h : Cfg33 G c a z m n) :
    (∀ i, 2 ≤ i → i < m → (IsCompleteTo G (c i) (X33 a 1 (n - 1)) ∨
        IsCompleteTo G (c i) (X33 a 2 n)) → i = 2 ∨ i = m - 1) ∧
      ¬ ((IsCompleteTo G (c 2) (X33 a 1 (n - 1)) ∨ IsCompleteTo G (c 2) (X33 a 2 n)) ∧
        (IsCompleteTo G (c (m - 1)) (X33 a 1 (n - 1)) ∨
          IsCompleteTo G (c (m - 1)) (X33 a 2 n))) := by
  have hm6 := h.m6
  have hn3 := h.n3
  by_cases hA : IsCompleteTo G (c 2) (X33 a 1 (n - 1)) ∧ IsCompleteTo G (c 2) (X33 a 2 n)
  · have hnB : ¬ (IsCompleteTo G (c (m - 1)) (X33 a 1 (n - 1)) ∧
        IsCompleteTo G (c (m - 1)) (X33 a 2 n)) := fun hb => h.notboth hG hA.1 hA.2 hb.1 hb.2
    have noI2 : ∀ i, 3 ≤ i → i ≤ m - 1 → ¬ IsCompleteTo G (c i) (X33 a 2 n) :=
      fun i h1 h2 hi => hnB (h.two_b hG ⟨i, h1, h2, hi⟩)
    have noI1 : ∀ i, 3 ≤ i → i ≤ m - 2 → ¬ IsCompleteTo G (c i) (X33 a 1 (n - 1)) := by
      intro i h1 h2 hi
      have := h.one_a hG (by omega) (by omega) hi (noI2 i h1 (by omega)); omega
    refine ⟨fun i hi2 him hq => ?_, ?_⟩
    · by_contra hne
      rcases hq with hq | hq
      · exact noI1 i (by omega) (by omega) hq
      · exact noI2 i (by omega) (by omega) hq
    · rintro ⟨-, hq | hq⟩
      · exact h.path_mid hG le_rfl (by omega) (by omega) hA.1 hq noI1
      · exact noI2 (m - 1) (by omega) le_rfl hq
  · have noI1 : ∀ i, 2 ≤ i → i ≤ m - 2 → ¬ IsCompleteTo G (c i) (X33 a 1 (n - 1)) :=
      fun i h1 h2 hi => hA (h.two hG ⟨i, h1, h2, hi⟩)
    have noI2 : ∀ i, 3 ≤ i → i ≤ m - 2 → ¬ IsCompleteTo G (c i) (X33 a 2 n) := by
      intro i h1 h2 hi
      have := h.one_b hG (by omega) (by omega) hi (noI1 i (by omega) h2); omega
    refine ⟨fun i hi2 him hq => ?_, ?_⟩
    · by_contra hne
      rcases hq with hq | hq
      · exact noI1 i hi2 (by omega) hq
      · exact noI2 i (by omega) (by omega) hq
    · rintro ⟨hq2, hqm⟩
      have hn1 := noI1 2 le_rfl (by omega)
      have hI2 : IsCompleteTo G (c 2) (X33 a 2 n) := hq2.resolve_left hn1
      by_cases hm2 : IsCompleteTo G (c (m - 1)) (X33 a 2 n)
      · exact h.path_mid hG (by omega) (by omega) le_rfl hI2 hm2 noI2
      · exact h.antiA hG hI2 hn1 (hqm.resolve_right hm2) hm2
theorem lemma_3_3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (C Q : List V) (hC : IsHole G C)
    (h6 : 6 ≤ C.length) (p1 p2 : V) (hp1 : C[0]? = some p1) (hp2 : C[1]? = some p2)
    (hQ : IsInducedPath Gᶜ (p1 :: (Q ++ [p2]))) (hQe : Odd Q.length) (hQ3 : 3 ≤ Q.length)
    (z : V) (hz : ∀ v ∈ p1 :: (Q ++ [p2]), G.Adj z v)
    (hzC : ∀ i v, 2 ≤ i → C[i]? = some v → ¬ G.Adj z v) :
    let S : Set V := {v | (∃ i, 2 ≤ i ∧ C[i]? = some v) ∧
      ((∀ q ∈ Q.dropLast, G.Adj v q) ∨ (∀ q ∈ Q.tail, G.Adj v q))}
    S.Subsingleton ∧ ∀ v ∈ S, C[2]? = some v ∨ C.getLast? = some v := by
  intro S
  have hLlen : (p1 :: (Q ++ [p2])).length = Q.length + 2 := by simp
  have ha0 := IP_of_isInducedPath hQ p1
  rw [hLlen, show Q.length + 2 - 1 = Q.length + 1 by omega] at ha0
  have hcR := rimHole_of_isHole hC p1
  have crim : ∀ t, t < C.length → rim C p1 t = C.getD t p1 := by
    intro t ht; show C.getD (t % C.length) p1 = _; rw [Nat.mod_eq_of_lt ht]
  have hc0 : rim C p1 0 = p1 := by rw [crim 0 (by omega)]; exact getD_of_getElem? hp1
  have hc1 : rim C p1 1 = p2 := by rw [crim 1 (by omega)]; exact getD_of_getElem? hp2
  have hLget : ∀ j, j < Q.length + 2 →
      (p1 :: (Q ++ [p2]))[j]? = some ((p1 :: (Q ++ [p2])).getD j p1) := by
    intro j hj; exact getElem?_getD_of_lt p1 (by rw [hLlen]; exact hj)
  have haQ : ∀ j (hj1 : 1 ≤ j) (hjn : j ≤ Q.length),
      (p1 :: (Q ++ [p2])).getD j p1 = Q[j - 1]'(by omega) := by
    intro j hj1 hjn
    apply getD_of_getElem?
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [List.getElem?_cons_succ, List.getElem?_append_left (by omega)]
    simp
  have hcfg : Cfg33 G (rim C p1) (fun t => (p1 :: (Q ++ [p2])).getD t p1) z C.length Q.length := by
    refine ⟨hcR, h6, ha0, ?_, ?_, hQe, hQ3, ?_, ?_⟩
    · show (p1 :: (Q ++ [p2])).getD 0 p1 = rim C p1 0
      rw [hc0]; simp
    · show (p1 :: (Q ++ [p2])).getD (Q.length + 1) p1 = rim C p1 1
      rw [hc1]
      apply getD_of_getElem?
      rw [List.getElem?_cons_succ, List.getElem?_append_right le_rfl]; simp
    · intro j hj; exact hz _ (getD_mem p1 (by rw [hLlen]; omega))
    · intro i hi2 him
      rw [crim i him]
      exact hzC i _ hi2 (getElem?_getD_of_lt p1 him)
  have hX1 : ∀ v, (∀ q ∈ Q.dropLast, G.Adj v q) ↔
      IsCompleteTo G v (X33 (fun t => (p1 :: (Q ++ [p2])).getD t p1) 1 (Q.length - 1)) := by
    intro v; constructor
    · rintro hv _ ⟨j, hj1, hj2, rfl⟩
      apply hv
      show (p1 :: (Q ++ [p2])).getD j p1 ∈ Q.dropLast
      rw [haQ j hj1 (by omega)]
      exact List.mem_iff_getElem.mpr ⟨j - 1, by simp; omega, by rw [List.getElem_dropLast]⟩
    · intro hv q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
      rw [List.length_dropLast] at hi
      refine hv _ ⟨i + 1, by omega, by omega, ?_⟩
      show (p1 :: (Q ++ [p2])).getD (i + 1) p1 = _
      rw [haQ (i + 1) (by omega) (by omega), List.getElem_dropLast]; rfl
  have hX2 : ∀ v, (∀ q ∈ Q.tail, G.Adj v q) ↔
      IsCompleteTo G v (X33 (fun t => (p1 :: (Q ++ [p2])).getD t p1) 2 Q.length) := by
    intro v; constructor
    · rintro hv _ ⟨j, hj1, hj2, rfl⟩
      apply hv
      show (p1 :: (Q ++ [p2])).getD j p1 ∈ Q.tail
      rw [haQ j (by omega) hj2]
      exact List.mem_iff_getElem.mpr ⟨j - 2, by simp; omega, by
        rw [List.getElem_tail]; congr 1; omega⟩
    · intro hv q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
      rw [List.length_tail] at hi
      refine hv _ ⟨i + 2, by omega, by omega, ?_⟩
      show (p1 :: (Q ++ [p2])).getD (i + 2) p1 = _
      rw [haQ (i + 2) (by omega) (by omega), List.getElem_tail]; rfl
  have hmain := hcfg.main hG
  have memS : ∀ v ∈ S, ∃ i, 2 ≤ i ∧ i < C.length ∧ rim C p1 i = v ∧ C[i]? = some v ∧
      (IsCompleteTo G (rim C p1 i) (X33 (fun t => (p1 :: (Q ++ [p2])).getD t p1) 1 (Q.length - 1)) ∨
       IsCompleteTo G (rim C p1 i) (X33 (fun t => (p1 :: (Q ++ [p2])).getD t p1) 2 Q.length)) := by
    rintro v ⟨⟨i, hi2, hiv⟩, hq⟩
    have him : i < C.length := by
      by_contra h'
      rw [List.getElem?_eq_none (by omega)] at hiv; exact absurd hiv (by simp)
    have hcv : rim C p1 i = v := by rw [crim i him]; exact getD_of_getElem? hiv
    refine ⟨i, hi2, him, hcv, hiv, ?_⟩
    rw [hcv]
    rcases hq with hq | hq
    · exact Or.inl ((hX1 v).mp hq)
    · exact Or.inr ((hX2 v).mp hq)
  refine ⟨fun v hv w hw => ?_, fun v hv => ?_⟩
  · obtain ⟨i, hi2, him, hci, -, hqi⟩ := memS v hv
    obtain ⟨j, hj2, hjm, hcj, -, hqj⟩ := memS w hw
    have e1 := hmain.1 i hi2 him hqi
    have e2 := hmain.1 j hj2 hjm hqj
    rw [← hci, ← hcj]
    by_contra hne
    have hij : i ≠ j := fun e => hne (by rw [e])
    apply hmain.2
    rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl
    · exact absurd rfl hij
    · exact ⟨hqi, hqj⟩
    · exact ⟨hqj, hqi⟩
    · exact absurd rfl hij
  · obtain ⟨i, hi2, him, hci, hiv, hqi⟩ := memS v hv
    rcases hmain.1 i hi2 him hqi with rfl | rfl
    · exact Or.inl hiv
    · right; rw [List.getLast?_eq_getElem?]; exact hiv
end G15
end TOOLSAux
open TOOLSAux
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (C Q : List V) (hC : IsHole G C)
    (h6 : 6 ≤ C.length) (p1 p2 : V) (hp1 : C[0]? = some p1) (hp2 : C[1]? = some p2)
    (hQ : IsInducedPath Gᶜ (p1 :: (Q ++ [p2]))) (hQe : Odd Q.length) (hQ3 : 3 ≤ Q.length)
    (z : V) (hz : ∀ v ∈ p1 :: (Q ++ [p2]), G.Adj z v)
    (hzC : ∀ i v, 2 ≤ i → C[i]? = some v → ¬ G.Adj z v) :
    let S : Set V := {v | (∃ i, 2 ≤ i ∧ C[i]? = some v) ∧
      ((∀ q ∈ Q.dropLast, G.Adj v q) ∨ (∀ q ∈ Q.tail, G.Adj v q))}
    S.Subsingleton ∧ ∀ v ∈ S, C[2]? = some v ∨ C.getLast? = some v := by
  exact TOOLSAux.lemma_3_3 G hG C Q hC h6 p1 p2 hp1 hp2 hQ hQe hQ3 z hz hzC
