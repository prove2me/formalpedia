-- Prove2me | solution 1 for FlowAllocationGames.UnitRanking.thresholdProfile_isUnitRanking
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:28:09.570761+00:00
-- url     : https://prove2.me/submissions/53aa3f2a-87d5-43dd-9543-f7e8cdbbabe7

import Mathlib
import Definitions.hex_3a.hex_bd.Def_FlowAllocationGames_UnitRanking_Game
import Definitions.hex_58.hex_0d.Def_FlowAllocationGames_UnitRanking_IsUnitRankingProfile
import Definitions.hex_39.hex_dc.Def_FlowAllocationGames_UnitRanking_ThresholdRanking
import Definitions.hex_31.hex_1b.Def_FlowAllocationGames_UnitRanking_IsValidThreshold
import Definitions.hex_a9.hex_7a.Def_FlowAllocationGames_UnitRanking_thresholdProfile
import Definitions.hex_d8.hex_9f.Def_FlowAllocationGames_UnitRanking_inputSize
import Definitions.hex_b6.hex_3f.Def_FlowAllocationGames_UnitRanking_reprSize

namespace FlowAllocationGames.UnitRanking.ThrAux

lemma min_tsub_eq (w y P : ℕ) : min w (y - P) = min (P + w) y - min P y := by
  rcases le_total y P with h | h
  · rw [Nat.sub_eq_zero_of_le h, min_eq_right h, min_eq_right (by omega)]; simp
  · rw [min_eq_left h]
    rcases le_total y (P + w) with h2 | h2
    · rw [min_eq_right h2, min_eq_right (by omega)]
    · rw [min_eq_left h2, min_eq_left (by omega)]; omega

/-- Telescoping: distributing `y` units over a list in order. -/
lemma list_fill {α : Type} [DecidableEq α] (w : α → ℕ) :
    ∀ (L : List α), L.Nodup → ∀ y : ℕ,
      (L.map (fun e => min (w e) (y - ((L.take (L.idxOf e)).map w).sum))).sum =
        min (L.map w).sum y
  | [], _, y => by simp
  | x :: L, hnd, y => by
    have hx : x ∉ L := (List.nodup_cons.1 hnd).1
    have hL : L.Nodup := (List.nodup_cons.1 hnd).2
    have hrest : (L.map (fun e => min (w e) (y - (((x :: L).take ((x :: L).idxOf e)).map w).sum))) =
        L.map (fun e => min (w e) ((y - w x) - ((L.take (L.idxOf e)).map w).sum)) := by
      apply List.map_congr_left
      intro e he
      have hne : x ≠ e := fun h => hx (h ▸ he)
      rw [List.idxOf_cons_ne _ hne]
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [Nat.sub_sub]
    simp only [List.map_cons, List.sum_cons, List.idxOf_cons_self, List.take_zero, List.map_nil,
      List.sum_nil, Nat.sub_zero]
    rw [hrest, list_fill w L hL (y - w x)]
    rcases le_total y (w x) with h | h
    · rw [min_eq_right h, Nat.sub_eq_zero_of_le h]; simp; omega
    · rw [min_eq_left h]
      rcases le_total (y - w x) (L.map w).sum with h2 | h2
      · rw [min_eq_right h2, min_eq_right (by omega)]; omega
      · rw [min_eq_left h2, min_eq_left (by omega)]

lemma prefix_add_le {α : Type} [DecidableEq α] (w : α → ℕ) (L : List α) (e : α) (he : e ∈ L) :
    ((L.take (L.idxOf e)).map w).sum + w e ≤ (L.map w).sum := by
  have hi : L.idxOf e < L.length := List.idxOf_lt_length_of_mem he
  have h1 : L.take (L.idxOf e + 1) = L.take (L.idxOf e) ++ [e] := by
    rw [List.take_succ, List.getElem?_eq_getElem hi, List.getElem_idxOf hi]; rfl
  have h2 : ((L.take (L.idxOf e + 1)).map w).sum ≤ (L.map w).sum := by
    have h3 := List.sum_take_add_sum_drop (L.map w) (L.idxOf e + 1)
    rw [List.map_take]
    omega
  rw [h1] at h2
  simpa using h2

variable {n m : ℕ} (Γ : Game n m)

/-- The edges of `v` in the order of `ord`. -/
def outs (ord : List (Fin m)) (v : Fin n) : List (Fin m) :=
  ord.filter (fun x => decide (Γ.tail x = v))

lemma outs_nodup (ord : List (Fin m)) (hord : ord.Perm (List.finRange m)) (v : Fin n) :
    (outs Γ ord v).Nodup :=
  List.Nodup.filter _ (hord.nodup_iff.2 (List.nodup_finRange m))

lemma mem_outs (ord : List (Fin m)) (hord : ord.Perm (List.finRange m)) (v : Fin n) (e : Fin m) :
    e ∈ outs Γ ord v ↔ Γ.tail e = v := by
  simp [outs, hord.mem_iff]

lemma sum_filter_eq_list (ord : List (Fin m)) (hord : ord.Perm (List.finRange m)) (v : Fin n)
    (g : Fin m → ℕ) :
    ∑ e ∈ Finset.univ.filter (fun e => Γ.tail e = v), g e = ((outs Γ ord v).map g).sum := by
  rw [← List.sum_toFinset g (outs_nodup Γ ord hord v)]
  congr 1
  ext e; simp [mem_outs Γ ord hord]

lemma thresholdProfile_eq (R : ThresholdRanking m) (e : Fin m) (y : ℕ) :
    thresholdProfile Γ R e y =
      min (R.2 e) (y - (((outs Γ R.1 (Γ.tail e)).take ((outs Γ R.1 (Γ.tail e)).idxOf e)).map R.2).sum) +
      min (Γ.c e - R.2 e) ((y - ((outs Γ R.1 (Γ.tail e)).map R.2).sum) -
        (((outs Γ R.1 (Γ.tail e)).take ((outs Γ R.1 (Γ.tail e)).idxOf e)).map
          (fun x => Γ.c x - R.2 x)).sum) := rfl

/-- The total output of `v` in the threshold profile. -/
lemma sum_thresholdProfile (R : ThresholdRanking m) (hR : IsValidThreshold Γ R) (v : Fin n)
    (y : ℕ) :
    ∑ e ∈ Finset.univ.filter (fun e => Γ.tail e = v), thresholdProfile Γ R e y =
      min (cplus Γ v) y := by
  rw [sum_filter_eq_list Γ R.1 hR.1 v]
  have hmap : (outs Γ R.1 v).map (thresholdProfile Γ R ·  y) =
      (outs Γ R.1 v).map (fun e =>
        min (R.2 e) (y - (((outs Γ R.1 v).take ((outs Γ R.1 v).idxOf e)).map R.2).sum) +
        min (Γ.c e - R.2 e) ((y - ((outs Γ R.1 v).map R.2).sum) -
          (((outs Γ R.1 v).take ((outs Γ R.1 v).idxOf e)).map (fun x => Γ.c x - R.2 x)).sum)) := by
    apply List.map_congr_left
    intro e he
    rw [thresholdProfile_eq, (mem_outs Γ R.1 hR.1 v e).1 he]
  rw [hmap, List.sum_map_add, list_fill R.2 _ (outs_nodup Γ R.1 hR.1 v),
    list_fill (fun x => Γ.c x - R.2 x) _ (outs_nodup Γ R.1 hR.1 v)]
  have hc : cplus Γ v = ((outs Γ R.1 v).map R.2).sum +
      ((outs Γ R.1 v).map (fun x => Γ.c x - R.2 x)).sum := by
    unfold cplus outFlow
    rw [sum_filter_eq_list Γ R.1 hR.1 v, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro e _
    have := hR.2 e; omega
  rw [hc]
  generalize ((outs Γ R.1 v).map R.2).sum = T
  generalize ((outs Γ R.1 v).map (fun x => Γ.c x - R.2 x)).sum = S
  rcases le_total y T with h | h
  · have h' : y ≤ T + S := by omega
    rw [min_eq_right h, Nat.sub_eq_zero_of_le h, min_eq_right h']; simp
  · rw [min_eq_left h]
    rcases le_total (y - T) S with h2 | h2
    · have h' : y ≤ T + S := by omega
      rw [min_eq_right h2, min_eq_right h']; omega
    · have h' : T + S ≤ y := by omega
      rw [min_eq_left h2, min_eq_left h']

lemma isUnitRanking (R : ThresholdRanking m) (hR : IsValidThreshold Γ R) :
    IsUnitRankingProfile Γ (thresholdProfile Γ R) := by
  refine ⟨⟨fun e y => ?_, fun v y => ?_, fun e => ?_⟩, sum_thresholdProfile Γ R hR⟩
  · rw [thresholdProfile_eq]
    have h1 := min_le_left (R.2 e) (y - (((outs Γ R.1 (Γ.tail e)).take
      ((outs Γ R.1 (Γ.tail e)).idxOf e)).map R.2).sum)
    have h2 := min_le_left (Γ.c e - R.2 e) ((y - ((outs Γ R.1 (Γ.tail e)).map R.2).sum) -
        (((outs Γ R.1 (Γ.tail e)).take ((outs Γ R.1 (Γ.tail e)).idxOf e)).map
          (fun x => Γ.c x - R.2 x)).sum)
    have := hR.2 e
    omega
  · rw [sum_thresholdProfile Γ R hR]; exact min_le_right _ _
  · intro y y' hy
    rw [thresholdProfile_eq, thresholdProfile_eq]
    gcongr

end FlowAllocationGames.UnitRanking.ThrAux

namespace FlowAllocationGames.UnitRanking.ThrAux

lemma reprSize_le {n m : ℕ} (Γ : Game n m) (R : ThresholdRanking m) (hR : IsValidThreshold Γ R) :
    reprSize R ≤ (inputSize Γ + 1) ^ 2 := by
  unfold reprSize inputSize
  have hlen : R.1.length = m := by rw [hR.1.length_eq, List.length_finRange]
  have hsz : Nat.size m ≤ m := Nat.size_le.2 (Nat.lt_two_pow_self)
  have hb : ∑ e, bitSize (R.2 e) ≤ ∑ e, bitSize (Γ.c e) := by
    refine Finset.sum_le_sum fun e _ => ?_
    unfold bitSize; have := Nat.size_le_size (hR.2 e); omega
  rw [hlen]
  set I := n + m + ∑ v, bitSize (Γ.b v) + ∑ e, bitSize (Γ.c e)
  have hmI : m ≤ I := by omega
  have hcI : ∑ e, bitSize (Γ.c e) ≤ I := by omega
  have : m * (Nat.size m + 1) ≤ I * (I + 1) := Nat.mul_le_mul hmI (by omega)
  nlinarith

end FlowAllocationGames.UnitRanking.ThrAux

open FlowAllocationGames.UnitRanking FlowAllocationGames.UnitRanking.ThrAux

theorem solution {n m : ℕ} (Γ : Game n m) :
    (∀ R : ThresholdRanking m, IsValidThreshold Γ R →
      IsUnitRankingProfile Γ (thresholdProfile Γ R) ∧
      reprSize R ≤ (inputSize Γ + 1) ^ 2) ∧
    ∀ ord : List (Fin m), ord.Perm (List.finRange m) → ∀ (e : Fin m) (y : ℕ),
      thresholdProfile Γ (ord, fun _ => 0) e y =
        min (Γ.c e) (y - (((ord.filter (fun x => decide (Γ.tail x = Γ.tail e))).take
          ((ord.filter (fun x => decide (Γ.tail x = Γ.tail e))).idxOf e)).map Γ.c).sum) := by
  refine ⟨fun R hR => ⟨isUnitRanking Γ R hR, reprSize_le Γ R hR⟩, fun ord _ e y => ?_⟩
  simp [thresholdProfile]
