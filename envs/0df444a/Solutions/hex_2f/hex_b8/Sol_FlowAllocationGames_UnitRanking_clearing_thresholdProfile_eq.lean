-- Prove2me | solution 1 for FlowAllocationGames.UnitRanking.clearing_thresholdProfile_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:29:25.070705+00:00
-- url     : https://prove2.me/submissions/75a40558-5f1c-4f81-90ae-683236af1611

import Mathlib
import Theorems.hex_cf.hex_22.Thm_FlowAllocationGames_UnitRanking_clearing_isFeasible_greatest
import Theorems.hex_bf.hex_81.Thm_FlowAllocationGames_UnitRanking_max_circulation_upper_bound
import Theorems.hex_3c.hex_32.Thm_FlowAllocationGames_UnitRanking_thresholdProfile_isUnitRanking
import Definitions.hex_3a.hex_bd.Def_FlowAllocationGames_UnitRanking_Game
import Definitions.hex_85.hex_e9.Def_FlowAllocationGames_UnitRanking_clearing
import Definitions.hex_7d.hex_ce.Def_FlowAllocationGames_UnitRanking_Circ
import Definitions.hex_c6.hex_fa.Def_FlowAllocationGames_UnitRanking_IsMaxCirculation
import Definitions.hex_a9.hex_7a.Def_FlowAllocationGames_UnitRanking_thresholdProfile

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

/-- In an optimal circulation, a node sending flow to `s` saturates all of its outgoing edges. -/
lemma saturated_of_toS {n m : ℕ} (Γ : Game n m) (x : Circ n m) (hx : IsMaxCirculation Γ x)
    (e : Fin m) (hpos : 0 < x.toS (Γ.tail e)) : x.flow e = Γ.c e := by
  classical
  by_contra hne
  have hlt : x.flow e < Γ.c e := lt_of_le_of_ne (hx.1.1 e) hne
  obtain ⟨⟨hcap, hfrom, hcons, hs⟩, hmax⟩ := hx
  set v := Γ.tail e
  set w := Γ.head e
  let ind : Fin m → ℕ := fun e' => if e' = e then 1 else 0
  let x' : Circ n m := ⟨fun e' => x.flow e' + ind e',
    fun u => x.toS u - (if u = v then 1 else 0) + (if u = w then 1 else 0), x.fromS⟩
  have hsum : ∀ (P : Fin m → Prop) [DecidablePred P],
      ∑ e' ∈ Finset.univ.filter P, (x.flow e' + ind e') =
        ∑ e' ∈ Finset.univ.filter P, x.flow e' + (if P e then 1 else 0) := by
    intro P _
    rw [Finset.sum_add_distrib]
    congr 1
    simp only [ind]
    rw [Finset.sum_ite_eq']
    simp
  have hc : IsCirculation Γ x' := by
    refine ⟨fun e' => ?_, hfrom, fun u => ?_, ?_⟩
    · show x.flow e' + ind e' ≤ Γ.c e'
      by_cases h : e' = e
      · subst h; simp [ind]; omega
      · simp [ind, h, hcap e']
    · show x.fromS u + inFlow Γ (fun e' => x.flow e' + ind e') u =
        outFlow Γ (fun e' => x.flow e' + ind e') u +
          (x.toS u - (if u = v then 1 else 0) + (if u = w then 1 else 0))
      have h := hcons u
      unfold inFlow outFlow at *
      rw [hsum, hsum]
      have e1 : (if Γ.head e = u then 1 else 0) = (if u = w then 1 else 0) := by
        by_cases h' : u = w
        · simp [h', w]
        · rw [if_neg h', if_neg (fun h'' => h' (by rw [← h'']))]
      have e2 : (if Γ.tail e = u then 1 else 0) = (if u = v then 1 else 0) := by
        by_cases h' : u = v
        · simp [h', v]
        · rw [if_neg h', if_neg (fun h'' => h' (by rw [← h'']))]
      rw [e1, e2]
      have hp : 0 < x.toS v := hpos
      by_cases huv : u = v
      · subst huv; split_ifs <;> omega
      · split_ifs <;> omega
    · show ∑ u, (x.toS u - (if u = v then 1 else 0) + (if u = w then 1 else 0)) = _
      have h1 : ∑ u, (x.toS u - (if u = v then 1 else 0) + (if u = w then 1 else 0)) =
          ∑ u, (x.toS u - (if u = v then 1 else 0)) + 1 := by
        rw [Finset.sum_add_distrib]; simp
      have h2 : ∑ u, (x.toS u - (if u = v then 1 else 0)) + 1 = ∑ u, x.toS u := by
        have h3 : ∑ u, (x.toS u - (if u = v then 1 else 0)) + ∑ u, (if u = v then 1 else 0) =
            ∑ u, x.toS u := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          split_ifs with h
          · subst h; omega
          · omega
        simpa using h3
      rw [h1, h2, hs]
  have := hmax x' hc
  unfold circValue at this
  have hval : ∑ e', (x.flow e' + ind e') = ∑ e', x.flow e' + 1 := by
    have := hsum (fun _ => True); simpa using this
  have hts : ∑ u, (x.toS u - (if u = v then 1 else 0) + (if u = w then 1 else 0)) =
      ∑ u, x.toS u := by
    have h1 : ∑ u, (x.toS u - (if u = v then 1 else 0) + (if u = w then 1 else 0)) =
        ∑ u, (x.toS u - (if u = v then 1 else 0)) + 1 := by
      rw [Finset.sum_add_distrib]; simp
    have h3 : ∑ u, (x.toS u - (if u = v then 1 else 0)) + ∑ u, (if u = v then 1 else 0) =
        ∑ u, x.toS u := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs with h
      · subst h; omega
      · omega
    simp at h3; omega
  simp only [x'] at this
  rw [hval, hts] at this
  omega

end FlowAllocationGames.UnitRanking.ThrAux

open FlowAllocationGames.UnitRanking FlowAllocationGames.UnitRanking.ThrAux

theorem solution {n m : ℕ} (Γ : Game n m) (x : Circ n m)
    (hx : IsMaxCirculation Γ x) (ord : List (Fin m)) (hord : ord.Perm (List.finRange m)) :
    clearing Γ (thresholdProfile Γ (ord, x.flow)) = x.flow := by
  have hR : IsValidThreshold Γ (ord, x.flow) := ⟨hord, hx.1.1⟩
  obtain ⟨hsat, -, hub⟩ := max_circulation_upper_bound Γ x hx
  have hur := ((thresholdProfile_isUnitRanking Γ).1 _ hR).1
  -- x.flow is feasible
  have hfeas : IsFeasible Γ (thresholdProfile Γ (ord, x.flow)) x.flow := by
    intro e
    set v := Γ.tail e with hv
    have hy : supply Γ x.flow v = outFlow Γ x.flow v + x.toS v := by
      unfold supply; rw [← hsat v]; exact hx.1.2.2.1 v
    have hT : outFlow Γ x.flow v = ((outs Γ ord v).map x.flow).sum := by
      unfold outFlow; exact sum_filter_eq_list Γ ord hord v x.flow
    have hmem : e ∈ outs Γ ord v := (mem_outs Γ ord hord v e).2 rfl
    have hpre := prefix_add_le x.flow (outs Γ ord v) e hmem
    rw [thresholdProfile_eq]
    simp only
    rw [← hv, hy, hT]
    set T := ((outs Γ ord v).map x.flow).sum
    set P := (((outs Γ ord v).take ((outs Γ ord v).idxOf e)).map x.flow).sum
    have h1 : min (x.flow e) (T + x.toS v - P) = x.flow e := min_eq_left (by omega)
    rw [h1]
    rcases Nat.eq_zero_or_pos (x.toS v) with h0 | hpos
    · rw [h0]; simp
    · rw [saturated_of_toS Γ x hx e hpos]; simp
  obtain ⟨-, hgreat⟩ := clearing_isFeasible_greatest Γ _ hur.1
  have hge := hgreat x.flow hfeas
  have hsum := hub _ hur
  unfold totalFlow at hsum
  funext e
  have := (Finset.sum_eq_sum_iff_of_le (fun e (_ : e ∈ Finset.univ) => hge e)).1
    (le_antisymm (Finset.sum_le_sum fun e _ => hge e) hsum)
  exact (this e (Finset.mem_univ e)).symm
