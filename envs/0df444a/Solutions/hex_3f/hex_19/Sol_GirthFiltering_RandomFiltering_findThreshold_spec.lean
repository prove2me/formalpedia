-- Prove2me | solution 1 for GirthFiltering.RandomFiltering.findThreshold_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:38:24.486808+00:00
-- url     : https://prove2.me/submissions/15cbf8ad-0f41-4ae3-a7c7-9d830ddb7eca

import Theorems.hex_e2.hex_17.Thm_GirthFiltering_RandomFiltering_listGraph_api
import Theorems.hex_e5.hex_0e.Thm_GirthFiltering_RandomFiltering_contract_cyclic_iff
import Theorems.hex_b0.hex_fa.Thm_GirthFiltering_RandomFiltering_select_spec
import Theorems.hex_8e.hex_4a.Thm_GirthFiltering_RandomFiltering_analyze_spec
open scoped ENNReal

namespace GirthFiltering.RandomFiltering.FindThresholdProof
open GirthFiltering.RandomFiltering

theorem run_tick (n : ℕ) : tick.run n = ((), n + 1) := rfl
theorem run_pure {α : Type} (a : α) (n : ℕ) : (pure a : Charged α).run n = (a, n) := rfl
theorem run_bind {α β : Type} (p : Charged α) (f : α → Charged β) (n : ℕ) :
    (p >>= f).run n = (f (p.run n).1).run (p.run n).2 := rfl

theorem run_cLength {α : Type} (xs : List α) (n : ℕ) :
    (cLength xs).run n = (xs.length, n + (xs.length + 1)) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [cLength, run_bind, run_tick, ih, run_pure, List.length_cons]
    refine Prod.ext rfl ?_
    show n + 1 + (xs.length + 1) = n + (xs.length + 1 + 1)
    omega

theorem run_cMap_label (es : List ActiveEdge) (n : ℕ) :
    (cMap (fun e => do tick; return (e.label : EReal)) es).run n =
      (es.map (fun e => (e.label : EReal)), n + (2 * es.length + 1)) := by
  induction es generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [cMap, run_bind, run_tick, ih, run_pure, List.length_cons, List.map_cons]
    refine Prod.ext rfl ?_
    show n + 1 + 1 + (2 * xs.length + 1) = n + (2 * (xs.length + 1) + 1)
    omega

theorem run_contract (mark : ℕ → ℕ) (es : List ActiveEdge) (n : ℕ) :
    (contractEdges mark es).run n =
      (es.map (relabel (representative mark)), n + (2 * es.length + 1)) := by
  induction es generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [contractEdges] at ih ⊢
    simp only [cMap, run_bind, run_tick, ih, run_pure, List.length_cons, List.map_cons]
    refine Prod.ext rfl ?_
    show n + 1 + 1 + (2 * xs.length + 1) = n + (2 * (xs.length + 1) + 1)
    omega

theorem run_cAppend {α : Type} (xs ys : List α) (n : ℕ) :
    (cAppend xs ys).run n = (xs ++ ys, n + (xs.length + 1)) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [cAppend, run_bind, run_tick, ih, run_pure, List.length_cons]
    refine Prod.ext rfl ?_
    show n + 1 + (xs.length + 1) = n + (xs.length + 1 + 1)
    omega

theorem run_splitLabels (p : EReal) (es : List ActiveEdge) (n : ℕ) :
    (splitLabels p es).run n =
      ((es.filter (fun e => decide ((e.label : EReal) < p)),
        es.filter (fun e => decide ((e.label : EReal) = p)),
        es.filter (fun e => decide (p < (e.label : EReal)))), n + (es.length + 1)) := by
  induction es generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [splitLabels, run_bind, run_tick, ih, List.length_cons]
    by_cases h1 : (x.label : EReal) < p
    · have h2 : ¬ p < (x.label : EReal) := not_lt.mpr h1.le
      have h3 : ¬ (x.label : EReal) = p := ne_of_lt h1
      simp only [h1, if_true, run_pure, List.filter_cons, decide_true, h3, decide_false, h2]
      refine Prod.ext rfl ?_
      show n + 1 + (xs.length + 1) = n + (xs.length + 1 + 1)
      omega
    · by_cases h2 : p < (x.label : EReal)
      · have h3 : ¬ (x.label : EReal) = p := ne_of_gt h2
        simp only [h1, h2, h3, if_true, if_false, run_pure, List.filter_cons, decide_true, decide_false]
        refine Prod.ext rfl ?_
        show n + 1 + (xs.length + 1) = n + (xs.length + 1 + 1)
        omega
      · have h3 : (x.label : EReal) = p := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        simp only [h1, h2, h3, if_true, if_false, run_pure, List.filter_cons, decide_true, decide_false, lt_self_iff_false]
        refine Prod.ext rfl ?_
        show n + 1 + (xs.length + 1) = n + (xs.length + 1 + 1)
        omega

theorem ft_cyc_subperm {L₁ L₂ : List ActiveEdge} (h : L₁.Subperm L₂) (hc : ListCyclic L₁) :
    ListCyclic L₂ := by
  obtain ⟨C⟩ := hc
  obtain ⟨C', -⟩ := listGraph_api.2.2.1 L₁ L₂ id (fun e => ⟨rfl, rfl⟩) (by simpa using h) C
  exact ⟨C'⟩

theorem ft_not_cyc_nil : ¬ ListCyclic [] := fun ⟨C⟩ => (C.edge ⟨0, C.positive⟩).elim0

theorem ft_ereal_ext {a b : EReal} (h : ∀ t : ℝ, (t : EReal) ≤ a ↔ (t : EReal) ≤ b) : a = b := by
  apply le_antisymm
  · by_contra hc
    push Not at hc
    obtain ⟨x, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    exact absurd ((h x).1 h2.le) (not_le.2 h1)
  · by_contra hc
    push Not at hc
    obtain ⟨x, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    exact absurd ((h x).2 h2.le) (not_le.2 h1)

/-- `F t L`: the records with label at least `t`. -/
noncomputable abbrev ftF (t : ℝ) (L : List ActiveEdge) : List ActiveEdge :=
  L.filter (fun e => decide (t ≤ e.label))

theorem ft_thr_eq {L L' : List ActiveEdge}
    (h : ∀ t : ℝ, ListCyclic (ftF t L) ↔ ListCyclic (ftF t L')) :
    listThreshold L = listThreshold L' :=
  ft_ereal_ext fun t => by
    rw [listGraph_api.2.2.2.1 L t, listGraph_api.2.2.2.1 L' t]; exact h t

theorem ft_thr_bot {L : List ActiveEdge} (h : ¬ ListCyclic L) : listThreshold L = ⊥ := by
  by_contra h'
  exact h ((listGraph_api.2.2.2.2.2 L).2 h')

theorem ft_cyc_single (e : ActiveEdge) : ListCyclic [e] ↔ e.u = e.v := by
  constructor
  · rintro ⟨C⟩
    have hlen : C.length = 1 := by
      have := Fintype.card_le_of_injective C.edge C.edges_distinct
      simp at this
      have := C.positive
      omega
    have hi := C.incident ⟨0, C.positive⟩
    have hj : (⟨(0 + 1) % C.length, Nat.mod_lt _ C.positive⟩ : Fin C.length) =
        ⟨0, C.positive⟩ := by
      ext; simp [hlen]
    simp only [hj] at hi
    have he : [e].get (C.edge ⟨0, C.positive⟩) = e := by
      have h0 : (C.edge ⟨0, C.positive⟩).val = 0 := by
        have h1 : (C.edge ⟨0, C.positive⟩).val < 1 := (C.edge ⟨0, C.positive⟩).isLt
        omega
      rw [List.get_eq_getElem]
      simp
    rw [he] at hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · intro h
    refine ⟨⟨1, Nat.one_pos, (fun _ => e.u), (fun _ => ⟨0, by simp⟩),
      (fun a b _ => Subsingleton.elim a b), (fun a b _ => Subsingleton.elim a b), ?_⟩⟩
    intro _
    exact Or.inl ⟨rfl, h.symm⟩

theorem ft_thr_single (e : ActiveEdge) :
    listThreshold [e] = if e.u = e.v then (e.label : EReal) else ⊥ := by
  split_ifs with h
  · apply ft_ereal_ext
    intro t
    rw [listGraph_api.2.2.2.1 [e] t, EReal.coe_le_coe_iff]
    by_cases ht : t ≤ e.label
    · simp only [List.filter_cons, ht, decide_true, if_true, List.filter_nil, ft_cyc_single, h]
    · simp only [List.filter_cons, ht, decide_false, if_false, List.filter_nil, iff_false]
      exact ft_not_cyc_nil
  · exact ft_thr_bot (by rw [ft_cyc_single]; exact h)

noncomputable abbrev ftLt (M : EReal) (L : List ActiveEdge) : List ActiveEdge :=
  L.filter (fun e => decide ((e.label : EReal) < M))
noncomputable abbrev ftEq (M : EReal) (L : List ActiveEdge) : List ActiveEdge :=
  L.filter (fun e => decide ((e.label : EReal) = M))
noncomputable abbrev ftGt (M : EReal) (L : List ActiveEdge) : List ActiveEdge :=
  L.filter (fun e => decide (M < (e.label : EReal)))
noncomputable abbrev ftGe (M : EReal) (L : List ActiveEdge) : List ActiveEdge :=
  L.filter (fun e => decide (M ≤ (e.label : EReal)))

theorem ft_F_gt (M : EReal) (t : ℝ) (L : List ActiveEdge) (h : M < t) :
    ftF t (ftGt M L) = ftF t L := by
  simp only [ftF, ftGt, List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases hq : t ≤ x.label
  · have : M < (x.label : EReal) := lt_of_lt_of_le h (EReal.coe_le_coe_iff.2 hq)
    simp [hq, this]
  · simp [hq]

theorem ft_ge_sub_F (M : EReal) (t : ℝ) (L : List ActiveEdge) (h : (t : EReal) ≤ M) :
    (ftGe M L).Sublist (ftF t L) :=
  List.monotone_filter_right L (fun x hx => by
    simp only [decide_eq_true_eq] at hx ⊢
    exact EReal.coe_le_coe_iff.1 (h.trans hx))

theorem ft_gt_sub_ge (M : EReal) (L : List ActiveEdge) : (ftGt M L).Sublist (ftGe M L) :=
  List.monotone_filter_right L (fun x hx => by
    simp only [decide_eq_true_eq] at hx ⊢
    exact hx.le)

theorem ft_P1 (M : EReal) (L : List ActiveEdge) : (ftEq M L ++ ftGt M L).Perm (ftGe M L) := by
  have h := List.filter_append_perm (fun e => decide ((e.label : EReal) = M)) (ftGe M L)
  have e1 : (ftGe M L).filter (fun e => decide ((e.label : EReal) = M)) = ftEq M L := by
    simp only [ftGe, ftEq, List.filter_filter]
    apply List.filter_congr
    intro x _
    rcases lt_trichotomy (x.label : EReal) M with hx | hx | hx
    · simp [hx.ne, hx.not_ge]
    · simp [hx]
    · simp [hx.ne', hx.le]
  have e2 : (ftGe M L).filter (fun e => !decide ((e.label : EReal) = M)) = ftGt M L := by
    simp only [ftGe, ftGt, List.filter_filter]
    apply List.filter_congr
    intro x _
    rcases lt_trichotomy (x.label : EReal) M with hx | hx | hx
    · simp [hx.ne, hx.not_ge, hx.not_gt]
    · simp [hx]
    · simp [hx.ne', hx.le, hx]
  rw [e1, e2] at h
  exact h

theorem ft_P2 (M : EReal) (t : ℝ) (L : List ActiveEdge) (ht : (t : EReal) ≤ M) :
    ((ftEq M L ++ ftGt M L) ++ ftF t (ftLt M L)).Perm (ftF t L) := by
  have h := List.filter_append_perm (fun e => decide (M ≤ (e.label : EReal))) (ftF t L)
  have e1 : (ftF t L).filter (fun e => decide (M ≤ (e.label : EReal))) = ftGe M L := by
    simp only [ftGe, ftF, List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases hx : M ≤ (x.label : EReal)
    · have : t ≤ x.label := EReal.coe_le_coe_iff.1 (ht.trans hx)
      simp [hx, this]
    · simp [hx]
  have e2 : (ftF t L).filter (fun e => !decide (M ≤ (e.label : EReal))) = ftF t (ftLt M L) := by
    simp only [ftLt, ftF, List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases hx : M ≤ (x.label : EReal)
    · simp [hx, not_lt.2 hx]
    · simp [hx, not_le.1 hx, Bool.and_comm]
  rw [e1, e2] at h
  exact ((ft_P1 M L).append_right _).trans h

theorem ft_case1 (M : EReal) (L : List ActiveEdge) (hc : ListCyclic (ftGt M L)) :
    listThreshold L = listThreshold (ftGt M L) := ft_thr_eq fun t => by
  rcases le_or_gt (t : EReal) M with h | h
  · have hs := (ft_gt_sub_ge M L).trans (ft_ge_sub_F M t L h)
    have he : ftF t (ftGt M L) = ftGt M L := List.filter_eq_self.2 (fun x hx => by
      simp only [ftGt, List.mem_filter, decide_eq_true_eq] at hx
      simp only [decide_eq_true_eq]
      exact EReal.coe_le_coe_iff.1 (h.trans hx.2.le))
    rw [he]
    exact ⟨fun _ => hc, fun _ => ft_cyc_subperm hs.subperm hc⟩
  · rw [ft_F_gt M t L h]

theorem ft_case2 (M : EReal) (L : List ActiveEdge) (hhi : ¬ ListCyclic (ftGt M L))
    (hge : ListCyclic (ftEq M L ++ ftGt M L)) : listThreshold L = M := ft_ereal_ext fun t => by
  rw [listGraph_api.2.2.2.1 L t]
  rcases le_or_gt (t : EReal) M with h | h
  · simp only [h, iff_true]
    exact ft_cyc_subperm ((ft_P1 M L).subperm.trans (ft_ge_sub_F M t L h).subperm) hge
  · simp only [not_le.2 h, iff_false]
    intro hc
    have hc' : ListCyclic (ftF t L) := hc
    rw [← ft_F_gt M t L h] at hc'
    exact hhi (ft_cyc_subperm List.filter_sublist.subperm hc')

theorem ft_case3 (M : EReal) (L : List ActiveEdge) (φ : ℕ → ℕ) (hhi : ¬ ListCyclic (ftGt M L))
    (hge : ¬ ListCyclic (ftEq M L ++ ftGt M L))
    (hφ : ∀ x y, φ x = φ y ↔ Relation.ReflTransGen (listAdj (ftEq M L ++ ftGt M L)) x y) :
    listThreshold L = listThreshold ((ftLt M L).map (relabel φ)) := ft_thr_eq fun t => by
  have hmap : ftF t ((ftLt M L).map (relabel φ)) = (ftF t (ftLt M L)).map (relabel φ) := by
    rw [ftF, List.filter_map]; rfl
  rw [hmap]
  rcases le_or_gt (t : EReal) M with h | h
  · rw [← contract_cyclic_iff _ _ φ hge hφ]
    exact ⟨fun hc => ft_cyc_subperm (ft_P2 M t L h).symm.subperm hc,
      fun hc => ft_cyc_subperm (ft_P2 M t L h).subperm hc⟩
  · have hnil : ftF t (ftLt M L) = [] := List.filter_eq_nil_iff.2 (fun x hx => by
      simp only [ftLt, List.mem_filter, decide_eq_true_eq] at hx
      simp only [decide_eq_true_eq, not_le]
      exact EReal.coe_lt_coe_iff.1 (hx.2.trans h))
    rw [hnil, List.map_nil]
    refine ⟨fun hc => absurd ?_ hhi, fun hc => absurd hc ft_not_cyc_nil⟩
    rw [← ft_F_gt M t L h] at hc
    exact ft_cyc_subperm List.filter_sublist.subperm hc


theorem run_ite {α : Type} (c : Prop) [Decidable c] (p q : Charged α) (n : ℕ) :
    (if c then p else q).run n = if c then p.run n else q.run n := by
  split <;> rfl

/-- One unfolded round of the three-way threshold recursion. -/
noncomputable def tfR (f : ℕ) (L : List ActiveEdge) (n : ℕ) : EReal × ℕ :=
  let S := runCharged (select (L.map (fun e => (e.label : EReal))) (L.length / 2))
  let a1 := runCharged (analyze (ftGt S.1 L))
  let a2 := runCharged (analyze (ftEq S.1 L ++ ftGt S.1 L))
  let N1 := n + 1 + (L.length + 1) + (2 * L.length + 1) + S.2 + (L.length + 1) + a1.2
  if a1.1.cyclic = true then (thresholdFuel f (ftGt S.1 L)).run N1
  else if a2.1.cyclic = true then (S.1, N1 + ((ftEq S.1 L).length + 1) + a2.2)
  else (thresholdFuel f ((ftLt S.1 L).map (relabel (representative a2.1.mark)))).run
      (N1 + ((ftEq S.1 L).length + 1) + a2.2 + (2 * (ftLt S.1 L).length + 1))

theorem tf_run_eq (hsel : ∀ (xs : List EReal) k n, (select xs k).run n =
      ((runCharged (select xs k)).1, n + (runCharged (select xs k)).2))
    (han : ∀ L n, (analyze L).run n = ((runCharged (analyze L)).1, n + (runCharged (analyze L)).2))
    (f : ℕ) (e1 e2 : ActiveEdge) (rest : List ActiveEdge) (n : ℕ) :
    (thresholdFuel (f + 1) (e1 :: e2 :: rest)).run n = tfR f (e1 :: e2 :: rest) n := by
  simp only [thresholdFuel]
  repeat (first | (rw [run_tick]; try dsimp only) | (rw [run_cLength]; try dsimp only) | (rw [run_cMap_label]; try dsimp only) | (rw [hsel]; try dsimp only) | (rw [run_splitLabels]; try dsimp only) | (rw [han]; try dsimp only) | (rw [run_ite]; try dsimp only) | (rw [run_cAppend]; try dsimp only) | (rw [run_contract]; try dsimp only) | (rw [run_pure]; try dsimp only) | (rw [run_bind]; try dsimp only))
  rfl


theorem tf_sizes (L : List ActiveEdge) (med : EReal)
    (hOS : IsOrderStatistic (L.map (fun e => (e.label : EReal))) (L.length / 2) med) :
    (ftLt med L).length ≤ L.length / 2 ∧ (ftGt med L).length + L.length / 2 + 1 ≤ L.length ∧
    (ftEq med L).length + (ftGt med L).length ≤ L.length := by
  obtain ⟨-, h1, h2⟩ := hOS
  have e1 : (L.map (fun e => (e.label : EReal))).filter (fun x => decide (x < med)) =
      (ftLt med L).map (fun e => (e.label : EReal)) := by
    rw [List.filter_map]; rfl
  have e2 : (L.map (fun e => (e.label : EReal))).filter (fun x => decide (x ≤ med)) =
      (L.filter (fun e => !decide (med < (e.label : EReal)))).map (fun e => (e.label : EReal)) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro x _
    by_cases h : (x.label : EReal) ≤ med
    · simp [h, not_lt.2 h]
    · simp [h, not_le.1 h]
  rw [e1, List.length_map] at h1
  rw [e2, List.length_map] at h2
  have hp := (List.filter_append_perm (fun e => decide (med < (e.label : EReal))) L).length_eq
  rw [List.length_append] at hp
  have hge := (ft_P1 med L).length_eq
  rw [List.length_append] at hge
  have hgl : (ftGe med L).length ≤ L.length := List.length_filter_le _ _
  refine ⟨h1, ?_, by omega⟩
  simp only [ftGt] at hge ⊢
  omega

theorem tf_step (Cs Ca : ℝ) (hCs : 0 < Cs) (hCa : 0 < Ca)
    (hselOS : ∀ (xs : List EReal) k, k < xs.length →
      IsOrderStatistic xs k (runCharged (select xs k)).1 ∧
      ((runCharged (select xs k)).2 : ℝ) ≤ Cs * (xs.length + 1 : ℕ))
    (hanS : ∀ L, ((runCharged (analyze L)).2 : ℝ) ≤ Ca * (L.length + 1 : ℕ) ∧
      ((runCharged (analyze L)).1.cyclic = true ↔ ListCyclic L) ∧
      ∀ x y, representative (runCharged (analyze L)).1.mark x =
        representative (runCharged (analyze L)).1.mark y ↔ Relation.ReflTransGen (listAdj L) x y)
    (f : ℕ)
    (ih : ∀ L : List ActiveEdge, L.length + 1 ≤ f → ∃ c : ℕ,
      (c : ℝ) ≤ 3 * (8 + Cs + 2 * Ca) * ((L.length : ℝ) + 1) ∧
      ∀ n, (thresholdFuel f L).run n = (listThreshold L, n + c))
    (L : List ActiveEdge) (h2 : 2 ≤ L.length) (hL : L.length + 1 ≤ f + 1) :
    ∃ c : ℕ, (c : ℝ) ≤ 3 * (8 + Cs + 2 * Ca) * ((L.length : ℝ) + 1) ∧
      ∀ n, tfR f L n = (listThreshold L, n + c) := by
  have hk : L.length / 2 < (L.map (fun e => (e.label : EReal))).length := by
    rw [List.length_map]; omega
  obtain ⟨hOS, hcs⟩ := hselOS _ _ hk
  rw [List.length_map] at hcs
  unfold tfR
  generalize runCharged (select (L.map (fun e => (e.label : EReal))) (L.length / 2)) = S at hOS hcs ⊢
  obtain ⟨med, cs⟩ := S
  dsimp only at hOS hcs ⊢
  obtain ⟨hlo, hhi, hge⟩ := tf_sizes L med hOS
  set n0 := L.length with hn0
  have hn0r : (2 : ℝ) ≤ n0 := by exact_mod_cast h2
  obtain ⟨ca1, hcyc1, -⟩ := hanS (ftGt med L)
  obtain ⟨ca2, hcyc2, hφ⟩ := hanS (ftEq med L ++ ftGt med L)
  rw [List.length_append] at ca2
  have hhiR : 2 * ((ftGt med L).length : ℝ) + 1 ≤ n0 := by
    have : 2 * (ftGt med L).length + 1 ≤ n0 := by omega
    exact_mod_cast this
  have hloR : 2 * ((ftLt med L).length : ℝ) ≤ n0 := by
    have : 2 * (ftLt med L).length ≤ n0 := by omega
    exact_mod_cast this
  have hgeR : ((ftEq med L).length : ℝ) + (ftGt med L).length ≤ n0 := by exact_mod_cast hge
  have hhi0 : ((ftGt med L).length : ℝ) ≤ n0 := by linarith [(by positivity : (0:ℝ) ≤ (ftGt med L).length)]
  have heq0 : ((ftEq med L).length : ℝ) ≤ n0 := by linarith [(by positivity : (0:ℝ) ≤ (ftGt med L).length)]
  have hlo0 : ((ftLt med L).length : ℝ) ≤ n0 := by linarith [(by positivity : (0:ℝ) ≤ (ftLt med L).length)]
  push_cast at ca1 ca2 hcs
  set M := 8 + Cs + 2 * Ca with hM
  have hcs' : (cs : ℝ) ≤ Cs * (n0 + 1) := hcs
  have ca1' : ((runCharged (analyze (ftGt med L))).2 : ℝ) ≤ Ca * (n0 + 1) :=
    ca1.trans (by gcongr)
  have ca2' : ((runCharged (analyze (ftEq med L ++ ftGt med L))).2 : ℝ) ≤ Ca * (n0 + 1) :=
    ca2.trans (by gcongr)
  have hc0 : (0 : ℝ) ≤ ((runCharged (analyze (ftGt med L))).2 : ℝ) := by positivity
  have hc0' : (0 : ℝ) ≤ ((runCharged (analyze (ftEq med L ++ ftGt med L))).2 : ℝ) := by positivity
  have hcs0 : (0 : ℝ) ≤ (cs : ℝ) := by positivity
  by_cases hA : (runCharged (analyze (ftGt med L))).1.cyclic = true
  · obtain ⟨c1, hc1, hr1⟩ := ih (ftGt med L) (by omega)
    refine ⟨1 + (n0 + 1) + (2 * n0 + 1) + cs + (n0 + 1) +
      (runCharged (analyze (ftGt med L))).2 + c1, ?_, fun n => ?_⟩
    · push_cast
      nlinarith
    · rw [if_pos hA, hr1, ← ft_case1 med L (hcyc1.1 hA)]
      refine Prod.ext rfl ?_
      show _ = n + _
      omega
  · have hA' : ¬ ListCyclic (ftGt med L) := fun h => hA (hcyc1.2 h)
    by_cases hB : (runCharged (analyze (ftEq med L ++ ftGt med L))).1.cyclic = true
    · refine ⟨1 + (n0 + 1) + (2 * n0 + 1) + cs + (n0 + 1) +
        (runCharged (analyze (ftGt med L))).2 + ((ftEq med L).length + 1) +
        (runCharged (analyze (ftEq med L ++ ftGt med L))).2, ?_, fun n => ?_⟩
      · push_cast
        nlinarith
      · rw [if_neg hA, if_pos hB, ft_case2 med L hA' (hcyc2.1 hB)]
        refine Prod.ext rfl ?_
        show _ = n + _
        omega
    · have hB' : ¬ ListCyclic (ftEq med L ++ ftGt med L) := fun h => hB (hcyc2.2 h)
      set φ := representative (runCharged (analyze (ftEq med L ++ ftGt med L))).1.mark with hφdef
      obtain ⟨c2, hc2, hr2⟩ := ih ((ftLt med L).map (relabel φ)) (by rw [List.length_map]; omega)
      rw [List.length_map] at hc2
      refine ⟨1 + (n0 + 1) + (2 * n0 + 1) + cs + (n0 + 1) +
        (runCharged (analyze (ftGt med L))).2 + ((ftEq med L).length + 1) +
        (runCharged (analyze (ftEq med L ++ ftGt med L))).2 + (2 * (ftLt med L).length + 1) + c2,
        ?_, fun n => ?_⟩
      · push_cast
        nlinarith
      · rw [if_neg hA, if_neg hB, hr2, ← ft_case3 med L φ hA' hB' hφ]
        refine Prod.ext rfl ?_
        show _ = n + _
        omega


theorem tf_key (Cs Ca : ℝ) (hCs : 0 < Cs) (hCa : 0 < Ca)
    (hsel : ∀ (xs : List EReal) k n, (select xs k).run n =
      ((runCharged (select xs k)).1, n + (runCharged (select xs k)).2))
    (hselOS : ∀ (xs : List EReal) k, k < xs.length →
      IsOrderStatistic xs k (runCharged (select xs k)).1 ∧
      ((runCharged (select xs k)).2 : ℝ) ≤ Cs * (xs.length + 1 : ℕ))
    (han : ∀ L n, (analyze L).run n = ((runCharged (analyze L)).1, n + (runCharged (analyze L)).2))
    (hanS : ∀ L, ((runCharged (analyze L)).2 : ℝ) ≤ Ca * (L.length + 1 : ℕ) ∧
      ((runCharged (analyze L)).1.cyclic = true ↔ ListCyclic L) ∧
      ∀ x y, representative (runCharged (analyze L)).1.mark x =
        representative (runCharged (analyze L)).1.mark y ↔ Relation.ReflTransGen (listAdj L) x y) :
    ∀ fuel (L : List ActiveEdge), L.length + 1 ≤ fuel → ∃ c : ℕ,
      (c : ℝ) ≤ 3 * (8 + Cs + 2 * Ca) * ((L.length : ℝ) + 1) ∧
      ∀ n, (thresholdFuel fuel L).run n = (listThreshold L, n + c) := by
  intro fuel
  induction fuel with
  | zero => intro L h; omega
  | succ f ih =>
    intro L hL
    have hK : (1 : ℝ) ≤ 3 * (8 + Cs + 2 * Ca) := by linarith
    match L, hL with
    | [], _ =>
      refine ⟨1, ?_, fun n => ?_⟩
      · simp only [List.length_nil, Nat.cast_zero, Nat.cast_one, zero_add, mul_one]; exact hK
      · rw [ft_thr_bot ft_not_cyc_nil]
        simp only [thresholdFuel]
        rw [run_bind, run_tick]
        rfl
    | [e], _ =>
      refine ⟨1, ?_, fun n => ?_⟩
      · simp only [List.length_singleton, Nat.cast_one, Nat.cast_one]; linarith
      · rw [ft_thr_single]
        simp only [thresholdFuel]
        rw [run_bind, run_tick]
        rfl
    | e1 :: e2 :: rest, hL =>
      obtain ⟨c, hc, hr⟩ := tf_step Cs Ca hCs hCa hselOS hanS f ih (e1 :: e2 :: rest) (by simp) hL
      exact ⟨c, hc, fun n => by rw [tf_run_eq hsel han]; exact hr n⟩

end GirthFiltering.RandomFiltering.FindThresholdProof

open GirthFiltering.RandomFiltering GirthFiltering.RandomFiltering.FindThresholdProof

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ L : List ActiveEdge,
      CostAdditive (findThreshold L) ∧
      (runCharged (findThreshold L)).1 = listThreshold L ∧
      ((runCharged (findThreshold L)).2 : ℝ) ≤ C * (L.length + 1 : ℕ) := by
  obtain ⟨Cs, hCs, hsCA, hs⟩ := select_spec
  obtain ⟨Ca, hCa, ha⟩ := analyze_spec
  have hsel : ∀ (xs : List EReal) k n, (select xs k).run n =
      ((runCharged (select xs k)).1, n + (runCharged (select xs k)).2) := fun xs k => hsCA xs k
  have han : ∀ L n, (analyze L).run n =
      ((runCharged (analyze L)).1, n + (runCharged (analyze L)).2) := fun L => (ha L).1
  have hanS : ∀ L, ((runCharged (analyze L)).2 : ℝ) ≤ Ca * (L.length + 1 : ℕ) ∧
      ((runCharged (analyze L)).1.cyclic = true ↔ ListCyclic L) ∧
      ∀ x y, representative (runCharged (analyze L)).1.mark x =
        representative (runCharged (analyze L)).1.mark y ↔ Relation.ReflTransGen (listAdj L) x y :=
    fun L => ⟨(ha L).2.1, (ha L).2.2.1, (ha L).2.2.2.2.2.1⟩
  have key := tf_key Cs Ca hCs hCa hsel hs han hanS
  refine ⟨3 * (8 + Cs + 2 * Ca) + 1, by positivity, fun L => ?_⟩
  obtain ⟨c, hc, hr⟩ := key (L.length + 1) L le_rfl
  have hrun : ∀ n, (findThreshold L).run n = (listThreshold L, n + (L.length + 1 + c)) := by
    intro n
    unfold findThreshold
    rw [run_bind, run_cLength]
    dsimp only
    rw [hr]
    refine Prod.ext rfl ?_
    show _ = n + _
    omega
  have h0 := hrun 0
  refine ⟨fun n => ?_, ?_, ?_⟩
  · unfold runCharged
    rw [hrun n, h0]
    refine Prod.ext rfl ?_
    show _ = n + (0 + _)
    omega
  · unfold runCharged
    rw [h0]
  · unfold runCharged
    rw [h0]
    show ((0 + (L.length + 1 + c) : ℕ) : ℝ) ≤ _
    push_cast
    nlinarith
