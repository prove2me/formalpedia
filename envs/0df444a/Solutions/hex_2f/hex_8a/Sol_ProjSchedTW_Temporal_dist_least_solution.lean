-- Prove2me | solution 1 for ProjSchedTW.Temporal.dist_least_solution
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T13:34:39.399667+00:00
-- url     : https://prove2.me/submissions/79f79bc9-9d4a-4772-ab5a-fb4fc74be43d

import Definitions.hex_24.hex_64.Def_ProjSchedTW_Temporal_Project

namespace ProjSchedTW.Temporal

variable {n : ℕ}

private def subwalk {m len : ℕ} (w : Fin (m + 1) → Fin (n + 2))
    (offset : ℕ) (h : offset + len ≤ m) : Fin (len + 1) → Fin (n + 2) :=
  fun k => w ⟨offset + k.val, by have := k.isLt; omega⟩

private theorem subwalk_isWalk {N : Network n} {m len : ℕ}
    {w : Fin (m + 1) → Fin (n + 2)} (hw : IsWalk N w)
    (offset : ℕ) (h : offset + len ≤ m) : IsWalk N (subwalk w offset h) := by
  intro k
  have hk := k.isLt
  exact hw ⟨offset + k.val, by omega⟩

private def joinWalk {a b : ℕ} (u : Fin (a + 1) → Fin (n + 2))
    (v : Fin (b + 1) → Fin (n + 2)) (k : Fin (a + b + 1)) : Fin (n + 2) :=
  if h : k.val < a then u ⟨k.val, by omega⟩
  else v ⟨k.val - a, by have := k.isLt; omega⟩

private theorem joinWalk_left {a b : ℕ} {u : Fin (a + 1) → Fin (n + 2)}
    {v : Fin (b + 1) → Fin (n + 2)} (h : u (Fin.last a) = v 0)
    (k : Fin (a + 1)) (j : Fin (a + b + 1)) (hj : j.val = k.val) :
    joinWalk u v j = u k := by
  unfold joinWalk
  split
  · congr 1
    exact Fin.ext hj
  · have he : k.val = a := by have := k.isLt; omega
    rw [show k = Fin.last a from Fin.ext he, h]
    congr 1
    apply Fin.ext
    change j.val - a = 0
    omega

private theorem joinWalk_right {a b : ℕ} (u : Fin (a + 1) → Fin (n + 2))
    (v : Fin (b + 1) → Fin (n + 2)) (k : Fin (b + 1)) (j : Fin (a + b + 1))
    (hj : j.val = a + k.val) : joinWalk u v j = v k := by
  unfold joinWalk
  rw [dif_neg (by omega : ¬ j.val < a)]
  congr 1
  apply Fin.ext
  change j.val - a = k.val
  omega

private theorem joinWalk_isWalk {N : Network n} {a b : ℕ}
    {u : Fin (a + 1) → Fin (n + 2)} {v : Fin (b + 1) → Fin (n + 2)}
    (hu : IsWalk N u) (hv : IsWalk N v) (h : u (Fin.last a) = v 0) :
    IsWalk N (joinWalk u v) := by
  intro k
  have hk := k.isLt
  by_cases hka : k.val < a
  · let t : Fin a := ⟨k.val, hka⟩
    rw [joinWalk_left h t.castSucc k.castSucc rfl, joinWalk_left h t.succ k.succ rfl]
    exact hu t
  · let t : Fin b := ⟨k.val - a, by omega⟩
    rw [joinWalk_right u v t.castSucc k.castSucc (by
          change k.val = a + (k.val - a); omega),
        joinWalk_right u v t.succ k.succ (by
          change k.val + 1 = a + (k.val - a + 1); omega)]
    exact hv t

private theorem joinWalk_length (N : Network n) {a b : ℕ}
    {u : Fin (a + 1) → Fin (n + 2)} {v : Fin (b + 1) → Fin (n + 2)}
    (h : u (Fin.last a) = v 0) :
    walkLength N (joinWalk u v) = walkLength N u + walkLength N v := by
  simp only [walkLength, Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    rw [joinWalk_left h k.castSucc (k.castAdd b).castSucc rfl,
      joinWalk_left h k.succ (k.castAdd b).succ rfl]
  · apply Finset.sum_congr rfl
    intro k _
    rw [joinWalk_right u v k.castSucc (k.natAdd a).castSucc rfl,
      joinWalk_right u v k.succ (k.natAdd a).succ (by
        change (a + k.val) + 1 = a + (k.val + 1); omega)]

private theorem split_length (N : Network n) {m : ℕ}
    (w : Fin (m + 1) → Fin (n + 2)) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ m) :
    walkLength N w =
      walkLength N (subwalk (len := a) w 0 (by omega)) +
      walkLength N (subwalk (len := b - a) w a (by omega)) +
      walkLength N (subwalk (len := m - b) w b (by omega)) := by
  let node (k : ℕ) : Fin (n + 2) := if h : k ≤ m then w ⟨k, by omega⟩ else w 0
  let edge (k : ℕ) : ℤ := N.δ (node k) (node (k + 1))
  have length_eq (offset len : ℕ) (h : offset + len ≤ m) :
      walkLength N (subwalk w offset h) = ∑ k ∈ Finset.range len, edge (offset + k) := by
    rw [walkLength, Finset.sum_range]
    apply Finset.sum_congr rfl
    intro k _
    have hk := k.isLt
    change N.δ (w ⟨offset + k.val, by omega⟩) (w ⟨offset + (k.val + 1), by omega⟩) = _
    simp only [edge, node, dif_pos (by omega : offset + k.val ≤ m),
      dif_pos (by omega : offset + (k.val + 1) ≤ m), Nat.add_assoc]
  simp only [length_eq, zero_add]
  rw [← Finset.sum_range_add,
    Nat.add_sub_of_le hab, ← Finset.sum_range_add, Nat.add_sub_of_le hb]
  have hwhole : subwalk (len := m) w 0 (by omega) = w := by
    funext k
    exact congrArg w (Fin.ext (Nat.zero_add k.val))
  simpa only [hwhole, zero_add] using length_eq 0 m (by omega)

private theorem dist_ge_path (N : Network n) {m : ℕ}
    (w : Fin (m + 1) → Fin (n + 2)) (hw : IsPath N w) :
    (walkLength N w : WithBot ℤ) ≤ dist N (w 0) (w (Fin.last m)) := by
  classical
  have hcard := Fintype.card_le_of_injective w hw.2
  simp only [Fintype.card_fin] at hcard
  apply Finset.le_max
  apply Finset.mem_image.mpr
  exact ⟨⟨⟨m, by omega⟩, w⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, rfl, rfl⟩, rfl⟩

private theorem path_of_mem_lengths (N : Network n) {i j : Fin (n + 2)} {d : ℤ}
    (hd : d ∈ pathLengths N i j) :
    ∃ (m : ℕ) (w : Fin (m + 1) → Fin (n + 2)),
      IsPath N w ∧ w 0 = i ∧ w (Fin.last m) = j ∧ walkLength N w = d := by
  classical
  obtain ⟨⟨m, w⟩, hw, hd⟩ := Finset.mem_image.mp hd
  obtain ⟨_, hp, hi, hj⟩ := Finset.mem_filter.mp hw
  exact ⟨m.val, w, hp, hi, hj, hd⟩

private theorem dist_ge_walk (N : Network n) (hN : ¬ HasPositiveCycle N)
    {m : ℕ} (w : Fin (m + 1) → Fin (n + 2)) (hw : IsWalk N w) :
    (walkLength N w : WithBot ℤ) ≤ dist N (w 0) (w (Fin.last m)) := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hinj : Function.Injective w
    · exact dist_ge_path N w ⟨hw, hinj⟩
    · let repeats (b : ℕ) : Prop :=
        ∃ i j : Fin (m + 1), i < j ∧ j.val = b ∧ w i = w j
      have hex : ∃ b, repeats b := by
        obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hinj
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact ⟨j.val, i, j, hlt, rfl, heq⟩
        · exact ⟨i.val, j, i, hlt, rfl, heq.symm⟩
      obtain ⟨i, j, hij, hj, heq⟩ := Nat.find_spec hex
      have hab : i.val < j.val := hij
      have hb : j.val ≤ m := by have := j.isLt; omega
      let initial := subwalk (len := i.val) w 0 (by omega)
      let cycle := subwalk (len := j.val - i.val) w i.val (by omega)
      let suffix := subwalk (len := m - j.val) w j.val (by omega)
      have hcycle_start : cycle 0 = w i := by
        apply congrArg w
        apply Fin.ext
        exact Nat.add_zero _
      have hcycle_end : cycle (Fin.last (j.val - i.val)) = w j := by
        apply congrArg w
        apply Fin.ext
        change i.val + (j.val - i.val) = j.val
        omega
      have hcycle : IsCycle N cycle := by
        refine ⟨subwalk_isWalk hw _ _, by omega, hcycle_start.trans (heq.trans hcycle_end.symm), ?_⟩
        intro p q hpq
        apply Fin.ext
        by_contra hne
        let p' : Fin (m + 1) := ⟨i.val + p.val, by have := p.isLt; omega⟩
        let q' : Fin (m + 1) := ⟨i.val + q.val, by have := q.isLt; omega⟩
        have hpq' : w p' = w q' := hpq
        have hp := p.isLt
        have hq := q.isLt
        have hp' : p'.val < Nat.find hex := by change i.val + p.val < _; omega
        have hq' : q'.val < Nat.find hex := by change i.val + q.val < _; omega
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact (Nat.find_min hex hq') ⟨p', q', (by change i.val + p.val < i.val + q.val; omega), rfl, hpq'⟩
        · exact (Nat.find_min hex hp') ⟨q', p', (by change i.val + q.val < i.val + p.val; omega), rfl, hpq'.symm⟩
      have hnonpos : walkLength N cycle ≤ 0 :=
        le_of_not_gt fun hpos => hN ⟨_, cycle, hcycle, hpos⟩
      have hjoin : initial (Fin.last i.val) = suffix 0 := by
        simpa [initial, suffix, subwalk] using heq
      have hstart : joinWalk initial suffix 0 = w 0 := by
        rw [joinWalk_left hjoin 0 0 rfl]
        simp [initial, subwalk]
      have hend : joinWalk initial suffix (Fin.last (i.val + (m - j.val))) = w (Fin.last m) := by
        rw [joinWalk_right initial suffix (Fin.last (m - j.val)) _ rfl]
        apply congrArg w
        apply Fin.ext
        change j.val + (m - j.val) = m
        omega
      have hbound := ih (i.val + (m - j.val)) (by omega) (joinWalk initial suffix)
        (joinWalk_isWalk (subwalk_isWalk hw _ _) (subwalk_isWalk hw _ _) hjoin)
      rw [hstart, hend] at hbound
      refine le_trans (WithBot.coe_le_coe.mpr ?_) hbound
      rw [joinWalk_length N hjoin, split_length N w i.val j.val hab.le hb]
      change walkLength N initial + walkLength N cycle + walkLength N suffix ≤ _
      omega

private theorem walk_le_matrix (N : Network n)
    (D : Fin (n + 2) → Fin (n + 2) → WithBot ℤ) (hdiag : ∀ i, D i i = 0)
    (harc : ∀ e ∈ N.E, (N.δ e.1 e.2 : WithBot ℤ) ≤ D e.1 e.2)
    (htri : ∀ h i j, D i h + D h j ≤ D i j)
    {m : ℕ} (w : Fin (m + 1) → Fin (n + 2)) (hw : IsWalk N w) :
    (walkLength N w : WithBot ℤ) ≤ D (w 0) (w (Fin.last m)) := by
  induction m with
  | zero => simp [walkLength, hdiag]
  | succ m ih =>
    let u := subwalk (len := m) w 0 (by omega)
    have hi := ih u (subwalk_isWalk hw _ _)
    have hp : u (Fin.last m) = w (Fin.last m).castSucc := by
      simp [u, subwalk]
      rfl
    have hstart : u 0 = w 0 := rfl
    rw [hstart, hp] at hi
    have he := harc (_, _) (hw (Fin.last m))
    have hlen : walkLength N w = walkLength N u + N.δ (w (Fin.last m).castSucc) (w (Fin.last (m + 1))) := by
      rw [walkLength, Fin.sum_univ_castSucc]
      congr 1
      unfold walkLength
      apply Finset.sum_congr rfl
      intro k _
      have hleft : u k.castSucc = w k.castSucc.castSucc :=
        congrArg w (Fin.ext (Nat.zero_add k.val))
      have hright : u k.succ = w k.castSucc.succ :=
        congrArg w (Fin.ext (Nat.zero_add (k.val + 1)))
      rw [hleft, hright]
    rw [hlen, WithBot.coe_add]
    exact (add_le_add hi he).trans (htri _ _ _)

private theorem dist_diag (N : Network n) (hN : ¬ HasPositiveCycle N) (i : Fin (n + 2)) :
    dist N i i = 0 := by
  apply le_antisymm
  · apply Finset.max_le
    intro d hd
    obtain ⟨m, w, hw, hi, hj, rfl⟩ := path_of_mem_lengths N hd
    have hm : m = 0 := by
      have he := congrArg Fin.val (hw.2 (hi.trans hj.symm))
      simpa using he.symm
    subst m
    simp [walkLength]
  · let w : Fin (0 + 1) → Fin (n + 2) := fun _ => i
    have hw : IsWalk N w := fun k => Fin.elim0 k
    simpa [w, walkLength] using dist_ge_walk N hN w hw

private theorem dist_arc (N : Network n) (hN : ¬ HasPositiveCycle N)
    (e : Fin (n + 2) × Fin (n + 2)) (he : e ∈ N.E) :
    (N.δ e.1 e.2 : WithBot ℤ) ≤ dist N e.1 e.2 := by
  let w : Fin (1 + 1) → Fin (n + 2) := Fin.cons e.1 (fun _ => e.2)
  have hw : IsWalk N w := by
    intro k
    fin_cases k
    exact he
  simpa [w, walkLength, Fin.sum_univ_one] using dist_ge_walk N hN w hw

private theorem dist_triangle (N : Network n) (hN : ¬ HasPositiveCycle N)
    (h i j : Fin (n + 2)) : dist N i h + dist N h j ≤ dist N i j := by
  cases hu : dist N i h with
  | bot => simp
  | coe a =>
    cases hv : dist N h j with
    | bot => simp
    | coe b =>
      obtain ⟨m, u, hpu, hui, huh, hlen_u⟩ := path_of_mem_lengths N (Finset.mem_of_max hu)
      obtain ⟨k, v, hpv, hvh, hvj, hlen_v⟩ := path_of_mem_lengths N (Finset.mem_of_max hv)
      have hjoin := huh.trans hvh.symm
      have hbound := dist_ge_walk N hN (joinWalk u v) (joinWalk_isWalk hpu.1 hpv.1 hjoin)
      rw [joinWalk_left hjoin 0 0 rfl, joinWalk_right u v (Fin.last k) _ rfl,
        hui, hvj, joinWalk_length N hjoin, hlen_u, hlen_v, WithBot.coe_add] at hbound
      exact hbound

end ProjSchedTW.Temporal

open ProjSchedTW.Temporal

theorem solution {n : ℕ} (P : Project n) (L : ℤ)
    (hL : ¬ HasPositiveCycle (P.N.plus L)) :
    (∀ i, dist (P.N.plus L) i i = 0) ∧
    (∀ e ∈ (P.N.plus L).E,
      ((P.N.plus L).δ e.1 e.2 : WithBot ℤ) ≤ dist (P.N.plus L) e.1 e.2) ∧
    (∀ h i j, dist (P.N.plus L) i h + dist (P.N.plus L) h j ≤ dist (P.N.plus L) i j) ∧
    (∀ D : Fin (n + 2) → Fin (n + 2) → WithBot ℤ,
      (∀ i, D i i = 0) →
      (∀ e ∈ (P.N.plus L).E, ((P.N.plus L).δ e.1 e.2 : WithBot ℤ) ≤ D e.1 e.2) →
      (∀ h i j, D i h + D h j ≤ D i j) →
      ∀ i j, dist (P.N.plus L) i j ≤ D i j) := by
  let N := P.N.plus L
  refine ⟨dist_diag N hL, dist_arc N hL, dist_triangle N hL, ?_⟩
  intro D hdiag harc htri i j
  apply Finset.max_le
  intro d hd
  obtain ⟨m, w, hw, hi, hj, rfl⟩ := path_of_mem_lengths N hd
  rw [← hi, ← hj]
  exact walk_le_matrix N D hdiag harc htri w hw.1
