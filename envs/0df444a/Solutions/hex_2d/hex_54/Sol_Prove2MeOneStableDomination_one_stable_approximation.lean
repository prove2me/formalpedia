-- Prove2me | solution 1 for Prove2MeOneStableDomination.one_stable_approximation
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:16:12.837302+00:00
-- url     : https://prove2.me/submissions/225bab7d-39a6-4e4a-bea0-60ac84c4fb0a

import Definitions.hex_b0.hex_f9.Def_Prove2MeOneStableDomination

open Prove2MeOneStableDomination Finset

namespace OnlineDomination

noncomputable section

-- Natural number labels keep the state independent of the final prefix length.
structure State where
  chosen : Finset ℕ
  count : ℕ → ℕ

def bump (c : ℕ → ℕ) (R : Finset ℕ) (v : ℕ) :=
  c v + if v ∈ R then 1 else 0

def select (s : State) (R : Finset ℕ) (x : ℕ) : State :=
  ⟨insert x s.chosen, bump s.count R⟩

def step (s : State) (i : ℕ) (B : Finset ℕ) : State :=
  let R := insert i B
  if Disjoint R s.chosen then
    select s R (Classical.choose (R.exists_max_image s.count ⟨i, mem_insert_self ..⟩))
  else s

theorem step_cases (s : State) (i : ℕ) (B : Finset ℕ) :
    (step s i B = s ∧ ¬ Disjoint (insert i B) s.chosen) ∨
    ∃ x ∈ insert i B, Disjoint (insert i B) s.chosen ∧
      (∀ y ∈ insert i B, s.count y ≤ s.count x) ∧
      step s i B = select s (insert i B) x := by
  by_cases hd : Disjoint (insert i B) s.chosen
  · have h := (insert i B).exists_max_image s.count ⟨i, mem_insert_self ..⟩
    exact .inr ⟨h.choose, h.choose_spec.1, hd, h.choose_spec.2, by simp [step, hd]⟩
  · exact .inl ⟨by simp [step, hd], hd⟩

theorem step_info (s : State) (i : ℕ) (B : Finset ℕ) :
    s.chosen ⊆ (step s i B).chosen ∧
    ∃ x ∈ insert i B, x ∈ (step s i B).chosen ∧ (step s i B).chosen ⊆ insert x s.chosen := by
  rcases step_cases s i B with ⟨he, hd⟩ | ⟨x, hx, _, _, he⟩
  · obtain ⟨x, hx, hs⟩ := not_disjoint_iff.mp hd
    rw [he]
    exact ⟨Subset.rfl, x, hx, hs, subset_insert ..⟩
  · rw [he]
    exact ⟨subset_insert .., x, hx, mem_insert_self .., Subset.rfl⟩

def run (B : ℕ → Finset ℕ) : ℕ → State
  | 0 => ⟨∅, fun _ => 0⟩
  | t + 1 => step (run B t) t (B t)

theorem run_congr {B C : ℕ → Finset ℕ} (t : ℕ) (h : ∀ i < t, B i = C i) :
    run B t = run C t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, ih (fun i hi => h i (by omega)), h t (by omega)]

theorem run_info (B : ℕ → Finset ℕ) (W : Finset ℕ) (t : ℕ)
    (hw : ∀ i < t, insert i (B i) ⊆ W) :
    (run B t).chosen ⊆ W ∧
    ∀ i < t, ∃ x ∈ insert i (B i), x ∈ (run B t).chosen := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    obtain ⟨hsub, hhit⟩ := ih (fun i hi => hw i (by omega))
    obtain ⟨hold, x, hx, hnew, hupper⟩ := step_info (run B t) t (B t)
    rw [run]
    refine ⟨hupper.trans (insert_subset (hw t (by omega) hx) hsub), ?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · obtain ⟨y, hy, hmem⟩ := hhit i h
      exact ⟨y, hy, hold hmem⟩
    · exact ⟨x, hx, hnew⟩

-- The unspent increments on unselected vertices pay for the next selection.
def unspent (W : Finset ℕ) (s : State) : ℝ :=
  ∑ v ∈ W \ s.chosen, (s.count v : ℝ)

theorem pay (s : State) (R W : Finset ℕ) (x : ℕ) (hx : x ∈ R)
    (hw : R ⊆ W) (hd : Disjoint R s.chosen) :
    unspent W (select s R x) + ((s.count x : ℝ) + 1) ≤ unspent W s + R.card := by
  have hmem : x ∈ W \ s.chosen := mem_sdiff.mpr ⟨hw hx, disjoint_left.mp hd hx⟩
  have he : W \ insert x s.chosen = (W \ s.chosen).erase x := by
    ext v
    simp only [mem_sdiff, mem_insert, mem_erase]
    tauto
  have hinc : (∑ v ∈ W \ s.chosen, (bump s.count R v : ℝ)) ≤ unspent W s + R.card := by
    simp only [bump, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      sum_add_distrib, sum_boole, unspent]
    exact add_le_add_right (Nat.cast_le.mpr (card_le_card (fun _ hv => (mem_filter.mp hv).2))) _
  rw [← sum_erase_add _ _ hmem] at hinc
  have hb : (bump s.count R x : ℝ) = s.count x + (1 : ℝ) := by simp [bump, hx]
  rw [hb] at hinc
  simpa only [unspent, select, he] using hinc

-- A truncated square is nonnegative even after the counter reaches the threshold.
def reserve (a : ℝ) (m : ℕ) : ℝ := (max (a - m) 0)^2 / 2

theorem reserve_le (a : ℝ) (m n : ℕ) (h : m ≤ n) : reserve a n ≤ reserve a m := by
  unfold reserve
  gcongr

theorem reserve_drop (a : ℝ) (m : ℕ) :
    reserve a (m+1) + (a + 1/2) ≤ reserve a m + ((m : ℝ) + 1) := by
  unfold reserve
  push_cast
  by_cases h : a ≤ m
  · rw [max_eq_right (by linarith : a - (↑m + 1) ≤ 0), max_eq_right (by linarith : a - ↑m ≤ 0)]
    linarith
  · rw [max_eq_left (by linarith : 0 ≤ a - ↑m)]
    rcases le_total (a - (↑m + 1)) 0 with h' | h'
    · rw [max_eq_right h']
      nlinarith [sq_nonneg (a - ↑m - 1)]
    · rw [max_eq_left h']
      linarith

def bank (T : Finset ℕ) (a : ℝ) (c : ℕ → ℕ) : ℝ := ∑ v ∈ T, reserve a (c v)

theorem bank_le (T R : Finset ℕ) (a : ℝ) (c : ℕ → ℕ) :
    bank T a (bump c R) ≤ bank T a c := by
  exact sum_le_sum fun v _ => reserve_le a _ _ (Nat.le_add_right ..)

theorem bank_drop (T R : Finset ℕ) (a : ℝ) (c : ℕ → ℕ) (x : ℕ)
    (hm : ∀ y ∈ R, c y ≤ c x) (hit : ∃ y ∈ R, y ∈ T) :
    bank T a (bump c R) + (a + 1/2) ≤ bank T a c + ((c x : ℝ) + 1) := by
  obtain ⟨y, hy, ht⟩ := hit
  have rest := bank_le (T.erase y) R a c
  unfold bank at *
  rw [← sum_erase_add T (fun v => reserve a (bump c R v)) ht,
      ← sum_erase_add T (fun v => reserve a (c v)) ht,
      show bump c R y = c y + 1 by simp [bump, hy]]
  linarith only [rest, reserve_drop a (c y), Nat.cast_le (α := ℝ) |>.mpr (hm y hy)]

def cost (W T : Finset ℕ) (a r : ℝ) (s : State) : ℝ :=
  (a + 1/2 - r) * s.chosen.card + unspent W s + bank T a s.count

theorem cost_step (W T F : Finset ℕ) (a r : ℝ) (ha : 0 ≤ a) (s : State) (i : ℕ)
    (B : Finset ℕ) (hw : insert i B ⊆ W) (hr : ((insert i B).card : ℝ) ≤ r)
    (hc : i ∈ F ∨ ∃ y ∈ insert i B, y ∈ T) :
    cost W T a r (step s i B) ≤ cost W T a r s + if i ∈ F then a + 1/2 else 0 := by
  rcases step_cases s i B with ⟨he, _⟩ | ⟨x, hx, hd, hm, he⟩
  · rw [he]
    split <;> linarith
  rw [he]
  have hp := pay s _ W x hx hw hd
  have hn : x ∉ s.chosen := disjoint_left.mp hd hx
  unfold cost
  rw [show (select s (insert i B) x).chosen.card = s.chosen.card + 1 from card_insert_of_notMem hn,
      Nat.cast_add, Nat.cast_one, show (select s (insert i B) x).count = bump s.count (insert i B) from rfl]
  split
  · linarith only [hp, hr, bank_le T (insert i B) a s.count, Nat.cast_nonneg (α := ℝ) (s.count x)]
  · rename_i h
    linarith only [hp, hr, bank_drop T (insert i B) a s.count x hm (hc.resolve_left h)]

-- F contains the arrivals that can be covered by a later comparator vertex.
theorem account (B : ℕ → Finset ℕ) (W T : Finset ℕ) (a r : ℝ) (ha : 0 ≤ a)
    (t : ℕ) (F : Finset ℕ) (hw : ∀ i < t, insert i (B i) ⊆ W)
    (hr : ∀ i < t, ((insert i (B i)).card : ℝ) ≤ r)
    (hc : ∀ i < t, i ∈ F ∨ ∃ y ∈ insert i (B i), y ∈ T) :
    cost W T a r (run B t) ≤ T.card * (a^2 / 2) + F.card * (a + 1/2) := by
  induction t generalizing F with
  | zero =>
    simp only [run, cost, unspent, bank, reserve, card_empty, Nat.cast_zero, mul_zero,
      sum_const_zero, zero_add, sub_zero, max_eq_left ha, sum_const, nsmul_eq_mul]
    exact le_add_of_nonneg_right (by positivity)
  | succ t ih =>
    have hcov : ∀ i < t, i ∈ F.erase t ∨ ∃ y ∈ insert i (B i), y ∈ T := by
      intro i hi
      exact (hc i (by omega)).imp_left fun h => mem_erase.mpr ⟨hi.ne, h⟩
    have old := ih (F.erase t) (fun i hi => hw i (by omega)) (fun i hi => hr i (by omega)) hcov
    rw [run]
    apply (cost_step W T F a r ha (run B t) t (B t) (hw t (by omega))
      (hr t (by omega)) (hc t (by omega))).trans
    by_cases h : t ∈ F
    · rw [if_pos h]
      have he : (F.card : ℝ) = (F.erase t).card + (1 : ℝ) := by
        exact_mod_cast (card_erase_add_one h).symm
      rw [he]
      linarith only [old]
    · rw [if_neg h, add_zero]
      rwa [erase_eq_of_notMem h] at old

variable {n : ℕ}

open scoped Classical in
def earlier (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun u => u < v ∧ G.Adj v u

def rows (G : SimpleGraph (Fin n)) (i : ℕ) : Finset ℕ :=
  if h : i < n then (earlier G ⟨i,h⟩).image Fin.val else ∅

theorem earlier_bound (G : SimpleGraph (Fin n)) (v : Fin n) :
    (earlier G v).card ≤ arrivalDegree G :=
  le_sup (f := earlierNeighbors G) (mem_univ v)

theorem rows_spec (G : SimpleGraph (Fin n)) (i : ℕ) (hi : i < n) (j : ℕ) :
    j ∈ rows G i ↔ ∃ u : Fin n, (u < ⟨i, hi⟩ ∧ G.Adj ⟨i, hi⟩ u) ∧ u.val = j := by
  simp [rows, hi, earlier]

theorem rows_subset (G : SimpleGraph (Fin n)) (i : ℕ) (hi : i < n) :
    insert i (rows G i) ⊆ range n := by
  intro j hj
  rcases mem_insert.mp hj with rfl | h
  · exact mem_range.mpr hi
  · obtain ⟨u, _, rfl⟩ := (rows_spec G i hi j).mp h
    exact mem_range.mpr u.isLt

theorem rows_previous (G : SimpleGraph (Fin (n+1))) (i : ℕ) (hi : i < n) :
    rows G i = rows (previous G) i := by
  ext j
  rw [rows_spec G i (by omega), rows_spec (previous G) i hi]
  constructor
  · rintro ⟨u, ⟨hlt, hadj⟩, rfl⟩
    exact ⟨⟨u.val, lt_trans (show u.val < i from hlt) hi⟩, ⟨hlt, hadj⟩, rfl⟩
  · rintro ⟨u, ⟨hlt, hadj⟩, rfl⟩
    exact ⟨u.castSucc, ⟨hlt, hadj⟩, rfl⟩

def strategy : Strategy := fun n G =>
  (run (rows G) n).chosen.attachFin fun _ hx =>
    mem_range.mp ((run_info (rows G) (range n) n (rows_subset G)).1 hx)

theorem feasible (G : SimpleGraph (Fin n)) : Dominates G (strategy n G) := by
  intro v
  obtain ⟨x, hx, hs⟩ := (run_info (rows G) (range n) n (rows_subset G)).2 v.val v.isLt
  rcases mem_insert.mp hx with rfl | h
  · exact .inl ((mem_attachFin _).mpr hs)
  · obtain ⟨u, ⟨_, hadj⟩, rfl⟩ := (rows_spec G v.val v.isLt x).mp h
    exact .inr ⟨u, (mem_attachFin _).mpr hs, hadj⟩

theorem stable (G : SimpleGraph (Fin (n+1))) :
    lift (strategy n (previous G)) ⊆ strategy (n+1) G ∧ recourse strategy G ≤ 1 := by
  have he := run_congr n (rows_previous G)
  obtain ⟨hsub, x, _, _, hupper⟩ := step_info (run (rows G) n) n (rows G n)
  have hs : lift (strategy n (previous G)) ⊆ strategy (n+1) G := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
    simp only [strategy, mem_attachFin] at hu ⊢
    rw [← he] at hu
    exact hsub hu
  refine ⟨hs, ?_⟩
  have hcard : (strategy (n+1) G).card ≤ (lift (strategy n (previous G))).card + 1 := by
    simp only [strategy, lift, card_map, card_attachFin, ← he]
    exact (card_le_card hupper).trans (card_insert_le ..)
  unfold recourse
  dsimp only
  rw [sdiff_eq_empty_iff_subset.mpr hs, card_empty, zero_add, card_sdiff_of_subset hs]
  omega

theorem numeric (d : ℕ) (U k : ℝ)
    (h : ∀ a : ℝ, 0 ≤ a → (a + 1/2 - ((d : ℝ) + 1)) * U ≤
      k * (a^2 / 2) + k * d * (a + 1/2)) : U ≤ ratio d * k := by
  let s := Real.sqrt (3*(d : ℝ)^2 + 3*(d : ℝ) + 1/4)
  have hs : 0 < s := by unfold s; positivity
  have he : s^2 = 3*(d : ℝ)^2 + 3*(d : ℝ) + 1/4 := Real.sq_sqrt (by positivity)
  let a := (d : ℝ) + 1/2 + s
  have hl : a + 1/2 - ((d : ℝ) + 1) = s := by unfold a; ring
  have hid : a^2 / 2 + (d : ℝ) * (a + 1/2) = s * ratio d := by
    change a^2 / 2 + (d : ℝ) * (a + 1/2) = s * (2*(d : ℝ) + 1/2 + s)
    unfold a
    linarith only [he]
  apply le_of_mul_le_mul_left _ hs
  calc
    s * U ≤ k * (a^2 / 2) + k * d * (a + 1/2) := by
      simpa only [hl] using h a (by unfold a; positivity)
    _ = (a^2 / 2 + (d : ℝ) * (a + 1/2)) * k := by ring
    _ = s * (ratio d * k) := by rw [hid, mul_assoc]

theorem compare (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (hD : Dominates G D) :
    ((strategy n G).card : ℝ) ≤ ratio (arrivalDegree G) * D.card := by
  classical
  let T := D.image Fin.val
  let F := (D.biUnion (earlier G)).image Fin.val
  have ht : T.card = D.card := card_image_of_injective _ Fin.val_injective
  have hf : F.card ≤ D.card * arrivalDegree G :=
    card_image_le.trans (card_biUnion_le_card_mul D (earlier G) _ fun v _ => earlier_bound G v)
  have hc : ∀ i < n, i ∈ F ∨ ∃ y ∈ insert i (rows G i), y ∈ T := by
    intro i hi
    let v : Fin n := ⟨i,hi⟩
    rcases hD v with hv | ⟨u, hu, hadj⟩
    · exact .inr ⟨i, mem_insert_self .., mem_image.mpr ⟨v, hv, rfl⟩⟩
    rcases lt_trichotomy v u with h | h | h
    · exact .inl (mem_image.mpr ⟨v, mem_biUnion.mpr
        ⟨u, hu, mem_filter.mpr ⟨mem_univ _, h, hadj.symm⟩⟩, rfl⟩)
    · exact .inr ⟨i, mem_insert_self .., mem_image.mpr ⟨v, h.symm ▸ hu, rfl⟩⟩
    · exact .inr ⟨u.val, mem_insert_of_mem ((rows_spec G i hi _).mpr ⟨u, ⟨h, hadj⟩, rfl⟩),
        mem_image.mpr ⟨u, hu, rfl⟩⟩
  have hr : ∀ i < n, ((insert i (rows G i)).card : ℝ) ≤ (arrivalDegree G : ℝ) + 1 := by
    intro i hi
    have hb : (rows G i).card ≤ arrivalDegree G := by
      rw [rows, dif_pos hi]
      exact card_image_le.trans (earlier_bound G _)
    exact_mod_cast (card_insert_le i (rows G i)).trans (Nat.add_le_add_right hb 1)
  simp only [strategy, card_attachFin]
  apply numeric
  intro a ha
  have h := account (rows G) (range n) T a _ ha n F (rows_subset G) hr hc
  rw [ht] at h
  have hf' : (F.card : ℝ) ≤ (D.card : ℝ) * arrivalDegree G := by exact_mod_cast hf
  refine le_trans ?_ (h.trans (add_le_add_right (mul_le_mul_of_nonneg_right hf' (by positivity)) _))
  unfold cost
  apply le_add_of_le_of_nonneg
  · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  · unfold bank reserve
    exact sum_nonneg fun _ _ => by positivity

end
end OnlineDomination

open OnlineDomination

theorem solution :
    ∃ S : Strategy,
      (∀ n (G : SimpleGraph (Fin n)),
        Dominates G (S n G) ∧ ((S n G).card : ℝ) ≤ ratio (arrivalDegree G)*optimum G) ∧
      (∀ n (G : SimpleGraph (Fin (n+1))),
        lift (S n (previous G)) ⊆ S (n+1) G ∧ recourse S G ≤ 1) := by
  refine ⟨strategy, ?_, fun _ G => stable G⟩
  intro n G
  refine ⟨feasible G, ?_⟩
  have h : {k : ℕ | ∃ D : Finset (Fin n), Dominates G D ∧ D.card = k}.Nonempty :=
    ⟨_, univ, fun v => .inl (mem_univ v), rfl⟩
  obtain ⟨D, hD, hcard⟩ := Nat.sInf_mem h
  have he : D.card = optimum G := hcard
  rw [← he]
  exact OnlineDomination.compare G D hD
