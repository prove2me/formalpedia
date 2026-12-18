-- Prove2me | solution 1 for TwoAgentSched.lawler_spec
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T08:00:51.41795+00:00
-- url     : https://prove2.me/submissions/da589902-affc-4594-b846-862aa3c8fd15

import Mathlib
import Definitions.hex_6f.hex_5a.Def_TwoAgentSched_Timed
import Definitions.hex_bc.hex_25.Def_TwoAgentSched_Feasible
import Definitions.hex_f1.hex_bb.Def_TwoAgentSched_lawler

namespace Lawl

open TwoAgentSched

section timed
variable {α γ : Type}
@[simp] lemma bind_val (x : Timed α) (f : α → Timed γ) : (x >>= f).val = (f x.val).val := rfl
@[simp] lemma bind_cost (x : Timed α) (f : α → Timed γ) :
    (x >>= f).cost = x.cost + (f x.val).cost := rfl
@[simp] lemma pure_val (a : α) : (pure a : Timed α).val = a := rfl
@[simp] lemma pure_cost (a : α) : (pure a : Timed α).cost = 0 := rfl
@[simp] lemma tick_cost : tick.cost = 1 := rfl
@[simp] lemma ticks_cost (k : ℕ) : (ticks k).cost = k := rfl
end timed

variable {n : ℕ} {β : Type}

lemma sumC_spec (p : Fin n → ℝ) (L : List (Fin n)) :
    (sumC p L).val = (L.map p).sum ∧ (sumC p L).cost = L.length := by
  induction L with
  | nil => exact ⟨rfl, rfl⟩
  | cons a L ih => simp [sumC, addC, ih.1, ih.2]

lemma eraseC_spec (x : Fin n) (L : List (Fin n)) :
    (eraseC x L).val = L.erase x ∧ (eraseC x L).cost ≤ L.length := by
  induction L with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons a L ih =>
    by_cases h : a = x
    · subst h; simp [eraseC]
    · have h' : ¬ (a == x) = true := by simpa using h
      rw [List.erase_cons_tail h']
      simp only [eraseC, h, if_false, bind_val, bind_cost, pure_val, pure_cost, tick_cost, ih.1,
        List.length_cons, true_and]
      have := ih.2
      omega

section prec
variable (prec : Fin n → Fin n → Prop) [DecidableRel prec]

lemma countSucc_spec (i : Fin n) (L : List (Fin n)) :
    (countSuccC prec i L).val = L.countP (fun j => decide (prec i j)) ∧
      (countSuccC prec i L).cost = L.length := by
  induction L with
  | nil => exact ⟨rfl, rfl⟩
  | cons a L ih =>
    simp only [countSuccC, bind_val, bind_cost, pure_val, pure_cost, tick_cost, ih.1, ih.2,
      List.countP_cons, List.length_cons, decide_eq_true_eq]
    constructor
    · split_ifs <;> rfl
    · omega

lemma initCounts_spec (L I : List (Fin n)) :
    (∀ i ∈ I, (initCountsC prec L I).val i = L.countP (fun j => decide (prec i j))) ∧
      (initCountsC prec L I).cost = I.length * (L.length + 1) := by
  induction I with
  | nil => simp [initCountsC]
  | cons a I ih =>
    simp only [initCountsC, bind_val, bind_cost, pure_val, pure_cost, tick_cost, ih.2,
      (countSucc_spec prec a L).1, (countSucc_spec prec a L).2, List.length_cons]
    constructor
    · intro i hi
      by_cases h : i = a
      · subst h; simp
      · rw [Function.update_of_ne h]
        exact ih.1 i ((List.mem_cons.1 hi).resolve_left h)
    · ring

lemma decr_spec (j : Fin n) (L : List (Fin n)) : ∀ cnt : Fin n → ℕ, L.Nodup →
    (∀ i, (decrC prec j L cnt).val i = if i ∈ L ∧ prec i j then cnt i - 1 else cnt i) ∧
      (decrC prec j L cnt).cost = L.length := by
  induction L with
  | nil => intro cnt _; simp [decrC]
  | cons a L ih =>
    intro cnt hnd
    obtain ⟨haL, hnd⟩ := List.nodup_cons.1 hnd
    have h := ih (if prec a j then Function.update cnt a (cnt a - 1) else cnt) hnd
    simp only [decrC, bind_val, bind_cost, tick_cost, h.2, List.length_cons]
    refine ⟨fun i => ?_, by omega⟩
    rw [h.1 i]
    by_cases hia : i = a
    · subst hia
      by_cases hp : prec i j <;> simp [haL, hp]
    · by_cases hp : prec a j <;> simp [hia, hp]

end prec

lemma argmin_spec [LinearOrder β] (g : Fin n → ℝ → β) (τ : ℝ) (cnt : Fin n → ℕ)
    (L : List (Fin n)) :
    (∀ r, (argminEligibleC g τ cnt L).val = some r →
      r.1 ∈ L ∧ cnt r.1 = 0 ∧ r.2 = g r.1 τ ∧ ∀ i ∈ L, cnt i = 0 → r.2 ≤ g i τ) ∧
    ((argminEligibleC g τ cnt L).val = none → ∀ i ∈ L, cnt i ≠ 0) ∧
    (argminEligibleC g τ cnt L).cost ≤ 3 * L.length := by
  induction L with
  | nil => simp [argminEligibleC]
  | cons a L ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    by_cases ha : cnt a = 0
    · rcases hr : (argminEligibleC g τ cnt L).val with _ | ⟨j', v'⟩
      · have h2 := h2 hr
        simp only [argminEligibleC, bind_val, bind_cost, hr, ha, if_true, evalC, pure_val,
          pure_cost, tick_cost, List.length_cons]
        refine ⟨?_, by simp, by omega⟩
        rintro r hr'
        obtain rfl := Option.some.inj hr'
        refine ⟨by simp, ha, rfl, fun i hi hci => ?_⟩
        rcases List.mem_cons.1 hi with rfl | hi
        · exact le_rfl
        · exact absurd hci (h2 i hi)
      · obtain ⟨k1, k2, k3, k4⟩ := h1 _ hr
        simp only at k1 k2 k3 k4
        by_cases hle : g a τ ≤ v'
        · simp only [argminEligibleC, bind_val, bind_cost, hr, ha, if_true, evalC, leC, hle,
            decide_true, pure_val, pure_cost, tick_cost, List.length_cons]
          refine ⟨?_, by simp, by omega⟩
          rintro r hr'
          obtain rfl := Option.some.inj hr'
          refine ⟨by simp, ha, rfl, fun i hi hci => ?_⟩
          rcases List.mem_cons.1 hi with rfl | hi
          · exact le_rfl
          · exact hle.trans (k4 i hi hci)
        · simp only [argminEligibleC, bind_val, bind_cost, hr, ha, if_true, evalC, leC, hle,
            decide_false, Bool.false_eq_true, if_false, pure_val, pure_cost, tick_cost,
            List.length_cons]
          refine ⟨?_, by simp, by omega⟩
          rintro r hr'
          obtain rfl := Option.some.inj hr'
          refine ⟨List.mem_cons_of_mem _ k1, k2, k3, fun i hi hci => ?_⟩
          rcases List.mem_cons.1 hi with rfl | hi
          · exact (not_le.1 hle).le
          · exact k4 i hi hci
    · simp only [argminEligibleC, bind_val, bind_cost, ha, if_false, pure_val, pure_cost,
        tick_cost, List.length_cons]
      refine ⟨fun r hr => ?_, fun hr i hi => ?_, by omega⟩
      · obtain ⟨k1, k2, k3, k4⟩ := h1 r hr
        refine ⟨List.mem_cons_of_mem _ k1, k2, k3, fun i hi hci => ?_⟩
        rcases List.mem_cons.1 hi with rfl | hi
        · exact absurd hci ha
        · exact k4 i hi hci
      · rcases List.mem_cons.1 hi with rfl | hi
        · exact ha
        · exact h2 hr i hi

/-- A nonempty set of jobs has a member without successors in the set. -/
lemma exists_sink {prec : Fin n → Fin n → Prop} (hac : ∀ i, ¬ Relation.TransGen prec i i)
    (T : Set (Fin n)) (hT : T.Nonempty) : ∃ l ∈ T, ∀ k ∈ T, ¬ prec l k := by
  let r : Fin n → Fin n → Prop := fun a b => Relation.TransGen prec b a
  haveI : IsTrans (Fin n) r := ⟨fun a b c h1 h2 => Relation.TransGen.trans h2 h1⟩
  haveI : Std.Irrefl r := ⟨hac⟩
  obtain ⟨l, hl, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min T hT
  exact ⟨l, hl, fun k hk h => hmin k hk (Relation.TransGen.single h)⟩

/-- Jobs of positive length that all complete by `K` have total length at most `K`. -/
lemma load_pos {p S : Fin n → ℝ} (hS : Feasible p S) : ∀ (c : ℕ) (T : Finset (Fin n)),
    T.card = c → (∀ i ∈ T, 0 < p i) → ∀ K : ℝ, 0 ≤ K → (∀ i ∈ T, S i + p i ≤ K) →
      ∑ i ∈ T, p i ≤ K := by
  intro c
  induction c with
  | zero => intro T hT _ K hK _; rw [Finset.card_eq_zero.1 hT]; simpa using hK
  | succ c ih =>
    intro T hT hpos K hK hb
    have hne : T.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨l, hl, hmax⟩ := T.exists_max_image (fun i => S i + p i) hne
    have h := ih (T.erase l) (by rw [Finset.card_erase_of_mem hl, hT]; rfl)
      (fun i hi => hpos i (Finset.mem_of_mem_erase hi)) (S l) (hS.1 l) (fun i hi => by
        obtain ⟨hil, hiT⟩ := Finset.mem_erase.1 hi
        rcases hS.2 i l hil with h | h
        · exact h
        · have := hmax i hiT
          have := hpos i hiT
          linarith)
    rw [← Finset.add_sum_erase T p hl]
    linarith [hb l hl]

lemma load {p S : Fin n → ℝ} (hS : Feasible p S) (hp : ∀ j, 0 ≤ p j) (T : Finset (Fin n))
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ i ∈ T, S i + p i ≤ K) : ∑ i ∈ T, p i ≤ K := by
  classical
  have h := load_pos hS _ (T.filter fun i => 0 < p i) rfl (fun i hi => (Finset.mem_filter.1 hi).2)
    K hK (fun i hi => hb i (Finset.mem_filter.1 hi).1)
  rw [Finset.sum_filter] at h
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
  split_ifs with h0
  · exact le_rfl
  · exact not_lt.1 h0

/-- In a schedule respecting `prec`, some job of `T` without successors in `T` completes no
earlier than the total length of `T`. -/
lemma last_job {p S : Fin n → ℝ} {prec : Fin n → Fin n → Prop}
    (hac : ∀ i, ¬ Relation.TransGen prec i i) (hp : ∀ j, 0 ≤ p j) (hS : Feasible p S)
    (hr : ∀ i j, prec i j → S i + p i ≤ S j) (T : Finset (Fin n)) (hT : T.Nonempty) :
    ∃ l ∈ T, (∀ k ∈ T, ¬ prec l k) ∧ ∑ i ∈ T, p i ≤ S l + p l := by
  obtain ⟨m, hm, hmax⟩ := T.exists_max_image (fun i => S i + p i) hT
  obtain ⟨l, ⟨hlT, hlm⟩, hl⟩ := exists_sink hac {i | i ∈ T ∧ S i + p i = S m + p m} ⟨m, hm, rfl⟩
  refine ⟨l, hlT, fun k hk hlk => hl k ⟨hk, ?_⟩ hlk, ?_⟩
  · have h1 := hr l k hlk
    have h2 := hmax k hk
    have h3 := hp k
    linarith
  · rw [hlm]
    exact load hS hp T (add_nonneg (hS.1 m) (hp m)) hmax

lemma seqC_append_left (p : Fin n → ℝ) {σ : List (Fin n)} {i : Fin n} (j : Fin n) (hi : i ∈ σ) :
    seqC p (σ ++ [j]) i = seqC p σ i := by
  unfold seqC
  rw [List.idxOf_append_of_mem hi,
    List.take_append_of_le_length (Nat.succ_le_of_lt (List.idxOf_lt_length_iff.2 hi))]

lemma seqC_append_last (p : Fin n → ℝ) {σ : List (Fin n)} {j : Fin n} (hj : j ∉ σ) :
    seqC p (σ ++ [j]) j = ((σ ++ [j]).map p).sum := by
  unfold seqC
  rw [List.idxOf_append_of_notMem hj]
  simp

/-- What the loop achieves on the unscheduled jobs `U`. -/
structure Good [LinearOrder β] (p : Fin n → ℝ) (g : Fin n → ℝ → β)
    (prec : Fin n → Fin n → Prop) (U σ : List (Fin n)) : Prop where
  perm : σ.Perm U
  pw : σ.Pairwise (fun a b => ¬ prec b a)
  opt : ∀ S : Fin n → ℝ, Feasible p S → (∀ i j, prec i j → S i + p i ≤ S j) →
    ∀ j ∈ σ, ∃ i, g j (seqC p σ j) ≤ g i (S i + p i)

lemma loop_spec [LinearOrder β] (p : Fin n → ℝ) (g : Fin n → ℝ → β)
    (prec : Fin n → Fin n → Prop) [DecidableRel prec]
    (hac : ∀ i, ¬ Relation.TransGen prec i i) (hp : ∀ j, 0 ≤ p j)
    (hg : ∀ j, MonotoneOn (g j) (Set.Ici 0)) :
    ∀ (fuel : ℕ) (τ : ℝ) (U : List (Fin n)) (cnt : Fin n → ℕ) (acc : List (Fin n)),
      U.length < fuel → U.Nodup → τ = (U.map p).sum →
      (∀ i ∈ U, cnt i = U.countP (fun j => decide (prec i j))) →
      (∃ σ, (lawlerLoop p g prec fuel τ U cnt acc).val = some (σ ++ acc) ∧ Good p g prec U σ) ∧
      (lawlerLoop p g prec fuel τ U cnt acc).cost ≤ 7 * U.length ^ 2 := by
  intro fuel
  induction fuel with
  | zero => intro τ U cnt acc h; omega
  | succ fuel ih =>
    intro τ U cnt acc hfuel hnd hτ hcnt
    rcases hU : U with _ | ⟨a, U0⟩
    · refine ⟨⟨[], rfl, ⟨List.Perm.refl _, List.Pairwise.nil, by simp⟩⟩, ?_⟩
      simp [lawlerLoop]
    rw [← hU]
    have hne : U ≠ [] := by rw [hU]; simp
    have hcnt0 : ∀ i ∈ U, (cnt i = 0 ↔ ∀ k ∈ U, ¬ prec i k) := by
      intro i hi
      rw [hcnt i hi, List.countP_eq_zero]
      simp
    obtain ⟨s1, s2, s3⟩ := argmin_spec g τ cnt U
    rcases hr : (argminEligibleC g τ cnt U).val with _ | ⟨j, v⟩
    · exfalso
      obtain ⟨l, hl, hlk⟩ := exists_sink hac {i | i ∈ U} ⟨a, by simp [hU]⟩
      exact s2 hr l hl ((hcnt0 l hl).2 hlk)
    obtain ⟨hjU, hj0, hv, hmin⟩ := s1 _ hr
    simp only at hjU hj0 hv hmin
    subst hv
    have hjs := (hcnt0 j hjU).1 hj0
    have hnd' : (U.erase j).Nodup := hnd.erase j
    have hlen : (U.erase j).length + 1 = U.length := by
      rw [List.length_erase_of_mem hjU]
      have := List.length_pos_of_mem hjU
      omega
    have hperm : (U.erase j ++ [j]).Perm U :=
      (List.perm_append_singleton j _).trans (List.perm_cons_erase hjU).symm
    have hsum : (U.map p).sum = ((U.erase j).map p).sum + p j := by
      rw [← (hperm.map p).sum_eq]; simp
    obtain ⟨d1, d2⟩ := decr_spec prec j (U.erase j) cnt hnd'
    obtain ⟨e1, e2⟩ := eraseC_spec j U
    obtain ⟨⟨σ, hσ, good⟩, hcost⟩ := ih (τ - p j) (U.erase j)
      (decrC prec j (U.erase j) cnt).val (j :: acc) (by omega) hnd' (by rw [hτ, hsum]; ring)
      (by
        intro i hi
        have hiU := List.mem_of_mem_erase hi
        rw [d1 i, List.countP_erase, ← hcnt i hiU]
        by_cases hpr : prec i j <;> simp [hi, hjU, hpr])
    have step : lawlerLoop p g prec (fuel + 1) τ U cnt acc = (do
        let r ← argminEligibleC g τ cnt U
        match r with
        | none => pure none
        | some (j, _) => do
            let U' ← eraseC j U
            let cnt' ← decrC prec j U' cnt
            let τ' ← subC τ (p j)
            tick
            lawlerLoop p g prec fuel τ' U' cnt' (j :: acc)) := by
      rw [hU]; rfl
    have hjσ : j ∉ σ := fun h => hnd.not_mem_erase (good.perm.mem_iff.1 h)
    constructor
    · refine ⟨σ ++ [j], ?_, ⟨(good.perm.append_right [j]).trans hperm, ?_, ?_⟩⟩
      · rw [step]
        simp only [bind_val, hr, e1, subC]
        rw [hσ]; simp
      · rw [List.pairwise_append]
        refine ⟨good.pw, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
        rw [List.mem_singleton.1 hy]
        exact hjs x (List.mem_of_mem_erase (good.perm.mem_iff.1 hx))
      · intro S hS hres i hi
        rcases List.mem_append.1 hi with hi | hi
        · rw [seqC_append_left p j hi]
          exact good.opt S hS hres i hi
        · rw [List.mem_singleton.1 hi, seqC_append_last p hjσ,
            (((good.perm.append_right [j]).trans hperm).map p).sum_eq, ← hτ]
          obtain ⟨l, hl, hls, hle⟩ := last_job hac hp hS hres U.toFinset
            ⟨j, List.mem_toFinset.2 hjU⟩
          rw [List.sum_toFinset p hnd, ← hτ] at hle
          have hlU := List.mem_toFinset.1 hl
          refine ⟨l, (hmin l hlU ((hcnt0 l hlU).2 fun k hk => hls k (List.mem_toFinset.2 hk))).trans
            (hg l ?_ ?_ hle)⟩
          · show 0 ≤ τ
            rw [hτ]
            exact List.sum_nonneg (by
              intro x hx
              obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
              exact hp y)
          · exact add_nonneg (hS.1 l) (hp l)
    · rw [step]
      simp only [bind_cost, bind_val, hr, e1, subC, tick_cost, d2]
      have : 7 * (U.erase j).length ^ 2 + 7 * U.length ≤ 7 * U.length ^ 2 := by
        rw [← hlen]; nlinarith
      omega

end Lawl

open TwoAgentSched Lawl in
theorem solution :
    ∃ C : ℝ, ∀ (n : ℕ) (β : Type) [LinearOrder β] (p : Fin n → ℝ) (g : Fin n → ℝ → β)
      (prec : Fin n → Fin n → Prop) [DecidableRel prec],
      (∀ i, ¬ Relation.TransGen prec i i) → (∀ j, 0 ≤ p j) → (∀ j, MonotoneOn (g j) (Set.Ici 0)) →
      (∃ σ, (lawler p g prec).val = some σ) ∧
      (∀ σ, (lawler p g prec).val = some σ →
        IsSeq σ ∧ σ.Pairwise (fun a b => ¬ prec b a) ∧
        ∀ S : Fin n → ℝ, Feasible p S → (∀ i j, prec i j → S i + p i ≤ S j) →
          ∀ j, ∃ i, g j (seqC p σ j) ≤ g i (S i + p i)) ∧
      ((lawler p g prec).cost : ℝ) ≤ C * (n : ℝ) ^ 2 := by
  refine ⟨12, ?_⟩
  intro n β _ p g prec _ hac hp hg
  obtain ⟨a1, a2⟩ := sumC_spec p (List.finRange n)
  obtain ⟨b1, b2⟩ := initCounts_spec prec (List.finRange n) (List.finRange n)
  obtain ⟨⟨σ, hσ, good⟩, hcost⟩ := loop_spec p g prec hac hp hg (n + 1)
    (sumC p (List.finRange n)).val (List.finRange n)
    (initCountsC prec (List.finRange n) (List.finRange n)).val [] (by simp)
    (List.nodup_finRange n) a1 b1
  have hval : (lawler p g prec).val = some σ := by
    simp only [lawler, bind_val]
    rw [hσ, List.append_nil]
  have hmem : ∀ j, j ∈ σ := fun j => good.perm.mem_iff.2 (List.mem_finRange j)
  refine ⟨⟨σ, hval⟩, ?_, ?_⟩
  · intro σ' h
    obtain rfl := Option.some.inj (hval.symm.trans h)
    exact ⟨⟨good.perm.nodup_iff.2 (List.nodup_finRange n), hmem⟩, good.pw,
      fun S hS hr j => good.opt S hS hr j (hmem j)⟩
  · have hc : (lawler p g prec).cost ≤ 12 * n ^ 2 := by
      simp only [lawler, bind_cost, bind_val, ticks_cost, a2, b2, List.length_finRange]
      rw [List.length_finRange] at hcost
      have : n ≤ n ^ 2 := by nlinarith [Nat.zero_le n, sq_nonneg (n : ℤ), Nat.le_self_pow two_ne_zero n]
      nlinarith
    exact_mod_cast hc
