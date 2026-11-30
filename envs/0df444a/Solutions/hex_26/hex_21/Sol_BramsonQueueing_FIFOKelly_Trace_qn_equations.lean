-- Prove2me | solution 1 for BramsonQueueing.FIFOKelly.Trace.qn_equations
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:47:48.766383+00:00
-- url     : https://prove2.me/submissions/f89f4ef1-72a0-4523-817b-52cc93cd6631

import Definitions.hex_72.hex_d7.Def_BramsonQueueing_FIFOKelly_QNEq

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal
open BramsonQueueing.FIFOKelly

namespace BQ4_TS

def cntL {K : ℕ} (l : List (Fin K × ℝ)) (k : Fin K) : ℕ :=
  (l.filter fun q => q.1 = k).length

lemma qc_eq {K : ℕ} (x : RawState K) (k : Fin K) : queueCount x k = cntL x.jobs k := rfl

lemma cntL_append {K : ℕ} (l l' : List (Fin K × ℝ)) (k : Fin K) :
    cntL (l ++ l') k = cntL l k + cntL l' k := by
  simp [cntL, List.filter_append]

lemma cntL_perm {K : ℕ} {l l' : List (Fin K × ℝ)} (h : l.Perm l') (k : Fin K) :
    cntL l k = cntL l' k := by
  unfold cntL; exact (h.filter _).length_eq

lemma cntL_map_age {K : ℕ} (l : List (Fin K × ℝ)) (dt : ℝ) (k : Fin K) :
    cntL (l.map (fun q => (q.1, q.2 + dt))) k = cntL l k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [cntL, List.map_cons, List.filter_cons] at ih ⊢
    split_ifs <;> simp_all

lemma cntL_eraseP_ne {K : ℕ} (l : List (Fin K × ℝ)) (k k' : Fin K) (h : k' ≠ k) :
    cntL (l.eraseP (fun q => q.1 = k')) k = cntL l k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a.1 = k'
    · have : a.1 ≠ k := ha ▸ h
      simp [ha, cntL, List.filter_cons, h]
    · simp only [List.eraseP_cons, ha, decide_false, cond_false]
      simp only [cntL, List.filter_cons] at ih ⊢
      split_ifs <;> simp_all

lemma cntL_eraseP_eq {K : ℕ} (l : List (Fin K × ℝ)) (k : Fin K) :
    cntL (l.eraseP (fun q => q.1 = k)) k = cntL l k - 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a.1 = k
    · simp [List.eraseP_cons, ha, cntL, List.filter_cons]
    · simp only [List.eraseP_cons, ha, decide_false, cond_false]
      simp only [cntL, List.filter_cons] at ih ⊢
      simp [ha, ih]

lemma cntL_foldl {K : ℕ} (L : List (Fin K)) (hL : L.Nodup) (l : List (Fin K × ℝ)) (k : Fin K) :
    cntL (L.foldl (fun qs k' => qs.eraseP (fun q => q.1 = k')) l) k =
      cntL l k - (if k ∈ L then 1 else 0) := by
  induction L generalizing l with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    rw [List.foldl_cons, ih hL.2]
    by_cases hak : a = k
    · subst hak
      rw [cntL_eraseP_eq]; simp [hL.1]
    · rw [cntL_eraseP_ne _ _ _ hak]
      simp [hak, Ne.symm hak]

lemma cntL_replicate {K : ℕ} (n : ℕ) (k' k : Fin K) :
    cntL (List.replicate n (k', (0 : ℝ))) k = if k' = k then n else 0 := by
  induction n with
  | zero => simp [cntL]
  | succ n ih =>
    simp only [cntL, List.replicate_succ, List.filter_cons] at ih ⊢
    split_ifs at * <;> simp_all

lemma cntL_flatMap {K : ℕ} (L : List (Fin K)) (f : Fin K → ℕ) (k : Fin K) :
    cntL (L.flatMap (fun k' => List.replicate (f k') (k', (0 : ℝ)))) k =
      L.count k * f k := by
  induction L with
  | nil => simp [cntL]
  | cons a L ih =>
    rw [List.flatMap_cons, cntL_append, ih, cntL_replicate, List.count_cons]
    by_cases h : a = k
    · subst h; simp; ring
    · simp [h, Ne.symm h]

lemma cntL_arrivals {K : ℕ} (f : Fin K → ℕ) (k : Fin K) :
    cntL ((Finset.univ : Finset (Fin K)).toList.flatMap
      (fun k' => List.replicate (f k') (k', (0 : ℝ)))) k = f k := by
  rw [cntL_flatMap, List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)]; simp

end BQ4_TS

namespace BQ4_TS
variable {K J : ℕ} {Ω : Type} (p : Parameters K J) (U : Primitives K Ω) (ω : Ω)
  (f : RawState K → Fin K → ℝ)

lemma nextRaw_jobs (x : RawState K) (c : Counters K) (dt : ℝ) :
    (nextRaw p U ω f x c dt).jobs = nextJobs p U ω x c dt := rfl

lemma nextRaw_u (x : RawState K) (c : Counters K) (dt : ℝ) (k : Fin K) :
    (nextRaw p U ω f x c dt).u k = if externalDue p x dt k = 1 then U.draw 0 k (c.external k) ω
      else if 0 < p.data.lam k then x.u k - dt else 0 := by
  unfold nextRaw; simp only

lemma exists_iff_cntL {l : List (Fin K × ℝ)} {k : Fin K} :
    (∃ q ∈ l, q.1 = k) ↔ 0 < cntL l k := by
  unfold cntL; rw [List.length_pos_iff_exists_mem]; simp

lemma nextRaw_v_empty (x : RawState K) (c : Counters K) (dt : ℝ) (k : Fin K)
    (h : cntL (nextJobs p U ω x c dt) k = 0) : (nextRaw p U ω f x c dt).v k = 0 := by
  have h' : ¬ ∃ q ∈ nextJobs p U ω x c dt, q.1 = k := by rw [exists_iff_cntL]; omega
  unfold nextRaw; simp only; rw [if_pos h']

lemma nextRaw_v_start (x : RawState K) (c : Counters K) (dt : ℝ) (k : Fin K)
    (h : StartsService x (nextJobs p U ω x c dt) dt k) :
    (nextRaw p U ω f x c dt).v k = U.draw 1 k (c.service k) ω := by
  unfold nextRaw; simp only; rw [if_neg (not_not.2 h.1), if_pos h]

lemma nextRaw_v_cont (x : RawState K) (c : Counters K) (dt : ℝ) (k : Fin K)
    (h1 : 0 < cntL (nextJobs p U ω x c dt) k)
    (h : ¬ StartsService x (nextJobs p U ω x c dt) dt k) :
    (nextRaw p U ω f x c dt).v k = x.v k - x.r k * dt := by
  have h' : ∃ q ∈ nextJobs p U ω x c dt, q.1 = k := exists_iff_cntL.2 h1
  unfold nextRaw; simp only; rw [if_neg (not_not.2 h'), if_neg h]

lemma nextCounters_external (x : RawState K) (c : Counters K) (dt : ℝ) (k : Fin K) :
    (nextCounters p U ω x c dt).external k = c.external k + externalDue p x dt k := by
  unfold nextCounters; rfl

lemma nextCounters_departed (x : RawState K) (c : Counters K) (dt : ℝ) (k : Fin K) :
    (nextCounters p U ω x c dt).departed k = c.departed k + if k ∈ completed x dt then 1 else 0 := by
  unfold nextCounters; simp only

lemma nextCounters_service_start (x : RawState K) (c : Counters K) (dt : ℝ) (k : Fin K)
    (h : StartsService x (nextJobs p U ω x c dt) dt k) :
    (nextCounters p U ω x c dt).service k = c.service k + 1 := by
  unfold nextCounters; simp only; rw [if_pos h]

lemma nextCounters_service_nostart (x : RawState K) (c : Counters K) (dt : ℝ) (k : Fin K)
    (h : ¬ StartsService x (nextJobs p U ω x c dt) dt k) :
    (nextCounters p U ω x c dt).service k = c.service k := by
  unfold nextCounters; simp only; rw [if_neg h]; rfl

lemma cntL_nextJobs (x : RawState K) (c : Counters K) (dt : ℝ) (k : Fin K) :
    cntL (nextJobs p U ω x c dt) k =
      (cntL x.jobs k - if k ∈ completed x dt then 1 else 0) + arrivalBatch p U ω x c dt k := by
  unfold nextJobs; simp only
  rw [cntL_perm (List.mergeSort_perm _ _), cntL_append, cntL_map_age, cntL_foldl _ (Finset.nodup_toList _),
    cntL_arrivals]
  simp

end BQ4_TS

namespace BQ4_TS
variable {K J : ℕ} {Ω : Type}

def InvS (p : Parameters K J) (U : Primitives K Ω) (ω : Ω) (x0 : RawState K)
    (s : RawState K) (c : Counters K) (τ : ℝ) (T : Fin K → ℝ) : Prop := ∀ k : Fin K,
  (queueCount s k + c.departed k =
      queueCount x0 k + c.external k + ∑ l, routingCount U ω l k (c.departed l)) ∧
  (0 < p.data.lam k → arrivalEpoch U ω x0 k (c.external k) ≤ τ ∧
      s.u k = arrivalEpoch U ω x0 k (c.external k + 1) - τ) ∧
  (¬ 0 < p.data.lam k → c.external k = 0) ∧
  (c.service k + (if queueCount x0 k = 0 then 0 else 1) =
      c.departed k + (if queueCount s k = 0 then 0 else 1)) ∧
  (cumulativeService U ω x0 k (c.departed k) ≤ T k) ∧
  (queueCount s k = 0 → T k = cumulativeService U ω x0 k (c.departed k)) ∧
  (0 < queueCount s k → s.v k = cumulativeService U ω x0 k (c.departed k + 1) - T k)

lemma routing_zero (U : Primitives K Ω) (ω : Ω) (l k : Fin K) : routingCount U ω l k 0 = 0 := by
  simp [routingCount]

lemma routing_succ (U : Primitives K Ω) (ω : Ω) (l k : Fin K) (m : ℕ) :
    routingCount U ω l k (m+1) = routingCount U ω l k m +
      if U.draw 2 l m ω = ((k.val + 1 : ℕ) : ℝ) then 1 else 0 := by
  unfold routingCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]; simp
  · simp

lemma AE_zero (U : Primitives K Ω) (ω : Ω) (x0 : RawState K) (k : Fin K) :
    arrivalEpoch U ω x0 k 0 = 0 := by simp [arrivalEpoch]

lemma AE_one (U : Primitives K Ω) (ω : Ω) (x0 : RawState K) (k : Fin K) :
    arrivalEpoch U ω x0 k 1 = x0.u k := by simp [arrivalEpoch]

lemma AE_succ_succ (U : Primitives K Ω) (ω : Ω) (x0 : RawState K) (k : Fin K) (m : ℕ) :
    arrivalEpoch U ω x0 k (m+1+1) = arrivalEpoch U ω x0 k (m+1) + U.draw 0 k m ω := by
  simp [arrivalEpoch, Finset.sum_range_succ]; ring

lemma cumS_zero (U : Primitives K Ω) (ω : Ω) (x0 : RawState K) (k : Fin K) :
    cumulativeService U ω x0 k 0 = 0 := by
  unfold cumulativeService; split_ifs <;> simp_all

lemma cumS_step (U : Primitives K Ω) (ω : Ω) (x0 : RawState K) (k : Fin K) (svc m : ℕ)
    (h : svc + (if queueCount x0 k = 0 then 0 else 1) = m) :
    cumulativeService U ω x0 k (m+1) = cumulativeService U ω x0 k m + U.draw 1 k svc ω := by
  unfold cumulativeService
  by_cases h0 : queueCount x0 k = 0
  · simp only [h0, if_true, add_zero] at h ⊢; subst h; simp [Finset.sum_range_succ]
  · simp only [h0, if_false] at h ⊢; subst h; simp [Finset.sum_range_succ]; ring

lemma valid_r_zero {p : Parameters K J} {s : RawState K} (hv : ValidState p s) {k : Fin K}
    (hZ : queueCount s k = 0) : s.v k = 0 ∧ s.r k = 0 := by
  have := hv.2.2.2.1 k; rwa [if_pos hZ] at this

lemma valid_pos {p : Parameters K J} {s : RawState K} (hv : ValidState p s) {k : Fin K}
    (hZ : queueCount s k ≠ 0) : 0 < s.v k ∧ 0 ≤ s.r k ∧ s.r k ≤ 1 := by
  have := hv.2.2.2.1 k; rwa [if_neg hZ] at this

lemma valid_r_nonneg {p : Parameters K J} {s : RawState K} (hv : ValidState p s) (k : Fin K) :
    0 ≤ s.r k := by
  by_cases hZ : queueCount s k = 0
  · exact (valid_r_zero hv hZ).2.ge
  · exact (valid_pos hv hZ).2.1

lemma valid_u {p : Parameters K J} {s : RawState K} (hv : ValidState p s) {k : Fin K}
    (hl : 0 < p.data.lam k) : 0 < s.u k := by
  have := hv.2.2.1 k; rwa [if_pos hl] at this

lemma valid_u0 {p : Parameters K J} {s : RawState K} (hv : ValidState p s) {k : Fin K}
    (hl : ¬ 0 < p.data.lam k) : s.u k = 0 := by
  have := hv.2.2.1 k; rwa [if_neg hl] at this

lemma Z_ne_of_completed {p : Parameters K J} {s : RawState K} (hv : ValidState p s) {k : Fin K}
    {dt : ℝ} (hk : k ∈ completed s dt) : queueCount s k ≠ 0 := by
  intro hZ
  have h1 := (valid_r_zero hv hZ).2
  simp [completed] at hk; linarith [hk.1]

lemma mem_completed {s : RawState K} {dt : ℝ} {k : Fin K} :
    k ∈ completed s dt ↔ 0 < s.r k ∧ s.v k = s.r k * dt := by
  simp [completed]

lemma cumS_lt (U : Primitives K Ω) (ω : Ω) (x0 : RawState K) (k : Fin K) {p : Parameters K J}
    (hx0 : ValidState p x0) (hg : ∀ n, 0 < U.draw 1 k n ω) (m : ℕ) :
    cumulativeService U ω x0 k m < cumulativeService U ω x0 k (m+1) := by
  by_cases h0 : queueCount x0 k = 0
  · rw [cumS_step U ω x0 k m m (by simp [h0])]; linarith [hg m]
  · cases m with
    | zero =>
      rw [cumS_zero]; unfold cumulativeService; simp [h0]; exact (valid_pos hx0 h0).1
    | succ m =>
      rw [cumS_step U ω x0 k m (m+1) (by simp [h0])]; linarith [hg m]

end BQ4_TS

namespace BQ4_TS
variable {K J : ℕ} {Ω : Type}

lemma sum_routing_next (U : Primitives K Ω) (ω : Ω) (k : Fin K) (C : Finset (Fin K))
    (d : Fin K → ℕ) :
    ∑ l, routingCount U ω l k (d l + if l ∈ C then 1 else 0) =
      ∑ l, routingCount U ω l k (d l) +
        ∑ l ∈ C, if U.draw 2 l (d l) ω = ((k.val + 1 : ℕ) : ℝ) then 1 else 0 := by
  have h : (∑ l ∈ C, if U.draw 2 l (d l) ω = ((k.val + 1 : ℕ) : ℝ) then 1 else 0) =
      ∑ l, if l ∈ C then (if U.draw 2 l (d l) ω = ((k.val + 1 : ℕ) : ℝ) then 1 else 0) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : l ∈ C
  · rw [if_pos hl, if_pos hl, routing_succ]
  · rw [if_neg hl, if_neg hl]; simp

lemma step_inv (p : Parameters K J) (U : Primitives K Ω) (ω : Ω) (f : RawState K → Fin K → ℝ)
    (x0 s : RawState K) (c : Counters K) (τ dt : ℝ) (T : Fin K → ℝ)
    (hv : ValidState p s) (hdt : 0 ≤ dt) (hI : InvS p U ω x0 s c τ T) :
    InvS p U ω x0 (nextRaw p U ω f s c dt) (nextCounters p U ω s c dt) (τ + dt)
      (fun k => T k + s.r k * dt) := by
  intro k
  obtain ⟨hc, ha, he, hs, hT1, hT2, hT3⟩ := hI k
  have hZ' := cntL_nextJobs p U ω s c dt k
  rw [← qc_eq] at hZ'
  have hq' : queueCount (nextRaw p U ω f s c dt) k = cntL (nextJobs p U ω s c dt) k := rfl
  have hdep := nextCounters_departed p U ω s c dt k
  refine ⟨?_, ?_, ?_, ?_⟩
  · 
    rw [hq', hZ', hdep, nextCounters_external]
    simp_rw [nextCounters_departed]
    rw [sum_routing_next]
    unfold arrivalBatch
    by_cases hk : k ∈ completed s dt
    · have := Z_ne_of_completed hv hk
      simp only [hk, if_true]; omega
    · simp only [hk, if_false]; omega
  · intro hlam
    obtain ⟨h1, h2⟩ := ha hlam
    rw [nextCounters_external, nextRaw_u]; unfold externalDue
    by_cases hu : s.u k = dt
    · rw [if_pos ⟨hlam, hu⟩, if_pos rfl, AE_succ_succ]
      constructor <;> linarith
    · rw [if_neg (fun h => hu h.2), if_neg (by norm_num), if_pos hlam, add_zero]
      constructor <;> linarith
  · intro hlam
    rw [nextCounters_external, he hlam]; unfold externalDue; rw [if_neg (fun h => hlam h.1)]
  have hstart : StartsService s (nextJobs p U ω s c dt) dt k ↔
      (0 < cntL (nextJobs p U ω s c dt) k ∧ (queueCount s k = 0 ∨ k ∈ completed s dt)) := by
    unfold StartsService; rw [exists_iff_cntL]
  simp only [hq']
  by_cases hZ : queueCount s k = 0
  · obtain ⟨_, hr⟩ := valid_r_zero hv hZ
    have hkC : k ∉ completed s dt := fun h => Z_ne_of_completed hv h hZ
    rw [if_neg hkC, add_zero] at hdep
    rw [if_pos hZ, add_zero] at hs
    have hT := hT2 hZ
    rw [hdep, hr, zero_mul, add_zero]
    by_cases hZ'' : cntL (nextJobs p U ω s c dt) k = 0
    · have hns : ¬ StartsService s (nextJobs p U ω s c dt) dt k := by rw [hstart]; omega
      rw [nextCounters_service_nostart _ _ _ _ _ _ _ hns, if_pos hZ'']
      refine ⟨hs, hT1, fun _ => hT, fun h => absurd h (by omega)⟩
    · have hst : StartsService s (nextJobs p U ω s c dt) dt k := by
        rw [hstart]; exact ⟨Nat.pos_of_ne_zero hZ'', Or.inl hZ⟩
      rw [nextCounters_service_start _ _ _ _ _ _ _ hst, if_neg hZ'']
      refine ⟨by omega, hT1, fun h => absurd h hZ'', fun _ => ?_⟩
      rw [nextRaw_v_start _ _ _ _ _ _ _ _ hst, cumS_step U ω x0 k (c.service k) _ (by omega), hT]
      ring
  · rw [if_neg hZ] at hs
    have hT3' := hT3 (Nat.pos_of_ne_zero hZ)
    by_cases hkC : k ∈ completed s dt
    · rw [if_pos hkC] at hdep
      obtain ⟨hr, hvr⟩ := mem_completed.1 hkC
      have hTe : T k + s.r k * dt = cumulativeService U ω x0 k (c.departed k + 1) := by linarith
      rw [hdep, hTe]
      by_cases hZ'' : cntL (nextJobs p U ω s c dt) k = 0
      · have hns : ¬ StartsService s (nextJobs p U ω s c dt) dt k := by rw [hstart]; omega
        rw [nextCounters_service_nostart _ _ _ _ _ _ _ hns, if_pos hZ'']
        exact ⟨by omega, le_rfl, fun _ => rfl, fun h => absurd h (by omega)⟩
      · have hst : StartsService s (nextJobs p U ω s c dt) dt k := by
          rw [hstart]; exact ⟨Nat.pos_of_ne_zero hZ'', Or.inr hkC⟩
        rw [nextCounters_service_start _ _ _ _ _ _ _ hst, if_neg hZ'']
        refine ⟨by omega, le_rfl, fun h => absurd h hZ'', fun _ => ?_⟩
        rw [nextRaw_v_start _ _ _ _ _ _ _ _ hst, cumS_step U ω x0 k (c.service k) _ (by omega)]
        ring
    · rw [if_neg hkC, add_zero] at hdep
      have hpos : 0 < cntL (nextJobs p U ω s c dt) k := by
        rw [hZ', if_neg hkC]; omega
      have hns : ¬ StartsService s (nextJobs p U ω s c dt) dt k := by
        rw [hstart]; rintro ⟨_, h | h⟩ <;> contradiction
      have hr0 := (valid_pos hv hZ).2.1
      rw [hdep, nextCounters_service_nostart _ _ _ _ _ _ _ hns,
        if_neg (show cntL (nextJobs p U ω s c dt) k ≠ 0 by omega)]
      refine ⟨hs, by nlinarith, fun h => absurd h (by omega), fun _ => ?_⟩
      rw [nextRaw_v_cont _ _ _ _ _ _ _ _ hpos hns, hT3']; ring

end BQ4_TS

namespace BQ4_TS
variable {K J : ℕ} {Ω : Type}

noncomputable def tau (e : EventTrace K) (n : ℕ) : ℝ := (e.time n).toReal

noncomputable def Tsum (e : EventTrace K) (n : ℕ) (k : Fin K) : ℝ :=
  ∑ i ∈ Finset.range n, (e.state i).r k * (tau e (i+1) - tau e i)

lemma inv_zero (p : Parameters K J) (U : Primitives K Ω) (ω : Ω) (x0 : RawState K) :
    InvS p U ω x0 x0 ⟨(fun _ => 0), (fun _ => 0), (fun _ => 0)⟩ 0 (fun _ => 0) := by
  intro k
  simp only [routing_zero, Finset.sum_const_zero, add_zero, AE_zero, cumS_zero, zero_add,
    sub_zero, AE_one, le_refl, true_and, implies_true, and_true]
  intro h
  unfold cumulativeService; rw [if_neg (by omega)]; simp

lemma exists_pos_le (F : Finset ℝ) (hF : ∀ d ∈ F, 0 < d) : ∃ ε > 0, ∀ d ∈ F, ε ≤ d := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a F ha ih =>
    obtain ⟨ε, hε, h⟩ := ih (fun d hd => hF d (Finset.mem_insert_of_mem hd))
    refine ⟨min a ε, lt_min (hF a (Finset.mem_insert_self _ _)) hε, ?_⟩
    intro d hd
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (h d hd)

lemma nextEvent_pos {p : Parameters K J} {x : RawState K} (hv : ValidState p x) :
    0 < nextEvent p x := by
  classical
  let F : Finset ℝ := ((Finset.univ.filter fun k => 0 < p.data.lam k).image x.u) ∪
    ((Finset.univ.filter fun k => 0 < x.r k).image fun k => x.v k / x.r k)
  have hF : ∀ d ∈ F, 0 < d := by
    intro d hd
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hd
    rcases hd with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact valid_u hv hk
    · have hZ : queueCount x k ≠ 0 := fun hZ => by
        have := (valid_r_zero hv hZ).2; linarith
      exact div_pos (valid_pos hv hZ).1 hk
  obtain ⟨ε, hε, h⟩ := exists_pos_le F hF
  have : ENNReal.ofReal ε ≤ nextEvent p x := by
    unfold nextEvent
    refine le_iInf₂ fun d hd => ENNReal.ofReal_le_ofReal (h d ?_)
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rcases hd with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr ⟨k, hk, rfl⟩
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 hε) this

section trace
variable {p : Parameters K J} {U : Primitives K Ω} {ω : Ω} {f : RawState K → Fin K → ℝ}
  {x0 : RawState K} {q : ℝ≥0 → RawState K} {e : EventTrace K}

lemma time_ne_top_of_succ (hR : RealizesTrace p U ω f x0 q e) {n : ℕ}
    (h : e.time (n+1) ≠ ⊤) : e.time n ≠ ⊤ := by
  rw [hR.2.2.2.2.1 n] at h; exact (ENNReal.add_ne_top.1 h).1

lemma tau_succ (hR : RealizesTrace p U ω f x0 q e) {n : ℕ} (h : e.time (n+1) ≠ ⊤) :
    tau e (n+1) = tau e n + (nextEvent p (e.state n)).toReal := by
  unfold tau; rw [hR.2.2.2.2.1 n] at h ⊢
  exact ENNReal.toReal_add (ENNReal.add_ne_top.1 h).1 (ENNReal.add_ne_top.1 h).2

lemma tau_le_succ (hR : RealizesTrace p U ω f x0 q e) {n : ℕ} (h : e.time (n+1) ≠ ⊤) :
    tau e n ≤ tau e (n+1) := by
  rw [tau_succ hR h]; linarith [ENNReal.toReal_nonneg (a := nextEvent p (e.state n))]

lemma trace_inv (hR : RealizesTrace p U ω f x0 q e) :
    ∀ n, e.time n ≠ ⊤ → InvS p U ω x0 (e.state n) (e.counters n) (tau e n) (Tsum e n) := by
  obtain ⟨h0, hs0, hc0, hlim, hstep, hvalid, htrans, hq⟩ := hR
  intro n
  induction n with
  | zero =>
    intro _
    have ht : tau e 0 = 0 := by simp [tau, h0]
    have hT : Tsum e 0 = fun _ => 0 := by funext k; simp [Tsum]
    rw [hs0, hc0, ht, hT]; exact inv_zero p U ω x0
  | succ n ih =>
    intro h
    have hn := time_ne_top_of_succ ⟨h0, hs0, hc0, hlim, hstep, hvalid, htrans, hq⟩ h
    have htau := tau_succ ⟨h0, hs0, hc0, hlim, hstep, hvalid, htrans, hq⟩ h
    obtain ⟨hs, hc⟩ := htrans n h
    have hT : Tsum e (n+1) = fun k => Tsum e n k +
        (e.state n).r k * (nextEvent p (e.state n)).toReal := by
      funext k; simp only [Tsum, Finset.sum_range_succ, htau]; ring
    rw [hs, hc, htau, hT]
    exact step_inv p U ω f x0 _ _ _ _ _ (hvalid n hn) ENNReal.toReal_nonneg (ih hn)

lemma eventIndex_spec (hR : RealizesTrace p U ω f x0 q e) (t : ℝ) :
    e.time (eventIndex e t) ≤ ENNReal.ofReal t ∧
      ENNReal.ofReal t < e.time (eventIndex e t + 1) := by
  have hne : {n | ENNReal.ofReal t < e.time (n+1)}.Nonempty := by
    obtain ⟨N, hN⟩ := (hR.2.2.2.1.eventually
      (eventually_gt_nhds (ENNReal.ofReal_lt_top (r := t)))).exists_forall_of_atTop
    exact ⟨N, hN (N+1) (Nat.le_succ N)⟩
  refine ⟨?_, Nat.sInf_mem hne⟩
  unfold eventIndex
  rcases Nat.eq_zero_or_pos (sInf {n | ENNReal.ofReal t < e.time (n+1)}) with h | h
  · rw [h, hR.1]; exact bot_le
  · obtain ⟨m, hm⟩ : ∃ m, sInf {n | ENNReal.ofReal t < e.time (n+1)} = m + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    have := Nat.notMem_of_lt_sInf (s := {n | ENNReal.ofReal t < e.time (n+1)}) (m := m)
      (by omega)
    rw [hm]; simpa using this

lemma q_eq_advance (hR : RealizesTrace p U ω f x0 q e) (n : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (h1 : e.time n ≤ ENNReal.ofReal s) (h2 : ENNReal.ofReal s < e.time (n+1)) :
    q (Real.toNNReal s) = advance p (e.state n) (s - tau e n) := by
  have := hR.2.2.2.2.2.2.2 (Real.toNNReal s) n h1 h2
  rw [this, Real.coe_toNNReal _ hs]; rfl

lemma integral_tau (hR : RealizesTrace p U ω f x0 q e) (k : Fin K) :
    ∀ n, e.time n ≠ ⊤ →
      IntervalIntegrable (fun s => (q (Real.toNNReal s)).r k) volume 0 (tau e n) ∧
      ∫ s in (0:ℝ)..tau e n, (q (Real.toNNReal s)).r k = Tsum e n k := by
  intro n
  induction n with
  | zero =>
    intro _
    have ht : tau e 0 = 0 := by simp [tau, hR.1]
    rw [ht]; exact ⟨IntervalIntegrable.refl, by simp [Tsum]⟩
  | succ n ih =>
    intro h
    have hn := time_ne_top_of_succ hR h
    obtain ⟨hi, hint⟩ := ih hn
    have hle := tau_le_succ hR h
    have h0 : 0 ≤ tau e n := ENNReal.toReal_nonneg
    have heq : EqOn (fun _ => (e.state n).r k) (fun s => (q (Real.toNNReal s)).r k)
        (Ioo (tau e n) (tau e (n+1))) := by
      intro s hs
      have hs0 : 0 ≤ s := h0.trans hs.1.le
      simp only
      rw [q_eq_advance hR n s hs0 ((ENNReal.le_ofReal_iff_toReal_le hn hs0).2 hs.1.le)
        ((ENNReal.ofReal_lt_iff_lt_toReal hs0 h).2 hs.2)]
      rfl
    have hi2 : IntervalIntegrable (fun s => (q (Real.toNNReal s)).r k) volume
        (tau e n) (tau e (n+1)) :=
      (intervalIntegrable_const (c := (e.state n).r k)).congr_uIoo (by rwa [uIoo_of_le hle])
    refine ⟨hi.trans hi2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi hi2, hint,
      ← intervalIntegral.integral_congr_Ioo_of_le hle heq, intervalIntegral.integral_const]
    simp only [Tsum, Finset.sum_range_succ, smul_eq_mul]; ring

lemma integral_t (hR : RealizesTrace p U ω f x0 q e) (k : Fin K) (t : ℝ) (ht : 0 ≤ t) :
    ∫ s in (0:ℝ)..t, (q (Real.toNNReal s)).r k =
      Tsum e (eventIndex e t) k + (e.state (eventIndex e t)).r k * (t - tau e (eventIndex e t)) := by
  obtain ⟨h1, h2⟩ := eventIndex_spec hR t
  set n := eventIndex e t
  have hn : e.time n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  obtain ⟨hi, hint⟩ := integral_tau hR k n hn
  have hle : tau e n ≤ t := (ENNReal.le_ofReal_iff_toReal_le hn ht).1 h1
  have h0 : 0 ≤ tau e n := ENNReal.toReal_nonneg
  have heq : EqOn (fun _ => (e.state n).r k) (fun s => (q (Real.toNNReal s)).r k)
      (Ioo (tau e n) t) := by
    intro s hs
    have hs0 : 0 ≤ s := h0.trans hs.1.le
    simp only
    rw [q_eq_advance hR n s hs0 ((ENNReal.le_ofReal_iff_toReal_le hn hs0).2 hs.1.le)
      (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2.le) h2)]
    rfl
  have hi2 : IntervalIntegrable (fun s => (q (Real.toNNReal s)).r k) volume (tau e n) t :=
    (intervalIntegrable_const (c := (e.state n).r k)).congr_uIoo (by rwa [uIoo_of_le hle])
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hi2, hint,
    ← intervalIntegral.integral_congr_Ioo_of_le hle heq, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

end trace

end BQ4_TS

namespace BQ4_TS
variable {K J : ℕ} {Ω : Type}

lemma qc_advance (p : Parameters K J) (s : RawState K) (d : ℝ) (k : Fin K) :
    queueCount (advance p s d) k = queueCount s k := by
  show cntL (s.jobs.map fun q => (q.1, q.2 + d)) k = cntL s.jobs k
  exact cntL_map_age _ _ _

lemma advance_zero {p : Parameters K J} {x : RawState K} (hv : ValidState p x) :
    advance p x 0 = x := by
  obtain ⟨jobs, u, v, r⟩ := x
  simp only [advance, add_zero, mul_zero, sub_zero, RawState.mk.injEq, true_and, and_true]
  constructor
  · conv_rhs => rw [← List.map_id jobs]
    rfl
  · funext k
    split_ifs with h
    · rfl
    · exact (valid_u0 hv h).symm

section trace
variable {p : Parameters K J} {U : Primitives K Ω} {ω : Ω} {f : RawState K → Fin K → ℝ}
  {x0 : RawState K} {q : ℝ≥0 → RawState K} {e : EventTrace K}

theorem generic (hR : RealizesTrace p U ω f x0 q e) (hx0 : ValidState p x0)
    (hqv : ∀ t, ValidState p (q t)) (hg : ∀ k n, 0 < U.draw 1 k n ω) :
    q (Real.toNNReal 0) = x0 ∧
    ∀ t : ℝ, 0 ≤ t → ∀ k : Fin K,
    ((queueCount (q (Real.toNNReal t)) k : ℝ) =
        (queueCount x0 k : ℝ) + ((e.counters (eventIndex e t)).external k : ℝ) +
        (∑ l, (routingCount U ω l k ((e.counters (eventIndex e t)).departed l) : ℝ)) -
        ((e.counters (eventIndex e t)).departed k : ℝ)) ∧
    (0 < p.data.lam k →
      arrivalEpoch U ω x0 k ((e.counters (eventIndex e t)).external k) ≤ t ∧
      t < arrivalEpoch U ω x0 k ((e.counters (eventIndex e t)).external k + 1) ∧
      (q (Real.toNNReal t)).u k =
        arrivalEpoch U ω x0 k ((e.counters (eventIndex e t)).external k + 1) - t) ∧
    (¬ 0 < p.data.lam k → (e.counters (eventIndex e t)).external k = 0) ∧
    (cumulativeService U ω x0 k ((e.counters (eventIndex e t)).departed k) ≤
        ∫ s in (0:ℝ)..t, (q (Real.toNNReal s)).r k ∧
      ∫ s in (0:ℝ)..t, (q (Real.toNNReal s)).r k <
        cumulativeService U ω x0 k ((e.counters (eventIndex e t)).departed k + 1)) ∧
    (queueCount (q (Real.toNNReal t)) k = 0 →
      ∫ s in (0:ℝ)..t, (q (Real.toNNReal s)).r k =
        cumulativeService U ω x0 k ((e.counters (eventIndex e t)).departed k)) ∧
    (0 < queueCount (q (Real.toNNReal t)) k →
      (q (Real.toNNReal t)).v k =
        cumulativeService U ω x0 k ((e.counters (eventIndex e t)).departed k + 1) -
          ∫ s in (0:ℝ)..t, (q (Real.toNNReal s)).r k) := by
  constructor
  · have h1 : e.time 0 ≤ ENNReal.ofReal 0 := by rw [hR.1]; exact bot_le
    have h2 : ENNReal.ofReal 0 < e.time (0+1) := by
      rw [hR.2.2.2.2.1 0, hR.1, hR.2.1, zero_add, ENNReal.ofReal_zero]
      exact nextEvent_pos hx0
    rw [q_eq_advance hR 0 0 le_rfl h1 h2, hR.2.1]
    have : tau e 0 = 0 := by simp [tau, hR.1]
    rw [this, sub_zero, advance_zero hx0]
  intro t ht k
  obtain ⟨h1, h2⟩ := eventIndex_spec hR t
  have hint := integral_t hR k t ht
  set n := eventIndex e t
  have hn : e.time n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  have hle : tau e n ≤ t := (ENNReal.le_ofReal_iff_toReal_le hn ht).1 h1
  have hqt := q_eq_advance hR n t ht h1 h2
  have hvt := hqv (Real.toNNReal t)
  rw [hqt] at hvt ⊢
  rw [hint, qc_advance]
  have hvn := hR.2.2.2.2.2.1 n hn
  obtain ⟨hc, ha, he, hs, hT1, hT2, hT3⟩ := trace_inv hR n hn k
  have hr0 := valid_r_nonneg hvn k
  set c := e.counters n
  set s := e.state n
  refine ⟨?_, ?_, he, ?_, ?_, ?_⟩
  · have := congrArg (Nat.cast : ℕ → ℝ) hc
    push_cast at this; linarith
  · intro hlam
    obtain ⟨ha1, ha2⟩ := ha hlam
    have hu := valid_u hvt hlam
    have hu' : (advance p s (t - tau e n)).u k = s.u k - (t - tau e n) := by
      simp only [advance, if_pos hlam]
    rw [hu'] at hu ⊢
    refine ⟨ha1.trans hle, by linarith, by linarith⟩
  · by_cases hZ : queueCount s k = 0
    · have hr := (valid_r_zero hvn hZ).2
      rw [hr, zero_mul, add_zero, hT2 hZ]
      exact ⟨le_rfl, cumS_lt U ω x0 k hx0 (hg k) _⟩
    · have hv' := (valid_pos hvt (by rwa [qc_advance])).1
      have hvv : (advance p s (t - tau e n)).v k = s.v k - s.r k * (t - tau e n) := rfl
      rw [hvv, hT3 (Nat.pos_of_ne_zero hZ)] at hv'
      constructor
      · nlinarith
      · linarith
  · intro hZ
    have hr := (valid_r_zero hvn hZ).2
    rw [hr, zero_mul, add_zero, hT2 hZ]
  · intro hZ
    have hvv : (advance p s (t - tau e n)).v k = s.v k - s.r k * (t - tau e n) := rfl
    rw [hvv, hT3 hZ]; ring

end trace
end BQ4_TS

theorem solution {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω) :
    ∀ ω, GoodPrimitives N.parameters N.primitives ω → ∀ x : S, QNEquations N x ω := by
  intro ω hω x
  have hR := N.dynamics ω hω x
  have := BQ4_TS.generic hR (N.coordinates x).property
    (fun t => (N.coordinates (N.process.path x t ω)).property) hω.2.1
  exact this
