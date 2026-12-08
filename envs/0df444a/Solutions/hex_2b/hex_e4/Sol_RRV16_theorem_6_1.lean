-- Prove2me | solution 1 for RRV16.theorem_6_1
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-08T20:12:47.057525+00:00
-- url     : https://prove2.me/submissions/ef561dff-95fd-43dc-80b8-647c18352055

import Theorems.hex_83.hex_f6.Thm_RRV16_lemma_6_3
import Definitions.hex_43.hex_83.Def_RRV16_Interaction
import Definitions.hex_58.hex_5f.Def_RRV16_Bounds

open RRV16 MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal

-- Use a margin in the crossing probability before applying odometer validity.
private theorem rrv_cross61 :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (bits : Fin n → Ω → Bool), (∀ i, Measurable (bits i)) → iIndepFun bits P →
          (∀ i, P.real {ω | bits i ω = true} =
            Real.exp (1 / (n : ℝ)) / (1 + Real.exp (1 / (n : ℝ)))) →
          δ < P.real {ω | ∃ j : Fin n,
            ((j.val : ℝ) + 1) * rrDrift (1 / (n : ℝ)) +
              (c / n) * Real.sqrt (((j.val : ℝ) + 1) * Real.log (Real.log n / δ)) ≤
              (1 / (n : ℝ)) * ∑ i : Fin n, if i ≤ j then (if bits i ω then (1 : ℝ) else -1) else 0} := by
  classical
  obtain ⟨C, η, hC, hη, hη1, hcross⟩ := lemma_6_3
  refine ⟨η / 4, by positivity, ?_⟩
  intro δ hδ hδη
  obtain ⟨N, hN, hNcross⟩ := hcross (2*δ) (by positivity) (by linarith)
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)
  refine ⟨C/4, by positivity, max N K, ?_⟩
  intro n hn Ω _ P _ bits hmeas hind hb
  have hNn : N ≤ n := (le_max_left ..).trans hn
  have hn3 : 3 ≤ n := hN.trans hNn
  have hn3' : (3:ℝ) ≤ n := by exact_mod_cast hn3
  have hn' : (0:ℝ) < n := by linarith
  have hln : 1 ≤ Real.log (n:ℝ) := hK n ((le_max_right ..).trans hn)
  let e := Real.exp (1/(n:ℝ))
  let m := (e-1)/(e+1)
  let σ := Real.sqrt (1-m^2)
  let L := Real.log (Real.log (n:ℝ)/(2*δ))
  have hlarge : (2:ℝ) ≤ Real.log (n:ℝ)/(2*δ) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hlarge
  have hL : 0 ≤ L := (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans hL2
  have hcmp : Real.log (Real.log (n:ℝ)/δ) ≤ 4*L := by
    have heq : Real.log (n:ℝ)/δ = 2*(Real.log (n:ℝ)/(2*δ)) := by ring
    rw [heq, Real.log_mul (by norm_num) (by positivity)]
    change Real.log 2 + L ≤ 4*L
    linarith
  have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
  have he : 0 < e := Real.exp_pos _
  have hm0 : 0 ≤ m := div_nonneg (by linarith) (by positivity)
  have hm : m ≤ 1/(n:ℝ) := by
    calc
      m ≤ (e-1)/e := div_le_div_of_nonneg_left (by linarith) he (by linarith)
      _ = 1 - Real.exp (-(1 / (n : ℝ))) := by
        rw [Real.exp_neg]
        change (e-1)/e = 1-e⁻¹
        field_simp
      _ ≤ _ := by linarith [Real.add_one_le_exp (-(1/(n:ℝ)))]
  have hmhalf : m ≤ 1/2 := hm.trans ((div_le_iff₀ hn').2 (by linarith))
  have hσ : 1/2 ≤ σ := Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hm0 (sub_nonneg.mpr hmhalf)])
  have hbase := hNcross n hNn P bits hmeas hind hb
  refine lt_of_lt_of_le (by linarith : δ < 2*δ) (hbase.trans (measureReal_mono ?_))
  rintro ω ⟨j, hj⟩
  refine ⟨j, ?_⟩
  let t := (j.val:ℝ)+1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let s (i : Fin n) : ℝ := if bits i ω then 1 else -1
  let S := ∑ i : Fin n, if i ≤ j then s i else 0
  change C*σ*Real.sqrt (t*L) ≤ ∑ i : Fin n, if i ≤ j then s i - m else 0 at hj
  have hcenter : (∑ i : Fin n, if i ≤ j then s i-m else 0) = S - t*m := by
    dsimp [S,t]
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_sub_distrib]
    have hI : Finset.univ.filter (fun i : Fin n => i ≤ j) = Finset.Iic j := by ext; simp
    simp [hI, Fin.card_Iic]
  rw [hcenter] at hj
  have hsqrt : Real.sqrt (t*Real.log (Real.log (n:ℝ)/δ)) ≤ 2 * Real.sqrt (t*L) := by
    calc
      _ ≤ Real.sqrt (4*(t*L)) := Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hcmp ht])
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]; norm_num
  have hterm : (C/4)*Real.sqrt (t*Real.log (Real.log (n:ℝ)/δ)) ≤ C*σ*Real.sqrt (t*L) := by
    have haux := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ hC.le)
      (Real.sqrt_nonneg (t*L))
    nlinarith [mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ C/4)]
  have hdrift : rrDrift (1/(n:ℝ)) = (1/(n:ℝ))*m := by dsimp [rrDrift,m,e]; ring
  change t * rrDrift (1/(n:ℝ)) + ((C/4)/n)*Real.sqrt (t*Real.log (Real.log (n:ℝ)/δ)) ≤ (1/(n:ℝ))*S
  rw [hdrift]
  have hsum : t*m + (C/4)*Real.sqrt (t*Real.log (Real.log (n:ℝ)/δ)) ≤ S := by linarith
  calc
    _ = (1/(n:ℝ))*(t*m + (C/4)*Real.sqrt (t*Real.log (Real.log (n:ℝ)/δ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

-- The transcript log-likelihood ratio is the sum of the conditional one-step log ratios.
private noncomputable def rrv_scoreFrom {Y : Type} (G : PureGame Y) (b : Bool)
    (h : List Y) : List Y → ℝ
  | [] => 0
  | y :: t => Real.log (((G.law b h) y).toReal / ((G.law (!b) h) y).toReal) +
      rrv_scoreFrom G b (h ++ [y]) t

private noncomputable def rrv_pathScore {Y : Type} (G : PureGame Y) (b : Bool)
    (h : List Y) : ℝ := rrv_scoreFrom G b [] h

private theorem rrv_pathScore_nil {Y : Type} (G : PureGame Y) (b : Bool) :
    rrv_pathScore G b [] = 0 := rfl

private theorem rrv_from_snoc {Y : Type} (G : PureGame Y) (b : Bool)
    (h t : List Y) (y : Y) :
    rrv_scoreFrom G b h (t ++ [y]) = rrv_scoreFrom G b h t +
      Real.log (((G.law b (h ++ t)) y).toReal / ((G.law (!b) (h ++ t)) y).toReal) := by
  induction t generalizing h with
  | nil => simp [rrv_scoreFrom]
  | cons a t ih =>
    simp only [List.cons_append, rrv_scoreFrom, ih, List.append_assoc, List.nil_append,
      add_assoc]

private theorem rrv_pathScore_snoc {Y : Type} (G : PureGame Y) (b : Bool)
    (h : List Y) (y : Y) :
    rrv_pathScore G b (h ++ [y]) = rrv_pathScore G b h +
      Real.log (((G.law b h) y).toReal / ((G.law (!b) h) y).toReal) := by
  simpa [rrv_pathScore] using rrv_from_snoc G b [] h y

private theorem rrv_law_change {Y : Type} (G : PureGame Y) (b : Bool)
    (h : List Y) (y : Y) :
    G.law b h y = ENNReal.ofReal (Real.exp
      (Real.log (((G.law b h) y).toReal / ((G.law (!b) h) y).toReal))) * G.law (!b) h y := by
  by_cases hq : G.law (!b) h y = 0
  · have hp : G.law b h y = 0 := by simpa [hq] using G.pure_dp b h y
    simp [hp, hq]
  · have hp : G.law b h y ≠ 0 := by
      intro hp
      apply hq
      simpa [hp] using G.pure_dp (!b) h y
    have hp' := ENNReal.toReal_pos hp ((G.law b h).apply_ne_top y)
    have hq' := ENNReal.toReal_pos hq ((G.law (!b) h).apply_ne_top y)
    rw [Real.exp_log (div_pos hp' hq')]
    apply (ENNReal.toReal_eq_toReal_iff' ((G.law b h).apply_ne_top y)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((G.law (!b) h).apply_ne_top y))).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_pos hp' hq').le, div_mul_cancel₀ _ hq'.ne']

private theorem rrv_run_change {Y : Type} (G : PureGame Y) (allow : List ℝ → Prop)
    (b : Bool) (k : ℕ) (h t : List Y) :
    run G allow b k h t = ENNReal.ofReal (Real.exp
      (rrv_pathScore G b t - rrv_pathScore G b h)) * run G allow (!b) k h t := by
  classical
  have hbase (h : List Y) : PMF.pure h t = ENNReal.ofReal (Real.exp
      (rrv_pathScore G b t - rrv_pathScore G b h)) * PMF.pure h t := by
    by_cases ht : t = h <;> simp [ht]
  induction k generalizing h with
  | zero => exact hbase h
  | succ k ih =>
    simp only [run]
    split
    · simp only [PMF.bind_apply]
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro y
      have hstep := rrv_law_change G b h y
      have htail := ih (h ++ [y])
      calc
        _ = _ := congrArg₂ (· * ·) hstep htail
        _ = _ := by
          rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
            rrv_pathScore_snoc]
          congr 3
          ring
    · exact hbase h

private theorem rrv_view_log_score {S Y : Type} (seed : PMF S) (G : S → PureGame Y)
    (allow : List ℝ → Prop) (b : Bool) (k : ℕ) (v : S × List Y)
    (hv : v ∈ (view seed G allow b k).support) :
    Real.log (((view seed G allow b k) v).toReal / ((view seed G allow (!b) k) v).toReal) =
      rrv_pathScore (G v.1) b v.2 := by
  classical
  let p := view seed G allow b k
  let q := view seed G allow (!b) k
  let L := rrv_pathScore (G v.1) b v.2
  have hm (c : Bool) : view seed G allow c k v = seed v.1 * run (G v.1) allow c k [] v.2 := by
    rcases v with ⟨s,t⟩
    simp only [view, PMF.bind_apply]
    rw [tsum_eq_single s]
    · simp [PMF.map_apply]
    · intro a ha
      simp [PMF.map_apply, Ne.symm ha]
  have hpq : p v = ENNReal.ofReal (Real.exp L) * q v := by
    dsimp only [p, q, L]
    rw [hm, hm, rrv_run_change (G v.1) allow b k [] v.2,
      rrv_pathScore_nil, sub_zero]
    ac_rfl
  have hp : p v ≠ 0 := (PMF.mem_support_iff _ _).mp hv
  have hq : q v ≠ 0 := fun z => hp (by simp [hpq, z])
  have hq' := ENNReal.toReal_pos hq (q.apply_ne_top v)
  change Real.log ((p v).toReal / (q v).toReal) = L
  rw [hpq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    mul_div_cancel_right₀ _ hq'.ne', Real.log_exp]

-- Identify the mass of each full word and transfer product-measure events to the first view.
private theorem rrv61_run_extends (G : PureGame Bool) (b : Bool) (k : ℕ) (h t : List Bool)
    (ht : t ∈ (run G (fun _ => True) b k h).support) : ∃ u, t = h ++ u := by
  induction k generalizing h with
  | zero =>
    have heq : t = h := (PMF.mem_support_pure_iff _ _).mp ht
    exact ⟨[], by simpa using heq⟩
  | succ k ih =>
    simp only [run, if_true] at ht
    obtain ⟨y, _, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    obtain ⟨u, hu⟩ := ih (h ++ [y]) hy
    exact ⟨y :: u, by simpa using hu⟩

private theorem rrv61_run_word (G : PureGame Bool) (b : Bool) (n : ℕ)
    (h : List Bool) (w : Fin n → Bool) :
    run G (fun _ => True) b n h (h ++ List.ofFn w) =
      ∏ i : Fin n, G.law b (h ++ (List.ofFn w).take i.val) (w i) := by
  classical
  induction n generalizing h with
  | zero => simp [run]
  | succ n ih =>
    let y := w 0
    let u : Fin n → Bool := fun i => w i.succ
    have hword : List.ofFn w = y :: List.ofFn u := List.ofFn_succ
    rw [run]
    simp only [if_true, PMF.bind_apply]
    rw [tsum_eq_single y]
    · rw [hword, Fin.prod_univ_succ]
      have he : h ++ y :: List.ofFn u = (h ++ [y]) ++ List.ofFn u := by simp
      rw [he, ih]
      simp only [List.append_assoc, List.singleton_append, Fin.val_zero, List.take_zero,
        List.append_nil, Fin.val_succ, List.take_succ_cons]
      rfl
    · intro z hz
      have hzero : run G (fun _ => True) b n (h ++ [z]) (h ++ List.ofFn w) = 0 := by
        apply (PMF.apply_eq_zero_iff _ _).mpr
        intro ht
        obtain ⟨l,hl⟩ := rrv61_run_extends G b n (h ++ [z]) (h ++ List.ofFn w) ht
        rw [hword, List.append_assoc] at hl
        have he : y :: List.ofFn u = z :: l := List.append_cancel_left hl
        exact hz (List.cons.inj he).1.symm
      rw [hzero, mul_zero]

private theorem rrv61_view_word (G : PureGame Bool) (b : Bool) (n : ℕ) (w : Fin n → Bool) :
    view (PMF.pure ()) (fun _ : Unit => G) (fun _ => True) b n ((), List.ofFn w) =
      ∏ i : Fin n, G.law b ((List.ofFn w).take i.val) (w i) := by
  classical
  rw [view, PMF.pure_bind]
  rw [PMF.map_apply, tsum_eq_single (List.ofFn w)]
  · simpa using rrv61_run_word G b n [] w
  · intro l hl
    simp [Ne.symm hl]

private theorem rrv61_product_event_le_view (G : PureGame Bool) (p : PMF Bool)
    (hc : ∀ h, G.law false h = p) (n : ℕ) (E : Set (Fin n → Bool))
    (B : Set (Unit × List Bool)) (h : ∀ w ∈ E, ((), List.ofFn w) ∈ B) :
    (Measure.pi (fun _ : Fin n => p.toMeasure)) E ≤
      (view (PMF.pure ()) (fun _ : Unit => G) (fun _ => True) false n).toOuterMeasure B := by
  classical
  let f : (Fin n → Bool) ↪ Unit × List Bool :=
    ⟨fun w => ((), List.ofFn w), fun _ _ h => List.ofFn_injective (congrArg Prod.snd h)⟩
  let F := Finset.univ.filter (· ∈ E)
  let μ := Measure.pi (fun _ : Fin n => p.toMeasure)
  let v := view (PMF.pure ()) (fun _ : Unit => G) (fun _ => True) false n
  have hF : (F : Set (Fin n → Bool)) = E := by ext; simp [F]
  have hm (w : Fin n → Bool) : μ {w} = v (f w) := by
    change Measure.pi _ {w} = view _ _ _ _ _ ((), List.ofFn w)
    rw [Measure.pi_singleton, rrv61_view_word]
    exact Finset.prod_congr rfl (fun i _ => by
      rw [hc, p.toMeasure_apply_singleton (w i) (measurableSet_singleton _)])
  change μ E ≤ v.toOuterMeasure B
  calc
    μ E = ∑ w ∈ F, μ {w} := by rw [sum_measure_singleton, hF]
    _ = ∑ w ∈ F.map f, v w := by rw [Finset.sum_map]; exact Finset.sum_congr rfl (fun w _ => hm w)
    _ = v.toOuterMeasure (F.map f : Finset _) := (v.toOuterMeasure_apply_finset _).symm
    _ ≤ _ := by
      apply v.toOuterMeasure.mono
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
      exact h w (Finset.mem_filter.mp hw).2

-- Use randomized response until a prefix crosses. Afterwards both worlds use the same coin.
private noncomputable def rrv61weight (x : ℝ) (rev b : Bool) : ℝ :=
  (if b = rev then 1 else Real.exp x) / (1 + Real.exp x)

private theorem rrv61weight_pos (x : ℝ) (rev b : Bool) : 0 < rrv61weight x rev b := by
  unfold rrv61weight
  split <;> positivity

private noncomputable def rrv61coin (x : ℝ) (rev : Bool) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (rrv61weight x rev b)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (rrv61weight_pos _ _ _).le (rrv61weight_pos _ _ _).le]
    rw [← ENNReal.ofReal_one]
    congr 1
    have hD : 1 + Real.exp x ≠ 0 := by positivity
    cases rev <;> simp [rrv61weight] <;> field_simp
    all_goals ring)

private theorem rrv61coin_pos (x : ℝ) (rev b : Bool) : 0 < rrv61coin x rev b :=
  ENNReal.ofReal_pos.mpr (rrv61weight_pos x rev b)

private theorem rrv61coin_real (x : ℝ) (rev b : Bool) :
    (rrv61coin x rev b).toReal = rrv61weight x rev b :=
  ENNReal.toReal_ofReal (rrv61weight_pos _ _ _).le

private theorem rrv61coin_true (x : ℝ) :
    (rrv61coin x false true).toReal = Real.exp x / (1+Real.exp x) := by
  simp [rrv61coin_real, rrv61weight]

private theorem rrv61coin_dp (x : ℝ) (hx : 0 ≤ x) (rev b : Bool) :
    rrv61coin x rev b ≤ ENNReal.ofReal (Real.exp x) * rrv61coin x (!rev) b := by
  change ENNReal.ofReal _ ≤ ENNReal.ofReal _ * ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul (Real.exp_pos x).le]
  apply ENNReal.ofReal_le_ofReal
  have he := Real.one_le_exp hx
  have hden : 0 < 1 + Real.exp x := by positivity
  cases rev <;> cases b <;> simp only [rrv61weight, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, Bool.true_eq_false, if_false, if_true] <;>
    rw [← mul_div_assoc] <;> apply div_le_div_of_nonneg_right _ hden.le <;> nlinarith

private def rrv61live (hit : List Bool → Prop) (h : List Bool) : Prop :=
  ∀ s, 1 ≤ s → s ≤ h.length → ¬hit (h.take s)

private noncomputable def rrv61game (x : ℝ) (hx : 0 ≤ x) (hit : List Bool → Prop) : PureGame Bool := by
  classical
  exact {
    eps := fun h => if rrv61live hit h then x else 0
    eps_nonneg := fun h => by split <;> simp_all
    law := fun b h => if rrv61live hit h then rrv61coin x b else rrv61coin x false
    pure_dp := fun b h y => by
      by_cases hl : rrv61live hit h
      · simpa [hl] using rrv61coin_dp x hx b y
      · simp [hl] }

private theorem rrv61game_false (x : ℝ) (hx : 0 ≤ x) (hit : List Bool → Prop) (h : List Bool) :
    (rrv61game x hx hit).law false h = rrv61coin x false := by
  classical
  simp [rrv61game]

open Classical in
private theorem rrv61game_score (x : ℝ) (hx : 0 ≤ x) (hit : List Bool → Prop) (h : List Bool)
    (b : Bool) :
    Real.log ((((rrv61game x hx hit).law false h) b).toReal /
      (((rrv61game x hx hit).law true h) b).toReal) =
      if rrv61live hit h then x * (if b then (1:ℝ) else -1) else 0 := by
  classical
  have he := (Real.exp_pos x).ne'
  have hD : 1 + Real.exp x ≠ 0 := by positivity
  by_cases hl : rrv61live hit h
  · have ratio : (((rrv61game x hx hit).law false h) b).toReal /
          (((rrv61game x hx hit).law true h) b).toReal = (if b then Real.exp x else Real.exp (-x)) := by
        cases b <;> simp [rrv61game, hl, rrv61coin_real, rrv61weight, Real.exp_neg] <;> field_simp
    rw [ratio, if_pos hl]
    cases b <;> simp
  · simp [rrv61game, hl, rrv61coin_real, (rrv61weight_pos _ _ _).ne']

-- Identify the schedule and the signed loss at the first crossing.
private theorem rrv61schedule_snoc {Y : Type} (G : PureGame Y) (h : List Y) (y : Y) :
    schedule G (h ++ [y]) = schedule G h ++ [G.eps h] := by
  unfold schedule
  rw [List.length_append]
  simp only [List.length_singleton, List.range_succ, List.map_append, List.map_singleton,
    List.take_append_of_le_length (le_refl h.length), List.take_length]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.take_append_of_le_length (Nat.le_of_lt (List.mem_range.mp hi))]

private theorem rrv61_first_hit (x : ℝ) (hx : 0 ≤ x) (hit : List Bool → Prop)
    (h : List Bool) (t : ℕ) (ht : 1 ≤ t) (htn : t ≤ h.length) (hhit : hit (h.take t))
    (hmin : ∀ s, 1 ≤ s → s < t → ¬hit (h.take s)) :
    schedule (rrv61game x hx hit) h = List.replicate t x ++ List.replicate (h.length-t) 0 ∧
    rrv_pathScore (rrv61game x hx hit) false h =
      x * ((h.take t).map (fun b : Bool => if b then (1:ℝ) else -1)).sum := by
  classical
  let G := rrv61game x hx hit
  let sign (b : Bool) : ℝ := if b then 1 else -1
  have active (s : ℕ) (hs : s ≤ h.length) : rrv61live hit (h.take s) ↔ s < t := by
    constructor
    · intro ok
      by_contra! bad
      have hh := ok t ht (by simpa [List.length_take, Nat.min_eq_left hs] using bad)
      exact hh (by simpa [List.take_take, Nat.min_eq_left bad] using hhit)
    · intro hst k hk hks
      have hks' : k ≤ s := by simpa [List.length_take, Nat.min_eq_left hs] using hks
      simpa [List.take_take, Nat.min_eq_left hks'] using hmin k hk (lt_of_le_of_lt hks' hst)
  have prefix_claim (s : ℕ) (hs : s ≤ h.length) :
      schedule G (h.take s) = List.replicate (min s t) x ++ List.replicate (s-t) 0 ∧
      rrv_pathScore G false (h.take s) = x * ((h.take (min s t)).map sign).sum := by
    induction s with
    | zero => simp [schedule, rrv_pathScore_nil]
    | succ s ih =>
      have hs' : s < h.length := by omega
      obtain ⟨ih₁, ih₂⟩ := ih hs'.le
      rw [List.take_succ_eq_append_getElem hs', rrv61schedule_snoc, rrv_pathScore_snoc, ih₁, ih₂]
      change _ ∧ _ + Real.log ((((rrv61game x hx hit).law false (h.take s)) h[s]).toReal /
        (((rrv61game x hx hit).law true (h.take s)) h[s]).toReal) = _
      rw [rrv61game_score]
      by_cases hst : s < t
      · have hl := (active s hs'.le).2 hst
        have hst' : s+1 ≤ t := by omega
        have hx' : G.eps (h.take s) = x := by simp [G, rrv61game, hl]
        rw [hx', if_pos hl, Nat.min_eq_left hst.le, Nat.min_eq_left hst',
          Nat.sub_eq_zero_of_le hst.le, Nat.sub_eq_zero_of_le hst', List.replicate_zero,
          List.append_nil, List.append_nil, List.replicate_succ', List.take_succ_eq_append_getElem hs']
        simp only [List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton, sign, mul_add, and_self]
      · have hts : t ≤ s := by omega
        have hl : ¬rrv61live hit (h.take s) := fun hh => hst ((active s hs'.le).1 hh)
        have hx' : G.eps (h.take s) = 0 := by simp [G, rrv61game, hl]
        rw [hx', if_neg hl, Nat.min_eq_right hts, Nat.min_eq_right (by omega : t ≤ s+1)]
        have hsub : s+1-t = (s-t)+1 := by omega
        rw [hsub, List.replicate_succ']
        simp [List.append_assoc]
  simpa [G, sign, Nat.min_eq_right htn] using prefix_claim h.length le_rfl

-- Relate finite sums to the prefixes observed by the game and select the first crossing.
private theorem rrv61_prefix_sum {n : ℕ} (w : Fin n → Bool) (j : Fin n) :
    (((List.ofFn w).take (j.val + 1)).map (fun b : Bool => if b then (1 : ℝ) else -1)).sum =
      ∑ i : Fin n, if i ≤ j then (if w i then (1 : ℝ) else -1) else 0 := by
  rw [List.map_take, List.map_ofFn, List.sum_take_ofFn, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  change (if i.val < j.val + 1 then (if w i then (1 : ℝ) else -1) else 0) =
    (if i.val ≤ j.val then (if w i then (1 : ℝ) else -1) else 0)
  by_cases hi : i.val ≤ j.val
  · simp only [if_pos hi, if_pos (Nat.lt_succ_of_le hi)]
  · simp only [if_neg hi, if_neg (show ¬i.val < j.val + 1 by omega)]

private theorem rrv61_product_true {n : ℕ} (coin : PMF Bool) (i : Fin n) :
    (Measure.pi (fun _ : Fin n => coin.toMeasure)).real {w | w i = true} =
      (coin true).toReal := by
  let μ := fun _ : Fin n => coin.toMeasure
  have hp := measurePreserving_eval μ i
  change (Measure.pi μ (Function.eval i ⁻¹' {true})).toReal = _
  rw [hp.measure_preimage (measurableSet_singleton true).nullMeasurableSet,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private theorem rrv61_first {h : List Bool} (hit : List Bool → Prop)
    (hex : ∃ t : ℕ, 1 ≤ t ∧ t ≤ h.length ∧ hit (h.take t)) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ h.length ∧ hit (h.take t) ∧
      ∀ s, 1 ≤ s → s < t → ¬hit (h.take s) := by
  classical
  let t := Nat.find hex
  obtain ⟨ht, hth, hh⟩ := Nat.find_spec hex
  refine ⟨t, ht, hth, hh, ?_⟩
  intro s hs hst hhit
  exact (Nat.find_min hex hst) ⟨hs, (le_of_lt hst).trans hth, hhit⟩

-- A uniformly smaller odometer would fail on every crossing word.
theorem solution :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ O : ℕ → List ℝ → WithTop ℝ,
        (∀ n, IsOdometer n δ (O n)) →
        ∀ N : ℕ, ∃ n ≥ max N 3, ∃ t : ℕ, 1 ≤ t ∧ t ≤ n ∧
          ((t * rrDrift (1 / (n : ℝ)) +
            (c / n) * Real.sqrt (t * Real.log (Real.log n / δ)) : ℝ) : WithTop ℝ) ≤
            O n (stoppedSchedule n t) := by
  classical
  obtain ⟨δ₀, hδ₀, cross⟩ := rrv_cross61
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ hsmall
  obtain ⟨c, hc, N₀, hcros⟩ := cross δ hδ hsmall
  refine ⟨c, hc, ?_⟩
  intro O hO N
  let n := max (max N 3) N₀
  refine ⟨n, le_max_left .., ?_⟩
  let x : ℝ := 1 / (n : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  let bound (t : ℕ) : ℝ :=
    t * rrDrift x + (c / n) * Real.sqrt (t * Real.log (Real.log n / δ))
  let hit (h : List Bool) : Prop :=
    bound h.length ≤ x * (h.map (fun b : Bool => if b then (1 : ℝ) else -1)).sum
  let G := rrv61game x hx hit
  let coin := rrv61coin x false
  let P := Measure.pi (fun _ : Fin n => coin.toMeasure)
  let E := {w : Fin n → Bool | ∃ j : Fin n,
    ((j.val : ℝ) + 1) * rrDrift x + (c / n) *
      Real.sqrt (((j.val : ℝ) + 1) * Real.log (Real.log n / δ)) ≤
      x * ∑ i : Fin n, if i ≤ j then (if w i then (1 : ℝ) else -1) else 0}
  have hE : δ < P.real E := by
    apply hcros n (le_max_right ..) P (fun i w => w i) (fun i => measurable_pi_apply i)
    · exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
    · intro i
      exact (rrv61_product_true coin i).trans (rrv61coin_true x)
  let p := view (PMF.pure ()) (fun _ : Unit => G) (fun _ => True) false n
  let q := view (PMF.pure ()) (fun _ : Unit => G) (fun _ => True) true n
  let B := {v : Unit × List Bool | O n (schedule G v.2) < absLoss p q v}
  have hbudget : p.toOuterMeasure B ≤ ENNReal.ofReal δ :=
    hO n Unit Bool (PMF.pure ()) (fun _ => G)
  by_contra hnone
  have low (t : ℕ) (ht : 1 ≤ t) (htn : t ≤ n) :
      O n (stoppedSchedule n t) < (bound t : WithTop ℝ) :=
    lt_of_not_ge (fun hh => hnone ⟨t, ht, htn, hh⟩)
  have hlo := rrv61_product_event_le_view G coin (rrv61game_false x hx hit) n E B (by
    intro w hw
    let h := List.ofFn w
    have hlen : h.length = n := List.length_ofFn
    obtain ⟨j, hj⟩ := hw
    have hprefix : j.val + 1 ≤ n := j.isLt
    have hreach : hit (h.take (j.val + 1)) := by
      dsimp only [hit, bound]
      rw [List.length_take, hlen, min_eq_left hprefix, Nat.cast_add, Nat.cast_one]
      exact (le_trans hj (le_of_eq (congrArg (x * ·) (rrv61_prefix_sum w j).symm)))
    obtain ⟨t, ht, hth, hhit, hmin⟩ := rrv61_first hit
      (h := h) ⟨j.val + 1, by omega, hlen.symm ▸ hprefix, hreach⟩
    have htn : t ≤ n := hlen ▸ hth
    obtain ⟨hsched, hscore⟩ := rrv61_first_hit x hx hit h t ht hth hhit hmin
    have hs : schedule G h = stoppedSchedule n t := by simpa [G, stoppedSchedule, hlen, x] using hsched
    change bound (h.take t).length ≤ x * _ at hhit
    rw [List.length_take, min_eq_left hth] at hhit
    have hpos : p ((),h) ≠ 0 := by
      change view _ _ _ _ _ ((), List.ofFn w) ≠ 0
      rw [rrv61_view_word]
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      rw [rrv61game_false]
      exact (rrv61coin_pos _ _ _).ne'
    change O n (schedule G h) < absLoss p q ((),h)
    rw [hs]
    refine (low t ht htn).trans_le ?_
    by_cases hq : q ((),h) = 0
    · simp [absLoss, hpos, hq]
    have hlog := rrv_view_log_score (PMF.pure ()) (fun _ : Unit => G) (fun _ => True)
      false n ((),h) ((p.mem_support_iff _).2 hpos)
    change Real.log ((p ((),h)).toReal / (q ((),h)).toReal) = rrv_pathScore G false h at hlog
    have hsigned : bound t ≤ Real.log ((p ((),h)).toReal / (q ((),h)).toReal) := by
      rw [hlog, hscore]
      exact hhit
    simpa [absLoss, hpos, hq] using
      (WithTop.coe_le_coe.mpr (hsigned.trans (le_abs_self _))))
  have hPE : ENNReal.ofReal δ < P E := by
    rw [← ofReal_measureReal (measure_ne_top P E)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ.le).2 hE
  exact (not_lt_of_ge (hlo.trans hbudget)) hPE
