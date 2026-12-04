-- Prove2me | solution 1 for NodeStableProj.Main.proposition_3_7_of_countable
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:19:33.176576+00:00
-- url     : https://prove2.me/submissions/94f7818d-024e-43be-bd27-25b60be1f87a

import Mathlib
import Definitions.hex_d4.hex_54.Def_NodeStableProj_Main_Concurrent

section
open MeasureTheory ProbabilityTheory Set
open NodeStableProj.Main

namespace NodeStableProj.Dev.P37

instance : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance

lemma half_lintegral {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure P]
    (ε δ : ℝ) (hδ : 0 ≤ δ)
    (hH : ∀ O : Set Ω, MeasurableSet O → P O ≤ ENNReal.ofReal (Real.exp ε) * Q O + ENNReal.ofReal δ)
    (h : Ω → ENNReal) (hm : Measurable h)
    (h1 : ∀ x, h x ≤ 1) :
    ∫⁻ x, h x ∂P ≤ ENNReal.ofReal (Real.exp ε) * ∫⁻ x, h x ∂Q + ENNReal.ofReal δ := by
  obtain ⟨hr, hhr⟩ : ∃ hr : Ω → ℝ, hr = fun x => (h x).toReal := ⟨_, rfl⟩
  have hne : ∀ x, h x ≠ ⊤ := fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (h1 x)
  have hrh : ∀ x, ENNReal.ofReal (hr x) = h x := fun x => by
    rw [hhr]; exact ENNReal.ofReal_toReal (hne x)
  have hrm : Measurable hr := by rw [hhr]; exact hm.ennreal_toReal
  have hnn : ∀ x, 0 ≤ hr x := fun x => by rw [hhr]; exact ENNReal.toReal_nonneg
  have hle : ∀ x, hr x ≤ 1 := fun x => by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (h1 x); simpa [hhr] using this
  have e1 : ∀ μ : Measure Ω, ∫⁻ x, h x ∂μ = ∫⁻ t in Ioi (0:ℝ), μ {a | t < hr a} := by
    intro μ
    rw [← lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall hnn) hrm.aemeasurable]
    exact lintegral_congr fun x => (hrh x).symm
  rw [e1 P, e1 Q, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmeasS : ∀ t : ℝ, MeasurableSet {a | t < hr a} := fun t => measurableSet_lt measurable_const hrm
  calc ∫⁻ t in Ioi (0:ℝ), P {a | t < hr a}
      ≤ ∫⁻ t in Ioi (0:ℝ), (ENNReal.ofReal (Real.exp ε) * Q {a | t < hr a} +
          (Iio (1:ℝ)).indicator (fun _ => ENNReal.ofReal δ) t) := by
        apply lintegral_mono
        intro t
        by_cases ht : t < 1
        · simp only [indicator_of_mem (show t ∈ Iio (1:ℝ) from ht)]
          exact hH _ (hmeasS t)
        · have : {a | t < hr a} = ∅ := by
            ext a; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
            exact (hle a).trans (not_lt.mp ht)
          simp [this]
    _ = _ := by
        rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Iio)]
        congr 1
        rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
        simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
        have : Iio (1:ℝ) ∩ Ioi 0 = Ioo 0 1 := by ext; simp [and_comm]
        rw [this, Real.volume_Ioo]; simp

/-! ### Single mechanism: transcripts -/

section Single

variable {X Y : Type} (M : Mechanism X Y)

def resps (ω : ℕ → unitInterval) (xs : List X) : List Y :=
  (List.range xs.length).map fun t => M.resp ω (xs.take (t + 1))

lemma resps_snoc (ω : ℕ → unitInterval) (xs : List X) (x : X) :
    resps M ω (xs ++ [x]) = resps M ω xs ++ [M.resp ω (xs ++ [x])] := by
  unfold resps
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    rw [List.take_append_of_le_length (by omega)]
  · simp only [List.map_cons, List.map_nil]
    rw [List.take_of_length_le (by simp)]

variable (xs0 xs1 : List X) (d : X) (target : List Y)

noncomputable def adv : Adversary Unit X Y Bool where
  T := xs0.length
  query _ ys := (xs0.getD ys.length d, xs1.getD ys.length d, ())
  out _ ys := @decide (ys = target) (Classical.propDecidable _)

lemma adv_exec (b : Bool) (ωA : ℕ → unitInterval) (ωM : Unit → ℕ → unitInterval)
    (hlen : xs1.length = xs0.length) (t : ℕ) (ht : t ≤ xs0.length) :
    let h := execution (fun _ => M) (adv xs0 xs1 d target) b ωA ωM t
    h.map (fun r => (r.1, r.2.1)) = (xs0.zip xs1).take t ∧
    h.map (fun r => r.2.2.2) = resps M (ωM ()) ((if b then xs1 else xs0).take t) := by
  intro h
  induction t with
  | zero => simp [h, execution, resps]
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have ht0 : t < xs0.length := by omega
    have ht1 : t < xs1.length := by omega
    obtain ⟨h', hh'⟩ : ∃ h', h' = execution (fun _ => M) (adv xs0 xs1 d target) b ωA ωM t :=
      ⟨_, rfl⟩
    rw [← hh'] at ih1 ih2
    have hlen' : h'.length = t := by
      have := congrArg List.length ih1
      simp [hlen] at this
      omega
    have hin : (h'.filter fun r => decide (r.2.2.1 = ())).map
        (fun r => if b then r.2.1 else r.1) = (if b then xs1 else xs0).take t := by
      rw [List.filter_eq_self.2 (by simp)]
      have : (fun r : Step Unit X Y => if b then r.2.1 else r.1) =
          (fun p : X × X => if b then p.2 else p.1) ∘ (fun r => (r.1, r.2.1)) := rfl
      rw [this, ← List.map_map, ih1]
      cases b
      · simp only [Bool.false_eq_true, if_false]
        rw [List.map_take, List.map_fst_zip (by omega)]
      · simp only [if_true]
        rw [List.map_take, List.map_snd_zip (by omega)]
    have hq : (adv xs0 xs1 d target).query ωA (h'.map fun r => r.2.2.2) = (xs0[t], xs1[t], ()) := by
      simp [adv, hlen', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht0,
        List.getElem?_eq_getElem ht1]
    have he : h = h' ++ [(xs0[t], xs1[t], (), M.resp (ωM ())
        ((if b then xs1 else xs0).take t ++ [if b then xs1[t] else xs0[t]]))] := by
      simp only [h, execution]
      rw [← hh', hq]
      exact congrArg (fun l => h' ++ [(xs0[t], xs1[t], (),
        M.resp (ωM ()) (l ++ [if b then xs1[t] else xs0[t]]))]) hin
    have htk : (if b then xs1 else xs0).take t ++ [if b then xs1[t] else xs0[t]]
        = (if b then xs1 else xs0).take (t+1) := by
      cases b
      · simpa using List.take_concat_get' xs0 t ht0
      · simpa using List.take_concat_get' xs1 t ht1
    constructor
    · rw [he, List.map_append, ih1]
      have htz : t < (xs0.zip xs1).length := by simp [hlen, ht0]
      rw [← List.take_concat_get' _ t htz]
      simp
    · rw [he, List.map_append, ih2, ← htk, resps_snoc]
      simp

end Single

lemma dp_bound {X Y : Type} [Countable Y] (M : Mechanism X Y) (εt : ℝ)
    (hM : ∀ (xs : List X) (y : Y), MeasurableSet {ω | M.resp ω xs = y})
    (hDP : IsContinualDP M εt) (xs0 xs1 : List X) (d : X) (target : List Y)
    (hlen : xs1.length = xs0.length)
    (hmeas : ∀ b : Bool, MeasurableSet {ω | resps M ω (if b then xs1 else xs0) = target})
    (hcount : (xs0.zip xs1).countP (fun p => @decide (p.1 ≠ p.2) (Classical.propDecidable _)) ≤ 1)
    (b : Bool) :
    tapeLaw.real {ω | resps M ω (if b then xs1 else xs0) = target} ≤
      Real.exp εt * tapeLaw.real {ω | resps M ω (if (!b) then xs1 else xs0) = target} := by
  classical
  have hout : ∀ (b : Bool) (ω), compositionOutcome (fun _ => M) (adv xs0 xs1 d target) b ω
      = decide (resps M (ω.2 ()) (if b then xs1 else xs0) = target) := by
    intro b ω
    have := (adv_exec M xs0 xs1 d target b ω.1 ω.2 hlen xs0.length le_rfl).2
    unfold compositionOutcome
    show @decide _ (Classical.propDecidable _) = _
    have e : (if b then xs1 else xs0).take xs0.length = (if b then xs1 else xs0) := by
      apply List.take_of_length_le
      cases b <;> simp [hlen]
    rw [e] at this
    exact decide_eq_decide.2 (by rw [← this]; rfl)
  have hpre : ∀ b : Bool, compositionOutcome (fun _ => M) (adv xs0 xs1 d target) b ⁻¹' {true}
      = univ ×ˢ ((fun x : Unit → ℕ → unitInterval => x ()) ⁻¹'
          {ω | resps M ω (if b then xs1 else xs0) = target}) := by
    intro b
    ext ω
    simp [hout]
  have hm : ∀ b : Bool, Measurable (compositionOutcome (fun _ => M) (adv xs0 xs1 d target) b) := by
    intro b
    have hT : MeasurableSet (compositionOutcome (fun _ => M) (adv xs0 xs1 d target) b ⁻¹' {true}) := by
      rw [hpre]
      exact MeasurableSet.univ.prod ((measurable_pi_apply ()) (hmeas b))
    apply measurable_to_countable'
    intro z
    cases z
    · have : compositionOutcome (fun _ => M) (adv xs0 xs1 d target) b ⁻¹' {false}
          = (compositionOutcome (fun _ => M) (adv xs0 xs1 d target) b ⁻¹' {true})ᶜ := by
        ext ω; simp
      rw [this]; exact hT.compl
    · exact hT
  have hsp : IsSparseComposition (fun _ => M) (adv xs0 xs1 d target) 1 := by
    refine ⟨hm, ?_⟩
    intro b ωA ωM h
    have h1 := (adv_exec M xs0 xs1 d target b ωA ωM hlen xs0.length le_rfl).1
    have e : (xs0.zip xs1).take xs0.length = xs0.zip xs1 := by
      apply List.take_of_length_le; simp
    rw [e] at h1
    have hc : (h.filter fun r => decide (r.1 ≠ r.2.1)).length ≤ 1 := by
      rw [← h1, List.countP_map, List.countP_eq_length_filter] at hcount
      refine le_trans (le_of_eq ?_) hcount
      congr 1
      apply List.filter_congr
      intro r _
      simp [Function.comp]
    refine ⟨hc, fun j => le_trans ?_ hc⟩
    apply List.Sublist.length_le
    apply List.monotone_filter_right
    intro r hr
    simp only [decide_eq_true_eq] at hr ⊢
    exact hr.1
  have hI := hDP Bool (adv xs0 xs1 d target) hsp {true} (measurableSet_singleton _)
  have hlaw : ∀ b : Bool, compositionLaw (fun _ => M) (adv xs0 xs1 d target) b {true}
      = tapeLaw {ω | resps M ω (if b then xs1 else xs0) = target} := by
    intro b
    unfold compositionLaw
    rw [Measure.map_apply (hm b) (measurableSet_singleton _), hpre, Measure.prod_prod,
      measure_univ, one_mul]
    exact (measurePreserving_eval_infinitePi (fun _ : Unit => tapeLaw) ()).measure_preimage
      (hmeas b).nullMeasurableSet
  rw [hlaw, hlaw] at hI
  have key : tapeLaw {ω | resps M ω (if b then xs1 else xs0) = target} ≤
      ENNReal.ofReal (Real.exp εt) * tapeLaw {ω | resps M ω (if (!b) then xs1 else xs0) = target} := by
    cases b
    · simpa using hI.1
    · simpa using hI.2
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) key
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this

/-! ### Transcripts of the composition (histories newest first) -/

section Hist

variable {J X Y : Type} [DecidableEq J] (M : J → Mechanism X Y) (Q : List Y → X × X × J)

def sel (b : Bool) (q : X × X × J) : X := if b then q.2.1 else q.1

def diff (h : List Y) : Prop := (Q h).1 ≠ (Q h).2.1

def inp (b : Bool) (j : J) : List Y → List X
  | [] => []
  | _ :: h => if (Q h).2.2 = j then inp b j h ++ [sel b (Q h)] else inp b j h

def outj (j : J) : List Y → List Y
  | [] => []
  | y :: h => if (Q h).2.2 = j then outj j h ++ [y] else outj j h

open Classical in
noncomputable def nd : List Y → ℕ
  | [] => 0
  | _ :: h => nd h + if diff Q h then 1 else 0

open Classical in
noncomputable def ndj (j : J) : List Y → ℕ
  | [] => 0
  | _ :: h => ndj j h + if (Q h).2.2 = j ∧ diff Q h then 1 else 0

open Classical in
noncomputable def idx (j : J) : List Y → ℕ
  | [] => 0
  | _ :: h => if (Q h).2.2 = j ∧ diff Q h then nd Q h else idx j h

def S : List Y → Finset J
  | [] => ∅
  | _ :: h => insert (Q h).2.2 (S h)

def C (b : Bool) (j : J) (rh : List Y) : Set (ℕ → unitInterval) :=
  {ω | resps (M j) ω (inp Q b j rh) = outj Q j rh}

lemma C_nil (b : Bool) (j : J) : C M Q b j [] = univ := by
  simp [C, inp, outj, resps]

lemma C_cons_ne (b : Bool) (j : J) (y : Y) (h : List Y) (hj : (Q h).2.2 ≠ j) :
    C M Q b j (y :: h) = C M Q b j h := by
  simp [C, inp, outj, hj]

lemma C_cons_eq (b : Bool) (j : J) (y : Y) (h : List Y) (hj : (Q h).2.2 = j) :
    C M Q b j (y :: h) = C M Q b j h ∩ {ω | (M j).resp ω (inp Q b j h ++ [sel b (Q h)]) = y} := by
  ext ω
  simp only [C, inp, outj, hj, if_true, mem_setOf_eq, mem_inter_iff, resps_snoc]
  constructor
  · intro e
    have := List.append_inj' e rfl
    exact ⟨this.1, by simpa using this.2⟩
  · rintro ⟨a, b⟩; rw [a, b]

lemma C_meas (hM : ∀ (j : J) (xs : List X) (y : Y), MeasurableSet {ω | (M j).resp ω xs = y})
    (b : Bool) (j : J) (rh : List Y) : MeasurableSet (C M Q b j rh) := by
  induction rh with
  | nil => rw [C_nil]; exact MeasurableSet.univ
  | cons y h ih =>
    by_cases hj : (Q h).2.2 = j
    · rw [C_cons_eq M Q b j y h hj]; exact ih.inter (hM _ _ _)
    · rw [C_cons_ne M Q b j y h hj]; exact ih

lemma C_notMem (b : Bool) (j : J) (rh : List Y) (hj : j ∉ S Q rh) : C M Q b j rh = univ := by
  induction rh with
  | nil => exact C_nil M Q b j
  | cons y h ih =>
    simp only [S, Finset.mem_insert, not_or] at hj
    rw [C_cons_ne M Q b j y h (Ne.symm hj.1)]
    exact ih hj.2

lemma inp_length (j : J) (rh : List Y) : (inp Q true j rh).length = (inp Q false j rh).length := by
  induction rh with
  | nil => rfl
  | cons y h ih =>
    simp only [inp]; split <;> simp [ih]

lemma inp_eq_of_ndj (j : J) (rh : List Y) (hz : ndj Q j rh = 0) :
    inp Q true j rh = inp Q false j rh := by
  induction rh with
  | nil => rfl
  | cons y h ih =>
    simp only [ndj] at hz
    have h0 : ndj Q j h = 0 := by omega
    simp only [inp]
    split
    · rename_i hj
      have : ¬ diff Q h := by
        intro hd
        rw [if_pos ⟨hj, hd⟩] at hz; omega
      unfold diff at this
      push Not at this
      rw [ih h0]; simp [sel, this]
    · exact ih h0

lemma inp_eq_any (j : J) (rh : List Y) (hz : ndj Q j rh = 0) (b b' : Bool) :
    inp Q b j rh = inp Q b' j rh := by
  have := inp_eq_of_ndj Q j rh hz
  cases b <;> cases b' <;> simp [this]

open Classical in
lemma inp_count (j : J) (rh : List Y) :
    ((inp Q false j rh).zip (inp Q true j rh)).countP (fun p => decide (p.1 ≠ p.2))
      = ndj Q j rh := by
  induction rh with
  | nil => simp [inp, ndj]
  | cons y h ih =>
    simp only [inp, ndj]
    by_cases hj : (Q h).2.2 = j
    · rw [if_pos hj, if_pos hj, List.zip_append (inp_length Q j h).symm, List.countP_append, ih]
      congr 1
      simp [sel, diff, hj, List.countP_cons]
    · rw [if_neg hj, if_neg hj, ih]
      simp [hj]

lemma idx_lt (j : J) (rh : List Y) (hz : ndj Q j rh ≠ 0) : idx Q j rh < nd Q rh := by
  induction rh with
  | nil => simp [ndj] at hz
  | cons y h ih =>
    simp only [ndj] at hz
    simp only [idx, nd]
    by_cases hc : (Q h).2.2 = j ∧ diff Q h
    · rw [if_pos hc, if_pos hc.2]; omega
    · rw [if_neg hc] at hz ⊢
      have := ih (by omega)
      omega

lemma idx_ne (j j' : J) (hjj : j ≠ j') (rh : List Y) (hz : ndj Q j rh ≠ 0)
    (hz' : ndj Q j' rh ≠ 0) : idx Q j rh ≠ idx Q j' rh := by
  induction rh with
  | nil => simp [ndj] at hz
  | cons y h ih =>
    simp only [ndj] at hz hz'
    simp only [idx]
    by_cases hc : (Q h).2.2 = j ∧ diff Q h
    · have hc' : ¬ ((Q h).2.2 = j' ∧ diff Q h) := fun a => hjj (hc.1.symm.trans a.1)
      rw [if_neg hc'] at hz'
      rw [if_pos hc, if_neg hc']
      exact (idx_lt Q j' h (by omega)).ne'
    · rw [if_neg hc] at hz
      rw [if_neg hc]
      by_cases hc' : (Q h).2.2 = j' ∧ diff Q h
      · rw [if_pos hc']
        exact (idx_lt Q j h (by omega)).ne
      · rw [if_neg hc'] at hz'
        rw [if_neg hc']
        exact ih (by omega) (by omega)

noncomputable def p (b : Bool) (j : J) (rh : List Y) : ℝ := tapeLaw.real (C M Q b j rh)

variable (εt w : ℝ)

noncomputable def f (x : Bool) (j : J) (rh : List Y) : ℝ :=
  if ndj Q j rh = 0 then p M Q false j rh
  else if εt = 0 then p M Q x j rh
  else (w * p M Q x j rh - (1 - w) * p M Q (!x) j rh) / (2 * w - 1)

def cf {s : ℕ} (c : Fin s → Bool) (n : ℕ) : Bool := if h : n < s then c ⟨n, h⟩ else false

noncomputable def qv {s : ℕ} (c : Fin s → Bool) (j : J) (rh : List Y) : ℝ :=
  f M Q εt w (cf c (idx Q j rh)) j rh

def Good (s : ℕ) (rh : List Y) : Prop := nd Q rh ≤ s ∧ ∀ j, ndj Q j rh ≤ 1

open Classical in
noncomputable def Qt {s : ℕ} (c : Fin s → Bool) (rh : List Y) : ℝ :=
  if Good Q s rh then ∏ j ∈ S Q rh, qv M Q εt w c j rh else 0

lemma p_eq_of_ndj (j : J) (rh : List Y) (hz : ndj Q j rh = 0) (b : Bool) :
    p M Q b j rh = p M Q false j rh := by
  unfold p C
  rw [inp_eq_any Q j rh hz b false]

variable [Countable Y]
  (hM : ∀ (j : J) (xs : List X) (y : Y), MeasurableSet {ω | (M j).resp ω xs = y})

include hM in
lemma p_hasSum (b : Bool) (j : J) (h : List Y) (hj : (Q h).2.2 = j) :
    HasSum (fun y => p M Q b j (y :: h)) (p M Q b j h) := by
  have e : ∑' y, tapeLaw (C M Q b j (y :: h)) = tapeLaw (C M Q b j h) := by
    rw [← measure_iUnion ?_ (fun y => C_meas M Q hM b j (y :: h))]
    · congr 1
      ext ω
      simp [C_cons_eq M Q b j _ h hj]
    · intro y y' hne
      simp only [Function.onFun, C_cons_eq M Q b j _ h hj]
      rw [Set.disjoint_left]
      rintro ω ⟨-, a⟩ ⟨-, a'⟩
      exact hne (a.symm.trans a')
  have hfin : ∑' y, tapeLaw (C M Q b j (y :: h)) ≠ ⊤ := e ▸ measure_ne_top _ _
  have := (ENNReal.summable_toReal hfin).hasSum
  rwa [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), e] at this

include hM in
lemma p_dp (hDP : ∀ j, IsContinualDP (M j) εt) (d : X) (b : Bool) (j : J) (rh : List Y)
    (h1 : ndj Q j rh ≤ 1) :
    p M Q b j rh ≤ Real.exp εt * p M Q (!b) j rh := by
  classical
  have hC : ∀ b : Bool, {ω | resps (M j) ω (if b then inp Q true j rh else inp Q false j rh)
      = outj Q j rh} = C M Q b j rh := by
    intro b; cases b <;> rfl
  have := dp_bound (M j) εt (hM j) (hDP j) (inp Q false j rh) (inp Q true j rh) d (outj Q j rh)
    (inp_length Q j rh) (fun b => by rw [hC]; exact C_meas M Q hM b j rh)
    (le_of_eq_of_le (by convert inp_count Q j rh) h1) b
  rw [hC, hC] at this
  exact this

variable (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hw : w = Real.exp εt * (1 - w))
  (hwpos : εt ≠ 0 → 0 < 2 * w - 1)

include hM hw hwpos hw1 in
lemma f_nonneg (hDP : ∀ j, IsContinualDP (M j) εt) (d : X) (x : Bool) (j : J) (rh : List Y)
    (h1 : ndj Q j rh ≤ 1) : 0 ≤ f M Q εt w x j rh := by
  unfold f
  split_ifs with hz h0
  · exact measureReal_nonneg
  · exact measureReal_nonneg
  · apply div_nonneg _ (hwpos h0).le
    have := p_dp M Q εt hM hDP d (!x) j rh h1
    rw [Bool.not_not] at this
    have h2 : (1 - w) * p M Q (!x) j rh ≤ (1 - w) * (Real.exp εt * p M Q x j rh) :=
      mul_le_mul_of_nonneg_left this (by linarith)
    have h3 : (1 - w) * (Real.exp εt * p M Q x j rh) = w * p M Q x j rh := by
      conv_rhs => rw [hw]
      ring
    linarith

include hM in
lemma p_eq_of_zero (hDP : ∀ j, IsContinualDP (M j) εt) (d : X) (h0 : εt = 0) (b : Bool) (j : J)
    (rh : List Y) (h1 : ndj Q j rh ≤ 1) : p M Q b j rh = p M Q (!b) j rh := by
  have a := p_dp M Q εt hM hDP d b j rh h1
  have a' := p_dp M Q εt hM hDP d (!b) j rh h1
  rw [h0, Real.exp_zero, one_mul] at a a'
  rw [Bool.not_not] at a'
  exact le_antisymm a a'

include hM hwpos in
lemma qv_hasSum {s : ℕ} (c : Fin s → Bool) (j : J) (h : List Y) (hj : (Q h).2.2 = j)
    (h1 : ∀ y, ndj Q j (y :: h) ≤ 1) :
    HasSum (fun y => qv M Q εt w c j (y :: h)) (qv M Q εt w c j h) := by
  classical
  by_cases hd : diff Q h
  · have hc : (Q h).2.2 = j ∧ diff Q h := ⟨hj, hd⟩
    have hn : ∀ y : Y, ndj Q j (y :: h) = ndj Q j h + 1 := by
      intro y; simp [ndj, hc]
    rcases isEmpty_or_nonempty Y with hY | ⟨⟨y0⟩⟩
    · have : p M Q false j h = 0 := by
        have := p_hasSum M Q hM false j h hj
        exact this.unique hasSum_empty
      have z : ndj Q j h = 0 := by
        -- no output exists, so the history is empty
        cases h with
        | nil => rfl
        | cons y _ => exact (IsEmpty.false y).elim
      have : qv M Q εt w c j h = 0 := by simp [qv, f, z, this]
      rw [this]; exact hasSum_empty
    have z : ndj Q j h = 0 := by
      have := h1 y0; rw [hn] at this; omega
    have hi : ∀ y : Y, idx Q j (y :: h) = nd Q h := by
      intro y; simp [idx, hc]
    have hq : qv M Q εt w c j h = p M Q false j h := by simp [qv, f, z]
    have hq' : ∀ y : Y, qv M Q εt w c j (y :: h) =
        if εt = 0 then p M Q (cf c (nd Q h)) j (y :: h)
        else (w * p M Q (cf c (nd Q h)) j (y :: h)
          - (1 - w) * p M Q (!(cf c (nd Q h))) j (y :: h)) / (2 * w - 1) := by
      intro y
      unfold qv f
      rw [hi, if_neg (by rw [hn]; omega)]
    simp only [hq', hq]
    by_cases h0 : εt = 0
    · simp only [if_pos h0]
      have := p_hasSum M Q hM (cf c (nd Q h)) j h hj
      rwa [p_eq_of_ndj M Q j h z] at this
    · simp only [if_neg h0]
      have a := p_hasSum M Q hM (cf c (nd Q h)) j h hj
      have a' := p_hasSum M Q hM (!(cf c (nd Q h))) j h hj
      rw [p_eq_of_ndj M Q j h z] at a a'
      have := ((a.mul_left w).sub (a'.mul_left (1 - w))).div_const (2 * w - 1)
      have e : (w * p M Q false j h - (1 - w) * p M Q false j h) / (2 * w - 1)
          = p M Q false j h := by
        rw [div_eq_iff (hwpos h0).ne']; ring
      rwa [e] at this
  · have hc : ¬ ((Q h).2.2 = j ∧ diff Q h) := fun a => hd a.2
    have hn : ∀ y : Y, ndj Q j (y :: h) = ndj Q j h := by intro y; simp [ndj, hc]
    have hi : ∀ y : Y, idx Q j (y :: h) = idx Q j h := by intro y; simp [idx, hc]
    unfold qv f
    simp only [hn, hi]
    split_ifs
    · exact p_hasSum M Q hM false j h hj
    · exact p_hasSum M Q hM _ j h hj
    · exact (((p_hasSum M Q hM _ j h hj).mul_left w).sub
        ((p_hasSum M Q hM _ j h hj).mul_left (1 - w))).div_const (2 * w - 1)

lemma qv_cons_ne {s : ℕ} (c : Fin s → Bool) (j : J) (y : Y) (h : List Y) (hj : (Q h).2.2 ≠ j) :
    qv M Q εt w c j (y :: h) = qv M Q εt w c j h := by
  have a : ndj Q j (y :: h) = ndj Q j h := by simp [ndj, hj]
  have b : idx Q j (y :: h) = idx Q j h := by simp [idx, hj]
  have d : ∀ x, p M Q x j (y :: h) = p M Q x j h := by
    intro x; unfold p; rw [C_cons_ne M Q x j y h hj]
  unfold qv f
  rw [a, b]
  simp only [d]

lemma Good_tail (s : ℕ) (y : Y) (h : List Y) (hg : Good Q s (y :: h)) : Good Q s h := by
  refine ⟨le_trans ?_ hg.1, fun j => le_trans ?_ (hg.2 j)⟩
  · simp [nd]
  · simp [ndj]

include hM hw hwpos hw1 in
lemma Qt_nonneg {s : ℕ} (hDP : ∀ j, IsContinualDP (M j) εt) (d : X) (c : Fin s → Bool)
    (rh : List Y) : 0 ≤ Qt M Q εt w c rh := by
  unfold Qt
  split_ifs with hg
  · exact Finset.prod_nonneg fun j _ =>
      f_nonneg M Q εt w hM hw1 hw hwpos hDP d _ j rh (hg.2 j)
  · exact le_rfl

include hM hw hwpos hw1 in
lemma Qt_tsum_le {s : ℕ} (hDP : ∀ j, IsContinualDP (M j) εt) (d : X) (c : Fin s → Bool)
    (h : List Y) :
    ∑' y, ENNReal.ofReal (Qt M Q εt w c (y :: h)) ≤ ENNReal.ofReal (Qt M Q εt w c h) := by
  classical
  by_cases hg : ∀ y : Y, Good Q s (y :: h)
  swap
  · push Not at hg
    obtain ⟨y0, hy0⟩ := hg
    have : ∀ y : Y, ¬ Good Q s (y :: h) := fun y a => hy0 ⟨by simpa [nd] using a.1,
      fun j => by simpa [ndj] using a.2 j⟩
    have z : ∀ y : Y, Qt M Q εt w c (y :: h) = 0 := fun y => if_neg (this y)
    simp [z]
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y0⟩⟩
  · simp
  have hgh : Good Q s h := Good_tail Q s y0 h (hg y0)
  obtain ⟨j0, hj0⟩ : ∃ j0, (Q h).2.2 = j0 := ⟨_, rfl⟩
  have e1 : ∀ y : Y, Qt M Q εt w c (y :: h) =
      qv M Q εt w c j0 (y :: h) * ∏ j ∈ (insert j0 (S Q h)).erase j0, qv M Q εt w c j h := by
    intro y
    unfold Qt
    rw [if_pos (hg y)]
    simp only [S, hj0]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_insert_self j0 (S Q h))]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    exact qv_cons_ne M Q εt w c j y h (hj0 ▸ (Finset.ne_of_mem_erase hj).symm)
  have e2 : Qt M Q εt w c h =
      qv M Q εt w c j0 h * ∏ j ∈ (insert j0 (S Q h)).erase j0, qv M Q εt w c j h := by
    unfold Qt
    rw [if_pos hgh, Finset.mul_prod_erase _ (fun j => qv M Q εt w c j h)
      (Finset.mem_insert_self j0 (S Q h))]
    by_cases hm : j0 ∈ S Q h
    · rw [Finset.insert_eq_of_mem hm]
    · rw [Finset.prod_insert hm]
      have hC := C_notMem M Q false j0 h hm
      have z : ndj Q j0 h = 0 := by
        have key : ∀ l : List Y, j0 ∉ S Q l → ndj Q j0 l = 0 := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons y l ih =>
            intro a
            simp only [S, Finset.mem_insert, not_or] at a
            simp [ndj, ih a.2, Ne.symm a.1]
        exact key h hm
      have : qv M Q εt w c j0 h = 1 := by
        simp [qv, f, z, p, hC]
      rw [this, one_mul]
  have hs := (qv_hasSum M Q εt w hM hwpos c j0 h hj0 (fun y => (hg y).2 j0)).mul_right
    (∏ j ∈ (insert j0 (S Q h)).erase j0, qv M Q εt w c j h)
  rw [← e2] at hs
  have hs' : HasSum (fun y => Qt M Q εt w c (y :: h)) (Qt M Q εt w c h) := by
    simpa only [e1] using hs
  rw [← hs'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun y => Qt_nonneg M Q εt w hM hw1 hw hwpos hDP d c _) hs'.summable]

include hM hw hwpos hw1 in
lemma Qt_total {s : ℕ} (hDP : ∀ j, IsContinualDP (M j) εt) (d : X) (c : Fin s → Bool) (t : ℕ) :
    ∑' rh : {l : List Y // l.length = t}, ENNReal.ofReal (Qt M Q εt w c rh.1) ≤ 1 := by
  induction t with
  | zero =>
    rw [tsum_eq_single ⟨[], rfl⟩]
    · have : Qt M Q εt w c [] ≤ 1 := by
        unfold Qt
        split_ifs <;> simp [S]
      exact ENNReal.ofReal_le_one.2 this
    · intro b hb
      exact absurd (Subtype.ext (List.length_eq_zero_iff.1 b.2)) hb
  | succ t ih =>
    let e : {l : List Y // l.length = t} × Y → {l : List Y // l.length = t + 1} :=
      fun a => ⟨a.2 :: a.1.1, by simp [a.1.2]⟩
    have he : Function.Surjective e := by
      rintro ⟨l, hl⟩
      cases l with
      | nil => simp at hl
      | cons y l => exact ⟨(⟨l, by simpa using hl⟩, y), rfl⟩
    refine le_trans (ENNReal.tsum_le_tsum_comp_of_surjective he
      (fun rh => ENNReal.ofReal (Qt M Q εt w c rh.1))) ?_
    rw [ENNReal.tsum_prod']
    exact le_trans (ENNReal.tsum_le_tsum fun h =>
      Qt_tsum_le M Q εt w hM hw1 hw hwpos hDP d c h.1) ih

include hM hwpos in
lemma decomp {s : ℕ} (hDP : ∀ j, IsContinualDP (M j) εt) (d : X)
    (hhalf : εt = 0 → w = 1 / 2) (b : Bool) (rh : List Y) (hg : Good Q s rh) :
    ∏ j ∈ S Q rh, p M Q b j rh =
      ∑ c : Fin s → Bool, (∏ k, if c k = b then w else 1 - w) * Qt M Q εt w c rh := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, D = (S Q rh).filter (fun j => ndj Q j rh ≠ 0) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (S Q rh).filter (fun j => ¬ ndj Q j rh ≠ 0) := ⟨_, rfl⟩
  have hsplit : ∀ g : J → ℝ, ∏ j ∈ S Q rh, g j = (∏ j ∈ D, g j) * ∏ j ∈ N, g j := by
    intro g; rw [hD, hN, Finset.prod_filter_mul_prod_filter_not]
  have hDnd : ∀ j ∈ D, ndj Q j rh ≠ 0 := by
    intro j hj; rw [hD, Finset.mem_filter] at hj; exact hj.2
  have hNnd : ∀ j ∈ N, ndj Q j rh = 0 := by
    intro j hj; rw [hN, Finset.mem_filter] at hj; exact not_not.1 hj.2
  have hmaps : ∀ j ∈ D, idx Q j rh ∈ Finset.range s := by
    intro j hj
    rw [Finset.mem_range]
    exact lt_of_lt_of_le (idx_lt Q j rh (hDnd j hj)) hg.1
  have hfib : ∀ g : J → ℝ, ∏ j ∈ D, g j
      = ∏ k : Fin s, ∏ j ∈ D.filter (fun j => idx Q j rh = k.val), g j := by
    intro g
    rw [Fin.prod_univ_eq_prod_range (fun k => ∏ j ∈ D.filter (fun j => idx Q j rh = k), g j),
      Finset.prod_fiberwise_of_maps_to hmaps]
  obtain ⟨F, hF⟩ : ∃ F : Fin s → Bool → ℝ, F = fun k x =>
      ∏ j ∈ D.filter (fun j => idx Q j rh = k.val), f M Q εt w x j rh := ⟨_, rfl⟩
  have hqD : ∀ c : Fin s → Bool, ∏ j ∈ D, qv M Q εt w c j rh = ∏ k, F k (c k) := by
    intro c
    rw [hfib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hF]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_filter] at hj
    unfold qv cf
    rw [hj.2, dif_pos k.2]
  have hqN : ∀ c : Fin s → Bool, ∏ j ∈ N, qv M Q εt w c j rh = ∏ j ∈ N, p M Q b j rh := by
    intro c
    refine Finset.prod_congr rfl fun j hj => ?_
    unfold qv f
    rw [if_pos (hNnd j hj), p_eq_of_ndj M Q j rh (hNnd j hj) b]
  have hstep : ∀ k : Fin s, ∑ x : Bool, (if x = b then w else 1 - w) * F k x
      = ∏ j ∈ D.filter (fun j => idx Q j rh = k.val), p M Q b j rh := by
    intro k
    have hcard : (D.filter (fun j => idx Q j rh = k.val)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro j hj j' hj'
      rw [Finset.mem_filter] at hj hj'
      by_contra hne
      exact idx_ne Q j j' hne rh (hDnd j hj.1) (hDnd j' hj'.1) (hj.2.trans hj'.2.symm)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      simp only [hF, h0, Finset.prod_empty, mul_one]
      cases b <;> simp
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h1
      have hjD : j ∈ D := by
        have : j ∈ D.filter (fun j => idx Q j rh = k.val) := by rw [hj]; simp
        exact (Finset.mem_filter.1 this).1
      simp only [hF, hj, Finset.prod_singleton]
      have hsum : ∑ x : Bool, (if x = b then w else 1 - w) * f M Q εt w x j rh
          = w * f M Q εt w b j rh + (1 - w) * f M Q εt w (!b) j rh := by
        cases b <;> simp [add_comm]
      rw [hsum]
      unfold f
      simp only [if_neg (hDnd j hjD), Bool.not_not]
      by_cases h0 : εt = 0
      · simp only [if_pos h0]
        rw [← p_eq_of_zero M Q εt hM hDP d h0 b j rh (hg.2 j)]
        ring
      · simp only [if_neg h0]
        have := (hwpos h0).ne'
        rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff this]
        ring
  have hRHS : ∀ c : Fin s → Bool, (∏ k, if c k = b then w else 1 - w) * Qt M Q εt w c rh
      = (∏ k, (if c k = b then w else 1 - w) * F k (c k)) * ∏ j ∈ N, p M Q b j rh := by
    intro c
    unfold Qt
    rw [if_pos hg, hsplit, hqD, hqN, Finset.prod_mul_distrib, mul_assoc]
  simp only [hRHS]
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun k x => (if x = b then w else 1 - w) * F k x),
    hsplit]
  simp only [hstep]
  rw [← hfib]

end Hist

/-! ### Linking executions with transcripts -/

section Exec

variable {J X Y Z : Type} [DecidableEq J] (M : J → Mechanism X Y)
    (A : Adversary J X Y Z) (ωA : ℕ → unitInterval)

def Qa : List Y → X × X × J := fun h => A.query ωA h.reverse

def tr (Q : List Y → X × X × J) : List Y → List (X × X × J)
  | [] => []
  | _ :: h => tr Q h ++ [Q h]

lemma tr_inp (Q : List Y → X × X × J) (b : Bool) (j : J) (rh : List Y) :
    ((tr Q rh).filter (fun q => decide (q.2.2 = j))).map (sel b) = inp Q b j rh := by
  induction rh with
  | nil => rfl
  | cons y h ih =>
    simp only [tr, inp, List.filter_append, List.map_append, ih]
    by_cases hj : (Q h).2.2 = j <;> simp [hj]

open Classical in
lemma tr_nd (Q : List Y → X × X × J) (rh : List Y) :
    (tr Q rh).countP (fun q => decide (q.1 ≠ q.2.1)) = nd Q rh := by
  induction rh with
  | nil => simp [tr, nd]
  | cons y h ih =>
    simp only [tr, nd, List.countP_append, ih]
    simp [diff, List.countP_cons]
    split_ifs <;> simp_all

open Classical in
lemma tr_ndj (Q : List Y → X × X × J) (j : J) (rh : List Y) :
    (tr Q rh).countP (fun q => decide (q.1 ≠ q.2.1 ∧ q.2.2 = j)) = ndj Q j rh := by
  induction rh with
  | nil => simp [tr, ndj]
  | cons y h ih =>
    simp only [tr, ndj, List.countP_append, ih, List.countP_cons, List.countP_nil, zero_add,
      decide_eq_true_eq]
    congr 1
    exact if_congr (by unfold diff; exact and_comm) rfl rfl

lemma exec_length (b : Bool) (ωM : J → ℕ → unitInterval) (t : ℕ) :
    (execution M A b ωA ωM t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [execution, ih]

lemma exec_iff (b : Bool) (ωM : J → ℕ → unitInterval) (rh : List Y) :
    ((execution M A b ωA ωM rh.length).map (fun r => r.2.2.2) = rh.reverse ↔
      ∀ j, ωM j ∈ C M (Qa A ωA) b j rh) ∧
    ((execution M A b ωA ωM rh.length).map (fun r => r.2.2.2) = rh.reverse →
      (execution M A b ωA ωM rh.length).map (fun r => (r.1, r.2.1, r.2.2.1)) = tr (Qa A ωA) rh) := by
  induction rh with
  | nil => simp [execution, C_nil, tr]
  | cons y h ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨H, hH⟩ : ∃ H, H = execution M A b ωA ωM h.length := ⟨_, rfl⟩
    rw [← hH] at ih1 ih2
    obtain ⟨q, hq⟩ : ∃ q, q = A.query ωA (H.map fun r => r.2.2.2) := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = (M q.2.2).resp (ωM q.2.2)
        ((H.filter fun r => decide (r.2.2.1 = q.2.2)).map (fun r => if b then r.2.1 else r.1)
          ++ [if b then q.2.1 else q.1]) := ⟨_, rfl⟩
    have hE : execution M A b ωA ωM (y :: h).length = H ++ [(q.1, q.2.1, q.2.2, v)] := by
      simp only [List.length_cons, execution]
      rw [← hH, ← hq, ← hv]
    have hsplit : (execution M A b ωA ωM (y :: h).length).map (fun r => r.2.2.2)
        = (y :: h).reverse ↔ H.map (fun r => r.2.2.2) = h.reverse ∧ v = y := by
      rw [hE, List.map_append, List.reverse_cons]
      constructor
      · intro e
        have := List.append_inj' e rfl
        exact ⟨this.1, by simpa using this.2⟩
      · rintro ⟨a, c⟩; simp [a, c]
    have key : H.map (fun r => r.2.2.2) = h.reverse →
        q = Qa A ωA h ∧ v = (M (Qa A ωA h).2.2).resp (ωM (Qa A ωA h).2.2)
          (inp (Qa A ωA) b (Qa A ωA h).2.2 h ++ [sel b (Qa A ωA h)]) := by
      intro e
      have hqe : q = Qa A ωA h := by rw [hq, e]; rfl
      refine ⟨hqe, ?_⟩
      rw [hv, hqe]
      have : (H.filter fun r => decide (r.2.2.1 = (Qa A ωA h).2.2)).map
          (fun r => if b then r.2.1 else r.1) = inp (Qa A ωA) b (Qa A ωA h).2.2 h := by
        rw [← tr_inp, ← ih2 e, List.filter_map, List.map_map]
        rfl
      rw [this]; rfl
    have hC : (∀ j, ωM j ∈ C M (Qa A ωA) b j (y :: h)) ↔
        (∀ j, ωM j ∈ C M (Qa A ωA) b j h) ∧
          (M (Qa A ωA h).2.2).resp (ωM (Qa A ωA h).2.2)
            (inp (Qa A ωA) b (Qa A ωA h).2.2 h ++ [sel b (Qa A ωA h)]) = y := by
      constructor
      · intro a
        have a0 := a (Qa A ωA h).2.2
        rw [C_cons_eq M _ b _ y h rfl] at a0
        refine ⟨fun j => ?_, a0.2⟩
        by_cases hj : (Qa A ωA h).2.2 = j
        · exact hj ▸ a0.1
        · have := a j
          rwa [C_cons_ne M _ b j y h hj] at this
      · rintro ⟨a, a'⟩ j
        by_cases hj : (Qa A ωA h).2.2 = j
        · subst hj
          rw [C_cons_eq M _ b _ y h rfl]
          exact ⟨a _, a'⟩
        · rw [C_cons_ne M _ b j y h hj]; exact a j
    constructor
    · rw [hsplit, hC, ← ih1]
      exact and_congr_right fun e => by rw [(key e).2]
    · intro e
      obtain ⟨e1, -⟩ := hsplit.1 e
      rw [hE, List.map_append, ih2 e1, tr, ← (key e1).1]
      simp

end Exec

/-! ### Randomized response -/

noncomputable def nu (w : ℝ) (b : Bool) : Measure Bool :=
  ENNReal.ofReal w • Measure.dirac b + ENNReal.ofReal (1 - w) • Measure.dirac (!b)

lemma nu_prob (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (b : Bool) : IsProbabilityMeasure (nu w b) := by
  constructor
  simp only [nu, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hw0 (by linarith)]
  simp

lemma nu_singleton (w : ℝ) (b x : Bool) :
    nu w b {x} = ENNReal.ofReal (if x = b then w else 1 - w) := by
  cases b <;> cases x <;> simp [nu]

lemma nu_indist (w εt : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hw : w = Real.exp εt * (1 - w))
    (h0 : 0 ≤ εt) : PFRelease.Indist (nu w false) (nu w true) εt 0 := by
  have he : 1 ≤ Real.exp εt := Real.one_le_exp h0
  have hwhalf : 1 - w ≤ w := by
    have : 1 * (1 - w) ≤ Real.exp εt * (1 - w) := mul_le_mul_of_nonneg_right he (by linarith)
    linarith
  have h1 : w ≤ Real.exp εt * (1 - w) := hw.le
  have h2 : 1 - w ≤ Real.exp εt * w := by
    have : 1 * w ≤ Real.exp εt * w := mul_le_mul_of_nonneg_right he hw0
    linarith
  have key : ∀ b : Bool, ∀ O : Set Bool,
      nu w b O ≤ ENNReal.ofReal (Real.exp εt) * nu w (!b) O := by
    intro b O
    simp only [nu, Measure.add_apply, Measure.smul_apply, smul_eq_mul, Bool.not_not]
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, add_comm
      (ENNReal.ofReal (Real.exp εt * w) * _)]
    exact add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal h1) _)
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal h2) _)
  intro O _
  simp only [ENNReal.ofReal_zero, add_zero]
  exact ⟨key false O, key true O⟩

lemma mgf_bound (w a u : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ha : 0 ≤ a) :
    w * Real.exp (u * a) + (1 - w) * Real.exp (u * (-a))
      ≤ Real.exp (u * (a * (2 * w - 1)) + a ^ 2 * u ^ 2 / 2) := by
  have := nu_prob w hw0 hw1 true
  obtain ⟨V, hV⟩ : ∃ V : Bool → ℝ, V = fun x => if x then a else -a := ⟨_, rfl⟩
  have hint : ∀ g : Bool → ℝ, ∫ x, g x ∂(nu w true) = w * g true + (1 - w) * g false := by
    intro g
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [measureReal_def, nu_singleton, if_true, Bool.false_eq_true, if_false,
      ENNReal.toReal_ofReal hw0, ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ 1 - w), smul_eq_mul]
  have hm : ∫ x, V x ∂(nu w true) = a * (2 * w - 1) := by
    rw [hint, hV]; simp; ring
  have hsg := hasSubgaussianMGF_of_mem_Icc (μ := nu w true) (X := V) (a := -a) (b := a)
    (measurable_of_finite V).aemeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [hV]; cases x <;> simp [ha])
  have h := hsg.mgf_le u
  rw [mgf, hint, hm] at h
  have hc : ((((‖a - -a‖₊ / 2) ^ 2 : NNReal)) : ℝ) = a ^ 2 := by
    push_cast
    rw [Real.norm_of_nonneg (by linarith)]
    ring
  rw [hc] at h
  have e1 : V true = a := by rw [hV]; rfl
  have e2 : V false = -a := by rw [hV]; rfl
  rw [e1, e2] at h
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (u * (a * (2 * w - 1)))).le
  rw [← Real.exp_add, mul_add] at h'
  refine le_trans (le_of_eq ?_) h'
  have k : ∀ z : ℝ, Real.exp (u * (a * (2 * w - 1))) * Real.exp (u * (z - a * (2 * w - 1)))
      = Real.exp (u * z) := by
    intro z; rw [← Real.exp_add]; congr 1; ring
  rw [mul_left_comm, k, mul_left_comm, k]

lemma advanced (w εt δ : ℝ) (s : ℕ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hw : w = Real.exp εt * (1 - w)) (h0 : 0 ≤ εt) (hδ : 0 < δ) (b : Bool)
    (O : Set (Fin s → Bool)) (ε : ℝ)
    (hε : ε = εt * Real.sqrt (2 * s * Real.log (1 / δ)) + s * (εt * (2 * w - 1)))
    [∀ b, IsProbabilityMeasure (nu w b)] :
    Measure.pi (fun _ : Fin s => nu w b) O ≤
      ENNReal.ofReal (Real.exp ε) * Measure.pi (fun _ : Fin s => nu w (!b)) O
        + ENNReal.ofReal δ := by
  classical
  by_cases hδ1 : 1 ≤ δ
  · refine le_trans prob_le_one (le_trans ?_ le_add_self)
    exact ENNReal.one_le_ofReal.2 hδ1
  push Not at hδ1
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  obtain ⟨σ, hσ⟩ : ∃ σ : Bool → ℝ, σ = fun x => if x = b then εt else -εt := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : (Fin s → Bool) → ℝ, L = fun c => ∑ k, σ (c k) := ⟨_, rfl⟩
  obtain ⟨π, hπ⟩ : ∃ π : Bool → (Fin s → Bool) → ℝ,
      π = fun b' c => ∏ k, (if c k = b' then w else 1 - w) := ⟨_, rfl⟩
  have hnn : ∀ x b' : Bool, 0 ≤ (if x = b' then w else 1 - w) := by
    intro x b'; split <;> linarith
  have hπ0 : ∀ b' c, 0 ≤ π b' c := by
    intro b' c; rw [hπ]; exact Finset.prod_nonneg fun k _ => hnn _ _
  have hsing : ∀ b' c, Measure.pi (fun _ : Fin s => nu w b') {c} = ENNReal.ofReal (π b' c) := by
    intro b' c
    rw [Measure.pi_singleton, hπ]
    simp only [nu_singleton]
    rw [ENNReal.ofReal_prod_of_nonneg fun k _ => hnn _ _]
  have hmeas : ∀ b' (T : Set (Fin s → Bool)), Measure.pi (fun _ : Fin s => nu w b') T
      = ∑ c ∈ (Set.toFinite T).toFinset, ENNReal.ofReal (π b' c) := by
    intro b' T
    simp only [← hsing]
    rw [sum_measure_singleton, Set.Finite.coe_toFinset]
  have hratio : ∀ c, π b c = Real.exp (L c) * π (!b) c := by
    intro c
    rw [hπ, hL]
    simp only
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hinv : Real.exp (-εt) * w = 1 - w := by
      conv_lhs => arg 2; rw [hw]
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [hσ]
    by_cases hc : c k = b
    · have : c k ≠ !b := by rw [hc]; cases b <;> decide
      simp only [if_pos hc, if_neg this]; exact hw
    · have : c k = !b := by
        revert hc; cases c k <;> cases b <;> decide
      simp only [if_neg hc, if_pos this]; exact hinv.symm
  obtain ⟨B, hB⟩ : ∃ B : Set (Fin s → Bool), B = {c | ε < L c} := ⟨_, rfl⟩
  have hgood : Measure.pi (fun _ : Fin s => nu w b) (O \ B) ≤
      ENNReal.ofReal (Real.exp ε) * Measure.pi (fun _ : Fin s => nu w (!b)) O := by
    refine le_trans ?_ (mul_le_mul_right (measure_mono (Set.sdiff_subset (s := O) (t := B))) _)
    rw [hmeas, hmeas, Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    rw [Set.Finite.mem_toFinset, hB] at hc
    have hc' : L c ≤ ε := not_lt.1 hc.2
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hratio]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hc') (hπ0 _ _))
  have hbad : Measure.pi (fun _ : Fin s => nu w b) B ≤ ENNReal.ofReal δ := by
    by_cases htriv : s = 0 ∨ εt = 0
    · have : B = ∅ := by
        rw [hB]
        ext c
        have hLc : L c = 0 := by
          rcases htriv with h | h
          · subst h; rw [hL]; simp
          · rw [hL, hσ]; simp [h]
        have hε0 : ε = 0 := by
          rcases htriv with h | h
          · rw [hε, h]; simp
          · rw [hε, h]; ring
        simp [hLc, hε0]
      simp [this]
    push Not at htriv
    have hs : (0:ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero htriv.1
    have ha : 0 < εt := lt_of_le_of_ne h0 (Ne.symm htriv.2)
    obtain ⟨R, hR⟩ : ∃ R, R = Real.sqrt (2 * s * Real.log (1 / δ)) := ⟨_, rfl⟩
    have hR0 : 0 ≤ R := hR ▸ Real.sqrt_nonneg _
    have hR2 : R ^ 2 = 2 * s * Real.log (1 / δ) := by
      rw [hR, Real.sq_sqrt (mul_nonneg (by positivity) hlog.le)]
    obtain ⟨l, hl⟩ : ∃ l, l = R / (s * εt) := ⟨_, rfl⟩
    have hl0 : 0 ≤ l := hl ▸ div_nonneg hR0 (mul_nonneg hs.le h0)
    have hmarkov : Measure.pi (fun _ : Fin s => nu w b) B ≤
        ENNReal.ofReal (∑ c, π b c * Real.exp (l * (L c - ε))) := by
      rw [hmeas, ENNReal.ofReal_sum_of_nonneg fun c _ => mul_nonneg (hπ0 _ _) (Real.exp_pos _).le]
      refine le_trans (Finset.sum_le_sum fun c hc => ?_)
        (Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le)
      rw [Set.Finite.mem_toFinset, hB] at hc
      apply ENNReal.ofReal_le_ofReal
      refine le_mul_of_one_le_right (hπ0 _ _) (Real.one_le_exp (mul_nonneg hl0 ?_))
      have : ε < L c := hc
      linarith
    refine le_trans hmarkov (ENNReal.ofReal_le_ofReal ?_)
    have hfac : ∑ c, π b c * Real.exp (l * (L c - ε)) = Real.exp (-(l * ε)) *
        (w * Real.exp (l * εt) + (1 - w) * Real.exp (l * (-εt))) ^ s := by
      have e1 : ∀ c, π b c * Real.exp (l * (L c - ε)) = Real.exp (-(l * ε)) *
          ∏ k, ((if c k = b then w else 1 - w) * Real.exp (l * σ (c k))) := by
        intro c
        have : Real.exp (l * (L c - ε)) = Real.exp (-(l * ε)) * ∏ k, Real.exp (l * σ (c k)) := by
          rw [← Real.exp_sum, ← Real.exp_add, hL, ← Finset.mul_sum]
          congr 1; ring
        rw [this, hπ, Finset.prod_mul_distrib]
        ring
      simp only [e1]
      rw [← Finset.mul_sum, ← Fintype.prod_sum
        (fun (_ : Fin s) x => (if x = b then w else 1 - w) * Real.exp (l * σ x))]
      congr 1
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [hσ]
      cases b <;> simp [add_comm]
    rw [hfac]
    have hm := pow_le_pow_left₀ (by
      have := Real.exp_pos (l * εt)
      have := Real.exp_pos (l * (-εt))
      have : 0 ≤ 1 - w := by linarith
      positivity) (mgf_bound w εt l hw0 hw1 h0) s
    refine le_trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le) ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have hexp : -(l * ε) + s * (l * (εt * (2 * w - 1)) + εt ^ 2 * l ^ 2 / 2)
        = Real.log δ := by
      have hlog' : Real.log (1 / δ) = - Real.log δ := by rw [one_div, Real.log_inv]
      have hld : Real.log δ = - (R ^ 2 / (2 * s)) := by
        rw [hR2, hlog']; field_simp
      rw [hε, ← hR, hld, hl]
      have := hs.ne'
      have := ha.ne'
      field_simp
      ring
    rw [hexp, Real.exp_log hδ]
  calc Measure.pi (fun _ : Fin s => nu w b) O
      ≤ Measure.pi (fun _ : Fin s => nu w b) ((O \ B) ∪ B) := by
        apply measure_mono
        rw [Set.sdiff_union_self]; exact Set.subset_union_left
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add hgood hbad

/-! ### Main theorem -/

theorem chk_proposition_3_7_of_countable {J X Y Z : Type} [DecidableEq J] [MeasurableSpace Z]
    [Countable Y] (M : J → Mechanism X Y) (A : Adversary J X Y Z) (s : ℕ) (εt : ℝ)
    (hM : ∀ (j : J) (xs : List X) (y : Y), MeasurableSet {ω | (M j).resp ω xs = y})
    (hDP : ∀ j, IsContinualDP (M j) εt) (hA : IsSparseComposition M A s) :
    (∀ ε δ' : ℝ, NonInteractiveComposition s εt ε δ' →
      PFRelease.Indist (compositionLaw M A false) (compositionLaw M A true) ε δ') ∧
    (∀ δ' : ℝ, 0 < δ' →
      PFRelease.Indist (compositionLaw M A false) (compositionLaw M A true)
        (εt * Real.sqrt (2 * s * Real.log (1 / δ')) +
          s * εt * (Real.exp εt - 1) / (Real.exp εt + 1)) δ') := by
  classical
  obtain ⟨d, -, j00⟩ := A.query (fun _ => 0) []
  -- εt ≥ 0
  have hε0 : 0 ≤ εt := by
    let B : Adversary Unit X Y Unit := ⟨0, fun _ _ => (d, d, ()), fun _ _ => ()⟩
    have hm : ∀ b, Measurable (compositionOutcome (fun _ => M j00) B b) := by
      intro b
      exact measurable_const' (fun _ _ => rfl)
    have hsp : IsSparseComposition (fun _ => M j00) B 1 := by
      refine ⟨hm, fun b ωA ωM => ?_⟩
      simp [B, execution]
    have := (hDP j00 Unit B hsp univ MeasurableSet.univ).1
    have hu : ∀ b, compositionLaw (fun _ => M j00) B b univ = 1 := by
      intro b
      unfold compositionLaw
      rw [Measure.map_apply (hm b) MeasurableSet.univ, preimage_univ, measure_univ]
    rw [hu, hu, mul_one, ENNReal.ofReal_zero, add_zero, ENNReal.one_le_ofReal,
      Real.one_le_exp_iff] at this
    exact this
  obtain ⟨w, hwdef⟩ : ∃ w, w = Real.exp εt / (Real.exp εt + 1) := ⟨_, rfl⟩
  have hepos : 0 < Real.exp εt + 1 := by have := Real.exp_pos εt; linarith
  have hw0 : 0 ≤ w := hwdef ▸ div_nonneg (Real.exp_pos _).le hepos.le
  have hw1 : w ≤ 1 := by rw [hwdef, div_le_one hepos]; linarith
  have hw : w = Real.exp εt * (1 - w) := by
    rw [hwdef]; field_simp; ring
  have h2w : 2 * w - 1 = (Real.exp εt - 1) / (Real.exp εt + 1) := by
    rw [hwdef]; field_simp; ring
  have hwpos : εt ≠ 0 → 0 < 2 * w - 1 := by
    intro h
    rw [h2w]
    have : 1 < Real.exp εt := Real.one_lt_exp_iff.2 (lt_of_le_of_ne hε0 (Ne.symm h))
    exact div_pos (by linarith) hepos
  have hhalf : εt = 0 → w = 1 / 2 := by
    intro h; rw [hwdef, h, Real.exp_zero]; norm_num
  have hnu : ∀ b, IsProbabilityMeasure (nu w b) := nu_prob w hw0 hw1
  -- reduction to randomized response
  have main : ∀ ε δ : ℝ,
      (∀ b : Bool, ∀ O : Set (Fin s → Bool), MeasurableSet O →
        Measure.pi (fun _ : Fin s => nu w b) O ≤
          ENNReal.ofReal (Real.exp ε) * Measure.pi (fun _ : Fin s => nu w (!b)) O
            + ENNReal.ofReal δ) →
      PFRelease.Indist (compositionLaw M A false) (compositionLaw M A true) ε δ := by
    intro ε δ hRR O hO
    have half : ∀ b : Bool, compositionLaw M A b O ≤
        ENNReal.ofReal (Real.exp ε) * compositionLaw M A (!b) O + ENNReal.ofReal δ := by
      intro b
      have hE : ∀ b, MeasurableSet (compositionOutcome M A b ⁻¹' O) := fun b => hA.1 b hO
      have hlaw : ∀ b, compositionLaw M A b O = ∫⁻ ωA, (Measure.infinitePi fun _ : J => tapeLaw)
          (Prod.mk ωA ⁻¹' (compositionOutcome M A b ⁻¹' O)) ∂tapeLaw := by
        intro b
        unfold compositionLaw
        rw [Measure.map_apply (hA.1 b) hO, Measure.prod_apply (hE b)]
      have fixed : ∀ ωA, (Measure.infinitePi fun _ : J => tapeLaw)
            (Prod.mk ωA ⁻¹' (compositionOutcome M A b ⁻¹' O)) ≤
          ENNReal.ofReal (Real.exp ε) * (Measure.infinitePi fun _ : J => tapeLaw)
            (Prod.mk ωA ⁻¹' (compositionOutcome M A (!b) ⁻¹' O)) + ENNReal.ofReal δ := by
        intro ωA
        obtain ⟨Q, hQ⟩ : ∃ Q, Q = Qa A ωA := ⟨_, rfl⟩
        obtain ⟨g, hg⟩ : ∃ g : (Fin s → Bool) → ENNReal, g = fun c =>
            ∑' rh : {l : List Y // l.length = A.T},
              if A.out ωA rh.1.reverse ∈ O then ENNReal.ofReal (Qt M Q εt w c rh.1) else 0 :=
          ⟨_, rfl⟩
        have hg1 : ∀ c, g c ≤ 1 := by
          intro c
          rw [hg]
          refine le_trans (ENNReal.tsum_le_tsum fun rh => ?_)
            (Qt_total M Q εt w hM hw1 hw hwpos hDP d c A.T)
          split_ifs
          · exact le_rfl
          · exact zero_le
        have rep : ∀ b, (Measure.infinitePi fun _ : J => tapeLaw)
              (Prod.mk ωA ⁻¹' (compositionOutcome M A b ⁻¹' O))
            = ∫⁻ c, g c ∂(Measure.pi (fun _ : Fin s => nu w b)) := by
          intro b
          obtain ⟨Rl, hRl⟩ : ∃ Rl : List Y → Set (J → ℕ → unitInterval),
              Rl = fun rh => Set.pi (S Q rh) (fun j => C M Q b j rh) := ⟨_, rfl⟩
          have hRmem : ∀ rh ωM, ωM ∈ Rl rh ↔ ∀ j, ωM j ∈ C M Q b j rh := by
            intro rh ωM
            rw [hRl]
            constructor
            · intro a j
              by_cases hj : j ∈ S Q rh
              · exact a j hj
              · rw [C_notMem M Q b j rh hj]; trivial
            · intro a j _; exact a j
          have hRm : ∀ rh, MeasurableSet (Rl rh) := by
            intro rh
            rw [hRl]
            exact MeasurableSet.pi (S Q rh).countable_toSet
              (fun j _ => C_meas M Q hM b j rh)
          have hex : ∀ (rh : List Y), rh.length = A.T → ∀ ωM, ωM ∈ Rl rh ↔
              (execution M A b ωA ωM A.T).map (fun r => r.2.2.2) = rh.reverse := by
            intro rh hrh ωM
            rw [hRmem, ← hrh, (exec_iff M A ωA b ωM rh).1, hQ]
          have hset : Prod.mk ωA ⁻¹' (compositionOutcome M A b ⁻¹' O)
              = ⋃ rh : {l : List Y // l.length = A.T},
                  if A.out ωA rh.1.reverse ∈ O then Rl rh.1 else ∅ := by
            ext ωM
            simp only [mem_preimage, mem_iUnion, compositionOutcome]
            constructor
            · intro h
              obtain ⟨l, hl⟩ : ∃ l, l = (execution M A b ωA ωM A.T).map (fun r => r.2.2.2) :=
                ⟨_, rfl⟩
              have hlen : l.reverse.length = A.T := by
                rw [hl]; simp [exec_length]
              refine ⟨⟨l.reverse, hlen⟩, ?_⟩
              rw [if_pos (by simp only [List.reverse_reverse]; rw [hl]; exact h)]
              rw [hex _ hlen, List.reverse_reverse, hl]
            · rintro ⟨⟨rh, hrh⟩, h⟩
              split_ifs at h with hc
              · rw [hex _ hrh] at h
                rw [h]; exact hc
              · exact absurd h (Set.notMem_empty _)
          have hdisj : Pairwise (Function.onFun Disjoint fun rh : {l : List Y // l.length = A.T} =>
              if A.out ωA rh.1.reverse ∈ O then Rl rh.1 else ∅) := by
            intro r r' hne
            simp only [Function.onFun]
            rw [Set.disjoint_left]
            intro ωM h h'
            split_ifs at h h' <;> try exact absurd h (Set.notMem_empty _)
            all_goals try exact absurd h' (Set.notMem_empty _)
            rw [hex _ r.2] at h
            rw [hex _ r'.2] at h'
            exact hne (Subtype.ext (List.reverse_injective (h.symm.trans h')))
          have hval : ∀ rh : {l : List Y // l.length = A.T},
              (Measure.infinitePi fun _ : J => tapeLaw) (Rl rh.1)
              = ∑ c : Fin s → Bool, Measure.pi (fun _ : Fin s => nu w b) {c}
                  * ENNReal.ofReal (Qt M Q εt w c rh.1) := by
            intro rh
            have hprod : (Measure.infinitePi fun _ : J => tapeLaw) (Rl rh.1)
                = ENNReal.ofReal (∏ j ∈ S Q rh.1, p M Q b j rh.1) := by
              rw [hRl]
              simp only
              rw [Measure.infinitePi_pi _ (fun j _ => C_meas M Q hM b j rh.1),
                ENNReal.ofReal_prod_of_nonneg (fun j _ => by
                  unfold p; exact measureReal_nonneg)]
              refine Finset.prod_congr rfl fun j _ => ?_
              unfold p
              rw [ofReal_measureReal]
            have hnn : ∀ x b' : Bool, 0 ≤ (if x = b' then w else 1 - w) := by
              intro x b'; split <;> linarith
            have hsing : ∀ c : Fin s → Bool, Measure.pi (fun _ : Fin s => nu w b) {c}
                = ENNReal.ofReal (∏ k, if c k = b then w else 1 - w) := by
              intro c
              rw [Measure.pi_singleton]
              simp only [nu_singleton]
              rw [ENNReal.ofReal_prod_of_nonneg fun k _ => hnn _ _]
            have hterm : ∀ c : Fin s → Bool, Measure.pi (fun _ : Fin s => nu w b) {c}
                  * ENNReal.ofReal (Qt M Q εt w c rh.1)
                = ENNReal.ofReal ((∏ k, if c k = b then w else 1 - w) * Qt M Q εt w c rh.1) := by
              intro c
              rw [hsing, ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ => hnn _ _)]
            simp only [hterm]
            rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => mul_nonneg
              (Finset.prod_nonneg fun k _ => hnn _ _)
              (Qt_nonneg M Q εt w hM hw1 hw hwpos hDP d c _))]
            by_cases hgood : Good Q s rh.1
            · rw [hprod, decomp M Q εt w hM hwpos hDP d hhalf b rh.1 hgood]
            · have z : ∀ c : Fin s → Bool, Qt M Q εt w c rh.1 = 0 := fun c => if_neg hgood
              simp only [z, mul_zero, Finset.sum_const_zero, ENNReal.ofReal_zero]
              have : Rl rh.1 = ∅ := by
                rw [Set.eq_empty_iff_forall_notMem]
                intro ωM hω
                apply hgood
                have h1 := (hex _ rh.2 ωM).1 hω
                have htr := (exec_iff M A ωA b ωM rh.1).2 (by rw [rh.2]; exact h1)
                rw [rh.2, ← hQ] at htr
                have hsp := hA.2 b ωA ωM
                simp only at hsp
                constructor
                · have := hsp.1
                  rw [← tr_nd, ← htr, List.countP_map, List.countP_eq_length_filter]
                  exact this
                · intro j
                  have := hsp.2 j
                  rw [← tr_ndj, ← htr, List.countP_map, List.countP_eq_length_filter]
                  exact this
              rw [this, measure_empty]
          rw [hset, measure_iUnion hdisj (fun rh => by
            split_ifs
            · exact hRm _
            · exact MeasurableSet.empty), lintegral_fintype]
          have hterm : ∀ rh : {l : List Y // l.length = A.T},
              (Measure.infinitePi fun _ : J => tapeLaw)
                (if A.out ωA rh.1.reverse ∈ O then Rl rh.1 else ∅)
              = ∑ c : Fin s → Bool, (if A.out ωA rh.1.reverse ∈ O then
                  ENNReal.ofReal (Qt M Q εt w c rh.1) else 0)
                    * Measure.pi (fun _ : Fin s => nu w b) {c} := by
            intro rh
            split_ifs
            · rw [hval]; exact Finset.sum_congr rfl fun c _ => mul_comm _ _
            · simp
          simp only [hterm]
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [ENNReal.tsum_mul_right, hg]
        rw [rep, rep]
        have hmax : ENNReal.ofReal (max δ 0) = ENNReal.ofReal δ := by
          rcases le_total δ 0 with h | h
          · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
          · rw [max_eq_left h]
        rw [← hmax]
        exact half_lintegral _ _ ε (max δ 0) (le_max_right _ _)
          (fun T hT => hmax ▸ hRR b T hT) g (measurable_of_finite g) hg1
      rw [hlaw, hlaw, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_trans (lintegral_mono fixed) ?_
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    exact ⟨half false, half true⟩
  constructor
  · intro ε δ' hN
    apply main
    intro b T hT
    have h := hN (fun _ => Bool) (fun _ => nu w false) (fun _ => nu w true)
      (fun _ => nu_indist w εt hw0 hw1 hw hε0) T hT
    cases b
    · exact h.1
    · exact h.2
  · intro δ' hδ
    apply main
    intro b T _
    refine advanced w εt δ' s hw0 hw1 hw hε0 hδ b T _ ?_
    rw [h2w]; ring

end NodeStableProj.Dev.P37
end

theorem solution : type_of% @NodeStableProj.Dev.P37.chk_proposition_3_7_of_countable := @NodeStableProj.Dev.P37.chk_proposition_3_7_of_countable
