-- Prove2me | solution 1 for Makespan3.sleepy_two
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-29T18:19:08.740171+00:00
-- url     : https://prove2.me/submissions/a5aaf863-0062-4815-811e-977ec44783b8

import Definitions.hex_99.hex_97.Def_Makespan3
import Theorems.hex_4a.hex_8a.Thm_Makespan3_runs_exist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Makespan3

namespace Makespan3.AdaptivePrefix

theorem exec_cons {n : ℕ} {r : LockRule} {I : Instance n} {s : State n}
    {es : List (Event n)} (h : Execution r I s es) (hp : s.pending ≠ []) :
    ∃ e es', es = e :: es' ∧ LegalChoice I s e ∧ Execution r I (afterDispatch r I s e) es' := by
  cases h with
  | done hd => exact absurd hd hp
  | step c rest => exact ⟨_, _, rfl, c, rest⟩

/-- `i` unit-free tiny jobs of size `δ` at time `0`, followed by `g` gadget jobs. -/
def pinst (i g : ℕ) (δ : ℝ) (r z : ℕ → ℝ) : Instance (i + g) where
  release j := if j.val < i then 0 else r (j.val - i)
  size j := if j.val < i then δ else z (j.val - i)

/-- Invariant after `k` prefix dispatches. -/
def Inv {n : ℕ} (i : ℕ) (δ : ℝ) (k : ℕ) (s : State n) : Prop :=
  s.count = k ∧ (∀ m, s.ready m ≤ k * δ) ∧ s.lockEnd ≤ k * δ ∧ s.pending.Nodup ∧
    (∀ j : Fin n, i ≤ j.val → j ∈ s.pending) ∧
    s.pending.countP (fun j => decide (j.val < i)) = i - k

theorem countP_prefix (i g : ℕ) :
    (List.finRange (i + g)).countP (fun j => decide (j.val < i)) = i := by
  have h1 : (List.finRange (i + g)).countP (fun j => decide (j.val < i)) =
      ((List.finRange (i + g)).map (fun j : Fin (i + g) => (j : ℕ))).countP
        (fun x => decide (x < i)) := by
    rw [List.countP_map]; rfl
  rw [h1, List.map_coe_finRange_eq_range, List.range_add, List.countP_append]
  have h2 : (List.range i).countP (fun x => decide (x < i)) = i := by
    rw [List.countP_eq_length.2 (by intro a ha; simpa using ha)]; simp
  have h3 : ((List.range g).map (i + ·)).countP (fun x => decide (x < i)) = 0 := by
    rw [List.countP_eq_zero]; intro a ha; simp at ha ⊢; omega
  rw [h2, h3]; rfl

theorem countP_erase_succ {α : Type*} [DecidableEq α] {l : List α} {a : α} {p : α → Bool}
    (ha : a ∈ l) (hp : p a = true) : (l.erase a).countP p + 1 = l.countP p := by
  rw [(List.perm_cons_erase ha).countP_eq p, List.countP_cons, if_pos hp]

theorem inv_initial (i g : ℕ) (δ : ℝ) : Inv i δ 0 (initial (i + g)) :=
  ⟨rfl, fun _ => by simp [initial], by simp [initial], List.nodup_finRange _,
    fun j _ => List.mem_finRange j, by rw [Nat.sub_zero]; exact countP_prefix i g⟩


/-- The prefix phase: from `Inv k`, the first `i - k` dispatches are tiny jobs before `T0`,
and they lead to a state satisfying `Inv i`. -/
theorem prefix_phase {i g : ℕ} {δ T0 : ℝ} {r : LockRule} {I : Instance (i + g)}
    (hδ : 0 < δ) (hT0 : i * δ ≤ T0)
    (hpre : ∀ j : Fin (i + g), j.val < i → I.release j = 0 ∧ I.size j = δ)
    (hpost : ∀ j : Fin (i + g), i ≤ j.val → T0 ≤ I.release j)
    (hr : ∀ k h t j, I.size j = δ → 0 ≤ r (i + g) I k h t j ∧ r (i + g) I k h t j ≤ 1) :
    ∀ d k (s : State (i + g)) es, k + d = i → Inv i δ k s → Execution r I s es →
      ∃ pre post s', es = pre ++ post ∧ (∀ e ∈ pre, e.time < T0) ∧
        Execution r I s' post ∧ Inv i δ i s' := by
  intro d
  induction d with
  | zero =>
    intro k s es hk hinv hex
    simp at hk; subst hk
    exact ⟨[], es, s, rfl, by simp, hex, hinv⟩
  | succ d ih =>
    intro k s es hk hinv hex
    obtain ⟨hc, hready, hlock, hnd, hgad, hcnt⟩ := hinv
    have hpos : 0 < s.pending.countP (fun j => decide (j.val < i)) := by rw [hcnt]; omega
    obtain ⟨j0, hj0, hj0i⟩ := List.countP_pos_iff.1 hpos
    simp only [decide_eq_true_eq] at hj0i
    have hne : s.pending ≠ [] := List.ne_nil_of_mem hj0
    obtain ⟨e, es', rfl, c, rest⟩ := exec_cons hex hne
    have hkδ : (k : ℝ) * δ + δ ≤ T0 := by
      have : ((k : ℝ) + 1) ≤ i := by exact_mod_cast (show k + 1 ≤ i by omega)
      nlinarith
    have ht : e.time ≤ k * δ := by
      have := c.earliest j0 hj0 0
      rw [(hpre j0 hj0i).1] at this
      refine this.trans (max_le ?_ (max_le (hready 0) hlock))
      positivity
    have hjob : e.job.val < i := by
      by_contra hcon; push Not at hcon
      have := hpost e.job hcon
      linarith [c.released]
    have hsz : I.size e.job = δ := (hpre e.job hjob).2
    have hinv' : Inv i δ (k + 1) (afterDispatch r I s e) := by
      refine ⟨by show s.count + 1 = k + 1; rw [hc], ?_, ?_, hnd.erase _, ?_, ?_⟩
      · intro m
        show (if m = e.machine then finish I e else s.ready m) ≤ ((k + 1 : ℕ) : ℝ) * δ
        push_cast
        split_ifs
        · unfold finish; rw [hsz]; linarith
        · linarith [hready m]
      · show e.time + r (i + g) I s.count (component s e.time) e.time e.job * I.size e.job ≤
          ((k + 1 : ℕ) : ℝ) * δ
        push_cast
        rw [hsz]
        have := (hr s.count (component s e.time) e.time e.job hsz).2
        nlinarith
      · intro j hj
        show j ∈ s.pending.erase e.job
        rw [hnd.mem_erase_iff]
        exact ⟨fun h => by subst h; omega, hgad j hj⟩
      · show (s.pending.erase e.job).countP (fun j => decide (j.val < i)) = i - (k + 1)
        have := countP_erase_succ c.pending (p := fun j => decide (j.val < i))
          (by simpa using hjob)
        omega
    obtain ⟨pre, post, s', hes, hpre', hpost', hinv''⟩ := ih (k + 1) _ es' (by omega) hinv' rest
    refine ⟨e :: pre, post, s', by rw [hes]; rfl, ?_, hpost', hinv''⟩
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · linarith
    · exact hpre' e' he'


theorem inv_pending {n i : ℕ} {δ : ℝ} {s : State n} (h : Inv i δ i s) (j : Fin n) :
    j ∈ s.pending ↔ i ≤ j.val := by
  obtain ⟨-, -, -, -, hgad, hcnt⟩ := h
  rw [Nat.sub_self, List.countP_eq_zero] at hcnt
  constructor
  · intro hj; have := hcnt j hj; simp at this; omega
  · exact hgad j

/-- Offline: tiny jobs back to back on machine `0`, then any gadget schedule after `T0`. -/
theorem offline_prefix {i g : ℕ} {δ T : ℝ} {r z : ℕ → ℝ} (hδ : 0 < δ)
    (gs : ℕ → ℝ) (gm : ℕ → Machine)
    (hrel : ∀ q, q < g → r q ≤ gs q)
    (hdis : ∀ q q', q < g → q' < g → q ≠ q' → gm q = gm q' →
      gs q + z q ≤ gs q' ∨ gs q' + z q' ≤ gs q)
    (h0 : ∀ q, q < g → gm q = 0 → i * δ ≤ gs q)
    (hfin : ∀ q, q < g → gs q + z q ≤ T) (hT : i * δ ≤ T) :
    OfflineBy (pinst i g δ r z) T := by
  refine ⟨⟨fun j => if j.val < i then j.val * δ else gs (j.val - i),
    fun j => if j.val < i then 0 else gm (j.val - i)⟩, ⟨?_, ?_⟩, ?_⟩
  · intro j
    simp only [pinst]
    split_ifs with h
    · positivity
    · exact hrel _ (by omega)
  · intro a b hab hm
    simp only [pinst] at hm ⊢
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    by_cases ha : a.val < i <;> by_cases hb : b.val < i <;> simp only [ha, hb, if_true,
      if_false] at hm ⊢
    · rcases Nat.lt_or_gt_of_ne hab' with h | h
      · left
        have : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast h
        nlinarith
      · right
        have : (b.val : ℝ) + 1 ≤ a.val := by exact_mod_cast h
        nlinarith
    · left
      have := h0 _ (by omega) hm.symm
      have : (a.val : ℝ) + 1 ≤ i := by exact_mod_cast ha
      nlinarith
    · right
      have := h0 _ (by omega) hm
      have : (b.val : ℝ) + 1 ≤ i := by exact_mod_cast hb
      nlinarith
    · exact hdis _ _ (by omega) (by omega) (by omega) hm
  · intro j
    simp only [pinst]
    split_ifs with h
    · have : (j.val : ℝ) + 1 ≤ i := by exact_mod_cast h
      nlinarith
    · exact hfin _ (by omega)

/-- Letting the prefix time shrink to zero. -/
theorem limit_T0 {A ρ P : ℝ} (h : ∀ η > 0, ∃ T0, 0 ≤ T0 ∧ T0 ≤ η ∧ A + T0 ≤ ρ * (T0 + P)) :
    A ≤ ρ * P := by
  by_contra hc
  push Not at hc
  obtain ⟨T0, h0, h1, h2⟩ := h ((A - ρ * P) / (|ρ| + 2)) (by
    apply div_pos <;> linarith [abs_nonneg ρ])
  have hk : (|ρ| + 2) * T0 ≤ A - ρ * P := by
    rw [le_div_iff₀ (by linarith [abs_nonneg ρ])] at h1; linarith
  rcases h0.lt_or_eq with hpos | hz
  · have : (ρ - 1) * T0 < (|ρ| + 2) * T0 :=
      mul_lt_mul_of_pos_right (by linarith [le_abs_self ρ]) hpos
    nlinarith
  · subst hz; nlinarith

theorem avoid2 {i g : ℕ} (hg : 3 ≤ g) (a b : Fin (i + g)) :
    ∃ j : Fin (i + g), i ≤ j.val ∧ j ≠ a ∧ j ≠ b := by
  by_contra hc
  push Not at hc
  have h0 := hc ⟨i, by omega⟩ (by simp)
  have h1 := hc ⟨i + 1, by omega⟩ (by simp)
  have h2 := hc ⟨i + 2, by omega⟩ (by simp)
  simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
  omega

theorem erase_mem {n : ℕ} {l : List (Fin n)} (hl : l.Nodup) {a b : Fin n} (hb : b ∈ l)
    (hab : b ≠ a) : b ∈ l.erase a := (hl.mem_erase_iff).2 ⟨hab, hb⟩

theorem adaptive_lock {n : ℕ} (β : ℕ → ℝ → ℝ) (I : Instance n) (s : State n) (e : Event n) :
    (afterDispatch (adaptive β) I s e).lockEnd = e.time + β s.count (I.size e.job) * I.size e.job :=
  rfl

theorem adaptive_count {n : ℕ} (β : ℕ → ℝ → ℝ) (I : Instance n) (s : State n) (e : Event n) :
    (afterDispatch (adaptive β) I s e).count = s.count + 1 := rfl

theorem adaptive_pending {n : ℕ} (β : ℕ → ℝ → ℝ) (I : Instance n) (s : State n) (e : Event n) :
    (afterDispatch (adaptive β) I s e).pending = s.pending.erase e.job := rfl

/-- Setting up an instance with `i` tiny jobs: validity of the prefix hypotheses. -/
theorem pinst_pre {i g : ℕ} {δ : ℝ} {r z : ℕ → ℝ} (j : Fin (i + g)) (h : j.val < i) :
    (pinst i g δ r z).release j = 0 ∧ (pinst i g δ r z).size j = δ := by
  simp [pinst, h]

theorem pinst_rel {i g : ℕ} {δ : ℝ} {r z : ℕ → ℝ} (j : Fin (i + g)) (h : i ≤ j.val) :
    (pinst i g δ r z).release j = r (j.val - i) := by
  simp [pinst, show ¬ j.val < i by omega]

theorem pinst_size {i g : ℕ} {δ : ℝ} {r z : ℕ → ℝ} (j : Fin (i + g)) (h : i ≤ j.val) :
    (pinst i g δ r z).size j = z (j.val - i) := by
  simp [pinst, show ¬ j.val < i by omega]

theorem avoid3 {i g : ℕ} (hg : 4 ≤ g) (a b c : Fin (i + g)) :
    ∃ j : Fin (i + g), i ≤ j.val ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c := by
  by_contra hc
  push Not at hc
  have h0 := hc ⟨i, by omega⟩ (by simp)
  have h1 := hc ⟨i + 1, by omega⟩ (by simp)
  have h2 := hc ⟨i + 2, by omega⟩ (by simp)
  have h3 := hc ⟨i + 3, by omega⟩ (by simp)
  simp only [ne_eq, Fin.ext_iff] at h0 h1 h2 h3
  omega

theorem fin3_cover : ∀ a b c m : Fin 3, a ≠ b → b ≠ c → a ≠ c → m = a ∨ m = b ∨ m = c := by
  decide

theorem one_le_of_strict {r : LockRule} {ρ : ℝ} (hS : StrictBound r ρ) : 1 ≤ ρ := by
  let I : Instance 1 := ⟨fun _ => 0, fun _ => 1⟩
  have hv : Valid I := ⟨by norm_num, fun _ => ⟨le_rfl, one_pos⟩⟩
  obtain ⟨es, hes⟩ := hS.1 1 I hv
  have hne : (initial 1).pending ≠ [] := by simp [initial]
  obtain ⟨e, es', rfl, c, -⟩ := exec_cons hes hne
  have hoff : OfflineBy I 1 := ⟨⟨fun _ => 0, fun _ => 0⟩, ⟨fun _ => le_rfl,
    fun a b hab => absurd (Subsingleton.elim a b) hab⟩, fun _ => by simp [I]⟩
  have := hS.2 1 I hv 1 hoff _ hes e (by simp)
  have hr : (0 : ℝ) ≤ e.time := c.released
  unfold finish at this
  show (1 : ℝ) ≤ ρ
  have : (1 : ℝ) ≤ ρ * 1 := by
    have h1 : I.size e.job = 1 := rfl
    linarith
  linarith

theorem limit_eta {A ρ P : ℝ} (h : ∀ η > 0, ∃ T0, 0 ≤ T0 ∧ T0 ≤ η ∧ A ≤ ρ * (T0 + P) + η) :
    A ≤ ρ * P := by
  by_contra hc
  push Not at hc
  obtain ⟨T0, h0, h1, h2⟩ := h ((A - ρ * P) / (|ρ| + 2)) (by
    apply div_pos <;> linarith [abs_nonneg ρ])
  have hk : (|ρ| + 2) * ((A - ρ * P) / (|ρ| + 2)) = A - ρ * P := by
    field_simp
  have e1 : ρ * T0 ≤ |ρ| * T0 := mul_le_mul_of_nonneg_right (le_abs_self ρ) h0
  have e2 : |ρ| * T0 ≤ |ρ| * ((A - ρ * P) / (|ρ| + 2)) :=
    mul_le_mul_of_nonneg_left h1 (abs_nonneg ρ)
  have e3 : 0 < (A - ρ * P) / (|ρ| + 2) := by apply div_pos <;> linarith [abs_nonneg ρ]
  nlinarith

theorem off_two {i : ℕ} {δ T0 P u ε : ℝ} (hδ0 : 0 < δ) (hT0 : T0 = (i : ℝ) * δ) (hT00 : 0 ≤ T0)
    (hP : 0 < P) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hε0 : 0 < ε) (hεP : ε ≤ P * (1 - u)) :
    OfflineBy (pinst i 4 δ (fun q => if q ≤ 1 then T0 else T0 + u * P + ε)
      (fun q => if q = 0 then P else if q = 1 then P * (1 - u) else 2 * (P * (1 - u)) - ε))
      (T0 + P * (2 - u)) := by
  have huP : 0 ≤ u * P := by positivity
  refine offline_prefix hδ0
    (fun q => if q = 0 then T0 else if q = 1 then T0 + P else T0 + u * P + ε)
    (fun q => if q ≤ 1 then 0 else if q = 2 then 1 else 2) ?_ ?_ ?_ ?_ ?_
  · intro q hq; split_ifs <;> linarith
  · intro q q' hq hq' hne hm
    interval_cases q <;> interval_cases q' <;> simp at hne hm ⊢ <;> linarith
  · intro q hq hm; split_ifs <;> linarith
  · intro q hq; split_ifs <;> nlinarith
  · nlinarith

theorem two_chain (β : ℕ → ℝ → ℝ) (hβ : ∀ k p, 0 < p → 0 ≤ β k p ∧ β k p ≤ 1)
    (i : ℕ) (P : ℝ) (hP : 0 < P) (u : ℝ) (hu : u = β i P) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (δ : ℝ) (hδ0 : 0 < δ) (T0 : ℝ) (hT0 : T0 = (i : ℝ) * δ) (hT00 : 0 ≤ T0)
    (ε : ℝ) (hε0 : 0 < ε) (hεP : ε ≤ P * (1 - u)) (es : List (Event (i + 4)))
    (hes : Runs (adaptive β) (pinst i 4 δ (fun q => if q ≤ 1 then T0 else T0 + u * P + ε)
      (fun q => if q = 0 then P else if q = 1 then P * (1 - u) else 2 * (P * (1 - u)) - ε)) es) :
    ∃ e ∈ es, T0 + P + (2 * (P * (1 - u)) - ε) ≤ finish (pinst i 4 δ
      (fun q => if q ≤ 1 then T0 else T0 + u * P + ε)
      (fun q => if q = 0 then P else if q = 1 then P * (1 - u) else 2 * (P * (1 - u)) - ε)) e := by
  have h2u : 0 < 2 - u := by linarith
  have hPu : 0 < P * (1 - u) := by nlinarith
  let rr : ℕ → ℝ := fun q => if q ≤ 1 then T0 else T0 + u * P + ε
  let zz : ℕ → ℝ := fun q =>
    if q = 0 then P else if q = 1 then P * (1 - u) else 2 * (P * (1 - u)) - ε
  let I := pinst i 4 δ rr zz
  have hrelJ : ∀ j : Fin (i + 4), i ≤ j.val → I.release j = rr (j.val - i) :=
    fun j h => pinst_rel j h
  have hszJ : ∀ j : Fin (i + 4), i ≤ j.val → I.size j = zz (j.val - i) :=
    fun j h => pinst_size j h
  have huP : 0 ≤ u * P := by positivity
  have hv : Valid I := ⟨by omega, fun j => by
    by_cases h : j.val < i
    · rw [(pinst_pre j h).1, (pinst_pre j h).2]; exact ⟨le_rfl, hδ0⟩
    · push Not at h
      rw [hrelJ j h, hszJ j h]
      constructor
      · simp only [rr]; split_ifs <;> linarith
      · simp only [zz]; split_ifs <;> linarith⟩
  have hr : ∀ k h t j, I.size j = δ →
      0 ≤ adaptive β (i + 4) I k h t j ∧ adaptive β (i + 4) I k h t j ≤ 1 := by
    intro k h t j hj
    show 0 ≤ β k (I.size j) ∧ β k (I.size j) ≤ 1
    rw [hj]; exact hβ k δ hδ0
  obtain ⟨pre, post, s, hsplit, -, hpost, hinv⟩ :=
    prefix_phase (T0 := T0) hδ0 hT0.symm.le (fun j h => pinst_pre j h)
      (fun j h => by rw [hrelJ j h]; simp only [rr]; split_ifs <;> linarith)
      hr i 0 _ es (by omega) (inv_initial i 4 δ) hes
  have hpend := inv_pending hinv
  have hnd := hinv.2.2.2.1
  have hcnt : s.count = i := hinv.1
  have hready : ∀ m, s.ready m ≤ T0 := fun m => by rw [hT0]; exact hinv.2.1 m
  have hlock : s.lockEnd ≤ T0 := by rw [hT0]; exact hinv.2.2.1
  -- gadget job data by position
  have gq : ∀ j : Fin (i + 4), i ≤ j.val →
      j.val - i = 0 ∨ j.val - i = 1 ∨ j.val - i = 2 ∨ j.val - i = 3 := by
    intro j _; omega
  have relK : ∀ j : Fin (i + 4), i ≤ j.val → 2 ≤ j.val - i →
      I.release j = T0 + u * P + ε := by
    intro j h h2; rw [hrelJ j h]; simp only [rr]; rw [if_neg (by omega)]
  have szK : ∀ j : Fin (i + 4), i ≤ j.val → 2 ≤ j.val - i →
      I.size j = 2 * (P * (1 - u)) - ε := by
    intro j h h2; rw [hszJ j h]; simp only [zz]; rw [if_neg (by omega), if_neg (by omega)]
  -- first dispatch: time `T0`, size `P`
  have hi0 : (⟨i, by omega⟩ : Fin (i + 4)) ∈ s.pending := (hpend _).2 le_rfl
  obtain ⟨e1, es1, rfl, c1, rest1⟩ := exec_cons hpost (List.ne_nil_of_mem hi0)
  have g1 := (hpend e1.job).1 c1.pending
  have rel0 : I.release (⟨i, by omega⟩ : Fin (i + 4)) = T0 := by
    rw [hrelJ _ le_rfl]; simp [rr]
  have sz0 : I.size (⟨i, by omega⟩ : Fin (i + 4)) = P := by
    rw [hszJ _ le_rfl]; simp [zz]
  have t1 : e1.time = T0 := by
    apply le_antisymm
    · have := c1.earliest _ hi0 0
      rw [rel0] at this
      exact this.trans (max_le le_rfl (max_le (hready 0) hlock))
    · have := c1.released
      rcases gq e1.job g1 with h | h | h | h
      · rw [hrelJ _ g1] at this; simp only [rr] at this
        rw [if_pos (by omega)] at this; exact this
      · rw [hrelJ _ g1] at this; simp only [rr] at this
        rw [if_pos (by omega)] at this; exact this
      · rw [relK _ g1 (by omega)] at this; linarith
      · rw [relK _ g1 (by omega)] at this; linarith
  have q1 : e1.job.val - i ≤ 1 := by
    by_contra h; push Not at h
    have := c1.released; rw [relK _ g1 h, t1] at this; linarith
  have z1 : I.size e1.job = P := by
    have hl := c1.longest _ hi0 (by rw [rel0, t1])
    rw [sz0] at hl
    rw [hszJ _ g1]
    rw [hszJ _ g1] at hl
    rcases (show e1.job.val - i = 0 ∨ e1.job.val - i = 1 by omega) with h | h
    · simp [zz, h]
    · simp only [zz, h] at hl ⊢; simp at hl ⊢; nlinarith
  have lock1 : (afterDispatch (adaptive β) I s e1).lockEnd = T0 + u * P := by
    rw [adaptive_lock, hcnt, z1, t1, ← hu]
  have rdy1 : ∀ m, (afterDispatch (adaptive β) I s e1).ready m =
      if m = e1.machine then T0 + P else s.ready m := by
    intro m; show (if m = e1.machine then finish I e1 else s.ready m) = _
    unfold finish; rw [z1, t1]
  -- second dispatch: the other initial job at `T0 + uP`
  obtain ⟨j2, hj2, hj2a⟩ : ∃ j2 : Fin (i + 4), j2.val - i ≤ 1 ∧ i ≤ j2.val ∧ j2 ≠ e1.job := by
    by_cases h : (⟨i, by omega⟩ : Fin (i + 4)) = e1.job
    · exact ⟨⟨i + 1, by omega⟩, by simp, by simp, fun h' => by
        rw [← h] at h'; simp [Fin.ext_iff] at h'⟩
    · exact ⟨⟨i, by omega⟩, by simp, le_rfl, h⟩
  have hj2p : j2 ∈ (afterDispatch (adaptive β) I s e1).pending :=
    erase_mem hnd ((hpend j2).2 hj2a.1) hj2a.2
  obtain ⟨e2, es2, rfl, c2, rest2⟩ := exec_cons rest1 (List.ne_nil_of_mem hj2p)
  have g2 := (hpend e2.job).1 (List.mem_of_mem_erase c2.pending)
  have ne21 : e2.job ≠ e1.job := ((hnd.mem_erase_iff).1 c2.pending).1
  obtain ⟨m', hm'⟩ : ∃ m' : Machine, m' ≠ e1.machine :=
    ⟨if e1.machine = 0 then 1 else 0, by
      split_ifs with h
      · rw [h]; decide
      · exact fun h' => h h'.symm⟩
  have t2 : e2.time = T0 + u * P := by
    apply le_antisymm
    · have := c2.earliest j2 hj2p m'
      rw [rdy1, if_neg hm', lock1] at this
      have hrj2 : I.release j2 = T0 := by
        rw [hrelJ _ hj2a.1]; simp only [rr]; rw [if_pos hj2]
      rw [hrj2] at this
      exact this.trans (max_le (by linarith) (max_le (by linarith [hready m']) le_rfl))
    · have := c2.lockExpired; rw [lock1] at this; exact this
  have q2 : e2.job.val - i ≤ 1 := by
    by_contra h; push Not at h
    have := c2.released; rw [relK _ g2 h, t2] at this; linarith
  have z2 : I.size e2.job = P * (1 - u) := by
    rw [hszJ _ g2]
    have hne : e2.job.val ≠ e1.job.val := fun h => ne21 (Fin.ext h)
    rcases (show e2.job.val - i = 0 ∨ e2.job.val - i = 1 by omega) with h | h
    · have h1' : e1.job.val - i = 1 := by omega
      rw [hszJ _ g1] at z1
      simp only [zz, h1'] at z1; simp at z1
      simp only [zz, h]; simp; linarith
    · simp [zz, h]
  have m21 : e2.machine ≠ e1.machine := by
    intro h
    have := c2.machineReady
    rw [rdy1, if_pos h, t2] at this
    nlinarith
  have rdy2 : ∀ m, (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I s e1) e2).ready m =
      if m = e2.machine then T0 + P else
        if m = e1.machine then T0 + P else s.ready m := by
    intro m; show (if m = e2.machine then finish I e2 else _) = _
    unfold finish; rw [z2, t2, rdy1]
    split_ifs <;> ring
  -- third dispatch: a late job
  have hj3a : (⟨i + 2, by omega⟩ : Fin (i + 4)) ≠ e1.job := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hj3b : (⟨i + 2, by omega⟩ : Fin (i + 4)) ≠ e2.job := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hj3p : (⟨i + 2, by omega⟩ : Fin (i + 4)) ∈
      (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I s e1) e2).pending :=
    erase_mem (hnd.erase _) (erase_mem hnd ((hpend _).2 (by simp)) hj3a) hj3b
  obtain ⟨e3, es3, rfl, c3, rest3⟩ := exec_cons rest2 (List.ne_nil_of_mem hj3p)
  have hm3 := c3.pending
  have g3 := (hpend e3.job).1 (List.mem_of_mem_erase (List.mem_of_mem_erase hm3))
  have ne31 : e3.job ≠ e1.job :=
    ((hnd.mem_erase_iff).1 (List.mem_of_mem_erase hm3)).1
  have ne32 : e3.job ≠ e2.job := (((hnd.erase _).mem_erase_iff).1 hm3).1
  have q3 : 2 ≤ e3.job.val - i := by
    have h1 : e3.job.val ≠ e1.job.val := fun h => ne31 (Fin.ext h)
    have h2 : e3.job.val ≠ e2.job.val := fun h => ne32 (Fin.ext h)
    have h3 : e1.job.val ≠ e2.job.val := fun h => ne21 (Fin.ext h).symm
    omega
  have t3 : T0 + u * P + ε ≤ e3.time := by
    have := c3.released; rw [relK _ g3 q3] at this; exact this
  have z3 : I.size e3.job = 2 * (P * (1 - u)) - ε := szK _ g3 q3
  -- the bound on some completion
  have hX : ∃ e ∈ es, T0 + P + (2 * (P * (1 - u)) - ε) ≤ finish I e := by
    by_cases hm3a : e3.machine = e1.machine ∨ e3.machine = e2.machine
    · refine ⟨e3, by rw [hsplit]; simp, ?_⟩
      have := c3.machineReady
      rw [rdy2] at this
      unfold finish; rw [z3]
      rcases hm3a with h | h
      · by_cases h' : e3.machine = e2.machine
        · rw [if_pos h'] at this; linarith
        · rw [if_neg h', if_pos h] at this; linarith
      · rw [if_pos h] at this; linarith
    · push Not at hm3a
      obtain ⟨j4, hj4, hj4a, hj4b, hj4c⟩ := avoid3 (le_refl 4) e1.job e2.job e3.job
      have hj4p : j4 ∈ (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
          (afterDispatch (adaptive β) I s e1) e2) e3).pending :=
        erase_mem ((hnd.erase _).erase _)
          (erase_mem (hnd.erase _) (erase_mem hnd ((hpend j4).2 hj4) hj4a) hj4b) hj4c
      obtain ⟨e4, es4, rfl, c4, -⟩ := exec_cons rest3 (List.ne_nil_of_mem hj4p)
      have g4 := (hpend e4.job).1 (List.mem_of_mem_erase (List.mem_of_mem_erase
        (List.mem_of_mem_erase c4.pending)))
      have ne41 : e4.job ≠ e1.job := ((hnd.mem_erase_iff).1
        (List.mem_of_mem_erase (List.mem_of_mem_erase c4.pending))).1
      have ne42 : e4.job ≠ e2.job := (((hnd.erase _).mem_erase_iff).1
        (List.mem_of_mem_erase c4.pending)).1
      have q4 : 2 ≤ e4.job.val - i := by
        have h1 : e4.job.val ≠ e1.job.val := fun h => ne41 (Fin.ext h)
        have h2 : e4.job.val ≠ e2.job.val := fun h => ne42 (Fin.ext h)
        have h3 : e1.job.val ≠ e2.job.val := fun h => ne21 (Fin.ext h).symm
        omega
      have z4 : I.size e4.job = 2 * (P * (1 - u)) - ε := szK _ g4 q4
      refine ⟨e4, by rw [hsplit]; simp, ?_⟩
      have hr4 := c4.machineReady
      have hr4' : (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
          (afterDispatch (adaptive β) I s e1) e2) e3).ready e4.machine =
          if e4.machine = e3.machine then finish I e3 else
            (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I s e1) e2).ready
              e4.machine := rfl
      rw [hr4', rdy2] at hr4
      unfold finish at hr4 ⊢; rw [z4]; rw [z3] at hr4
      rcases fin3_cover e1.machine e2.machine e3.machine e4.machine m21.symm
        (Ne.symm hm3a.2) (Ne.symm hm3a.1) with h | h | h
      · rw [if_neg (by rw [h]; exact Ne.symm hm3a.1), if_neg (by rw [h]; exact Ne.symm m21),
          if_pos h] at hr4
        linarith
      · rw [if_neg (by rw [h]; exact Ne.symm hm3a.2), if_pos h] at hr4
        linarith
      · rw [if_pos h] at hr4
        nlinarith
  exact hX

end Makespan3.AdaptivePrefix

open Makespan3.AdaptivePrefix in
theorem solution (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1/2) :
    ForcedLower (sleepy α) (1 + (1 - α)/(2 - α)) := by
  intro ρ hρ
  let β : ℕ → ℝ → ℝ := fun _ _ => α
  have hβ : ∀ k p, 0 < p → 0 ≤ β k p ∧ β k p ≤ 1 := fun _ _ _ => ⟨h0, by linarith⟩
  have h2a : 0 < 2 - α := by linarith
  have hgap : 0 < (3 - 2 * α) - ρ * (2 - α) := by
    have e : 1 + (1 - α)/(2 - α) = (3 - 2 * α) / (2 - α) := by field_simp; ring
    rw [e, lt_div_iff₀ h2a] at hρ; linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (1 * (1 - α)) (((3 - 2 * α) - ρ * (2 - α)) / 2) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact lt_min (by linarith) (by linarith)
  have hεP : ε ≤ 1 * (1 - α) := hε ▸ min_le_left _ _
  have hεg : ε ≤ ((3 - 2 * α) - ρ * (2 - α)) / 2 := hε ▸ min_le_right _ _
  have hT0 : (0 : ℝ) = ((0 : ℕ) : ℝ) * 1 := by simp
  let I := pinst 0 4 1 (fun q => if q ≤ 1 then (0 : ℝ) else 0 + α * 1 + ε)
      (fun q => if q = 0 then (1 : ℝ) else if q = 1 then 1 * (1 - α) else 2 * (1 * (1 - α)) - ε)
  have hv : Valid I := ⟨by omega, fun j => by
    rw [pinst_rel j (Nat.zero_le _), pinst_size j (Nat.zero_le _)]
    constructor
    · split_ifs <;> nlinarith
    · split_ifs <;> linarith⟩
  have hoff : OfflineBy I (0 + 1 * (2 - α)) :=
    off_two one_pos hT0 le_rfl one_pos h0 (by linarith) hε0 hεP
  refine ⟨0 + 4, I, 0 + 1 * (2 - α), hv, hoff, runs_exist (sleepy α) _ I hv, fun es hes => ?_⟩
  obtain ⟨e, he, hfin⟩ := two_chain β hβ 0 1 one_pos α rfl h0 (by linarith) 1 one_pos 0 hT0
    le_rfl ε hε0 hεP es hes
  exact ⟨e, he, by linarith⟩
