-- Prove2me | solution 1 for Makespan3.sleepy_eight
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-29T18:32:45.745137+00:00
-- url     : https://prove2.me/submissions/33bc7fe4-6a1c-4274-84e3-e2a7e2281a8f

import Definitions.hex_99.hex_97.Def_Makespan3
import Theorems.hex_4a.hex_8a.Thm_Makespan3_runs_exist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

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


theorem pend_step {n : ℕ} {r : LockRule} {I : Instance n} {s : State n} {e : Event n}
    {Pj : Fin n → Prop} (hp : ∀ j, j ∈ s.pending ↔ Pj j) (hnd : s.pending.Nodup) :
    (∀ j, j ∈ (afterDispatch r I s e).pending ↔ Pj j ∧ j ≠ e.job) ∧
      (afterDispatch r I s e).pending.Nodup := by
  refine ⟨fun j => ?_, hnd.erase _⟩
  show j ∈ s.pending.erase e.job ↔ _
  rw [hnd.mem_erase_iff, hp]; tauto

theorem ready_after {n : ℕ} {r : LockRule} {I : Instance n} {s : State n} {e : Event n}
    (m : Machine) : (afterDispatch r I s e).ready m =
      if m = e.machine then e.time + I.size e.job else s.ready m := rfl

theorem third_machine : ∀ a b : Machine, ∃ c : Machine, c ≠ a ∧ c ≠ b := by decide

theorem fin3_cover' : ∀ a b c m : Fin 3, a ≠ b → a ≠ c → b ≠ c → m = a ∨ m = b ∨ m = c := by
  decide


theorem w_bounds {w : ℝ} (hw : RootW w) : 8037/10000 < w ∧ w < 8038/10000 := by
  unfold RootW at hw
  constructor
  · by_contra h; push Not at h
    nlinarith [sq_nonneg (w - 8037/10000), sq_nonneg w]
  · by_contra h; push Not at h
    nlinarith [sq_nonneg (w - 8038/10000), sq_nonneg w]

theorem sizes8 {w m Z b : ℝ} (hw1 : 8037/10000 < w) (hw2 : w < 8038/10000)
    (hm1 : 1 - w ≤ m) (hm2 : m ≤ 201/1000) (hZ : Z * (1 - m) = m * (1 + w))
    (hb : b * (2 * w * (w * (1 + w)) - Z) = 2 * w - 1) :
    0 < Z * b ∧ Z * b < w * w * b ∧ w * w * b < w * b ∧ w * b < b ∧
    m * (Z * b + b + w * b) = Z * b ∧ 1/50 < (1 - w) * (Z * b) ∧
    (1 - w) * (Z * b) + b ≤ Z * b + w * w * b ∧
    1 - w * (1 + w) * b < 1 - b ∧ (1 - Z * b) / 2 < 1 - w * (1 + w) * b ∧
    1 - w * (1 + w) * b ≤ (1 - b) * (1 - m) ∧ w * (1 - w * (1 + w) * b) = (1 - Z * b) / 2 ∧
    0 < (1 - Z * b) / 2 ∧ 0 < 1 - b := by
  have hm0 : 0 < 1 - m := by linarith
  have hZlo : 44/100 ≤ Z := by
    by_contra h; push Not at h
    have : Z * (1 - m) < 44/100 * (1 - m) := mul_lt_mul_of_pos_right h hm0
    nlinarith
  have hZhi : Z ≤ 454/1000 := by
    by_contra h; push Not at h
    have : 454/1000 * (1 - m) < Z * (1 - m) := mul_lt_mul_of_pos_right h hm0
    nlinarith
  have hww : 64593/100000 < w * w := by nlinarith
  have hww2 : w * w < 6461/10000 := by nlinarith
  have hw3 : 1165/1000 < w * (w * (1 + w)) := by nlinarith
  have hw4 : w * (w * (1 + w)) < 11655/10000 := by nlinarith
  have hK : 1875/1000 ≤ 2 * w * (w * (1 + w)) - Z := by nlinarith
  have hK2 : 2 * w * (w * (1 + w)) - Z ≤ 18910/10000 := by nlinarith
  have hb0 : 0 < b := by
    by_contra h; push Not at h
    have : b * (2 * w * (w * (1 + w)) - Z) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (by linarith)
    linarith
  have hblo : 321/1000 ≤ b := by
    by_contra h; push Not at h
    have : b * (2 * w * (w * (1 + w)) - Z) < 321/1000 * (2 * w * (w * (1 + w)) - Z) :=
      mul_lt_mul_of_pos_right h (by linarith)
    linarith
  have hbhi : b ≤ 325/1000 := by
    by_contra h; push Not at h
    have : 325/1000 * (2 * w * (w * (1 + w)) - Z) < b * (2 * w * (w * (1 + w)) - Z) :=
      mul_lt_mul_of_pos_right h (by linarith)
    linarith
  have hY : 1449/1000 < w * (1 + w) := by nlinarith
  have hY2 : w * (1 + w) < 14504/10000 := by nlinarith
  have hwZ : 1 - w ^ 2 ≤ w * Z := by
    have e : (1 - m) * (w * Z - (1 - w ^ 2)) = (1 + w) * (m - (1 - w)) := by
      linear_combination w * hZ
    by_contra h; push Not at h
    have : (1 - m) * (w * Z - (1 - w ^ 2)) < 0 := mul_neg_of_pos_of_neg hm0 (by linarith)
    nlinarith
  refine ⟨by positivity, by nlinarith, by nlinarith, by nlinarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, by linarith⟩
  · have : Z = m * (Z + 1 + w) := by linear_combination hZ
    calc m * (Z * b + b + w * b) = m * (Z + 1 + w) * b := by ring
      _ = Z * b := by rw [← this]
  · have h1 : 196/1000 * (44/100 * (321/1000)) ≤ (1 - w) * (Z * b) := by
      apply mul_le_mul (by linarith) (mul_le_mul hZlo hblo (by norm_num) (by linarith))
        (by positivity) (by linarith)
    linarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · linear_combination (-1/2 : ℝ) * hb
  · nlinarith


theorem kpos {w m Z : ℝ} (hw1 : 8037/10000 < w) (hw2 : w < 8038/10000)
    (hm1 : 1 - w ≤ m) (hm2 : m ≤ 201/1000) (hZ : Z * (1 - m) = m * (1 + w)) :
    0 < 2 * w * (w * (1 + w)) - Z := by
  have hm0 : 0 < 1 - m := by linarith
  have hZhi : Z ≤ 454/1000 := by
    by_contra h; push Not at h
    have : 454/1000 * (1 - m) < Z * (1 - m) := mul_lt_mul_of_pos_right h hm0
    nlinarith
  have hww : 64593/100000 < w * w := by nlinarith
  have hw3 : 1165/1000 < w * (w * (1 + w)) := by nlinarith
  linarith

theorem pigeon3 (a b c d : Fin 3) (h1 : a ≠ d) (h2 : b ≠ d) (h3 : c ≠ d) (h4 : c ≠ a)
    (h5 : c ≠ b) : a = b := by
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  simp only [ne_eq, Fin.ext_iff] at *
  omega

theorem off_eight {i : ℕ} {δ T0 lam ε xz xb xc xd P xC xh : ℝ} (hδ0 : 0 < δ)
    (hT0 : T0 = (i : ℝ) * δ) (hε : 0 < ε) (h1 : 0 < xz) (h2 : 0 < xd) (h3 : 0 < xC)
    (h4 : 0 < xh) (h5 : 0 < P) (hzb : xz ≤ xb) (hzc : xz ≤ xc) (hs1 : xb + P = lam)
    (hs2 : xc + xd + xC = lam) (hs3 : xz + 2 * xh = lam) :
    OfflineBy (pinst i 8 δ
      (fun q => if q = 0 then T0 else if q ≤ 3 then T0 + ε else T0 + xz + ε)
      (fun q => if q = 0 then xz else if q = 1 then xb else if q = 2 then xc else
        if q = 3 then xd else if q = 4 then P else if q = 5 then xC else xh))
      (T0 + ε + lam) := by
  refine offline_prefix hδ0
    (fun q => if q = 0 then T0 else if q ≤ 2 then T0 + ε else if q = 3 then T0 + ε + xc else
      if q = 4 then T0 + ε + xb else if q = 5 then T0 + ε + xc + xd else
      if q = 6 then T0 + xz + ε else T0 + xz + ε + xh)
    (fun q => if q = 1 ∨ q = 4 then 0 else if q = 2 ∨ q = 3 ∨ q = 5 then 1 else 2)
    ?_ ?_ ?_ ?_ ?_
  · intro q hq; interval_cases q <;> simp <;> linarith
  · intro q q' hq hq' hne hm
    interval_cases q <;> interval_cases q' <;> simp at hne hm ⊢ <;>
      first | (left; linarith) | (right; linarith)
  · intro q hq hm; interval_cases q <;> simp at hm ⊢ <;> linarith
  · intro q hq; interval_cases q <;> simp <;> linarith
  · rw [← hT0]; linarith

theorem nlt (i k : ℕ) (h : k < 8 := by decide) : i + k < i + 8 := by omega

theorem ne_sub {i k l a b : ℕ} (ha : a - i = k) (hb : l ≤ b - i) (h : b = a)
    (hkl : k < l := by decide) : False := by omega

theorem ne_add {i k l a : ℕ} (ha : a - i = k) (h : i + l = a) (hkl : k ≠ l := by decide) :
    False := by omega

theorem le_of_sub_pos {i a l : ℕ} (h : l ≤ a - i) (hl : 0 < l := by decide) : i ≤ a := by omega

theorem split3 {x : ℕ} (h : 4 ≤ x) : x = 4 ∨ x = 5 ∨ 6 ≤ x := by omega

theorem split2 {x : ℕ} (h : 5 ≤ x) : x = 5 ∨ 6 ≤ x := by omega

theorem ge4 {i a v1 v2 v3 v4 : ℕ} (g1 : i ≤ v1) (q1 : v1 - i = 0) (g2 : i ≤ v2) (q2 : v2 - i = 1)
    (g3 : i ≤ v3) (q3 : v3 - i = 2) (g4 : i ≤ v4) (q4 : v4 - i = 3) (ga : i ≤ a)
    (h1 : a ≠ v1) (h2 : a ≠ v2) (h3 : a ≠ v3) (h4 : a ≠ v4) : 4 ≤ a - i := by
  have e1 := Nat.eq_add_of_sub_eq g1 q1; have e2 := Nat.eq_add_of_sub_eq g2 q2
  have e3 := Nat.eq_add_of_sub_eq g3 q3; have e4 := Nat.eq_add_of_sub_eq g4 q4
  clear q1 q2 q3 q4; omega

theorem ge5 {i a v1 v2 v3 v4 v5 : ℕ} (g1 : i ≤ v1) (q1 : v1 - i = 0) (g2 : i ≤ v2)
    (q2 : v2 - i = 1) (g3 : i ≤ v3) (q3 : v3 - i = 2) (g4 : i ≤ v4) (q4 : v4 - i = 3)
    (g5 : i ≤ v5) (q5 : v5 - i = 4) (ga : i ≤ a)
    (h1 : a ≠ v1) (h2 : a ≠ v2) (h3 : a ≠ v3) (h4 : a ≠ v4) (h5 : a ≠ v5) : 5 ≤ a - i := by
  have e1 := Nat.eq_add_of_sub_eq g1 q1; have e2 := Nat.eq_add_of_sub_eq g2 q2
  have e3 := Nat.eq_add_of_sub_eq g3 q3; have e4 := Nat.eq_add_of_sub_eq g4 q4
  have e5 := Nat.eq_add_of_sub_eq g5 q5
  clear q1 q2 q3 q4 q5; omega

theorem ge6 {i a v1 v2 v3 v4 v5 v6 : ℕ} (g1 : i ≤ v1) (q1 : v1 - i = 0) (g2 : i ≤ v2)
    (q2 : v2 - i = 1) (g3 : i ≤ v3) (q3 : v3 - i = 2) (g4 : i ≤ v4) (q4 : v4 - i = 3)
    (g5 : i ≤ v5) (q5 : v5 - i = 4) (g6 : i ≤ v6) (q6 : v6 - i = 5) (ga : i ≤ a)
    (h1 : a ≠ v1) (h2 : a ≠ v2) (h3 : a ≠ v3) (h4 : a ≠ v4) (h5 : a ≠ v5) (h6 : a ≠ v6) :
    6 ≤ a - i := by
  have e1 := Nat.eq_add_of_sub_eq g1 q1; have e2 := Nat.eq_add_of_sub_eq g2 q2
  have e3 := Nat.eq_add_of_sub_eq g3 q3; have e4 := Nat.eq_add_of_sub_eq g4 q4
  have e5 := Nat.eq_add_of_sub_eq g5 q5; have e6 := Nat.eq_add_of_sub_eq g6 q6
  clear q1 q2 q3 q4 q5 q6; omega

end Makespan3.AdaptivePrefix

open Makespan3.AdaptivePrefix in
set_option maxHeartbeats 4000000 in
theorem eight_chain (w : ℝ) (hw : RootW w) (β : ℕ → ℝ → ℝ)
    (hβ : ∀ k p, 0 < p → 0 ≤ β k p ∧ β k p ≤ 1)
    (m : ℝ) (hm1 : 1 - w ≤ m) (hm2 : m ≤ 201/1000) (i : ℕ)
    (hlo : ∀ j p, i ≤ j → j ≤ i + 5 → 0 < p → 1 - w ≤ β j p)
    (hhi : ∀ j p, i ≤ j → j ≤ i + 4 → 0 < p → β j p ≤ m) (P : ℝ) (hP : 0 < P)
    (Z : ℝ) (hZ : Z * (1 - m) = m * (1 + w)) (b : ℝ)
    (hb : b * (2 * w * (w * (1 + w)) - Z) = 2 * w - 1) (lam : ℝ) (hlam : lam = P / (1 - b))
    (xz : ℝ) (hxz : xz = lam * (Z * b)) (xb : ℝ) (hxb : xb = lam * b)
    (xc : ℝ) (hxc : xc = lam * (w * b)) (xd : ℝ) (hxd : xd = lam * (w * w * b))
    (xC : ℝ) (hxC : xC = lam * (1 - w * (1 + w) * b)) (xh : ℝ) (hxh : xh = lam * ((1 - Z * b) / 2))
    (δ : ℝ) (hδ0 : 0 < δ) (ε : ℝ) (hε0 : 0 < ε) (hεl : ε ≤ lam / 100)
    (T0 : ℝ) (hT0 : T0 = (i : ℝ) * δ) :
    Valid (pinst i 8 δ
      (fun q => if q = 0 then T0 else if q ≤ 3 then T0 + ε else T0 + xz + ε)
      (fun q => if q = 0 then xz else if q = 1 then xb else if q = 2 then xc else
        if q = 3 then xd else if q = 4 then P else if q = 5 then xC else xh)) ∧ OfflineBy (pinst i 8 δ
      (fun q => if q = 0 then T0 else if q ≤ 3 then T0 + ε else T0 + xz + ε)
      (fun q => if q = 0 then xz else if q = 1 then xb else if q = 2 then xc else
        if q = 3 then xd else if q = 4 then P else if q = 5 then xC else xh)) (T0 + ε + lam) ∧
    ∀ es, Runs (adaptive β) (pinst i 8 δ
      (fun q => if q = 0 then T0 else if q ≤ 3 then T0 + ε else T0 + xz + ε)
      (fun q => if q = 0 then xz else if q = 1 then xb else if q = 2 then xc else
        if q = 3 then xd else if q = 4 then P else if q = 5 then xC else xh)) es → ∃ e ∈ es,
      T0 + lam * (3/2 + β (i + 4) P + b * (1 - β (i + 4) P - w * (1 + w) + (1/2 - w) * Z)) ≤
        finish (pinst i 8 δ
      (fun q => if q = 0 then T0 else if q ≤ 3 then T0 + ε else T0 + xz + ε)
      (fun q => if q = 0 then xz else if q = 1 then xb else if q = 2 then xc else
        if q = 3 then xd else if q = 4 then P else if q = 5 then xC else xh)) e := by
  obtain ⟨hw1, hw2⟩ := w_bounds hw
  have hm0 : 0 < 1 - m := by linarith
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ :=
    sizes8 hw1 hw2 hm1 hm2 hZ hb
  obtain ⟨y, hy⟩ : ∃ y, y = β (i + 4) P := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := hy ▸ (hβ _ P hP).1
  have hym : y ≤ m := hy ▸ hhi (i + 4) P (by omega) le_rfl hP
  have hlam0 : 0 < lam := by rw [hlam]; exact div_pos hP f13
  have hlamP : lam * (1 - b) = P := by rw [hlam]; field_simp
  have S1 : 0 < xz := hxz ▸ mul_pos hlam0 f1
  have S2 : xz < xd := by rw [hxz, hxd]; exact mul_lt_mul_of_pos_left f2 hlam0
  have S3 : xd < xc := by rw [hxd, hxc]; exact mul_lt_mul_of_pos_left f3 hlam0
  have S4 : xc < xb := by rw [hxc, hxb]; exact mul_lt_mul_of_pos_left f4 hlam0
  have S5 : m * xz + m * xb + m * xc = xz := by
    rw [hxz, hxb, hxc]; linear_combination lam * f5
  have S6 : lam / 50 < xz - w * xz := by
    have := mul_lt_mul_of_pos_left f6 hlam0
    rw [hxz]; linarith
  have S7 : xz - w * xz + xb ≤ xz + xd := by
    have := mul_le_mul_of_nonneg_left f7 hlam0.le
    rw [hxz, hxb, hxd]; linarith
  have S8 : xC < P := by
    rw [hxC, ← hlamP]; exact mul_lt_mul_of_pos_left f8 hlam0
  have S9 : xh < xC := by
    rw [hxh, hxC]; exact mul_lt_mul_of_pos_left f9 hlam0
  have S10 : xC ≤ P - m * P := by
    have := mul_le_mul_of_nonneg_left f10 hlam0.le
    rw [hxC, ← hlamP]; linarith
  have S11 : w * xC = xh := by rw [hxC, hxh]; linear_combination lam * f11
  have S12 : 0 < xh := hxh ▸ mul_pos hlam0 f12
  have S13 : xc = w * xb := by rw [hxc, hxb]; ring
  have S14 : xb + P = lam := by rw [hxb, ← hlamP]; ring
  have S15 : xc + xd + xC = lam := by rw [hxc, hxd, hxC]; ring
  have S16 : xz + 2 * xh = lam := by rw [hxz, hxh]; ring
  have S17 : xz - w * xz + xb + y * P + xC + xh =
      lam * (3/2 + y + b * (1 - y - w * (1 + w) + (1/2 - w) * Z)) := by
    rw [hxz, hxb, hxC, hxh, ← hlamP]; ring
  have hmpos : 0 < m := by linarith
  have hm1' : m < 1 := by linarith
  have Sm1 : m * xz < xz := mul_lt_of_lt_one_left S1 hm1'
  have Sm2 : m * xb < xb := mul_lt_of_lt_one_left (by linarith) hm1'
  have Sm3 : 0 < m * xc := mul_pos hmpos (by linarith)
  have SmP : y * P ≤ m * P := mul_le_mul_of_nonneg_right hym hP.le
  have hy0P : 0 ≤ y * P := mul_nonneg hy0 hP.le
  have hT00 : 0 ≤ T0 := by rw [hT0]; positivity
  let rr : ℕ → ℝ := fun q => if q = 0 then T0 else if q ≤ 3 then T0 + ε else T0 + xz + ε
  let zz : ℕ → ℝ := fun q => if q = 0 then xz else if q = 1 then xb else if q = 2 then xc else
      if q = 3 then xd else if q = 4 then P else if q = 5 then xC else xh
  let I := pinst i 8 δ rr zz
  have r0 : ∀ j : Fin (i + 8), i ≤ j.val → j.val - i = 0 → I.release j = T0 := by
    intro j h h'; rw [pinst_rel j h]; simp only [rr]; rw [if_pos h']
  have r13 : ∀ j : Fin (i + 8), i ≤ j.val → 1 ≤ j.val - i → j.val - i ≤ 3 →
      I.release j = T0 + ε := by
    intro j h h' h''; rw [pinst_rel j h]; simp only [rr]; rw [if_neg (by omega), if_pos h'']
  have r47 : ∀ j : Fin (i + 8), i ≤ j.val → 4 ≤ j.val - i →
      I.release j = T0 + xz + ε := by
    intro j h h'; rw [pinst_rel j h]; simp only [rr]; rw [if_neg (by omega), if_neg (by omega)]
  have z0 : ∀ j : Fin (i + 8), i ≤ j.val → j.val - i = 0 → I.size j = xz := by
    intro j h h'; rw [pinst_size j h]; simp only [zz]; rw [if_pos h']
  have z1 : ∀ j : Fin (i + 8), i ≤ j.val → j.val - i = 1 → I.size j = xb := by
    intro j h h'; rw [pinst_size j h]; simp only [zz]; rw [if_neg (by omega), if_pos h']
  have z2 : ∀ j : Fin (i + 8), i ≤ j.val → j.val - i = 2 → I.size j = xc := by
    intro j h h'; rw [pinst_size j h]; simp only [zz]
    rw [if_neg (by omega), if_neg (by omega), if_pos h']
  have z3 : ∀ j : Fin (i + 8), i ≤ j.val → j.val - i = 3 → I.size j = xd := by
    intro j h h'; rw [pinst_size j h]; simp only [zz]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h']
  have z4 : ∀ j : Fin (i + 8), i ≤ j.val → j.val - i = 4 → I.size j = P := by
    intro j h h'; rw [pinst_size j h]; simp only [zz]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h']
  have z5 : ∀ j : Fin (i + 8), i ≤ j.val → j.val - i = 5 → I.size j = xC := by
    intro j h h'; rw [pinst_size j h]; simp only [zz]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos h']
  have z67 : ∀ j : Fin (i + 8), i ≤ j.val → 6 ≤ j.val - i → I.size j = xh := by
    intro j h h'; rw [pinst_size j h]; simp only [zz]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
  have hv : Valid I := ⟨by omega, fun j => by
    by_cases h : j.val < i
    · rw [(pinst_pre j h).1, (pinst_pre j h).2]; exact ⟨le_rfl, hδ0⟩
    · push Not at h
      rcases (show j.val - i = 0 ∨ j.val - i = 1 ∨ j.val - i = 2 ∨ j.val - i = 3 ∨
          j.val - i = 4 ∨ j.val - i = 5 ∨ 6 ≤ j.val - i by omega)
        with h' | h' | h' | h' | h' | h' | h'
      · rw [r0 j h h', z0 j h h']; exact ⟨hT00, S1⟩
      · rw [r13 j h (by omega) (by omega), z1 j h h']; exact ⟨by linarith, by linarith⟩
      · rw [r13 j h (by omega) (by omega), z2 j h h']; exact ⟨by linarith, by linarith⟩
      · rw [r13 j h (by omega) (by omega), z3 j h h']; exact ⟨by linarith, by linarith⟩
      · rw [r47 j h (by omega), z4 j h h']; exact ⟨by linarith, hP⟩
      · rw [r47 j h (by omega), z5 j h h']; exact ⟨by linarith, by linarith⟩
      · rw [r47 j h (by omega), z67 j h h']; exact ⟨by linarith, S12⟩⟩
  have hr : ∀ k h t j, I.size j = δ →
      0 ≤ adaptive β (i + 8) I k h t j ∧ adaptive β (i + 8) I k h t j ≤ 1 := by
    intro k h t j hj
    show 0 ≤ β k (I.size j) ∧ β k (I.size j) ≤ 1
    rw [hj]; exact hβ k δ hδ0
  have hpost' : ∀ j : Fin (i + 8), i ≤ j.val → T0 ≤ I.release j := by
    intro j h
    rcases (show j.val - i = 0 ∨ (1 ≤ j.val - i ∧ j.val - i ≤ 3) ∨ 4 ≤ j.val - i by omega)
      with h' | h' | h'
    · rw [r0 j h h']
    · rw [r13 j h h'.1 h'.2]; linarith
    · rw [r47 j h h']; linarith
  have hoff := off_eight (i := i) (xb := xb) (xc := xc) (xC := xC) hδ0 hT0 hε0 S1
    (by linarith) (by linarith) S12 hP (by linarith) (by linarith) S14 S15 S16
  refine ⟨hv, hoff, fun es hes => ?_⟩
  obtain ⟨pre, post, s, hsplit, -, hpost, hinv⟩ :=
    prefix_phase (T0 := T0) hδ0 hT0.symm.le (fun j h => pinst_pre j h) hpost'
      hr i 0 _ es (by omega) (inv_initial i 8 δ) hes
  have hp0 := inv_pending hinv
  have hnd0 := hinv.2.2.2.1
  have hcnt : s.count = i := hinv.1
  have hready : ∀ m, s.ready m ≤ T0 := fun m => by rw [hT0]; exact hinv.2.1 m
  have hlock : s.lockEnd ≤ T0 := by rw [hT0]; exact hinv.2.2.1
  -- dispatch 1: the job z at T0
  have hj0 : (⟨i, by omega⟩ : Fin (i + 8)) ∈ s.pending := (hp0 _).2 le_rfl
  obtain ⟨e1, es1, rfl, c1, rest1⟩ := exec_cons hpost (List.ne_nil_of_mem hj0)
  have g1 := (hp0 e1.job).1 c1.pending
  have t1 : e1.time = T0 := by
    apply le_antisymm
    · have := c1.earliest _ hj0 0
      rw [r0 _ le_rfl (by simp)] at this
      exact this.trans (max_le le_rfl (max_le (hready 0) hlock))
    · have := c1.released
      rcases (show e1.job.val - i = 0 ∨ (1 ≤ e1.job.val - i ∧ e1.job.val - i ≤ 3) ∨
        4 ≤ e1.job.val - i by omega) with h | h | h
      · rw [r0 _ g1 h] at this; exact this
      · rw [r13 _ g1 h.1 h.2] at this; linarith
      · rw [r47 _ g1 h] at this; linarith
  have q1 : e1.job.val - i = 0 := by
    by_contra h
    have := c1.released
    rcases (show (1 ≤ e1.job.val - i ∧ e1.job.val - i ≤ 3) ∨ 4 ≤ e1.job.val - i by omega)
      with h' | h'
    · rw [r13 _ g1 h'.1 h'.2, t1] at this; linarith
    · rw [r47 _ g1 h', t1] at this; linarith
  have s1 : I.size e1.job = xz := z0 _ g1 q1
  obtain ⟨u1, hu1⟩ : ∃ u, u = β i xz := ⟨_, rfl⟩
  have b1 : 1 - w ≤ u1 ∧ u1 ≤ m :=
    ⟨hu1 ▸ hlo i xz le_rfl (by omega) S1, hu1 ▸ hhi i xz le_rfl (by omega) S1⟩
  have L1 : (afterDispatch (adaptive β) I s e1).lockEnd = T0 + u1 * xz := by
    rw [adaptive_lock, hcnt, s1, t1, ← hu1]
  obtain ⟨hp1, hnd1⟩ := pend_step (e := e1) (r := adaptive β) (I := I) hp0 hnd0
  have R1 : ∀ m', (afterDispatch (adaptive β) I s e1).ready m' =
      if m' = e1.machine then T0 + xz else s.ready m' := by
    intro m'; rw [ready_after, t1, s1]
  have uz1 : u1 * xz ≤ m * xz := mul_le_mul_of_nonneg_right b1.2 S1.le
  have uz0 : (1 - w) * xz ≤ u1 * xz := mul_le_mul_of_nonneg_right b1.1 S1.le
  -- dispatch 2: the job b at the end of the first lock
  have hj2 : (⟨i + 1, by omega⟩ : Fin (i + 8)) ∈ (afterDispatch (adaptive β) I s e1).pending :=
    (hp1 _).2 ⟨by show i ≤ i + 1; omega, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
  obtain ⟨e2, es2, rfl, c2, rest2⟩ := exec_cons rest1 (List.ne_nil_of_mem hj2)
  obtain ⟨g2, n21⟩ := (hp1 e2.job).1 c2.pending
  obtain ⟨m', hm'1, -⟩ := third_machine e1.machine e1.machine
  have t2 : e2.time = T0 + u1 * xz := by
    apply le_antisymm
    · have := c2.earliest _ hj2 m'
      rw [r13 _ (by simp) (by simp) (by simp), R1, if_neg hm'1, L1] at this
      exact this.trans (max_le (by linarith) (max_le (by linarith [hready m']) le_rfl))
    · have := c2.lockExpired; rw [L1] at this; exact this
  have q2 : e2.job.val - i = 1 := by
    have hl := c2.longest _ hj2 (by rw [r13 _ (by simp) (by simp) (by simp), t2]; linarith)
    rw [z1 _ (by simp) (by simp)] at hl
    have hrel := c2.released
    have hne : e2.job.val ≠ e1.job.val := fun h => n21 (Fin.ext h)
    rcases (show e2.job.val - i = 1 ∨ e2.job.val - i = 2 ∨ e2.job.val - i = 3 ∨
        4 ≤ e2.job.val - i by omega) with h | h | h | h
    · exact h
    · rw [z2 _ g2 h] at hl; linarith
    · rw [z3 _ g2 h] at hl; linarith
    · rw [r47 _ g2 h, t2] at hrel; linarith
  have s2 : I.size e2.job = xb := z1 _ g2 q2
  obtain ⟨u2, hu2⟩ : ∃ u, u = β (i + 1) xb := ⟨_, rfl⟩
  have b2 : 1 - w ≤ u2 ∧ u2 ≤ m :=
    ⟨hu2 ▸ hlo (i + 1) xb (by omega) (by omega) (by linarith),
      hu2 ▸ hhi (i + 1) xb (by omega) (by omega) (by linarith)⟩
  have L2 : (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I s e1) e2).lockEnd =
      e2.time + u2 * xb := by
    rw [adaptive_lock, adaptive_count, hcnt, s2, ← hu2]
  have ub1 : u2 * xb ≤ m * xb := mul_le_mul_of_nonneg_right b2.2 (by linarith)
  have ub0 : (1 - w) * xb ≤ u2 * xb := mul_le_mul_of_nonneg_right b2.1 (by linarith)
  have m21 : e2.machine ≠ e1.machine := by
    intro h; have := c2.machineReady; rw [R1, if_pos h, t2] at this; linarith
  obtain ⟨hp2, hnd2⟩ := pend_step (e := e2) (r := adaptive β) (I := I) hp1 hnd1
  have R2 : ∀ m', (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I s e1) e2).ready m' =
      if m' = e2.machine then e2.time + xb else
        if m' = e1.machine then T0 + xz else s.ready m' := by
    intro m'; rw [ready_after, s2, R1]
  -- dispatch 3: the job c on the third machine
  have hj3 : (⟨i + 2, by omega⟩ : Fin (i + 8)) ∈
      (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I s e1) e2).pending :=
    (hp2 _).2 ⟨⟨by show i ≤ i + 2; omega, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩,
      fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
  obtain ⟨e3, es3, rfl, c3, rest3⟩ := exec_cons rest2 (List.ne_nil_of_mem hj3)
  obtain ⟨⟨g3, n31⟩, n32⟩ := (hp2 e3.job).1 c3.pending
  obtain ⟨m'', hm''1, hm''2⟩ := third_machine e1.machine e2.machine
  have t3 : e3.time = e2.time + u2 * xb := by
    apply le_antisymm
    · have := c3.earliest _ hj3 m''
      rw [r13 _ (by simp) (by simp) (by simp), R2, if_neg hm''2, if_neg hm''1, L2] at this
      exact this.trans (max_le (by linarith) (max_le (by linarith [hready m'']) le_rfl))
    · have := c3.lockExpired; rw [L2] at this; exact this
  have q3 : e3.job.val - i = 2 := by
    have hl := c3.longest _ hj3 (by rw [r13 _ (by simp) (by simp) (by simp), t3, t2]; linarith)
    rw [z2 _ (by simp) (by simp)] at hl
    have hrel := c3.released
    have h1 : e3.job.val ≠ e1.job.val := fun h => n31 (Fin.ext h)
    have h2 : e3.job.val ≠ e2.job.val := fun h => n32 (Fin.ext h)
    rcases (show e3.job.val - i = 2 ∨ e3.job.val - i = 3 ∨ 4 ≤ e3.job.val - i by omega)
      with h | h | h
    · exact h
    · rw [z3 _ g3 h] at hl; linarith
    · rw [r47 _ g3 h, t3, t2] at hrel; linarith
  have s3 : I.size e3.job = xc := z2 _ g3 q3
  obtain ⟨u3, hu3⟩ : ∃ u, u = β (i + 2) xc := ⟨_, rfl⟩
  have b3 : u3 ≤ m := hu3 ▸ hhi (i + 2) xc (by omega) (by omega) (by linarith)
  have L3 : (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I s e1) e2) e3).lockEnd = e3.time + u3 * xc := by
    rw [adaptive_lock, adaptive_count, adaptive_count, hcnt, s3, ← hu3]
  have uc1 : u3 * xc ≤ m * xc := mul_le_mul_of_nonneg_right b3 (by linarith)
  have m31 : e3.machine ≠ e1.machine := by
    intro h; have := c3.machineReady
    rw [R2, if_neg (by rw [h]; exact Ne.symm m21), if_pos h, t3, t2] at this; linarith
  have m32 : e3.machine ≠ e2.machine := by
    intro h; have := c3.machineReady; rw [R2, if_pos h, t3] at this; linarith
  obtain ⟨hp3, hnd3⟩ := pend_step (e := e3) (r := adaptive β) (I := I) hp2 hnd2
  have R3 : ∀ m', (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I s e1) e2) e3).ready m' =
      if m' = e3.machine then e3.time + xc else
        if m' = e2.machine then e2.time + xb else
          if m' = e1.machine then T0 + xz else s.ready m' := by
    intro m'; rw [ready_after, s3, R2]
  -- dispatch 4: the job d on the first machine, at time T0 + z
  have hj4 : (⟨i + 3, nlt i 3⟩ : Fin (i + 8)) ∈ (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I s e1) e2) e3).pending :=
    (hp3 _).2 ⟨⟨⟨Nat.le_add_right i 3, fun h => ne_add q1 (congrArg Fin.val h)⟩,
      fun h => ne_add q2 (congrArg Fin.val h)⟩, fun h => ne_add q3 (congrArg Fin.val h)⟩
  obtain ⟨e4, es4, rfl, c4, rest4⟩ := exec_cons rest3 (List.ne_nil_of_mem hj4)
  obtain ⟨⟨⟨g4, n41⟩, n42⟩, n43⟩ := (hp3 e4.job).1 c4.pending
  have t4u : e4.time ≤ T0 + xz := by
    have := c4.earliest _ hj4 e1.machine
    rw [r13 _ (by simp) (by simp) (by simp), R3, if_neg (Ne.symm m31), if_neg (Ne.symm m21),
      if_pos rfl, L3] at this
    exact this.trans (max_le (by linarith) (max_le le_rfl (by linarith)))
  have q4 : e4.job.val - i = 3 := by
    have hrel := c4.released
    have h1 : e4.job.val ≠ e1.job.val := fun h => n41 (Fin.ext h)
    have h2 : e4.job.val ≠ e2.job.val := fun h => n42 (Fin.ext h)
    have h3 : e4.job.val ≠ e3.job.val := fun h => n43 (Fin.ext h)
    by_contra h
    rw [r47 _ g4 (by omega)] at hrel; linarith
  have s4 : I.size e4.job = xd := z3 _ g4 q4
  have m41 : e4.machine = e1.machine := by
    have hr4 := c4.machineReady
    rw [R3] at hr4
    rcases fin3_cover' e1.machine e2.machine e3.machine e4.machine (Ne.symm m21)
      (Ne.symm m31) (Ne.symm m32) with h | h | h
    · exact h
    · rw [if_neg (by rw [h]; exact Ne.symm m32), if_pos h, t2] at hr4; linarith
    · rw [if_pos h, t3, t2] at hr4; linarith
  have t4l : T0 + xz ≤ e4.time := by
    have hr4 := c4.machineReady
    rw [R3, if_neg (by rw [m41]; exact Ne.symm m31), if_neg (by rw [m41]; exact Ne.symm m21),
      if_pos m41] at hr4
    exact hr4
  obtain ⟨hp4, hnd4⟩ := pend_step (e := e4) (r := adaptive β) (I := I) hp3 hnd3
  have R4 : ∀ m', T0 + (xz - w * xz + xb) ≤ (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I s e1) e2) e3) e4).ready m' := by
    intro m'
    rw [ready_after, s4, R3]
    rcases fin3_cover' e1.machine e2.machine e3.machine m' (Ne.symm m21)
      (Ne.symm m31) (Ne.symm m32) with h | h | h
    · rw [if_pos (h.trans m41.symm)]; linarith
    · rw [if_neg (by rw [h, m41]; exact m21), if_neg (by rw [h]; exact Ne.symm m32), if_pos h,
        t2]; linarith
    · rw [if_neg (by rw [h, m41]; exact m31), if_pos h, t3, t2]; linarith
  -- dispatch 5: the job B, of size P
  have hq4 : ∀ j : Fin (i + 8), 4 ≤ j.val - i → j ≠ e1.job ∧ j ≠ e2.job ∧ j ≠ e3.job ∧
      j ≠ e4.job := by
    intro j hj
    exact ⟨fun h => ne_sub q1 hj (congrArg Fin.val h), fun h => ne_sub q2 hj (congrArg Fin.val h),
      fun h => ne_sub q3 hj (congrArg Fin.val h), fun h => ne_sub q4 hj (congrArg Fin.val h)⟩
  have hj5 : (⟨i + 4, nlt i 4⟩ : Fin (i + 8)) ∈ (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I s e1) e2) e3) e4).pending := by
    obtain ⟨a1, a2, a3, a4⟩ := hq4 ⟨i + 4, nlt i 4⟩ (by simp)
    exact (hp4 _).2 ⟨⟨⟨⟨Nat.le_add_right i 4, a1⟩, a2⟩, a3⟩, a4⟩
  obtain ⟨e5, es5, rfl, c5, rest5⟩ := exec_cons rest4 (List.ne_nil_of_mem hj5)
  obtain ⟨⟨⟨⟨g5, n51⟩, n52⟩, n53⟩, n54⟩ := (hp4 e5.job).1 c5.pending
  have q5' : 4 ≤ e5.job.val - i := by
    have h1 : e5.job.val ≠ e1.job.val := fun h => n51 (Fin.ext h)
    have h2 : e5.job.val ≠ e2.job.val := fun h => n52 (Fin.ext h)
    have h3 : e5.job.val ≠ e3.job.val := fun h => n53 (Fin.ext h)
    have h4 : e5.job.val ≠ e4.job.val := fun h => n54 (Fin.ext h)
    exact ge4 g1 q1 g2 q2 g3 q3 g4 q4 g5 h1 h2 h3 h4
  have t5 : T0 + (xz - w * xz + xb) ≤ e5.time := (R4 _).trans c5.machineReady
  have q5 : e5.job.val - i = 4 := by
    have hl := c5.longest _ hj5 (by rw [r47 _ (by simp) (by simp)]; linarith)
    rw [z4 _ (by simp) (by simp)] at hl
    rcases split3 q5' with h | h | h
    · exact h
    · rw [z5 _ g5 h] at hl; linarith
    · rw [z67 _ g5 h] at hl; linarith
  have s5 : I.size e5.job = P := z4 _ g5 q5
  have L5 : (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I s e1) e2) e3) e4) e5).lockEnd = e5.time + y * P := by
    rw [adaptive_lock, adaptive_count, adaptive_count, adaptive_count, adaptive_count, hcnt, s5,
      ← hy]
  obtain ⟨hp5, hnd5⟩ := pend_step (e := e5) (r := adaptive β) (I := I) hp4 hnd4
  -- dispatch 6: the job C
  have hj6 : (⟨i + 5, nlt i 5⟩ : Fin (i + 8)) ∈ (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I s e1) e2) e3) e4) e5).pending := by
    obtain ⟨a1, a2, a3, a4⟩ := hq4 ⟨i + 5, nlt i 5⟩ (by simp)
    exact (hp5 _).2 ⟨⟨⟨⟨⟨Nat.le_add_right i 5, a1⟩, a2⟩, a3⟩, a4⟩,
      fun h => ne_add q5 (congrArg Fin.val h)⟩
  obtain ⟨e6, es6, rfl, c6, rest6⟩ := exec_cons rest5 (List.ne_nil_of_mem hj6)
  obtain ⟨⟨⟨⟨⟨g6, n61⟩, n62⟩, n63⟩, n64⟩, n65⟩ := (hp5 e6.job).1 c6.pending
  have t6 : e5.time + y * P ≤ e6.time := by
    have := c6.lockExpired; rw [L5] at this; exact this
  have q6 : e6.job.val - i = 5 := by
    have h1 : e6.job.val ≠ e1.job.val := fun h => n61 (Fin.ext h)
    have h2 : e6.job.val ≠ e2.job.val := fun h => n62 (Fin.ext h)
    have h3 : e6.job.val ≠ e3.job.val := fun h => n63 (Fin.ext h)
    have h4 : e6.job.val ≠ e4.job.val := fun h => n64 (Fin.ext h)
    have h5 : e6.job.val ≠ e5.job.val := fun h => n65 (Fin.ext h)
    have hl := c6.longest _ hj6 (by rw [r47 _ (by simp) (by simp)]; linarith)
    rw [z5 _ (by simp) (by simp)] at hl
    rcases split2 (ge5 g1 q1 g2 q2 g3 q3 g4 q4 g5 q5 g6 h1 h2 h3 h4 h5) with h | h
    · exact h
    · rw [z67 _ g6 h] at hl; linarith
  have s6 : I.size e6.job = xC := z5 _ g6 q6
  obtain ⟨u6, hu6⟩ : ∃ u, u = β (i + 5) xC := ⟨_, rfl⟩
  have b6 : 1 - w ≤ u6 := hu6 ▸ hlo (i + 5) xC (Nat.le_add_right i 5) le_rfl (by linarith)
  have L6 : (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I s e1) e2) e3) e4) e5)
      e6).lockEnd = e6.time + u6 * xC := by
    rw [adaptive_lock, adaptive_count, adaptive_count, adaptive_count, adaptive_count,
      adaptive_count, hcnt, s6, ← hu6]
  have uC0 : (1 - w) * xC ≤ u6 * xC := mul_le_mul_of_nonneg_right b6 (by linarith)
  obtain ⟨hp6, hnd6⟩ := pend_step (e := e6) (r := adaptive β) (I := I) hp5 hnd5
  -- dispatch 7: the first job h
  have hj7 : (⟨i + 6, nlt i 6⟩ : Fin (i + 8)) ∈ (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I s e1) e2) e3) e4) e5)
      e6).pending := by
    obtain ⟨a1, a2, a3, a4⟩ := hq4 ⟨i + 6, nlt i 6⟩ (by simp)
    exact (hp6 _).2 ⟨⟨⟨⟨⟨⟨Nat.le_add_right i 6, a1⟩, a2⟩, a3⟩, a4⟩,
      fun h => ne_add q5 (congrArg Fin.val h)⟩, fun h => ne_add q6 (congrArg Fin.val h)⟩
  obtain ⟨e7, es7, rfl, c7, rest7⟩ := exec_cons rest6 (List.ne_nil_of_mem hj7)
  obtain ⟨⟨⟨⟨⟨⟨g7, n71⟩, n72⟩, n73⟩, n74⟩, n75⟩, n76⟩ := (hp6 e7.job).1 c7.pending
  have t7 : e6.time + u6 * xC ≤ e7.time := by
    have := c7.lockExpired; rw [L6] at this; exact this
  have q7 : 6 ≤ e7.job.val - i := by
    have h1 : e7.job.val ≠ e1.job.val := fun h => n71 (Fin.ext h)
    have h2 : e7.job.val ≠ e2.job.val := fun h => n72 (Fin.ext h)
    have h3 : e7.job.val ≠ e3.job.val := fun h => n73 (Fin.ext h)
    have h4 : e7.job.val ≠ e4.job.val := fun h => n74 (Fin.ext h)
    have h5 : e7.job.val ≠ e5.job.val := fun h => n75 (Fin.ext h)
    have h6 : e7.job.val ≠ e6.job.val := fun h => n76 (Fin.ext h)
    exact ge6 g1 q1 g2 q2 g3 q3 g4 q4 g5 q5 g6 q6 g7 h1 h2 h3 h4 h5 h6
  have s7 : I.size e7.job = xh := z67 _ g7 q7
  obtain ⟨u7, hu7⟩ : ∃ u, u = β (i + 6) xh := ⟨_, rfl⟩
  have b7 : 0 ≤ u7 := hu7 ▸ (hβ (i + 6) xh S12).1
  have L7 : (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I s e1) e2) e3) e4) e5)
      e6) e7).lockEnd = e7.time + u7 * xh := by
    rw [adaptive_lock, adaptive_count, adaptive_count, adaptive_count, adaptive_count,
      adaptive_count, adaptive_count, hcnt, s7, ← hu7]
  have uh0 : 0 ≤ u7 * xh := mul_nonneg b7 S12.le
  obtain ⟨hp7, -⟩ := pend_step (e := e7) (r := adaptive β) (I := I) hp6 hnd6
  -- dispatch 8: the second job h
  obtain ⟨j8, hj8a, hj8b⟩ : ∃ j8 : Fin (i + 8), 6 ≤ j8.val - i ∧ j8 ≠ e7.job := by
    by_cases h : (⟨i + 6, nlt i 6⟩ : Fin (i + 8)) = e7.job
    · exact ⟨⟨i + 7, nlt i 7⟩, by simp, fun h' => by
        rw [← h] at h'; simp [Fin.ext_iff] at h'⟩
    · exact ⟨⟨i + 6, nlt i 6⟩, by simp, h⟩
  have hj8 : j8 ∈ (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I s e1) e2) e3) e4) e5)
      e6) e7).pending := by
    obtain ⟨a1, a2, a3, a4⟩ := hq4 j8 (le_trans (by decide) hj8a)
    exact (hp7 _).2 ⟨⟨⟨⟨⟨⟨⟨le_of_sub_pos hj8a, a1⟩, a2⟩, a3⟩, a4⟩,
      fun h => ne_sub q5 hj8a (congrArg Fin.val h)⟩,
      fun h => ne_sub q6 hj8a (congrArg Fin.val h)⟩, hj8b⟩
  obtain ⟨e8, es8, rfl, c8, -⟩ := exec_cons rest7 (List.ne_nil_of_mem hj8)
  obtain ⟨⟨⟨⟨⟨⟨⟨g8, n81⟩, n82⟩, n83⟩, n84⟩, n85⟩, n86⟩, -⟩ := (hp7 e8.job).1 c8.pending
  have t8 : e7.time + u7 * xh ≤ e8.time := by
    have := c8.lockExpired; rw [L7] at this; exact this
  have q8 : 6 ≤ e8.job.val - i := by
    have h1 : e8.job.val ≠ e1.job.val := fun h => n81 (Fin.ext h)
    have h2 : e8.job.val ≠ e2.job.val := fun h => n82 (Fin.ext h)
    have h3 : e8.job.val ≠ e3.job.val := fun h => n83 (Fin.ext h)
    have h4 : e8.job.val ≠ e4.job.val := fun h => n84 (Fin.ext h)
    have h5 : e8.job.val ≠ e5.job.val := fun h => n85 (Fin.ext h)
    have h6 : e8.job.val ≠ e6.job.val := fun h => n86 (Fin.ext h)
    exact ge6 g1 q1 g2 q2 g3 q3 g4 q4 g5 q5 g6 q6 g8 h1 h2 h3 h4 h5 h6
  have s8 : I.size e8.job = xh := z67 _ g8 q8
  -- the last job cannot start before T0 + S + yP + C
  have hX5 : T0 + (xz - w * xz + xb) + y * P + xC ≤ e5.time + P := by linarith
  have hX6 : T0 + (xz - w * xz + xb) + y * P + xC ≤ e6.time + xC := by linarith
  have hX7 : T0 + (xz - w * xz + xb) + y * P + xC ≤ e7.time + xh := by linarith
  have hr6 := c6.machineReady
  have hr7 := c7.machineReady
  have hr8 := c8.machineReady
  rw [ready_after, s5] at hr6
  rw [ready_after, s6, ready_after, s5] at hr7
  rw [ready_after, s7, ready_after, s6, ready_after, s5] at hr8
  have hX8 : T0 + (xz - w * xz + xb) + y * P + xC ≤ e8.time := by
    by_cases a : e8.machine = e7.machine
    · rw [if_pos a] at hr8; linarith
    by_cases b' : e8.machine = e6.machine
    · rw [if_neg a, if_pos b'] at hr8; linarith
    by_cases c' : e8.machine = e5.machine
    · rw [if_neg a, if_neg b', if_pos c'] at hr8; linarith
    by_cases d' : e7.machine = e6.machine
    · rw [if_pos d'] at hr7; linarith
    by_cases e' : e7.machine = e5.machine
    · rw [if_neg d', if_pos e'] at hr7; linarith
    have h56 : e5.machine = e6.machine :=
      pigeon3 _ _ _ _ (Ne.symm c') (Ne.symm b') (Ne.symm a) e' d'
    rw [if_pos h56.symm] at hr6
    linarith
  refine ⟨e8, by rw [hsplit]; simp, ?_⟩
  show _ ≤ e8.time + I.size e8.job
  rw [s8, ← hy]
  linarith

open Makespan3.AdaptivePrefix in
theorem solution (w : ℝ) (hw : RootW w) (α : ℝ) (h0 : 1 - w ≤ α) (h1 : α ≤ 201/1000) :
    ForcedLower (sleepy α) (3/2 + α + (2*w - 1) / (2*w*(w*(1+w)) - α*(1+w)/(1-α)) *
      (1 - α - w*(1+w) + (1/2 - w) * (α*(1+w)/(1-α)))) := by
  obtain ⟨hw1, hw2⟩ := w_bounds hw
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = α * (1 + w) / (1 - α) := ⟨_, rfl⟩
  have hm0 : 0 < 1 - α := by linarith
  have hZ : Z * (1 - α) = α * (1 + w) := by rw [hZd]; field_simp
  have hK0 : 0 < 2 * w * (w * (1 + w)) - Z := kpos hw1 hw2 h0 h1 hZ
  obtain ⟨b, hbd⟩ : ∃ b, b = (2 * w - 1) / (2 * w * (w * (1 + w)) - Z) := ⟨_, rfl⟩
  have hb : b * (2 * w * (w * (1 + w)) - Z) = 2 * w - 1 := by rw [hbd, div_mul_cancel₀ _ hK0.ne']
  rw [← hZd, ← hbd]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, f13⟩ := sizes8 hw1 hw2 h0 h1 hZ hb
  intro ρ hρ
  let β : ℕ → ℝ → ℝ := fun _ _ => α
  have hβ : ∀ k p, 0 < p → 0 ≤ β k p ∧ β k p ≤ 1 := fun _ _ _ => ⟨by linarith, by linarith⟩
  obtain ⟨F, hF⟩ : ∃ F, F = 3/2 + α + b * (1 - α - w * (1 + w) + (1/2 - w) * Z) := ⟨_, rfl⟩
  have hρF : ρ < F := by rw [hF]; linarith
  have hρ1 : 0 < |ρ| + 1 := by positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (1 / 100) ((F - ρ) / (2 * (|ρ| + 1))) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hεl : ε ≤ 1 / 100 := hε ▸ min_le_left _ _
  have hεg : ε * (2 * (|ρ| + 1)) ≤ F - ρ := by
    have := min_le_right (1 / 100 : ℝ) ((F - ρ) / (2 * (|ρ| + 1)))
    rw [← hε, le_div_iff₀ (by positivity)] at this; exact this
  have hT0 : (0 : ℝ) = ((0 : ℕ) : ℝ) * 1 := by simp
  have hlam : (1 : ℝ) = (1 - b) / (1 - b) := (div_self f13.ne').symm
  obtain ⟨hv, hoff, hrun⟩ := eight_chain w hw β hβ α h0 h1 0
    (fun _ _ _ _ _ => h0) (fun _ _ _ _ _ => le_rfl) (1 - b) f13 Z hZ b hb 1 hlam
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl 1 one_pos ε hε0 (by linarith) 0 hT0
  refine ⟨_, _, _, hv, hoff, runs_exist (sleepy α) _ _ hv, fun es hes => ?_⟩
  obtain ⟨e, he, hfin⟩ := hrun es hes
  refine ⟨e, he, lt_of_lt_of_le ?_ hfin⟩
  have hρε : ρ * ε ≤ |ρ| * ε := mul_le_mul_of_nonneg_right (le_abs_self ρ) hε0.le
  have hy : β (0 + 4) (1 - b) = α := rfl
  rw [hy, ← hF]
  linarith
