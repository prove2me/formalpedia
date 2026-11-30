-- Prove2me | solution 1 for BipartiteVRM.Competitive.Proof.causal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:07:38.446466+00:00
-- url     : https://prove2.me/submissions/c813673b-6562-42b2-8415-f5b5270fdf75

import Theorems.hex_af.hex_8e.Thm_BipartiteVRM_Competitive_Proof_engine_inv
import Theorems.hex_a9.hex_85.Thm_BipartiteVRM_Competitive_Proof_step_cases
import Theorems.hex_b7.hex_31.Thm_BipartiteVRM_Competitive_Proof_exec_correct

set_option autoImplicit false

open BipartiteVRM.Competitive

namespace CAUS

theorem samePrefix_symm {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (I : Input X) (J : Input Y) (t : ℝ) (h : SamePrefix I J t) : SamePrefix J I t := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.symm, ?_, ?_⟩
  · intro v hv; rw [← h1] at hv; exact (h2 v hv).symm
  · intro u hu v hv; rw [← h1] at hu hv; exact (h3 u hu v hv).symm

theorem mem_arrived {X : Type*} (I : Input X) (c : ℝ) (v : Vertex) :
    v ∈ I.arrived c ↔ v ∈ I.items ∧ I.arrival v ≤ c := by
  classical
  unfold Input.arrived
  simp

theorem arrived_sub {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (I : Input X) (J : Input Y) (t c : ℝ) (h : SamePrefix I J t) (hc : c ≤ t) (v : Vertex)
    (hv : v ∈ I.arrived c) : v ∈ J.arrived c := by
  rw [mem_arrived] at hv
  have hvt : v ∈ I.arrived t := (mem_arrived I t v).2 ⟨hv.1, le_trans hv.2 hc⟩
  have hvJ := hvt
  rw [h.1] at hvJ
  rw [mem_arrived] at hvJ ⊢
  exact ⟨hvJ.1, by rw [← h.2.1 v hvt]; exact hv.2⟩

theorem arrived_eq {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (I : Input X) (J : Input Y) (t c : ℝ) (h : SamePrefix I J t) (hc : c ≤ t) :
    I.arrived c = J.arrived c := by
  ext v
  exact ⟨arrived_sub I J t c h hc v, arrived_sub J I t c (samePrefix_symm I J t h) hc v⟩

theorem reveal_eq {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (I : Input X) (J : Input Y) (t : ℝ) (h : SamePrefix I J t) (b : View)
    (hb : b.clock ≤ t) : reveal I b = reveal J b := by
  have hA := arrived_eq I J t b.clock h hb
  have hsub : ∀ v, v ∈ I.arrived b.clock → v ∈ I.arrived t := by
    intro v hv; rw [mem_arrived] at hv ⊢; exact ⟨hv.1, le_trans hv.2 hb⟩
  unfold reveal
  simp only [hA]
  congr 1
  · funext v
    split_ifs with hv
    · rw [← hA] at hv; exact h.2.1 v (hsub v hv)
    · rfl
  · funext u v
    split_ifs with huv
    · rw [← hA] at huv; exact h.2.2 u (hsub u huv.1) v (hsub v huv.2)
    · rfl

@[simp] theorem reveal_clock {X : Type*} [MetricSpace X] (I : Input X) (b : View) :
    (reveal I b).clock = b.clock := by
  unfold reveal; rfl

@[simp] theorem recache_clock (γ : ℝ) (tie : TieRule) (h : List View) (b : View) :
    (recache γ tie h b).clock = b.clock := by
  unfold recache; rfl

theorem applyEvent_clock (γ : ℝ) (tie : TieRule) (h : List View) (b : View) (e : EventChoice) :
    (applyEvent γ tie h b e).clock = b.clock := by
  cases e with
  | arrival v => cases v <;> simp [applyEvent]
  | augmentation r =>
    simp only [applyEvent]
    split
    · rfl
    · split
      · rfl
      · simp

theorem prepared_of_choices {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (b : View)
    (hc : (choices γ (reveal I b)).Nonempty) : prepared I γ b = reveal I b := by
  unfold prepared; simp [hc]

theorem prepared_of_top {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (b : View)
    (hc : ¬ (choices γ (reveal I b)).Nonempty) (hT : nextTime I γ (reveal I b) = ⊤) :
    prepared I γ b = reveal I b := by
  unfold prepared; simp [hc, hT]

theorem prepared_of_coe {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (b : View)
    (hc : ¬ (choices γ (reveal I b)).Nonempty) (T : ℝ) (hT : nextTime I γ (reveal I b) = T) :
    prepared I γ b = reveal I { reveal I b with clock := max (reveal I b).clock T } := by
  unfold prepared; simp only [hc, hT]; rfl

noncomputable def stepOf (γ : ℝ) (tie : TieRule) (h : List View) (p : View) : View := by
  classical
  exact if hn : (choices γ p).Nonempty then applyEvent γ tie h p (tie.event h p (choices γ p) hn).val
    else p

theorem step_eq {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (tie : TieRule)
    (h : List View) (b : View) : step I γ tie h b = stepOf γ tie h (prepared I γ b) := rfl

theorem step_clock {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (tie : TieRule)
    (h : List View) (b : View) : (step I γ tie h b).clock = (prepared I γ b).clock := by
  rw [step_eq]
  unfold stepOf
  split
  · exact applyEvent_clock _ _ _ _ _
  · rfl

theorem prepared_clock_ge {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (b : View) :
    b.clock ≤ (prepared I γ b).clock := by
  by_cases hc : (choices γ (reveal I b)).Nonempty
  · rw [prepared_of_choices I γ b hc]; simp
  · cases hT : nextTime I γ (reveal I b) with
    | top => rw [prepared_of_top I γ b hc hT]; simp
    | coe T => rw [prepared_of_coe I γ b hc T hT]; simp

theorem step_congr {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (I : Input X) (J : Input Y) (γ : ℝ) (tie : TieRule) (h : List View) (b : View)
    (hp : prepared I γ b = prepared J γ b) : step I γ tie h b = step J γ tie h b := by
  rw [step_eq, step_eq, hp]

theorem inf_le_of_le {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (I : Input X) (J : Input Y) (t : ℝ) (h : SamePrefix I J t) (V : Finset Vertex)
    (hle : (I.items \ V).inf (fun v => (I.arrival v : WithTop ℝ)) ≤ (t : WithTop ℝ)) :
    (J.items \ V).inf (fun v => (J.arrival v : WithTop ℝ)) ≤
      (I.items \ V).inf (fun v => (I.arrival v : WithTop ℝ)) := by
  classical
  have hne : (I.items \ V).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    rw [hn, Finset.inf_empty] at hle
    exact absurd hle (by simp)
  obtain ⟨v, hv, hveq⟩ := Finset.exists_mem_eq_inf (I.items \ V) hne
    (fun v => (I.arrival v : WithTop ℝ))
  rw [hveq] at hle ⊢
  have hvt : v ∈ I.arrived t := by
    rw [mem_arrived]; exact ⟨(Finset.mem_sdiff.1 hv).1, by exact_mod_cast hle⟩
  have hvJ := hvt
  rw [h.1, mem_arrived] at hvJ
  have hmem : v ∈ J.items \ V := Finset.mem_sdiff.2 ⟨hvJ.1, (Finset.mem_sdiff.1 hv).2⟩
  calc (J.items \ V).inf (fun v => (J.arrival v : WithTop ℝ)) ≤ (J.arrival v : WithTop ℝ) :=
        Finset.inf_le hmem
    _ = (I.arrival v : WithTop ℝ) := by rw [h.2.1 v hvt]

theorem inf_eq_of_le {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (I : Input X) (J : Input Y) (t : ℝ) (h : SamePrefix I J t) (V : Finset Vertex)
    (hle : (I.items \ V).inf (fun v => (I.arrival v : WithTop ℝ)) ≤ (t : WithTop ℝ)) :
    (J.items \ V).inf (fun v => (J.arrival v : WithTop ℝ)) =
      (I.items \ V).inf (fun v => (I.arrival v : WithTop ℝ)) := by
  have h1 := inf_le_of_le I J t h V hle
  have h2 := inf_le_of_le J I t (samePrefix_symm I J t h) V (le_trans h1 hle)
  exact le_antisymm h1 h2

theorem min_eq_aux (AI AJ α : WithTop ℝ) (t : ℝ) (hle : min AI α ≤ (t : WithTop ℝ))
    (h1 : AI ≤ (t : WithTop ℝ) → AJ = AI) (h2 : AJ ≤ (t : WithTop ℝ) → AI = AJ) :
    min AJ α = min AI α := by
  by_cases hA : AI ≤ (t : WithTop ℝ)
  · rw [h1 hA]
  · push Not at hA
    have hα : α ≤ (t : WithTop ℝ) := by
      rcases min_le_iff.1 hle with h' | h'
      · exact absurd h' (not_le.2 hA)
      · exact h'
    have hJ : (t : WithTop ℝ) < AJ := by
      by_contra hJ
      push Not at hJ
      have := h2 hJ
      rw [this] at hA
      exact absurd hJ (not_le.2 hA)
    rw [min_eq_right (le_trans hα hA.le), min_eq_right (le_trans hα hJ.le)]

theorem nextTime_eq {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (I : Input X) (J : Input Y) (γ t : ℝ) (h : SamePrefix I J t) (b : View)
    (hle : nextTime I γ b ≤ (t : WithTop ℝ)) : nextTime J γ b = nextTime I γ b := by
  unfold nextTime nextArrival at *
  exact min_eq_aux _ _ _ t hle (inf_eq_of_le I J t h b.visible)
    (inf_eq_of_le J I t (samePrefix_symm I J t h) b.visible)

theorem prepared_agree {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (I : Input X) (J : Input Y) (γ t : ℝ) (h : SamePrefix I J t) (b : View)
    (hb : b.clock ≤ t) (hI : ¬ halted I γ b) (hJ : ¬ halted J γ b) :
    prepared I γ b = prepared J γ b ∨
      (t < (prepared I γ b).clock ∧ t < (prepared J γ b).clock) := by
  have hR := reveal_eq I J t h b hb
  by_cases hc : (choices γ (reveal I b)).Nonempty
  · left
    rw [prepared_of_choices I γ b hc, prepared_of_choices J γ b (hR ▸ hc), hR]
  · have hc' : ¬ (choices γ (reveal J b)).Nonempty := hR ▸ hc
    have hce : choices γ (reveal I b) = ∅ := Finset.not_nonempty_iff_eq_empty.1 hc
    have hce' : choices γ (reveal J b) = ∅ := Finset.not_nonempty_iff_eq_empty.1 hc'
    have hTI : nextTime I γ (reveal I b) ≠ ⊤ := fun h' => hI ⟨hce, h'⟩
    have hTJ : nextTime J γ (reveal J b) ≠ ⊤ := fun h' => hJ ⟨hce', h'⟩
    obtain ⟨TI, hTI'⟩ := WithTop.ne_top_iff_exists.1 hTI
    obtain ⟨TJ, hTJ'⟩ := WithTop.ne_top_iff_exists.1 hTJ
    rw [prepared_of_coe I γ b hc TI hTI'.symm, prepared_of_coe J γ b hc' TJ hTJ'.symm]
    have hTJ2 : (TJ : WithTop ℝ) = nextTime J γ (reveal I b) := by rw [hR]; exact hTJ'
    by_cases hTt : TI ≤ t
    · have heq := nextTime_eq I J γ t h (reveal I b) (by rw [← hTI']; exact_mod_cast hTt)
      rw [← hTJ2, ← hTI'] at heq
      have hTT : TJ = TI := by exact_mod_cast heq
      subst hTT
      rw [← hR]
      by_cases hm : max (reveal I b).clock TJ ≤ t
      · left
        exact reveal_eq I J t h _ hm
      · right
        push Not at hm
        simp only [reveal_clock]
        exact ⟨hm, hm⟩
    · push Not at hTt
      have hTJt : t < TJ := by
        by_contra hle
        push Not at hle
        have heq := nextTime_eq J I γ t (samePrefix_symm I J t h) (reveal I b)
          (by rw [← hTJ2]; exact_mod_cast hle)
        rw [← hTJ2, ← hTI'] at heq
        have : TI = TJ := by exact_mod_cast heq
        linarith
      right
      simp only [reveal_clock]
      exact ⟨lt_of_lt_of_le hTt (le_max_right _ _), lt_of_lt_of_le hTJt (le_max_right _ _)⟩

theorem prepared_halted {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (I : Input X) (J : Input Y) (γ t : ℝ) (h : SamePrefix I J t) (b : View)
    (hb : b.clock ≤ t) (hI : halted I γ b) (hJ : ¬ halted J γ b) :
    t < (prepared J γ b).clock := by
  have hR := reveal_eq I J t h b hb
  obtain ⟨hce, hT⟩ := hI
  have hc' : ¬ (choices γ (reveal J b)).Nonempty := by
    rw [← hR, hce]; simp
  have hce' : choices γ (reveal J b) = ∅ := Finset.not_nonempty_iff_eq_empty.1 hc'
  have hTJ : nextTime J γ (reveal J b) ≠ ⊤ := fun h' => hJ ⟨hce', h'⟩
  obtain ⟨TJ, hTJ'⟩ := WithTop.ne_top_iff_exists.1 hTJ
  rw [prepared_of_coe J γ b hc' TJ hTJ'.symm]
  simp only [reveal_clock]
  have hTJt : t < TJ := by
    by_contra hle
    push Not at hle
    have heq := nextTime_eq J I γ t (samePrefix_symm I J t h) (reveal J b)
      (by rw [← hTJ']; exact_mod_cast hle)
    rw [← hR, hT] at heq
    rw [hR, ← hTJ'] at heq
    exact WithTop.coe_ne_top heq.symm
  exact lt_of_lt_of_le hTJt (le_max_right _ _)

open Classical in
theorem history_succ {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (tie : TieRule) (n : ℕ) :
    history I γ tie (n + 1) = if halted I γ (state I γ tie n) then history I γ tie n
      else history I γ tie n ++ [step I γ tie (history I γ tie n) (state I γ tie n)] := rfl

open Classical in
theorem state_succ {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (tie : TieRule) (n : ℕ) :
    state I γ tie (n + 1) = if halted I γ (state I γ tie n) then state I γ tie n
      else step I γ tie (history I γ tie n) (state I γ tie n) := by
  by_cases hh : halted I γ (state I γ tie n)
  · rw [if_pos hh]
    show (history I γ tie (n + 1)).getLastD initialView = _
    rw [history_succ, if_pos hh]; rfl
  · rw [if_neg hh]
    show (history I γ tie (n + 1)).getLastD initialView = _
    rw [history_succ, if_neg hh, List.getLastD_eq_getLast?]; simp

noncomputable def out (t : ℝ) (b : View) : List MatchEvent := by
  classical
  exact b.output.filter (fun e => e.time ≤ t)

def Frozen {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (tie : TieRule) (t : ℝ) (n : ℕ) :
    Prop := t < (state I γ tie n).clock ∨ halted I γ (state I γ tie n)

theorem out_succ {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ) (tie : TieRule)
    (t : ℝ) (n : ℕ) (hc : t < (state I γ tie (n + 1)).clock) :
    out t (state I γ tie (n + 1)) = out t (state I γ tie n) := by
  rcases Proof.step_cases I γ hγ tie n with ⟨_, ho⟩ | ⟨r, s, P, -, -, -, ho, -⟩
  · unfold out; rw [ho]
  · unfold out; rw [ho]
    simp [List.filter_append, not_le.2 hc]

theorem frozen_succ {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (tie : TieRule) (t : ℝ) (n : ℕ) (hF : Frozen I γ tie t n) :
    Frozen I γ tie t (n + 1) ∧ out t (state I γ tie (n + 1)) = out t (state I γ tie n) := by
  rcases hF with hc | hh
  · have hmono := (Proof.engine_inv I γ hγ tie n).2.2.2.2.1
    have hc' : t < (state I γ tie (n + 1)).clock := lt_of_lt_of_le hc hmono
    exact ⟨Or.inl hc', out_succ I γ hγ tie t n hc'⟩
  · have hs : state I γ tie (n + 1) = state I γ tie n := by rw [state_succ, if_pos hh]
    exact ⟨by rw [Frozen, hs]; exact Or.inr hh, by rw [hs]⟩

theorem sim {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (I : Input X) (J : Input Y) (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) (t : ℝ)
    (h : SamePrefix I J t) (n : ℕ) :
    history I γ tie n = history J γ tie n ∨
      (Frozen I γ tie t n ∧ Frozen J γ tie t n ∧
        out t (state I γ tie n) = out t (state J γ tie n)) := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rcases ih with hE | ⟨hFI, hFJ, ho⟩
    · have hs : state J γ tie n = state I γ tie n := by unfold state; rw [hE]
      by_cases hb : (state I γ tie n).clock ≤ t
      · by_cases haI : halted I γ (state I γ tie n)
        · by_cases haJ : halted J γ (state I γ tie n)
          · left
            rw [history_succ, history_succ, if_pos haI, hs, if_pos haJ, hE]
          · right
            have hsI : state I γ tie (n + 1) = state I γ tie n := by rw [state_succ, if_pos haI]
            have hsJ : state J γ tie (n + 1) = step J γ tie (history I γ tie n) (state I γ tie n) := by
              rw [state_succ, hs, if_neg haJ, ← hE]
            have hcJ : t < (state J γ tie (n + 1)).clock := by
              rw [hsJ, step_clock]; exact prepared_halted I J γ t h _ hb haI haJ
            refine ⟨Or.inr (by rw [hsI]; exact haI), Or.inl hcJ, ?_⟩
            rw [hsI, out_succ J γ hγ tie t n hcJ, hs]
        · by_cases haJ : halted J γ (state I γ tie n)
          · right
            have hsJ : state J γ tie (n + 1) = state I γ tie n := by
              rw [state_succ, hs, if_pos haJ]
            have hsI : state I γ tie (n + 1) = step I γ tie (history I γ tie n) (state I γ tie n) := by
              rw [state_succ, if_neg haI]
            have hcI : t < (state I γ tie (n + 1)).clock := by
              rw [hsI, step_clock]
              exact prepared_halted J I γ t (samePrefix_symm I J t h) _ hb haJ haI
            refine ⟨Or.inl hcI, Or.inr (by rw [hsJ]; exact haJ), ?_⟩
            rw [hsJ, out_succ I γ hγ tie t n hcI]
          · have hsI : state I γ tie (n + 1) = step I γ tie (history I γ tie n) (state I γ tie n) := by
              rw [state_succ, if_neg haI]
            have hsJ : state J γ tie (n + 1) = step J γ tie (history I γ tie n) (state I γ tie n) := by
              rw [state_succ, hs, if_neg haJ, ← hE]
            by_cases heq : step I γ tie (history I γ tie n) (state I γ tie n) =
                step J γ tie (history I γ tie n) (state I γ tie n)
            · left
              rw [history_succ, history_succ, if_neg haI, hs, if_neg haJ, ← hE, heq]
            · rcases prepared_agree I J γ t h _ hb haI haJ with hp | ⟨h1, h2⟩
              · exact absurd (step_congr I J γ tie _ _ hp) heq
              · right
                have hcI : t < (state I γ tie (n + 1)).clock := by rw [hsI, step_clock]; exact h1
                have hcJ : t < (state J γ tie (n + 1)).clock := by rw [hsJ, step_clock]; exact h2
                refine ⟨Or.inl hcI, Or.inl hcJ, ?_⟩
                rw [out_succ I γ hγ tie t n hcI, out_succ J γ hγ tie t n hcJ, hs]
      · push Not at hb
        right
        have hFI : Frozen I γ tie t n := Or.inl hb
        have hFJ : Frozen J γ tie t n := Or.inl (by rw [hs]; exact hb)
        obtain ⟨hFI', hoI⟩ := frozen_succ I γ hγ tie t n hFI
        obtain ⟨hFJ', hoJ⟩ := frozen_succ J γ hγ tie t n hFJ
        exact ⟨hFI', hFJ', by rw [hoI, hoJ, hs]⟩
    · right
      obtain ⟨hFI', hoI⟩ := frozen_succ I γ hγ tie t n hFI
      obtain ⟨hFJ', hoJ⟩ := frozen_succ J γ hγ tie t n hFJ
      exact ⟨hFI', hFJ', by rw [hoI, hoJ, ho]⟩

theorem history_const {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (tie : TieRule) (n : ℕ)
    (hh : halted I γ (state I γ tie n)) : ∀ k, history I γ tie (n + k) = history I γ tie n := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs : state I γ tie (n + k) = state I γ tie n := by unfold state; rw [ih]
    rw [← Nat.add_assoc, history_succ, hs, if_pos hh, ih]

theorem state_stop {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ) (tie : TieRule)
    (N : ℕ) (hN : stopIndex I γ tie ≤ N) :
    state I γ tie N = state I γ tie (stopIndex I γ tie) := by
  classical
  have hex := (Proof.exec_correct I γ hγ tie).1
  have hh : halted I γ (state I γ tie (stopIndex I γ tie)) := by
    unfold stopIndex
    rw [dif_pos hex]
    exact Nat.find_spec hex
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  unfold state
  rw [history_const I γ tie _ hh k]

theorem outputThrough_eq {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (tie : TieRule)
    (t : ℝ) : outputThrough I γ tie t = out t (state I γ tie (stopIndex I γ tie)) := rfl

end CAUS

theorem solution.{u, v} (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) : Causal.{u, v} γ tie := by
  intro X Y _ _ I J t _ h
  set N := stopIndex I γ tie + stopIndex J γ tie
  rw [CAUS.outputThrough_eq, CAUS.outputThrough_eq,
    ← CAUS.state_stop I γ hγ tie N (Nat.le_add_right _ _),
    ← CAUS.state_stop J γ hγ tie N (Nat.le_add_left _ _)]
  rcases CAUS.sim I J γ hγ tie t h N with hE | ⟨_, _, ho⟩
  · have hs : state I γ tie N = state J γ tie N := by unfold state; rw [hE]
    rw [hs]
  · exact ho
