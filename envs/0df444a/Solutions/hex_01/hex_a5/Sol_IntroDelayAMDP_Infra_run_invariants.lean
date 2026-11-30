-- Prove2me | solution 1 for IntroDelayAMDP.Infra.run_invariants
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:38:06.401273+00:00
-- url     : https://prove2.me/submissions/c4941cb7-f26a-4d96-b767-c9c6350973f6

import Mathlib
import Definitions.hex_87.hex_17.Def_IntroDelayAMDP_LayeredSpace
import Definitions.hex_b6.hex_cb.Def_IntroDelayAMDP_runState
import Definitions.hex_a7.hex_7f.Def_IntroDelayAMDP_alg1Policy
import Definitions.hex_ae.hex_8f.Def_IntroDelayAMDP_alg1Traj
import Definitions.hex_c0.hex_03.Def_IntroDelayAMDP_alg1Ind
import Definitions.hex_79.hex_8c.Def_IntroDelayAMDP_alg1QLow
import Definitions.hex_da.hex_5a.Def_IntroDelayAMDP_alg1BonusQ
import Definitions.hex_75.hex_59.Def_IntroDelayAMDP_alg1Unfinished
import Definitions.hex_0c.hex_bc.Def_IntroDelayAMDP_alg1WHat
import Definitions.hex_2b.hex_5d.Def_IntroDelayAMDP_lossToGo
namespace IntroDelayAMDP.Infra.RunAux
open Classical IntroDelayAMDP

variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
  (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ) (p : AlgParams)

noncomputable def tauOf (σ : AlgState St A) (c : EpisodeCoins St A) : ℕ → St × A :=
  sampleTraj L P (expPolicy p.eta σ.cumG) c.act c.nxt (Classical.arbitrary A)

def startP (σ : AlgState St A) (κ : ℕ) (c : EpisodeCoins St A) (s : St) (a : A) : Prop :=
  tauOf L P p σ c (L.layer s) = (s, a) ∧
    p.theta ≤ qLow L (confSet L p.beta σ.obs) (expPolicy p.eta σ.cumG) s a ∧
      (((Finset.range κ).filter (fun k => σ.active k s a)).card : ℝ) < p.nu

def succP (σ : AlgState St A) (c : EpisodeCoins St A) (k : ℕ) (s : St) (a : A) : Prop :=
  c.acc k s a < min 1 (accProb (σ.pol k) (expPolicy p.eta σ.cumG)
      (fun i : Fin (L.layer s + 1) => tauOf L P p σ c i)) ∧ tauOf L P p σ c (L.layer s) = (s, a)

def stopP (σ : AlgState St A) (c : EpisodeCoins St A) (k : ℕ) (s : St) (a : A) : Prop :=
  ¬ succP L P p σ c k s a ∧ c.stop k s a < p.gamma

variable (σ : AlgState St A) (κ : ℕ) (c : EpisodeCoins St A)

local notation "Stp" => algStep L P ℓ p (Classical.arbitrary A) σ κ c

theorem st_active (k : ℕ) (s : St) (a : A) : (Stp).active k s a ↔
    if k = κ then startP L P p σ κ c s a else σ.active k s a ∧
      ¬ (succP L P p σ c k s a ∨ stopP L P p σ c k s a ∨
        (if σ.active k s a then σ.w k s a + 1 else σ.w k s a) = p.M) := Iff.rfl

theorem st_started (k : ℕ) (s : St) (a : A) : (Stp).started k s a ↔
    if k = κ then startP L P p σ κ c s a else σ.started k s a := Iff.rfl

theorem st_w (k : ℕ) (s : St) (a : A) : (Stp).w k s a =
    if k = κ then 0 else (if σ.active k s a then σ.w k s a + 1 else σ.w k s a) := rfl

theorem st_piece (k : ℕ) (s : St) (a : A) : (Stp).piece k s a =
    if k = κ then (if startP L P p σ κ c s a then lossToGo (ℓ κ) H (tauOf L P p σ c) (L.layer s) / 2 else 0)
    else σ.piece k s a := by
  simp only [algStep, startP, tauOf]
  congr

theorem st_ind (k κ' : ℕ) (s : St) (a : A) : (Stp).ind k κ' s a ↔
    if κ' = κ then σ.active k s a ∧ (succP L P p σ c k s a ∨ stopP L P p σ c k s a)
    else σ.ind k κ' s a := Iff.rfl

theorem st_cumG (s : St) (a : A) : (Stp).cumG s a = σ.cumG s a +
    (-bonusQ L (confSet L p.beta σ.obs) (expPolicy p.eta σ.cumG)
        (bonus p.c1 p.eta p.theta H (expPolicy p.eta σ.cumG)
          (qLow L (confSet L p.beta σ.obs) (expPolicy p.eta σ.cumG))) s a +
      ∑ k ∈ Finset.range κ, if σ.active k s a then σ.piece k s a else 0) := rfl

theorem st_visits (s : St) (a : A) : (Stp).visits s a =
    if tauOf L P p σ c (L.layer s) = (s, a) then σ.visits s a + 1 else σ.visits s a := rfl


section run
variable (ω : Tape St A K H)

local notation "R" κ => runState L P ℓ p ω κ

theorem rs_succ' (κ : ℕ) : (R (κ+1)) =
    algStep L P ℓ p (Classical.arbitrary A) (R κ) κ (coins ω κ) := rfl

theorem active_inv (hM : 1 ≤ p.M) : ∀ κ k s a, (R κ).active k s a →
    k < κ ∧ κ ≤ k + p.M ∧ (R κ).w k s a + k + 1 = κ := by
  intro κ
  induction κ with
  | zero => intro k s a h; exact h.elim
  | succ κ ih =>
    intro k s a h
    rw [rs_succ', st_active] at h
    rw [rs_succ', st_w]
    by_cases hk : k = κ
    · subst hk; simp; omega
    · rw [if_neg hk] at h
      rw [if_neg hk, if_pos h.1]
      obtain ⟨h1, h2, h3⟩ := ih k s a h.1
      have h4 : (R κ).w k s a + 1 ≠ p.M := by
        intro he; apply h.2; right; right; rw [if_pos h.1]; exact he
      omega

theorem not_active_ge (hM : 1 ≤ p.M) (κ k : ℕ) (s : St) (a : A) (hk : κ ≤ k) :
    ¬ (R κ).active k s a := fun h => by have := (active_inv L P ℓ p ω hM κ k s a h).1; omega

theorem count_inv (hν : 0 ≤ p.nu) : ∀ κ s a, (((Finset.range κ).filter
      (fun k => (R κ).active k s a)).card : ℝ) < p.nu + 1 := by
  intro κ
  induction κ with
  | zero => intro s a; simp; linarith
  | succ κ ih =>
    intro s a
    have hsub : (Finset.range (κ+1)).filter (fun k => (R (κ+1)).active k s a) ⊆
        (if startP L P p (R κ) κ (coins ω κ) s a then
          insert κ ((Finset.range κ).filter (fun k => (R κ).active k s a))
        else (Finset.range κ).filter (fun k => (R κ).active k s a)) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have h2 := hk.2
      rw [rs_succ', st_active] at h2
      by_cases hkk : k = κ
      · subst hkk; rw [if_pos rfl] at h2; rw [if_pos h2]; exact Finset.mem_insert_self _ _
      · rw [if_neg hkk] at h2
        have : k ∈ (Finset.range κ).filter (fun k => (R κ).active k s a) := by
          simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, h2.1⟩
        split_ifs
        · exact Finset.mem_insert_of_mem this
        · exact this
    have hc := Finset.card_le_card hsub
    split_ifs at hc with hst
    · have h3 := hst.2.2
      have := (Finset.card_insert_le κ ((Finset.range κ).filter (fun k => (R κ).active k s a)))
      have : (((Finset.range (κ+1)).filter (fun k => (R (κ+1)).active k s a)).card : ℝ) ≤
          (((Finset.range κ).filter (fun k => (R κ).active k s a)).card : ℝ) + 1 := by
        exact_mod_cast hc.trans this
      have h3' : (((Finset.range κ).filter (fun k => (R κ).active k s a)).card : ℝ) < p.nu := by
        convert h3 using 4
      linarith
    · have : (((Finset.range (κ+1)).filter (fun k => (R (κ+1)).active k s a)).card : ℝ) ≤
          (((Finset.range κ).filter (fun k => (R κ).active k s a)).card : ℝ) := by exact_mod_cast hc
      exact lt_of_le_of_lt this (ih s a)


theorem frozen_started (k : ℕ) (s : St) (a : A) : ∀ n,
    ((R (k+1+n)).started k s a ↔ (R (k+1)).started k s a) := by
  intro n; induction n with
  | zero => rfl
  | succ n ih =>
    rw [show k+1+(n+1) = (k+1+n)+1 by omega, rs_succ', st_started, if_neg (by omega)]; exact ih

theorem frozen_piece (k : ℕ) (s : St) (a : A) : ∀ n,
    (R (k+1+n)).piece k s a = (R (k+1)).piece k s a := by
  intro n; induction n with
  | zero => rfl
  | succ n ih =>
    rw [show k+1+(n+1) = (k+1+n)+1 by omega, rs_succ', st_piece, if_neg (by omega)]; exact ih

theorem frozen_ind (k κ : ℕ) (s : St) (a : A) : ∀ n,
    ((R (κ+1+n)).ind k κ s a ↔ (R (κ+1)).ind k κ s a) := by
  intro n; induction n with
  | zero => rfl
  | succ n ih =>
    rw [show κ+1+(n+1) = (κ+1+n)+1 by omega, rs_succ', st_ind, if_neg (by omega)]; exact ih

theorem w_zero (hM : 1 ≤ p.M) (k : ℕ) (s : St) (a : A) : ∀ κ, κ ≤ k → (R κ).w k s a = 0 := by
  intro κ; induction κ with
  | zero => intro _; rfl
  | succ κ ih =>
    intro h
    rw [rs_succ', st_w, if_neg (by omega), if_neg (not_active_ge L P ℓ p ω hM κ k s a (by omega))]
    exact ih (by omega)

theorem w_le_M (hM : 1 ≤ p.M) : ∀ κ k s a, (R κ).w k s a ≤ p.M := by
  intro κ; induction κ with
  | zero => intro k s a; exact Nat.zero_le _
  | succ κ ih =>
    intro k s a
    rw [rs_succ', st_w]
    split_ifs with h1 h2
    · exact Nat.zero_le _
    · have := active_inv L P ℓ p ω hM κ k s a h2; omega
    · exact ih k s a

theorem w_le (k : ℕ) (s : St) (a : A) : ∀ n, (R (k+1+n)).w k s a ≤ n := by
  intro n; induction n with
  | zero => rw [rs_succ', st_w, if_pos rfl]
  | succ n ih =>
    rw [show k+1+(n+1) = (k+1+n)+1 by omega, rs_succ', st_w, if_neg (by omega)]
    split_ifs <;> omega

theorem w_mono (k : ℕ) (s : St) (a : A) (n : ℕ) : ∀ m, (R (k+1+n)).w k s a ≤ (R (k+1+n+m)).w k s a := by
  intro m; induction m with
  | zero => exact le_refl _
  | succ m ih =>
    rw [show k+1+n+(m+1) = (k+1+n+m)+1 by omega, rs_succ', st_w, if_neg (by omega)]
    split_ifs <;> omega

theorem inact (k : ℕ) (s : St) (a : A) (n : ℕ) (h : ¬ (R (k+1+n)).active k s a) : ∀ m,
    ¬ (R (k+1+n+m)).active k s a ∧ (R (k+1+n+m)).w k s a = (R (k+1+n)).w k s a := by
  intro m; induction m with
  | zero => exact ⟨h, rfl⟩
  | succ m ih =>
    rw [show k+1+n+(m+1) = (k+1+n+m)+1 by omega, rs_succ', st_active, st_w]
    have hne : k ≠ k+1+n+m := by omega
    refine ⟨?_, ?_⟩
    · rw [if_neg hne]; exact fun h' => ih.1 h'.1
    · rw [if_neg hne, if_neg ih.1]; exact ih.2

theorem act_started : ∀ κ k s a, (R κ).active k s a → (R κ).started k s a := by
  intro κ; induction κ with
  | zero => intro k s a h; exact h.elim
  | succ κ ih =>
    intro k s a h
    rw [rs_succ', st_active] at h
    rw [rs_succ', st_started]
    by_cases hk : k = κ
    · rw [if_pos hk] at h ⊢; exact h
    · rw [if_neg hk] at h ⊢; exact ih k s a h.1

theorem active_k1 (k : ℕ) (s : St) (a : A) :
    ((R (k+1)).active k s a ↔ startP L P p (R k) k (coins ω k) s a) := by
  rw [rs_succ', st_active, if_pos rfl]

theorem started_k1 (k : ℕ) (s : St) (a : A) :
    ((R (k+1)).started k s a ↔ startP L P p (R k) k (coins ω k) s a) := by
  rw [rs_succ', st_started, if_pos rfl]

theorem started_K (k : ℕ) (s : St) (a : A) (hk : k < K) :
    ((R K).started k s a ↔ startP L P p (R k) k (coins ω k) s a) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ K by omega)
  have h1 := frozen_started L P ℓ p ω k s a n
  rw [← hn] at h1
  rw [h1, started_k1]

theorem ind_K (k κ : ℕ) (s : St) (a : A) (hκ : κ < K) :
    ((R K).ind k κ s a ↔ (R κ).active k s a ∧
      (succP L P p (R κ) (coins ω κ) k s a ∨ stopP L P p (R κ) (coins ω κ) k s a)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show κ + 1 ≤ K by omega)
  have h1 := frozen_ind L P ℓ p ω k κ s a n
  rw [← hn] at h1
  rw [h1, rs_succ', st_ind, if_pos rfl]


theorem piece_K (k : ℕ) (s : St) (a : A) (hk : k < K) : (R K).piece k s a =
    if startP L P p (R k) k (coins ω k) s a then
      lossToGo (ℓ k) H (tauOf L P p (R k) (coins ω k)) (L.layer s) / 2 else 0 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ K by omega)
  have h1 := frozen_piece L P ℓ p ω k s a n
  rw [← hn] at h1
  rw [h1, rs_succ', st_piece, if_pos rfl]

theorem piece_frozen_lt (k κ : ℕ) (s : St) (a : A) (hk : k < κ) (hκ : κ ≤ K) :
    (R κ).piece k s a = (R K).piece k s a := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ κ by omega)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ K by omega)
  have h1 := frozen_piece L P ℓ p ω k s a n
  have h2 := frozen_piece L P ℓ p ω k s a m
  rw [← hn] at h1; rw [← hm] at h2
  rw [h1, h2]

theorem main_inv (hM : 1 ≤ p.M) (hν : 0 ≤ p.nu) :
    (∀ κ k s a, (runState L P ℓ p ω κ).active k s a →
      k < κ ∧ κ ≤ k + p.M ∧ (runState L P ℓ p ω κ).w k s a + k + 1 = κ) ∧
    (∀ κ s a, (((Finset.range κ).filter
      (fun k => (runState L P ℓ p ω κ).active k s a)).card : ℝ) < p.nu + 1) ∧
    (∀ κ k s a, k < κ → κ < K → ((runState L P ℓ p ω κ).active k s a ↔
      ((runState L P ℓ p ω K).started k s a ∧ κ ≤ k + alg1WHat L P ℓ p ω k s a))) ∧
    (∀ k s a, alg1WHat L P ℓ p ω k s a ≤ p.M ∧
      (¬ (runState L P ℓ p ω K).started k s a → alg1WHat L P ℓ p ω k s a = 0)) ∧
    (∀ k κ s a, κ < K → alg1Ind L P ℓ p ω k κ s a → (runState L P ℓ p ω κ).active k s a) ∧
    (∀ k s a, ((Finset.range K).filter (fun κ => alg1Ind L P ℓ p ω k κ s a)).card ≤ 1) ∧
    (∀ k s a, k < K → (runState L P ℓ p ω K).piece k s a =
      if (runState L P ℓ p ω K).started k s a then
        lossToGo (ℓ k) H (alg1Traj L P ℓ p ω k) (L.layer s) / 2 else 0) ∧
    (∀ k s a, k < K → ((runState L P ℓ p ω K).started k s a ↔
      (alg1Traj L P ℓ p ω k (L.layer s) = (s, a) ∧ p.theta ≤ alg1QLow L P ℓ p ω k s a ∧
        (alg1Unfinished L P ℓ p ω k s a : ℝ) < p.nu))) ∧
    (∀ κ s a, κ < K → (runState L P ℓ p ω (κ + 1)).cumG s a =
      (runState L P ℓ p ω κ).cumG s a + (-alg1BonusQ L P ℓ p ω κ s a +
        ∑ k ∈ Finset.range κ,
          if (runState L P ℓ p ω κ).active k s a then (runState L P ℓ p ω K).piece k s a else 0)) ∧
    (∀ s a, (runState L P ℓ p ω 0).cumG s a = 0) ∧
    (∀ κ s a, κ ≤ K → (runState L P ℓ p ω κ).visits s a =
      ((Finset.range κ).filter (fun k => alg1Traj L P ℓ p ω k (L.layer s) = (s, a))).card) := by
  refine ⟨active_inv L P ℓ p ω hM, count_inv L P ℓ p ω hν, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, ?_⟩
  · -- conj 3
    intro κ k s a hk hκ
    constructor
    · intro h
      have hst : (R κ).started k s a := act_started L P ℓ p ω κ k s a h
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ κ by omega)
      have h1 := frozen_started L P ℓ p ω k s a n
      rw [← hn] at h1
      refine ⟨(started_K L P ℓ p ω k s a (by omega)).2 ((started_k1 L P ℓ p ω k s a).1 (h1.1 hst)), ?_⟩
      have hw := (active_inv L P ℓ p ω hM κ k s a h).2.2
      have hw1 : (R (κ+1)).w k s a = κ - k := by
        rw [rs_succ', st_w, if_neg (by omega), if_pos h]; omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show κ + 1 ≤ K by omega)
      have h2 := w_mono L P ℓ p ω k s a (κ - k) m
      rw [show k + 1 + (κ - k) = κ + 1 by omega, ← hm] at h2
      unfold alg1WHat; omega
    · rintro ⟨hst, hle⟩
      by_contra hna
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ κ by omega)
      rw [hn] at hna
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show κ ≤ K by omega)
      have h2 := (inact L P ℓ p ω k s a n hna m).2
      rw [← hn, ← hm] at h2
      have h3 := w_le L P ℓ p ω k s a n
      rw [← hn] at h3
      unfold alg1WHat at hle; omega
  · intro k s a
    refine ⟨w_le_M L P ℓ p ω hM K k s a, fun hns => ?_⟩
    unfold alg1WHat
    by_cases hk : k < K
    · have hna : ¬ (R (k+1+0)).active k s a := by
        intro h; exact hns ((started_K L P ℓ p ω k s a hk).2 ((active_k1 L P ℓ p ω k s a).1 h))
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show k + 1 + 0 ≤ K by omega)
      have h2 := (inact L P ℓ p ω k s a 0 hna m).2
      rw [← hm] at h2
      rw [h2, rs_succ', st_w, if_pos rfl]
    · exact w_zero L P ℓ p ω hM k s a K (by omega)
  · intro k κ s a hκ h
    unfold alg1Ind at h
    exact ((ind_K L P ℓ p ω k κ s a hκ).1 h).1
  · intro k s a
    rw [Finset.card_le_one]
    intro κ1 h1 κ2 h2
    simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
    unfold alg1Ind at h1 h2
    have key : ∀ x y, x < K → y < K → x < y → (R K).ind k x s a → (R K).ind k y s a → False := by
      intro x y hx hy hxy hix hiy
      obtain ⟨hax, hfx⟩ := (ind_K L P ℓ p ω k x s a hx).1 hix
      have hay := ((ind_K L P ℓ p ω k y s a hy).1 hiy).1
      have hkx := (active_inv L P ℓ p ω hM x k s a hax).1
      have hn1 : ¬ (R (x+1)).active k s a := by
        rw [rs_succ', st_active, if_neg (by omega)]
        exact fun h => h.2 (hfx.elim Or.inl (fun h' => Or.inr (Or.inl h')))
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ x + 1 by omega)
      rw [hn] at hn1
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show x + 1 ≤ y by omega)
      have h3 := (inact L P ℓ p ω k s a n hn1 m).1
      rw [← hn, ← hm] at h3
      exact h3 hay
    rcases lt_trichotomy κ1 κ2 with h | h | h
    · exact (key _ _ h1.1 h2.1 h h1.2 h2.2).elim
    · exact h
    · exact (key _ _ h2.1 h1.1 h h2.2 h1.2).elim
  · intro k s a hk
    rw [piece_K L P ℓ p ω k s a hk]
    have := started_K L P ℓ p ω k s a hk
    by_cases h : startP L P p (R k) k (coins ω k) s a
    · rw [if_pos h, if_pos (this.2 h)]; rfl
    · rw [if_neg h, if_neg (fun h' => h (this.1 h'))]
  · intro k s a hk
    rw [started_K L P ℓ p ω k s a hk]
    exact Iff.rfl
  · intro κ s a hκ
    rw [rs_succ', st_cumG]
    congr 2
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [piece_frozen_lt L P ℓ p ω k κ s a (Finset.mem_range.1 hk) hκ.le]
  · intro κ s a _
    clear ‹κ ≤ K›
    induction κ with
    | zero => rfl
    | succ κ ih =>
      rw [rs_succ', st_visits, Finset.range_add_one, Finset.filter_insert]
      have hnm : κ ∉ (Finset.range κ).filter (fun k => alg1Traj L P ℓ p ω k (L.layer s) = (s, a)) := by
        simp
      rw [show tauOf L P p (R κ) (coins ω κ) = alg1Traj L P ℓ p ω κ from rfl]
      by_cases h : alg1Traj L P ℓ p ω κ (L.layer s) = (s, a)
      · simp only [h, if_true, Finset.card_insert_of_notMem hnm, ih]
      · simp only [h, if_false, ih]

end run
end IntroDelayAMDP.Infra.RunAux

open IntroDelayAMDP IntroDelayAMDP.Infra.RunAux in
open Classical in
theorem solution {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H K : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ)
    (p : AlgParams) (hM : 1 ≤ p.M) (hν : 0 ≤ p.nu) (ω : Tape St A K H) :
    -- an active estimate was started `w + 1` episodes ago and has made `w < M` attempts
    (∀ κ k s a, (runState L P ℓ p ω κ).active k s a →
      k < κ ∧ κ ≤ k + p.M ∧ (runState L P ℓ p ω κ).w k s a + k + 1 = κ) ∧
    -- the number of unfinished estimates of a pair stays below `ν + 1`
    (∀ κ s a, (((Finset.range κ).filter
      (fun k => (runState L P ℓ p ω κ).active k s a)).card : ℝ) < p.nu + 1) ∧
    -- an estimate is active exactly in the episodes `k + 1, …, k + ŵ`
    (∀ κ k s a, k < κ → κ < K → ((runState L P ℓ p ω κ).active k s a ↔
      ((runState L P ℓ p ω K).started k s a ∧ κ ≤ k + alg1WHat L P ℓ p ω k s a))) ∧
    -- an estimate that does not start makes no attempt, and `ŵ ≤ M`
    (∀ k s a, alg1WHat L P ℓ p ω k s a ≤ p.M ∧
      (¬ (runState L P ℓ p ω K).started k s a → alg1WHat L P ℓ p ω k s a = 0)) ∧
    -- the finishing indicators: only attempts can finish, and at most once
    (∀ k κ s a, κ < K → alg1Ind L P ℓ p ω k κ s a → (runState L P ℓ p ω κ).active k s a) ∧
    (∀ k s a, ((Finset.range K).filter (fun κ => alg1Ind L P ℓ p ω k κ s a)).card ≤ 1) ∧
    -- the pieces and the start rule
    (∀ k s a, k < K → (runState L P ℓ p ω K).piece k s a =
      if (runState L P ℓ p ω K).started k s a then
        lossToGo (ℓ k) H (alg1Traj L P ℓ p ω k) (L.layer s) / 2 else 0) ∧
    (∀ k s a, k < K → ((runState L P ℓ p ω K).started k s a ↔
      (alg1Traj L P ℓ p ω k (L.layer s) = (s, a) ∧ p.theta ≤ alg1QLow L P ℓ p ω k s a ∧
        (alg1Unfinished L P ℓ p ω k s a : ℝ) < p.nu))) ∧
    -- the received losses
    (∀ κ s a, κ < K → (runState L P ℓ p ω (κ + 1)).cumG s a =
      (runState L P ℓ p ω κ).cumG s a + (-alg1BonusQ L P ℓ p ω κ s a +
        ∑ k ∈ Finset.range κ,
          if (runState L P ℓ p ω κ).active k s a then (runState L P ℓ p ω K).piece k s a else 0)) ∧
    (∀ s a, (runState L P ℓ p ω 0).cumG s a = 0) ∧
    -- the visit counts
    (∀ κ s a, κ ≤ K → (runState L P ℓ p ω κ).visits s a =
      ((Finset.range κ).filter (fun k => alg1Traj L P ℓ p ω k (L.layer s) = (s, a))).card) := by
  exact main_inv L P ℓ p ω hM hν
