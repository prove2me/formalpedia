-- Prove2me | Definitions.hex_13.hex_2b.Def_KCF_PT_A
-- name    : KCF_PT_A
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:20:54.928296+00:00
-- url     : https://prove2.me/theorems/132b216d-1e6e-4461-93dc-133f79900db6
-- title:
--   Expectation triples for randomized RAM code
-- statement:
--   Hoare-style triples for randomized RAM code that track an expected potential. For code $a$, pre- and postconditions $P,Q$, potentials $f,g$, a coin budget $K$ and a cost bound $T$, the triple states that from any state satisfying $P$ every run halts within cost $T$, reads at most $K$ coins, ends in a state satisfying $Q$, and
--
--   $$\mathbb E_{\text{coins}}[f(\text{final state})] \ge g(\text{initial state}).$$
--
--   The file proves the structural rules (consequence, sequencing, conditionals, loops, coin flips) used to reason about success probabilities of randomized algorithms.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (Lemma 3.1, decision-to-search for List Coloring), p. 8

import Mathlib
import Definitions.hex_30.hex_55.Def_KCF_Sim_G

open Classical

namespace KColoringFaster.RAM
open CongruencyTU

def PT (W : ℕ) (a : Code) (P Q : (ℕ → ℤ) → Prop) (f g : (ℕ → ℤ) → ℝ) (K T : ℕ) : Prop :=
  ∀ m : MS, P m.reg →
    (∀ c, ∃ m', Exec W c a m m' ∧ Q m'.reg ∧ m'.cost ≤ m.cost + T ∧
      m'.coinsRead ≤ m.coinsRead + K) ∧
    ∀ F : (ℕ → Bool) → MS, (∀ c, Exec W c a m (F c)) →
      g m.reg ≤ ex (m.coinsRead + K) (fun c => f (F c).reg)

theorem exec_local {W : ℕ} {a : Code} {m : MS} {F : (ℕ → Bool) → MS}
    (hF : ∀ c, Exec W c a m (F c)) (c c' : ℕ → Bool)
    (hcc : ∀ i, m.coinsRead ≤ i → i < (F c).coinsRead → c i = c' i) : F c' = F c :=
  Exec.det (hF c') ((hF c).coins c' fun j h1 h2 => (hcc j h1 h2).symm)

theorem exec_local' {W : ℕ} {a : Code} {m : MS} {F : (ℕ → Bool) → MS}
    (hF : ∀ c, Exec W c a m (F c)) (c c' : ℕ → Bool)
    (hcc : ∀ i, i < (F c).coinsRead → c i = c' i) : F c' = F c :=
  exec_local hF c c' fun i _ h2 => hcc i h2

theorem ex_run_len {W : ℕ} {a : Code} {m : MS} {F : (ℕ → Bool) → MS}
    (hF : ∀ c, Exec W c a m (F c)) (N N' : ℕ) (hN : ∀ c, (F c).coinsRead ≤ N) (hNN : N ≤ N')
    (f : MS → ℝ) : ex N' (fun c => f (F c)) = ex N (fun c => f (F c)) := by
  apply ex_depBelow N N' hNN
  intro c c' hcc
  show f (F c) = f (F c')
  rw [exec_local' hF c c' fun i hi => hcc i (lt_of_lt_of_le hi (hN c))]

theorem ex_seq_core (k0 K1 K2 : ℕ) (F1 : (ℕ → Bool) → MS) (G : MS → (ℕ → Bool) → MS)
    (f h : (ℕ → ℤ) → ℝ)
    (hF1 : ∀ c c', (∀ i, i < (F1 c).coinsRead → c i = c' i) → F1 c' = F1 c)
    (hF1K : ∀ c, (F1 c).coinsRead ≤ k0 + K1)
    (hGloc : ∀ c0 c c', (∀ i, (F1 c0).coinsRead ≤ i → i < (G (F1 c0) c).coinsRead → c i = c' i) →
      G (F1 c0) c' = G (F1 c0) c)
    (hGK : ∀ c0 c, (G (F1 c0) c).coinsRead ≤ (F1 c0).coinsRead + K2)
    (hGh : ∀ c0, h (F1 c0).reg ≤ ex ((F1 c0).coinsRead + K2) (fun c => f (G (F1 c0) c).reg)) :
    ex (k0 + K1) (fun c => h (F1 c).reg) ≤ ex (k0 + K1 + K2) (fun c => f (G (F1 c) c).reg) := by
  obtain ⟨N, hN⟩ : ∃ N, N = k0 + K1 + K2 := ⟨_, rfl⟩
  rw [← hN]
  have hStop : StopT N F1 := ⟨fun c => (hF1K c).trans (by omega), fun c c' hcc => hF1 c c' hcc⟩
  let Y : MS → (ℕ → Bool) → ℝ := fun σ c => if ∃ c0, F1 c0 = σ then f (G σ c).reg else 0
  have hY : ∀ σ, DepIn σ.coinsRead N (Y σ) := by
    intro σ c c' hcc
    by_cases hσ : ∃ c0, F1 c0 = σ
    · obtain ⟨c0, rfl⟩ := hσ
      simp only [Y, show ∃ c1, F1 c1 = F1 c0 from ⟨c0, rfl⟩, if_true]
      rw [hGloc c0 c c' fun i h1 h2 => hcc i h1 (lt_of_lt_of_le h2
        (by have := hGK c0 c; have := hF1K c0; omega))]
    · simp only [Y, hσ, if_false]
  have hB := ex_bind N F1 hStop Y hY
  have hL : ex (k0 + K1) (fun c => h (F1 c).reg) =
      ∑ σ ∈ vals N F1, pr N (fun c => F1 c = σ) * h σ.reg := by
    rw [← ex_depBelow (k0 + K1) N (by omega) _ (fun c c' hcc => by
      rw [hF1 c c' fun i hi => hcc i (lt_of_lt_of_le hi (hF1K c))])]
    rw [ex_sum_vals N F1]
    apply Finset.sum_congr rfl
    intro σ _
    have : (fun c => if F1 c = σ then h (F1 c).reg else 0) =
        fun c => h σ.reg * (if F1 c = σ then (1 : ℝ) else 0) := by
      funext c; split_ifs with hc <;> simp [hc]
    rw [this, ex_smul, mul_comm]; rfl
  have hR : ex N (fun c => f (G (F1 c) c).reg) = ex N (fun c => Y (F1 c) c) := by
    apply ex_congr; intro c
    simp only [Y, show ∃ c1, F1 c1 = F1 (extendCoins c) from ⟨_, rfl⟩, if_true]
  rw [hL, hR, hB]
  apply Finset.sum_le_sum
  intro σ hσ
  apply mul_le_mul_of_nonneg_left _ (pr_nonneg _ _)
  obtain ⟨c0, _, rfl⟩ := Finset.mem_image.mp hσ
  have e : ex N (Y (F1 (extendCoins c0))) =
      ex ((F1 (extendCoins c0)).coinsRead + K2) (fun c => f (G (F1 (extendCoins c0)) c).reg) := by
    rw [ex_depBelow ((F1 (extendCoins c0)).coinsRead + K2) N
      (by have := hF1K (extendCoins c0); omega) _ ?_]
    · apply ex_congr; intro c
      simp only [Y, show ∃ c1, F1 c1 = F1 (extendCoins c0) from ⟨_, rfl⟩, if_true]
    · intro c c' hcc
      simp only [Y, show ∃ c1, F1 c1 = F1 (extendCoins c0) from ⟨_, rfl⟩, if_true]
      rw [hGloc (extendCoins c0) c c' fun i _ h2 =>
        hcc i (lt_of_lt_of_le h2 (hGK _ c))]
  rw [e]
  exact hGh _

theorem Exec.ite_inv {W : ℕ} {c : ℕ → Bool} {x y : ℕ} {a b : Code} {m m' : MS}
    (h : Exec W c (.ite x y a b) m m') :
    (m.reg x ≤ m.reg y ∧ Exec W c a m.tick m') ∨
      (¬ m.reg x ≤ m.reg y ∧ ∃ m'', Exec W c b m.tick m'' ∧ m' = m''.tick) := by
  cases h with
  | iteT _ _ _ _ _ _ h e => exact Or.inl ⟨h, e⟩
  | iteF _ _ _ _ _ m'' h e => exact Or.inr ⟨h, m'', e, rfl⟩

theorem Exec.loop_inv {W : ℕ} {c : ℕ → Bool} {x y : ℕ} {body : Code} {m m' : MS}
    (h : Exec W c (.loop x y body) m m') :
    (m.reg x ≤ m.reg y ∧ ∃ m1, Exec W c body m.tick m1 ∧ Exec W c (.loop x y body) m1.tick m') ∨
      (¬ m.reg x ≤ m.reg y ∧ m' = m.tick.tick) := by
  cases h with
  | loopT _ _ _ _ m1 _ h e1 e2 => exact Or.inl ⟨h, m1, e1, e2⟩
  | loopF _ _ _ _ h => exact Or.inr ⟨h, rfl⟩

namespace PT

variable {W : ℕ}

theorem mono {a : Code} {P P' Q Q' : (ℕ → ℤ) → Prop} {f f' g g' : (ℕ → ℤ) → ℝ} {K T T' : ℕ}
    (h : PT W a P Q f g K T) (hP : ∀ r, P' r → P r) (hQ : ∀ r, Q r → Q' r)
    (hf : ∀ r, Q r → f r ≤ f' r) (hg : ∀ r, P' r → g' r ≤ g r) (hT : T ≤ T') :
    PT W a P' Q' f' g' K T' := by
  intro m hm
  obtain ⟨h1, h2⟩ := h m (hP _ hm)
  refine ⟨fun c => ?_, fun F hF => ?_⟩
  · obtain ⟨m', e, q, hc, hk⟩ := h1 c
    exact ⟨m', e, hQ _ q, by omega, hk⟩
  · refine (hg _ hm).trans ((h2 F hF).trans (ex_mono fun c => hf _ ?_))
    obtain ⟨m', e, q, _, _⟩ := h1 (extendCoins c)
    rw [Exec.det (hF _) e]; exact q

theorem coinsK {a : Code} {P Q : (ℕ → ℤ) → Prop} {f g : (ℕ → ℤ) → ℝ} {K K' T : ℕ}
    (h : PT W a P Q f g K T) (hK : K ≤ K') : PT W a P Q f g K' T := by
  intro m hm
  obtain ⟨h1, h2⟩ := h m hm
  refine ⟨fun c => ?_, fun F hF => ?_⟩
  · obtain ⟨m', e, q, hc, hk⟩ := h1 c
    exact ⟨m', e, q, hc, by omega⟩
  · have hN : ∀ c, (F c).coinsRead ≤ m.coinsRead + K := fun c => by
      obtain ⟨m', e, _, _, hk⟩ := h1 c
      rw [Exec.det (hF c) e]; exact hk
    rw [ex_run_len hF (m.coinsRead + K) (m.coinsRead + K') hN (by omega) (fun m => f m.reg)]
    exact h2 F hF

theorem of_HT {a : Code} {P Q : (ℕ → ℤ) → Prop} {f g : (ℕ → ℤ) → ℝ} {T : ℕ}
    (h : ∀ r0, P r0 → HT W a (· = r0) (fun r => Q r ∧ g r0 ≤ f r) T) :
    PT W a P Q f g 0 T := by
  intro m hm
  refine ⟨fun c => ?_, fun F hF => ?_⟩
  · obtain ⟨m', e, ⟨q, _⟩, hc, hk⟩ := h m.reg hm c m rfl
    exact ⟨m', e, q, hc, by omega⟩
  · rw [← ex_const (m.coinsRead + 0) (g m.reg)]
    apply ex_mono; intro c
    obtain ⟨m', e, ⟨_, hg⟩, _, _⟩ := h m.reg hm (extendCoins c) m rfl
    rw [Exec.det (hF _) e]; exact hg

theorem seq {a b : Code} {P R Q : (ℕ → ℤ) → Prop} {f h g : (ℕ → ℤ) → ℝ} {K1 K2 T1 T2 : ℕ}
    (h1 : PT W a P R h g K1 T1) (h2 : PT W b R Q f h K2 T2) :
    PT W (.seq a b) P Q f g (K1 + K2) (T1 + T2) := by
  intro m hm
  obtain ⟨h11, h12⟩ := h1 m hm
  refine ⟨fun c => ?_, fun F hF => ?_⟩
  · obtain ⟨m1, e1, r1, c1, k1⟩ := h11 c
    obtain ⟨m2, e2, q2, c2, k2⟩ := (h2 m1 r1).1 c
    exact ⟨m2, .seq _ _ _ _ _ e1 e2, q2, by omega, by omega⟩
  · let F1 : (ℕ → Bool) → MS := fun c => Classical.choose (h11 c)
    have hF1 : ∀ c, Exec W c a m (F1 c) ∧ R (F1 c).reg ∧ (F1 c).cost ≤ m.cost + T1 ∧
        (F1 c).coinsRead ≤ m.coinsRead + K1 := fun c => Classical.choose_spec (h11 c)
    let G : MS → (ℕ → Bool) → MS := fun σ c =>
      if hR : R σ.reg then Classical.choose ((h2 σ hR).1 c) else σ
    have hG : ∀ σ (hR : R σ.reg) c, Exec W c b σ (G σ c) ∧ Q (G σ c).reg ∧
        (G σ c).cost ≤ σ.cost + T2 ∧ (G σ c).coinsRead ≤ σ.coinsRead + K2 := by
      intro σ hR c
      simp only [G, hR, dif_pos]
      exact Classical.choose_spec ((h2 σ hR).1 c)
    have hFe : ∀ c, F c = G (F1 c) c := by
      intro c
      cases hF c with
      | seq _ _ _ m2' _ ea eb =>
        have e1 : m2' = F1 c := Exec.det ea (hF1 c).1
        subst e1
        exact Exec.det eb (hG _ (hF1 c).2.1 c).1
    have step1 := h12 F1 fun c => (hF1 c).1
    have core := ex_seq_core m.coinsRead K1 K2 F1 G f h
      (fun c c' hcc => exec_local' (fun c => (hF1 c).1) c c' hcc)
      (fun c => (hF1 c).2.2.2)
      (fun c0 c c' hcc => exec_local (fun c => (hG _ (hF1 c0).2.1 c).1) c c' hcc)
      (fun c0 c => (hG _ (hF1 c0).2.1 c).2.2.2)
      (fun c0 => (h2 (F1 c0) (hF1 c0).2.1).2 _ fun c => (hG _ (hF1 c0).2.1 c).1)
    rw [show m.coinsRead + (K1 + K2) = m.coinsRead + K1 + K2 by omega]
    simp only [hFe]
    exact step1.trans core

theorem ite {x y : ℕ} {a b : Code} {P Q : (ℕ → ℤ) → Prop} {f g : (ℕ → ℤ) → ℝ} {K T1 T2 : ℕ}
    (h1 : PT W a (fun r => P r ∧ r x ≤ r y) Q f g K T1)
    (h2 : PT W b (fun r => P r ∧ ¬ r x ≤ r y) Q f g K T2) :
    PT W (.ite x y a b) P Q f g K (T1 + T2 + 2) := by
  intro m hm
  by_cases hxy : m.reg x ≤ m.reg y
  · obtain ⟨h11, h12⟩ := h1 m.tick ⟨hm, hxy⟩
    refine ⟨fun c => ?_, fun F hF => ?_⟩
    · obtain ⟨m', e, q, hc, hk⟩ := h11 c
      exact ⟨m', .iteT _ _ _ _ _ _ hxy e, q, by simp [MS.tick] at hc; omega, hk⟩
    · have hF' : ∀ c, Exec W c a m.tick (F c) := by
        intro c
        rcases Exec.ite_inv (hF c) with ⟨_, e⟩ | ⟨hn, _⟩
        · exact e
        · exact absurd hxy hn
      exact h12 F hF'
  · obtain ⟨h21, h22⟩ := h2 m.tick ⟨hm, hxy⟩
    refine ⟨fun c => ?_, fun F hF => ?_⟩
    · obtain ⟨m', e, q, hc, hk⟩ := h21 c
      exact ⟨m'.tick, .iteF _ _ _ _ _ _ hxy e, q, by simp [MS.tick] at hc ⊢; omega, hk⟩
    · let F2 : (ℕ → Bool) → MS := fun c => Classical.choose (h21 c)
      have hF2 : ∀ c, Exec W c b m.tick (F2 c) := fun c => (Classical.choose_spec (h21 c)).1
      have hFe : ∀ c, F c = (F2 c).tick := by
        intro c
        rcases Exec.ite_inv (hF c) with ⟨hn, _⟩ | ⟨_, m'', e, he⟩
        · exact absurd hn hxy
        · rw [he, Exec.det e (hF2 c)]
      have := h22 F2 hF2
      simp only [hFe]
      exact this

theorem loop {x y : ℕ} {body : Code} (Inv : ℕ → (ℕ → ℤ) → Prop) (g : ℕ → (ℕ → ℤ) → ℝ)
    {Kb Tb : ℕ}
    (hstop : ∀ r, Inv 0 r → ¬ r x ≤ r y) (hgo : ∀ k r, Inv (k + 1) r → r x ≤ r y)
    (hbody : ∀ k, PT W body (Inv (k + 1)) (Inv k) (g k) (g (k + 1)) Kb Tb) :
    ∀ k, PT W (.loop x y body) (Inv k) (Inv 0) (g 0) (g k) (k * Kb) (k * (Tb + 2) + 2) := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hn := hstop _ hm
    refine ⟨fun c => ⟨m.tick.tick, .loopF _ _ _ _ hn, hm, by simp [MS.tick], by simp [MS.tick]⟩,
      fun F hF => ?_⟩
    have hFe : ∀ c, F c = m.tick.tick := by
      intro c
      rcases Exec.loop_inv (hF c) with ⟨h, _⟩ | ⟨_, he⟩
      · exact absurd h hn
      · exact he
    simp only [hFe, MS.tick, ex_const, le_refl]
  | succ k ih =>
    intro m hm
    have hg0 := hgo k _ hm
    obtain ⟨hb1, hb2⟩ := hbody k m.tick hm
    refine ⟨fun c => ?_, fun F hF => ?_⟩
    · obtain ⟨m1, e1, i1, c1, k1⟩ := hb1 c
      obtain ⟨m2, e2, i2, c2, k2⟩ := (ih m1.tick i1).1 c
      refine ⟨m2, .loopT _ _ _ _ _ _ hg0 e1 e2, i2, ?_, ?_⟩
      · simp [MS.tick] at c1 c2; rw [Nat.succ_mul]; nlinarith
      · simp [MS.tick] at k1 k2; rw [Nat.succ_mul]; omega
    · let F1 : (ℕ → Bool) → MS := fun c => Classical.choose (hb1 c)
      have hF1 : ∀ c, Exec W c body m.tick (F1 c) ∧ Inv k (F1 c).reg ∧
          (F1 c).cost ≤ m.tick.cost + Tb ∧ (F1 c).coinsRead ≤ m.tick.coinsRead + Kb :=
        fun c => Classical.choose_spec (hb1 c)
      let G : MS → (ℕ → Bool) → MS := fun σ c =>
        if hR : Inv k σ.reg then Classical.choose ((ih σ.tick hR).1 c) else σ
      have hG : ∀ σ (hR : Inv k σ.reg) c, Exec W c (.loop x y body) σ.tick (G σ c) ∧
          Inv 0 (G σ c).reg ∧ (G σ c).coinsRead ≤ σ.tick.coinsRead + k * Kb := by
        intro σ hR c
        simp only [G, hR, dif_pos]
        have := Classical.choose_spec ((ih σ.tick hR).1 c)
        exact ⟨this.1, this.2.1, this.2.2.2⟩
      have hFe : ∀ c, F c = G (F1 c) c := by
        intro c
        rcases Exec.loop_inv (hF c) with ⟨_, m1', eb, el⟩ | ⟨hn, _⟩
        · have e1 : m1' = F1 c := Exec.det eb (hF1 c).1
          subst e1
          exact Exec.det el (hG _ (hF1 c).2.1 c).1
        · exact absurd hg0 hn
      have step1 := hb2 F1 fun c => (hF1 c).1
      have core := ex_seq_core m.coinsRead Kb (k * Kb) F1 G (g 0) (g k)
        (fun c c' hcc => exec_local' (fun c => (hF1 c).1) c c' hcc)
        (fun c => (hF1 c).2.2.2)
        (fun c0 c c' hcc => exec_local (fun c => (hG _ (hF1 c0).2.1 c).1) c c' hcc)
        (fun c0 c => (hG _ (hF1 c0).2.1 c).2.2)
        (fun c0 => (ih (F1 c0).tick (hF1 c0).2.1).2 _ fun c => (hG _ (hF1 c0).2.1 c).1)
      rw [show m.coinsRead + (k + 1) * Kb = m.coinsRead + Kb + k * Kb by rw [Nat.succ_mul]; ring]
      simp only [hFe]
      exact step1.trans core

end PT

theorem ex_coin (k0 : ℕ) (φ : Bool → ℝ) :
    ex (k0 + 1) (fun c => φ (c k0)) = (φ true + φ false) / 2 := by
  unfold ex
  rw [sum_split k0 1]
  have e : ∀ (u : Fin k0 → Bool) (v : Fin 1 → Bool), extendCoins (Fin.append u v) k0 = v 0 := by
    intro u v
    simp only [extendCoins, show k0 < k0 + 1 by omega, dif_pos]
    have := Fin.append_right u v 0
    simpa [Fin.natAdd] using this
  simp only [e]
  have e2 : ∑ v : Fin 1 → Bool, φ (v 0) = φ true + φ false :=
    (Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) (fun v => φ (v 0)) φ (fun x => rfl)).trans
      (Fintype.sum_bool _)
  simp only [e2, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [pow_succ]
  field_simp

theorem PT.coin {W : ℕ} (d : ℕ) (P : (ℕ → ℤ) → Prop) (f : (ℕ → ℤ) → ℝ) (hW : 1 ≤ W) :
    PT W (.op (.coin d)) P (fun r => ∃ r0, P r0 ∧ ∃ z : ℤ, (z = 0 ∨ z = 1) ∧ r = Function.update r0 d z)
      f (fun r => (f (Function.update r d 1) + f (Function.update r d 0)) / 2) 1 1 := by
  intro m hm
  have hb : ∀ c : ℕ → Bool, AllBnd W m.reg → AllBnd W (opApply c (.coin d) m).reg := by
    intro c h
    simp only [opApply, MS.set]
    apply allBnd_update h
    split_ifs <;> simp <;> omega
  refine ⟨fun c => ⟨_, .op _ m rfl (hb c), ⟨m.reg, hm, if c m.coinsRead then 1 else 0,
    by split_ifs <;> simp, by simp [opApply, MS.set]⟩, by simp [opApply, MS.set],
    by simp [opApply, MS.set]⟩, fun F hF => ?_⟩
  have hFe : ∀ c, F c = opApply c (.coin d) m := fun c => Exec.det (hF c) (.op _ m rfl (hb c))
  simp only [hFe, opApply, MS.set]
  have := ex_coin m.coinsRead (fun b => f (Function.update m.reg d (if b then 1 else 0)))
  refine le_of_eq ?_
  rw [this]
  simp

end KColoringFaster.RAM


