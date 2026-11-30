-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.NetEOL.penalty_to_lag
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:38:16.614312+00:00
-- url     : https://prove2.me/submissions/c0d17dd7-55ae-4eb0-b6a4-ba655227b4bb

import Mathlib
import Definitions.hex_a0.hex_b7.Def_NetworkEquilibriumCLS_LinearNash_NetEOL

namespace NetworkEquilibriumCLS.LinearNash.NetEOL.PLAux
open Finset NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.NetEOL

theorem inc_sum (G : Network) (π : Fin G.vertices → ℚ) (e : Fin G.edges) :
    ∑ v, inc G v e * π v = π (G.tail e) - π (G.head e) := by
  simp [inc, sub_mul, Finset.sum_sub_distrib, ite_mul]

theorem sum_S_inc (G : Network) (S : Finset (Fin G.vertices)) (x : Fin G.edges → ℚ) :
    ∑ v ∈ S, ∑ e, inc G v e * x e =
      ∑ e, x e * ((if G.tail e ∈ S then 1 else 0) - (if G.head e ∈ S then 1 else 0)) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e _
  simp only [inc, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    mul_sub, mul_ite, mul_one, mul_zero]

theorem sum_S_dem (G : Network) (S : Finset (Fin G.vertices)) (i : Fin G.players) :
    ∑ v ∈ S, dem G i v = (if G.source i ∈ S then 1 else 0) - (if G.sink i ∈ S then 1 else 0) := by
  simp only [dem, Finset.sum_sub_distrib, Finset.sum_ite_eq]

theorem path_cross (G : Network) (i : Fin G.players) (es : List (Fin G.edges)) (hp : IsPath G i es)
    (P : Fin G.vertices → Prop) (hs : ¬ P (G.source i)) (ht : P (G.sink i)) :
    ∃ e, ¬ P (G.tail e) ∧ P (G.head e) := by
  obtain ⟨vs, -, hlen, hhd, hlast, hstep⟩ := hp
  have h0 : vs[0]? = some (G.source i) := by rw [← List.head?_eq_getElem?]; exact hhd
  have hL : vs[es.length]? = some (G.sink i) := by
    rw [List.getLast?_eq_getElem?] at hlast; rw [hlen] at hlast; simpa using hlast
  have key : ∀ n, n ≤ es.length → (∀ u, vs[n]? = some u → P u) → ∃ e, ¬ P (G.tail e) ∧ P (G.head e) := by
    intro n
    induction n with
    | zero => intro _ h; exact absurd (h _ h0) hs
    | succ n ih =>
      intro hn h
      by_cases hc : ∀ u, vs[n]? = some u → P u
      · exact ih (by omega) hc
      · push Not at hc
        obtain ⟨u, hu, hPu⟩ := hc
        obtain ⟨h1, h2⟩ := hstep ⟨n, by omega⟩
        refine ⟨es[n], ?_, h _ h2⟩
        rw [hu] at h1; cases h1; exact hPu
  exact key _ le_rfl (fun u hu => by rw [hL] at hu; cases hu; exact ht)

theorem gap_exists {V : ℕ} (f : Fin V → ℚ) (g : ℚ) (hg : 0 < g) (v0 : Fin V)
    (hv0 : (V : ℚ) * g < f v0) :
    ∃ θ : ℚ, 0 ≤ θ ∧ (∀ v, f v ≤ θ ∨ θ + g < f v) ∧ ∃ v, θ < f v := by
  by_contra hcon
  push Not at hcon
  have hw : ∀ k : Fin V, ∃ v, (k.val : ℚ) * g < f v ∧ f v ≤ (k.val : ℚ) * g + g := by
    intro k
    by_contra hne
    push Not at hne
    have h := hcon ((k.val : ℚ) * g) (by positivity) (fun v => by
      by_cases hv : f v ≤ (k.val : ℚ) * g
      · exact Or.inl hv
      · exact Or.inr (hne v (lt_of_not_ge hv))) v0
    have hk : (k.val : ℚ) + 1 ≤ V := by exact_mod_cast k.2
    nlinarith
  choose w hw using hw
  have hinj : Function.Injective w := by
    intro k k' hkk
    have a := hw k; have b := hw k'
    rw [hkk] at a
    have h1 : (k.val : ℚ) < k'.val + 1 := by
      by_contra hc; push Not at hc; nlinarith
    have h2 : (k'.val : ℚ) < k.val + 1 := by
      by_contra hc; push Not at hc; nlinarith
    have h1' : k.val < k'.val + 1 := by exact_mod_cast h1
    have h2' : k'.val < k.val + 1 := by exact_mod_cast h2
    exact Fin.ext (by omega)
  obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.mp hinj) v0
  have a := hw k
  rw [hk] at a
  have hk' : (k.val : ℚ) + 1 ≤ V := by exact_mod_cast k.2
  nlinarith

theorem pi_bound (G : Network) (i : Fin G.players) (hpath : ∃ es, IsPath G i es)
    (x A : Fin G.edges → ℚ) (π : Fin G.vertices → ℚ) (C M ε : ℚ) (hC : 0 ≤ C)
    (hM : 0 < M) (hε : ε < 1) (hA : ∀ e, 0 ≤ A e ∧ A e ≤ C)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1 ∧
      (0 < x e → A e + (π (G.tail e) - π (G.head e)) ≤ ε) ∧
      (x e < 1 → -ε ≤ A e + (π (G.tail e) - π (G.head e))))
    (hπ : ∀ v, π v = M * (∑ e, inc G v e * x e - dem G i v)) :
    ∀ v, |π v| ≤ G.vertices * (C + 1) := by
  obtain ⟨es, hes⟩ := hpath
  have hsumS : ∀ S : Finset (Fin G.vertices), ∑ v ∈ S, π v = M * (∑ e, x e *
      ((if G.tail e ∈ S then 1 else 0) - (if G.head e ∈ S then 1 else 0)) -
      ((if G.source i ∈ S then 1 else 0) - (if G.sink i ∈ S then 1 else 0))) := by
    intro S
    rw [Finset.sum_congr rfl (fun v _ => hπ v), ← Finset.mul_sum, Finset.sum_sub_distrib, sum_S_inc,
      sum_S_dem]
  have top : ∀ v0, π v0 ≤ G.vertices * (C + 1) := by
    intro v0; by_contra hv0; push Not at hv0
    obtain ⟨θ, hθ, hgap, v1, hv1⟩ := gap_exists π (C + 1) (by linarith) v0 hv0
    set S := univ.filter (fun v => θ < π v) with hS
    have hmem : ∀ v, v ∈ S ↔ θ < π v := by intro v; simp [hS]
    have hT : ∀ e, x e * ((if G.tail e ∈ S then 1 else 0) - (if G.head e ∈ S then 1 else 0)) ≤ 0 ∧
        (G.tail e ∉ S → G.head e ∈ S →
          x e * ((if G.tail e ∈ S then 1 else 0) - (if G.head e ∈ S then 1 else 0)) = -1) := by
      intro e
      obtain ⟨hx0, hx1, hxp, hxn⟩ := hx e
      obtain ⟨hA0, hA1⟩ := hA e
      by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S
      · simp [ht, hh]
      · have h1 := (hmem _).1 ht
        have h2 : ¬ θ < π (G.head e) := fun h => hh ((hmem _).2 h)
        have h3 : θ + (C + 1) < π (G.tail e) := (hgap _).resolve_left (by linarith)
        have hx00 : x e = 0 := by
          by_contra hne
          have := hxp (lt_of_le_of_ne hx0 (Ne.symm hne)); push Not at h2; linarith
        simp [ht, hh, hx00]
      · have h1 := (hmem _).1 hh
        have h2 : ¬ θ < π (G.tail e) := fun h => ht ((hmem _).2 h)
        have h3 : θ + (C + 1) < π (G.head e) := (hgap _).resolve_left (by linarith)
        have hx11 : x e = 1 := by
          by_contra hne
          have := hxn (lt_of_le_of_ne hx1 hne); push Not at h2; linarith
        simp [ht, hh, hx11]
      · simp [ht, hh]
    have hpos : 0 < ∑ v ∈ S, π v :=
      Finset.sum_pos (fun v hv => by have := (hmem v).1 hv; linarith) ⟨v1, (hmem v1).2 hv1⟩
    rw [hsumS S] at hpos
    have hTle : ∑ e, x e * ((if G.tail e ∈ S then 1 else 0) - (if G.head e ∈ S then 1 else 0)) ≤ 0 :=
      Finset.sum_nonpos (fun e _ => (hT e).1)
    by_cases hst : G.sink i ∈ S ∧ G.source i ∉ S
    · obtain ⟨e0, he1, he2⟩ := path_cross G i es hes (fun v => v ∈ S) hst.2 hst.1
      have hle : ∑ e, x e * ((if G.tail e ∈ S then 1 else 0) - (if G.head e ∈ S then 1 else 0)) ≤ -1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0), (hT e0).2 he1 he2]
        have := Finset.sum_nonpos (s := univ.erase e0) (fun e _ => (hT e).1)
        linarith
      rw [if_pos hst.1, if_neg hst.2] at hpos
      nlinarith
    · have hb : 0 ≤ ((if G.source i ∈ S then 1 else 0) - (if G.sink i ∈ S then 1 else 0) : ℚ) := by
        by_cases h1 : G.source i ∈ S <;> by_cases h2 : G.sink i ∈ S <;> simp [h1, h2] at hst ⊢
      nlinarith
  have bot : ∀ v0, -(G.vertices * (C + 1)) ≤ π v0 := by
    intro v0; by_contra hv0; push Not at hv0
    obtain ⟨θ, hθ, hgap, v1, hv1⟩ := gap_exists (fun v => -π v) (C + 1) (by linarith) v0 (by linarith)
    set S := univ.filter (fun v => θ < -π v) with hS
    have hmem : ∀ v, v ∈ S ↔ θ < -π v := by intro v; simp [hS]
    have hT : ∀ e, 0 ≤ x e * ((if G.tail e ∈ S then 1 else 0) - (if G.head e ∈ S then 1 else 0)) ∧
        (G.tail e ∈ S → G.head e ∉ S →
          x e * ((if G.tail e ∈ S then 1 else 0) - (if G.head e ∈ S then 1 else 0)) = 1) := by
      intro e
      obtain ⟨hx0, hx1, hxp, hxn⟩ := hx e
      obtain ⟨hA0, hA1⟩ := hA e
      by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S
      · simp [ht, hh]
      · have h1 := (hmem _).1 ht
        have h2 : ¬ θ < -π (G.head e) := fun h => hh ((hmem _).2 h)
        have h3 : θ + (C + 1) < -π (G.tail e) := (hgap _).resolve_left (by linarith)
        have hx11 : x e = 1 := by
          by_contra hne
          have := hxn (lt_of_le_of_ne hx1 hne); push Not at h2; linarith
        simp [ht, hh, hx11]
      · have h1 := (hmem _).1 hh
        have h2 : ¬ θ < -π (G.tail e) := fun h => ht ((hmem _).2 h)
        have h3 : θ + (C + 1) < -π (G.head e) := (hgap _).resolve_left (by linarith)
        have hx00 : x e = 0 := by
          by_contra hne
          have := hxp (lt_of_le_of_ne hx0 (Ne.symm hne)); push Not at h2; linarith
        simp [ht, hh, hx00]
      · simp [ht, hh]
    have hneg : ∑ v ∈ S, π v < 0 :=
      Finset.sum_neg (fun v hv => by have := (hmem v).1 hv; linarith) ⟨v1, (hmem v1).2 hv1⟩
    rw [hsumS S] at hneg
    have hTge : 0 ≤ ∑ e, x e * ((if G.tail e ∈ S then 1 else 0) - (if G.head e ∈ S then 1 else 0)) :=
      Finset.sum_nonneg (fun e _ => (hT e).1)
    by_cases hst : G.source i ∈ S ∧ G.sink i ∉ S
    · obtain ⟨e0, he1, he2⟩ := path_cross G i es hes (fun v => v ∉ S) (by simpa using hst.1) hst.2
      have hge : 1 ≤ ∑ e, x e * ((if G.tail e ∈ S then 1 else 0) - (if G.head e ∈ S then 1 else 0)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0), (hT e0).2 (by simpa using he1) he2]
        have := Finset.sum_nonneg (s := univ.erase e0) (fun e _ => (hT e).1)
        linarith
      rw [if_pos hst.1, if_neg hst.2] at hneg
      nlinarith
    · have hb : ((if G.source i ∈ S then 1 else 0) - (if G.sink i ∈ S then 1 else 0) : ℚ) ≤ 0 := by
        by_cases h1 : G.source i ∈ S <;> by_cases h2 : G.sink i ∈ S <;> simp [h1, h2] at hst ⊢
      nlinarith
  intro v
  exact abs_le.mpr ⟨bot v, top v⟩


def gq {m : ℕ} (p : Quadratic m) (w : Fin m → ℚ) (k : Fin m) : ℚ := ∑ j, p.Q k j * w j + p.c k

theorem gq_cast {m : ℕ} (p : Quadratic m) (w : Fin m → ℚ) (k : Fin m) :
    sourceGradient p (fun j => (w j : ℝ)) k = (gq p w k : ℝ) := by
  simp [sourceGradient, gq]

theorem snap_err (S : ℕ) (hS : 1 ≤ S) (r : ℚ) : |snap S r - r| ≤ 1 / (2 * S) := by
  have hS0 : (0 : ℚ) < S := by exact_mod_cast hS
  unfold snap
  have h1 := Int.floor_le (r * S + 1 / 2)
  have h2 := Int.lt_floor_add_one (r * S + 1 / 2)
  have e : (⌊r * S + 1 / 2⌋ : ℚ) / S - r = ((⌊r * S + 1 / 2⌋ : ℚ) - r * S) / S := by
    field_simp
  rw [e, abs_div, abs_of_pos hS0, div_le_iff₀ hS0,
    show 1 / (2 * (S : ℚ)) * S = 1 / 2 by field_simp, abs_le]
  constructor <;> linarith

theorem snap_zero (S : ℕ) : snap S 0 = 0 := by
  unfold snap
  have : ⌊(0 : ℚ) * S + 1 / 2⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  rw [this]; simp

theorem snap_one (S : ℕ) (hS : 1 ≤ S) : snap S 1 = 1 := by
  have hS0 : (0 : ℚ) < S := by exact_mod_cast hS
  unfold snap
  have : ⌊(1 : ℚ) * S + 1 / 2⌋ = (S : ℤ) := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  rw [this]; push_cast; field_simp

theorem snap_mem (S : ℕ) (hS : 1 ≤ S) (r : ℚ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    0 ≤ snap S r ∧ snap S r ≤ 1 := by
  have hS0 : (0 : ℚ) < S := by exact_mod_cast hS
  unfold snap
  constructor
  · apply div_nonneg _ hS0.le
    exact_mod_cast Int.floor_nonneg.mpr (by positivity)
  · rw [div_le_one hS0]
    have : ⌊r * S + 1 / 2⌋ ≤ (S : ℤ) := by
      rw [Int.floor_le_iff]; push_cast; nlinarith
    exact_mod_cast this

theorem snap_kkt {m : ℕ} (p : Quadratic m) (w : Fin m → ℚ) (S : ℕ) (hS : 1 ≤ S) (δ η : ℚ)
    (hw : ∀ k, 0 ≤ w k ∧ w k ≤ 1 ∧ (0 < w k → gq p w k ≤ δ) ∧ (w k < 1 → -δ ≤ gq p w k))
    (hη : ∀ k, (∑ j, |p.Q k j|) / (2 * S) ≤ η) :
    ∀ k, 0 ≤ snap S (w k) ∧ snap S (w k) ≤ 1 ∧
      (0 < snap S (w k) → gq p (fun j => snap S (w j)) k ≤ δ + η) ∧
      (snap S (w k) < 1 → -(δ + η) ≤ gq p (fun j => snap S (w j)) k) := by
  have hS0 : (0 : ℚ) < S := by exact_mod_cast hS
  have hdiff : ∀ k, |gq p (fun j => snap S (w j)) k - gq p w k| ≤ η := by
    intro k
    have e : gq p (fun j => snap S (w j)) k - gq p w k = ∑ j, p.Q k j * (snap S (w j) - w j) := by
      unfold gq; rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans ?_ (hη k))
    rw [Finset.sum_div]
    apply Finset.sum_le_sum; intro j _
    rw [abs_mul]
    calc |p.Q k j| * |snap S (w j) - w j| ≤ |p.Q k j| * (1 / (2 * S)) :=
          mul_le_mul_of_nonneg_left (snap_err S hS _) (abs_nonneg _)
      _ = |p.Q k j| / (2 * S) := by ring
  intro k
  obtain ⟨h0, h1, hp, hn⟩ := hw k
  obtain ⟨m0, m1⟩ := snap_mem S hS (w k) h0 h1
  have hd := abs_le.mp (hdiff k)
  refine ⟨m0, m1, fun hs => ?_, fun hs => ?_⟩
  · have : 0 < w k := by
      rcases h0.lt_or_eq with h | h
      · exact h
      · rw [← h, snap_zero] at hs; exact absurd hs (lt_irrefl 0)
    have := hp this; linarith
  · have : w k < 1 := by
      rcases h1.lt_or_eq with h | h
      · exact h
      · rw [h, snap_one S hS] at hs; exact absurd hs (lt_irrefl 1)
    have := hn this; linarith



def zf (G : Network) (z : Fin (G.players * G.edges) → ℚ) (i : Fin G.players) (e : Fin G.edges) : ℚ :=
  z (finProdFinEquiv (i, e))

def res (G : Network) (z : Fin (G.players * G.edges) → ℚ) (i : Fin G.players) (v : Fin G.vertices) : ℚ :=
  ∑ e, inc G v e * zf G z i e - dem G i v

def Aq (G : Network) (z : Fin (G.players * G.edges) → ℚ) (i : Fin G.players) (e : Fin G.edges) : ℚ :=
  ∑ b : Fin G.players × Fin G.edges, phiQ G (i, e) b * zf G z b.1 b.2 + G.alpha e

theorem gradP (G : Network) (M : ℚ) (z : Fin (G.players * G.edges) → ℚ) (i : Fin G.players)
    (e : Fin G.edges) :
    gq (penaltyQuad G M) z (finProdFinEquiv (i, e)) = Aq G z i e + ∑ v, inc G v e * (M * res G z i v) := by
  unfold gq
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [penaltyQuad, Equiv.symm_apply_apply, add_mul, Finset.sum_add_distrib]
  have h2 : ∑ b : Fin G.players × Fin G.edges,
      (if i = b.1 then M * ∑ v, inc G v e * inc G v b.2 else 0) * z (finProdFinEquiv b) =
      ∑ e', ∑ v, M * (inc G v e * (inc G v e' * zf G z i e')) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl (fun e' _ => ?_)
      simp only [if_true, Finset.sum_mul, Finset.mul_sum, zf]
      exact Finset.sum_congr rfl (fun v _ => by ring)
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  rw [h2]
  have h3 : ∑ v, inc G v e * (M * res G z i v) =
      ∑ e', ∑ v, M * (inc G v e * (inc G v e' * zf G z i e')) - ∑ v, M * (inc G v e * dem G i v) := by
    simp only [res, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun e' _ => Finset.sum_congr rfl (fun v _ => by ring))
    · exact Finset.sum_congr rfl (fun v _ => by ring)
  rw [h3, Aq, ← Finset.mul_sum]
  simp only [zf, Prod.mk.eta]
  ring

def lagEquiv (G : Network) : Fin (G.players * G.edges + G.players * G.vertices) ≃
    (Fin G.players × Fin G.edges) ⊕ (Fin G.players × Fin G.vertices) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)

theorem gq_lag (G : Network) (B : ℚ)
    (W : (Fin G.players × Fin G.edges) ⊕ (Fin G.players × Fin G.vertices) → ℚ)
    (k : Fin (G.players * G.edges + G.players * G.vertices)) :
    gq (lagQuad G B) (fun j => W (lagCoord G j)) k =
      ∑ s, lagQS G B (lagCoord G k) s * W s + lagCS G B (lagCoord G k) := by
  unfold gq; congr 1
  exact Equiv.sum_comp (lagEquiv G) (fun s => lagQS G B (lagCoord G k) s * W s)

def Wd (G : Network) (z : Fin (G.players * G.edges) → ℚ) :
    (Fin G.players × Fin G.edges) ⊕ (Fin G.players × Fin G.vertices) → ℚ
  | Sum.inl a => z (finProdFinEquiv a)
  | Sum.inr p => 1 / 2 + mPen G * (∑ e, inc G p.2 e * z (xIdx G p.1 e) - dem G p.1 p.2) / (2 * bQ G)

theorem lagPoint_eq (G : Network) (z : Fin (G.players * G.edges) → ℚ) :
    lagPoint G z = fun j => Wd G z (lagCoord G j) := by
  funext j; rfl

theorem gradLx (G : Network) (z : Fin (G.players * G.edges) → ℚ) (hB : bQ G ≠ 0)
    (k : Fin (G.players * G.edges + G.players * G.vertices)) (i : Fin G.players) (e : Fin G.edges)
    (hk : lagCoord G k = Sum.inl (i, e)) :
    gq (lagQuad G (bQ G)) (lagPoint G z) k = Aq G z i e + ∑ v, inc G v e * (mPen G * res G z i v) := by
  rw [lagPoint_eq, gq_lag, hk, Fintype.sum_sum_type]
  simp only [lagQS, lagCS, Wd]
  rw [Fintype.sum_prod_type (f := fun p => (if i = p.1 then 2 * bQ G * inc G p.2 e else 0) * _),
    Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp only [if_true]
  have h : ∀ v, 2 * bQ G * inc G v e * (1 / 2 + mPen G *
      (∑ e', inc G v e' * z (xIdx G i e') - dem G i v) / (2 * bQ G)) =
      bQ G * inc G v e + inc G v e * (mPen G * res G z i v) := by
    intro v; simp only [res, zf, xIdx]; field_simp
  rw [Finset.sum_congr rfl (fun v _ => h v), Finset.sum_add_distrib, ← Finset.mul_sum, Aq]
  simp only [zf, Prod.mk.eta]
  ring

theorem gradLp (G : Network) (z : Fin (G.players * G.edges) → ℚ)
    (k : Fin (G.players * G.edges + G.players * G.vertices)) (i : Fin G.players) (v : Fin G.vertices)
    (hk : lagCoord G k = Sum.inr (i, v)) :
    gq (lagQuad G (bQ G)) (lagPoint G z) k = 2 * bQ G * res G z i v := by
  rw [lagPoint_eq, gq_lag, hk, Fintype.sum_sum_type]
  simp only [lagQS, lagCS, Wd, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_prod_type (f := fun p => (if p.1 = i then 2 * bQ G * inc G v p.2 else 0) * _),
    Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp only [if_true, res, zf, mul_sub, Finset.mul_sum]
  ring_nf


theorem Aq_bounds (G : Network) (hα : ∀ e, 0 ≤ G.alpha e) (z : Fin (G.players * G.edges) → ℚ)
    (hz : ∀ a, 0 ≤ z a ∧ z a ≤ 1) (i : Fin G.players) (e : Fin G.edges) :
    0 ≤ Aq G z i e ∧ Aq G z i e ≤ cMax G := by
  have hrow : ∀ j, ∑ e', phiQ G (i, e) (j, e') * zf G z j e' =
      if j = i then 0 else G.alpha e * zf G z j e := by
    intro j
    rw [Finset.sum_eq_single e]
    · by_cases hj : j = i
      · simp [phiQ, hj]
      · simp [phiQ, hj, Ne.symm hj]
    · intro e' _ he'; simp [phiQ, Ne.symm he']
    · simp
  have hA : Aq G z i e = ∑ j, ((if j = i then 0 else G.alpha e * zf G z j e) +
      (if j = i then G.alpha e else 0)) := by
    rw [Aq, Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    rw [Finset.sum_congr rfl (fun j _ => hrow j)]
  have hz' : ∀ j, 0 ≤ zf G z j e ∧ zf G z j e ≤ 1 := fun j => hz _
  have hα' := hα e
  constructor
  · rw [hA]; apply Finset.sum_nonneg; intro j _
    have := hz' j
    by_cases hj : j = i <;> simp [hj] <;> nlinarith
  · rw [hA]
    calc _ ≤ ∑ _j : Fin G.players, G.alpha e := Finset.sum_le_sum (fun j _ => by
            have := hz' j
            by_cases hj : j = i <;> simp [hj] <;> nlinarith)
      _ = G.players * G.alpha e := by simp
      _ ≤ cMax G := by
          unfold cMax
          exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun e _ => hα e) (Finset.mem_univ e))
            (by positivity)

end NetworkEquilibriumCLS.LinearNash.NetEOL.PLAux

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.NetEOL
  NetworkEquilibriumCLS.LinearNash.NetEOL.PLAux in
theorem solution (G : Network) (hG : NetworkValid G) (z : Fin (G.players * G.edges) → ℚ)
    (hz : ApproxQuadraticKKT (penaltyQuad G (mPen G)) ((epsQ G / 2 : ℚ) : ℝ) (fun a => (z a : ℝ))) :
    ApproxQuadraticKKT (lagQuad G (bQ G)) (epsQ G : ℝ) (fun k => (lagSnap G z k : ℝ)) ∧
    ∀ i v, 1 / 4 ≤ lagSnap G z (pIdx G i v) ∧ lagSnap G z (pIdx G i v) ≤ 3 / 4 := by
  obtain ⟨_, hV, hα, hpath⟩ := hG
  have hε0 : 0 < epsQ G := by
    unfold epsQ KKTRound.roundEps KKTRound.epsN; positivity
  have hε1 : epsQ G ≤ 1 / 2 := by
    unfold epsQ KKTRound.roundEps KKTRound.epsN
    apply one_div_le_one_div_of_le (by norm_num)
    calc (2 : ℚ) = 2 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hC : 0 ≤ cMax G := by
    unfold cMax; exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun e _ => hα e)
  have hV1 : (1 : ℚ) ≤ G.vertices := by exact_mod_cast hV
  have hpi : 1 ≤ piMax G := by unfold piMax; nlinarith
  have hB : 0 < bQ G := by unfold bQ; linarith
  have hMdef : mPen G = 4 * bQ G * piMax G / epsQ G + 1 := rfl
  have hM : 0 < mPen G := by rw [hMdef]; positivity
  have hεM : 4 * bQ G * piMax G ≤ epsQ G * mPen G := by
    rw [hMdef, mul_add, mul_div_cancel₀ _ hε0.ne']; linarith
  obtain ⟨-, hcube, hsig⟩ := hz
  have hzq : ∀ a, 0 ≤ z a ∧ z a ≤ 1 ∧ (0 < z a → gq (penaltyQuad G (mPen G)) z a ≤ epsQ G / 2) ∧
      (z a < 1 → -(epsQ G / 2) ≤ gq (penaltyQuad G (mPen G)) z a) := by
    intro a
    have hc := hcube a
    obtain ⟨h1, h2⟩ := hsig a
    dsimp only at hc h1 h2
    rw [gq_cast] at h1 h2
    refine ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2, fun h => ?_, fun h => ?_⟩
    · exact_mod_cast h1 (by exact_mod_cast h)
    · exact_mod_cast h2 (by exact_mod_cast h)
  have hz01 : ∀ a, 0 ≤ z a ∧ z a ≤ 1 := fun a => ⟨(hzq a).1, (hzq a).2.1⟩
  have hπb : ∀ i v, |mPen G * res G z i v| ≤ piMax G := by
    intro i
    refine pi_bound G i (hpath i) (zf G z i) (Aq G z i) (fun v => mPen G * res G z i v) (cMax G)
      (mPen G) (epsQ G / 2) hC hM (by linarith) (fun e => Aq_bounds G hα z hz01 i e) (fun e => ?_)
      (fun v => rfl)
    have hg := gradP G (mPen G) z i e
    have hi := inc_sum G (fun v => mPen G * res G z i v) e
    rw [hi] at hg
    obtain ⟨a1, a2, a3, a4⟩ := hzq (finProdFinEquiv (i, e))
    rw [hg] at a3 a4
    exact ⟨a1, a2, a3, a4⟩
  have hwl : ∀ k, 0 ≤ lagPoint G z k ∧ lagPoint G z k ≤ 1 ∧
      (0 < lagPoint G z k → gq (lagQuad G (bQ G)) (lagPoint G z) k ≤ epsQ G / 2) ∧
      (lagPoint G z k < 1 → -(epsQ G / 2) ≤ gq (lagQuad G (bQ G)) (lagPoint G z) k) := by
    intro k
    rcases hk : lagCoord G k with ⟨i, e⟩ | ⟨i, v⟩
    · have hwk : lagPoint G z k = z (finProdFinEquiv (i, e)) := by
        rw [lagPoint_eq]; show Wd G z (lagCoord G k) = _; rw [hk]; rfl
      have hg : gq (lagQuad G (bQ G)) (lagPoint G z) k =
          gq (penaltyQuad G (mPen G)) z (finProdFinEquiv (i, e)) := by
        rw [gradLx G z hB.ne' k i e hk, gradP]
      rw [hwk, hg]; exact hzq _
    · have hwk : lagPoint G z k = 1 / 2 + mPen G * res G z i v / (2 * bQ G) := by
        rw [lagPoint_eq]; show Wd G z (lagCoord G k) = _; rw [hk]; rfl
      have hg := gradLp G z k i v hk
      have hb := hπb i v
      have key : |mPen G * res G z i v / (2 * bQ G)| ≤ 1 / 8 := by
        rw [abs_div, abs_of_pos (by linarith : (0:ℚ) < 2 * bQ G), div_le_iff₀ (by linarith : (0:ℚ) < 2 * bQ G)]
        unfold bQ; linarith
      have hgb : |gq (lagQuad G (bQ G)) (lagPoint G z) k| ≤ epsQ G / 2 := by
        rw [hg]
        have e1 : |2 * bQ G * res G z i v| * mPen G = 2 * bQ G * |mPen G * res G z i v| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hM, abs_of_pos hB]
          norm_num; ring
        have e2 : |2 * bQ G * res G z i v| * mPen G ≤ epsQ G / 2 * mPen G := by
          rw [e1]; nlinarith
        exact le_of_mul_le_mul_right e2 hM
      have hk1 := (abs_le.mp key)
      have hg1 := (abs_le.mp hgb)
      rw [hwk]
      refine ⟨by linarith, by linarith, fun _ => hg1.2, fun _ => hg1.1⟩
  have hmid : ∀ i v, 3 / 8 ≤ lagPoint G z (pIdx G i v) ∧ lagPoint G z (pIdx G i v) ≤ 5 / 8 := by
    intro i v
    have hk : lagCoord G (pIdx G i v) = Sum.inr (i, v) := by simp [lagCoord, pIdx]
    have hwk : lagPoint G z (pIdx G i v) = 1 / 2 + mPen G * res G z i v / (2 * bQ G) := by
      rw [lagPoint_eq]; show Wd G z (lagCoord G (pIdx G i v)) = _; rw [hk]; rfl
    have hb := hπb i v
    have key : |mPen G * res G z i v / (2 * bQ G)| ≤ 1 / 8 := by
      rw [abs_div, abs_of_pos (by linarith : (0:ℚ) < 2 * bQ G), div_le_iff₀ (by linarith : (0:ℚ) < 2 * bQ G)]
      unfold bQ; linarith
    have := abs_le.mp key
    rw [hwk]; constructor <;> linarith
  have hr1 : 1 ≤ rSum G := by
    unfold rSum
    have := Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) =>
      Finset.sum_nonneg (fun b (_ : b ∈ Finset.univ) => abs_nonneg ((lagQuad G (bQ G)).Q a b)))
    linarith
  have hS1 : 1 ≤ snapS G := by unfold snapS; omega
  have hSge : 2 * rSum G / epsQ G ≤ snapS G := by
    unfold snapS; push_cast; linarith [Nat.le_ceil (2 * rSum G / epsQ G)]
  have hSge' : 2 * rSum G ≤ epsQ G * snapS G := by
    rw [div_le_iff₀ hε0] at hSge; linarith
  have hS0 : (0 : ℚ) < snapS G := by exact_mod_cast hS1
  have hη : ∀ k, (∑ j, |(lagQuad G (bQ G)).Q k j|) / (2 * snapS G) ≤ epsQ G / 4 := by
    intro k
    have hrow : ∑ j, |(lagQuad G (bQ G)).Q k j| ≤ rSum G := by
      unfold rSum
      have := Finset.single_le_sum (f := fun a => ∑ b, |(lagQuad G (bQ G)).Q a b|)
        (fun a _ => Finset.sum_nonneg (fun b _ => abs_nonneg _)) (Finset.mem_univ k)
      linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsn := snap_kkt (lagQuad G (bQ G)) (lagPoint G z) (snapS G) hS1 (epsQ G / 2) (epsQ G / 4) hwl hη
  have hS4 : (4 : ℚ) ≤ snapS G := by nlinarith
  refine ⟨⟨by exact_mod_cast hε0.le, fun k => ?_, fun k => ?_⟩, fun i v => ?_⟩
  · obtain ⟨a, b, -, -⟩ := hsn k
    show (0:ℝ) ≤ ((snap (snapS G) (lagPoint G z k) : ℚ) : ℝ) ∧ ((snap (snapS G) (lagPoint G z k) : ℚ) : ℝ) ≤ 1
    exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  · obtain ⟨-, -, c, d⟩ := hsn k
    have hgc := gq_cast (lagQuad G (bQ G)) (fun j => snap (snapS G) (lagPoint G z j)) k
    change (0 < ((snap (snapS G) (lagPoint G z k) : ℚ) : ℝ) →
        sourceGradient (lagQuad G (bQ G)) (fun j => ((snap (snapS G) (lagPoint G z j) : ℚ) : ℝ)) k ≤ _) ∧
      (((snap (snapS G) (lagPoint G z k) : ℚ) : ℝ) < 1 →
        -((epsQ G : ℚ) : ℝ) ≤ sourceGradient (lagQuad G (bQ G)) (fun j => ((snap (snapS G) (lagPoint G z j) : ℚ) : ℝ)) k)
    rw [hgc]
    constructor
    · intro h; have := c (by exact_mod_cast h); exact_mod_cast (by linarith : _ ≤ epsQ G)
    · intro h; have := d (by exact_mod_cast h); exact_mod_cast (by linarith : -epsQ G ≤ _)
  · have he := abs_le.mp (snap_err (snapS G) hS1 (lagPoint G z (pIdx G i v)))
    have hm := hmid i v
    have h8 : 1 / (2 * (snapS G : ℚ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    show 1 / 4 ≤ snap (snapS G) (lagPoint G z (pIdx G i v)) ∧ snap (snapS G) (lagPoint G z (pIdx G i v)) ≤ 3 / 4
    constructor <;> linarith
