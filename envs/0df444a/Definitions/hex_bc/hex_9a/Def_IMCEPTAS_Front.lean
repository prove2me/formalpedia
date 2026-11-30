-- Prove2me | Definitions.hex_bc.hex_9a.Def_IMCEPTAS_Front
-- name    : IMCEPTAS_Front
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T01:54:12.087851+00:00
-- url     : https://prove2.me/theorems/bc9a6253-e9bc-5ad9-89e2-4a024d414023
-- title:
--   EPTAS for interval Max-Cut: parameter, rank, degree and length procedures
-- statement:
--   The first procedures of the program of Theorem 1.1, with their correctness and cost proofs in the `Light` language.
--
--   1. **b**: the least $b$ with $448q \le p\,2^b$, in $20b+30$ steps.
--   2. **M**: $M = 2^{\lceil \log_2(2n+1) \rceil}$, in $20n+30$ steps.
--   3. **Ranks**: the rank positions of all $2n$ endpoints (Section 4.1), computed by comparing input endpoints only, in $300(n+1)^2$ steps.
--   4. **Degrees**: the degree of every vertex of the rank graph and their sum $2m$, in $300(n+1)^2$ steps.
--   5. **Vertex lengths**: for every vertex $v$, the rank length $L_v$, the scale $s_v$, the home length $D_v = \min(4M, s_v 2^b)$ and the rounding unit $h_v$, in $300(n+1)^2$ steps.
--
--   Each procedure meets the specification fixed in the core interface. This is a building block of the formal proof of Theorem 1.1.
-- source:
--   Ahmadzadeh, Alimi: An EPTAS for Max-Cut on Interval Graphs (STOC 2027 submission #636), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/636.pdf, Sections 4-5 and Theorem 1.1

import Definitions.hex_72.hex_ac.Def_IMCEPTAS_Core

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F1

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Light Classical

def IncrPost (σ : State) (x : ℕ) (δ : ℤ) (σ' : State) : Prop :=
  σ'.mem = σ.mem ∧ σ'.loc x = σ.loc x + δ ∧ ∀ y, y ≠ x → σ'.loc y = σ.loc y

abbrev incS (x : ℕ) : Stmt := .set x (v x +' k 1)

theorem incS_ends {lim : Limits} {P : Program} {d : ℕ} (σ : State) (x : ℕ) (T : ℕ)
    (h1 : (1 : ℤ) ≤ lim.word) (hx : |σ.loc x + 1| ≤ lim.word) (hT : 4 ≤ T) :
    Ends lim P d (incS x) σ T (IncrPost σ x 1) := by
  refine Ends.setL (by simp [h1, hx]) (by simp; omega) ?_
  refine ⟨rfl, by simp, fun y hy => by simp [State.setv, hy]⟩

theorem skip_incr {lim : Limits} {P : Program} {d : ℕ} (σ : State) (x : ℕ) (T : ℕ) :
    Ends lim P d .skip σ T (IncrPost σ x 0) :=
  Ends.skip' ⟨rfl, by simp, fun _ _ => rfl⟩

theorem incrIf {lim : Limits} {P : Program} {d : ℕ} (σ : State) (x : ℕ) (c : Cond) (δ : ℤ)
    (T : ℕ) (hs : c.Safe lim σ) (h1 : (1 : ℤ) ≤ lim.word) (hx : |σ.loc x + 1| ≤ lim.word)
    (hT : c.cost + 5 ≤ T) (hδ1 : c.Holds σ → δ = 1) (hδ0 : ¬ c.Holds σ → δ = 0) :
    Ends lim P d (.ite c (incS x) .skip) σ T (IncrPost σ x δ) := by
  refine Ends.iteL hs (by omega) (fun h => ?_) (fun h => ?_)
  · rw [hδ1 h]; exact incS_ends σ x _ h1 hx (by omega)
  · rw [hδ0 h]; exact skip_incr σ x _

theorem incrIfN {lim : Limits} {P : Program} {d : ℕ} (σ : State) (x : ℕ) (c : Cond) (δ : ℤ)
    (T : ℕ) (hs : c.Safe lim σ) (h1 : (1 : ℤ) ≤ lim.word) (hx : |σ.loc x + 1| ≤ lim.word)
    (hT : c.cost + 5 ≤ T) (hδ1 : c.Holds σ → δ = 0) (hδ0 : ¬ c.Holds σ → δ = 1) :
    Ends lim P d (.ite c .skip (incS x)) σ T (IncrPost σ x δ) := by
  refine Ends.iteL hs (by omega) (fun h => ?_) (fun h => ?_)
  · rw [hδ1 h]; exact skip_incr σ x _
  · rw [hδ0 h]; exact incS_ends σ x _ h1 hx (by omega)

theorem incrIf2 {lim : Limits} {P : Program} {d : ℕ} (σ : State) (x : ℕ) (c₁ c₂ : Cond) (δ : ℤ)
    (T : ℕ) (hs₁ : c₁.Safe lim σ) (hs₂ : c₂.Safe lim σ) (h1 : (1 : ℤ) ≤ lim.word)
    (hx : |σ.loc x + 1| ≤ lim.word)
    (hT : c₁.cost + c₂.cost + 6 ≤ T) (hδ1 : c₁.Holds σ → c₂.Holds σ → δ = 1)
    (hδ0 : ¬ (c₁.Holds σ ∧ c₂.Holds σ) → δ = 0) :
    Ends lim P d (.ite c₁ (.ite c₂ (incS x) .skip) .skip) σ T (IncrPost σ x δ) := by
  refine Ends.iteL hs₁ (by omega) (fun h => ?_) (fun h => ?_)
  · exact incrIf σ x c₂ δ _ hs₂ h1 hx (by omega) (hδ1 h) (fun h' => hδ0 (fun hh => h' hh.2))
  · rw [hδ0 (fun hh => h hh.1)]; exact skip_incr σ x _

theorem incrIf3N {lim : Limits} {P : Program} {d : ℕ} (σ : State) (x : ℕ) (c₀ c₁ c₂ : Cond)
    (δ : ℤ) (T : ℕ) (hs₀ : c₀.Safe lim σ) (hs₁ : c₁.Safe lim σ) (hs₂ : c₂.Safe lim σ)
    (h1 : (1 : ℤ) ≤ lim.word) (hx : |σ.loc x + 1| ≤ lim.word)
    (hT : c₀.cost + c₁.cost + c₂.cost + 7 ≤ T)
    (hδ1 : ¬ c₀.Holds σ → c₁.Holds σ → c₂.Holds σ → δ = 1)
    (hδ0 : ¬ (¬ c₀.Holds σ ∧ c₁.Holds σ ∧ c₂.Holds σ) → δ = 0) :
    Ends lim P d (.ite c₀ .skip (.ite c₁ (.ite c₂ (incS x) .skip) .skip)) σ T (IncrPost σ x δ) := by
  refine Ends.iteL hs₀ (by omega) (fun h => ?_) (fun h => ?_)
  · rw [hδ0 (fun hh => hh.1 h)]; exact skip_incr σ x _
  · exact incrIf2 σ x c₁ c₂ δ _ hs₁ hs₂ h1 hx (by omega) (hδ1 h)
      (fun h' => hδ0 (fun hh => h' ⟨hh.2.1, hh.2.2⟩))

noncomputable def cntB {n : ℕ} (p : Fin n → Prop) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun u : Fin n => u.val < j ∧ p u)).card

theorem cntB_zero {n : ℕ} (p : Fin n → Prop) : cntB p 0 = 0 := by
  simp [cntB]

theorem cntB_succ {n : ℕ} (p : Fin n → Prop) (j : ℕ) (hj : j < n) :
    cntB p (j + 1) = cntB p j + if p ⟨j, hj⟩ then 1 else 0 := by
  unfold cntB
  have : Finset.univ.filter (fun u : Fin n => u.val < j + 1 ∧ p u) =
      Finset.univ.filter (fun u : Fin n => u.val < j ∧ p u) ∪
        (if p ⟨j, hj⟩ then {⟨j, hj⟩} else ∅) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    split_ifs with hp
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr (Fin.ext h)
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨by omega, h2⟩
        · exact ⟨by simp, hp⟩
    · simp only [Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
        · exact ⟨h, h2⟩
        · exact absurd (show u = ⟨j, hj⟩ from Fin.ext h) (fun e => hp (e ▸ h2))
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  rw [this, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs
    · simp
    · simp

theorem cntB_full {n : ℕ} (p : Fin n → Prop) :
    cntB p n = (Finset.univ.filter p).card := by
  unfold cntB; congr 1; ext u; simp

theorem cntB_le {n : ℕ} (p : Fin n → Prop) (j : ℕ) : cntB p j ≤ n := by
  unfold cntB
  exact (Finset.card_filter_le _ _).trans (by simp)

def bodyB : Stmt :=
  .set 2 (k 0) ;; .set 3 (k 1) ;;
  .while (v 0 *' v 3 <' k 448 *' v 1) (.set 3 (v 3 *' k 2) ;; .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 2)

theorem specB (P : Program) (hP : P[iB]? = some bodyB) : SpecB P := by
  refine ⟨bodyB, hP, ?_⟩
  intro lim d p q mem hp hpq hw
  have hex : ∃ b, 448 * q ≤ p * 2 ^ b := ⟨448 * q, by
      have : 448 * q < 2 ^ (448 * q) := Nat.lt_two_pow_self
      nlinarith⟩
  have hb : bOf p q = Nat.find hex := by rw [bOf, dif_pos hex]
  set B := bOf p q with hBdef
  have hBspec : 448 * q ≤ p * 2 ^ B := hb ▸ Nat.find_spec hex
  have hBmin : ∀ j < B, p * 2 ^ j < 448 * q := fun j hj => by
    rw [hb] at hj; have := Nat.find_min hex hj; omega
  have hpow : ∀ j ≤ B, p * 2 ^ j ≤ 896 * q + p := by
    intro j hj
    rcases Nat.eq_zero_or_pos B with h0 | h0
    · rw [h0] at hj; interval_cases j <;> simp <;> omega
    · have h1 := hBmin (B - 1) (by omega)
      have : 2 ^ j ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hj
      have h2 : 2 ^ B = 2 * 2 ^ (B - 1) := by
        rw [← pow_succ']; congr 1; omega
      nlinarith
  have hw' : (1000 : ℤ) * q ≤ lim.word := by exact_mod_cast hw
  have hpq' : (1 : ℤ) ≤ p * q := by
    have : 1 ≤ p * q := Nat.mul_pos hp (by omega); exact_mod_cast this
  have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  unfold bodyB
  refine Ends.setB (by simp [k]; nlinarith) (by simp) ?_
  refine Ends.setB (by simp [k]; nlinarith) (by simp) ?_
  refine Ends.whileB (I := fun i σ => σ.loc 0 = p ∧ σ.loc 1 = q ∧ σ.loc 2 = i ∧
      σ.loc 3 = 2 ^ i ∧ σ.mem = mem) B 8 ?_ (by simp; omega) ?_ ?_
  · simp [State.setv, frame]
  · rintro i σ hi ⟨h0, h1, h2, h3, h4⟩
    have e1 : ((p * 2 ^ i : ℕ) : ℤ) ≤ 896 * q + p := by exact_mod_cast hpow i hi.le
    push_cast at e1
    have e2 : (0:ℤ) ≤ 2 ^ i := by positivity
    have e3 : (2:ℤ) ^ i ≤ 448 * q := by
      have : (1:ℤ) ≤ p := by exact_mod_cast hp
      have e5 : ((p * 2 ^ i : ℕ) : ℤ) < 448 * q := by exact_mod_cast hBmin i hi
      push_cast at e5
      nlinarith
    have e4 : (i:ℤ) < 2 ^ i := by exact_mod_cast Nat.lt_two_pow_self
    refine ⟨?_, ?_, ?_⟩
    · simp [h0, h1, h3, abs_le]; constructorm* _ ∧ _ <;> nlinarith
    · simp [h0, h1, h3]; exact_mod_cast hBmin i hi
    · refine Ends.setB (by simp [h3, abs_le]; constructorm* _ ∧ _ <;> nlinarith) (by simp) ?_
      refine Ends.setL (by simp [h2, abs_le]; constructorm* _ ∧ _ <;> nlinarith) (by simp) ?_
      simp [h0, h1, h2, h3, h4, pow_succ]
  · rintro σ ⟨h0, h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_⟩
    · have e1 : ((p * 2 ^ B : ℕ) : ℤ) ≤ 896 * q + p := by exact_mod_cast hpow B le_rfl
      push_cast at e1
      have e2 : (0:ℤ) ≤ 2 ^ B := by positivity
      simp [h0, h1, h3, abs_le]; constructorm* _ ∧ _ <;> nlinarith
    · simp [h0, h1, h3]; exact_mod_cast hBspec
    · exact Ends.setL (by simp) (by simp; omega) (by simp [h2, h4])

def bodyM : Stmt :=
  .set 1 (k 1) ;;
  .while (v 1 <' k 2 *' v 0 +' k 1) (.set 1 (v 1 *' k 2)) ;;
  .set 0 (v 1)

theorem clog_le_n (n : ℕ) : Nat.clog 2 (2 * n + 1) ≤ n + 1 := by
  apply Nat.clog_le_of_le_pow
  have : n < 2 ^ n := Nat.lt_two_pow_self
  rw [pow_succ]; omega

theorem specM (P : Program) (hP : P[iM]? = some bodyM) : SpecM P := by
  refine ⟨bodyM, hP, ?_⟩
  intro lim d n mem hw
  have hw' : (8 * n + 8 : ℤ) ≤ lim.word := by exact_mod_cast hw
  set c := Nat.clog 2 (2 * n + 1) with hc
  have hcle : c ≤ n + 1 := clog_le_n n
  have hlt : ∀ i < c, 2 ^ i < 2 * n + 1 := fun i hi => (Nat.lt_clog_iff_pow_lt (by norm_num)).1 hi
  have hge : 2 * n + 1 ≤ 2 ^ c := Nat.le_pow_clog (by norm_num) _
  unfold bodyM
  refine Ends.setB (by simp [k]; omega) (by simp) ?_
  refine Ends.whileB (I := fun i σ => σ.loc 0 = n ∧ σ.loc 1 = 2 ^ i ∧ σ.mem = mem) c 4 ?_
    (by simp; nlinarith) ?_ ?_
  · simp [State.setv, frame]
  · rintro i σ hi ⟨h0, h1, h2⟩
    have e1 : ((2 ^ i : ℕ) : ℤ) < 2 * n + 1 := by exact_mod_cast hlt i hi
    push_cast at e1
    have e2 : (0:ℤ) ≤ 2 ^ i := by positivity
    refine ⟨?_, ?_, ?_⟩
    · simp [h0, h1, abs_le]; constructorm* _ ∧ _ <;> nlinarith
    · simp [h0, h1]; linarith
    · refine Ends.setL (by simp [h1, abs_le]; constructorm* _ ∧ _ <;> nlinarith) (by simp) ?_
      simp [h0, h1, h2, pow_succ]
  · rintro σ ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [h0, h1, abs_le]; constructorm* _ ∧ _ <;> nlinarith [Nat.zero_le n]
    · simp [h0, h1]; exact_mod_cast hge
    · refine Ends.setL (by simp) (by simp; omega) ?_
      simp [h1, h2, bigM, hc]

def innerRank : Stmt :=
  .set 11 (M (k 3 +' v 6)) ;; .set 12 (M (k 3 +' v 0 +' v 6)) ;;
  .ite (v 11 <' v 9) (incS 7) .skip ;;
  .ite (v 11 =' v 9) (.ite (v 6 <' v 5) (incS 7) .skip) .skip ;;
  .ite (v 12 <' v 9) (incS 7) .skip ;;
  .ite (v 10 <' v 11) .skip (incS 8) ;;
  .ite (v 12 <' v 10) (incS 8) .skip ;;
  .ite (v 12 =' v 10) (.ite (v 6 <' v 5) (incS 8) .skip) .skip

def outerRank : Stmt :=
  .set 7 (k 1) ;; .set 8 (k 1) ;;
  .set 9 (M (k 3 +' v 5)) ;; .set 10 (M (k 3 +' v 0 +' v 5)) ;;
  forL 6 (k 0) (v 0) innerRank ;;
  .store (k 3 +' k 2 *' v 0 +' v 5) (v 7) ;;
  .store (k 3 +' k 3 *' v 0 +' v 5) (v 8)

def bodyRank : Stmt := forL 5 (k 0) (v 0) outerRank

section Rank
variable {n : ℕ} (J : Rep ℤ n)

noncomputable def cL (w : Fin n) (j : ℕ) : ℕ :=
  1 + cntB (fun u : Fin n => J.l u < J.l w ∨ (J.l u = J.l w ∧ u < w)) j +
    cntB (fun u : Fin n => J.r u < J.l w) j

noncomputable def cR (w : Fin n) (j : ℕ) : ℕ :=
  1 + cntB (fun u : Fin n => J.l u ≤ J.r w) j +
    cntB (fun u : Fin n => J.r u < J.r w ∨ (J.r u = J.r w ∧ u < w)) j

theorem cL_n (w : Fin n) : cL J w n = rkL J w := by
  unfold cL rkL; rw [cntB_full, cntB_full]; convert rfl

theorem cR_n (w : Fin n) : cR J w n = rkR J w := by
  unfold cR rkR; rw [cntB_full, cntB_full]; convert rfl

theorem cL_le (w : Fin n) (j : ℕ) : cL J w j ≤ 2 * n + 1 := by
  have := cntB_le (fun u : Fin n => J.l u < J.l w ∨ (J.l u = J.l w ∧ u < w)) j
  have := cntB_le (fun u : Fin n => J.r u < J.l w) j
  unfold cL; omega

theorem cR_le (w : Fin n) (j : ℕ) : cR J w j ≤ 2 * n + 1 := by
  have := cntB_le (fun u : Fin n => J.l u ≤ J.r w) j
  have := cntB_le (fun u : Fin n => J.r u < J.r w ∨ (J.r u = J.r w ∧ u < w)) j
  unfold cR; omega

structure RS (σ : State) (w u : Fin n) (a c : ℤ) (m : ℕ → ℤ) : Prop where
  h0 : σ.loc 0 = n
  h5 : σ.loc 5 = w
  h6 : σ.loc 6 = u
  h7 : σ.loc 7 = a
  h8 : σ.loc 8 = c
  h9 : σ.loc 9 = J.l w
  h10 : σ.loc 10 = J.r w
  h11 : σ.loc 11 = J.l u
  h12 : σ.loc 12 = J.r u
  hm : σ.mem = m

theorem RS.incr7 {σ σ' : State} {w u : Fin n} {a c δ : ℤ} {m : ℕ → ℤ} (h : RS J σ w u a c m)
    (h' : IncrPost σ 7 δ σ') : RS J σ' w u (a + δ) c m := by
  obtain ⟨hm, hx, hy⟩ := h'
  exact ⟨by rw [hy 0 (by decide), h.h0], by rw [hy 5 (by decide), h.h5],
    by rw [hy 6 (by decide), h.h6], by rw [hx, h.h7], by rw [hy 8 (by decide), h.h8],
    by rw [hy 9 (by decide), h.h9], by rw [hy 10 (by decide), h.h10],
    by rw [hy 11 (by decide), h.h11], by rw [hy 12 (by decide), h.h12], by rw [hm, h.hm]⟩

theorem RS.incr8 {σ σ' : State} {w u : Fin n} {a c δ : ℤ} {m : ℕ → ℤ} (h : RS J σ w u a c m)
    (h' : IncrPost σ 8 δ σ') : RS J σ' w u a (c + δ) m := by
  obtain ⟨hm, hx, hy⟩ := h'
  exact ⟨by rw [hy 0 (by decide), h.h0], by rw [hy 5 (by decide), h.h5],
    by rw [hy 6 (by decide), h.h6], by rw [hy 7 (by decide), h.h7], by rw [hx, h.h8],
    by rw [hy 9 (by decide), h.h9], by rw [hy 10 (by decide), h.h10],
    by rw [hy 11 (by decide), h.h11], by rw [hy 12 (by decide), h.h12], by rw [hm, h.hm]⟩

theorem blocks_rank {lim : Limits} {P : Program} {d : ℕ} (σ : State) (w u : Fin n) (a c : ℤ)
    (m : ℕ → ℤ) (h : RS J σ w u a c m) (hw1 : (1 : ℤ) ≤ lim.word)
    (ha : 0 ≤ a ∧ a + 3 ≤ lim.word) (hc : 0 ≤ c ∧ c + 3 ≤ lim.word) :
    Ends lim P d (
      .ite (v 11 <' v 9) (incS 7) .skip ;;
      .ite (v 11 =' v 9) (.ite (v 6 <' v 5) (incS 7) .skip) .skip ;;
      .ite (v 12 <' v 9) (incS 7) .skip ;;
      .ite (v 10 <' v 11) .skip (incS 8) ;;
      .ite (v 12 <' v 10) (incS 8) .skip ;;
      .ite (v 12 =' v 10) (.ite (v 6 <' v 5) (incS 8) .skip) .skip) σ 56
      (fun σ' => RS J σ' w u
        (a + (if J.l u < J.l w then 1 else 0) + (if J.l u = J.l w ∧ u < w then 1 else 0) +
          (if J.r u < J.l w then 1 else 0))
        (c + (if J.l u ≤ J.r w then 1 else 0) + (if J.r u < J.r w then 1 else 0) +
          (if J.r u = J.r w ∧ u < w then 1 else 0)) m) := by
  have i01 : ∀ (pr : Prop) [Decidable pr], (0 : ℤ) ≤ (if pr then 1 else 0) ∧
      (if pr then (1 : ℤ) else 0) ≤ 1 := fun pr _ => by split_ifs <;> simp
  have hlt : ∀ x y : Fin n, (x < y ↔ (x : ℤ) < (y : ℤ)) := fun x y => by
    rw [Fin.lt_def]; omega

  refine Ends.seqB (T₁ := 8) (by omega) (Ends.mono (incrIf σ 7 (v 11 <' v 9)
    (if J.l u < J.l w then 1 else 0) 8 (by simp) hw1 ?_ (by simp) ?_ ?_) le_rfl ?_)
  · rw [h.h7, abs_le]; constructor <;> omega
  · intro hh; simp [h.h11, h.h9] at hh; simp [hh]
  · intro hh; simp [h.h11, h.h9] at hh; simp [not_lt.2 hh]
  intro σ1 h1'
  have h1 := h.incr7 J h1'
  have b1 := i01 (J.l u < J.l w)

  refine Ends.seqB (T₁ := 12) (by omega) (Ends.mono (incrIf2 σ1 7 (v 11 =' v 9) (v 6 <' v 5)
    (if J.l u = J.l w ∧ u < w then 1 else 0) 12 (by simp) (by simp) hw1 ?_ (by simp) ?_ ?_)
    le_rfl ?_)
  · rw [h1.h7, abs_le]; constructor <;> omega
  · intro e1 e2; simp [h1.h11, h1.h9, h1.h6, h1.h5] at e1 e2
    simp [e1, e2]
  · intro hh; simp only [Cond.Holds, Expr.val, h1.h11, h1.h9, h1.h6, h1.h5] at hh
    rw [if_neg]; rintro ⟨e1, e2⟩; exact hh ⟨e1, (hlt u w).1 e2⟩
  intro σ2 h2'
  have h2 := h1.incr7 J h2'
  have b2 := i01 (J.l u = J.l w ∧ u < w)

  refine Ends.seqB (T₁ := 8) (by omega) (Ends.mono (incrIf σ2 7 (v 12 <' v 9)
    (if J.r u < J.l w then 1 else 0) 8 (by simp) hw1 ?_ (by simp) ?_ ?_) le_rfl ?_)
  · rw [h2.h7, abs_le]; constructor <;> omega
  · intro hh; simp [h2.h12, h2.h9] at hh; simp [hh]
  · intro hh; simp [h2.h12, h2.h9] at hh; simp [not_lt.2 hh]
  intro σ3 h3'
  have h3 := h2.incr7 J h3'

  refine Ends.seqB (T₁ := 8) (by omega) (Ends.mono (incrIfN σ3 8 (v 10 <' v 11)
    (if J.l u ≤ J.r w then 1 else 0) 8 (by simp) hw1 ?_ (by simp) ?_ ?_) le_rfl ?_)
  · rw [h3.h8, abs_le]; constructor <;> omega
  · intro hh; simp [h3.h10, h3.h11] at hh; simp [not_le.2 hh]
  · intro hh; simp [h3.h10, h3.h11] at hh; simp [hh]
  intro σ4 h4'
  have h4 := h3.incr8 J h4'
  have b4 := i01 (J.l u ≤ J.r w)

  refine Ends.seqB (T₁ := 8) (by omega) (Ends.mono (incrIf σ4 8 (v 12 <' v 10)
    (if J.r u < J.r w then 1 else 0) 8 (by simp) hw1 ?_ (by simp) ?_ ?_) le_rfl ?_)
  · rw [h4.h8, abs_le]; constructor <;> omega
  · intro hh; simp [h4.h12, h4.h10] at hh; simp [hh]
  · intro hh; simp [h4.h12, h4.h10] at hh; simp [not_lt.2 hh]
  intro σ5 h5'
  have h5 := h4.incr8 J h5'
  have b5 := i01 (J.r u < J.r w)

  refine Ends.mono (incrIf2 σ5 8 (v 12 =' v 10) (v 6 <' v 5)
    (if J.r u = J.r w ∧ u < w then 1 else 0) 12 (by simp) (by simp) hw1 ?_ (by simp) ?_ ?_)
    (by omega) (fun σ6 h6' => h5.incr8 J h6')
  · rw [h5.h8, abs_le]; constructor <;> omega
  · intro e1 e2; simp [h5.h12, h5.h10, h5.h6, h5.h5] at e1 e2
    simp [e1, e2]
  · intro hh; simp only [Cond.Holds, Expr.val, h5.h12, h5.h10, h5.h6, h5.h5] at hh
    rw [if_neg]; rintro ⟨e1, e2⟩; exact hh ⟨e1, (hlt u w).1 e2⟩

theorem ite_or_split (A B : Prop) [Decidable A] [Decidable B] (h : ¬ (A ∧ B)) :
    (if A ∨ B then 1 else 0 : ℕ) = (if A then 1 else 0) + (if B then 1 else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> simp_all

theorem cL_succ (w : Fin n) (j : ℕ) (hj : j < n) :
    (cL J w (j + 1) : ℤ) = cL J w j + (if J.l ⟨j, hj⟩ < J.l w then 1 else 0) +
      (if J.l ⟨j, hj⟩ = J.l w ∧ (⟨j, hj⟩ : Fin n) < w then 1 else 0) +
      (if J.r ⟨j, hj⟩ < J.l w then 1 else 0) := by
  unfold cL
  rw [cntB_succ _ _ hj, cntB_succ _ _ hj]
  push_cast
  split_ifs <;> simp_all <;> omega

theorem cR_succ (w : Fin n) (j : ℕ) (hj : j < n) :
    (cR J w (j + 1) : ℤ) = cR J w j + (if J.l ⟨j, hj⟩ ≤ J.r w then 1 else 0) +
      (if J.r ⟨j, hj⟩ < J.r w then 1 else 0) +
      (if J.r ⟨j, hj⟩ = J.r w ∧ (⟨j, hj⟩ : Fin n) < w then 1 else 0) := by
  unfold cR
  rw [cntB_succ _ _ hj, cntB_succ _ _ hj]
  push_cast
  split_ifs <;> simp_all <;> omega

theorem cL_zero (w : Fin n) : cL J w 0 = 1 := by simp [cL, cntB_zero]
theorem cR_zero (w : Fin n) : cR J w 0 = 1 := by simp [cR, cntB_zero]

def IInv (w : Fin n) (m : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  σ.loc 0 = n ∧ σ.loc 5 = w ∧ σ.loc 6 = j ∧ σ.loc 7 = cL J w j ∧ σ.loc 8 = cR J w j ∧
    σ.loc 9 = J.l w ∧ σ.loc 10 = J.r w ∧ σ.mem = m

theorem innerRank_body {lim : Limits} {P : Program} {d : ℕ} (w : Fin n) (m : ℕ → ℤ)
    (hm1 : ∀ u : Fin n, m (3 + u) = J.l u) (hm2 : ∀ u : Fin n, m (3 + n + u) = J.r u)
    (hsp : 3 + 2 * n ≤ lim.space) (hw : (2 * n + 8 : ℤ) ≤ lim.word)
    (j : ℕ) (hj : j < n) (σ : State) (hI : IInv J w m j σ) :
    Ends lim P d innerRank σ 68
      (fun σ' => σ'.loc 6 = j ∧ IInv J w m (j + 1) (σ'.setv 6 (j + 1))) := by
  obtain ⟨h0, h5, h6, h7, h8, h9, h10, hm⟩ := hI
  have hsp' : ((3 + 2 * n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hsp'
  have hjz : (j : ℤ) < n := by exact_mod_cast hj
  have hnn : (0 : ℤ) ≤ n := by positivity
  unfold innerRank
  refine Ends.setB (by simp [h6, Limits.Addr, abs_le]; omega) (by simp) ?_
  refine Ends.setB (by simp [State.setv, h6, h0, Limits.Addr, abs_le]; omega) (by simp) ?_
  set u : Fin n := ⟨j, hj⟩
  have e1 : ((3 : ℤ) + j).toNat = 3 + (u : ℕ) := by show _ = 3 + j; omega
  have e2 : ((3 : ℤ) + n + j).toNat = 3 + n + (u : ℕ) := by show _ = 3 + n + j; omega
  have hRS : RS J ((σ.setv 11 ((M (k 3 +' v 6)).val σ)).setv 12
      ((M (k 3 +' v 0 +' v 6)).val (σ.setv 11 ((M (k 3 +' v 6)).val σ)))) w u
      (cL J w j) (cR J w j) m := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [State.setv, h0, h5, h6, h7, h8, h9, h10, hm, e1, e2, hm1, hm2] <;> rfl
  have hcl := cL_le J w j
  have hcr := cR_le J w j
  have hcl' : (cL J w j : ℤ) ≤ 2 * n + 1 := by exact_mod_cast hcl
  have hcr' : (cR J w j : ℤ) ≤ 2 * n + 1 := by exact_mod_cast hcr
  refine Ends.mono (blocks_rank J _ w u _ _ m hRS (by omega) ⟨by positivity, by omega⟩
    ⟨by positivity, by omega⟩) (by simp) ?_
  intro σ' h'
  refine ⟨h'.h6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [State.setv, h'.h0]
  · simp [State.setv, h'.h5]
  · simp [State.setv]
  · simp only [State.setv, Function.update_apply]; simp only [show (7 : ℕ) ≠ 6 by decide, if_false]
    rw [h'.h7, cL_succ J w j hj]
  · simp only [State.setv, Function.update_apply]; simp only [show (8 : ℕ) ≠ 6 by decide, if_false]
    rw [h'.h8, cR_succ J w j hj]
  · simp [State.setv, h'.h9]
  · simp [State.setv, h'.h10]
  · simp [State.setv, h'.hm]

theorem innerRank_loop {lim : Limits} {P : Program} {d : ℕ} (w : Fin n) (m : ℕ → ℤ)
    (hm1 : ∀ u : Fin n, m (3 + u) = J.l u) (hm2 : ∀ u : Fin n, m (3 + n + u) = J.r u)
    (hsp : 3 + 2 * n ≤ lim.space) (hw : (2 * n + 8 : ℤ) ≤ lim.word) (σ : State)
    (h0 : σ.loc 0 = n) (h5 : σ.loc 5 = w) (h7 : σ.loc 7 = 1) (h8 : σ.loc 8 = 1)
    (h9 : σ.loc 9 = J.l w) (h10 : σ.loc 10 = J.r w) (hm : σ.mem = m) :
    Ends lim P d (forL 6 (k 0) (v 0) innerRank) σ (76 * n + 6)
      (fun σ' => σ'.loc 0 = n ∧ σ'.loc 5 = w ∧ σ'.loc 7 = rkL J w ∧ σ'.loc 8 = rkR J w ∧
        σ'.mem = m) := by
  refine Ends.forL' 0 n 68 (IInv J w m) (by simp; omega) (by simp) (Nat.zero_le _) (by omega) ?_ ?_
    (fun j σ _ hj hI => innerRank_body J w m hm1 hm2 hsp hw j hj σ hI) (by simp [forOv]; omega) ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [State.setv, h0, h5, h7, h8, h9, h10, hm, cL_zero, cR_zero]
  · intro j σ _ _ hI
    exact ⟨hI.2.2.1, by simp, by simp [hI.1]⟩
  · intro σ hI
    obtain ⟨h0, h5, _, h7, h8, _, _, hm⟩ := hI
    exact ⟨h0, h5, by rw [h7, cL_n], by rw [h8, cR_n], hm⟩

theorem rkL_le (w : Fin n) : rkL J w ≤ 2 * n + 1 := by rw [← cL_n]; exact cL_le J w n
theorem rkR_le (w : Fin n) : rkR J w ≤ 2 * n + 1 := by rw [← cR_n]; exact cR_le J w n

def OInv (mem : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  σ.loc 0 = n ∧ σ.loc 5 = i ∧ Frame mem σ.mem [(vb n 0, 2 * n)] ∧
    ∀ u : Fin n, (u : ℕ) < i → σ.mem (vb n 0 + u) = rkL J u ∧ σ.mem (vb n 1 + u) = rkR J u

theorem outerRank_body {lim : Limits} {P : Program} {d : ℕ} (mem : ℕ → ℤ)
    (hL : ∀ u : Fin n, mem (3 + u) = J.l u) (hR : ∀ u : Fin n, mem (3 + n + u) = J.r u)
    (hsp : 3 + 4 * n ≤ lim.space) (hw : (4 * n + 8 : ℤ) ≤ lim.word)
    (i : ℕ) (hi : i < n) (σ : State) (hI : OInv J mem i σ) :
    Ends lim P d outerRank σ (76 * n + 40)
      (fun σ' => σ'.loc 5 = i ∧ OInv J mem (i + 1) (σ'.setv 5 (i + 1))) := by
  obtain ⟨h0, h5, hfr, hpre⟩ := hI
  have hl : ∀ u : Fin n, σ.mem (3 + u) = J.l u := fun u => by
    rw [hfr (3 + u) (by simp [vb]; omega)]; exact hL u
  have hr : ∀ u : Fin n, σ.mem (3 + n + u) = J.r u := fun u => by
    rw [hfr (3 + n + u) (by simp [vb]; omega)]; exact hR u
  have hsp' : ((3 + 4 * n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hsp'
  have hiz : (i : ℤ) < n := by exact_mod_cast hi
  set w : Fin n := ⟨i, hi⟩
  have e1 : ((3 : ℤ) + i).toNat = 3 + (w : ℕ) := by show _ = 3 + i; omega
  have e2 : ((3 : ℤ) + n + i).toNat = 3 + n + (w : ℕ) := by show _ = 3 + n + i; omega
  unfold outerRank
  refine Ends.setB (by simp; omega) (by simp) ?_
  refine Ends.setB (by simp; omega) (by simp) ?_
  refine Ends.setB (by simp [State.setv, h5, Limits.Addr, abs_le]; omega) (by simp) ?_
  refine Ends.setB (by simp [State.setv, h5, h0, Limits.Addr, abs_le]; omega) (by simp) ?_
  refine Ends.seqB (T₁ := 76 * n + 6) (by simp) (Ends.mono (innerRank_loop J w σ.mem hl hr
    (by omega) (by omega) _ ?_ ?_ ?_ ?_ ?_ ?_ rfl) le_rfl ?_)
  · simp [State.setv, h0]
  · simp [State.setv, h5]; rfl
  · simp [State.setv]
  · simp [State.setv]
  · simp [State.setv, h5, e1, hl]
  · simp [State.setv, h5, h0, e2, hr]
  intro σ2 ⟨g0, g5, g7, g8, gm⟩
  have hrl := rkL_le J w
  have hrr := rkR_le J w
  refine Ends.storeB (by simp [g0, g5, abs_le]; omega) (by simp)
    (by simp [Limits.Addr, g0, g5]; omega) (by simp) ?_
  refine Ends.storeL (by simp [State.setm, g0, g5, abs_le]; omega) (by simp)
    (by simp [Limits.Addr, State.setm, g0, g5]; omega) (by simp) ?_
  have a1 : ((3 : ℤ) + 2 * n + i).toNat = vb n 0 + i := by simp [vb]; omega
  have a2 : ((3 : ℤ) + 3 * n + i).toNat = vb n 1 + i := by simp [vb]; omega
  simp only [State.setm, State.setv, Expr.val, Op.eval, g0, g5, g7, g8, gm]
  simp only [show ((w : ℕ) : ℤ) = (i : ℤ) from rfl, Nat.cast_ofNat, a1, a2]
  refine ⟨by simp, by simp [g0], by simp, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_singleton, forall_eq] at ha
    have n1 : a ≠ vb n 1 + i := by simp [vb] at ha ⊢; omega
    have n0 : a ≠ vb n 0 + i := by simp [vb] at ha ⊢; omega
    simp only [Function.update_apply, n1, n0, if_false]
    exact hfr a (by simpa using ha)
  · intro u hu
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
    · have n1 : vb n 0 + u ≠ vb n 1 + i := by simp [vb]; omega
      have n0 : vb n 0 + u ≠ vb n 0 + i := by omega
      have m1 : vb n 1 + u ≠ vb n 1 + i := by omega
      have m0 : vb n 1 + u ≠ vb n 0 + i := by simp [vb]; omega
      simp only [Function.update_apply, n1, n0, m1, m0, if_false]
      exact hpre u hu
    · have hw' : u = w := Fin.ext hu
      subst hw'
      have n1 : vb n 0 + i ≠ vb n 1 + i := by simp [vb]; omega
      rw [show (w : ℕ) = i from rfl]
      have n2 : vb n 0 ≠ vb n 1 := by simp [vb]; omega
      simp [Function.update_apply, n2]

end Rank

theorem ok_space {lim : Limits} {n K b p q d : ℕ} (h : Ok lim n K b p q d) :
    3 + 29 * n + 8 * K + 2 * b + 8 ≤ lim.space := by
  have := h.hspace; unfold tbl0 upB at this; omega

theorem ok_word {lim : Limits} {n K b p q d : ℕ} (h : Ok lim n K b p q d) :
    (4 * lim.space : ℤ) ≤ lim.word ∧ ((2 ^ 20 * (n + q + 2) ^ 4 : ℕ) : ℤ) ≤ lim.word := by
  have := h.hword; push_cast at this ⊢
  constructor
  · have : (0 : ℤ) ≤ 2 ^ 20 * ((n : ℤ) + q + 2) ^ 4 := by positivity
    omega
  · have : (0 : ℤ) ≤ lim.space := by positivity
    omega

theorem specRank (P : Program) (hP : P[iRank]? = some bodyRank) : SpecRank P := by
  refine ⟨bodyRank, hP, ?_⟩
  intro lim d n K b p q J mem hok hL hR
  have hs := ok_space hok
  have hw := (ok_word hok).1
  have hs' : ((3 + 29 * n + 8 * K + 2 * b + 8 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hs
  push_cast at hs'
  refine Ends.forL' 0 n (76 * n + 40) (OInv J mem) (by simp; omega) (by simp) (Nat.zero_le _)
    (by omega) ?_ ?_ (fun i σ _ hi hI => outerRank_body J mem hL hR (by omega) (by omega) i hi σ hI)
    (by simp [forOv]; nlinarith) ?_
  · refine ⟨by simp [State.setv, stdArgs], by simp [State.setv], fun a _ => rfl, ?_⟩
    intro u hu; omega
  · intro j σ _ _ hI
    exact ⟨hI.2.1, by simp, by simp [hI.1]⟩
  · intro σ hI
    exact ⟨fun v => (hI.2.2.2 v v.2).1, fun v => (hI.2.2.2 v v.2).2, hI.2.2.1⟩

def innerDeg : Stmt :=
  .set 11 (M (k 3 +' k 2 *' v 0 +' v 6)) ;; .set 12 (M (k 3 +' k 3 *' v 0 +' v 6)) ;;
  .ite (v 6 =' v 5) .skip (.ite (v 11 <' v 10 +' k 1) (.ite (v 9 <' v 12 +' k 1) (incS 7) .skip) .skip)

def outerDeg : Stmt :=
  .set 7 (k 0) ;;
  .set 9 (M (k 3 +' k 2 *' v 0 +' v 5)) ;; .set 10 (M (k 3 +' k 3 *' v 0 +' v 5)) ;;
  forL 6 (k 0) (v 0) innerDeg ;;
  .store (k 3 +' k 4 *' v 0 +' v 5) (v 7) ;;
  .set 8 (v 8 +' v 7)

def bodyDeg : Stmt :=
  .set 8 (k 0) ;; forL 5 (k 0) (v 0) outerDeg ;; .set 0 (v 8)

section Deg
variable {n : ℕ} (ρ : RankRep n)

theorem rr_le (u : Fin n) : ρ.r u ≤ 2 * n := by
  have := (ρ.range (Sum.inr u)).2; simpa [endsOf] using this

theorem rl_le (u : Fin n) : ρ.l u ≤ 2 * n := by
  have := (ρ.range (Sum.inl u)).2; simpa [endsOf] using this

theorem adj_iff (w u : Fin n) :
    ρ.graph.Adj w u ↔ w ≠ u ∧ ρ.l u ≤ ρ.r w ∧ ρ.l w ≤ ρ.r u := by
  have h1 := (ρ.lt w).le
  have h2 := (ρ.lt u).le
  show (w ≠ u ∧ max (ρ.l w) (ρ.l u) ≤ min (ρ.r w) (ρ.r u)) ↔ _
  simp only [max_le_iff, le_min_iff]
  constructor <;> rintro ⟨h, hh⟩ <;> refine ⟨h, ?_⟩ <;> omega

theorem deg_eq (w : Fin n) : cntB (ρ.graph.Adj w) n = ρ.graph.degree w := by
  rw [cntB_full, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  convert rfl

theorem testDeg {lim : Limits} {P : Program} {d : ℕ} (σ : State) (w u : Fin n) (c : ℤ)
    (h5 : σ.loc 5 = w) (h6 : σ.loc 6 = u) (h7 : σ.loc 7 = c) (h9 : σ.loc 9 = ρ.l w)
    (h10 : σ.loc 10 = ρ.r w) (h11 : σ.loc 11 = ρ.l u) (h12 : σ.loc 12 = ρ.r u)
    (hw : (4 * n + 8 : ℤ) ≤ lim.word) (hc : 0 ≤ c ∧ c ≤ n) :
    Ends lim P d (.ite (v 6 =' v 5) .skip
      (.ite (v 11 <' v 10 +' k 1) (.ite (v 9 <' v 12 +' k 1) (incS 7) .skip) .skip)) σ 20
      (IncrPost σ 7 (if ρ.graph.Adj w u then 1 else 0)) := by
  have hlw' : (ρ.l w : ℤ) ≤ 2 * n := by exact_mod_cast rl_le ρ w
  have hrw' : (ρ.r w : ℤ) ≤ 2 * n := by exact_mod_cast rr_le ρ w
  have hlu' : (ρ.l u : ℤ) ≤ 2 * n := by exact_mod_cast rl_le ρ u
  have hru' : (ρ.r u : ℤ) ≤ 2 * n := by exact_mod_cast rr_le ρ u
  refine incrIf3N _ 7 _ _ _ _ 20 (by simp) ?_ ?_ (by omega) ?_ (by simp) ?_ ?_
  · simp [h10, abs_le]; omega
  · simp [h12, abs_le]; omega
  · rw [h7, abs_le]; constructor <;> omega
  · intro e0 c1 c2
    simp only [Cond.Holds, Expr.val, Op.eval, h5, h6, h9, h10, h11, h12] at e0 c1 c2
    rw [if_pos ((adj_iff ρ w u).2 ⟨fun e => e0 (by rw [e]), by omega, by omega⟩)]
  · intro hh
    simp only [Cond.Holds, Expr.val, Op.eval, h5, h6, h9, h10, h11, h12] at hh
    rw [if_neg]
    intro ha
    obtain ⟨hne, a1, a2⟩ := (adj_iff ρ w u).1 ha
    refine hh ⟨fun e => hne (Fin.ext ?_), by omega, by omega⟩
    exact_mod_cast e.symm

def IDeg (w : Fin n) (m : ℕ → ℤ) (S : ℤ) (j : ℕ) (σ : State) : Prop :=
  σ.loc 0 = n ∧ σ.loc 5 = w ∧ σ.loc 6 = j ∧ σ.loc 7 = cntB (ρ.graph.Adj w) j ∧ σ.loc 8 = S ∧
    σ.loc 9 = ρ.l w ∧ σ.loc 10 = ρ.r w ∧ σ.mem = m

theorem innerDeg_body {lim : Limits} {P : Program} {d : ℕ} (w : Fin n) (m : ℕ → ℤ) (S : ℤ)
    (hm1 : ArrF m (vb n 0) (fun v => (ρ.l v : ℤ))) (hm2 : ArrF m (vb n 1) (fun v => (ρ.r v : ℤ)))
    (hsp : 3 + 4 * n ≤ lim.space) (hw : (4 * n + 8 : ℤ) ≤ lim.word)
    (j : ℕ) (hj : j < n) (σ : State) (hI : IDeg ρ w m S j σ) :
    Ends lim P d innerDeg σ 38
      (fun σ' => σ'.loc 6 = j ∧ IDeg ρ w m S (j + 1) (σ'.setv 6 (j + 1))) := by
  obtain ⟨h0, h5, h6, h7, h8, h9, h10, hm⟩ := hI
  have hsp' : ((3 + 4 * n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hsp'
  have hjz : (j : ℤ) < n := by exact_mod_cast hj
  set u : Fin n := ⟨j, hj⟩
  have e1 : ((3 : ℤ) + 2 * n + j).toNat = vb n 0 + (u : ℕ) := by
    show _ = vb n 0 + j; simp [vb]; omega
  have e2 : ((3 : ℤ) + 3 * n + j).toNat = vb n 1 + (u : ℕ) := by
    show _ = vb n 1 + j; simp [vb]; omega
  unfold innerDeg
  refine Ends.setB (by simp [h6, h0, Limits.Addr, abs_le]; omega) (by simp) ?_
  refine Ends.setB (by simp [State.setv, h6, h0, Limits.Addr, abs_le]; omega) (by simp) ?_
  have hlw := rl_le ρ w
  have hrw := rr_le ρ w
  have hlu := rl_le ρ u
  have hru := rr_le ρ u
  have hlw' : (ρ.l w : ℤ) ≤ 2 * n := by exact_mod_cast hlw
  have hrw' : (ρ.r w : ℤ) ≤ 2 * n := by exact_mod_cast hrw
  have hlu' : (ρ.l u : ℤ) ≤ 2 * n := by exact_mod_cast hlu
  have hru' : (ρ.r u : ℤ) ≤ 2 * n := by exact_mod_cast hru
  have hc := cntB_le (ρ.graph.Adj w) j
  have hc' : (cntB (ρ.graph.Adj w) j : ℤ) ≤ n := by exact_mod_cast hc
  refine Ends.mono (testDeg ρ _ w u _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw ⟨by positivity, hc'⟩) (by simp) ?_
  · simp [State.setv, h5]
  · simp [State.setv, h6]; rfl
  · simp [State.setv, h7]
  · simp [State.setv, h9]
  · simp [State.setv, h10]
  · simp [State.setv, h0, h6, hm, e1, hm1 u]
  · simp [State.setv, h0, h6, hm, e2, hm2 u]
  · intro σ' ⟨hm', hx, hy⟩
    refine ⟨by simp [hy 6 (by decide), State.setv, h6], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [State.setv, hy 0 (by decide), h0]
    · simp [State.setv, hy 5 (by decide), h5]
    · simp [State.setv]
    · simp only [State.setv, Function.update_apply, show (7 : ℕ) ≠ 6 by decide, if_false]
      rw [hx]; simp only [State.setv, Function.update_apply, show (7 : ℕ) ≠ 12 by decide,
        show (7 : ℕ) ≠ 11 by decide, if_false]
      rw [h7, cntB_succ _ _ hj]; push_cast; rfl
    · simp [State.setv, hy 8 (by decide), h8]
    · simp [State.setv, hy 9 (by decide), h9]
    · simp [State.setv, hy 10 (by decide), h10]
    · simp [State.setv, hm', hm]

theorem innerDeg_loop {lim : Limits} {P : Program} {d : ℕ} (w : Fin n) (m : ℕ → ℤ) (S : ℤ)
    (hm1 : ArrF m (vb n 0) (fun v => (ρ.l v : ℤ))) (hm2 : ArrF m (vb n 1) (fun v => (ρ.r v : ℤ)))
    (hsp : 3 + 4 * n ≤ lim.space) (hw : (4 * n + 8 : ℤ) ≤ lim.word) (σ : State)
    (h0 : σ.loc 0 = n) (h5 : σ.loc 5 = w) (h7 : σ.loc 7 = 0) (h8 : σ.loc 8 = S)
    (h9 : σ.loc 9 = ρ.l w) (h10 : σ.loc 10 = ρ.r w) (hm : σ.mem = m) :
    Ends lim P d (forL 6 (k 0) (v 0) innerDeg) σ (46 * n + 6)
      (fun σ' => σ'.loc 0 = n ∧ σ'.loc 5 = w ∧ σ'.loc 7 = ρ.graph.degree w ∧ σ'.loc 8 = S ∧
        σ'.mem = m) := by
  refine Ends.forL' 0 n 38 (IDeg ρ w m S) (by simp; omega) (by simp) (Nat.zero_le _) (by omega) ?_ ?_
    (fun j σ _ hj hI => innerDeg_body ρ w m S hm1 hm2 hsp hw j hj σ hI) (by simp [forOv]; omega) ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [State.setv, h0, h5, h7, h8, h9, h10, hm, cntB_zero]
  · intro j σ _ _ hI
    exact ⟨hI.2.2.1, by simp, by simp [hI.1]⟩
  · intro σ hI
    obtain ⟨h0, h5, _, h7, h8, _, _, hm⟩ := hI
    exact ⟨h0, h5, by rw [h7, deg_eq], h8, hm⟩

theorem degree_le (w : Fin n) : ρ.graph.degree w ≤ n := by
  rw [← deg_eq]; exact cntB_le _ _

noncomputable def degF (j : ℕ) : ℤ := if h : j < n then (ρ.graph.degree ⟨j, h⟩ : ℤ) else 0

theorem sum_degF_le (i : ℕ) : 0 ≤ ∑ j ∈ Finset.range i, degF ρ j ∧
    ∑ j ∈ Finset.range i, degF ρ j ≤ i * n := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ]
    have : 0 ≤ degF ρ i ∧ degF ρ i ≤ n := by
      unfold degF; split_ifs with h
      · exact ⟨by positivity, by exact_mod_cast degree_le ρ _⟩
      · exact ⟨le_rfl, by positivity⟩
    push_cast; constructor <;> nlinarith

def ODeg (mem : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  σ.loc 0 = n ∧ σ.loc 5 = i ∧ σ.loc 8 = ∑ j ∈ Finset.range i, degF ρ j ∧
    Frame mem σ.mem [(vb n 2, n)] ∧
    ∀ u : Fin n, (u : ℕ) < i → σ.mem (vb n 2 + u) = ρ.graph.degree u

theorem outerDeg_body {lim : Limits} {P : Program} {d : ℕ} (mem : ℕ → ℤ)
    (hm1 : ArrF mem (vb n 0) (fun v => (ρ.l v : ℤ))) (hm2 : ArrF mem (vb n 1) (fun v => (ρ.r v : ℤ)))
    (hsp : 3 + 5 * n ≤ lim.space) (hw : (8 * n + 8 : ℤ) ≤ lim.word)
    (hw2 : ((n : ℤ) * n + n + 8 : ℤ) ≤ lim.word)
    (i : ℕ) (hi : i < n) (σ : State) (hI : ODeg ρ mem i σ) :
    Ends lim P d outerDeg σ (46 * n + 39)
      (fun σ' => σ'.loc 5 = i ∧ ODeg ρ mem (i + 1) (σ'.setv 5 (i + 1))) := by
  obtain ⟨h0, h5, h8, hfr, hpre⟩ := hI
  have hl : ArrF σ.mem (vb n 0) (fun v => (ρ.l v : ℤ)) := fun u => by
    rw [hfr (vb n 0 + u) (by simp [vb]; omega)]; exact hm1 u
  have hr : ArrF σ.mem (vb n 1) (fun v => (ρ.r v : ℤ)) := fun u => by
    rw [hfr (vb n 1 + u) (by simp [vb]; omega)]; exact hm2 u
  have hsp' : ((3 + 5 * n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hsp'
  have hiz : (i : ℤ) < n := by exact_mod_cast hi
  set w : Fin n := ⟨i, hi⟩
  have e1 : ((3 : ℤ) + 2 * n + i).toNat = vb n 0 + (w : ℕ) := by
    show _ = vb n 0 + i; simp [vb]; omega
  have e2 : ((3 : ℤ) + 3 * n + i).toNat = vb n 1 + (w : ℕ) := by
    show _ = vb n 1 + i; simp [vb]; omega
  have hS := sum_degF_le ρ i
  unfold outerDeg
  refine Ends.setB (by simp; omega) (by simp) ?_
  refine Ends.setB (by simp [State.setv, h5, h0, Limits.Addr, abs_le]; omega) (by simp) ?_
  refine Ends.setB (by simp [State.setv, h5, h0, Limits.Addr, abs_le]; omega) (by simp) ?_
  refine Ends.seqB (T₁ := 46 * n + 6) (by simp) (Ends.mono (innerDeg_loop ρ w σ.mem
    (∑ j ∈ Finset.range i, degF ρ j) hl hr (by omega) (by omega) _ ?_ ?_ ?_ ?_ ?_ ?_ rfl) le_rfl ?_)
  · simp [State.setv, h0]
  · simp [State.setv, h5]; rfl
  · simp [State.setv]
  · simp [State.setv, h8]
  · simp [State.setv, h5, h0, e1, hl w]
  · simp [State.setv, h5, h0, e2, hr w]
  intro σ2 ⟨g0, g5, g7, g8, gm⟩
  have hdw : (ρ.graph.degree w : ℤ) ≤ n := by exact_mod_cast degree_le ρ w
  have hiS : (i : ℤ) * n ≤ n * n := by nlinarith
  refine Ends.storeB (by simp [g0, g5, abs_le]; omega) (by simp)
    (by simp [Limits.Addr, g0, g5]; omega) (by simp) ?_
  refine Ends.setL (by simp [State.setm, g7, g8, abs_le]; constructor <;> nlinarith)
    (by simp) ?_
  have a1 : ((3 : ℤ) + 4 * n + i).toNat = vb n 2 + i := by simp [vb]; omega
  simp only [State.setm, State.setv, Expr.val, Op.eval, g0, g5, g7, g8, gm]
  simp only [show ((w : ℕ) : ℤ) = (i : ℤ) from rfl, Nat.cast_ofNat, a1]
  refine ⟨g5, by simp [g0], by simp, ?_, ?_, ?_⟩
  · simp [Finset.sum_range_succ, degF, hi]; rfl
  · intro a ha
    simp only [List.mem_singleton, forall_eq] at ha
    have n0 : a ≠ vb n 2 + i := by simp [vb] at ha ⊢; omega
    simp only [Function.update_apply, n0, if_false]
    exact hfr a (by simpa using ha)
  · intro u hu
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
    · have n0 : vb n 2 + u ≠ vb n 2 + i := by omega
      simp only [Function.update_apply, n0, if_false]
      exact hpre u hu
    · have hw' : u = w := Fin.ext hu
      subst hw'
      rw [show (w : ℕ) = i from rfl]
      simp

theorem specDeg (P : Program) (hP : P[iDeg]? = some bodyDeg) : SpecDeg P := by
  refine ⟨bodyDeg, hP, ?_⟩
  intro lim d n K b p q ρ mem hok hm1 hm2
  have hs := ok_space hok
  have hw := (ok_word hok).1
  have hw4 := (ok_word hok).2
  have hs' : ((3 + 29 * n + 8 * K + 2 * b + 8 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hs
  push_cast at hs' hw4
  have hn : (0 : ℤ) ≤ n := by positivity
  have hq : (0 : ℤ) ≤ q := by positivity
  have hw2 : ((n : ℤ) * n + n + 8 : ℤ) ≤ lim.word := by
    have : ((n : ℤ) * n + n + 8) ≤ 2 ^ 20 * ((n : ℤ) + q + 2) ^ 4 := by
      have h2 : (1 : ℤ) ≤ ((n : ℤ) + q + 2) ^ 2 := by nlinarith
      nlinarith
    omega
  have key : 2 + (n * (8 + (46 * n + 39)) + 4) + 4 ≤ 300 * (n + 1) ^ 2 := by nlinarith
  unfold bodyDeg
  refine Ends.setB (by simp; omega) (by simp; omega) ?_
  refine Ends.forB 0 n (46 * n + 39) (ODeg ρ mem) (by simp; omega) (by simp) (Nat.zero_le _)
    (by omega) ?_ ?_
    (fun i σ _ hi hI => outerDeg_body ρ mem hm1 hm2 (by omega) (by omega) hw2 i hi σ hI)
    (by simp [forOv]; omega) ?_
  · refine ⟨by simp [State.setv, stdArgs], by simp [State.setv], by simp [State.setv],
      fun a _ => rfl, ?_⟩
    intro u hu; omega
  · intro j σ _ _ hI
    exact ⟨hI.2.1, by simp, by simp [hI.1]⟩
  · intro σ hI
    obtain ⟨h0, _, h8, hfr, hpre⟩ := hI
    refine Ends.setL (by simp) (by simp [forOv]; omega) ⟨?_, fun v => hpre v v.2, hfr⟩
    simp only [State.setv, Function.update_apply, if_true, Expr.val, h8]
    rw [Finset.sum_range]
    push_cast
    refine Finset.sum_congr rfl (fun v _ => ?_)
    simp [degF, v.2]

end Deg

theorem bigM_le (n : ℕ) : bigM n ≤ 4 * n + 1 := by
  unfold bigM
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := 2 * n + 1) (by omega)
  have hc : 0 < Nat.clog 2 (2 * n + 1) := Nat.clog_pos (by norm_num) (by omega)
  have e : 2 ^ Nat.clog 2 (2 * n + 1) = 2 * 2 ^ (Nat.clog 2 (2 * n + 1)).pred := by
    rw [← pow_succ']; exact congrArg _ (Nat.succ_pred_eq_of_pos hc).symm
  rw [e]; omega

theorem bigM_eq (n : ℕ) : bigM n = 2 ^ Nat.clog 2 (2 * n + 1) := rfl

theorem dblL {lim : Limits} {P : Program} {d : ℕ} (σ0 : State) (x : ℕ) (c : Cond) (N : ℕ)
    (h0 : σ0.loc x = 1) (hw2 : (2 : ℤ) ≤ lim.word) (hw : (2 : ℤ) ^ N ≤ lim.word)
    (hc : ∀ i ≤ N, ∀ σ : State, σ.mem = σ0.mem → σ.loc x = 2 ^ i →
      (∀ y, y ≠ x → σ.loc y = σ0.loc y) → c.Safe lim σ ∧ (c.Holds σ ↔ i < N)) :
    Ends lim P d (.while c (.set x (v x *' k 2))) σ0 (N * (c.cost + 1 + 4) + (c.cost + 1))
      (fun σ => σ.mem = σ0.mem ∧ σ.loc x = 2 ^ N ∧ ∀ y, y ≠ x → σ.loc y = σ0.loc y) := by
  refine Ends.whileL (fun i σ => σ.mem = σ0.mem ∧ σ.loc x = 2 ^ i ∧
      ∀ y, y ≠ x → σ.loc y = σ0.loc y) N 4 ⟨rfl, by simp [h0], fun _ _ => rfl⟩ le_rfl ?_ ?_
  · intro i σ hi ⟨hm, hx, hy⟩
    obtain ⟨hs, hh⟩ := hc i hi.le σ hm hx hy
    refine ⟨hs, hh.2 hi, Ends.setL ?_ (by simp) ⟨hm, ?_, fun y hy' => ?_⟩⟩
    · have : (2 : ℤ) ^ i * 2 ≤ 2 ^ N := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hi
      have : (0 : ℤ) ≤ 2 ^ i := by positivity
      simp [hx]; constructorm* _ ∧ _ <;> nlinarith
    · simp [State.setv, hx, pow_succ]
    · simp [State.setv, hy', hy y hy']
  · intro σ ⟨hm, hx, hy⟩
    obtain ⟨hs, hh⟩ := hc N le_rfl σ hm hx hy
    exact ⟨hs, fun h => absurd (hh.1 h) (lt_irrefl _), hm, hx, hy⟩

def pwBody : Stmt :=
  .set 5 (v 5 *' k 2) ;; .set 6 (v 6 +' k 1) ;; .set 7 (k 0) ;;
  .ite (v 5 <' v 12) (.ite (v 6 <' v 2) (incS 7) .skip) .skip

def preVert : Stmt :=
  .set 12 (k 1) ;;
  .while (v 12 *' k 2 <' v 1) (.set 12 (v 12 *' k 2)) ;;
  .set 5 (k 1) ;; .set 6 (k 0) ;; .set 7 (k 1) ;;
  .while (v 7 =' k 1) pwBody

def PwInv (σ0 : State) (b c i : ℕ) (σ : State) : Prop :=
  σ.mem = σ0.mem ∧ σ.loc 0 = σ0.loc 0 ∧ σ.loc 1 = 2 ^ (c + 3) ∧ σ.loc 2 = b ∧
    σ.loc 12 = 2 ^ (c + 2) ∧ σ.loc 5 = 2 ^ i ∧ σ.loc 6 = i ∧
    σ.loc 7 = if i < b ∧ i < c + 2 then 1 else 0

theorem pwBody_spec {lim : Limits} {P : Program} {d : ℕ} (σ0 : State) (b c i : ℕ)
    (hi : i < b ∧ i < c + 2) (hw : (2 : ℤ) ^ (c + 3) ≤ lim.word) (σ : State)
    (hI : PwInv σ0 b c i σ) : Ends lim P d pwBody σ 24 (PwInv σ0 b c (i + 1)) := by
  obtain ⟨hm, h0, h1, h2, h12, h5, h6, h7⟩ := hI
  have hp1 : (2 : ℤ) ^ (i + 1) ≤ 2 ^ (c + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hp2 : (2 : ℤ) ^ (c + 2) * 2 = 2 ^ (c + 3) := by rw [← pow_succ]
  have hp0 : (0 : ℤ) < 2 ^ i := by positivity
  have hc2 : (c : ℤ) + 2 ≤ 2 ^ (c + 2) := by
    have := Nat.lt_two_pow_self (n := c + 2); exact_mod_cast this.le
  have hbw : (i : ℤ) + 2 ≤ lim.word := by
    have : (i : ℤ) < c + 2 := by exact_mod_cast hi.2
    nlinarith
  unfold pwBody
  have hA : (2 : ℤ) ^ i * 2 ≤ lim.word := by
    rw [← pow_succ]; have : (0 : ℤ) < 2 ^ (c + 2) := by positivity
    linarith
  refine Ends.setB (by simp [h5, abs_le]; constructorm* _ ∧ _ <;> nlinarith) (by simp) ?_
  refine Ends.setB (by simp [State.setv, h6, abs_le]; omega) (by simp) ?_
  refine Ends.setB (by simp; nlinarith) (by simp) ?_
  refine Ends.mono (incrIf2 _ 7 (v 5 <' v 12) (v 6 <' v 2)
    (if i + 1 < b ∧ i + 1 < c + 2 then 1 else 0) 14 (by simp) (by simp) (by nlinarith)
    (by simp [State.setv]; omega) (by simp) ?_ ?_) (by simp) ?_
  · intro e1 e2
    simp [State.setv, h5, h6, h12, h2, pow_succ] at e1 e2
    rw [if_pos]
    refine ⟨by exact_mod_cast e2, ?_⟩
    have : (2 : ℤ) ^ i < 2 ^ (c + 1) := by rw [pow_succ]; exact e1
    have := (pow_lt_pow_iff_right₀ (by norm_num)).1 this
    omega
  · intro hh
    rw [if_neg]
    rintro ⟨a1, a2⟩
    apply hh
    simp only [State.setv, Cond.Holds, Expr.val, Op.eval, Function.update_apply]
    simp [h5, h6, h12, h2]
    refine ⟨?_, by exact_mod_cast a1⟩
    have : (2 : ℤ) ^ (i + 1) < 2 ^ (c + 2) := pow_lt_pow_right₀ (by norm_num) a2
    rwa [pow_succ] at this
  · intro σ' ⟨hm', hx, hy⟩
    refine ⟨by rw [hm']; simp [State.setv, hm], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hy 0 (by decide)]; simp [State.setv, h0]
    · rw [hy 1 (by decide)]; simp [State.setv, h1]
    · rw [hy 2 (by decide)]; simp [State.setv, h2]
    · rw [hy 12 (by decide)]; simp [State.setv, h12]
    · rw [hy 5 (by decide)]; simp [State.setv, h5, pow_succ]
    · rw [hy 6 (by decide)]; simp [State.setv, h6]
    · rw [hx]; simp [State.setv]

theorem preVert_spec {lim : Limits} {P : Program} {d : ℕ} (σ0 : State) (b c : ℕ) (hb : 1 ≤ b)
    (h1 : σ0.loc 1 = 2 ^ (c + 3)) (h2 : σ0.loc 2 = b) (hw : (2 : ℤ) ^ (c + 3) ≤ lim.word) :
    Ends lim P d preVert σ0 (40 * c + 100)
      (fun σ => σ.mem = σ0.mem ∧ σ.loc 0 = σ0.loc 0 ∧ σ.loc 1 = 2 ^ (c + 3) ∧ σ.loc 2 = b ∧
        σ.loc 5 = 2 ^ min b (c + 2) ∧ σ.loc 12 = 2 ^ (c + 2)) := by
  have hw8 : (8 : ℤ) ≤ lim.word := by
    have : (2 : ℤ) ^ 3 ≤ 2 ^ (c + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hp2 : (2 : ℤ) ^ (c + 2) ≤ lim.word := le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hw
  unfold preVert
  refine Ends.setB (by simp; omega) (by simp) ?_
  refine Ends.seqB (T₁ := (c + 2) * ((v 12 *' k 2 <' v 1).cost + 1 + 4) +
    ((v 12 *' k 2 <' v 1).cost + 1)) (by simp; omega)
    (Ends.mono (dblL _ 12 (v 12 *' k 2 <' v 1) (c + 2) (by simp [State.setv]) (by omega) hp2 ?_)
      le_rfl ?_)
  · intro i hi σ _ hx hy
    have hA : (2 : ℤ) ^ i * 2 ≤ lim.word := by
      rw [← pow_succ]; exact le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hw
    have hA0 : (0 : ℤ) < 2 ^ i := by positivity
    refine ⟨by simp [hx, abs_pow]; constructor <;> nlinarith, ?_⟩
    simp only [Cond.Holds, Expr.val, Op.eval, hx, hy 1 (by decide)]
    simp only [State.setv, Function.update_apply, show (1 : ℕ) ≠ 12 by decide, if_false, h1]
    rw [show (2 : ℤ) ^ i * ((2 : ℕ) : ℤ) = 2 ^ (i + 1) by push_cast; ring,
      pow_lt_pow_iff_right₀ (by norm_num)]; omega
  intro σ1 ⟨hm1, h12, hy1⟩
  refine Ends.setB (by simp; omega) (by simp; omega) ?_
  refine Ends.setB (by simp; omega) (by simp; omega) ?_
  refine Ends.setB (by simp; omega) (by simp; omega) ?_
  refine Ends.mono (Ends.whileL (PwInv σ0 b c) (min b (c + 2)) 24 ?_ le_rfl ?_ ?_) (by simp; omega)
    (fun σ h => h)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [State.setv, hm1]
    · simp [State.setv, hy1 0 (by decide)]
    · simp [State.setv, hy1 1 (by decide), h1]
    · simp [State.setv, hy1 2 (by decide), h2]
    · simp [State.setv, h12]
    · simp [State.setv]
    · simp [State.setv]
    · simp [State.setv]; omega
  · intro i σ hi hI
    have hi' : i < b ∧ i < c + 2 := by omega
    refine ⟨by simp; omega, ?_, pwBody_spec σ0 b c i hi' hw σ hI⟩
    simp [hI.2.2.2.2.2.2.2, hi']
  · intro σ hI
    obtain ⟨hm, h0, g1, g2, g12, h5, _, h7⟩ := hI
    refine ⟨by simp; omega, ?_, hm, h0, g1, g2, h5, g12⟩
    simp [h7]; omega

section VertMath
variable {n : ℕ}

theorem rankLen_pos (S : Setup n) (w : Fin n) : 0 < rankLen S w := by
  have := S.ρ.lt w; unfold rankLen; omega

theorem rankLen_le (S : Setup n) (w : Fin n) : rankLen S w ≤ 2 * n := by
  have := rr_le S.ρ w; unfold rankLen; omega

theorem rankLen_cast (S : Setup n) (w : Fin n) :
    (rankLen S w : ℤ) = (S.ρ.r w : ℤ) - S.ρ.l w := by
  have := S.ρ.lt w; unfold rankLen; push_cast [this.le]; ring

theorem pow_log_rankLen (S : Setup n) (w : Fin n) :
    2 ^ Nat.log 2 (rankLen S w) ≤ rankLen S w :=
  Nat.pow_log_le_self 2 (rankLen_pos S w).ne'

theorem log_rankLen_lt (S : Setup n) (w : Fin n) : Nat.log 2 (rankLen S w) < 2 * n := by
  have h1 := pow_log_rankLen S w
  have h2 := rankLen_le S w
  have h3 : Nat.log 2 (rankLen S w) < 2 ^ Nat.log 2 (rankLen S w) := Nat.lt_two_pow_self
  omega

theorem log_rankLen_lt_clog (S : Setup n) (w : Fin n) :
    Nat.log 2 (rankLen S w) < Nat.clog 2 (2 * n + 1) := by
  have h1 := pow_log_rankLen S w
  have h2 := rankLen_le S w
  have h3 : 2 * n + 1 ≤ 2 ^ Nat.clog 2 (2 * n + 1) := Nat.le_pow_clog (by norm_num) _
  exact (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (by omega)

theorem homeLen_eq (S : Setup n) (w : Fin n) :
    homeLen S w = min (2 ^ (Nat.clog 2 (2 * n + 1) + 2))
      (2 ^ Nat.log 2 (rankLen S w) * 2 ^ min S.b (Nat.clog 2 (2 * n + 1) + 2)) := by
  unfold homeLen scale
  rw [bigM_eq, show 4 * 2 ^ Nat.clog 2 (2 * n + 1) = 2 ^ (Nat.clog 2 (2 * n + 1) + 2) by ring]
  set c := Nat.clog 2 (2 * n + 1)
  set a := Nat.log 2 (rankLen S w)
  rcases le_total S.b (c + 2) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have h1 : 2 ^ (c + 2) ≤ 2 ^ a * 2 ^ (c + 2) := Nat.le_mul_of_pos_left _ (by positivity)
    have h2 : 2 ^ (c + 2) ≤ 2 ^ S.b := Nat.pow_le_pow_right (by norm_num) h
    have h3 : 2 ^ (c + 2) ≤ 2 ^ a * 2 ^ S.b :=
      h2.trans (Nat.le_mul_of_pos_left _ (by positivity))
    rw [min_eq_left h1, min_eq_left h3]

theorem roundUnit_eq (S : Setup n) (w : Fin n) :
    roundUnit S w = 2 ^ (Nat.log 2 (rankLen S w) - min S.b (Nat.clog 2 (2 * n + 1) + 2)) := by
  unfold roundUnit scale
  have hac := log_rankLen_lt_clog S w
  set c := Nat.clog 2 (2 * n + 1)
  set a := Nat.log 2 (rankLen S w)
  rcases le_or_gt S.b a with h | h
  · rw [min_eq_left (by omega), Nat.pow_div h (by norm_num)]
    exact max_eq_right (Nat.one_le_two_pow)
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)]
    rw [show a - min S.b (c + 2) = 0 by omega]; simp

end VertMath

theorem iteMin {lim : Limits} {P : Program} {d : ℕ} (σ : State) :
    Ends lim P d (.ite (v 12 <' v 11) (.set 11 (v 12)) .skip) σ 6
      (fun σ' => σ'.mem = σ.mem ∧ σ'.loc 11 = min (σ.loc 12) (σ.loc 11) ∧
        ∀ y, y ≠ 11 → σ'.loc y = σ.loc y) := by
  refine Ends.iteL (by simp) (by simp) (fun h => ?_) (fun h => ?_)
  · refine Ends.setL (by simp) (by simp) ⟨rfl, ?_, fun y hy => by simp [State.setv, hy]⟩
    simp only [Cond.Holds, Expr.val] at h
    simp [State.setv, min_eq_left h.le]
  · simp only [Cond.Holds, Expr.val] at h
    exact Ends.skip' ⟨rfl, (min_eq_right (not_lt.1 h)).symm, fun _ _ => rfl⟩

def outerVert : Stmt :=
  .set 9 (M (k 3 +' k 3 *' v 0 +' v 8) -' M (k 3 +' k 2 *' v 0 +' v 8)) ;;
  .set 10 (k 1) ;;
  .while (v 10 *' k 2 <' v 9 +' k 1) (.set 10 (v 10 *' k 2)) ;;
  .set 11 (v 10 *' v 5) ;;
  .ite (v 12 <' v 11) (.set 11 (v 12)) .skip ;;
  .set 13 (k 1) ;;
  .while (v 13 *' v 5 <' v 10) (.set 13 (v 13 *' k 2)) ;;
  .store (k 3 +' k 5 *' v 0 +' v 8) (v 9) ;;
  .store (k 3 +' k 6 *' v 0 +' v 8) (v 10) ;;
  .store (k 3 +' k 7 *' v 0 +' v 8) (v 11) ;;
  .store (k 3 +' k 8 *' v 0 +' v 8) (v 13)

def bodyVert : Stmt := preVert ;; forL 8 (k 0) (v 0) outerVert

theorem upd4 (f : ℕ → ℤ) (a3 a4 a5 a6 x : ℕ) (v3 v4 v5 v6 : ℤ) :
    Function.update (Function.update (Function.update (Function.update f a3 v3) a4 v4) a5 v5)
      a6 v6 x = if x = a6 then v6 else if x = a5 then v5 else if x = a4 then v4 else
        if x = a3 then v3 else f x := by
  simp only [Function.update_apply]

section Vert
variable {n : ℕ}

def OV (S : Setup n) (c e : ℕ) (mem : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  σ.loc 0 = n ∧ σ.loc 5 = 2 ^ e ∧ σ.loc 8 = i ∧ σ.loc 12 = 2 ^ (c + 2) ∧
    Frame mem σ.mem [(vb n 3, 4 * n)] ∧
    ∀ u : Fin n, (u : ℕ) < i → σ.mem (vb n 3 + u) = rankLen S u ∧
      σ.mem (vb n 4 + u) = scale S u ∧ σ.mem (vb n 5 + u) = homeLen S u ∧
      σ.mem (vb n 6 + u) = roundUnit S u

set_option maxHeartbeats 1000000 in
theorem vert_body {lim : Limits} {P : Program} {d : ℕ} (S : Setup n) (mem : ℕ → ℤ)
    (hm0 : ArrF mem (vb n 0) (fun v => (S.ρ.l v : ℤ)))
    (hm1 : ArrF mem (vb n 1) (fun v => (S.ρ.r v : ℤ)))
    (hsp : 3 + 9 * n ≤ lim.space) (hw : (64 * n * n + 64 * n + 64 : ℤ) ≤ lim.word)
    (i : ℕ) (hi : i < n) (σ : State)
    (hI : OV S (Nat.clog 2 (2 * n + 1)) (min S.b (Nat.clog 2 (2 * n + 1) + 2)) mem i σ) :
    Ends lim P d outerVert σ (44 * n + 82)
      (fun σ' => σ'.loc 8 = i ∧ OV S (Nat.clog 2 (2 * n + 1))
        (min S.b (Nat.clog 2 (2 * n + 1) + 2)) mem (i + 1) (σ'.setv 8 (i + 1))) := by
  set c := Nat.clog 2 (2 * n + 1) with hc
  set e := min S.b (c + 2) with he
  obtain ⟨h0, h5, h8, h12, hfr, hpre⟩ := hI
  have hl : ArrF σ.mem (vb n 0) (fun v => (S.ρ.l v : ℤ)) := fun u => by
    rw [hfr (vb n 0 + u) (by simp [vb]; omega)]; exact hm0 u
  have hr : ArrF σ.mem (vb n 1) (fun v => (S.ρ.r v : ℤ)) := fun u => by
    rw [hfr (vb n 1 + u) (by simp [vb]; omega)]; exact hm1 u
  have hsp' : ((3 + 9 * n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hsp'
  have hiz : (i : ℤ) < n := by exact_mod_cast hi
  have hnn : (0 : ℤ) ≤ 64 * n * n := by positivity
  set w : Fin n := ⟨i, hi⟩
  set L := rankLen S w with hLdef
  set a := Nat.log 2 L with hadef
  have hLz : (L : ℤ) = (S.ρ.r w : ℤ) - S.ρ.l w := rankLen_cast S w
  have hpa : 2 ^ a ≤ L := pow_log_rankLen S w
  have hL2 : L ≤ 2 * n := rankLen_le S w
  have hL1 : 0 < L := rankLen_pos S w
  have ha2 : a < 2 * n := log_rankLen_lt S w
  have hM : 2 ^ (c + 2) ≤ 16 * n + 4 := by
    have := bigM_le n; rw [bigM_eq, ← hc] at this
    have h4 : 2 ^ (c + 2) = 4 * 2 ^ c := by ring
    omega
  have he2 : 2 ^ e ≤ 2 ^ (c + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpaZ : (2 : ℤ) ^ a ≤ 2 * n := by exact_mod_cast hpa.trans hL2
  have heZ : (2 : ℤ) ^ e ≤ 16 * n + 4 := by exact_mod_cast he2.trans hM
  have hcZ : (2 : ℤ) ^ (c + 2) ≤ 16 * n + 4 := by exact_mod_cast hM
  have ha0 : (0 : ℤ) < 2 ^ a := by positivity
  have he0 : (0 : ℤ) < 2 ^ e := by positivity
  have hprod : (2 : ℤ) ^ a * 2 ^ e ≤ 2 * n * (16 * n + 4) := by
    apply mul_le_mul hpaZ heZ he0.le (by positivity)
  have hprod' : (2 : ℤ) ^ a * 2 ^ e ≤ 32 * n * n + 8 * n := by linarith
  have hLZ1 : (L : ℤ) ≤ 2 * n := by exact_mod_cast hL2
  have hrw : (S.ρ.r w : ℤ) ≤ 2 * n := by exact_mod_cast rr_le S.ρ w
  have hlw : (S.ρ.l w : ℤ) ≤ 2 * n := by exact_mod_cast rl_le S.ρ w
  have e1 : ((3 : ℤ) + 3 * n + i).toNat = vb n 1 + (w : ℕ) := by
    show _ = vb n 1 + i; simp [vb]; omega
  have e2 : ((3 : ℤ) + 2 * n + i).toNat = vb n 0 + (w : ℕ) := by
    show _ = vb n 0 + i; simp [vb]; omega
  unfold outerVert
  refine Ends.setB (by simp [h0, h8, e1, e2, hl w, hr w, Limits.Addr, abs_le]; omega)
    (by simp <;> omega) ?_
  refine Ends.setB (by simp; omega) (by simp <;> omega) ?_
  refine Ends.seqB (T₁ := a * ((v 10 *' k 2 <' v 9 +' k 1).cost + 1 + 4) +
    ((v 10 *' k 2 <' v 9 +' k 1).cost + 1)) (by simp; omega)
    (Ends.mono (dblL _ 10 _ a (by simp [State.setv]) (by omega) (by omega) ?_) le_rfl ?_)
  · intro j hj σ' _ hx hy
    have g9 : σ'.loc 9 = L := by
      rw [hy 9 (by decide)]; simp [State.setv, h0, h8, e1, e2, hl w, hr w, hLz]
    have hj2 : (2 : ℤ) ^ j ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) hj
    have hj0 : (0 : ℤ) < 2 ^ j := by positivity
    have hL0 : (0 : ℤ) ≤ L := by positivity
    refine ⟨by simp [hx, g9, abs_le]; constructorm* _ ∧ _ <;> linarith, ?_⟩
    simp only [Cond.Holds, Expr.val, Op.eval, hx, g9]
    rw [show (2 : ℤ) ^ j * ((2 : ℕ) : ℤ) = ((2 ^ (j + 1) : ℕ) : ℤ) by push_cast; ring,
      Nat.cast_one, Int.lt_add_one_iff, Nat.cast_le, ← Nat.le_log_iff_pow_le (by norm_num) hL1.ne']
    omega
  intro σC ⟨mC, h10C, yC⟩
  have f0 : σC.loc 0 = n := by rw [yC 0 (by decide)]; simp [State.setv, h0]
  have f5 : σC.loc 5 = 2 ^ e := by rw [yC 5 (by decide)]; simp [State.setv, h5]
  have f8 : σC.loc 8 = i := by rw [yC 8 (by decide)]; simp [State.setv, h8]
  have f12 : σC.loc 12 = 2 ^ (c + 2) := by rw [yC 12 (by decide)]; simp [State.setv, h12]
  have f9 : σC.loc 9 = L := by
    rw [yC 9 (by decide)]; simp [State.setv, h0, h8, e1, e2, hl w, hr w, hLz]
  have fm : σC.mem = σ.mem := by rw [mC]; simp [State.setv]
  refine Ends.setB (by simp [h10C, f5, abs_le]; first | linarith | (constructorm* _ ∧ _ <;> linarith))
    (by simp <;> omega) ?_
  refine Ends.seqB (T₁ := 6) (by simp; omega) (Ends.mono (iteMin _) le_rfl ?_)
  intro σD ⟨mD, h11D, yD⟩
  have d11 : σD.loc 11 = min (2 ^ (c + 2)) (2 ^ a * 2 ^ e) := by
    rw [h11D]; simp [State.setv, f12, h10C, f5]
  have dy : ∀ y, y ≠ 11 → σD.loc y = σC.loc y := fun y hy => by
    rw [yD y hy]; simp [State.setv, hy]
  have dm : σD.mem = σ.mem := by rw [mD]; simpa [State.setv] using fm
  refine Ends.setB (by simp; omega) (by simp <;> omega) ?_
  have hae : (2 : ℤ) ^ (a - e) ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) (by omega)
  refine Ends.seqB (T₁ := (a - e) * ((v 13 *' v 5 <' v 10).cost + 1 + 4) +
    ((v 13 *' v 5 <' v 10).cost + 1)) (by simp; omega)
    (Ends.mono (dblL _ 13 _ (a - e) (by simp [State.setv]) (by omega) (by omega) ?_) le_rfl ?_)
  · intro j hj σ' _ hx hy
    have g5 : σ'.loc 5 = 2 ^ e := by
      rw [hy 5 (by decide)]; simp [State.setv, dy 5 (by decide), f5]
    have g10 : σ'.loc 10 = 2 ^ a := by
      rw [hy 10 (by decide)]; simp [State.setv, dy 10 (by decide), h10C]
    have hj2 : (2 : ℤ) ^ j ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) (by omega)
    have hj0 : (0 : ℤ) < 2 ^ j := by positivity
    have hje : (2 : ℤ) ^ j * 2 ^ e ≤ 2 ^ a * 2 ^ e := mul_le_mul_of_nonneg_right hj2 he0.le
    have hje0 : (0 : ℤ) < 2 ^ j * 2 ^ e := by positivity
    refine ⟨by simp [hx, g5, g10, abs_le]; first | linarith | (constructorm* _ ∧ _ <;> linarith), ?_⟩
    simp only [Cond.Holds, Expr.val, Op.eval, hx, g5, g10]
    rw [← pow_add, pow_lt_pow_iff_right₀ (by norm_num)]
    omega
  intro σE ⟨mE, h13E, yE⟩
  have ey : ∀ y, y ≠ 11 → y ≠ 13 → σE.loc y = σC.loc y := fun y hy hy' => by
    rw [yE y hy']; simp [State.setv, hy', dy y hy]
  have e11 : σE.loc 11 = min (2 ^ (c + 2)) (2 ^ a * 2 ^ e) := by
    rw [yE 11 (by decide)]; simp [State.setv, d11]
  have em : σE.mem = σ.mem := by rw [mE]; simpa [State.setv] using dm
  have k0 := ey 0 (by decide) (by decide)
  have k8 := ey 8 (by decide) (by decide)
  have k5 := ey 5 (by decide) (by decide)
  have k12 := ey 12 (by decide) (by decide)
  have k9 := ey 9 (by decide) (by decide)
  have k10 := ey 10 (by decide) (by decide)
  rw [f0] at k0; rw [f8] at k8; rw [f5] at k5; rw [f12] at k12; rw [f9] at k9; rw [h10C] at k10
  refine Ends.storeB (by simp [k0, k8, abs_le]; omega) (by simp)
    (by simp [Limits.Addr, k0, k8]; omega) (by simp <;> omega) ?_
  refine Ends.storeB (by simp [State.setm, k0, k8, abs_le]; omega) (by simp)
    (by simp [State.setm, Limits.Addr, k0, k8]; omega) (by simp <;> omega) ?_
  refine Ends.storeB (by simp [State.setm, k0, k8, abs_le]; omega) (by simp)
    (by simp [State.setm, Limits.Addr, k0, k8]; omega) (by simp <;> omega) ?_
  refine Ends.storeL (by simp [State.setm, k0, k8, abs_le]; omega) (by simp)
    (by simp [State.setm, Limits.Addr, k0, k8]; omega) (by simp <;> omega) ?_
  have a3 : ((3 : ℤ) + 5 * n + i).toNat = vb n 3 + i := by simp only [vb]; omega
  have a4 : ((3 : ℤ) + 6 * n + i).toNat = vb n 4 + i := by simp only [vb]; omega
  have a5 : ((3 : ℤ) + 7 * n + i).toNat = vb n 5 + i := by simp only [vb]; omega
  have a6 : ((3 : ℤ) + 8 * n + i).toNat = vb n 6 + i := by simp only [vb]; omega
  have hi1 : 1 ≤ n := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [State.setm, k8]
  · simp [State.setm, State.setv, k0]
  · simp [State.setm, State.setv, k5]
  · simp [State.setv]
  · simp [State.setm, State.setv, k12]
  · intro x hx
    simp only [List.mem_singleton, forall_eq] at hx
    simp only [State.setm, State.setv, Expr.val, Op.eval, k0, k8, k9, k10, e11, h13E, Nat.cast_ofNat, a3, a4, a5, a6, upd4, em]
    rw [if_neg (by simp only [vb] at hx ⊢; omega), if_neg (by simp only [vb] at hx ⊢; omega),
      if_neg (by simp only [vb] at hx ⊢; omega), if_neg (by simp only [vb] at hx ⊢; omega)]
    exact hfr x (by simpa using hx)
  · intro u hu
    simp only [State.setm, State.setv, Expr.val, Op.eval, k0, k8, k9, k10, e11, h13E, Nat.cast_ofNat, a3, a4, a5, a6, upd4, em]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
    · obtain ⟨p3, p4, p5, p6⟩ := hpre u hu
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [if_neg (by simp only [vb]; omega), if_neg (by simp only [vb]; omega),
          if_neg (by simp only [vb]; omega), if_neg (by simp only [vb]; omega), p3]
      · rw [if_neg (by simp only [vb]; omega), if_neg (by simp only [vb]; omega),
          if_neg (by simp only [vb]; omega), if_neg (by simp only [vb]; omega), p4]
      · rw [if_neg (by simp only [vb]; omega), if_neg (by simp only [vb]; omega),
          if_neg (by simp only [vb]; omega), if_neg (by simp only [vb]; omega), p5]
      · rw [if_neg (by simp only [vb]; omega), if_neg (by simp only [vb]; omega),
          if_neg (by simp only [vb]; omega), if_neg (by simp only [vb]; omega), p6]
    · have hw' : u = w := Fin.ext hu
      subst hw'
      have hu' : ((w : Fin n) : ℕ) = i := rfl
      rw [hu']
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [if_neg (by simp only [vb]; omega), if_neg (by simp only [vb]; omega),
          if_neg (by simp only [vb]; omega), if_pos rfl]
      · rw [if_neg (by simp only [vb]; omega), if_neg (by simp only [vb]; omega), if_pos rfl]
        simp [scale, ← hLdef, ← hadef]
      · rw [if_neg (by simp only [vb]; omega), if_pos rfl, homeLen_eq, ← hLdef, ← hadef]
        push_cast; rfl
      · rw [if_pos rfl, roundUnit_eq, ← hLdef, ← hadef]
        push_cast; rfl

theorem specVert (P : Program) (hP : P[iVert]? = some bodyVert) : SpecVert P := by
  refine ⟨bodyVert, hP, ?_⟩
  intro lim d n K b p q ρ mem hok hm0 hm1
  set c := Nat.clog 2 (2 * n + 1) with hc
  have hs := ok_space hok
  have hw := (ok_word hok).1
  have hw4 := (ok_word hok).2
  have hs' : ((3 + 29 * n + 8 * K + 2 * b + 8 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hs
  push_cast at hs' hw4
  have hn : (0 : ℤ) ≤ n := by positivity
  have hq : (0 : ℤ) ≤ q := by positivity
  have hw2 : (64 * n * n + 64 * n + 64 : ℤ) ≤ lim.word := by
    have : (64 * n * n + 64 * n + 64 : ℤ) ≤ 2 ^ 20 * ((n : ℤ) + q + 2) ^ 4 := by
      have h2 : (1 : ℤ) ≤ ((n : ℤ) + q + 2) ^ 2 := by nlinarith
      nlinarith
    omega
  have hK : K = 2 ^ (c + 3) := by rw [hok.hK, bigM_eq, ← hc]; ring
  have hKw : (2 : ℤ) ^ (c + 3) ≤ lim.word := by
    have : ((2 ^ (c + 3) : ℕ) : ℤ) ≤ K := by rw [hK]
    push_cast at this; omega
  have hcn : c ≤ n + 1 := clog_le_n n
  have hb := hok.hb
  have key : 2 + (n * (8 + (44 * n + 82)) + 4) + (40 * c + 100) ≤ 300 * (n + 1) ^ 2 := by
    nlinarith
  unfold bodyVert
  refine Ends.seqB (T₁ := 40 * c + 100) (by omega)
    (Ends.mono (preVert_spec _ b c (by omega) (by simp [stdArgs, hK]) (by simp [stdArgs]) hKw)
      le_rfl ?_)
  intro σ1 ⟨m1, g0, g1, g2, g5, g12⟩
  refine Ends.forL' 0 n (44 * n + 82) (OV ⟨ρ, b, 0⟩ c (min b (c + 2)) mem) (by simp; omega)
    (by simp) (Nat.zero_le _) (by omega) ?_ ?_
    (fun i σ _ hi hI => vert_body ⟨ρ, b, 0⟩ mem hm0 hm1 (by omega) hw2 i hi σ hI)
    (by simp [forOv]; omega) ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [State.setv, g0, stdArgs]
    · simp [State.setv, g5]
    · simp [State.setv]
    · simp [State.setv, g12]
    · intro a _; simp [State.setv, m1]
    · intro u hu; omega
  · intro j σ _ _ hI
    exact ⟨hI.2.2.1, by simp, by simp [hI.1]⟩
  · intro σ hI
    obtain ⟨_, _, _, _, hfr, hpre⟩ := hI
    exact ⟨fun v => (hpre v v.2).1, fun v => (hpre v v.2).2.1, fun v => (hpre v v.2).2.2.1,
      fun v => (hpre v v.2).2.2.2, hfr⟩

end Vert

end IntervalMaxCutEPTAS.Impl.F1

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Light

abbrev bodyB : Stmt := F1.bodyB
abbrev bodyM : Stmt := F1.bodyM
abbrev bodyRank : Stmt := F1.bodyRank
abbrev bodyDeg : Stmt := F1.bodyDeg
abbrev bodyVert : Stmt := F1.bodyVert

theorem specB (P : Program) (hP : P[iB]? = some bodyB) : SpecB P := F1.specB P hP
theorem specM (P : Program) (hP : P[iM]? = some bodyM) : SpecM P := F1.specM P hP
theorem specRank (P : Program) (hP : P[iRank]? = some bodyRank) : SpecRank P := F1.specRank P hP
theorem specDeg (P : Program) (hP : P[iDeg]? = some bodyDeg) : SpecDeg P := F1.specDeg P hP
theorem specVert (P : Program) (hP : P[iVert]? = some bodyVert) : SpecVert P := F1.specVert P hP

end IntervalMaxCutEPTAS.Impl
end


