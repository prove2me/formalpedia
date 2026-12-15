-- Prove2me | solution 1 for SimpleOmega94.local_conc_step13
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T04:04:36.00013+00:00
-- url     : https://prove2.me/submissions/bf489f15-5091-4c55-b983-4eac514f6d31

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Theorems.hex_e9.hex_c6.Thm_SimpleOmega94_cauchy_cluster_fusion
import Theorems.hex_1b.hex_b9.Thm_SimpleOmega94_local_conc_step1
import Theorems.hex_8e.hex_ce.Thm_SimpleOmega94_local_conc_step8
import Theorems.hex_e2.hex_8e.Thm_SimpleOmega94_local_conc_step11
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

set_option autoImplicit false

open BigOperators SimpleOmega94
open scoped Classical

noncomputable section

/-! ## Section 1: Graph `walkReach` utilities -/

private def walkReachOf {numHost : ℕ} (adj : Fin numHost → Fin numHost → Bool) :
    ℕ → Fin numHost → Fin numHost → Prop :=
  Nat.rec (fun u v => u = v)
    (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)

private lemma walkReachOf_refl {numHost : ℕ} (adj : Fin numHost → Fin numHost → Bool)
    (k : ℕ) (u : Fin numHost) : walkReachOf adj k u u := by
  induction k with
  | zero => rfl
  | succ k ih => exact Or.inl ih

private lemma walkReachOf_mono {numHost : ℕ} (adj : Fin numHost → Fin numHost → Bool)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {u v : Fin numHost}
    (h : walkReachOf adj k₁ u v) : walkReachOf adj k₂ u v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private lemma walkReachOf_trans {numHost : ℕ} (adj : Fin numHost → Fin numHost → Bool)
    {k₁ k₂ : ℕ} {u w v : Fin numHost}
    (h₁ : walkReachOf adj k₁ u w) (h₂ : walkReachOf adj k₂ w v) :
    walkReachOf adj (k₁ + k₂) u v := by
  induction k₂ generalizing v with
  | zero =>
    change w = v at h₂
    subst h₂
    simpa using h₁
  | succ k₂ ih =>
    rcases h₂ with h₂ | ⟨x, hx, hadj⟩
    · exact Or.inl (ih h₂)
    · exact Or.inr ⟨x, ih hx, hadj⟩

private lemma walkReachOf_step {numHost : ℕ} (adj : Fin numHost → Fin numHost → Bool)
    {u v : Fin numHost} (h : adj u v = true) : walkReachOf adj 1 u v :=
  Or.inr ⟨u, rfl, h⟩

private lemma walkReachOf_symm {numHost : ℕ} (adj : Fin numHost → Fin numHost → Bool)
    (hSym : ∀ u v, adj u v = adj v u) {k : ℕ} {u v : Fin numHost}
    (h : walkReachOf adj k u v) : walkReachOf adj k v u := by
  induction k generalizing v with
  | zero => exact h.symm
  | succ k ih =>
    rcases h with h | ⟨w, hw, hadj⟩
    · exact Or.inl (ih h)
    · have h1 : walkReachOf adj 1 v w := walkReachOf_step adj (by rw [hSym]; exact hadj)
      have h2 : walkReachOf adj k w u := ih hw
      have h3 := walkReachOf_trans adj h1 h2
      rwa [Nat.add_comm] at h3

private lemma walkReachOf_card_le {numHost g : ℕ} (adj : Fin numHost → Fin numHost → Bool)
    (hDeg : ∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g)
    (k : ℕ) (u : Fin numHost) :
    (Finset.univ.filter fun v => walkReachOf adj k u v).card ≤ (g + 1) ^ k := by
  induction k with
  | zero =>
    have hsub : (Finset.univ.filter fun v => walkReachOf adj 0 u v) ⊆ {u} := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hv ⊢
      exact hv.symm
    exact le_trans (Finset.card_le_card hsub) (by simp)
  | succ k ih =>
    let S := Finset.univ.filter fun v => walkReachOf adj k u v
    let N (w : Fin numHost) := Finset.univ.filter fun v => adj w v = true
    have hsub : (Finset.univ.filter fun v => walkReachOf adj (k + 1) u v) ⊆
        S ∪ S.biUnion N := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with hv | ⟨w, hw, hadj⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩)
    calc (Finset.univ.filter fun v => walkReachOf adj (k + 1) u v).card
        ≤ (S ∪ S.biUnion N).card := Finset.card_le_card hsub
      _ ≤ S.card + (S.biUnion N).card := Finset.card_union_le _ _
      _ ≤ S.card + ∑ w ∈ S, (N w).card := Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ S.card + ∑ _w ∈ S, g := Nat.add_le_add_left (Finset.sum_le_sum fun w _ => hDeg w) _
      _ = S.card * (g + 1) := by simp [Nat.mul_add]; ring
      _ ≤ (g + 1) ^ k * (g + 1) := Nat.mul_le_mul_right _ ih
      _ = (g + 1) ^ (k + 1) := by rw [pow_succ]

/-! ## Section 2: Part (13a) — Linial 1-round polynomial color reduction & locality propagation -/

private lemma two_mul_add_one_sq_le_two_pow : ∀ m : ℕ, 10 ≤ m → (2 * m + 1) ^ 2 ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (2 * (k + 1) + 1) ^ 2 ≤ 2 * (2 * k + 1) ^ 2 := by nlinarith
    calc (2 * (k + 1) + 1) ^ 2
        ≤ 2 * (2 * k + 1) ^ 2 := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]

private def binPoly (q d c : ℕ) : Polynomial (ZMod q) :=
  ∑ i : Fin d, Polynomial.C (((c / 2 ^ i.1) % 2 : ℕ) : ZMod q) * Polynomial.X ^ i.1

private lemma binPoly_coeff (q d c k : ℕ) :
    (binPoly q d c).coeff k = if k < d then (((c / 2 ^ k) % 2 : ℕ) : ZMod q) else 0 := by
  unfold binPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < d
  · rw [if_pos hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hne
      have hne' : k ≠ i.1 := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : k ≠ i.1 := fun h => hk (h ▸ i.2)
    simp [hne]

private lemma binPoly_natDegree_le (q d c : ℕ) : (binPoly q d c).natDegree ≤ d :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
    rw [binPoly_coeff, if_neg (by omega)]

private lemma nat_eq_of_binary_digits :
    ∀ (d a b : ℕ), a < 2 ^ d → b < 2 ^ d →
      (∀ i < d, (a / 2 ^ i) % 2 = (b / 2 ^ i) % 2) → a = b := by
  intro d
  induction d with
  | zero => intro a b ha hb _; simp at ha hb; omega
  | succ d ih =>
    intro a b ha hb hdig
    have ha' : a / 2 < 2 ^ d := by rw [pow_succ, mul_comm] at ha; omega
    have hb' : b / 2 < 2 ^ d := by rw [pow_succ, mul_comm] at hb; omega
    have hdiv : a / 2 = b / 2 := by
      refine ih (a / 2) (b / 2) ha' hb' fun i hi => ?_
      have h := hdig (i + 1) (by omega)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
      exact h
    have hmod : a % 2 = b % 2 := by
      have h := hdig 0 (Nat.succ_pos d)
      simpa using h
    omega

private lemma binPoly_ne_of_ne {q : ℕ} [Fact (Nat.Prime q)] {d a b : ℕ}
    (ha : a < 2 ^ d) (hb : b < 2 ^ d) (hne : a ≠ b) :
    binPoly q d a ≠ binPoly q d b := by
  intro heq
  apply hne
  refine nat_eq_of_binary_digits d a b ha hb fun i hi => ?_
  have hc := congrArg (fun P => P.coeff i) heq
  rw [binPoly_coeff, binPoly_coeff, if_pos hi, if_pos hi] at hc
  have hq2 : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
  have hlt1 : (a / 2 ^ i) % 2 < q := lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) hq2
  have hlt2 : (b / 2 ^ i) % 2 < q := lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) hq2
  have hv := congrArg ZMod.val hc
  rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv

private lemma binPoly_collision_card {q : ℕ} [Fact (Nat.Prime q)] {d a b : ℕ}
    (ha : a < 2 ^ d) (hb : b < 2 ^ d) (hne : a ≠ b) :
    (Finset.univ.filter fun α : Fin q =>
      (binPoly q d a).eval (α.1 : ZMod q) = (binPoly q d b).eval (α.1 : ZMod q)).card ≤ d := by
  let P : Polynomial (ZMod q) := binPoly q d a - binPoly q d b
  have hPne : P ≠ 0 := sub_ne_zero.mpr (binPoly_ne_of_ne ha hb hne)
  have hdeg : P.natDegree ≤ d :=
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le (binPoly_natDegree_le q d a) (binPoly_natDegree_le q d b))
  have hcard_le : (Finset.univ.filter fun α : Fin q =>
      (binPoly q d a).eval (α.1 : ZMod q) = (binPoly q d b).eval (α.1 : ZMod q)).card ≤
      P.roots.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun α : Fin q => (α.1 : ZMod q)) ?_ ?_
    · intro α hα
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hα
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, hα, sub_self]
    · intro α₁ _ α₂ _ heq
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt α₁.2, ZMod.val_natCast_of_lt α₂.2] at hv
      exact Fin.ext hv
  exact le_trans hcard_le (le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' P) hdeg))

private def locReach {numCols : ℕ} (locAdj : Fin numCols → Fin numCols → Bool) :
    ℕ → Fin numCols → Fin numCols → Bool
  | 0, c₁, c₂ => decide (c₁ = c₂)
  | k + 1, c₁, c₂ =>
      locReach locAdj k c₁ c₂ ||
        decide (∃ w : Fin numCols, locReach locAdj k c₁ w = true ∧ locAdj w c₂ = true)

private lemma part13a_linial (g U B₀ : ℕ) (hg : 1 ≤ g) (hU : 1 ≤ U) :
    ∃ (C_D q : ℕ)
      (linialColor :
        ∀ (numCols : ℕ), Fin numCols → (Fin numCols → Bool) →
          (Fin numCols → Fin numCols → Bool) → Fin (q * q)),
      B₀ ≤ C_D ∧ 1 ≤ q ∧ 2 ≤ q * q ∧ (q * q) * (2 * U) + 1 ≤ C_D ∧
      ∀ (numCols numHost R_ball : ℕ),
        numCols ≤ C_D → 2 * U + 1 ≤ R_ball →
        ∀ (adj : Fin numHost → Fin numHost → Bool),
          (∀ u v, adj u v = adj v u) →
          (∀ u, adj u u = false) →
          (∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g) →
          let walkReach : ℕ → Fin numHost → Fin numHost → Prop :=
            Nat.rec (fun u v => u = v)
              (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)
          ∀ (col : Fin numHost → Fin numCols),
            (∀ u v, u ≠ v → walkReach (2 * R_ball) u v → col u ≠ col v) →
            let ballOf (h : Fin numHost) (c : Fin numCols) : Option (Fin numHost) :=
              @dite _ (∃ h' : Fin numHost, walkReach R_ball h h' ∧ col h' = c)
                (Classical.propDecidable _)
                (fun hex => some (Classical.choose hex)) (fun _ => none)
            let col' (h : Fin numHost) : Fin (q * q) :=
              linialColor numCols (col h)
                (fun c => (ballOf h c).isSome)
                (fun c₁ c₂ => match ballOf h c₁, ballOf h c₂ with
                  | some h₁, some h₂ => adj h₁ h₂
                  | _, _ => false)
            ∀ u v : Fin numHost, u ≠ v → walkReach (2 * U + 1) u v → col' u ≠ col' v := by
  let Δ : ℕ := (g + 1) ^ (2 * U + 1)
  have hΔ1 : 1 ≤ Δ := Nat.one_le_pow _ _ (by omega)
  let A : ℕ := 4 * Δ ^ 2 * (2 * U) + 1
  let m : ℕ := max 10 (max (Nat.log 2 (B₀ + 1) + 1) (Nat.log 2 A + 1))
  have hm10 : 10 ≤ m := le_max_left _ _
  have hmB : Nat.log 2 (B₀ + 1) + 1 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hmA : Nat.log 2 A + 1 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  let C_D : ℕ := 2 ^ (2 * m)
  let d : ℕ := 2 * m + 1
  have hΔd_ne : Δ * d ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  obtain ⟨q, hqPrime, hΔd_lt_q, hq_le_2Δd⟩ := Nat.exists_prime_lt_and_le_two_mul (Δ * d) hΔd_ne
  have : Fact (Nat.Prime q) := ⟨hqPrime⟩
  have hq2 : 2 ≤ q := hqPrime.two_le
  have hq1 : 1 ≤ q := by omega
  have hqq2 : 2 ≤ q * q := by nlinarith
  have hB0_le : B₀ ≤ C_D := by
    have h1 : B₀ + 1 < 2 ^ (Nat.log 2 (B₀ + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (B₀ + 1)
    have h2 : 2 ^ (Nat.log 2 (B₀ + 1) + 1) ≤ 2 ^ (2 * m) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hA_le_2m : A ≤ 2 ^ m := by
    have h1 : A < 2 ^ (Nat.log 2 A + 1) := Nat.lt_pow_succ_log_self (by norm_num) A
    have h2 : 2 ^ (Nat.log 2 A + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hmA
    omega
  have hqqU_le : (q * q) * (2 * U) + 1 ≤ C_D := by
    have hd_sq : d ^ 2 ≤ 2 ^ m := two_mul_add_one_sq_le_two_pow m hm10
    have hq_sq : q * q ≤ 4 * Δ ^ 2 * d ^ 2 := by nlinarith
    have hd1 : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc (q * q) * (2 * U) + 1
        ≤ (4 * Δ ^ 2 * d ^ 2) * (2 * U) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hq_sq) 1
      _ ≤ (4 * Δ ^ 2 * (2 * U)) * d ^ 2 + 1 * d ^ 2 := by
          have : (4 * Δ ^ 2 * d ^ 2) * (2 * U) = (4 * Δ ^ 2 * (2 * U)) * d ^ 2 := by ring
          omega
      _ = A * d ^ 2 := by dsimp only [A]; ring
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hA_le_2m hd_sq
      _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
  let linialColor (numCols : ℕ) (myCol : Fin numCols) (pres : Fin numCols → Bool)
      (locAdj : Fin numCols → Fin numCols → Bool) : Fin (q * q) :=
    let goodPred (α : Fin q) : Prop :=
      ∀ c' : Fin numCols, c' ≠ myCol → pres c' = true →
        locReach locAdj (2 * U + 1) myCol c' = true →
        (binPoly q d myCol.1).eval (α.1 : ZMod q) ≠ (binPoly q d c'.1).eval (α.1 : ZMod q)
    let α : Fin q :=
      if hex : ∃ α : Fin q, goodPred α then Classical.choose hex else ⟨0, by omega⟩
    let y : ℕ := ((binPoly q d myCol.1).eval (α.1 : ZMod q)).val
    ⟨α.1 * q + y, by
      have hylt : y < q := ZMod.val_lt _
      have hαlt : α.1 < q := α.2
      calc α.1 * q + y < α.1 * q + q := Nat.add_lt_add_left hylt _
        _ = (α.1 + 1) * q := by ring
        _ ≤ q * q := Nat.mul_le_mul_right q hαlt⟩
  refine ⟨C_D, q, linialColor, hB0_le, hq1, hqq2, hqqU_le, ?_⟩
  intro numCols numHost R_ball hNumCols hRball adj hAdjSym _hAdjIrr hDegG walkReach col hCol2R
    ballOf col' u v huv hreach_uv
  have hball_uniq : ∀ h h' : Fin numHost, walkReachOf adj R_ball h h' →
      ballOf h (col h') = some h' := by
    intro h h' hr
    have hex : ∃ h'' : Fin numHost, walkReach R_ball h h'' ∧ col h'' = col h' := ⟨h', hr, rfl⟩
    dsimp only [ballOf]
    rw [dif_pos hex]
    congr 1
    have hsp := Classical.choose_spec hex
    by_contra hne
    have hr1 : walkReachOf adj R_ball (Classical.choose hex) h := walkReachOf_symm adj hAdjSym hsp.1
    have hr2 : walkReachOf adj (2 * R_ball) (Classical.choose hex) h' := by
      rw [two_mul]; exact walkReachOf_trans adj hr1 hr
    exact hCol2R (Classical.choose hex) h' hne hr2 hsp.2
  have hball_some : ∀ h c h', ballOf h c = some h' → walkReachOf adj R_ball h h' ∧ col h' = c := by
    intro h c h' hs
    dsimp only [ballOf] at hs
    split_ifs at hs with hex
    rw [← Option.some.inj hs]; exact Classical.choose_spec hex
  let locAdjOf (h : Fin numHost) (c₁ c₂ : Fin numCols) : Bool :=
    match ballOf h c₁, ballOf h c₂ with
    | some h₁, some h₂ => adj h₁ h₂
    | _, _ => false
  have hlocReach_iff : ∀ (h : Fin numHost) (k : ℕ), k ≤ R_ball → ∀ c : Fin numCols,
      locReach (locAdjOf h) k (col h) c = true ↔
        ∃ h' : Fin numHost, walkReachOf adj k h h' ∧ col h' = c := by
    intro h k
    induction k with
    | zero =>
      intro _ c
      simp only [locReach, decide_eq_true_eq]
      constructor
      · intro heq; exact ⟨h, rfl, heq⟩
      · rintro ⟨h', hr, hc⟩; change h = h' at hr; subst hr; exact hc
    | succ k ih =>
      intro hk c
      simp only [locReach, Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (hprev | ⟨w, hw, hadj⟩)
        · obtain ⟨h', hr, hc⟩ := (ih (by omega) c).mp hprev
          exact ⟨h', Or.inl hr, hc⟩
        · obtain ⟨h₁, hr₁, hc₁⟩ := (ih (by omega) w).mp hw
          dsimp only [locAdjOf] at hadj
          rw [← hc₁, hball_uniq h h₁ (walkReachOf_mono adj (by omega) hr₁)] at hadj
          cases hbc : ballOf h c with
          | none => rw [hbc] at hadj; simp at hadj
          | some h₂ =>
            rw [hbc] at hadj
            exact ⟨h₂, Or.inr ⟨h₁, hr₁, hadj⟩, (hball_some h c h₂ hbc).2⟩
      · rintro ⟨h', hr, hc⟩
        rcases hr with hr | ⟨h₁, hr₁, hadj⟩
        · exact Or.inl ((ih (by omega) c).mpr ⟨h', hr, hc⟩)
        · refine Or.inr ⟨col h₁, (ih (by omega) (col h₁)).mpr ⟨h₁, hr₁, rfl⟩, ?_⟩
          dsimp only [locAdjOf]
          have h1 : ballOf h (col h₁) = some h₁ :=
            hball_uniq h h₁ (walkReachOf_mono adj (by omega) hr₁)
          have h2 : ballOf h c = some h' := by
            rw [← hc]
            exact hball_uniq h h' (walkReachOf_mono adj hk (Or.inr ⟨h₁, hr₁, hadj⟩))
          rw [h1, h2]; exact hadj
  -- For `u`, show a good `α` exists in `linialColor`
  let presU (c : Fin numCols) : Bool := (ballOf u c).isSome
  let badC : Finset (Fin numCols) := Finset.univ.filter fun c' : Fin numCols =>
    c' ≠ col u ∧ presU c' = true ∧ locReach (locAdjOf u) (2 * U + 1) (col u) c' = true
  have hbadC_card : badC.card ≤ Δ := by
    have hsub : badC ⊆ (Finset.univ.filter fun h' : Fin numHost => walkReachOf adj (2 * U + 1) u h').image col := by
      intro c' hc'
      simp only [badC, Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      obtain ⟨h', hr, hc⟩ := (hlocReach_iff u (2 * U + 1) hRball c').mp hc'.2.2
      exact Finset.mem_image.mpr ⟨h', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, hc⟩
    exact le_trans (Finset.card_le_card hsub)
      (le_trans Finset.card_image_le (walkReachOf_card_le adj hDegG (2 * U + 1) u))
  have hCD_lt_2d : C_D < 2 ^ d := by
    dsimp only [C_D, d]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hgood_ex : ∃ α : Fin q,
      ∀ c' : Fin numCols, c' ≠ col u → presU c' = true →
        locReach (locAdjOf u) (2 * U + 1) (col u) c' = true →
        (binPoly q d (col u).1).eval (α.1 : ZMod q) ≠ (binPoly q d c'.1).eval (α.1 : ZMod q) := by
    let badA : Finset (Fin q) :=
      badC.biUnion fun c' => Finset.univ.filter fun α : Fin q =>
        (binPoly q d (col u).1).eval (α.1 : ZMod q) = (binPoly q d c'.1).eval (α.1 : ZMod q)
    have hbadA_lt : badA.card < (Finset.univ : Finset (Fin q)).card := by
      have hle : badA.card ≤ ∑ c' ∈ badC, d := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun c' hc' => ?_)
        have hne : (col u).1 ≠ c'.1 := fun h =>
          (Finset.mem_filter.mp hc').2.1 (Fin.ext h.symm)
        exact binPoly_collision_card (lt_of_lt_of_le (col u).2 (le_trans hNumCols (le_of_lt hCD_lt_2d)))
          (lt_of_lt_of_le c'.2 (le_trans hNumCols (le_of_lt hCD_lt_2d))) hne
      calc badA.card ≤ ∑ _c' ∈ badC, d := hle
        _ = badC.card * d := by simp
        _ ≤ Δ * d := Nat.mul_le_mul_right d hbadC_card
        _ < q := hΔd_lt_q
        _ = (Finset.univ : Finset (Fin q)).card := by simp
    obtain ⟨α, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hbadA_lt
    refine ⟨α, fun c' hne hpres hloc heq => hnot ?_⟩
    exact Finset.mem_biUnion.mpr ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hpres, hloc⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
  change walkReachOf adj (2 * U + 1) u v at hreach_uv
  have hcol_ne : col v ≠ col u := by
    intro heq
    exact hCol2R v u huv.symm
      (walkReachOf_symm adj hAdjSym (walkReachOf_mono adj (by omega) hreach_uv)) heq
  have hpres_v : presU (col v) = true := by
    dsimp only [presU]
    rw [hball_uniq u v (walkReachOf_mono adj hRball hreach_uv)]; rfl
  have hloc_v : locReach (locAdjOf u) (2 * U + 1) (col u) (col v) = true :=
    (hlocReach_iff u (2 * U + 1) hRball (col v)).mpr ⟨v, hreach_uv, rfl⟩
  have hαu_spec := Classical.choose_spec hgood_ex (col v) hcol_ne hpres_v hloc_v
  intro hcol'_eq
  have hval := congrArg Fin.val hcol'_eq
  dsimp only [col', linialColor] at hval
  rw [dif_pos hgood_ex] at hval
  set αu : Fin q := Classical.choose hgood_ex
  set αv : Fin q :=
    if hex : ∃ α : Fin q, ∀ c' : Fin numCols, c' ≠ col v → (ballOf v c').isSome = true →
        locReach (locAdjOf v) (2 * U + 1) (col v) c' = true →
        (binPoly q d (col v).1).eval (α.1 : ZMod q) ≠ (binPoly q d c'.1).eval (α.1 : ZMod q)
    then Classical.choose hex else ⟨0, by omega⟩
  set yu := ((binPoly q d (col u).1).eval (αu.1 : ZMod q)).val
  set yv := ((binPoly q d (col v).1).eval (αv.1 : ZMod q)).val
  have hyu : yu < q := ZMod.val_lt _
  have hyv : yv < q := ZMod.val_lt _
  have hα_eq : αu.1 = αv.1 := by
    have hd1 : (αu.1 * q + yu) / q = αu.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hyu, add_zero]
    have hd2 : (αv.1 * q + yv) / q = αv.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hyv, add_zero]
    rw [← hd1, ← hd2, hval]
  have hy_eq : yu = yv := by
    have hm1 : (αu.1 * q + yu) % q = yu := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hyu]
    have hm2 : (αv.1 * q + yv) % q = yv := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hyv]
    rw [← hm1, ← hm2, hval]
  have hα_fin : αu = αv := Fin.ext hα_eq
  have hev_eq : (binPoly q d (col u).1).eval (αu.1 : ZMod q) =
      (binPoly q d (col v).1).eval (αu.1 : ZMod q) := by
    apply ZMod.val_injective q
    dsimp only [yu, yv] at hy_eq
    rw [← hα_fin] at hy_eq
    exact hy_eq
  exact hαu_spec hev_eq

private lemma part13a_stSeq (numHost K_act r_step : ℕ) (α β : Type)
    (adj : Fin numHost → Fin numHost → Bool)
    (_hAdjSym : ∀ u v, adj u v = adj v u)
    (init : Fin numHost → α → β)
    (step : ℕ → Fin numHost → (Fin numHost → β) → β)
    (isActive : ℕ → Bool)
    (hNoop : ∀ r, isActive r = false → ∀ h prev, step r h prev = prev h)
    (hLoc : ∀ r, isActive r = true → ∀ h prev₁ prev₂,
      (∀ h', walkReachOf adj r_step h h' → prev₁ h' = prev₂ h') →
      step r h prev₁ = step r h prev₂)
    (N : ℕ) (hCard : ((Finset.range N).filter fun r => isActive r = true).card ≤ K_act)
    (h : Fin numHost) (ω₁ ω₂ : Fin numHost → α)
    (hAgree : ∀ h', walkReachOf adj (K_act * r_step) h h' → ω₁ h' = ω₂ h') :
    let stSeq (ω : Fin numHost → α) : ℕ → Fin numHost → β :=
      Nat.rec (fun h => init h (ω h)) (fun r prev h => step r h prev)
    stSeq ω₁ N h = stSeq ω₂ N h := by
  let stSeq (ω : Fin numHost → α) : ℕ → Fin numHost → β :=
    Nat.rec (fun h => init h (ω h)) (fun r prev h => step r h prev)
  have hMain : ∀ M : ℕ, ∀ h₀ : Fin numHost,
      (∀ h', walkReachOf adj (((Finset.range M).filter fun r => isActive r = true).card * r_step) h₀ h' →
        ω₁ h' = ω₂ h') →
      stSeq ω₁ M h₀ = stSeq ω₂ M h₀ := by
    intro M
    induction M with
    | zero =>
      intro h₀ hag
      exact congrArg (init h₀) (hag h₀ (walkReachOf_refl adj _ h₀))
    | succ M ih =>
      intro h₀ hag
      have hrange : (Finset.range (M + 1)).filter (fun r => isActive r = true) =
          if isActive M = true then
            insert M ((Finset.range M).filter (fun r => isActive r = true))
          else (Finset.range M).filter (fun r => isActive r = true) := by
        rw [Finset.range_add_one, Finset.filter_insert]
      cases hact : isActive M with
      | false =>
        have hstep1 : stSeq ω₁ (M + 1) h₀ = stSeq ω₁ M h₀ := hNoop M hact h₀ (stSeq ω₁ M)
        have hstep2 : stSeq ω₂ (M + 1) h₀ = stSeq ω₂ M h₀ := hNoop M hact h₀ (stSeq ω₂ M)
        rw [hstep1, hstep2]
        rw [hrange, if_neg (by rw [hact]; simp)] at hag
        exact ih h₀ hag
      | true =>
        have hnotmem : M ∉ (Finset.range M).filter (fun r => isActive r = true) := by
          simp [Finset.mem_filter, Finset.mem_range]
        have hcard_eq : ((Finset.range (M + 1)).filter (fun r => isActive r = true)).card =
            ((Finset.range M).filter (fun r => isActive r = true)).card + 1 := by
          rw [hrange, if_pos hact, Finset.card_insert_of_notMem hnotmem]
        refine hLoc M hact h₀ (stSeq ω₁ M) (stSeq ω₂ M) fun h₁ hr₁ => ?_
        refine ih h₁ fun h₂ hr₂ => hag h₂ ?_
        rw [hcard_eq, Nat.add_mul, Nat.one_mul, Nat.add_comm]
        exact walkReachOf_trans adj hr₁ hr₂
  exact hMain N h fun h' hr => hAgree h' (walkReachOf_mono adj (Nat.mul_le_mul_right r_step hCard) hr)

private lemma part13a_refSeq (numHost numCols C_D K_act r_step R_ball numVerts : ℕ)
    (adj : Fin numHost → Fin numHost → Bool)
    (_hAdjSym : ∀ u v, adj u v = adj v u)
    (col : Fin numHost → Fin numCols)
    (hostOf : Fin numVerts → Fin numHost)
    (ballOf : Fin numHost → Fin numCols → Option (Fin numHost))
    (_hBall : ∀ h c h', ballOf h c = some h' → walkReachOf adj R_ball h h' ∧ col h' = c)
    (hBallSelf : ∀ h, ballOf h (col h) = some h)
    (ref0 : Fin numHost → Fin C_D → Option (Fin numVerts))
    (refRule : ℕ → Fin numHost → Fin C_D → Option (Fin numCols × Fin C_D))
    (isActive : ℕ → Bool)
    (hRef0 : ∀ h idx u, ref0 h idx = some u → hostOf u = h)
    (hNoop : ∀ r, isActive r = false → ∀ h idx, refRule r h idx = some (col h, idx))
    (hAct : ∀ r, isActive r = true → ∀ h idx c' idx' h',
      refRule r h idx = some (c', idx') → ballOf h c' = some h' →
      walkReachOf adj r_step h h')
    (N : ℕ) (hCard : ((Finset.range N).filter fun r => isActive r = true).card ≤ K_act)
    (h : Fin numHost) (idx : Fin C_D) (u : Fin numVerts) :
    let refSeq : ℕ → Fin numHost → Fin C_D → Option (Fin numVerts) :=
      Nat.rec ref0 (fun r prev h idx =>
        match refRule r h idx with
        | none => none
        | some (c', idx') => match ballOf h c' with
          | none => none
          | some h' => prev h' idx')
    refSeq N h idx = some u → walkReachOf adj (K_act * r_step) h (hostOf u) := by
  let refSeq : ℕ → Fin numHost → Fin C_D → Option (Fin numVerts) :=
    Nat.rec ref0 (fun r prev h idx =>
      match refRule r h idx with
      | none => none
      | some (c', idx') => match ballOf h c' with
        | none => none
        | some h' => prev h' idx')
  have hMain : ∀ M : ℕ, ∀ h₀ idx₀ u₀,
      refSeq M h₀ idx₀ = some u₀ →
      walkReachOf adj (((Finset.range M).filter fun r => isActive r = true).card * r_step)
        h₀ (hostOf u₀) := by
    intro M
    induction M with
    | zero =>
      intro h₀ idx₀ u₀ hsome
      have heq := hRef0 h₀ idx₀ u₀ hsome
      rw [heq]; exact walkReachOf_refl adj _ h₀
    | succ M ih =>
      intro h₀ idx₀ u₀ hsome
      have hrange : (Finset.range (M + 1)).filter (fun r => isActive r = true) =
          if isActive M = true then
            insert M ((Finset.range M).filter (fun r => isActive r = true))
          else (Finset.range M).filter (fun r => isActive r = true) := by
        rw [Finset.range_add_one, Finset.filter_insert]
      cases hact : isActive M with
      | false =>
        have hstep : refSeq (M + 1) h₀ idx₀ = refSeq M h₀ idx₀ := by
          change (match refRule M h₀ idx₀ with
            | none => none
            | some (c', idx') => match ballOf h₀ c' with
              | none => none
              | some h' => refSeq M h' idx') = refSeq M h₀ idx₀
          rw [hNoop M hact h₀ idx₀]; dsimp only; rw [hBallSelf h₀]
        rw [hstep] at hsome
        rw [hrange, if_neg (by rw [hact]; simp)]
        exact ih h₀ idx₀ u₀ hsome
      | true =>
        have hnotmem : M ∉ (Finset.range M).filter (fun r => isActive r = true) := by
          simp [Finset.mem_filter, Finset.mem_range]
        have hcard_eq : ((Finset.range (M + 1)).filter (fun r => isActive r = true)).card =
            ((Finset.range M).filter (fun r => isActive r = true)).card + 1 := by
          rw [hrange, if_pos hact, Finset.card_insert_of_notMem hnotmem]
        change (match refRule M h₀ idx₀ with
          | none => none
          | some (c', idx') => match ballOf h₀ c' with
            | none => none
            | some h' => refSeq M h' idx') = some u₀ at hsome
        cases hrr : refRule M h₀ idx₀ with
        | none => rw [hrr] at hsome; cases hsome
        | some p =>
          rw [hrr] at hsome; dsimp only at hsome
          cases hbo : ballOf h₀ p.1 with
          | none => rw [hbo] at hsome; cases hsome
          | some h' =>
            rw [hbo] at hsome
            have hr1 := hAct M hact h₀ idx₀ p.1 p.2 h' hrr hbo
            have hr2 := ih h' p.2 u₀ hsome
            rw [hcard_eq, Nat.add_mul, Nat.one_mul, Nat.add_comm]
            exact walkReachOf_trans adj hr1 hr2
  intro _refSeq hsome
  exact walkReachOf_mono adj (Nat.mul_le_mul_right r_step hCard) (hMain N h idx u hsome)

/-! ## Section 3: Part (13b) — Coupled 2-cell 3-layer seam crossing & `K(t)` arithmetic -/

private lemma twoPt_congr_13 (twoPt : ∀ e g h, StrictPart h → StrictPart g → StrictPart e → ℤ)
    {e₁ e₂ g₁ g₂ h₁ h₂ : ℕ}
    {a₁ : StrictPart h₁} {a₂ : StrictPart h₂}
    {x₁ : StrictPart g₁} {x₂ : StrictPart g₂}
    {b₁ : StrictPart e₁} {b₂ : StrictPart e₂}
    (ha : a₁.1 = a₂.1) (hx : x₁.1 = x₂.1) (hb : b₁.1 = b₂.1) :
    twoPt e₁ g₁ h₁ a₁ x₁ b₁ = twoPt e₂ g₂ h₂ a₂ x₂ b₂ := by
  have he : e₁ = e₂ := b₁.2.symm.trans ((congrArg (fun S => ∑ i ∈ S, (2 * i + 1)) hb).trans b₂.2)
  have hg : g₁ = g₂ := x₁.2.symm.trans ((congrArg (fun S => ∑ i ∈ S, (2 * i + 1)) hx).trans x₂.2)
  have hh : h₁ = h₂ := a₁.2.symm.trans ((congrArg (fun S => ∑ i ∈ S, (2 * i + 1)) ha).trans a₂.2)
  subst he; subst hg; subst hh
  rw [Subtype.ext ha, Subtype.ext hx, Subtype.ext hb]

private lemma frobPow_inj_13 (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K]
    [Algebra (ZMod p) K] (e : ℕ) :
    Function.Injective (fun x : K => x ^ (p ^ e)) := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have h1 : ∀ k : ℕ, Function.Injective (fun x : K => x ^ (p ^ k)) := by
    intro k
    induction k with
    | zero => intro a b h; simpa using h
    | succ k ih =>
      have heq : (fun x : K => x ^ (p ^ (k + 1))) = (frobenius K p) ∘ (fun x : K => x ^ (p ^ k)) := by
        funext x; simp [frobenius_def, pow_succ, pow_mul]
      rw [heq]
      exact (frobenius K p).injective.comp ih
  exact h1 e

private lemma part13b_O_ident
    {K : Type} [Field K] {S R E'_od : ℕ}
    (t : Fin S → K) (active₁' : Finset (Fin S)) (v e₁ : Fin S)
    (E_od₁ : Fin S → ℕ)
    (oValid : Fin S → Fin ((∑ u ∈ active₁', if u = v then 0 else E_od₁ u) + 3 * E_od₁ v + 1) → Bool)
    (oCoeff : Fin S → Fin ((∑ u ∈ active₁', if u = v then 0 else E_od₁ u) + 3 * E_od₁ v + 1) → K)
    (hoEq :
      ∀ (I_O : ∀ u : Fin S, StrictPartPow R (if u = v then 0 else E_od₁ u))
        (w_O : StrictPartPow R (E_od₁ v)),
        (∑ F_O : StrictPartPow R E'_od,
          (∏ sp : Fin R,
            (Classical.choose cauchy_cluster_fusion (∑ i ∈ F_O.1 sp, (2 * i + 1))
              (∑ i ∈ w_O.1 sp, (2 * i + 1)) 0
              ⟨∅, by simp⟩ ⟨w_O.1 sp, rfl⟩ ⟨F_O.1 sp, rfl⟩ : K)) *
          (∏ sp : Fin R,
            pfaffianList (cauchyPairEntry t)
              (cauchyVerts
                (m := fun w => if w = e₁ then ∑ i ∈ F_O.1 sp, (2 * i + 1)
                  else ∑ i ∈ (I_O w).1 sp, (2 * i + 1))
                (fun w => if hw : w = e₁ then ⟨F_O.1 sp, by simp [hw]⟩
                  else ⟨(I_O w).1 sp, by simp [hw]⟩)))) =
        ∑ u ∈ active₁'.erase e₁,
          let symDiff : Finset (Fin S) :=
            Finset.univ.filter fun w : Fin S => (u < w ∧ w ≤ e₁) ∨ (e₁ < w ∧ w ≤ u)
          let signO : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ symDiff,
            ((∑ i ∈ w_O.1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_O w).1 sp, (2 * i + 1)) % 2))
          signO *
          ∑ e' : Fin ((∑ u ∈ active₁', if u = v then 0 else E_od₁ u) + 3 * E_od₁ v + 1),
            if oValid u e' = true then
              oCoeff u e' *
              (∑ F_out : StrictPartPow R e'.1,
                (∏ sp : Fin R,
                  (Classical.choose cauchy_cluster_fusion (∑ i ∈ F_out.1 sp, (2 * i + 1))
                    (∑ i ∈ w_O.1 sp, (2 * i + 1))
                    (∑ i ∈ (I_O u).1 sp, (2 * i + 1))
                    ⟨(I_O u).1 sp, rfl⟩ ⟨w_O.1 sp, rfl⟩ ⟨F_out.1 sp, rfl⟩ : K)) *
                (∏ sp : Fin R,
                  pfaffianList (cauchyPairEntry t)
                    (cauchyVerts
                      (m := fun w => if w = u then ∑ i ∈ F_out.1 sp, (2 * i + 1)
                        else ∑ i ∈ (I_O w).1 sp, (2 * i + 1))
                      (fun w => if hw : w = u then ⟨F_out.1 sp, by simp [hw]⟩
                        else ⟨(I_O w).1 sp, by simp [hw]⟩))))
            else 0)
    (I_od₁ : ∀ u : Fin S, StrictPartPow R (E_od₁ u)) :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let E_od₁_tot := ∑ u ∈ active₁', if u = v then 0 else E_od₁ u
    (∑ F_od : StrictPartPow R E'_od,
      (∏ sp : Fin R,
        (twoPt (∑ i ∈ F_od.1 sp, (2 * i + 1))
          (∑ i ∈ (I_od₁ v).1 sp, (2 * i + 1)) 0
          ⟨∅, by simp⟩ ⟨(I_od₁ v).1 sp, rfl⟩ ⟨F_od.1 sp, rfl⟩ : K)) *
      (∏ sp : Fin R,
        pfaffianList (cauchyPairEntry t)
          (cauchyVerts
            (m := fun w => if w = e₁ then ∑ i ∈ F_od.1 sp, (2 * i + 1)
              else if w = v then 0 else ∑ i ∈ (I_od₁ w).1 sp, (2 * i + 1))
            (fun w => if hw : w = e₁ then ⟨F_od.1 sp, by simp [hw]⟩
              else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
              else ⟨(I_od₁ w).1 sp, by simp [hw, hv']⟩)))) =
    (∑ u_O ∈ active₁'.erase e₁,
      let symDiffO : Finset (Fin S) :=
        Finset.univ.filter fun w : Fin S => (u_O < w ∧ w ≤ e₁) ∨ (e₁ < w ∧ w ≤ u_O)
      let signO : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ symDiffO,
        ((∑ i ∈ (I_od₁ v).1 sp, (2 * i + 1)) % 2) *
        ((if w = v then 0 else ∑ i ∈ (I_od₁ w).1 sp, (2 * i + 1)) % 2))
      signO *
      ∑ e'_O : Fin (E_od₁_tot + 3 * E_od₁ v + 1),
        if oValid u_O e'_O = true then
          oCoeff u_O e'_O *
          (∑ F_outO : StrictPartPow R e'_O.1,
            (∏ sp : Fin R,
              (twoPt (∑ i ∈ F_outO.1 sp, (2 * i + 1))
                (∑ i ∈ (I_od₁ v).1 sp, (2 * i + 1))
                (if u_O = v then 0 else ∑ i ∈ (I_od₁ u_O).1 sp, (2 * i + 1))
                (if hu : u_O = v then ⟨∅, by simp [hu]⟩ else ⟨(I_od₁ u_O).1 sp, by simp [hu]⟩)
                ⟨(I_od₁ v).1 sp, rfl⟩ ⟨F_outO.1 sp, rfl⟩ : K)) *
            (∏ sp : Fin R,
              pfaffianList (cauchyPairEntry t)
                (cauchyVerts
                  (m := fun w => if w = u_O then ∑ i ∈ F_outO.1 sp, (2 * i + 1)
                    else if w = v then 0 else ∑ i ∈ (I_od₁ w).1 sp, (2 * i + 1))
                  (fun w => if hw : w = u_O then ⟨F_outO.1 sp, by simp [hw]⟩
                    else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                    else ⟨(I_od₁ w).1 sp, by simp [hw, hv']⟩))))
        else 0) := by
  intro twoPt E_od₁_tot
  let I_od₁_base : ∀ u : Fin S, StrictPartPow R (if u = v then 0 else E_od₁ u) := fun u =>
    if hu : u = v then ⟨fun _ => ∅, by simp [hu]⟩
    else ⟨(I_od₁ u).1, by simp [hu, (I_od₁ u).2]⟩
  have h1 := hoEq I_od₁_base (I_od₁ v)
  have hLHS :
      (∑ F_od : StrictPartPow R E'_od,
        (∏ sp : Fin R,
          (twoPt (∑ i ∈ F_od.1 sp, (2 * i + 1))
            (∑ i ∈ (I_od₁ v).1 sp, (2 * i + 1)) 0
            ⟨∅, by simp⟩ ⟨(I_od₁ v).1 sp, rfl⟩ ⟨F_od.1 sp, rfl⟩ : K)) *
        (∏ sp : Fin R,
          pfaffianList (cauchyPairEntry t)
            (cauchyVerts
              (m := fun w => if w = e₁ then ∑ i ∈ F_od.1 sp, (2 * i + 1)
                else if w = v then 0 else ∑ i ∈ (I_od₁ w).1 sp, (2 * i + 1))
              (fun w => if hw : w = e₁ then ⟨F_od.1 sp, by simp [hw]⟩
                else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                else ⟨(I_od₁ w).1 sp, by simp [hw, hv']⟩)))) =
      (∑ F_od : StrictPartPow R E'_od,
        (∏ sp : Fin R,
          (twoPt (∑ i ∈ F_od.1 sp, (2 * i + 1))
            (∑ i ∈ (I_od₁ v).1 sp, (2 * i + 1)) 0
            ⟨∅, by simp⟩ ⟨(I_od₁ v).1 sp, rfl⟩ ⟨F_od.1 sp, rfl⟩ : K)) *
        (∏ sp : Fin R,
          pfaffianList (cauchyPairEntry t)
            (cauchyVerts
              (m := fun w => if w = e₁ then ∑ i ∈ F_od.1 sp, (2 * i + 1)
                else ∑ i ∈ (I_od₁_base w).1 sp, (2 * i + 1))
              (fun w => if hw : w = e₁ then ⟨F_od.1 sp, by simp [hw]⟩
                else ⟨(I_od₁_base w).1 sp, by simp [hw]⟩)))) := by
    refine Finset.sum_congr rfl fun F_od _ => congrArg _ (Finset.prod_congr rfl fun sp _ => ?_)
    congr 1; unfold cauchyVerts; refine List.flatMap_congr fun w _ => ?_
    dsimp only [I_od₁_base]
    by_cases hw1 : w = e₁
    · simp only [dif_pos hw1]
    · by_cases hwv : w = v
      · simp only [dif_neg hw1, dif_pos hwv]
      · simp only [dif_neg hw1, dif_neg hwv]
  rw [hLHS, h1]
  refine Finset.sum_congr rfl fun u_O _ => ?_
  dsimp only
  refine congrArg₂ (· * ·) ?_ (Finset.sum_congr rfl fun e'_O _ => ?_)
  · refine congrArg ((-1 : K) ^ ·) (Finset.sum_congr rfl fun sp _ => Finset.sum_congr rfl fun w _ => ?_)
    dsimp only [I_od₁_base]
    by_cases hwv : w = v
    · simp only [dif_pos hwv, if_pos hwv, Finset.sum_empty]
    · simp only [dif_neg hwv, if_neg hwv]
  · by_cases hval : oValid u_O e'_O = true
    · rw [if_pos hval, if_pos hval]
      refine congrArg _ (Finset.sum_congr rfl fun F_outO _ => ?_)
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun sp _ => ?_)
        (Finset.prod_congr rfl fun sp _ => ?_)
      · exact congrArg Int.cast (twoPt_congr_13 _ (by
          dsimp only [I_od₁_base]
          by_cases hu : u_O = v
          · simp only [dif_pos hu]
          · simp only [dif_neg hu]) rfl rfl)
      · congr 1; unfold cauchyVerts; refine List.flatMap_congr fun w _ => ?_
        dsimp only [I_od₁_base]
        by_cases hw1 : w = u_O
        · simp only [dif_pos hw1]
        · by_cases hwv : w = v
          · simp only [dif_neg hw1, dif_pos hwv]
          · simp only [dif_neg hw1, dif_neg hwv]
    · rw [if_neg hval, if_neg hval]

private lemma part13b_B_ident
    {K : Type} [Field K] {S R' E'_B : ℕ}
    (ζ : Fin S → K) (active₁' : Finset (Fin S)) (v e₁ : Fin S)
    (E_B₁ : Fin S → ℕ)
    (bValid : Fin S → Fin ((∑ u ∈ active₁', if u = v then 0 else E_B₁ u) + 3 * E_B₁ v + 1) → Bool)
    (bCoeff : Fin S → Fin ((∑ u ∈ active₁', if u = v then 0 else E_B₁ u) + 3 * E_B₁ v + 1) → K)
    (hbEq :
      ∀ (I_B : ∀ u : Fin S, StrictPartPow (2 * R') (if u = v then 0 else E_B₁ u))
        (w_B : StrictPartPow (2 * R') (E_B₁ v)),
        (∀ (u : Fin S) (r : Fin R'),
          (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        (∀ r : Fin R',
          (∑ i ∈ w_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ w_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        (∑ F_B : StrictPartPow (2 * R') E'_B,
          if ∀ r : Fin R',
              (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
            (∏ sp' : Fin (2 * R'),
              (Classical.choose cauchy_cluster_fusion (∑ i ∈ F_B.1 sp', (2 * i + 1))
                (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
                ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
            (∏ sp' : Fin (2 * R'),
              pfaffianList (cauchyPairEntry ζ)
                (cauchyVerts
                  (m := fun w => if w = e₁ then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                    else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                  (fun w => if hw : w = e₁ then ⟨F_B.1 sp', by simp [hw]⟩
                    else ⟨(I_B w).1 sp', by simp [hw]⟩)))
          else 0) =
        ∑ u ∈ active₁'.erase e₁,
          ∑ e' : Fin ((∑ u ∈ active₁', if u = v then 0 else E_B₁ u) + 3 * E_B₁ v + 1),
            if bValid u e' = true then
              bCoeff u e' *
              (∑ F_out : StrictPartPow (2 * R') e'.1,
                if ∀ r : Fin R',
                    (∑ i ∈ F_out.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                    (∑ i ∈ F_out.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                  (∏ sp' : Fin (2 * R'),
                    (Classical.choose cauchy_cluster_fusion (∑ i ∈ F_out.1 sp', (2 * i + 1))
                      (∑ i ∈ w_B.1 sp', (2 * i + 1))
                      (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
                      ⟨(I_B u).1 sp', rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_out.1 sp', rfl⟩ : K)) *
                  (∏ sp' : Fin (2 * R'),
                    pfaffianList (cauchyPairEntry ζ)
                      (cauchyVerts
                        (m := fun w => if w = u then ∑ i ∈ F_out.1 sp', (2 * i + 1)
                          else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                        (fun w => if hw : w = u then ⟨F_out.1 sp', by simp [hw]⟩
                          else ⟨(I_B w).1 sp', by simp [hw]⟩)))
                else 0)
            else 0)
    (I_B₁ : ∀ u : Fin S, StrictPartPow (2 * R') (E_B₁ u))
    (hBpar : ∀ (u : Fin S) (r : Fin R'),
      (∑ i ∈ (I_B₁ u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
      (∑ i ∈ (I_B₁ u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let E_B₁_tot := ∑ u ∈ active₁', if u = v then 0 else E_B₁ u
    (∑ F_B : StrictPartPow (2 * R') E'_B,
      if ∀ r : Fin R',
          (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
        (∏ sp' : Fin (2 * R'),
          (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
            (∑ i ∈ (I_B₁ v).1 sp', (2 * i + 1)) 0
            ⟨∅, by simp⟩ ⟨(I_B₁ v).1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
        (∏ sp' : Fin (2 * R'),
          pfaffianList (cauchyPairEntry ζ)
            (cauchyVerts
              (m := fun w => if w = e₁ then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                else if w = v then 0 else ∑ i ∈ (I_B₁ w).1 sp', (2 * i + 1))
              (fun w => if hw : w = e₁ then ⟨F_B.1 sp', by simp [hw]⟩
                else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                else ⟨(I_B₁ w).1 sp', by simp [hw, hv']⟩)))
      else 0) =
    (∑ u_B ∈ active₁'.erase e₁,
      ∑ e'_B : Fin (E_B₁_tot + 3 * E_B₁ v + 1),
        if bValid u_B e'_B = true then
          bCoeff u_B e'_B *
          (∑ F_outB : StrictPartPow (2 * R') e'_B.1,
            if ∀ r : Fin R',
                (∑ i ∈ F_outB.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ F_outB.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
              (∏ sp' : Fin (2 * R'),
                (twoPt (∑ i ∈ F_outB.1 sp', (2 * i + 1))
                  (∑ i ∈ (I_B₁ v).1 sp', (2 * i + 1))
                  (if u_B = v then 0 else ∑ i ∈ (I_B₁ u_B).1 sp', (2 * i + 1))
                  (if hu : u_B = v then ⟨∅, by simp [hu]⟩ else ⟨(I_B₁ u_B).1 sp', by simp [hu]⟩)
                  ⟨(I_B₁ v).1 sp', rfl⟩ ⟨F_outB.1 sp', rfl⟩ : K)) *
              (∏ sp' : Fin (2 * R'),
                pfaffianList (cauchyPairEntry ζ)
                  (cauchyVerts
                    (m := fun w => if w = u_B then ∑ i ∈ F_outB.1 sp', (2 * i + 1)
                      else if w = v then 0 else ∑ i ∈ (I_B₁ w).1 sp', (2 * i + 1))
                    (fun w => if hw : w = u_B then ⟨F_outB.1 sp', by simp [hw]⟩
                      else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                      else ⟨(I_B₁ w).1 sp', by simp [hw, hv']⟩)))
            else 0)
        else 0) := by
  intro twoPt E_B₁_tot
  let I_B₁_base : ∀ u : Fin S, StrictPartPow (2 * R') (if u = v then 0 else E_B₁ u) := fun u =>
    if hu : u = v then ⟨fun _ => ∅, by simp [hu]⟩
    else ⟨(I_B₁ u).1, by simp [hu, (I_B₁ u).2]⟩
  have hBbase_par : ∀ (u : Fin S) (r : Fin R'),
      (∑ i ∈ (I_B₁_base u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
      (∑ i ∈ (I_B₁_base u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 := by
    intro u r; dsimp only [I_B₁_base]; split_ifs
    · rfl
    · exact hBpar u r
  have h1 := hbEq I_B₁_base (I_B₁ v) hBbase_par (hBpar v)
  have hLHS :
      (∑ F_B : StrictPartPow (2 * R') E'_B,
        if ∀ r : Fin R',
            (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
          (∏ sp' : Fin (2 * R'),
            (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
              (∑ i ∈ (I_B₁ v).1 sp', (2 * i + 1)) 0
              ⟨∅, by simp⟩ ⟨(I_B₁ v).1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
          (∏ sp' : Fin (2 * R'),
            pfaffianList (cauchyPairEntry ζ)
              (cauchyVerts
                (m := fun w => if w = e₁ then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                  else if w = v then 0 else ∑ i ∈ (I_B₁ w).1 sp', (2 * i + 1))
                (fun w => if hw : w = e₁ then ⟨F_B.1 sp', by simp [hw]⟩
                  else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                  else ⟨(I_B₁ w).1 sp', by simp [hw, hv']⟩)))
        else 0) =
      (∑ F_B : StrictPartPow (2 * R') E'_B,
        if ∀ r : Fin R',
            (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
          (∏ sp' : Fin (2 * R'),
            (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
              (∑ i ∈ (I_B₁ v).1 sp', (2 * i + 1)) 0
              ⟨∅, by simp⟩ ⟨(I_B₁ v).1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
          (∏ sp' : Fin (2 * R'),
            pfaffianList (cauchyPairEntry ζ)
              (cauchyVerts
                (m := fun w => if w = e₁ then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                  else ∑ i ∈ (I_B₁_base w).1 sp', (2 * i + 1))
                (fun w => if hw : w = e₁ then ⟨F_B.1 sp', by simp [hw]⟩
                  else ⟨(I_B₁_base w).1 sp', by simp [hw]⟩)))
        else 0) := by
    refine Finset.sum_congr rfl fun F_B _ => ?_
    split_ifs
    · refine congrArg _ (Finset.prod_congr rfl fun sp' _ => ?_)
      congr 1; unfold cauchyVerts; refine List.flatMap_congr fun w _ => ?_
      dsimp only [I_B₁_base]
      by_cases hw1 : w = e₁
      · simp only [dif_pos hw1]
      · by_cases hwv : w = v
        · simp only [dif_neg hw1, dif_pos hwv]
        · simp only [dif_neg hw1, dif_neg hwv]
    · rfl
  rw [hLHS, h1]
  refine Finset.sum_congr rfl fun u_B _ => Finset.sum_congr rfl fun e'_B _ => ?_
  by_cases hval : bValid u_B e'_B = true
  · rw [if_pos hval, if_pos hval]
    refine congrArg _ (Finset.sum_congr rfl fun F_outB _ => ?_)
    by_cases hpar : ∀ r : Fin R',
        (∑ i ∈ F_outB.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
        (∑ i ∈ F_outB.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2
    · rw [if_pos hpar, if_pos hpar]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun sp' _ => ?_)
        (Finset.prod_congr rfl fun sp' _ => ?_)
      · exact congrArg Int.cast (twoPt_congr_13 _ (by
          dsimp only [I_B₁_base]
          by_cases hu : u_B = v
          · simp only [dif_pos hu]
          · simp only [dif_neg hu]) rfl rfl)
      · congr 1; unfold cauchyVerts; refine List.flatMap_congr fun w _ => ?_
        dsimp only [I_B₁_base]
        by_cases hw1 : w = u_B
        · simp only [dif_pos hw1]
        · by_cases hwv : w = v
          · simp only [dif_neg hw1, dif_pos hwv]
          · simp only [dif_neg hw1, dif_neg hwv]
    · rw [if_neg hpar, if_neg hpar]
  · rw [if_neg hval, if_neg hval]

private lemma part13b_Ev_ident
    {K : Type} [Field K] {S R L_A E_seam E'_ev : ℕ}
    (twoPt : ∀ e g h : ℕ, StrictPart h → StrictPart g → StrictPart e → ℤ)
    (seamShiftZ : ∀ g j : ℕ, StrictPart g → StrictPart j → ℤ)
    (t : Fin S → K) (active₂ seams₂ : Finset (Fin S)) (v e₁ o₂ e₂ : Fin S)
    (he₂ : e₂ ∈ active₂)
    (E_ev₁ E_ev₂ : Fin S → ℕ)
    (hOut2 : ∀ u : Fin S, u ∉ active₂ → E_ev₂ u = 0)
    (w_arr : Fin (E_ev₁ v + 1) → Fin S → ℤ → K)
    (hwArr_eq :
      let J_max_arr : Fin S → ℤ := fun u =>
        if u = o₂ then (seams₂.card * (L_A - 1) : ℤ)
        else if u ∈ seams₂ then -(L_A : ℤ) else -1
      ∀ (E_A : Fin S → ℕ)
        (I_A : ∀ u : Fin S, StrictPartPow R (E_A u))
        (w_A : StrictPartPow R (E_ev₁ v)),
        E_A e₂ = E'_ev →
        (∀ u : Fin S, u ∉ active₂ → E_A u = 0) →
        (∑ a : StrictPartPow R E_seam,
          (∏ sp : Fin R,
            (twoPt (∑ i ∈ (I_A e₂).1 sp, (2 * i + 1))
              (∑ i ∈ w_A.1 sp, (2 * i + 1))
              (∑ i ∈ a.1 sp, (2 * i + 1))
              ⟨a.1 sp, rfl⟩ ⟨w_A.1 sp, rfl⟩ ⟨(I_A e₂).1 sp, rfl⟩ : K)) *
          (∏ sp : Fin R,
            pfaffianList (cauchyPairEntry t)
              (cauchyVerts
                (m := fun w => if w = e₂ then ∑ i ∈ a.1 sp, (2 * i + 1)
                  else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                (fun w => if hw : w = e₂ then ⟨a.1 sp, by simp [hw]⟩
                  else ⟨(I_A w).1 sp, by simp [hw]⟩)))) =
        (∏ sp : Fin R,
          (((-1 : ℤ) ^ ((w_A.1 sp).card * ((w_A.1 sp).card + 1) / 2)) : K)) *
        ∑ j : Fin (E_ev₁ v + 1),
          if (E_seam + E'_ev + j.1) % 2 = 0 ∧ j.1 % 2 = E_ev₁ v % 2 then
            ∑ u ∈ active₂,
              let symDiff : Finset (Fin S) :=
                Finset.univ.filter fun w : Fin S => (u < w ∧ w ≤ e₂) ∨ (e₂ < w ∧ w ≤ u)
              let signK : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ symDiff,
                ((∑ i ∈ w_A.1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_A w).1 sp, (2 * i + 1)) % 2))
              let B_cap : ℕ := Int.toNat ((E_A u + j.1 : ℤ) + 2 * J_max_arr u)
              signK *
              ∑ E'_A : Fin (B_cap + 1),
                if (E'_A.1 : ℤ) ≤ (E_A u + j.1 : ℤ) + 2 * J_max_arr u ∧
                   E'_A.1 % 2 = (E_A u + j.1) % 2 then
                  w_arr j u (((E'_A.1 : ℤ) - (E_A u + j.1 : ℤ)) / 2) *
                  (∑ y : StrictPartPow R j.1,
                    if ∀ sp : Fin R,
                        (∑ i ∈ y.1 sp, (2 * i + 1)) % 2 = (∑ i ∈ w_A.1 sp, (2 * i + 1)) % 2 then
                      (∏ sp : Fin R,
                        (seamShiftZ (∑ i ∈ w_A.1 sp, (2 * i + 1))
                          (∑ i ∈ y.1 sp, (2 * i + 1))
                          ⟨w_A.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
                      (∑ F_A : StrictPartPow R E'_A.1,
                        (∏ sp : Fin R,
                          (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1))
                            (∑ i ∈ y.1 sp, (2 * i + 1))
                            (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
                            ⟨(I_A u).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                        (∏ sp : Fin R,
                          pfaffianList (cauchyPairEntry t)
                            (cauchyVerts
                              (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                                else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                              (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                                else ⟨(I_A w).1 sp, by simp [hw]⟩))))
                    else 0)
                else 0
          else 0)
    (I_ev₁ : ∀ u : Fin S, StrictPartPow R (E_ev₁ u))
    (I_ev₂ : ∀ u : Fin S, StrictPartPow R (E_ev₂ u)) :
    let J_max_arr : Fin S → ℤ := fun u =>
      if u = o₂ then (seams₂.card * (L_A - 1) : ℤ)
      else if u ∈ seams₂ then -(L_A : ℤ) else -1
    (∑ a_seam : StrictPartPow R E_seam,
      (∑ F_ev : StrictPartPow R E'_ev,
        (∏ sp : Fin R,
          (twoPt (∑ i ∈ F_ev.1 sp, (2 * i + 1))
            (∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1))
            (∑ i ∈ a_seam.1 sp, (2 * i + 1))
            ⟨a_seam.1 sp, rfl⟩ ⟨(I_ev₁ v).1 sp, rfl⟩ ⟨F_ev.1 sp, rfl⟩ : K)) *
        (∏ sp : Fin R,
          pfaffianList (cauchyPairEntry t)
            (cauchyVerts
              (m := fun w => if w = e₁ then ∑ i ∈ F_ev.1 sp, (2 * i + 1)
                else if w = v then 0 else ∑ i ∈ (I_ev₁ w).1 sp, (2 * i + 1))
              (fun w => if hw : w = e₁ then ⟨F_ev.1 sp, by simp [hw]⟩
                else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                else ⟨(I_ev₁ w).1 sp, by simp [hw, hv']⟩)))) *
      (∏ sp : Fin R,
        pfaffianList (cauchyPairEntry t)
          (cauchyVerts
            (m := fun w => if w = e₂ then ∑ i ∈ a_seam.1 sp, (2 * i + 1)
              else ∑ i ∈ (I_ev₂ w).1 sp, (2 * i + 1))
            (fun w => if hw : w = e₂ then ⟨a_seam.1 sp, by simp [hw]⟩
              else ⟨(I_ev₂ w).1 sp, by simp [hw]⟩)))) =
    (∏ sp : Fin R,
      (((-1 : ℤ) ^ (((I_ev₁ v).1 sp).card * (((I_ev₁ v).1 sp).card + 1) / 2)) : K)) *
    (∑ a'_seam : StrictPartPow R E'_ev,
      (∏ sp : Fin R,
        pfaffianList (cauchyPairEntry t)
          (cauchyVerts
            (m := fun w => if w = e₁ then ∑ i ∈ a'_seam.1 sp, (2 * i + 1)
              else if w = v then 0 else ∑ i ∈ (I_ev₁ w).1 sp, (2 * i + 1))
            (fun w => if hw : w = e₁ then ⟨a'_seam.1 sp, by simp [hw]⟩
              else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
              else ⟨(I_ev₁ w).1 sp, by simp [hw, hv']⟩))) *
      (∑ j : Fin (E_ev₁ v + 1),
        if (E_seam + E'_ev + j.1) % 2 = 0 ∧ j.1 % 2 = E_ev₁ v % 2 then
          ∑ u₂ ∈ active₂,
            let symDiffK : Finset (Fin S) :=
              Finset.univ.filter fun w : Fin S => (u₂ < w ∧ w ≤ e₂) ∨ (e₂ < w ∧ w ≤ u₂)
            let signK : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ symDiffK,
              ((∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1)) % 2) *
              ((if w = e₂ then ∑ i ∈ a'_seam.1 sp, (2 * i + 1)
                else ∑ i ∈ (I_ev₂ w).1 sp, (2 * i + 1)) % 2))
            let E_A2_u : ℕ := if u₂ = e₂ then E'_ev else E_ev₂ u₂
            let B_cap : ℕ := Int.toNat ((E_A2_u + j.1 : ℤ) + 2 * J_max_arr u₂)
            signK *
            ∑ E'_A : Fin (B_cap + 1),
              if (E'_A.1 : ℤ) ≤ (E_A2_u + j.1 : ℤ) + 2 * J_max_arr u₂ ∧
                 E'_A.1 % 2 = (E_A2_u + j.1) % 2 then
                w_arr j u₂ (((E'_A.1 : ℤ) - (E_A2_u + j.1 : ℤ)) / 2) *
                (∑ y : StrictPartPow R j.1,
                  if ∀ sp : Fin R,
                      (∑ i ∈ y.1 sp, (2 * i + 1)) % 2 =
                      (∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1)) % 2 then
                    (∏ sp : Fin R,
                      (seamShiftZ (∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1))
                        (∑ i ∈ y.1 sp, (2 * i + 1))
                        ⟨(I_ev₁ v).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
                    (∑ F_A : StrictPartPow R E'_A.1,
                      (∏ sp : Fin R,
                        (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1))
                          (∑ i ∈ y.1 sp, (2 * i + 1))
                          (if u₂ = e₂ then ∑ i ∈ a'_seam.1 sp, (2 * i + 1)
                           else ∑ i ∈ (I_ev₂ u₂).1 sp, (2 * i + 1))
                          (if hu : u₂ = e₂ then ⟨a'_seam.1 sp, by simp [hu]⟩
                           else ⟨(I_ev₂ u₂).1 sp, by simp [hu]⟩)
                          ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                      (∏ sp : Fin R,
                        pfaffianList (cauchyPairEntry t)
                          (cauchyVerts
                            (m := fun w => if w = u₂ then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                              else if w = e₂ then ∑ i ∈ a'_seam.1 sp, (2 * i + 1)
                              else ∑ i ∈ (I_ev₂ w).1 sp, (2 * i + 1))
                            (fun w => if hw : w = u₂ then ⟨F_A.1 sp, by simp [hw]⟩
                              else if he : w = e₂ then ⟨a'_seam.1 sp, by rw [if_neg hw, if_pos he]⟩
                              else ⟨(I_ev₂ w).1 sp, by simp [hw, he]⟩))))
                  else 0)
              else 0
        else 0)) := by
  intro J_max_arr
  let sgnV : K :=
    ∏ sp : Fin R, (((-1 : ℤ) ^ (((I_ev₁ v).1 sp).card * (((I_ev₁ v).1 sp).card + 1) / 2)) : K)
  have hswap :
      (∑ a_seam : StrictPartPow R E_seam,
        (∑ F_ev : StrictPartPow R E'_ev,
          (∏ sp : Fin R,
            (twoPt (∑ i ∈ F_ev.1 sp, (2 * i + 1))
              (∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1))
              (∑ i ∈ a_seam.1 sp, (2 * i + 1))
              ⟨a_seam.1 sp, rfl⟩ ⟨(I_ev₁ v).1 sp, rfl⟩ ⟨F_ev.1 sp, rfl⟩ : K)) *
          (∏ sp : Fin R,
            pfaffianList (cauchyPairEntry t)
              (cauchyVerts
                (m := fun w => if w = e₁ then ∑ i ∈ F_ev.1 sp, (2 * i + 1)
                  else if w = v then 0 else ∑ i ∈ (I_ev₁ w).1 sp, (2 * i + 1))
                (fun w => if hw : w = e₁ then ⟨F_ev.1 sp, by simp [hw]⟩
                  else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                  else ⟨(I_ev₁ w).1 sp, by simp [hw, hv']⟩)))) *
        (∏ sp : Fin R,
          pfaffianList (cauchyPairEntry t)
            (cauchyVerts
              (m := fun w => if w = e₂ then ∑ i ∈ a_seam.1 sp, (2 * i + 1)
                else ∑ i ∈ (I_ev₂ w).1 sp, (2 * i + 1))
              (fun w => if hw : w = e₂ then ⟨a_seam.1 sp, by simp [hw]⟩
                else ⟨(I_ev₂ w).1 sp, by simp [hw]⟩)))) =
      ∑ a'_seam : StrictPartPow R E'_ev,
        (∏ sp : Fin R,
          pfaffianList (cauchyPairEntry t)
            (cauchyVerts
              (m := fun w => if w = e₁ then ∑ i ∈ a'_seam.1 sp, (2 * i + 1)
                else if w = v then 0 else ∑ i ∈ (I_ev₁ w).1 sp, (2 * i + 1))
              (fun w => if hw : w = e₁ then ⟨a'_seam.1 sp, by simp [hw]⟩
                else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                else ⟨(I_ev₁ w).1 sp, by simp [hw, hv']⟩))) *
        (∑ a_seam : StrictPartPow R E_seam,
          (∏ sp : Fin R,
            (twoPt (∑ i ∈ a'_seam.1 sp, (2 * i + 1))
              (∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1))
              (∑ i ∈ a_seam.1 sp, (2 * i + 1))
              ⟨a_seam.1 sp, rfl⟩ ⟨(I_ev₁ v).1 sp, rfl⟩ ⟨a'_seam.1 sp, rfl⟩ : K)) *
          (∏ sp : Fin R,
            pfaffianList (cauchyPairEntry t)
              (cauchyVerts
                (m := fun w => if w = e₂ then ∑ i ∈ a_seam.1 sp, (2 * i + 1)
                  else ∑ i ∈ (I_ev₂ w).1 sp, (2 * i + 1))
                (fun w => if hw : w = e₂ then ⟨a_seam.1 sp, by simp [hw]⟩
                  else ⟨(I_ev₂ w).1 sp, by simp [hw]⟩)))) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a'_seam _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a_seam _ => by ring
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a'_seam _ => ?_
  let E_A2 : Fin S → ℕ := fun w => if w = e₂ then E'_ev else E_ev₂ w
  let I_A2 : ∀ w : Fin S, StrictPartPow R (E_A2 w) := fun w =>
    if hw : w = e₂ then ⟨a'_seam.1, by simp [E_A2, hw, a'_seam.2]⟩
    else ⟨(I_ev₂ w).1, by simp [E_A2, hw, (I_ev₂ w).2]⟩
  have hE2_out : ∀ u : Fin S, u ∉ active₂ → E_A2 u = 0 := by
    intro u hu
    have hne : u ≠ e₂ := fun h => hu (h ▸ he₂)
    simp [E_A2, hne, hOut2 u hu]
  have h11b := hwArr_eq E_A2 I_A2 (I_ev₁ v) (by simp [E_A2]) hE2_out
  have hInner_lhs :
      (∑ a_seam : StrictPartPow R E_seam,
        (∏ sp : Fin R,
          (twoPt (∑ i ∈ a'_seam.1 sp, (2 * i + 1))
            (∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1))
            (∑ i ∈ a_seam.1 sp, (2 * i + 1))
            ⟨a_seam.1 sp, rfl⟩ ⟨(I_ev₁ v).1 sp, rfl⟩ ⟨a'_seam.1 sp, rfl⟩ : K)) *
        (∏ sp : Fin R,
          pfaffianList (cauchyPairEntry t)
            (cauchyVerts
              (m := fun w => if w = e₂ then ∑ i ∈ a_seam.1 sp, (2 * i + 1)
                else ∑ i ∈ (I_ev₂ w).1 sp, (2 * i + 1))
              (fun w => if hw : w = e₂ then ⟨a_seam.1 sp, by simp [hw]⟩
                else ⟨(I_ev₂ w).1 sp, by simp [hw]⟩)))) =
      (∑ a_seam : StrictPartPow R E_seam,
        (∏ sp : Fin R,
          (twoPt (∑ i ∈ (I_A2 e₂).1 sp, (2 * i + 1))
            (∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1))
            (∑ i ∈ a_seam.1 sp, (2 * i + 1))
            ⟨a_seam.1 sp, rfl⟩ ⟨(I_ev₁ v).1 sp, rfl⟩ ⟨(I_A2 e₂).1 sp, rfl⟩ : K)) *
        (∏ sp : Fin R,
          pfaffianList (cauchyPairEntry t)
            (cauchyVerts
              (m := fun w => if w = e₂ then ∑ i ∈ a_seam.1 sp, (2 * i + 1)
                else ∑ i ∈ (I_A2 w).1 sp, (2 * i + 1))
              (fun w => if hw : w = e₂ then ⟨a_seam.1 sp, by simp [hw]⟩
                else ⟨(I_A2 w).1 sp, by simp [hw]⟩)))) := by
    refine Finset.sum_congr rfl fun a_seam _ => ?_
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun sp _ => ?_)
      (Finset.prod_congr rfl fun sp _ => ?_)
    · exact congrArg Int.cast (twoPt_congr_13 _ rfl rfl (by simp only [I_A2, dif_pos rfl]))
    · congr 1; unfold cauchyVerts; refine List.flatMap_congr fun w _ => ?_
      dsimp only [I_A2]
      by_cases hwe : w = e₂
      · simp only [dif_pos hwe]
      · simp only [dif_neg hwe]
  rw [hInner_lhs, h11b]
  rw [← mul_assoc, mul_comm _ sgnV, mul_assoc]
  refine congrArg (sgnV * ·) (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
  by_cases hjc : (E_seam + E'_ev + j.1) % 2 = 0 ∧ j.1 % 2 = E_ev₁ v % 2
  · rw [if_pos hjc, if_pos hjc]
    refine Finset.sum_congr rfl fun u₂ _ => ?_
    dsimp only
    refine congrArg₂ (· * ·) ?_ (Finset.sum_congr rfl fun E'_A _ => ?_)
    · refine congrArg ((-1 : K) ^ ·) (Finset.sum_congr rfl fun sp _ => Finset.sum_congr rfl fun w _ => ?_)
      dsimp only [I_A2]
      by_cases hwe : w = e₂
      · simp only [dif_pos hwe, if_pos hwe]
      · simp only [dif_neg hwe, if_neg hwe]
    · by_cases hEc : (E'_A.1 : ℤ) ≤ (E_A2 u₂ + j.1 : ℤ) + 2 * J_max_arr u₂ ∧
          E'_A.1 % 2 = (E_A2 u₂ + j.1) % 2
      · rw [if_pos hEc, if_pos hEc]
        refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
        by_cases hyc : ∀ sp : Fin R,
            (∑ i ∈ y.1 sp, (2 * i + 1)) % 2 = (∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1)) % 2
        · rw [if_pos hyc, if_pos hyc]
          refine congrArg _ (Finset.sum_congr rfl fun F_A _ => ?_)
          refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun sp _ => ?_)
            (Finset.prod_congr rfl fun sp _ => ?_)
          · exact congrArg Int.cast (twoPt_congr_13 _ (by
              dsimp only [I_A2]
              by_cases hu : u₂ = e₂
              · simp only [dif_pos hu]
              · simp only [dif_neg hu]) rfl rfl)
          · congr 1; unfold cauchyVerts; refine List.flatMap_congr fun w _ => ?_
            dsimp only [I_A2]
            by_cases hwu : w = u₂
            · simp only [dif_pos hwu]
            · by_cases hwe : w = e₂
              · simp only [dif_neg hwu, dif_pos hwe]
              · simp only [dif_neg hwu, dif_neg hwe]
        · rw [if_neg hyc, if_neg hyc]
      · rw [if_neg hEc, if_neg hEc]
  · rw [if_neg hjc, if_neg hjc]

private lemma part13b_coupled_seam
    (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
    (e_P e_b S : ℕ) (ζ : Fin S → K) (hζ : Function.Injective ζ)
    (active₁ seams₁ active₂ seams₂ : Finset (Fin S))
    (v o₁ e₁ o₂ e₂ : Fin S)
    (_hv₁ : v ∈ active₁) (ho₁ : o₁ ∈ active₁) (he₁ : e₁ ∈ active₁)
    (hv₁_o₁ : v ≠ o₁) (hv₁_e₁ : v ≠ e₁) (he₁_o₁ : e₁ ≠ o₁)
    (_hs₁ : seams₁ ⊆ active₁) (_he₁_s₁ : e₁ ∈ seams₁) (_ho₁_s₁ : o₁ ∉ seams₁) (_hv₁_s₁ : v ∉ seams₁)
    (he₂ : e₂ ∈ active₂) (ho₂ : o₂ ∈ active₂) (ho₂_e₂ : o₂ ≠ e₂)
    (hs₂ : seams₂ ⊆ active₂) (he₂_s₂ : e₂ ∈ seams₂) (ho₂_s₂ : o₂ ∉ seams₂)
    (R R' L_cut L_A : ℕ) (_hLcut : 1 ≤ L_cut) (hLA : 1 ≤ L_A)
    (E_ev₁ E_od₁ E_B₁ : Fin S → ℕ) (E_ev₂ : Fin S → ℕ)
    (E_seam E'_ev : ℕ)
    (_hEev1 : E_ev₁ e₁ = E_seam) (hEod1 : E_od₁ e₁ = 0) (hEB1 : E_B₁ e₁ = 0)
    (_hEev2 : E_ev₂ e₂ = E_seam)
    (hE'_le : E'_ev + E_ev₁ v ≤ E_seam)
    (hOut1 : ∀ u : Fin S, u ∉ active₁ → E_ev₁ u = 0 ∧ E_od₁ u = 0 ∧ E_B₁ u = 0)
    (hOut2 : ∀ u : Fin S, u ∉ active₂ → E_ev₂ u = 0)
    (E'_od E'_B : ℕ) :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let seamShiftZ := Classical.choose local_conc_step1.1
    let P : ℕ := p ^ e_P
    let b : ℕ := p ^ e_b
    let active₁' : Finset (Fin S) := active₁.erase v
    let E_od₁_tot := ∑ u ∈ active₁', if u = v then 0 else E_od₁ u
    let E_B₁_tot := ∑ u ∈ active₁', if u = v then 0 else E_B₁ u
    let J_max_arr : Fin S → ℤ := fun u =>
      if u = o₂ then (seams₂.card * (L_A - 1) : ℤ)
      else if u ∈ seams₂ then -(L_A : ℤ) else -1
    ∃ (oValid : Fin S → Fin (E_od₁_tot + 3 * E_od₁ v + 1) → Bool)
      (oCoeff : Fin S → Fin (E_od₁_tot + 3 * E_od₁ v + 1) → K)
      (bValid : Fin S → Fin (E_B₁_tot + 3 * E_B₁ v + 1) → Bool)
      (bCoeff : Fin S → Fin (E_B₁_tot + 3 * E_B₁ v + 1) → K)
      (w_arr : Fin (E_ev₁ v + 1) → Fin S → ℤ → K),
      (∀ u e', oValid u e' = true →
        let E_od₁_base : Fin S → ℕ := fun w => if w = v then 0 else E_od₁ w
        let E''_O : Fin S → ℕ := fun w => if w = u then e'.1 else E_od₁_base w
        u ∈ active₁'.erase e₁ ∧ E''_O e₁ = 0 ∧ (∀ w, w ∉ active₁' → E''_O w = 0) ∧
        e'.1 % 2 = (E_od₁_base u + E_od₁ v) % 2 ∧
        (∀ c_w : ℕ, 3 ≤ c_w →
          E''_O o₁ + c_w * (∑ w ∈ active₁'.erase o₁, E''_O w) ≤
            E_od₁_base o₁ + c_w * (∑ w ∈ active₁'.erase o₁, E_od₁_base w) + c_w * E_od₁ v)) ∧
      (∀ u e', bValid u e' = true →
        let E_B₁_base : Fin S → ℕ := fun w => if w = v then 0 else E_B₁ w
        let E''_B : Fin S → ℕ := fun w => if w = u then e'.1 else E_B₁_base w
        u ∈ active₁'.erase e₁ ∧ E''_B e₁ = 0 ∧ (∀ w, w ∉ active₁' → E''_B w = 0) ∧
        (∀ c_w : ℕ, 3 ≤ c_w →
          E''_B o₁ + c_w * (∑ w ∈ active₁'.erase o₁, E''_B w) ≤
            E_B₁_base o₁ + c_w * (∑ w ∈ active₁'.erase o₁, E_B₁_base w) + c_w * E_B₁ v)) ∧
      ∀ (I_ev₁ : ∀ u : Fin S, StrictPartPow R (E_ev₁ u))
        (I_od₁ : ∀ u : Fin S, StrictPartPow R (E_od₁ u))
        (I_B₁ : ∀ u : Fin S, StrictPartPow (2 * R') (E_B₁ u))
        (I_ev₂ : ∀ u : Fin S, StrictPartPow R (E_ev₂ u)),
        (∀ (u : Fin S) (r : Fin R'),
          (∑ i ∈ (I_B₁ u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ (I_B₁ u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        (∑ a_seam : StrictPartPow R E_seam,
          (∑ F_ev : StrictPartPow R E'_ev,
            (∏ sp : Fin R,
              (twoPt (∑ i ∈ F_ev.1 sp, (2 * i + 1))
                (∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1))
                (∑ i ∈ a_seam.1 sp, (2 * i + 1))
                ⟨a_seam.1 sp, rfl⟩ ⟨(I_ev₁ v).1 sp, rfl⟩ ⟨F_ev.1 sp, rfl⟩ : K)) *
            (∏ sp : Fin R,
              pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
                (cauchyVerts
                  (m := fun w => if w = e₁ then ∑ i ∈ F_ev.1 sp, (2 * i + 1)
                    else if w = v then 0 else ∑ i ∈ (I_ev₁ w).1 sp, (2 * i + 1))
                  (fun w => if hw : w = e₁ then ⟨F_ev.1 sp, by simp [hw]⟩
                    else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                    else ⟨(I_ev₁ w).1 sp, by simp [hw, hv']⟩)))) *
          (∑ F_od : StrictPartPow R E'_od,
            (∏ sp : Fin R,
              (twoPt (∑ i ∈ F_od.1 sp, (2 * i + 1))
                (∑ i ∈ (I_od₁ v).1 sp, (2 * i + 1)) 0
                ⟨∅, by simp⟩ ⟨(I_od₁ v).1 sp, rfl⟩ ⟨F_od.1 sp, rfl⟩ : K)) *
            (∏ sp : Fin R,
              pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ b))
                (cauchyVerts
                  (m := fun w => if w = e₁ then ∑ i ∈ F_od.1 sp, (2 * i + 1)
                    else if w = v then 0 else ∑ i ∈ (I_od₁ w).1 sp, (2 * i + 1))
                  (fun w => if hw : w = e₁ then ⟨F_od.1 sp, by simp [hw]⟩
                    else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                    else ⟨(I_od₁ w).1 sp, by simp [hw, hv']⟩)))) *
          (∑ F_B : StrictPartPow (2 * R') E'_B,
            if ∀ r : Fin R',
                (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
              (∏ sp' : Fin (2 * R'),
                (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                  (∑ i ∈ (I_B₁ v).1 sp', (2 * i + 1)) 0
                  ⟨∅, by simp⟩ ⟨(I_B₁ v).1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
              (∏ sp' : Fin (2 * R'),
                pfaffianList (cauchyPairEntry ζ)
                  (cauchyVerts
                    (m := fun w => if w = e₁ then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                      else if w = v then 0 else ∑ i ∈ (I_B₁ w).1 sp', (2 * i + 1))
                    (fun w => if hw : w = e₁ then ⟨F_B.1 sp', by simp [hw]⟩
                      else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                      else ⟨(I_B₁ w).1 sp', by simp [hw, hv']⟩)))
            else 0) *
          (∏ sp : Fin R,
            pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
              (cauchyVerts
                (m := fun w => if w = e₂ then ∑ i ∈ a_seam.1 sp, (2 * i + 1)
                  else ∑ i ∈ (I_ev₂ w).1 sp, (2 * i + 1))
                (fun w => if hw : w = e₂ then ⟨a_seam.1 sp, by simp [hw]⟩
                  else ⟨(I_ev₂ w).1 sp, by simp [hw]⟩)))) =
        (∏ sp : Fin R,
          (((-1 : ℤ) ^ (((I_ev₁ v).1 sp).card * (((I_ev₁ v).1 sp).card + 1) / 2)) : K)) *
        (∑ u_O ∈ active₁'.erase e₁,
          let symDiffO : Finset (Fin S) :=
            Finset.univ.filter fun w : Fin S => (u_O < w ∧ w ≤ e₁) ∨ (e₁ < w ∧ w ≤ u_O)
          let signO : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ symDiffO,
            ((∑ i ∈ (I_od₁ v).1 sp, (2 * i + 1)) % 2) *
            ((if w = v then 0 else ∑ i ∈ (I_od₁ w).1 sp, (2 * i + 1)) % 2))
          signO *
          ∑ e'_O : Fin (E_od₁_tot + 3 * E_od₁ v + 1),
            if oValid u_O e'_O = true then
              oCoeff u_O e'_O *
              (∑ F_outO : StrictPartPow R e'_O.1,
                (∏ sp : Fin R,
                  (twoPt (∑ i ∈ F_outO.1 sp, (2 * i + 1))
                    (∑ i ∈ (I_od₁ v).1 sp, (2 * i + 1))
                    (if u_O = v then 0 else ∑ i ∈ (I_od₁ u_O).1 sp, (2 * i + 1))
                    (if hu : u_O = v then ⟨∅, by simp [hu]⟩ else ⟨(I_od₁ u_O).1 sp, by simp [hu]⟩)
                    ⟨(I_od₁ v).1 sp, rfl⟩ ⟨F_outO.1 sp, rfl⟩ : K)) *
                (∏ sp : Fin R,
                  pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ b))
                    (cauchyVerts
                      (m := fun w => if w = u_O then ∑ i ∈ F_outO.1 sp, (2 * i + 1)
                        else if w = v then 0 else ∑ i ∈ (I_od₁ w).1 sp, (2 * i + 1))
                      (fun w => if hw : w = u_O then ⟨F_outO.1 sp, by simp [hw]⟩
                        else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                        else ⟨(I_od₁ w).1 sp, by simp [hw, hv']⟩))))
            else 0) *
        (∑ u_B ∈ active₁'.erase e₁,
          ∑ e'_B : Fin (E_B₁_tot + 3 * E_B₁ v + 1),
            if bValid u_B e'_B = true then
              bCoeff u_B e'_B *
              (∑ F_outB : StrictPartPow (2 * R') e'_B.1,
                if ∀ r : Fin R',
                    (∑ i ∈ F_outB.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                    (∑ i ∈ F_outB.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                  (∏ sp' : Fin (2 * R'),
                    (twoPt (∑ i ∈ F_outB.1 sp', (2 * i + 1))
                      (∑ i ∈ (I_B₁ v).1 sp', (2 * i + 1))
                      (if u_B = v then 0 else ∑ i ∈ (I_B₁ u_B).1 sp', (2 * i + 1))
                      (if hu : u_B = v then ⟨∅, by simp [hu]⟩ else ⟨(I_B₁ u_B).1 sp', by simp [hu]⟩)
                      ⟨(I_B₁ v).1 sp', rfl⟩ ⟨F_outB.1 sp', rfl⟩ : K)) *
                  (∏ sp' : Fin (2 * R'),
                    pfaffianList (cauchyPairEntry ζ)
                      (cauchyVerts
                        (m := fun w => if w = u_B then ∑ i ∈ F_outB.1 sp', (2 * i + 1)
                          else if w = v then 0 else ∑ i ∈ (I_B₁ w).1 sp', (2 * i + 1))
                        (fun w => if hw : w = u_B then ⟨F_outB.1 sp', by simp [hw]⟩
                          else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                          else ⟨(I_B₁ w).1 sp', by simp [hw, hv']⟩)))
                else 0)
            else 0) *
        (∑ a'_seam : StrictPartPow R E'_ev,
          (∏ sp : Fin R,
            pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
              (cauchyVerts
                (m := fun w => if w = e₁ then ∑ i ∈ a'_seam.1 sp, (2 * i + 1)
                  else if w = v then 0 else ∑ i ∈ (I_ev₁ w).1 sp, (2 * i + 1))
                (fun w => if hw : w = e₁ then ⟨a'_seam.1 sp, by simp [hw]⟩
                  else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                  else ⟨(I_ev₁ w).1 sp, by simp [hw, hv']⟩))) *
          (∑ j : Fin (E_ev₁ v + 1),
            if (E_seam + E'_ev + j.1) % 2 = 0 ∧ j.1 % 2 = E_ev₁ v % 2 then
              ∑ u₂ ∈ active₂,
                let symDiffK : Finset (Fin S) :=
                  Finset.univ.filter fun w : Fin S => (u₂ < w ∧ w ≤ e₂) ∨ (e₂ < w ∧ w ≤ u₂)
                let signK : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ symDiffK,
                  ((∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1)) % 2) *
                  ((if w = e₂ then ∑ i ∈ a'_seam.1 sp, (2 * i + 1)
                    else ∑ i ∈ (I_ev₂ w).1 sp, (2 * i + 1)) % 2))
                let E_A2_u : ℕ := if u₂ = e₂ then E'_ev else E_ev₂ u₂
                let B_cap : ℕ := Int.toNat ((E_A2_u + j.1 : ℤ) + 2 * J_max_arr u₂)
                signK *
                ∑ E'_A : Fin (B_cap + 1),
                  if (E'_A.1 : ℤ) ≤ (E_A2_u + j.1 : ℤ) + 2 * J_max_arr u₂ ∧
                     E'_A.1 % 2 = (E_A2_u + j.1) % 2 then
                    w_arr j u₂ (((E'_A.1 : ℤ) - (E_A2_u + j.1 : ℤ)) / 2) *
                    (∑ y : StrictPartPow R j.1,
                      if ∀ sp : Fin R,
                          (∑ i ∈ y.1 sp, (2 * i + 1)) % 2 =
                          (∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1)) % 2 then
                        (∏ sp : Fin R,
                          (seamShiftZ (∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1))
                            (∑ i ∈ y.1 sp, (2 * i + 1))
                            ⟨(I_ev₁ v).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
                        (∑ F_A : StrictPartPow R E'_A.1,
                          (∏ sp : Fin R,
                            (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1))
                              (∑ i ∈ y.1 sp, (2 * i + 1))
                              (if u₂ = e₂ then ∑ i ∈ a'_seam.1 sp, (2 * i + 1)
                               else ∑ i ∈ (I_ev₂ u₂).1 sp, (2 * i + 1))
                              (if hu : u₂ = e₂ then ⟨a'_seam.1 sp, by simp [hu]⟩
                               else ⟨(I_ev₂ u₂).1 sp, by simp [hu]⟩)
                              ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                          (∏ sp : Fin R,
                            pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
                              (cauchyVerts
                                (m := fun w => if w = u₂ then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                                  else if w = e₂ then ∑ i ∈ a'_seam.1 sp, (2 * i + 1)
                                  else ∑ i ∈ (I_ev₂ w).1 sp, (2 * i + 1))
                                (fun w => if hw : w = u₂ then ⟨F_A.1 sp, by simp [hw]⟩
                                  else if he : w = e₂ then ⟨a'_seam.1 sp, by rw [if_neg hw, if_pos he]⟩
                                  else ⟨(I_ev₂ w).1 sp, by simp [hw, he]⟩))))
                      else 0)
                  else 0
            else 0)) := by
  intro twoPt seamShiftZ P b active₁' E_od₁_tot E_B₁_tot J_max_arr
  have htP_inj : Function.Injective (fun w : Fin S => (ζ w) ^ P) :=
    (frobPow_inj_13 p K e_P).comp hζ
  have htb_inj : Function.Injective (fun w : Fin S => (ζ w) ^ b) :=
    (frobPow_inj_13 p K e_b).comp hζ
  have he1' : e₁ ∈ active₁' := Finset.mem_erase.mpr ⟨hv₁_e₁.symm, he₁⟩
  have ho1' : o₁ ∈ active₁' := Finset.mem_erase.mpr ⟨hv₁_o₁.symm, ho₁⟩
  let E_od₁_base : Fin S → ℕ := fun w => if w = v then 0 else E_od₁ w
  let E_B₁_base : Fin S → ℕ := fun w => if w = v then 0 else E_B₁ w
  have hEod_e1 : E_od₁_base e₁ = 0 := by simp [E_od₁_base, hv₁_e₁.symm, hEod1]
  have hEB_e1 : E_B₁_base e₁ = 0 := by simp [E_B₁_base, hv₁_e₁.symm, hEB1]
  have hEod_out : ∀ u : Fin S, u ∉ active₁' → E_od₁_base u = 0 := by
    intro u hu
    dsimp only [E_od₁_base]
    split_ifs with hv
    · rfl
    · exact (hOut1 u (fun hmem => hu (Finset.mem_erase.mpr ⟨hv, hmem⟩))).2.1
  have hEB_out : ∀ u : Fin S, u ∉ active₁' → E_B₁_base u = 0 := by
    intro u hu
    dsimp only [E_B₁_base]
    split_ifs with hv
    · rfl
    · exact (hOut1 u (fun hmem => hu (Finset.mem_erase.mpr ⟨hv, hmem⟩))).2.2
  obtain ⟨oValid, oCoeff, hoValid_spec, hoEq⟩ :=
    local_conc_step11.2.2.1 K S (fun w => (ζ w) ^ b) htb_inj active₁' e₁ o₁ he1' ho1' he₁_o₁
      R (E_od₁ v) E'_od E_od₁_base hEod_e1 hEod_out
  obtain ⟨bValid, bCoeff, hbValid_spec, hbEq⟩ :=
    local_conc_step8.1.2 p K S ζ hζ active₁' e₁ o₁ he1' ho1' he₁_o₁
      R' (E_B₁ v) E'_B E_B₁_base hEB_e1 hEB_out
  obtain ⟨w_arr, hwArr_eq⟩ :=
    local_conc_step11.2.1 K S (fun w => (ζ w) ^ P) htP_inj active₂ e₂ o₂
      he₂ ho₂ ho₂_e₂ seams₂ hs₂ he₂_s₂ ho₂_s₂ L_A hLA (E_ev₁ v) E_seam E'_ev hE'_le
  refine ⟨oValid, oCoeff, bValid, bCoeff, w_arr, hoValid_spec, hbValid_spec, ?_⟩
  intro I_ev₁ I_od₁ I_B₁ I_ev₂ hBpar
  have hO_ident := part13b_O_ident (fun w => (ζ w) ^ b) active₁' v e₁ E_od₁ oValid oCoeff hoEq I_od₁
  have hB_ident := part13b_B_ident ζ active₁' v e₁ E_B₁ bValid bCoeff hbEq I_B₁ hBpar
  have hEv_ident := part13b_Ev_ident twoPt seamShiftZ (fun w => (ζ w) ^ P) active₂ seams₂ v e₁ o₂ e₂ he₂
    E_ev₁ E_ev₂ hOut2 w_arr (hwArr_eq R) I_ev₁ I_ev₂
  let F_O_lhs : K :=
    ∑ F_od : StrictPartPow R E'_od,
      (∏ sp : Fin R,
        (twoPt (∑ i ∈ F_od.1 sp, (2 * i + 1))
          (∑ i ∈ (I_od₁ v).1 sp, (2 * i + 1)) 0
          ⟨∅, by simp⟩ ⟨(I_od₁ v).1 sp, rfl⟩ ⟨F_od.1 sp, rfl⟩ : K)) *
      (∏ sp : Fin R,
        pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ b))
          (cauchyVerts
            (m := fun w => if w = e₁ then ∑ i ∈ F_od.1 sp, (2 * i + 1)
              else if w = v then 0 else ∑ i ∈ (I_od₁ w).1 sp, (2 * i + 1))
            (fun w => if hw : w = e₁ then ⟨F_od.1 sp, by simp [hw]⟩
              else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
              else ⟨(I_od₁ w).1 sp, by simp [hw, hv']⟩)))
  let F_B_lhs : K :=
    ∑ F_B : StrictPartPow (2 * R') E'_B,
      if ∀ r : Fin R',
          (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
        (∏ sp' : Fin (2 * R'),
          (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
            (∑ i ∈ (I_B₁ v).1 sp', (2 * i + 1)) 0
            ⟨∅, by simp⟩ ⟨(I_B₁ v).1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
        (∏ sp' : Fin (2 * R'),
          pfaffianList (cauchyPairEntry ζ)
            (cauchyVerts
              (m := fun w => if w = e₁ then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                else if w = v then 0 else ∑ i ∈ (I_B₁ w).1 sp', (2 * i + 1))
              (fun w => if hw : w = e₁ then ⟨F_B.1 sp', by simp [hw]⟩
                else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                else ⟨(I_B₁ w).1 sp', by simp [hw, hv']⟩)))
      else 0
  have hFactor :
      (∑ a_seam : StrictPartPow R E_seam,
        (∑ F_ev : StrictPartPow R E'_ev,
          (∏ sp : Fin R,
            (twoPt (∑ i ∈ F_ev.1 sp, (2 * i + 1))
              (∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1))
              (∑ i ∈ a_seam.1 sp, (2 * i + 1))
              ⟨a_seam.1 sp, rfl⟩ ⟨(I_ev₁ v).1 sp, rfl⟩ ⟨F_ev.1 sp, rfl⟩ : K)) *
          (∏ sp : Fin R,
            pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
              (cauchyVerts
                (m := fun w => if w = e₁ then ∑ i ∈ F_ev.1 sp, (2 * i + 1)
                  else if w = v then 0 else ∑ i ∈ (I_ev₁ w).1 sp, (2 * i + 1))
                (fun w => if hw : w = e₁ then ⟨F_ev.1 sp, by simp [hw]⟩
                  else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                  else ⟨(I_ev₁ w).1 sp, by simp [hw, hv']⟩)))) *
        F_O_lhs * F_B_lhs *
        (∏ sp : Fin R,
          pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
            (cauchyVerts
              (m := fun w => if w = e₂ then ∑ i ∈ a_seam.1 sp, (2 * i + 1)
                else ∑ i ∈ (I_ev₂ w).1 sp, (2 * i + 1))
              (fun w => if hw : w = e₂ then ⟨a_seam.1 sp, by simp [hw]⟩
                else ⟨(I_ev₂ w).1 sp, by simp [hw]⟩)))) =
      F_O_lhs * F_B_lhs *
      (∑ a_seam : StrictPartPow R E_seam,
        (∑ F_ev : StrictPartPow R E'_ev,
          (∏ sp : Fin R,
            (twoPt (∑ i ∈ F_ev.1 sp, (2 * i + 1))
              (∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1))
              (∑ i ∈ a_seam.1 sp, (2 * i + 1))
              ⟨a_seam.1 sp, rfl⟩ ⟨(I_ev₁ v).1 sp, rfl⟩ ⟨F_ev.1 sp, rfl⟩ : K)) *
          (∏ sp : Fin R,
            pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
              (cauchyVerts
                (m := fun w => if w = e₁ then ∑ i ∈ F_ev.1 sp, (2 * i + 1)
                  else if w = v then 0 else ∑ i ∈ (I_ev₁ w).1 sp, (2 * i + 1))
                (fun w => if hw : w = e₁ then ⟨F_ev.1 sp, by simp [hw]⟩
                  else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                  else ⟨(I_ev₁ w).1 sp, by simp [hw, hv']⟩)))) *
        (∏ sp : Fin R,
          pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
            (cauchyVerts
              (m := fun w => if w = e₂ then ∑ i ∈ a_seam.1 sp, (2 * i + 1)
                else ∑ i ∈ (I_ev₂ w).1 sp, (2 * i + 1))
              (fun w => if hw : w = e₂ then ⟨a_seam.1 sp, by simp [hw]⟩
                else ⟨(I_ev₂ w).1 sp, by simp [hw]⟩)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a_seam _ => by ring
  change (∑ a_seam : StrictPartPow R E_seam, _ * F_O_lhs * F_B_lhs * _) = _
  rw [hFactor, hEv_ident]
  dsimp only [F_O_lhs, F_B_lhs]
  rw [hO_ident, hB_ident]
  ring

private lemma part13b_K_normal_arith (g s_cnt H_en m_A j E_u E'_A : ℕ)
    (hs : s_cnt ≤ g) (hj : j ≤ m_A) :
    let L_A : ℕ := m_A + H_en + 1
    ((E'_A : ℤ) ≤ (E_u + j : ℤ) + 2 * (-1) → E'_A ≤ E_u + m_A) ∧
    ((E'_A : ℤ) ≤ (E_u + j : ℤ) + 2 * (s_cnt * (L_A - 1) : ℤ) →
      E'_A ≤ E_u + (2 * g + 1) * (m_A + H_en)) ∧
    ((E'_A : ℤ) ≤ (E_u + j : ℤ) + 2 * (-(L_A : ℤ)) →
      E'_A + j + 2 * H_en ≤ E_u) := by
  dsimp only
  refine ⟨fun h => by omega, fun h => ?_, fun h => by omega⟩
  have h1 : s_cnt * (m_A + H_en) ≤ g * (m_A + H_en) := Nat.mul_le_mul_right _ hs
  have h3 : (s_cnt : ℤ) * ((m_A + H_en + 1 : ℕ) - 1 : ℤ) = (s_cnt * (m_A + H_en) : ℕ) := by push_cast; ring
  have h4 : (E'_A : ℤ) ≤ (E_u : ℤ) + (m_A : ℤ) + 2 * ((g * (m_A + H_en) : ℕ) : ℤ) := by
    have h1z : ((s_cnt * (m_A + H_en) : ℕ) : ℤ) ≤ ((g * (m_A + H_en) : ℕ) : ℤ) := Int.ofNat_le.mpr h1
    linarith
  have h5 : E'_A ≤ E_u + m_A + 2 * (g * (m_A + H_en)) := by
    have : (E'_A : ℤ) ≤ ((E_u + m_A + 2 * (g * (m_A + H_en)) : ℕ) : ℤ) := by push_cast at h4 ⊢; linarith
    exact Int.ofNat_le.mp this
  have h6 : E_u + m_A + 2 * (g * (m_A + H_en)) ≤ E_u + (2 * g + 1) * (m_A + H_en) := by nlinarith
  exact le_trans h5 h6

private lemma part13b_K_exp_arith (g s_cnt E_max m_A j E_e E'_A : ℕ)
    (hs : s_cnt ≤ g) (hj : j ≤ m_A) (hEe : E_e ≤ E_max) :
    let L_A_exp : ℕ := E_max + m_A + 1
    (¬ ((E'_A : ℤ) ≤ (E_e + j : ℤ) + 2 * (-(L_A_exp : ℤ)))) ∧
    ((E'_A : ℤ) ≤ (0 + j : ℤ) + 2 * (s_cnt * (L_A_exp - 1) : ℤ) →
      E'_A ≤ (2 * g + 1) * (E_max + m_A + 1)) := by
  dsimp only
  refine ⟨fun h => by omega, fun h => ?_⟩
  have h1 : s_cnt * (E_max + m_A) ≤ g * (E_max + m_A) := Nat.mul_le_mul_right _ hs
  have h2 : (s_cnt : ℤ) * ((E_max + m_A + 1 : ℕ) - 1 : ℤ) = ((s_cnt * (E_max + m_A) : ℕ) : ℤ) := by
    push_cast; ring
  have h3 : (E'_A : ℤ) ≤ ((m_A + 2 * (g * (E_max + m_A)) : ℕ) : ℤ) := by
    have h1z : ((s_cnt * (E_max + m_A) : ℕ) : ℤ) ≤ ((g * (E_max + m_A) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr h1
    push_cast at h ⊢; linarith
  have h4 : E'_A ≤ m_A + 2 * (g * (E_max + m_A)) := Int.ofNat_le.mp h3
  have h5 : m_A + 2 * (g * (E_max + m_A)) ≤ (2 * g + 1) * (E_max + m_A + 1) := by nlinarith
  exact le_trans h4 h5

/-! ## Section 4: Part (13c) — Disjoint `U`-balls & color-round commutation -/

private lemma part13c_commutation (numHost K_red U : ℕ) (adj : Fin numHost → Fin numHost → Bool)
    (hAdjSym : ∀ u v, adj u v = adj v u)
    (_hAdjIrr : ∀ u, adj u u = false)
    (col' : Fin numHost → Fin K_red)
    (hCol' : ∀ u v, u ≠ v → walkReachOf adj (2 * U + 1) u v → col' u ≠ col' v) :
    (∀ c : Fin K_red, ∀ h₁ h₂ : Fin numHost,
      col' h₁ = c → col' h₂ = c → h₁ ≠ h₂ →
      ∀ u v : Fin numHost, walkReachOf adj U h₁ u → walkReachOf adj U h₂ v →
        u ≠ v ∧ adj u v = false) ∧
    (∀ c : Fin K_red, ∀ h h₁ h₂ : Fin numHost,
      col' h₁ = c → col' h₂ = c → walkReachOf adj U h₁ h → walkReachOf adj U h₂ h → h₁ = h₂) ∧
    (∀ (State : Type)
      (centerUpd : Fin numHost → (Fin numHost → State) → Fin numHost → State),
      (∀ h₀ st h, ¬ walkReachOf adj U h₀ h → centerUpd h₀ st h = st h) →
      (∀ h₀ st₁ st₂ h, walkReachOf adj U h₀ h →
        (∀ h', walkReachOf adj U h₀ h' → st₁ h' = st₂ h') →
        centerUpd h₀ st₁ h = centerUpd h₀ st₂ h) →
      ∀ (c : Fin K_red) (centers : List (Fin numHost)),
        centers.Nodup →
        (∀ h₀, h₀ ∈ centers ↔ col' h₀ = c) →
        ∀ (st : Fin numHost → State) (h : Fin numHost),
          centers.foldl (fun cur h₀ => centerUpd h₀ cur) st h =
          @dite _ (∃ h₀ : Fin numHost, col' h₀ = c ∧ walkReachOf adj U h₀ h)
            (Classical.propDecidable _)
            (fun hex => centerUpd (Classical.choose hex) st h)
            (fun _ => st h)) := by
  have hDisj : ∀ c : Fin K_red, ∀ h₁ h₂ : Fin numHost,
      col' h₁ = c → col' h₂ = c → h₁ ≠ h₂ →
      ∀ u v : Fin numHost, walkReachOf adj U h₁ u → walkReachOf adj U h₂ v →
        u ≠ v ∧ adj u v = false := by
    intro c h₁ h₂ hc₁ hc₂ hne u v hr₁ hr₂
    constructor
    · rintro rfl
      have hr : walkReachOf adj (2 * U + 1) h₁ h₂ := by
        refine walkReachOf_mono adj (by omega : U + U ≤ 2 * U + 1) ?_
        exact walkReachOf_trans adj hr₁ (walkReachOf_symm adj hAdjSym hr₂)
      exact hCol' h₁ h₂ hne hr (hc₁.trans hc₂.symm)
    · cases hadj : adj u v with
      | false => rfl
      | true =>
        exfalso
        have hr1 : walkReachOf adj (U + 1) h₁ v := walkReachOf_trans adj hr₁ (walkReachOf_step adj hadj)
        have hr2 : walkReachOf adj (U + 1 + U) h₁ h₂ :=
          walkReachOf_trans adj hr1 (walkReachOf_symm adj hAdjSym hr₂)
        have hr : walkReachOf adj (2 * U + 1) h₁ h₂ := by
          have : U + 1 + U = 2 * U + 1 := by omega
          rwa [this] at hr2
        exact hCol' h₁ h₂ hne hr (hc₁.trans hc₂.symm)
  have hUniq : ∀ c : Fin K_red, ∀ h h₁ h₂ : Fin numHost,
      col' h₁ = c → col' h₂ = c → walkReachOf adj U h₁ h → walkReachOf adj U h₂ h → h₁ = h₂ := by
    intro c h h₁ h₂ hc₁ hc₂ hr₁ hr₂
    by_contra hne
    exact (hDisj c h₁ h₂ hc₁ hc₂ hne h h hr₁ hr₂).1 rfl
  refine ⟨hDisj, hUniq, ?_⟩
  intro State centerUpd hOut hLoc c centers hNodup hMem st h
  have hList : ∀ (L : List (Fin numHost)), L.Nodup → (∀ h₀ ∈ L, col' h₀ = c) →
      ∀ (st₀ : Fin numHost → State),
        L.foldl (fun cur h₀ => centerUpd h₀ cur) st₀ h =
        @dite _ (∃ h₀ : Fin numHost, h₀ ∈ L ∧ walkReachOf adj U h₀ h)
          (Classical.propDecidable _)
          (fun hex => centerUpd (Classical.choose hex) st₀ h)
          (fun _ => st₀ h) := by
    intro L
    induction L with
    | nil =>
      intro _ _ st₀
      simp
    | cons h₀ rest ih =>
      intro hnd hcol st₀
      rw [List.nodup_cons] at hnd
      have hc₀ : col' h₀ = c := hcol h₀ (List.mem_cons_self ..)
      have hcol_rest : ∀ h₁ ∈ rest, col' h₁ = c := fun h₁ hm => hcol h₁ (List.mem_cons_of_mem _ hm)
      rw [List.foldl_cons, ih hnd.2 hcol_rest (centerUpd h₀ st₀)]
      by_cases hexR : ∃ h₁ : Fin numHost, h₁ ∈ rest ∧ walkReachOf adj U h₁ h
      · rw [dif_pos hexR]
        let h₁ := Classical.choose hexR
        have hh₁ : h₁ ∈ rest ∧ walkReachOf adj U h₁ h := Classical.choose_spec hexR
        have hexC : ∃ h₂ : Fin numHost, h₂ ∈ h₀ :: rest ∧ walkReachOf adj U h₂ h :=
          ⟨h₁, List.mem_cons_of_mem _ hh₁.1, hh₁.2⟩
        rw [dif_pos hexC]
        have hch_eq : Classical.choose hexC = h₁ := by
          have hsp := Classical.choose_spec hexC
          exact hUniq c h (Classical.choose hexC) h₁ (hcol _ hsp.1) (hcol_rest h₁ hh₁.1) hsp.2 hh₁.2
        rw [hch_eq]
        refine hLoc h₁ (centerUpd h₀ st₀) st₀ h hh₁.2 fun h' hr' => ?_
        have hne : h₀ ≠ h₁ := fun heq => hnd.1 (heq ▸ hh₁.1)
        refine hOut h₀ st₀ h' fun hr₀ => ?_
        exact (hDisj c h₀ h₁ hc₀ (hcol_rest h₁ hh₁.1) hne h' h' hr₀ hr').1 rfl
      · rw [dif_neg hexR]
        by_cases hr₀ : walkReachOf adj U h₀ h
        · have hexC : ∃ h₂ : Fin numHost, h₂ ∈ h₀ :: rest ∧ walkReachOf adj U h₂ h :=
            ⟨h₀, List.mem_cons_self .., hr₀⟩
          rw [dif_pos hexC]
          have hch_eq : Classical.choose hexC = h₀ := by
            have hsp := Classical.choose_spec hexC
            exact hUniq c h (Classical.choose hexC) h₀ (hcol _ hsp.1) hc₀ hsp.2 hr₀
          rw [hch_eq]
        · have hnoC : ¬ ∃ h₂ : Fin numHost, h₂ ∈ h₀ :: rest ∧ walkReachOf adj U h₂ h := by
            rintro ⟨h₂, hm, hr₂⟩
            rcases List.mem_cons.mp hm with rfl | hmr
            · exact hr₀ hr₂
            · exact hexR ⟨h₂, hmr, hr₂⟩
          rw [dif_neg hnoC]
          exact hOut h₀ st₀ h hr₀
  rw [hList centers hNodup (fun h₀ hm => (hMem h₀).mp hm) st]
  by_cases hex1 : ∃ h₀ : Fin numHost, h₀ ∈ centers ∧ walkReachOf adj U h₀ h
  · have hex2 : ∃ h₀ : Fin numHost, col' h₀ = c ∧ walkReachOf adj U h₀ h := by
      rcases hex1 with ⟨h₀, hm, hr⟩; exact ⟨h₀, (hMem h₀).mp hm, hr⟩
    rw [dif_pos hex1, dif_pos hex2]
    have hsp1 := Classical.choose_spec hex1
    have hsp2 := Classical.choose_spec hex2
    have heq := hUniq c h (Classical.choose hex1) (Classical.choose hex2)
      ((hMem _).mp hsp1.1) hsp2.1 hsp1.2 hsp2.2
    rw [heq]
  · have hno2 : ¬ ∃ h₀ : Fin numHost, col' h₀ = c ∧ walkReachOf adj U h₀ h := by
      rintro ⟨h₀, hc, hr⟩; exact hex1 ⟨h₀, (hMem h₀).mpr hc, hr⟩
    rw [dif_neg hex1, dif_neg hno2]

end

/-! ## Top-level `solution` matching `SimpleOmega94.local_conc_step13` -/

theorem solution :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let seamShiftZ := Classical.choose local_conc_step1.1
    -- (13a) 1-round Linial polynomial color reduction + bounded-active-round locality propagation
    ((∀ (g U B₀ : ℕ), 1 ≤ g → 1 ≤ U →
        ∃ (C_D q : ℕ)
          (linialColor :
            ∀ (numCols : ℕ), Fin numCols → (Fin numCols → Bool) →
              (Fin numCols → Fin numCols → Bool) → Fin (q * q)),
          B₀ ≤ C_D ∧ 1 ≤ q ∧ 2 ≤ q * q ∧ (q * q) * (2 * U) + 1 ≤ C_D ∧
          ∀ (numCols numHost R_ball : ℕ),
            numCols ≤ C_D → 2 * U + 1 ≤ R_ball →
            ∀ (adj : Fin numHost → Fin numHost → Bool),
              (∀ u v, adj u v = adj v u) →
              (∀ u, adj u u = false) →
              (∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g) →
              let walkReach : ℕ → Fin numHost → Fin numHost → Prop :=
                Nat.rec (fun u v => u = v)
                  (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)
              ∀ (col : Fin numHost → Fin numCols),
                (∀ u v, u ≠ v → walkReach (2 * R_ball) u v → col u ≠ col v) →
                let ballOf (h : Fin numHost) (c : Fin numCols) : Option (Fin numHost) :=
                  @dite _ (∃ h' : Fin numHost, walkReach R_ball h h' ∧ col h' = c)
                    (Classical.propDecidable _)
                    (fun hex => some (Classical.choose hex)) (fun _ => none)
                let col' (h : Fin numHost) : Fin (q * q) :=
                  linialColor numCols (col h)
                    (fun c => (ballOf h c).isSome)
                    (fun c₁ c₂ => match ballOf h c₁, ballOf h c₂ with
                      | some h₁, some h₂ => adj h₁ h₂
                      | _, _ => false)
                ∀ u v : Fin numHost, u ≠ v → walkReach (2 * U + 1) u v → col' u ≠ col' v) ∧
     (∀ (numHost K_act r_step : ℕ) (α β : Type)
        (adj : Fin numHost → Fin numHost → Bool),
        (∀ u v, adj u v = adj v u) →
        let walkReach : ℕ → Fin numHost → Fin numHost → Prop :=
          Nat.rec (fun u v => u = v)
            (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)
        ∀ (init : Fin numHost → α → β)
          (step : ℕ → Fin numHost → (Fin numHost → β) → β)
          (isActive : ℕ → Bool),
          (∀ r, isActive r = false → ∀ h prev, step r h prev = prev h) →
          (∀ r, isActive r = true → ∀ h prev₁ prev₂,
            (∀ h', walkReach r_step h h' → prev₁ h' = prev₂ h') →
            step r h prev₁ = step r h prev₂) →
          ∀ (N : ℕ), ((Finset.range N).filter fun r => isActive r = true).card ≤ K_act →
            let stSeq (ω : Fin numHost → α) : ℕ → Fin numHost → β :=
              Nat.rec (fun h => init h (ω h)) (fun r prev h => step r h prev)
            ∀ (h : Fin numHost) (ω₁ ω₂ : Fin numHost → α),
              (∀ h', walkReach (K_act * r_step) h h' → ω₁ h' = ω₂ h') →
              stSeq ω₁ N h = stSeq ω₂ N h) ∧
     (∀ (numHost numCols C_D K_act r_step R_ball numVerts : ℕ)
        (adj : Fin numHost → Fin numHost → Bool),
        (∀ u v, adj u v = adj v u) →
        let walkReach : ℕ → Fin numHost → Fin numHost → Prop :=
          Nat.rec (fun u v => u = v)
            (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)
        ∀ (col : Fin numHost → Fin numCols)
          (hostOf : Fin numVerts → Fin numHost)
          (ballOf : Fin numHost → Fin numCols → Option (Fin numHost)),
          (∀ h c h', ballOf h c = some h' → walkReach R_ball h h' ∧ col h' = c) →
          (∀ h, ballOf h (col h) = some h) →
          ∀ (ref0 : Fin numHost → Fin C_D → Option (Fin numVerts))
            (refRule : ℕ → Fin numHost → Fin C_D → Option (Fin numCols × Fin C_D))
            (isActive : ℕ → Bool),
            (∀ h idx u, ref0 h idx = some u → hostOf u = h) →
            (∀ r, isActive r = false → ∀ h idx, refRule r h idx = some (col h, idx)) →
            (∀ r, isActive r = true → ∀ h idx c' idx' h',
              refRule r h idx = some (c', idx') → ballOf h c' = some h' →
              walkReach r_step h h') →
            ∀ (N : ℕ), ((Finset.range N).filter fun r => isActive r = true).card ≤ K_act →
              let refSeq : ℕ → Fin numHost → Fin C_D → Option (Fin numVerts) :=
                Nat.rec ref0 (fun r prev h idx =>
                  match refRule r h idx with
                  | none => none
                  | some (c', idx') => match ballOf h c' with
                    | none => none
                    | some h' => prev h' idx')
              ∀ h idx u, refSeq N h idx = some u → walkReach (K_act * r_step) h (hostOf u))) ∧
    -- (13b) Coupled 2-cell 3-layer seam-crossing identity + `K(t)` hop & expiration bounds
    ((∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
        (e_P e_b S : ℕ) (ζ : Fin S → K) (_hζ : Function.Injective ζ)
        (active₁ seams₁ active₂ seams₂ : Finset (Fin S))
        (v o₁ e₁ o₂ e₂ : Fin S)
        (_hv₁ : v ∈ active₁) (_ho₁ : o₁ ∈ active₁) (_he₁ : e₁ ∈ active₁)
        (_hv₁_o₁ : v ≠ o₁) (_hv₁_e₁ : v ≠ e₁) (_he₁_o₁ : e₁ ≠ o₁)
        (_hs₁ : seams₁ ⊆ active₁) (_he₁_s₁ : e₁ ∈ seams₁) (_ho₁_s₁ : o₁ ∉ seams₁) (_hv₁_s₁ : v ∉ seams₁)
        (_he₂ : e₂ ∈ active₂) (_ho₂ : o₂ ∈ active₂) (_ho₂_e₂ : o₂ ≠ e₂)
        (_hs₂ : seams₂ ⊆ active₂) (_he₂_s₂ : e₂ ∈ seams₂) (_ho₂_s₂ : o₂ ∉ seams₂)
        (R R' L_cut L_A : ℕ) (_hLcut : 1 ≤ L_cut) (_hLA : 1 ≤ L_A)
        (E_ev₁ E_od₁ E_B₁ : Fin S → ℕ) (E_ev₂ : Fin S → ℕ)
        (E_seam E'_ev : ℕ),
        let P : ℕ := p ^ e_P
        let b : ℕ := p ^ e_b
        E_ev₁ e₁ = E_seam → E_od₁ e₁ = 0 → E_B₁ e₁ = 0 →
        E_ev₂ e₂ = E_seam →
        E'_ev + E_ev₁ v ≤ E_seam →
        (∀ u : Fin S, u ∉ active₁ → E_ev₁ u = 0 ∧ E_od₁ u = 0 ∧ E_B₁ u = 0) →
        (∀ u : Fin S, u ∉ active₂ → E_ev₂ u = 0) →
        let active₁' : Finset (Fin S) := active₁.erase v
        let E_od₁_tot := ∑ u ∈ active₁', if u = v then 0 else E_od₁ u
        let E_B₁_tot := ∑ u ∈ active₁', if u = v then 0 else E_B₁ u
        let J_max_arr : Fin S → ℤ := fun u =>
          if u = o₂ then (seams₂.card * (L_A - 1) : ℤ)
          else if u ∈ seams₂ then -(L_A : ℤ) else -1
        ∀ (E'_od E'_B : ℕ),
          ∃ (oValid : Fin S → Fin (E_od₁_tot + 3 * E_od₁ v + 1) → Bool)
            (oCoeff : Fin S → Fin (E_od₁_tot + 3 * E_od₁ v + 1) → K)
            (bValid : Fin S → Fin (E_B₁_tot + 3 * E_B₁ v + 1) → Bool)
            (bCoeff : Fin S → Fin (E_B₁_tot + 3 * E_B₁ v + 1) → K)
            (w_arr : Fin (E_ev₁ v + 1) → Fin S → ℤ → K),
            (∀ u e', oValid u e' = true →
              let E_od₁_base : Fin S → ℕ := fun w => if w = v then 0 else E_od₁ w
              let E''_O : Fin S → ℕ := fun w => if w = u then e'.1 else E_od₁_base w
              u ∈ active₁'.erase e₁ ∧ E''_O e₁ = 0 ∧ (∀ w, w ∉ active₁' → E''_O w = 0) ∧
              e'.1 % 2 = (E_od₁_base u + E_od₁ v) % 2 ∧
              (∀ c_w : ℕ, 3 ≤ c_w →
                E''_O o₁ + c_w * (∑ w ∈ active₁'.erase o₁, E''_O w) ≤
                  E_od₁_base o₁ + c_w * (∑ w ∈ active₁'.erase o₁, E_od₁_base w) + c_w * E_od₁ v)) ∧
            (∀ u e', bValid u e' = true →
              let E_B₁_base : Fin S → ℕ := fun w => if w = v then 0 else E_B₁ w
              let E''_B : Fin S → ℕ := fun w => if w = u then e'.1 else E_B₁_base w
              u ∈ active₁'.erase e₁ ∧ E''_B e₁ = 0 ∧ (∀ w, w ∉ active₁' → E''_B w = 0) ∧
              (∀ c_w : ℕ, 3 ≤ c_w →
                E''_B o₁ + c_w * (∑ w ∈ active₁'.erase o₁, E''_B w) ≤
                  E_B₁_base o₁ + c_w * (∑ w ∈ active₁'.erase o₁, E_B₁_base w) + c_w * E_B₁ v)) ∧
            ∀ (I_ev₁ : ∀ u : Fin S, StrictPartPow R (E_ev₁ u))
              (I_od₁ : ∀ u : Fin S, StrictPartPow R (E_od₁ u))
              (I_B₁ : ∀ u : Fin S, StrictPartPow (2 * R') (E_B₁ u))
              (I_ev₂ : ∀ u : Fin S, StrictPartPow R (E_ev₂ u)),
              (∀ (u : Fin S) (r : Fin R'),
                (∑ i ∈ (I_B₁ u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ (I_B₁ u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
              (∑ a_seam : StrictPartPow R E_seam,
                (∑ F_ev : StrictPartPow R E'_ev,
                  (∏ sp : Fin R,
                    (twoPt (∑ i ∈ F_ev.1 sp, (2 * i + 1))
                      (∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1))
                      (∑ i ∈ a_seam.1 sp, (2 * i + 1))
                      ⟨a_seam.1 sp, rfl⟩ ⟨(I_ev₁ v).1 sp, rfl⟩ ⟨F_ev.1 sp, rfl⟩ : K)) *
                  (∏ sp : Fin R,
                    pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
                      (cauchyVerts
                        (m := fun w => if w = e₁ then ∑ i ∈ F_ev.1 sp, (2 * i + 1)
                          else if w = v then 0 else ∑ i ∈ (I_ev₁ w).1 sp, (2 * i + 1))
                        (fun w => if hw : w = e₁ then ⟨F_ev.1 sp, by simp [hw]⟩
                          else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                          else ⟨(I_ev₁ w).1 sp, by simp [hw, hv']⟩)))) *
                (∑ F_od : StrictPartPow R E'_od,
                  (∏ sp : Fin R,
                    (twoPt (∑ i ∈ F_od.1 sp, (2 * i + 1))
                      (∑ i ∈ (I_od₁ v).1 sp, (2 * i + 1)) 0
                      ⟨∅, by simp⟩ ⟨(I_od₁ v).1 sp, rfl⟩ ⟨F_od.1 sp, rfl⟩ : K)) *
                  (∏ sp : Fin R,
                    pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ b))
                      (cauchyVerts
                        (m := fun w => if w = e₁ then ∑ i ∈ F_od.1 sp, (2 * i + 1)
                          else if w = v then 0 else ∑ i ∈ (I_od₁ w).1 sp, (2 * i + 1))
                        (fun w => if hw : w = e₁ then ⟨F_od.1 sp, by simp [hw]⟩
                          else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                          else ⟨(I_od₁ w).1 sp, by simp [hw, hv']⟩)))) *
                (∑ F_B : StrictPartPow (2 * R') E'_B,
                  if ∀ r : Fin R',
                      (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                      (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                    (∏ sp' : Fin (2 * R'),
                      (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                        (∑ i ∈ (I_B₁ v).1 sp', (2 * i + 1)) 0
                        ⟨∅, by simp⟩ ⟨(I_B₁ v).1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                    (∏ sp' : Fin (2 * R'),
                      pfaffianList (cauchyPairEntry ζ)
                        (cauchyVerts
                          (m := fun w => if w = e₁ then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                            else if w = v then 0 else ∑ i ∈ (I_B₁ w).1 sp', (2 * i + 1))
                          (fun w => if hw : w = e₁ then ⟨F_B.1 sp', by simp [hw]⟩
                            else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                            else ⟨(I_B₁ w).1 sp', by simp [hw, hv']⟩)))
                  else 0) *
                (∏ sp : Fin R,
                  pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
                    (cauchyVerts
                      (m := fun w => if w = e₂ then ∑ i ∈ a_seam.1 sp, (2 * i + 1)
                        else ∑ i ∈ (I_ev₂ w).1 sp, (2 * i + 1))
                      (fun w => if hw : w = e₂ then ⟨a_seam.1 sp, by simp [hw]⟩
                        else ⟨(I_ev₂ w).1 sp, by simp [hw]⟩)))) =
              (∏ sp : Fin R,
                (((-1 : ℤ) ^ (((I_ev₁ v).1 sp).card * (((I_ev₁ v).1 sp).card + 1) / 2)) : K)) *
              (∑ u_O ∈ active₁'.erase e₁,
                let symDiffO : Finset (Fin S) :=
                  Finset.univ.filter fun w : Fin S => (u_O < w ∧ w ≤ e₁) ∨ (e₁ < w ∧ w ≤ u_O)
                let signO : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ symDiffO,
                  ((∑ i ∈ (I_od₁ v).1 sp, (2 * i + 1)) % 2) *
                  ((if w = v then 0 else ∑ i ∈ (I_od₁ w).1 sp, (2 * i + 1)) % 2))
                signO *
                ∑ e'_O : Fin (E_od₁_tot + 3 * E_od₁ v + 1),
                  if oValid u_O e'_O = true then
                    oCoeff u_O e'_O *
                    (∑ F_outO : StrictPartPow R e'_O.1,
                      (∏ sp : Fin R,
                        (twoPt (∑ i ∈ F_outO.1 sp, (2 * i + 1))
                          (∑ i ∈ (I_od₁ v).1 sp, (2 * i + 1))
                          (if u_O = v then 0 else ∑ i ∈ (I_od₁ u_O).1 sp, (2 * i + 1))
                          (if hu : u_O = v then ⟨∅, by simp [hu]⟩ else ⟨(I_od₁ u_O).1 sp, by simp [hu]⟩)
                          ⟨(I_od₁ v).1 sp, rfl⟩ ⟨F_outO.1 sp, rfl⟩ : K)) *
                      (∏ sp : Fin R,
                        pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ b))
                          (cauchyVerts
                            (m := fun w => if w = u_O then ∑ i ∈ F_outO.1 sp, (2 * i + 1)
                              else if w = v then 0 else ∑ i ∈ (I_od₁ w).1 sp, (2 * i + 1))
                            (fun w => if hw : w = u_O then ⟨F_outO.1 sp, by simp [hw]⟩
                              else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                              else ⟨(I_od₁ w).1 sp, by simp [hw, hv']⟩))))
                  else 0) *
              (∑ u_B ∈ active₁'.erase e₁,
                ∑ e'_B : Fin (E_B₁_tot + 3 * E_B₁ v + 1),
                  if bValid u_B e'_B = true then
                    bCoeff u_B e'_B *
                    (∑ F_outB : StrictPartPow (2 * R') e'_B.1,
                      if ∀ r : Fin R',
                          (∑ i ∈ F_outB.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                          (∑ i ∈ F_outB.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                        (∏ sp' : Fin (2 * R'),
                          (twoPt (∑ i ∈ F_outB.1 sp', (2 * i + 1))
                            (∑ i ∈ (I_B₁ v).1 sp', (2 * i + 1))
                            (if u_B = v then 0 else ∑ i ∈ (I_B₁ u_B).1 sp', (2 * i + 1))
                            (if hu : u_B = v then ⟨∅, by simp [hu]⟩ else ⟨(I_B₁ u_B).1 sp', by simp [hu]⟩)
                            ⟨(I_B₁ v).1 sp', rfl⟩ ⟨F_outB.1 sp', rfl⟩ : K)) *
                        (∏ sp' : Fin (2 * R'),
                          pfaffianList (cauchyPairEntry ζ)
                            (cauchyVerts
                              (m := fun w => if w = u_B then ∑ i ∈ F_outB.1 sp', (2 * i + 1)
                                else if w = v then 0 else ∑ i ∈ (I_B₁ w).1 sp', (2 * i + 1))
                              (fun w => if hw : w = u_B then ⟨F_outB.1 sp', by simp [hw]⟩
                                else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                                else ⟨(I_B₁ w).1 sp', by simp [hw, hv']⟩)))
                      else 0)
                  else 0) *
              (∑ a'_seam : StrictPartPow R E'_ev,
                (∏ sp : Fin R,
                  pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
                    (cauchyVerts
                      (m := fun w => if w = e₁ then ∑ i ∈ a'_seam.1 sp, (2 * i + 1)
                        else if w = v then 0 else ∑ i ∈ (I_ev₁ w).1 sp, (2 * i + 1))
                      (fun w => if hw : w = e₁ then ⟨a'_seam.1 sp, by simp [hw]⟩
                        else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                        else ⟨(I_ev₁ w).1 sp, by simp [hw, hv']⟩))) *
                (∑ j : Fin (E_ev₁ v + 1),
                  if (E_seam + E'_ev + j.1) % 2 = 0 ∧ j.1 % 2 = E_ev₁ v % 2 then
                    ∑ u₂ ∈ active₂,
                      let symDiffK : Finset (Fin S) :=
                        Finset.univ.filter fun w : Fin S => (u₂ < w ∧ w ≤ e₂) ∨ (e₂ < w ∧ w ≤ u₂)
                      let signK : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ symDiffK,
                        ((∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1)) % 2) *
                        ((if w = e₂ then ∑ i ∈ a'_seam.1 sp, (2 * i + 1)
                          else ∑ i ∈ (I_ev₂ w).1 sp, (2 * i + 1)) % 2))
                      let E_A2_u : ℕ := if u₂ = e₂ then E'_ev else E_ev₂ u₂
                      let B_cap : ℕ := Int.toNat ((E_A2_u + j.1 : ℤ) + 2 * J_max_arr u₂)
                      signK *
                      ∑ E'_A : Fin (B_cap + 1),
                        if (E'_A.1 : ℤ) ≤ (E_A2_u + j.1 : ℤ) + 2 * J_max_arr u₂ ∧
                           E'_A.1 % 2 = (E_A2_u + j.1) % 2 then
                          w_arr j u₂ (((E'_A.1 : ℤ) - (E_A2_u + j.1 : ℤ)) / 2) *
                          (∑ y : StrictPartPow R j.1,
                            if ∀ sp : Fin R,
                                (∑ i ∈ y.1 sp, (2 * i + 1)) % 2 =
                                (∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1)) % 2 then
                              (∏ sp : Fin R,
                                (seamShiftZ (∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1))
                                  (∑ i ∈ y.1 sp, (2 * i + 1))
                                  ⟨(I_ev₁ v).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
                              (∑ F_A : StrictPartPow R E'_A.1,
                                (∏ sp : Fin R,
                                  (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1))
                                    (∑ i ∈ y.1 sp, (2 * i + 1))
                                    (if u₂ = e₂ then ∑ i ∈ a'_seam.1 sp, (2 * i + 1)
                                     else ∑ i ∈ (I_ev₂ u₂).1 sp, (2 * i + 1))
                                    (if hu : u₂ = e₂ then ⟨a'_seam.1 sp, by simp [hu]⟩
                                     else ⟨(I_ev₂ u₂).1 sp, by simp [hu]⟩)
                                    ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                                (∏ sp : Fin R,
                                  pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
                                    (cauchyVerts
                                      (m := fun w => if w = u₂ then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                                        else if w = e₂ then ∑ i ∈ a'_seam.1 sp, (2 * i + 1)
                                        else ∑ i ∈ (I_ev₂ w).1 sp, (2 * i + 1))
                                      (fun w => if hw : w = u₂ then ⟨F_A.1 sp, by simp [hw]⟩
                                        else if he : w = e₂ then ⟨a'_seam.1 sp, by rw [if_neg hw, if_pos he]⟩
                                        else ⟨(I_ev₂ w).1 sp, by simp [hw, he]⟩))))
                            else 0)
                        else 0
                  else 0))) ∧
     -- `K(t)` normal-hop & expiration-hop arithmetic inequalities
     (∀ (g s_cnt H_en m_A j E_u E'_A : ℕ),
        s_cnt ≤ g → j ≤ m_A →
        let L_A : ℕ := m_A + H_en + 1
        ((E'_A : ℤ) ≤ (E_u + j : ℤ) + 2 * (-1) → E'_A ≤ E_u + m_A) ∧
        ((E'_A : ℤ) ≤ (E_u + j : ℤ) + 2 * (s_cnt * (L_A - 1) : ℤ) →
          E'_A ≤ E_u + (2 * g + 1) * (m_A + H_en)) ∧
        ((E'_A : ℤ) ≤ (E_u + j : ℤ) + 2 * (-(L_A : ℤ)) →
          E'_A + j + 2 * H_en ≤ E_u)) ∧
     (∀ (g s_cnt E_max m_A j E_e E'_A : ℕ),
        s_cnt ≤ g → j ≤ m_A → E_e ≤ E_max →
        let L_A_exp : ℕ := E_max + m_A + 1
        (¬ ((E'_A : ℤ) ≤ (E_e + j : ℤ) + 2 * (-(L_A_exp : ℤ)))) ∧
        ((E'_A : ℤ) ≤ (0 + j : ℤ) + 2 * (s_cnt * (L_A_exp - 1) : ℤ) →
          E'_A ≤ (2 * g + 1) * (E_max + m_A + 1)))) ∧
    -- (13c) Disjoint non-adjacent `U`-balls + parallel-vs-sequential color-round commutation
    (∀ (numHost K_red U : ℕ) (adj : Fin numHost → Fin numHost → Bool),
      (∀ u v, adj u v = adj v u) →
      (∀ u, adj u u = false) →
      let walkReach : ℕ → Fin numHost → Fin numHost → Prop :=
        Nat.rec (fun u v => u = v)
          (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)
      ∀ (col' : Fin numHost → Fin K_red),
        (∀ u v, u ≠ v → walkReach (2 * U + 1) u v → col' u ≠ col' v) →
        -- Disjoint non-adjacent `U`-balls for same-color centers
        (∀ c : Fin K_red, ∀ h₁ h₂ : Fin numHost,
          col' h₁ = c → col' h₂ = c → h₁ ≠ h₂ →
          ∀ u v : Fin numHost, walkReach U h₁ u → walkReach U h₂ v →
            u ≠ v ∧ adj u v = false) ∧
        -- Uniqueness of color-`c` center within `U` hops of any cell `h`
        (∀ c : Fin K_red, ∀ h h₁ h₂ : Fin numHost,
          col' h₁ = c → col' h₂ = c → walkReach U h₁ h → walkReach U h₂ h → h₁ = h₂) ∧
        -- Parallel color-`c` round equals sequential application of ball-local center updates
        (∀ (State : Type)
          (centerUpd : Fin numHost → (Fin numHost → State) → Fin numHost → State),
          -- `centerUpd h₀ st` leaves cells outside `B_Γ(h₀, U)` unchanged
          (∀ h₀ st h, ¬ walkReach U h₀ h → centerUpd h₀ st h = st h) →
          -- `centerUpd h₀ st h` for `h ∈ B_Γ(h₀, U)` depends only on `st` inside `B_Γ(h₀, U)`
          (∀ h₀ st₁ st₂ h, walkReach U h₀ h →
            (∀ h', walkReach U h₀ h' → st₁ h' = st₂ h') →
            centerUpd h₀ st₁ h = centerUpd h₀ st₂ h) →
          ∀ (c : Fin K_red) (centers : List (Fin numHost)),
            centers.Nodup →
            (∀ h₀, h₀ ∈ centers ↔ col' h₀ = c) →
            ∀ (st : Fin numHost → State) (h : Fin numHost),
              centers.foldl (fun cur h₀ => centerUpd h₀ cur) st h =
              @dite _ (∃ h₀ : Fin numHost, col' h₀ = c ∧ walkReach U h₀ h)
                (Classical.propDecidable _)
                (fun hex => centerUpd (Classical.choose hex) st h)
                (fun _ => st h))) :=
  ⟨⟨part13a_linial, part13a_stSeq, part13a_refSeq⟩,
   ⟨fun p _ K _ _ => part13b_coupled_seam p K, part13b_K_normal_arith, part13b_K_exp_arith⟩,
   part13c_commutation⟩
