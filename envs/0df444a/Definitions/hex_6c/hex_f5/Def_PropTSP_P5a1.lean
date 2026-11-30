-- Prove2me | Definitions.hex_6c.hex_f5.Def_PropTSP_P5a1
-- name    : PropTSP_P5a1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:25:11.50406+00:00
-- url     : https://prove2.me/theorems/6cf53051-348f-45ce-9b83-ae142fc745ae
-- title:
--   Proportional TSP: restricted Held–Karp phase, part 1
-- statement:
--   First part of the verified HL implementation of the restricted Held–Karp recursion (phase 5) for Theorem 1.1 of Fang–Guo–Lu–Yao. It contains the table layout for $(\text{set code},\text{last vertex})$ entries with stored paths, the mathematical facts about admissible block extensions, and the specification of the output stage, which emits $1$ followed by an optimal tour, or $0$ when no tour exists.
-- source:
--   Fang, Guo, Lu, Yao, Traveling Salesman Problem on Graphs with Proportional Independent Set (STOC'27 #481); formalization library for Theorem 1.1

import Definitions.hex_85.hex_11.Def_PropTSP_Base
import Mathlib.Combinatorics.Colex
section
set_option linter.unusedVariables false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact
def MOk (σ σ' : HState) (S RS : ℕ → Prop) (c : ℕ) : Prop :=
  (∀ a, ¬ S a → σ'.nat a = σ.nat a) ∧ (∀ a, ¬ RS a → σ'.reg a = σ.reg a ∧ σ'.wt a = σ.wt a) ∧
  σ'.out = σ.out ∧ σ'.clk ≤ σ.clk + c
theorem MOk.refl (σ : HState) (S RS : ℕ → Prop) : MOk σ σ S RS 0 :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, rfl, by omega⟩
theorem MOk.trans {σ σ₁ σ₂ : HState} {S RS : ℕ → Prop} {c₁ c₂ : ℕ}
    (h₁ : MOk σ σ₁ S RS c₁) (h₂ : MOk σ₁ σ₂ S RS c₂) : MOk σ σ₂ S RS (c₁ + c₂) := by
  obtain ⟨a1, b1, c1, d1⟩ := h₁; obtain ⟨a2, b2, c2, d2⟩ := h₂
  refine ⟨fun a ha => (a2 a ha).trans (a1 a ha), fun a ha => ?_, c2.trans c1, by omega⟩
  exact ⟨(b2 a ha).1.trans (b1 a ha).1, (b2 a ha).2.trans (b1 a ha).2⟩
theorem MOk.mono {σ σ' : HState} {S RS S' RS' : ℕ → Prop} {c c' : ℕ} (h : MOk σ σ' S RS c)
    (hS : ∀ a, S a → S' a) (hR : ∀ a, RS a → RS' a) (hc : c ≤ c') : MOk σ σ' S' RS' c' := by
  obtain ⟨a1, b1, c1, d1⟩ := h
  exact ⟨fun a ha => a1 a (fun h => ha (hS a h)), fun a ha => b1 a (fun h => ha (hR a h)), c1,
    by omega⟩
theorem MOk.tick {σ σ' : HState} {S RS : ℕ → Prop} {c : ℕ} (h : MOk σ.tick σ' S RS c) :
    MOk σ σ' S RS (c + 1) := by
  obtain ⟨a1, b1, c1, d1⟩ := h
  exact ⟨a1, b1, c1, by simp at d1; omega⟩
theorem MOk.tick' (σ : HState) (S RS : ℕ → Prop) : MOk σ σ.tick S RS 1 :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, rfl, by simp⟩
theorem MOk.setN {σ : HState} {S RS : ℕ → Prop} {x v : ℕ} (hx : S x) :
    MOk σ (σ.setN x v).tick S RS 1 := by
  refine ⟨fun a ha => ?_, fun _ _ => ⟨rfl, rfl⟩, rfl, by simp⟩
  have : a ≠ x := fun h => ha (h ▸ hx)
  simp [this]
theorem MOk.setR {σ : HState} {S RS : ℕ → Prop} {x : ℕ} {v : ℝ} {w : ℕ} (hx : RS x) :
    MOk σ (σ.setR x v w).tick S RS 1 := by
  refine ⟨fun _ _ => rfl, fun a ha => ?_, rfl, by simp⟩
  have : a ≠ x := fun h => ha (h ▸ hx)
  simp [this]
def forLoop (i hi : ℕ) (body : Stmt) : Stmt :=
  .seq (.nconst i 0) (.loop (.nlt i hi) (.seq body (.naddi i i 1)))
theorem forLoop_exec {ctx : Ctx} {i hi : ℕ} {body : Stmt} (N : ℕ) (Inv : ℕ → HState → Prop)
    (σ : HState) (hi1 : i < 1000) (hh1 : hi < 1000) (hN1 : N ≤ ctx.M)
    (h0 : Inv 0 (σ.setN i 0).tick)
    (hc : ∀ j τ, Inv j τ → τ.nat i = j ∧ τ.nat hi = N)
    (hstep : ∀ j < N, ∀ τ, Inv j τ → ∃ τ', Exec ctx body τ.tick τ' ∧ τ'.nat i = j ∧
       Inv (j + 1) (τ'.setN i (j + 1)).tick) :
    ∃ τ, Exec ctx (forLoop i hi body) σ τ.tick ∧ Inv N τ := by
  have key : ∀ d, ∀ j τ, N - j = d → j ≤ N → Inv j τ →
      ∃ τf, Exec ctx (.loop (.nlt i hi) (.seq body (.naddi i i 1))) τ τf.tick ∧ Inv N τf := by
    intro d
    induction d with
    | zero =>
      intro j τ hd hjle hI
      obtain ⟨h1, h2⟩ := hc j τ hI
      have hjN : N ≤ j := by omega
      refine ⟨τ, .loopF _ _ _ ⟨hi1, hh1⟩ (by simp [Cond.eval]; omega), ?_⟩
      by_cases hj : j = N
      · subst hj; exact hI
      · 
        exfalso
        exact hj (by omega)
    | succ d ih =>
      intro j τ hd hjle hI
      obtain ⟨h1, h2⟩ := hc j τ hI
      have hjN : j < N := by omega
      obtain ⟨τ', e, hi', hI'⟩ := hstep j hjN τ hI
      have einc : Exec ctx (.naddi i i 1) τ' (τ'.setN i (τ'.nat i + 1)).tick :=
        .naddi _ _ _ _ hi1 hi1 (by omega)
      rw [hi'] at einc
      obtain ⟨τf, ef, hf⟩ := ih (j + 1) _ (by omega) (by omega) hI'
      exact ⟨τf, .loopT _ _ _ _ _ ⟨hi1, hh1⟩ (by simp [Cond.eval]; omega)
        (.seq _ _ _ _ _ e einc) ef, hf⟩
  obtain ⟨τf, ef, hf⟩ := key N 0 _ (by omega) (Nat.zero_le _) h0
  exact ⟨τf, .seq _ _ _ _ _ (.nconst _ _ _ hi1 (Nat.zero_le _)) ef, hf⟩
def mulS (x y z t : ℕ) : Stmt := .seq (.nconst x 0) (forLoop t z (.nadd x x y))
theorem mulS_exec {ctx : Ctx} (x y z t : ℕ) (σ : HState) (hx : x < 1000) (hy : y < 1000)
    (hz : z < 1000) (ht : t < 1000) (hxy : x ≠ y) (hxz : x ≠ z) (hxt : x ≠ t) (hyt : y ≠ t)
    (hzt : z ≠ t) (hM : σ.nat y * σ.nat z ≤ ctx.M) (hzM : σ.nat z ≤ ctx.M) :
    ∃ σ', Exec ctx (mulS x y z t) σ σ' ∧ σ'.nat x = σ.nat y * σ.nat z ∧
      MOk σ σ' (fun a => a = x ∨ a = t) (fun _ => False) (3 * σ.nat z + 3) := by
  set S : ℕ → Prop := fun a => a = x ∨ a = t
  set σ1 := (σ.setN x 0).tick
  have e1 : Exec ctx (.nconst x 0) σ σ1 := .nconst _ _ _ hx (Nat.zero_le _)
  have m1 : MOk σ σ1 S (fun _ => False) 1 := MOk.setN (Or.inl rfl)
  obtain ⟨τ, e2, hτ⟩ := forLoop_exec (ctx := ctx) (i := t) (hi := z) (body := .nadd x x y)
    (σ.nat z) (fun j τ => τ.nat t = j ∧ τ.nat z = σ.nat z ∧ τ.nat y = σ.nat y ∧
      τ.nat x = σ.nat y * j ∧ MOk σ τ S (fun _ => False) (3 * j + 2)) σ1 ht hz hzM
    (by
      refine ⟨by simp, by simp [σ1, hzt, hxz.symm], by simp [σ1, hyt, hxy.symm],
        by simp [σ1, hxt], ?_⟩
      exact (m1.trans (MOk.setN (Or.inr rfl))).mono (fun _ h => h) (fun _ h => h) (by omega))
    (fun j τ h => ⟨h.1, h.2.1⟩)
    (by
      intro j hj τ ⟨h1, h2, h3, h4, h5⟩
      have hb : τ.tick.nat x + τ.tick.nat y ≤ ctx.M := by
        simp only [tick_nat, h3, h4]
        calc σ.nat y * j + σ.nat y = σ.nat y * (j + 1) := by ring
          _ ≤ σ.nat y * σ.nat z := Nat.mul_le_mul_left _ hj
          _ ≤ ctx.M := hM
      refine ⟨_, .nadd _ _ _ _ hx hx hy hb, by simp [hxt.symm, h1], ?_⟩
      refine ⟨by simp, by simp [hzt, hxz.symm, h2], by simp [hyt, hxy.symm, h3],
        by simp [hxt, h3, h4]; ring, ?_⟩
      exact (((h5.trans (MOk.tick' τ S _)).trans (MOk.setN (Or.inl rfl))).trans
        (MOk.setN (S := S) (RS := fun _ => False) (Or.inr rfl))).mono (fun _ h => h) (fun _ h => h)
        (by omega))
  refine ⟨τ.tick, .seq _ _ _ _ _ e1 e2, by simp [hτ.2.2.2.1], ?_⟩
  exact (hτ.2.2.2.2.trans (MOk.tick' τ S _)).mono (fun _ h => h) (fun _ h => h) (by omega)
def pow2S (x y t : ℕ) : Stmt := .seq (.nconst x 1) (forLoop t y (.nadd x x x))
theorem pow2S_exec {ctx : Ctx} (x y t : ℕ) (σ : HState) (hx : x < 1000) (hy : y < 1000)
    (ht : t < 1000) (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t)
    (hM : 2 ^ σ.nat y ≤ ctx.M) :
    ∃ σ', Exec ctx (pow2S x y t) σ σ' ∧ σ'.nat x = 2 ^ σ.nat y ∧
      MOk σ σ' (fun a => a = x ∨ a = t) (fun _ => False) (3 * σ.nat y + 3) := by
  set S : ℕ → Prop := fun a => a = x ∨ a = t
  have hyM : σ.nat y ≤ ctx.M := le_trans (Nat.lt_two_pow_self).le hM
  have h1M : 1 ≤ ctx.M := le_trans (Nat.one_le_two_pow) hM
  set σ1 := (σ.setN x 1).tick
  have e1 : Exec ctx (.nconst x 1) σ σ1 := .nconst _ _ _ hx h1M
  have m1 : MOk σ σ1 S (fun _ => False) 1 := MOk.setN (Or.inl rfl)
  obtain ⟨τ, e2, hτ⟩ := forLoop_exec (ctx := ctx) (i := t) (hi := y) (body := .nadd x x x)
    (σ.nat y) (fun j τ => τ.nat t = j ∧ τ.nat y = σ.nat y ∧
      τ.nat x = 2 ^ j ∧ MOk σ τ S (fun _ => False) (3 * j + 2)) σ1 ht hy hyM
    (by
      refine ⟨by simp, by simp [σ1, hyt, hxy.symm], by simp [σ1, hxt], ?_⟩
      exact (m1.trans (MOk.setN (Or.inr rfl))).mono (fun _ h => h) (fun _ h => h) (by omega))
    (fun j τ h => ⟨h.1, h.2.1⟩)
    (by
      intro j hj τ ⟨h1, h2, h3, h4⟩
      have hb : τ.tick.nat x + τ.tick.nat x ≤ ctx.M := by
        simp only [tick_nat, h3]
        calc 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by ring
          _ ≤ 2 ^ σ.nat y := Nat.pow_le_pow_right (by norm_num) hj
          _ ≤ ctx.M := hM
      refine ⟨_, .nadd _ _ _ _ hx hx hx hb, by simp [hxt.symm, h1], ?_⟩
      refine ⟨by simp, by simp [hyt, hxy.symm, h2], by simp [hxt, h3]; ring, ?_⟩
      exact (((h4.trans (MOk.tick' τ S _)).trans (MOk.setN (Or.inl rfl))).trans
        (MOk.setN (S := S) (RS := fun _ => False) (Or.inr rfl))).mono (fun _ h => h) (fun _ h => h)
        (by omega))
  refine ⟨τ.tick, .seq _ _ _ _ _ e1 e2, by simp [hτ.2.2.1], ?_⟩
  exact (hτ.2.2.2.trans (MOk.tick' τ S _)).mono (fun _ h => h) (fun _ h => h) (by omega)
def tbS (x c v t i h : ℕ) : Stmt :=
  .seq (.ncopy t c) (.seq (forLoop i v (.nhalf t t))
    (.seq (.nhalf h t) (.seq (.nadd h h h) (.nsub x t h))))
theorem tbS_exec {ctx : Ctx} (x c v t i h : ℕ) (σ : HState) (hx : x < 1000) (hc : c < 1000)
    (hv : v < 1000) (ht : t < 1000) (hi : i < 1000) (hh : h < 1000)
    (hxt : x ≠ t) (hxi : x ≠ i) (hxh : x ≠ h) (hct : c ≠ t) (hci : c ≠ i) (hvt : v ≠ t)
    (hvi : v ≠ i) (hti : t ≠ i) (hth : t ≠ h) (hih : i ≠ h) (hcM : σ.nat c ≤ ctx.M)
    (hvM : σ.nat v ≤ ctx.M) :
    ∃ σ', Exec ctx (tbS x c v t i h) σ σ' ∧
      σ'.nat x = (if (σ.nat c).testBit (σ.nat v) then 1 else 0) ∧
      MOk σ σ' (fun a => a = x ∨ a = t ∨ a = i ∨ a = h) (fun _ => False) (3 * σ.nat v + 6) := by
  set S : ℕ → Prop := fun a => a = x ∨ a = t ∨ a = i ∨ a = h
  set σ1 := (σ.setN t (σ.nat c)).tick
  have e1 : Exec ctx (.ncopy t c) σ σ1 := .ncopy _ _ _ ht hc
  have m1 : MOk σ σ1 S (fun _ => False) 1 := MOk.setN (Or.inr (Or.inl rfl))
  obtain ⟨τ, e2, hτ⟩ := forLoop_exec (ctx := ctx) (i := i) (hi := v) (body := .nhalf t t)
    (σ.nat v) (fun j τ => τ.nat i = j ∧ τ.nat v = σ.nat v ∧
      τ.nat t = σ.nat c / 2 ^ j ∧ MOk σ τ S (fun _ => False) (3 * j + 2)) σ1 hi hv hvM
    (by
      refine ⟨by simp, by simp [σ1, hvi, hvt], by simp [σ1, hti], ?_⟩
      exact (m1.trans (MOk.setN (Or.inr (Or.inr (Or.inl rfl))))).mono (fun _ h => h)
        (fun _ h => h) (by omega))
    (fun j τ h => ⟨h.1, h.2.1⟩)
    (by
      intro j hj τ ⟨h1, h2, h3, h4⟩
      refine ⟨_, .nhalf _ _ _ ht ht, by simp [hti.symm, h1], ?_⟩
      refine ⟨by simp, by simp [hvi, hvt, h2], by simp [hti, h3, Nat.div_div_eq_div_mul, pow_succ], ?_⟩
      exact (((h4.trans (MOk.tick' τ S _)).trans (MOk.setN (Or.inr (Or.inl rfl)))).trans
        (MOk.setN (S := S) (RS := fun _ => False) (Or.inr (Or.inr (Or.inl rfl))))).mono
        (fun _ h => h) (fun _ h => h) (by omega))
  obtain ⟨h1, h2, h3, h4⟩ := hτ
  set q := σ.nat c / 2 ^ σ.nat v
  have hqM : q / 2 + q / 2 ≤ ctx.M := by
    have : q ≤ σ.nat c := Nat.div_le_self _ _
    omega
  set τ1 := (τ.tick.setN h (τ.tick.nat t / 2)).tick
  have e3 : Exec ctx (.nhalf h t) τ.tick τ1 := .nhalf _ _ _ hh ht
  have hτ1t : τ1.nat t = q := by simp [τ1, hth, h3, q]
  have hτ1h : τ1.nat h = q / 2 := by simp [τ1, h3, q]
  set τ2 := (τ1.setN h (τ1.nat h + τ1.nat h)).tick
  have e4 : Exec ctx (.nadd h h h) τ1 τ2 := .nadd _ _ _ _ hh hh hh (by rw [hτ1h]; exact hqM)
  set τ3 := (τ2.setN x (τ2.nat t - τ2.nat h)).tick
  have e5 : Exec ctx (.nsub x t h) τ2 τ3 := .nsub _ _ _ _ hx ht hh
  refine ⟨τ3, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 (.seq _ _ _ _ _ e3 (.seq _ _ _ _ _ e4 e5))), ?_, ?_⟩
  · have : τ3.nat x = q - (q / 2 + q / 2) := by
      simp [τ3, τ2, hth, hτ1t, hτ1h]
    rw [this, Nat.testBit_eq_decide_div_mod_eq]
    change _ = if decide (q % 2 = 1) = true then 1 else 0
    rcases Nat.mod_two_eq_zero_or_one q with hm | hm <;> simp [hm] <;> omega
  · exact ((((h4.trans (MOk.tick' τ S _)).trans (MOk.setN (Or.inr (Or.inr (Or.inr rfl))))).trans
      (MOk.setN (Or.inr (Or.inr (Or.inr rfl))))).trans (MOk.setN (Or.inl rfl))).mono
      (fun _ h => h) (fun _ h => h) (by omega)
def pc (n c : ℕ) : ℕ := ∑ v ∈ Finset.range n, if c.testBit v then 1 else 0
theorem pc_le (n c : ℕ) : pc n c ≤ n := by
  unfold pc
  calc (∑ v ∈ Finset.range n, if c.testBit v then 1 else 0) ≤ ∑ v ∈ Finset.range n, 1 :=
        Finset.sum_le_sum (fun v _ => by split_ifs <;> omega)
    _ = n := by simp
def popS : Stmt :=
  .seq (.nconst 731 0) (forLoop 733 0 (.seq (tbS 737 730 733 734 735 736) (.nadd 731 731 737)))
def popW (a : ℕ) : Prop := 731 ≤ a ∧ a ≤ 737
theorem popS_exec {ctx : Ctx} (σ : HState) (hcM : σ.nat 730 ≤ ctx.M) (hnM : σ.nat 0 ≤ ctx.M) :
    ∃ σ', Exec ctx popS σ σ' ∧ σ'.nat 731 = pc (σ.nat 0) (σ.nat 730) ∧
      MOk σ σ' popW (fun _ => False) ((3 * σ.nat 0 + 9) * σ.nat 0 + 3) := by
  set n := σ.nat 0
  set σ1 := (σ.setN 731 0).tick
  have e1 : Exec ctx (.nconst 731 0) σ σ1 := .nconst _ _ _ (by norm_num) (Nat.zero_le _)
  have m1 : MOk σ σ1 popW (fun _ => False) 1 := MOk.setN (by simp [popW])
  obtain ⟨τ, e2, hτ⟩ := forLoop_exec (ctx := ctx) (i := 733) (hi := 0)
    (body := .seq (tbS 737 730 733 734 735 736) (.nadd 731 731 737))
    n (fun j τ => τ.nat 733 = j ∧ τ.nat 0 = n ∧ τ.nat 730 = σ.nat 730 ∧
      τ.nat 731 = pc j (σ.nat 730) ∧ j ≤ n ∧ MOk σ τ popW (fun _ => False) ((3 * n + 9) * j + 2)) σ1
      (by norm_num) (by norm_num) hnM
    (by
      refine ⟨by simp, by simp [σ1, n], by simp [σ1], by simp [σ1, pc], Nat.zero_le _, ?_⟩
      exact (m1.trans (MOk.setN (by simp [popW]))).mono (fun _ h => h) (fun _ h => h) (by omega))
    (fun j τ h => ⟨h.1, h.2.1⟩)
    (by
      intro j hj τ ⟨k1, k2, k3, k4, k5, k6⟩
      obtain ⟨τ1, et, hb1, mt⟩ := tbS_exec (ctx := ctx) 737 730 733 734 735 736 τ.tick
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [k3, hcM]) (by simp [k1]; omega)
      have fr : ∀ a, a < 733 ∨ 737 < a → τ1.nat a = τ.nat a := fun a ha => by
        rw [mt.1 a (by omega)]; rfl
      have hx1 : τ1.nat 731 = pc j (σ.nat 730) := by rw [fr 731 (by omega)]; exact k4
      have hc1 : τ1.nat 730 = σ.nat 730 := by rw [fr 730 (by omega)]; exact k3
      have hn1 : τ1.nat 0 = n := by rw [fr 0 (by omega)]; exact k2
      have hbv : τ1.nat 737 ≤ 1 := by rw [hb1]; split_ifs <;> omega
      have hvvv : τ1.nat 733 = j := by
        rw [mt.1 733 (by simp)]; simpa using k1
      have hxb : τ1.nat 731 + τ1.nat 737 ≤ ctx.M := by
        have := pc_le j (σ.nat 730); rw [hx1]; omega
      refine ⟨_, .seq _ _ _ _ _ et (.nadd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) hxb),
        by simp [hvvv], ?_⟩
      refine ⟨by simp, by simp [hn1], by simp [hc1], ?_, by omega, ?_⟩
      · simp only [tick_nat, setN_nat, if_neg (show (731:ℕ) ≠ 733 by norm_num), if_pos rfl]
        rw [hx1, hb1]; simp only [tick_nat, k3, k1]; unfold pc; rw [Finset.sum_range_succ]; simp only [if_true]
      · have m2 := (k6.trans (MOk.tick' τ popW _)).trans
          (mt.mono (S' := popW) (fun a ha => by simp [popW]; omega) (fun _ h => h) (le_refl _))
        refine ((m2.trans (MOk.setN (by simp [popW]))).trans (MOk.setN (S := popW)
          (RS := fun _ => False) (by simp [popW]))).mono (fun _ h => h) (fun _ h => h) ?_
        have : τ.tick.nat 733 = j := by simpa using k1
        rw [this]
        have : j + 1 ≤ n := hj
        nlinarith)
  refine ⟨τ.tick, .seq _ _ _ _ _ e1 e2, by simp [hτ.2.2.2.1], ?_⟩
  exact (hτ.2.2.2.2.2.trans (MOk.tick' τ popW _)).mono (fun _ h => h) (fun _ h => h) (by omega)
def adjS (x i j : ℕ) : Stmt :=
  .seq (mulS 740 i 0 741) (.seq (.nadd 740 740 j) (.seq (.naddi 740 740 1) (.nin x 740)))
theorem adjS_exec {ctx : Ctx} (x i j : ℕ) (σ : HState) (hx : x < 1000) (hi : i < 1000)
    (hj : j < 1000) (hi1 : i ≠ 740) (hi2 : i ≠ 741) (hj1 : j ≠ 740) (hj2 : j ≠ 741)
    (hM : σ.nat i * σ.nat 0 + σ.nat j + 1 ≤ ctx.M) (hnM : σ.nat 0 ≤ ctx.M)
    (hval : ∀ q, ctx.I.naturals.getD q 0 ≤ ctx.M) :
    ∃ σ', Exec ctx (adjS x i j) σ σ' ∧
      σ'.nat x = ctx.I.naturals.getD (σ.nat i * σ.nat 0 + σ.nat j + 1) 0 ∧
      MOk σ σ' (fun a => a = x ∨ a = 740 ∨ a = 741) (fun _ => False) (3 * σ.nat 0 + 6) := by
  obtain ⟨σ1, e1, h1, m1⟩ := mulS_exec (ctx := ctx) 740 i 0 741 σ (by norm_num) hi (by norm_num)
    (by norm_num) (Ne.symm hi1) (by norm_num) (by norm_num) hi2 (by norm_num)
    (le_trans (by omega) hM) hnM
  have hj' : σ1.nat j = σ.nat j := m1.1 j (by omega)
  have e2 : Exec ctx (.nadd 740 740 j) σ1 (σ1.setN 740 (σ1.nat 740 + σ1.nat j)).tick :=
    .nadd _ _ _ _ (by norm_num) (by norm_num) hj (by rw [h1, hj']; omega)
  set σ2 := (σ1.setN 740 (σ1.nat 740 + σ1.nat j)).tick
  have h2 : σ2.nat 740 = σ.nat i * σ.nat 0 + σ.nat j := by simp [σ2, h1, hj']
  have e3 : Exec ctx (.naddi 740 740 1) σ2 (σ2.setN 740 (σ2.nat 740 + 1)).tick :=
    .naddi _ _ _ _ (by norm_num) (by norm_num) (by rw [h2]; exact hM)
  set σ3 := (σ2.setN 740 (σ2.nat 740 + 1)).tick
  have h3 : σ3.nat 740 = σ.nat i * σ.nat 0 + σ.nat j + 1 := by simp [σ3, h2]
  have e4 : Exec ctx (.nin x 740) σ3 (σ3.setN x (ctx.I.naturals.getD (σ3.nat 740) 0)).tick :=
    .nin _ _ _ hx (by norm_num) (hval _)
  refine ⟨_, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 (.seq _ _ _ _ _ e3 e4)), by simp [h3], ?_⟩
  exact (((m1.mono (S' := fun a => a = x ∨ a = 740 ∨ a = 741) (fun a ha => by omega)
    (fun _ h => h) (le_refl _)).trans (MOk.setN (by simp))).trans (MOk.setN (by simp))).trans
    (MOk.setN (by simp)) |>.mono (fun _ h => h) (fun _ h => h) (by omega)
def wS (r i j : ℕ) : Stmt :=
  .seq (mulS 742 i 0 743) (.seq (.nadd 742 742 j) (.rin r 742))
theorem wS_exec {ctx : Ctx} (r i j : ℕ) (σ : HState) (hr : r < 1000) (hi : i < 1000)
    (hj : j < 1000) (hi1 : i ≠ 742) (hi2 : i ≠ 743) (hj1 : j ≠ 742) (hj2 : j ≠ 743)
    (hM : σ.nat i * σ.nat 0 + σ.nat j ≤ ctx.M) (hnM : σ.nat 0 ≤ ctx.M) (hW : 1 ≤ ctx.W) :
    ∃ σ', Exec ctx (wS r i j) σ σ' ∧
      σ'.reg r = ctx.I.values.getD (σ.nat i * σ.nat 0 + σ.nat j) 0 ∧ σ'.wt r = 1 ∧
      MOk σ σ' (fun a => a = 742 ∨ a = 743) (fun a => a = r) (3 * σ.nat 0 + 5) := by
  obtain ⟨σ1, e1, h1, m1⟩ := mulS_exec (ctx := ctx) 742 i 0 743 σ (by norm_num) hi (by norm_num)
    (by norm_num) (Ne.symm hi1) (by norm_num) (by norm_num) hi2 (by norm_num)
    (le_trans (by omega) hM) hnM
  have hj' : σ1.nat j = σ.nat j := m1.1 j (by omega)
  have e2 : Exec ctx (.nadd 742 742 j) σ1 (σ1.setN 742 (σ1.nat 742 + σ1.nat j)).tick :=
    .nadd _ _ _ _ (by norm_num) (by norm_num) hj (by rw [h1, hj']; omega)
  set σ2 := (σ1.setN 742 (σ1.nat 742 + σ1.nat j)).tick
  have h2 : σ2.nat 742 = σ.nat i * σ.nat 0 + σ.nat j := by simp [σ2, h1, hj']
  have e3 : Exec ctx (.rin r 742) σ2 (σ2.setR r (ctx.I.values.getD (σ2.nat 742) 0) 1).tick :=
    .rin _ _ _ hr (by norm_num) hW
  refine ⟨_, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 e3), by simp [h2], by simp, ?_⟩
  exact ((m1.mono (RS' := fun a => a = r) (fun a ha => ha) (fun _ h => h.elim) (le_refl _)).trans
    (MOk.setN (by simp))).trans (MOk.setR (by simp)) |>.mono (fun _ h => h) (fun _ h => h)
    (by omega)
def wv (I : RAM.Input ℝ) (n a b : ℕ) : ℝ := I.values.getD (a * n + b) 0
def costL (I : RAM.Input ℝ) (n : ℕ) (l : List ℕ) : ℝ :=
  ∑ p ∈ Finset.range (l.length - 1), wv I n (l.getD p 0) (l.getD (p + 1) 0)
theorem getD_map_range (f : ℕ → ℕ) (L p : ℕ) (hp : p < L) :
    ((List.range L).map f).getD p 0 = f p := by
  simp [List.getD_eq_getElem?_getD, hp]
def costArr (A : ℕ) : Stmt :=
  .seq (.rzero 710) (.seq (.nsubi 782 781 1)
    (forLoop 783 782 (.seq (.nadd 784 780 783) (.seq (.nget 785 A 784) (.seq (.naddi 784 784 1)
      (.seq (.nget 786 A 784) (.seq (wS 711 785 786) (.radd 710 710 711))))))))
def costW (a : ℕ) : Prop := (782 ≤ a ∧ a ≤ 786) ∨ a = 742 ∨ a = 743
def costRW (a : ℕ) : Prop := a = 710 ∨ a = 711
theorem MOk.arr {σ τ : HState} {S RS : ℕ → Prop} {c : ℕ} (h : MOk σ τ S RS c)
    (hS : ∀ a, 1024 ≤ a → ¬ S a) (A i : ℕ) : τ.arr A i = σ.arr A i := by
  simp only [arr_def]; exact h.1 _ (hS _ (by unfold arrAddr; omega))
set_option maxHeartbeats 1000000 in
theorem costArr_exec {ctx : Ctx} (A : ℕ) (hA : A < 64) (σ : HState) (n : ℕ) (hn : σ.nat 0 = n)
    (hent : ∀ p < σ.nat 781, σ.arr A (σ.nat 780 + p) < n)
    (hBM : σ.nat 780 + σ.nat 781 ≤ ctx.M) (hnn : n * n ≤ ctx.M) (hLW : σ.nat 781 ≤ ctx.W)
    (hW : 1 ≤ ctx.W) (h1M : 1 ≤ ctx.M) :
    ∃ σ', Exec ctx (costArr A) σ σ' ∧
      σ'.reg 710 = costL ctx.I n ((List.range (σ.nat 781)).map (fun p => σ.arr A (σ.nat 780 + p))) ∧
      σ'.wt 710 = σ.nat 781 - 1 ∧
      MOk σ σ' costW costRW ((3 * n + 12) * (σ.nat 781 - 1) + 4) := by
  set L := σ.nat 781
  set B0 := σ.nat 780
  set l := (List.range L).map (fun p => σ.arr A (B0 + p))
  have hl : l.length = L := by simp [l]
  have hlget : ∀ p < L, l.getD p 0 = σ.arr A (B0 + p) := fun p hp => getD_map_range _ _ _ hp
  have hS : ∀ a, 1024 ≤ a → ¬ costW a := fun a ha => by simp [costW]; omega
  set σ1 := (σ.setR 710 0 0).tick
  have e1 : Exec ctx (.rzero 710) σ σ1 := .rzero _ _ (by norm_num)
  set σ2 := (σ1.setN 782 (σ1.nat 781 - 1)).tick
  have e2 : Exec ctx (.nsubi 782 781 1) σ1 σ2 := .nsubi _ _ _ _ (by norm_num) (by norm_num) h1M
  have m2 : MOk σ σ2 costW costRW 2 :=
    (MOk.setR (by simp [costRW])).trans (MOk.setN (by simp [costW]))
  obtain ⟨τ, e3, hτ⟩ := forLoop_exec (ctx := ctx) (i := 783) (hi := 782)
    (body := .seq (.nadd 784 780 783) (.seq (.nget 785 A 784) (.seq (.naddi 784 784 1)
      (.seq (.nget 786 A 784) (.seq (wS 711 785 786) (.radd 710 710 711))))))
    (L - 1) (fun j τ => τ.nat 783 = j ∧ τ.nat 782 = L - 1 ∧ j ≤ L - 1 ∧
      τ.reg 710 = ∑ p ∈ Finset.range j, wv ctx.I n (l.getD p 0) (l.getD (p + 1) 0) ∧
      τ.wt 710 = j ∧ MOk σ τ costW costRW ((3 * n + 12) * j + 3)) σ2 (by norm_num) (by norm_num)
      (by omega)
    (by
      refine ⟨by simp, by simp [σ2, σ1, L], Nat.zero_le _, by simp [σ2, σ1], by simp [σ2, σ1], ?_⟩
      exact (m2.trans (MOk.setN (by simp [costW]))).mono (fun _ h => h) (fun _ h => h) (by omega))
    (fun j τ h => ⟨h.1, h.2.1⟩)
    (by
      intro j hj τ ⟨k1, k2, k3, k4, k5, k6⟩
      have hjL : j + 1 < L := by omega
      have hjL' : j < L := by omega
      have f780 : τ.nat 780 = B0 := k6.1 780 (by simp [costW])
      have f0 : τ.nat 0 = n := (k6.1 0 (by simp [costW])).trans hn
      have farr : ∀ i, τ.arr A i = σ.arr A i := k6.arr hS A
      set τ1 := (τ.tick.setN 784 (τ.tick.nat 780 + τ.tick.nat 783)).tick
      have g1 : Exec ctx (.nadd 784 780 783) τ.tick τ1 :=
        .nadd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by simp [f780, k1]; omega)
      have t1 : τ1.nat 784 = B0 + j := by simp [τ1, f780, k1]
      set τ2 := (τ1.setN 785 (τ1.arr A (τ1.nat 784))).tick
      have g2 : Exec ctx (.nget 785 A 784) τ1 τ2 := .nget _ _ _ _ (by norm_num) hA (by norm_num)
      have t2 : τ2.nat 785 = σ.arr A (B0 + j) := by
        simp only [τ2, tick_nat, setN_nat, if_pos rfl, t1]
        simp only [τ1, arr_def, tick_nat, setN_nat]
        rw [if_neg (arrAddr_ne_var (by norm_num))]; exact farr _
      set τ3 := (τ2.setN 784 (τ2.nat 784 + 1)).tick
      have t2' : τ2.nat 784 = B0 + j := by simp [τ2, t1]
      have g3 : Exec ctx (.naddi 784 784 1) τ2 τ3 :=
        .naddi _ _ _ _ (by norm_num) (by norm_num) (by rw [t2']; omega)
      have t3 : τ3.nat 784 = B0 + j + 1 := by simp [τ3, t2']
      set τ4 := (τ3.setN 786 (τ3.arr A (τ3.nat 784))).tick
      have g4 : Exec ctx (.nget 786 A 784) τ3 τ4 := .nget _ _ _ _ (by norm_num) hA (by norm_num)
      have t4 : τ4.nat 786 = σ.arr A (B0 + j + 1) := by
        simp only [τ4, tick_nat, setN_nat, if_pos rfl, t3]
        simp only [τ3, τ2, τ1, arr_def, tick_nat, setN_nat]
        rw [if_neg (arrAddr_ne_var (by norm_num)), if_neg (arrAddr_ne_var (by norm_num)),
          if_neg (arrAddr_ne_var (by norm_num))]; exact farr _
      have t4' : τ4.nat 785 = σ.arr A (B0 + j) := by simp [τ4, τ3, t2]
      have t40 : τ4.nat 0 = n := by simp [τ4, τ3, τ2, τ1, f0]
      have ha : σ.arr A (B0 + j) < n := hent j (by omega)
      have hb : σ.arr A (B0 + j + 1) < n := by
        have := hent (j + 1) (by omega); simpa [Nat.add_assoc] using this
      obtain ⟨τ5, g5, r5, w5, m5⟩ := wS_exec (ctx := ctx) 711 785 786 τ4 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by rw [t4, t4', t40]; nlinarith) (by rw [t40]; nlinarith) hW
      have r710 : τ5.reg 710 = τ.reg 710 := by
        rw [(m5.2.1 710 (by simp)).1]; simp [τ4, τ3, τ2, τ1]
      have w710 : τ5.wt 710 = j := by
        rw [(m5.2.1 710 (by simp)).2]; simp [τ4, τ3, τ2, τ1, k5]
      have g6 : Exec ctx (.radd 710 710 711) τ5
          (τ5.setR 710 (τ5.reg 710 + τ5.reg 711) (τ5.wt 710 + τ5.wt 711)).tick :=
        .radd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by rw [w710, w5]; omega)
      refine ⟨_, .seq _ _ _ _ _ g1 (.seq _ _ _ _ _ g2 (.seq _ _ _ _ _ g3 (.seq _ _ _ _ _ g4
        (.seq _ _ _ _ _ g5 g6)))), ?_, ?_⟩
      · simp only [tick_nat, setR_nat]
        rw [m5.1 783 (by simp [costW])]; simp [τ4, τ3, τ2, τ1, k1]
      refine ⟨by simp, ?_, by omega, ?_, ?_, ?_⟩
      · simp only [tick_nat, setN_nat, setR_nat, if_neg (show (782:ℕ) ≠ 783 by norm_num)]
        rw [m5.1 782 (by simp [costW])]; simp [τ4, τ3, τ2, τ1, k2]
      · simp only [tick_reg, setN_reg, setR_reg, if_pos rfl]
        rw [r710, r5, k4, Finset.sum_range_succ, t4, t4', t40]
        congr 1
        unfold wv
        rw [hlget j hjL', hlget (j + 1) hjL, Nat.add_assoc]; exact if_pos trivial
      · simp [w710, w5]
      · have ma : MOk σ τ1 costW costRW ((3*n+12)*j+3+1+1) :=
          (k6.trans (MOk.tick' τ costW costRW)).trans (MOk.setN (by simp [costW]))
        have mb : MOk σ τ4 costW costRW ((3*n+12)*j+3+1+1+1+1+1) :=
          ((ma.trans (MOk.setN (by simp [costW]))).trans (MOk.setN (by simp [costW]))).trans
            (MOk.setN (by simp [costW]))
        have m5' : MOk τ4 τ5 costW costRW (3*n+5) :=
          m5.mono (fun a ha => by simp [costW]; omega) (fun a ha => by simp [costRW, ha])
            (by rw [t40])
        have mc := (mb.trans m5').trans (MOk.setR (σ := τ5) (x := 710)
          (v := τ5.reg 710 + τ5.reg 711) (w := τ5.wt 710 + τ5.wt 711) (by simp [costRW]))
        exact (mc.trans (MOk.setN (by simp [costW]))).mono (fun _ h => h) (fun _ h => h)
          (by rw [Nat.mul_succ]; omega))
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hτ
  refine ⟨τ.tick, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 e3), ?_, by simp [k5], ?_⟩
  · simp [k4, costL, hl]
  · exact (k6.trans (MOk.tick' τ costW costRW)).mono (fun _ h => h) (fun _ h => h) (by omega)
end PTSP.P5

end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact
open scoped Classical
def nAdj {n : ℕ} (G : SimpleGraph (Fin n)) (a b : ℕ) : Prop :=
  ∃ (ha : a < n) (hb : b < n), G.Adj ⟨a, ha⟩ ⟨b, hb⟩
def Chn {n : ℕ} (G : SimpleGraph (Fin n)) (l : List ℕ) : Prop :=
  ∀ i, i + 1 < l.length → nAdj G (l.getD i 0) (l.getD (i + 1) 0)
def codeL (l : List ℕ) : ℕ := ∑ x ∈ l.toFinset, 2 ^ x
def GoodP {n : ℕ} (G : SimpleGraph (Fin n)) (s c v : ℕ) (P : List ℕ) : Prop :=
  P.head? = some s ∧ P.getLast? = some v ∧ P.Nodup ∧ (∀ x ∈ P, x < n) ∧ Chn G P ∧ codeL P = c
theorem testBit_codeL (l : List ℕ) (x : ℕ) : (codeL l).testBit x = true ↔ x ∈ l := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset]
  unfold codeL
  rw [Finset.toFinset_bitIndices_sum_two_pow, List.mem_toFinset]
theorem codeL_toFinset {a b : List ℕ} (h : codeL a = codeL b) : a.toFinset = b.toFinset := by
  have := congrArg (fun c => c.bitIndices.toFinset) h
  simpa [codeL] using this
theorem codeL_congr {a b : List ℕ} (h : a.toFinset = b.toFinset) : codeL a = codeL b := by
  unfold codeL; rw [h]
theorem codeL_snoc {l : List ℕ} {x : ℕ} (hx : x ∉ l) : codeL (l ++ [x]) = codeL l + 2 ^ x := by
  unfold codeL
  have : (l ++ [x]).toFinset = insert x l.toFinset := by ext; simp [or_comm]
  rw [this, Finset.sum_insert (by simpa using hx), add_comm]
theorem codeL_single (s : ℕ) : codeL [s] = 2 ^ s := by simp [codeL]
theorem sum_pow_two_range (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
theorem codeL_le {l : List ℕ} {n : ℕ} (h : ∀ x ∈ l, x < n) : codeL l + 1 ≤ 2 ^ n := by
  have : codeL l ≤ ∑ i ∈ Finset.range n, 2 ^ i := by
    unfold codeL
    exact Finset.sum_le_sum_of_subset (fun x hx => by
      rw [List.mem_toFinset] at hx; exact Finset.mem_range.2 (h x hx))
  have := sum_pow_two_range n; omega
theorem codeL_range (n : ℕ) : codeL (List.range n) + 1 = 2 ^ n := by
  rw [← sum_pow_two_range n]; unfold codeL; congr 2; ext; simp
theorem lt_of_testBit {c x n : ℕ} (hc : c < 2 ^ n) (h : c.testBit x = true) : x < n := by
  by_contra hx
  have : c < 2 ^ x := lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [Nat.testBit_eq_false_of_lt this] at h; exact absurd h (by simp)
theorem getD_last {P : List ℕ} {v : ℕ} (h : P.getLast? = some v) :
    P.getD (P.length - 1) 0 = v := by
  rw [List.getLast?_eq_getElem?] at h
  rw [List.getD_eq_getElem?_getD, h]; rfl
theorem getD_head {P : List ℕ} {s : ℕ} (h : P.head? = some s) : P.getD 0 0 = s := by
  rw [List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, h]; rfl
theorem getD_append_l (P B : List ℕ) (i : ℕ) (h : i < P.length) :
    (P ++ B).getD i 0 = P.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_append_r (P B : List ℕ) (i : ℕ) (h : P.length ≤ i) :
    (P ++ B).getD i 0 = B.getD (i - P.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]
theorem ne_nil_of_last {P : List ℕ} {v : ℕ} (h : P.getLast? = some v) : P ≠ [] := by
  rintro rfl; simp at h
theorem length_pos_of_last {P : List ℕ} {v : ℕ} (h : P.getLast? = some v) : 0 < P.length :=
  List.length_pos_of_ne_nil (ne_nil_of_last h)
theorem getD_append_last (P B : List ℕ) {u : ℕ} (hP : P.getLast? = some u) (x : ℕ) :
    (P ++ B).getD (P.length - 1 + x) 0 = (u :: B).getD x 0 := by
  have hl := length_pos_of_last hP
  rcases x with _ | y
  · rw [Nat.add_zero, getD_append_l _ _ _ (by omega), getD_last hP]; rfl
  · rw [getD_append_r _ _ _ (by omega)]
    rw [show P.length - 1 + (y + 1) - P.length = y by omega]; rfl
theorem costL_append (I : RAM.Input ℝ) (n : ℕ) (P B : List ℕ) {u : ℕ} (hP : P.getLast? = some u) :
    costL I n (P ++ B) = costL I n P + costL I n (u :: B) := by
  have hl := length_pos_of_last hP
  unfold costL
  have e1 : (P ++ B).length - 1 = (P.length - 1) + B.length := by simp; omega
  rw [e1, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp; rw [Finset.mem_range] at hp
    rw [getD_append_l _ _ _ (by omega), getD_append_l _ _ _ (by omega)]
  · simp only [List.length_cons, Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro p hp
    rw [getD_append_last P B hP, show P.length - 1 + p + 1 = P.length - 1 + (p + 1) by omega,
      getD_append_last P B hP]
theorem costL_single (I : RAM.Input ℝ) (n s : ℕ) : costL I n [s] = 0 := by simp [costL]
theorem GoodP_single {n : ℕ} (G : SimpleGraph (Fin n)) {s : ℕ} (hs : s < n) :
    GoodP G s (2 ^ s) s [s] := by
  refine ⟨rfl, rfl, List.nodup_singleton _, by simpa using hs, ?_, codeL_single s⟩
  intro i hi; simp at hi
theorem GoodP_len {n : ℕ} {G : SimpleGraph (Fin n)} {s c v : ℕ} {P : List ℕ}
    (h : GoodP G s c v P) : P.length ≤ n := by
  rw [← List.toFinset_card_of_nodup h.2.2.1]
  calc P.toFinset.card ≤ (Finset.range n).card :=
        Finset.card_le_card (fun x hx => Finset.mem_range.2 (h.2.2.2.1 x (List.mem_toFinset.1 hx)))
    _ = n := Finset.card_range n
theorem GoodP_snoc {n : ℕ} {G : SimpleGraph (Fin n)} {s c v x : ℕ} {P : List ℕ}
    (h : GoodP G s c v P) (hb : c.testBit x = false) (ha : nAdj G v x) :
    GoodP G s (c + 2 ^ x) x (P ++ [x]) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hne := ne_nil_of_last h2
  have hl := length_pos_of_last h2
  have hxP : x ∉ P := by
    intro hm; rw [← testBit_codeL, h6] at hm; rw [hb] at hm; exact absurd hm (by simp)
  refine ⟨?_, by simp, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_append, h1]; rfl
  · rw [List.nodup_append]; refine ⟨h3, List.nodup_singleton _, ?_⟩
    intro a' ha' b' hb' hab; simp at hb'; subst hb'; subst hab; exact hxP ha'
  · intro y hy; rw [List.mem_append] at hy
    rcases hy with hy | hy
    · exact h4 y hy
    · simp at hy; subst hy; exact ha.2.1
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hi2 : i + 1 < P.length
    · rw [getD_append_l _ _ _ (by omega), getD_append_l _ _ _ hi2]; exact h5 i hi2
    · have hi3 : i = P.length - 1 := by omega
      rw [getD_append_l _ _ _ (by omega), getD_append_r _ _ _ (by omega), hi3, getD_last h2,
        show P.length - 1 + 1 - P.length = 0 by omega]
      exact ha
  · rw [codeL_snoc hxP, h6]
inductive PA {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) (mk : ℕ → ℕ) : ℕ → List ℕ → Prop
  | base (r : ℕ) : PA G s mk r [s]
  | step (r : ℕ) (P B : List ℕ) : PA G s mk r P → 1 ≤ B.length → B.length ≤ 3 →
      (P ++ B).Nodup → (∀ x ∈ B, x < n) → Chn G (P ++ B) → mk (codeL (P ++ B)) = 1 →
      PA G s mk (r + 1) (P ++ B)
theorem PA.mono {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} {mk : ℕ → ℕ} {r : ℕ} {P : List ℕ}
    (h : PA G s mk r P) : PA G s mk (r + 1) P := by
  induction h with
  | base r => exact .base _
  | step r P B _ h1 h2 h3 h4 h5 h6 ih => exact .step _ _ _ ih h1 h2 h3 h4 h5 h6
theorem PA.mono' {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} {mk : ℕ → ℕ} {r r' : ℕ} {P : List ℕ}
    (h : PA G s mk r P) (hr : r ≤ r') : PA G s mk r' P := by
  induction hr with
  | refl => exact h
  | step _ ih => exact ih.mono
theorem PA.zero {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} {mk : ℕ → ℕ} {P : List ℕ}
    (h : PA G s mk 0 P) : P = [s] := by
  cases h; rfl
theorem PA.good {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} {mk : ℕ → ℕ} {r : ℕ} {P : List ℕ}
    (hs : s < n) (h : PA G s mk r P) : ∃ v, GoodP G s (codeL P) v P := by
  induction h with
  | base r => exact ⟨s, by simpa [codeL_single] using GoodP_single G hs⟩
  | step r P B _ h1 h2 h3 h4 h5 h6 ih =>
    obtain ⟨v, g1, g2, g3, g4, g5, g6⟩ := ih
    have hB : B ≠ [] := by rintro rfl; simp at h1
    have hy := List.getLast?_eq_getLast (l := P ++ B) (by simp [hB])
    refine ⟨_, ?_, hy, h3, ?_, h5, rfl⟩
    · rw [List.head?_append, g1]; rfl
    · intro x hx; rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact g4 x hx
      · exact h4 x hx
end PTSP.P5

end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact
open scoped Classical
theorem code_eq_codeL {n : ℕ} (l : List (Fin n)) : code l.toFinset = codeL (l.map Fin.val) := by
  unfold code codeL
  rw [show (l.map Fin.val).toFinset = l.toFinset.image Fin.val by ext; simp,
    Finset.sum_image (fun a _ b _ h => Fin.ext h)]
theorem code_eq_sum {n : ℕ} (U : Finset (Fin n)) : code U = ∑ x ∈ U.image Fin.val, 2 ^ x := by
  unfold code; rw [Finset.sum_image (fun a _ b _ h => Fin.ext h)]
theorem code_inj {n : ℕ} {U V : Finset (Fin n)} (h : code U = code V) : U = V := by
  rw [code_eq_sum, code_eq_sum] at h
  have := congrArg (fun c => c.bitIndices.toFinset) h
  simp only [Finset.toFinset_bitIndices_sum_two_pow] at this
  exact Finset.image_injective (fun a b h => Fin.ext h) this
theorem getD_map_val {n : ℕ} (xs : List (Fin n)) (i : ℕ) (h : i < xs.length) :
    (xs.map Fin.val).getD i 0 = (xs[i]).val := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]
theorem getD_take (l : List ℕ) (k i : ℕ) (h : i < k) : (l.take k).getD i 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos h]
theorem Chn_take {n : ℕ} {G : SimpleGraph (Fin n)} {l : List ℕ} (h : Chn G l) (k : ℕ) :
    Chn G (l.take k) := by
  intro i hi
  simp only [List.length_take] at hi
  rw [getD_take _ _ _ (by omega), getD_take _ _ _ (by omega)]
  exact h i (by omega)
theorem nAdj_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n} (h : G.Adj a b) :
    nAdj G a.val b.val := ⟨a.2, b.2, by simpa using h⟩
theorem adj_of_nAdj {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n} (h : nAdj G a.val b.val) :
    G.Adj a b := by obtain ⟨_, _, h⟩ := h; simpa using h
theorem Chn_map_iff {n : ℕ} {G : SimpleGraph (Fin n)} (xs : List (Fin n)) :
    Chn G (xs.map Fin.val) ↔ ∀ i (h : i + 1 < xs.length), G.Adj xs[i] xs[i + 1] := by
  constructor
  · intro hc i h
    have := hc i (by simpa using h)
    rw [getD_map_val _ _ (by omega), getD_map_val _ _ h] at this
    exact adj_of_nAdj this
  · intro hc i h
    simp only [List.length_map] at h
    rw [getD_map_val _ _ (by omega), getD_map_val _ _ h]
    exact nAdj_of_adj (hc i h)
theorem length_le_sum (bl : List ℕ) (h : ∀ b ∈ bl, 1 ≤ b) : bl.length ≤ bl.sum := by
  induction bl with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.sum_cons]
    have := h a (by simp); have := ih (fun b hb => h b (by simp [hb])); omega
theorem sum_take_succ (bl : List ℕ) (j : ℕ) (h : j < bl.length) :
    (bl.take (j + 1)).sum = (bl.take j).sum + bl[j] := by
  rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem h]; simp
theorem sum_take_le (bl : List ℕ) (j : ℕ) : (bl.take j).sum ≤ bl.sum := by
  have := List.sum_take_add_sum_drop bl j; omega
section cyc
variable {V : Type} [DecidableEq V]
theorem modlt' {i n : ℕ} (h : i < n) : (i + 1) % n < n := Nat.mod_lt _ (by omega)
def cE (xs : List V) (i : Fin xs.length) : Sym2 V :=
  s(xs[i], xs[(i.1 + 1) % xs.length]'(modlt' i.2))
theorem cycleEdges_eq (xs : List V) :
    cycleEdges xs = (Finset.univ : Finset (Fin xs.length)).image (cE xs) := by
  have hrot : xs.drop 1 ++ xs.take 1 = xs.rotate 1 := by
    rcases xs with _ | ⟨a, l⟩
    · simp
    · exact (List.rotate_eq_drop_append_take (by simp)).symm
  unfold cycleEdges
  rw [hrot]
  ext e
  simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hi' : i < xs.length := by simpa using hi
    refine ⟨⟨i, hi'⟩, ?_⟩
    simp [cE, List.getElem_zip, List.getElem_rotate]
  · rintro ⟨i, rfl⟩
    refine ⟨(xs[i], xs[(i.1 + 1) % xs.length]'(modlt' i.2)), ?_, rfl⟩
    have : i.1 < (xs.zip (xs.rotate 1)).length := by simp
    have h := List.getElem_mem this
    simpa [List.getElem_zip, List.getElem_rotate] using h
theorem cE_inj (xs : List V) (hnd : xs.Nodup) (h3 : 3 ≤ xs.length) :
    Function.Injective (cE xs) := by
  intro i j hij
  simp only [cE, Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext ((hnd.getElem_inj_iff).1 h1)
  · have e1 := (hnd.getElem_inj_iff).1 h1
    have e2 := (hnd.getElem_inj_iff).1 h2
    exfalso
    have hi := i.2; have hj := j.2
    rcases Nat.lt_or_ge (i.1 + 1) xs.length with a | a <;>
    rcases Nat.lt_or_ge (j.1 + 1) xs.length with b | b
    · rw [Nat.mod_eq_of_lt b] at e1; rw [Nat.mod_eq_of_lt a] at e2; omega
    · have : j.1 + 1 = xs.length := by omega
      rw [this, Nat.mod_self] at e1; rw [Nat.mod_eq_of_lt a] at e2; omega
    · have : i.1 + 1 = xs.length := by omega
      rw [this, Nat.mod_self] at e2; rw [Nat.mod_eq_of_lt b] at e1; omega
    · have h1' : i.1 + 1 = xs.length := by omega
      rw [h1', Nat.mod_self] at e2; omega
theorem cE_mem (xs : List V) (i : Fin xs.length) : cE xs i ∈ cycleEdges xs := by
  rw [cycleEdges_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
end cyc
theorem getElem?_flatten_uniform {α : Type} (L : List (List α)) (n : ℕ)
    (h : ∀ l ∈ L, l.length = n) (i j : ℕ) (hj : j < n) :
    L.flatten[i * n + j]? = (L[i]?).bind (fun l => l[j]?) := by
  induction L generalizing i with
  | nil => simp
  | cons l L ih =>
    have hl : l.length = n := h l (by simp)
    rcases i with _ | i
    · simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem?_cons_zero,
        Option.bind_some]
      rw [List.getElem?_append_left (by omega)]
    · simp only [List.flatten_cons, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by rw [hl]; nlinarith)]
      have : (i + 1) * n + j - l.length = i * n + j := by rw [hl]; ring_nf; omega
      rw [this]
      exact ih (fun l' hl' => h l' (by simp [hl'])) i
theorem matrix_getD {α : Type} (n : ℕ) (f : Fin n → Fin n → α) (d : α) (i j : Fin n) :
    ((List.finRange n).flatMap (fun a => (List.finRange n).map (f a))).getD (i * n + j) d
      = f i j := by
  rw [List.getD_eq_getElem?_getD, List.flatMap_def,
    getElem?_flatten_uniform _ n (by simp) i j j.isLt]
  simp
theorem gi_nat {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (a b : ℕ)
    (ha : a < n) (hb : b < n) :
    (graphInput G w).naturals.getD (a * n + b + 1) 0 = if nAdj G a b then 1 else 0 := by
  simp only [graphInput]
  rw [List.getD_cons_succ]
  have := matrix_getD n (fun i j => if G.Adj i j then 1 else 0) 0 ⟨a, ha⟩ ⟨b, hb⟩
  simp only at this
  rw [this]
  congr 1
  apply propext; constructor
  · intro h; exact ⟨ha, hb, h⟩
  · rintro ⟨_, _, h⟩; exact h
theorem gi_val {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (a b : Fin n) :
    wv (graphInput G w) n a.val b.val = if G.Adj a b then w s(a, b) else 0 := by
  unfold wv; simp only [graphInput]; rw [matrix_getD]
theorem gi_val_adj {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) {a b : Fin n}
    (h : G.Adj a b) : wv (graphInput G w) n a.val b.val = w s(a, b) := by
  rw [gi_val, if_pos h]
theorem gi_nat_le {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (q : ℕ) :
    (graphInput G w).naturals.getD q 0 ≤ n + 1 := by
  rw [List.getD_eq_getElem?_getD]
  cases hq : (graphInput G w).naturals[q]? with
  | none => simp
  | some a =>
    have hm := List.mem_of_getElem? hq
    simp only [graphInput, List.mem_cons, List.mem_flatMap, List.mem_map] at hm
    simp only [Option.getD_some]
    rcases hm with h | ⟨i, _, j, _, rfl⟩
    · omega
    · split_ifs <;> omega
theorem tourCost_eq {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (xs : List (Fin n))
    (hnd : xs.Nodup) (h3 : 3 ≤ xs.length)
    (hadj : ∀ i (h : i + 1 < xs.length), G.Adj xs[i] xs[i + 1])
    (hcl : G.Adj (xs[xs.length - 1]'(by omega)) (xs[0]'(by omega))) :
    tourCost w (cycleEdges xs) = costL (graphInput G w) n (xs.map Fin.val) +
      wv (graphInput G w) n (xs[xs.length - 1]'(by omega)).val (xs[0]'(by omega)).val := by
  unfold tourCost
  rw [cycleEdges_eq, Finset.sum_image (fun a _ b _ h => cE_inj xs hnd h3 h)]
  have key : ∀ f : Fin xs.length → ℝ, ∑ i, f i = ∑ i ∈ Finset.range xs.length,
      (if h : i < xs.length then f ⟨i, h⟩ else 0) := by
    intro f; rw [← Fin.sum_univ_eq_sum_range]; congr 1; ext i; rw [dif_pos i.2]
  rw [key]
  obtain ⟨L1, hL1⟩ : ∃ L1, xs.length = L1 + 1 := ⟨xs.length - 1, by omega⟩
  rw [show Finset.range xs.length = Finset.range (L1 + 1) by rw [hL1], Finset.sum_range_succ]
  unfold costL
  rw [show (xs.map Fin.val).length - 1 = L1 by simp [hL1]]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi; rw [Finset.mem_range] at hi
    rw [dif_pos (by omega), getD_map_val _ _ (by omega), getD_map_val _ _ (by omega),
      gi_val_adj G w (hadj i (by omega))]
    have hm : (i + 1) % xs.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [cE, hm]; rfl
  · rw [dif_pos (by omega), gi_val_adj G w hcl]
    have hm : (L1 + 1) % xs.length = 0 := by rw [← hL1, Nat.mod_self]
    have hm2 : L1 = xs.length - 1 := by omega
    simp only [cE, hm]
    subst hm2; rfl
end PTSP.P5

end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact
open scoped Classical
theorem idx_mem_cycleEdges {V : Type} [DecidableEq V] (l : List V) (i : ℕ) (hi : i < l.length) :
    s(l[i], l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) ∈ cycleEdges l :=
  cE_mem l ⟨i, hi⟩
theorem tour_adj {n : ℕ} {G : SimpleGraph (Fin n)} {xs : List (Fin n)} (h : IsTourList G xs) :
    (∀ i (hi : i + 1 < xs.length), G.Adj xs[i] xs[i + 1]) ∧
      G.Adj (xs[xs.length - 1]'(by have := h.1; omega)) (xs[0]'(by have := h.1; omega)) := by
  obtain ⟨h3, hnd, hu, he⟩ := h
  constructor
  · intro i hi
    have := he _ (idx_mem_cycleEdges xs i (by omega))
    simp only [Nat.mod_eq_of_lt hi] at this; exact this
  · have := he _ (idx_mem_cycleEdges xs (xs.length - 1) (by omega))
    simp only [show xs.length - 1 + 1 = xs.length by omega, Nat.mod_self] at this
    exact this
theorem tour_len {n : ℕ} {G : SimpleGraph (Fin n)} {xs : List (Fin n)} (h : IsTourList G xs) :
    xs.length = n := by
  rw [← List.toFinset_card_of_nodup h.2.1, h.2.2.1, Finset.card_univ, Fintype.card_fin]
theorem adm_PA {n : ℕ} {G : SimpleGraph (Fin n)} {F : Finset (Finset (Fin n))} {s : Fin n}
    {mk : ℕ → ℕ} (hF : ∀ U ∈ F, mk (code U) = 1) {xs : List (Fin n)}
    (h : Admissible G F s xs) : PA G s.val mk n (xs.map Fin.val) := by
  obtain ⟨ht, hhead, bl, hb, hsum, hpre⟩ := h
  set L := xs.map Fin.val with hLdef
  have hLlen : L.length = xs.length := by simp [L]
  have hlen := tour_len ht
  have hnd : L.Nodup := ht.2.1.map (fun a b h => Fin.ext h)
  have hch : Chn G L := (Chn_map_iff xs).2 (tour_adj ht).1
  have hlt : ∀ x ∈ L, x < n := by
    intro x hx; simp only [L, List.mem_map] at hx; obtain ⟨a, _, rfl⟩ := hx; exact a.2
  obtain ⟨t, rfl⟩ : ∃ t, xs = s :: t := by
    cases xs with
    | nil => simp at hhead
    | cons a t => simp at hhead; exact ⟨t, by rw [hhead]⟩
  have claim : ∀ j, j ≤ bl.length → PA G s.val mk j (L.take (1 + (bl.take j).sum)) := by
    intro j
    induction j with
    | zero => intro _; simp [L]; exact .base 0
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      set a := 1 + (bl.take j).sum
      set b := bl[j]'(by omega)
      have hbj : 1 ≤ b ∧ b ≤ 3 := hb b (List.getElem_mem _)
      have hab : 1 + (bl.take (j + 1)).sum = a + b := by
        rw [sum_take_succ bl j (by omega)]; simp only [a, b]; omega
      have hle : a + b ≤ L.length := by
        have := sum_take_le bl (j + 1); rw [hLlen]; omega
      rw [hab, List.take_add]
      refine .step j _ _ ih' ?_ ?_ ?_ ?_ ?_ ?_
      · simp; omega
      · simp; omega
      · rw [← List.take_add]; exact hnd.sublist (List.take_sublist _ _)
      · intro x hx; exact hlt x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
      · rw [← List.take_add]; exact Chn_take hch _
      · rw [← List.take_add, hLdef, ← List.map_take, ← code_eq_codeL]
        apply hF
        have := hpre (j + 1) (by omega) (by omega)
        rwa [hab] at this
  have := claim bl.length le_rfl
  rw [List.take_length, hsum, ← hLlen, List.take_length] at this
  refine this.mono' ?_
  have := length_le_sum bl (fun b hb' => (hb b hb').1)
  omega
theorem exists_fin_list {n : ℕ} (P : List ℕ) (h : ∀ x ∈ P, x < n) :
    ∃ xs : List (Fin n), xs.map Fin.val = P := by
  induction P with
  | nil => exact ⟨[], rfl⟩
  | cons a P ih =>
    obtain ⟨xs, hxs⟩ := ih (fun x hx => h x (by simp [hx]))
    exact ⟨⟨a, h a (by simp)⟩ :: xs, by simp [hxs]⟩
theorem final_tour {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) {s v : ℕ}
    {P : List ℕ} (hP : GoodP G s (2 ^ n - 1) v P) (hvs : nAdj G v s) (h3 : 3 ≤ n)
    {xs : List (Fin n)} (hxs : xs.map Fin.val = P) :
    IsTourList G xs ∧ tourCost w (cycleEdges xs) = costL (graphInput G w) n P +
      wv (graphInput G w) n v s := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hP
  have hfin : P.toFinset = (List.range n).toFinset := by
    apply codeL_toFinset; rw [g6]; have := codeL_range n; omega
  have hPlen : P.length = n := by
    rw [← List.toFinset_card_of_nodup g3, hfin, List.toFinset_card_of_nodup List.nodup_range,
      List.length_range]
  have hxlen : xs.length = n := by
    have := congrArg List.length hxs; simp only [List.length_map] at this; omega
  have hnd : xs.Nodup := by rw [← hxs] at g3; exact List.Nodup.of_map _ g3
  have hch : ∀ i (hi : i + 1 < xs.length), G.Adj xs[i] xs[i + 1] := by
    rw [← hxs] at g5; exact (Chn_map_iff xs).1 g5
  have hlast : (xs[xs.length - 1]'(by omega)).val = v := by
    rw [← getD_map_val _ _ (by omega), hxs]
    have := getD_last g2; rwa [hPlen, ← hxlen] at this
  have hfirst : (xs[0]'(by omega)).val = s := by
    rw [← getD_map_val _ _ (by omega), hxs]; exact getD_head g1
  have hcl : G.Adj (xs[xs.length - 1]'(by omega)) (xs[0]'(by omega)) := by
    apply adj_of_nAdj; rw [hlast, hfirst]; exact hvs
  have hcost := tourCost_eq G w xs hnd (by omega) hch hcl
  rw [hlast, hfirst, hxs] at hcost
  refine ⟨⟨by omega, hnd, ?_, ?_⟩, hcost⟩
  · ext i; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    have : i.val ∈ P := by
      rw [← List.mem_toFinset, hfin, List.mem_toFinset, List.mem_range]; exact i.2
    rw [← hxs, List.mem_map] at this
    obtain ⟨y, hy, hyi⟩ := this
    rwa [Fin.ext hyi] at hy
  · intro e he
    rw [cycleEdges_eq, Finset.mem_image] at he
    obtain ⟨i, _, rfl⟩ := he
    simp only [cE, SimpleGraph.mem_edgeSet]
    by_cases hi : i.1 + 1 < xs.length
    · have hm : (i.1 + 1) % xs.length = i.1 + 1 := Nat.mod_eq_of_lt hi
      simp only [hm]; exact hch i.1 hi
    · have hi2 : i.1 = xs.length - 1 := by omega
      have hm : (i.1 + 1) % xs.length = 0 := by rw [show i.1 + 1 = xs.length by omega, Nat.mod_self]
      simp only [hm]
      have : xs[i] = xs[xs.length - 1]'(by omega) := by
        show xs[i.1] = _; simp only [hi2]
      rw [this]; exact hcl
theorem adm_cost {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) {xs : List (Fin n)}
    (h : IsTourList G xs) :
    tourCost w (cycleEdges xs) = costL (graphInput G w) n (xs.map Fin.val) +
      wv (graphInput G w) n (xs[xs.length - 1]'(by have := h.1; omega)).val
        (xs[0]'(by have := h.1; omega)).val :=
  tourCost_eq G w xs h.2.1 h.1 (tour_adj h).1 (tour_adj h).2
theorem cover {n m k : ℕ} [NeZero m] [NeZero k] {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    {ρ : Vertex m k ≃ Fin n} {σ : HState} (h4 : Post4 G w ρ σ) {c : ℕ} (hc : σ.arr 16 c = 1) :
    ∃ i < (famN G w ρ).card, σ.arr 17 i = c := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h4
  have hc2 : c < 2 ^ n := by
    by_contra hh; rw [a3 c (by omega)] at hc; exact absurd hc (by norm_num)
  set U : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => c.testBit v.val)
  have hU : code U = c := by
    rw [code_eq_sum]
    have : U.image Fin.val = c.bitIndices.toFinset := by
      ext x
      simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset, Nat.mem_bitIndices]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, lt_of_testBit hc2 hx⟩, hx, rfl⟩
    rw [this, Finset.sum_toFinset_bitIndices_two_pow]
  have hUF : U ∈ famN G w ρ := (a2 U).1 (by rw [hU]; exact hc)
  set Ls := (List.range (famN G w ρ).card).map (fun i => σ.arr 17 i)
  have hsub : Ls.toFinset ⊆ (famN G w ρ).image code := by
    intro x hx
    simp only [Ls, List.mem_toFinset, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨V, hV, hVe⟩ := a6 i hi
    rw [hVe]; exact Finset.mem_image_of_mem _ hV
  have hcard : ((famN G w ρ).image code).card ≤ Ls.toFinset.card := by
    rw [Finset.card_image_of_injective _ (fun a b h => code_inj h),
      List.toFinset_card_of_nodup a5]
    simp [Ls]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hmem : c ∈ Ls.toFinset := by rw [heq, ← hU]; exact Finset.mem_image_of_mem _ hUF
  simp only [Ls, List.mem_toFinset, List.mem_map, List.mem_range] at hmem
  exact hmem
theorem famN_card_le {n m k : ℕ} [NeZero m] [NeZero k] (G : SimpleGraph (Fin n))
    (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n) : (famN G w ρ).card ≤ 2 ^ n := by
  calc (famN G w ρ).card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ n := by simp
theorem Mb_big (n : ℕ) : (2 ^ n + 1) * (n + 1) ^ 3 ≤ Mb n := by
  unfold Mb
  have h1 : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega
  have h2 : n + 1 ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self).le
  calc (2 ^ n + 1) * (n + 1) ^ 3 ≤ 2 ^ (n + 1) * (2 ^ (n + 1)) ^ 3 :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 3)
    _ = 2 ^ (4 * n + 4) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ 2 ^ (8 * (n + 4) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
end PTSP.P5

end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact HState
open scoped Classical
def Sp (ctx : Ctx) (s : Stmt) (σ : HState) (Q : HState → Prop) : Prop :=
  ∃ σ', Exec ctx s σ σ' ∧ Q σ'
section sp
variable {ctx : Ctx} {σ : HState} {Q : HState → Prop}
theorem Sp.mono {s : Stmt} {Q' : HState → Prop} (h : Sp ctx s σ Q) (hq : ∀ x, Q x → Q' x) :
    Sp ctx s σ Q' := let ⟨σ', e, q⟩ := h; ⟨σ', e, hq _ q⟩
theorem sp_seq {s t : Stmt} (h : Sp ctx s σ (fun σ₁ => Sp ctx t σ₁ Q)) : Sp ctx (.seq s t) σ Q := by
  obtain ⟨σ₁, e₁, σ₂, e₂, q⟩ := h
  exact ⟨σ₂, .seq _ _ _ _ _ e₁ e₂, q⟩
theorem sp_exec {s : Stmt} {R : HState → Prop} (h : ∃ σ', Exec ctx s σ σ' ∧ R σ')
    (hq : ∀ σ', R σ' → Q σ') : Sp ctx s σ Q := let ⟨σ', e, r⟩ := h; ⟨σ', e, hq _ r⟩
theorem sp_skip (h : Q σ) : Sp ctx .skip σ Q := ⟨σ, .skip σ, h⟩
theorem sp_nconst {x v : ℕ} (hx : x < 1000) (hv : v ≤ ctx.M) (h : Q (σ.setN x v).tick) :
    Sp ctx (.nconst x v) σ Q := ⟨_, .nconst σ x v hx hv, h⟩
theorem sp_nadd {x y z : ℕ} (hx : x < 1000) (hy : y < 1000) (hz : z < 1000)
    (hb : σ.nat y + σ.nat z ≤ ctx.M) (h : Q (σ.setN x (σ.nat y + σ.nat z)).tick) :
    Sp ctx (.nadd x y z) σ Q := ⟨_, .nadd σ x y z hx hy hz hb, h⟩
theorem sp_naddi {x y c : ℕ} (hx : x < 1000) (hy : y < 1000) (hb : σ.nat y + c ≤ ctx.M)
    (h : Q (σ.setN x (σ.nat y + c)).tick) : Sp ctx (.naddi x y c) σ Q :=
  ⟨_, .naddi σ x y c hx hy hb, h⟩
theorem sp_nsubi {x y c : ℕ} (hx : x < 1000) (hy : y < 1000) (hc : c ≤ ctx.M)
    (h : Q (σ.setN x (σ.nat y - c)).tick) : Sp ctx (.nsubi x y c) σ Q :=
  ⟨_, .nsubi σ x y c hx hy hc, h⟩
theorem sp_ncopy {x y : ℕ} (hx : x < 1000) (hy : y < 1000) (h : Q (σ.setN x (σ.nat y)).tick) :
    Sp ctx (.ncopy x y) σ Q := ⟨_, .ncopy σ x y hx hy, h⟩
theorem sp_nget {x A i : ℕ} (hx : x < 1000) (hA : A < 64) (hi : i < 1000)
    (h : Q (σ.setN x (σ.arr A (σ.nat i))).tick) : Sp ctx (.nget x A i) σ Q :=
  ⟨_, .nget σ x A i hx hA hi, h⟩
theorem sp_nset {A i y : ℕ} (hA : A < 64) (hi : i < 1000) (hy : y < 1000)
    (h : Q (σ.setN (arrAddr A (σ.nat i)) (σ.nat y)).tick) : Sp ctx (.nset A i y) σ Q :=
  ⟨_, .nset σ A i y hA hi hy, h⟩
theorem sp_rzero {x : ℕ} (hx : x < 1000) (h : Q (σ.setR x 0 0).tick) : Sp ctx (.rzero x) σ Q :=
  ⟨_, .rzero σ x hx, h⟩
theorem sp_radd {x y z : ℕ} (hx : x < 1000) (hy : y < 1000) (hz : z < 1000)
    (hb : σ.wt y + σ.wt z ≤ ctx.W)
    (h : Q (σ.setR x (σ.reg y + σ.reg z) (σ.wt y + σ.wt z)).tick) : Sp ctx (.radd x y z) σ Q :=
  ⟨_, .radd σ x y z hx hy hz hb, h⟩
theorem sp_rcopy {x y : ℕ} (hx : x < 1000) (hy : y < 1000)
    (h : Q (σ.setR x (σ.reg y) (σ.wt y)).tick) : Sp ctx (.rcopy x y) σ Q :=
  ⟨_, .rcopy σ x y hx hy, h⟩
theorem sp_emit {x : ℕ} (hx : x < 1000) (h : Q { σ.tick with out := σ.nat x :: σ.out }) :
    Sp ctx (.emit x) σ Q := ⟨_, .emit σ x hx, h⟩
theorem sp_ite {c : Cond} {s t : Stmt} (hc : c.wf) (h1 : c.eval σ → Sp ctx s σ.tick Q)
    (h2 : ¬ c.eval σ → Sp ctx t σ.tick Q) : Sp ctx (.ite c s t) σ Q := by
  by_cases h : c.eval σ
  · obtain ⟨σ', e, q⟩ := h1 h; exact ⟨σ', .iteT _ _ _ _ _ hc h e, q⟩
  · obtain ⟨σ', e, q⟩ := h2 h; exact ⟨σ', .iteF _ _ _ _ _ hc h e, q⟩
end sp
def wrN : Stmt → List ℕ
  | .nconst x _ | .nadd x _ _ | .naddi x _ _ | .nsub x _ _ | .nsubi x _ _ | .nhalf x _
  | .ncopy x _ | .nget x _ _ | .nin x _ => [x]
  | .seq s t => wrN s ++ wrN t
  | .ite _ s t => wrN s ++ wrN t
  | .loop _ s => wrN s
  | _ => []
def wrA : Stmt → List ℕ
  | .nset A _ _ => [A]
  | .seq s t => wrA s ++ wrA t
  | .ite _ s t => wrA s ++ wrA t
  | .loop _ s => wrA s
  | _ => []
def wrR : Stmt → List ℕ
  | .rzero x | .radd x _ _ | .rcopy x _ | .rin x _ => [x]
  | .seq s t => wrR s ++ wrR t
  | .ite _ s t => wrR s ++ wrR t
  | .loop _ s => wrR s
  | _ => []
def noEmit : Stmt → Prop
  | .emit _ => False
  | .seq s t => noEmit s ∧ noEmit t
  | .ite _ s t => noEmit s ∧ noEmit t
  | .loop _ s => noEmit s
  | _ => True
def NW (s : Stmt) (a : ℕ) : Prop := a ∉ wrN s ∧ ∀ A ∈ wrA s, ∀ i, a ≠ arrAddr A i
theorem exec_frame {ctx : Ctx} {s : Stmt} {σ σ' : HState} (h : Exec ctx s σ σ') :
    (∀ a, NW s a → σ'.nat a = σ.nat a) ∧ (∀ a, a ∉ wrR s → σ'.reg a = σ.reg a ∧ σ'.wt a = σ.wt a) ∧
      (noEmit s → σ'.out = σ.out) := by
  induction h with
  | seq σ σ₁ σ₂ s t _ _ ih₁ ih₂ =>
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun he => ?_⟩
    · simp only [NW, wrN, wrA, List.mem_append, not_or] at ha
      rw [ih₂.1 a ⟨ha.1.2, fun A hA => ha.2 A (Or.inr hA)⟩,
        ih₁.1 a ⟨ha.1.1, fun A hA => ha.2 A (Or.inl hA)⟩]
    · simp only [wrR, List.mem_append, not_or] at ha
      obtain ⟨a1, a2⟩ := ih₂.2.1 a ha.2; obtain ⟨b1, b2⟩ := ih₁.2.1 a ha.1
      exact ⟨a1.trans b1, a2.trans b2⟩
    · exact (ih₂.2.2 he.2).trans (ih₁.2.2 he.1)
  | iteT σ σ' c s t _ _ _ ih =>
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun he => ?_⟩
    · simp only [NW, wrN, wrA, List.mem_append, not_or] at ha
      exact ih.1 a ⟨ha.1.1, fun A hA => ha.2 A (Or.inl hA)⟩
    · simp only [wrR, List.mem_append, not_or] at ha; exact ih.2.1 a ha.1
    · exact ih.2.2 he.1
  | iteF σ σ' c s t _ _ _ ih =>
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun he => ?_⟩
    · simp only [NW, wrN, wrA, List.mem_append, not_or] at ha
      exact ih.1 a ⟨ha.1.2, fun A hA => ha.2 A (Or.inr hA)⟩
    · simp only [wrR, List.mem_append, not_or] at ha; exact ih.2.1 a ha.2
    · exact ih.2.2 he.2
  | loopT σ σ₁ σ₂ c s _ _ _ _ ih₁ ih₂ =>
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun he => ?_⟩
    · rw [ih₂.1 a ha]; exact ih₁.1 a (by simpa [NW, wrN, wrA] using ha)
    · obtain ⟨a1, a2⟩ := ih₂.2.1 a ha; obtain ⟨b1, b2⟩ := ih₁.2.1 a (by simpa [wrR] using ha)
      exact ⟨a1.trans b1, a2.trans b2⟩
    · exact (ih₂.2.2 he).trans (ih₁.2.2 he)
  | loopF => exact ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | skip => exact ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | nset σ A i y =>
    refine ⟨fun a ha => ?_, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    simp only [NW, wrA, List.mem_singleton, forall_eq] at ha
    simp [ha.2 (σ.nat i)]
  | emit σ x =>
    exact ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun he => he.elim⟩
  | rzero σ x | radd σ x | rcopy σ x | rin σ x =>
    refine ⟨fun _ _ => rfl, fun a ha => ?_, fun _ => rfl⟩
    simp only [wrR, List.mem_singleton] at ha
    simp [ha]
  | _ =>
    refine ⟨fun a ha => ?_, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    simp only [NW, wrN, List.mem_singleton] at ha
    simp [ha.1]
theorem NW_small {s : Stmt} {a : ℕ} (ha : a < 1024) (h : a ∉ wrN s) : NW s a :=
  ⟨h, fun A _ i e => arrAddr_ne_var ha e.symm⟩
theorem NW_arr {s : Stmt} {B j : ℕ} (hB : B < 64) (hn : ∀ a ∈ wrN s, a < 1024)
    (hw : ∀ A ∈ wrA s, A < 64 ∧ A ≠ B) : NW s (arrAddr B j) := by
  refine ⟨fun hm => ?_, fun A hA i e => ?_⟩
  · have := hn _ hm; unfold arrAddr at this; omega
  · have := (arrAddr_inj hB (hw A hA).1).1 e; exact (hw A hA).2 this.1.symm
theorem arrAddr_eq_small {A i a : ℕ} (h : a < 1024) : (arrAddr A i = a) = False := by
  simp only [eq_iff_iff, iff_false]; unfold arrAddr; omega
theorem small_eq_arrAddr {A i a : ℕ} (h : a < 1024) : (a = arrAddr A i) = False := by
  simp only [eq_iff_iff, iff_false]; unfold arrAddr; omega
theorem arrAddr_eq_arrAddr {A i A' i' : ℕ} (hA : A < 64) (hA' : A' < 64) :
    (arrAddr A i = arrAddr A' i') = (A = A' ∧ i = i') := by
  rw [arrAddr_inj hA hA']
end PTSP.P5

end
section
set_option linter.unusedVariables false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact HState
def emitL : Stmt := forLoop 707 709 (.seq (.nadd 714 708 707) (.seq (.nget 715 31 714) (.emit 715)))
theorem emitL_exec {ctx : Ctx} (σ : HState) (hM : σ.nat 708 + σ.nat 709 ≤ ctx.M) :
    ∃ σ', Exec ctx emitL σ σ' ∧
      σ'.out = ((List.range (σ.nat 709)).map (fun p => σ.arr 31 (σ.nat 708 + p))).reverse ++ σ.out ∧
      σ'.clk ≤ σ.clk + 5 * σ.nat 709 + 2 := by
  set L := σ.nat 709
  set B := σ.nat 708
  obtain ⟨τ, e, hτ⟩ := forLoop_exec (ctx := ctx) (i := 707) (hi := 709)
    (body := .seq (.nadd 714 708 707) (.seq (.nget 715 31 714) (.emit 715))) L
    (fun j τ => τ.nat 707 = j ∧ τ.nat 709 = L ∧ τ.nat 708 = B ∧
      τ.out = ((List.range j).map (fun p => σ.arr 31 (B + p))).reverse ++ σ.out ∧
      (∀ i, τ.arr 31 i = σ.arr 31 i) ∧ τ.clk ≤ σ.clk + 1 + 5 * j) σ
    (by norm_num) (by norm_num) (by omega)
    (by
      refine ⟨by simp, by simp [L], by simp [B], by simp, fun i => ?_, by simp⟩
      simp [arrAddr_eq_small])
    (fun j τ h => ⟨h.1, h.2.1⟩)
    (by
      intro j hj τ ⟨k1, k2, k3, k4, k5, k6⟩
      refine ⟨_, .seq _ _ _ _ _ (.nadd _ 714 708 707 (by norm_num) (by norm_num) (by norm_num)
          (by simp [k1, k3]; omega))
        (.seq _ _ _ _ _ (.nget _ 715 31 714 (by norm_num) (by norm_num) (by norm_num))
        (.emit _ 715 (by norm_num))), ?_, ?_⟩
      · simp [k1]
      refine ⟨by simp, by simp [k2], by simp [k3], ?_, fun i => ?_, by simp; omega⟩
      · simp only [setN_out, tick_out, setN_nat, tick_nat]
        simp only [arr_def] at k5
        simp [k1, k3, k4, List.range_succ, arrAddr_eq_small, small_eq_arrAddr, k5]
      · simp only [arr_def] at k5 ⊢
        simp [arrAddr_eq_small, small_eq_arrAddr, k5])
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hτ
  exact ⟨τ.tick, e, by simpa using k4, by simp; omega⟩
end PTSP.P5

end


